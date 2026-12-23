/-
Suspensions of labelled complexes.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres

/-!
# Suspensions

A suspension is a complex with two apices that the reflection exchanging them turns into its
reverse.  It is determined by the link of an apex.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsSuspension P a b`: the complex `P` is a suspension with the
  apices `a` and `b`.

## Main results

* `DefectTQFT.StratifiedComplex.IsSuspension.equivalent`: suspensions of isomorphic complexes are
  isomorphic.
* `DefectTQFT.StratifiedComplex.IsSuspension.link`: links of other vertices are suspensions.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {a b a' b' : ℕ}

/-- The complex is a suspension with the apices `a` and `b`: every simplex without them stays one,
in the same stratum, after `a` is added, no simplex has both, and exchanging them reverses the
orientations. -/
structure IsSuspension (P : StratifiedComplex L c) (a b : ℕ) : Prop where
  mem_faces : {a} ∈ P.faces
  notMem : ∀ s ∈ P.faces, a ∈ s → b ∉ s
  label_insert : ∀ s ∈ P.faces, a ∉ s → b ∉ s → P.label (insert a s) = P.label s
  map_swap : P.map (Equiv.swap a b) = P.reverse

/-- An exchange of two numbers on a set. -/
theorem mem_image_swap {s : Finset ℕ} {v : ℕ} :
    v ∈ s.image (Equiv.swap a b) ↔ Equiv.swap a b v ∈ s := by
  rw [mem_image]
  exact ⟨fun ⟨w, hw, h⟩ => by rwa [← h, Equiv.swap_apply_self], fun h =>
    ⟨_, h, Equiv.swap_apply_self _ _ _⟩⟩

/-- Exchanging two numbers twice does not change a set. -/
theorem image_swap_image_swap (s : Finset ℕ) :
    (s.image (Equiv.swap a b)).image (Equiv.swap a b) = s := by
  ext v
  rw [mem_image_swap, mem_image_swap, Equiv.swap_apply_self]

/-- Exchanging two numbers outside a set does not change the set. -/
theorem image_swap_of_notMem {s : Finset ℕ} (ha : a ∉ s) (hb : b ∉ s) :
    s.image (Equiv.swap a b) = s :=
  (image_congr fun v hv => Equiv.swap_apply_of_ne_of_ne (fun h : v = a => ha (h ▸ hv))
    fun h : v = b => hb (h ▸ hv)).trans image_id

/-- When an exchange of two vertices gives the reverse, it keeps the labels. -/
theorem label_image_swap (h : P.map (Equiv.swap a b) = P.reverse) (s : Finset ℕ) :
    P.label (s.image (Equiv.swap a b)) = P.label s := by
  have key : ∀ s ∈ P.faces, P.label (s.image (Equiv.swap a b)) = P.label s := fun s hs =>
    (congrArg (fun K => K.label (s.image (Equiv.swap a b))) h).symm.trans
      (label_map_image (Equiv.injective _).injOn (subset_vertexFinset hs))
  by_cases hs : s ∈ P.faces
  · exact key s hs
  · by_cases hs' : s.image (Equiv.swap a b) ∈ P.faces
    · have := key _ hs'
      rwa [image_swap_image_swap, eq_comm] at this
    · rw [Option.not_isSome_iff_eq_none.1 hs, Option.not_isSome_iff_eq_none.1 hs']

namespace IsSuspension

/-- The two apices may be exchanged. -/
theorem symm (h : IsSuspension P a b) : IsSuspension P b a where
  mem_faces := by
    have := label_image_swap h.map_swap {a}
    rw [image_singleton, Equiv.swap_apply_left] at this
    exact StratifiedComplex.mem_faces.2 (this ▸ h.mem_faces)
  notMem s hs hb ha := h.notMem s hs ha hb
  label_insert s hs hb ha := by
    have := label_image_swap h.map_swap (insert a s)
    rwa [image_insert, Equiv.swap_apply_left, image_swap_of_notMem ha hb,
      h.label_insert s hs ha hb] at this
  map_swap := by
    rw [Equiv.swap_comm]
    exact h.map_swap

/-- The links of the apices are the same with opposite orientations. -/
theorem link_right (h : IsSuspension P a b) : P.link b = (P.link a).reverse := by
  have key : ∀ {a b : ℕ}, IsSuspension P a b → (P.link b).reverse = P.link a := fun {a b} h => by
    have ha : a ∈ P.vertices := h.mem_faces
    have hv : ∀ v ∈ (P.link a).vertices, Equiv.swap a b v = v := fun v hv => by
      obtain ⟨hav, -, hf⟩ := mem_faces_link.1 hv
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hav (e ▸ mem_singleton_self v)) fun e =>
        h.notMem _ hf (mem_insert_self _ _) (e ▸ mem_insert_of_mem (mem_singleton_self v))
    have hl := link_map (f := Equiv.swap a b) (Equiv.injective _).injOn ha
    rwa [Equiv.swap_apply_left, h.map_swap, link_reverse,
      map_congr (g := id) hv (Equiv.injective _).injOn, map_id] at hl
  exact (key h.symm).symm

/-- The half of a suspension around an apex is a cone. -/
theorem exists_half (h : IsSuspension P a b) : ∃ H : StratifiedComplex L c, Sub H P ∧
    (∀ s, s ∈ H.faces ↔ s ∈ P.faces ∧ b ∉ s) ∧ IsConeAt H a ∧ H.link a = P.link a ∧
      H.label {a} = P.label {a} ∧ H.orient {a} = P.orient {a} := by
  let H := P.restrict (b ∉ ·) fun _ _ _ h hts _ hb => h (hts hb)
  have hH : Sub H P := sub_restrict _ _ _
  have hf : ∀ s, s ∈ H.faces ↔ s ∈ P.faces ∧ b ∉ s := fun s => mem_faces_restrict
  have ha : {a} ∈ H.faces :=
    (hf _).2 ⟨h.mem_faces, h.notMem _ h.mem_faces (mem_singleton_self a)⟩
  have hins : ∀ s ∈ P.faces, b ∉ s → insert a s ∈ P.faces ∧ b ∉ insert a s ∧
      (s ≠ {a} → P.label (insert a s) = P.label s) := fun s hs hb => by
    by_cases has : a ∈ s
    · rw [insert_eq_of_mem has]
      exact ⟨hs, hb, fun _ => rfl⟩
    · have hl := h.label_insert s hs has hb
      have hf : insert a s ∈ P.faces := StratifiedComplex.mem_faces.2 (hl ▸ hs)
      exact ⟨hf, h.notMem _ hf (mem_insert_self a s), fun _ => hl⟩
  have hlab : ∀ s, b ∉ s → H.label s = P.label s := fun s hs => if_pos hs
  refine ⟨H, hH, hf, ⟨ha, fun s hs => ?_, fun s hs hne => ?_⟩, ?_, (hH.label_eq _ ha).symm, ?_⟩
  · obtain ⟨hsP, hb⟩ := (hf s).1 hs
    exact (hf _).2 ⟨(hins s hsP hb).1, (hins s hsP hb).2.1⟩
  · obtain ⟨hsP, hb⟩ := (hf s).1 hs
    rw [hlab _ hb, hlab _ (hins s hsP hb).2.1, (hins s hsP hb).2.2 hne]
  · have hl : ∀ u, (H.link a).label u = (P.link a).label u := fun u => by
      change (if a ∈ u ∨ u = ∅ then none else H.label (insert a u)) =
        if a ∈ u ∨ u = ∅ then none else P.label (insert a u)
      split_ifs with hu
      · rfl
      · by_cases hb : b ∈ insert a u
        · refine (if_neg (not_not.2 hb)).trans (Option.not_isSome_iff_eq_none.1 fun hs => ?_).symm
          exact h.notMem _ hs (mem_insert_self a u) hb
        · exact hlab _ hb
    refine ext_of_isTop hl fun u hu => ?_
    have hu' : (P.link a).IsTop u := by simpa only [IsTop, hl] using hu
    rw [orient_link hu, orient_link hu', hH.orient_eq _ ((isTop_link hu.mem_faces).1 hu)]
  · exact if_pos ((hf _).1 ha).2

/-- The two apices lie in one stratum, with opposite signs if it consists of points. -/
theorem apex_right (h : IsSuspension P a b) : P.label {b} = P.label {a} ∧
    (P.IsTop {a} → P.orient {b} = -P.orient {a}) := by
  have hl := label_image_swap h.map_swap {a}
  rw [image_singleton, Equiv.swap_apply_left] at hl
  refine ⟨hl, fun ha => ?_⟩
  have hb : P.IsTop {b} := by simpa only [IsTop, hl, card_singleton] using ha
  have ho := (orient_map_image (f := Equiv.swap a b) (Equiv.injective _).injOn ha).2
  rw [image_singleton, Equiv.swap_apply_left, h.map_swap, orient_reverse hb] at ho
  rw [← neg_neg (P.orient {b}), ho]
  simp [relabelSign, filter_singleton]

/-- Suspensions of isomorphic complexes in the same stratum are isomorphic. -/
theorem equivalent (hP : IsSuspension P a b) (hQ : IsSuspension Q a' b')
    (h : Equivalent (P.link a) (Q.link a')) (hl : P.label {a} = Q.label {a'})
    (ho : P.orient {a} = Q.orient {a'}) : Equivalent P Q := by
  obtain ⟨e⟩ := h
  obtain ⟨P₁, hP₁, fP₁, cP₁, lP₁, aP₁, oP₁⟩ := hP.exists_half
  obtain ⟨P₂, hP₂, fP₂, cP₂, lP₂, aP₂, oP₂⟩ := hP.symm.exists_half
  obtain ⟨Q₁, hQ₁, fQ₁, cQ₁, lQ₁, aQ₁, oQ₁⟩ := hQ.exists_half
  obtain ⟨Q₂, hQ₂, fQ₂, cQ₂, lQ₂, aQ₂, oQ₂⟩ := hQ.symm.exists_half
  have ho' : P.orient {b} = Q.orient {b'} := by
    have htop : P.IsTop {a} ↔ Q.IsTop {a'} := by simp only [IsTop, hl, card_singleton]
    have htop' : ∀ {R : StratifiedComplex L c} {p q : ℕ}, IsSuspension R p q → ¬ R.IsTop {p} →
        R.orient {q} = 1 := fun {R p q} h hn => R.orient_eq_one _ fun x hx hc => hn
      ⟨x, h.apex_right.1 ▸ hx, by simpa only [card_singleton] using hc⟩
    by_cases ht : P.IsTop {a}
    · rw [hP.apex_right.2 ht, hQ.apex_right.2 (htop.1 ht), ho]
    · rw [htop' hP ht, htop' hQ (mt htop.2 ht)]
  have cast : ∀ {K K' M M' : StratifiedComplex L (c + 1)}, K' = K → M' = M → ∀ f : Iso K M,
      ∃ f' : Iso K' M', ∀ y z, y.1 = z.1 → (f'.toHomeomorph y).1 = (f.toHomeomorph z).1 := by
    rintro K _ M _ rfl rfl f
    exact ⟨f, fun y z h => by rw [Subtype.ext h]⟩
  obtain ⟨e₁, he₁⟩ := cast lP₁ lQ₁ e
  obtain ⟨e₂, he₂⟩ := cast (lP₂.trans hP.link_right) (lQ₂.trans hQ.link_right) e.reverse
  obtain ⟨E₁, -, hE₁⟩ := exists_iso_of_isConeAt cP₁ cQ₁ e₁ (aP₁.trans (hl.trans aQ₁.symm))
    (oP₁.trans (ho.trans oQ₁.symm))
  obtain ⟨E₂, -, hE₂⟩ := exists_iso_of_isConeAt cP₂ cQ₂ e₂
    (aP₂.trans ((hP.apex_right.1.trans (hl.trans hQ.apex_right.1.symm)).trans aQ₂.symm))
    (oP₂.trans (ho'.trans oQ₂.symm))
  -- the isomorphisms of the halves extend the one of the links
  have halves : ∀ t : (P.link a).Space, ∃ y z, y.1 = t.1 ∧ z.1 = t.1 ∧
      (E₁.toHomeomorph y).1 = (e.toHomeomorph t).1 ∧
      (E₂.toHomeomorph z).1 = (e.toHomeomorph t).1 := fun t => by
    have h₁ : t.1 ∈ (P₁.link a).points := by
      rw [lP₁]
      exact t.2
    have h₂ : t.1 ∈ (P₂.link b).points := by
      rw [lP₂, hP.link_right]
      exact t.2
    exact ⟨⟨t.1, (cP₁.mem_points_link ⟨t.1, h₁⟩).1⟩, ⟨t.1, (cP₂.mem_points_link ⟨t.1, h₂⟩).1⟩,
      rfl, rfl, (hE₁ ⟨t.1, h₁⟩ _ rfl).trans (he₁ _ t rfl),
      (hE₂ ⟨t.1, h₂⟩ _ rfl).trans (he₂ _ t rfl)⟩
  have common : ∀ {R R₁ R₂ : StratifiedComplex L c} {p : ℕ}, IsConeAt R₁ p →
      R₁.link p = R.link p → (∀ s, s ∈ R₂.faces ↔ s ∈ R.faces ∧ p ∉ s) →
      ∀ (y : R₁.Space) (z : R₂.Space), y.1 = z.1 → y.1 ∈ (R.link p).points :=
    fun {R R₁ R₂ p} hc hl hf y z hyz => by
      have h0 : y.1 p = 0 :=
        hyz ▸ eq_zero_of_support_subset z subset_rfl ((hf _).1 z.2.2.2.1).2
      rw [← hl, ← hc.base_eq_of_apex_eq_zero y h0]
      exact Subtype.property _
  have cover : ∀ {R R₁ R₂ : StratifiedComplex L c} {p q : ℕ}, IsSuspension R p q →
      (∀ s, s ∈ R₁.faces ↔ s ∈ R.faces ∧ q ∉ s) → (∀ s, s ∈ R₂.faces ↔ s ∈ R.faces ∧ p ∉ s) →
      R.faces ⊆ R₁.faces ∪ R₂.faces := fun {R R₁ R₂ p q} h h₁ h₂ s hs => by
    by_cases hp : p ∈ s
    · exact Or.inl ((h₁ s).2 ⟨hs, h.notMem s hs hp⟩)
    · exact Or.inr ((h₂ s).2 ⟨hs, hp⟩)
  refine (exists_iso_of_cover hP₁ hP₂ hQ₁ hQ₂ E₁ E₂ (cover hP fP₁ fP₂) (cover hQ fQ₁ fQ₂)
    (fun y z hyz => ?_) fun y z hyz => ?_).elim fun E _ => ⟨E⟩
  · obtain ⟨y', z', hy, hz, hy', hz'⟩ := halves ⟨y.1, common cP₁ lP₁ fP₂ y z hyz⟩
    rw [← Subtype.ext hy, ← Subtype.ext (hz.trans hyz), hy', hz']
  · let w : (Q.link a').Space := ⟨y.1, common cQ₁ lQ₁ fQ₂ y z hyz⟩
    obtain ⟨y', z', hy, hz, hy', hz'⟩ := halves (e.toHomeomorph.symm w)
    rw [Homeomorph.apply_symm_apply] at hy' hz'
    rw [← Subtype.ext hy', ← Subtype.ext (hz'.trans hyz), Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply, hy, hz]

/-- The link of another vertex is a suspension with the same apices. -/
theorem link (h : IsSuspension P a b) {v : ℕ} (hv : v ∈ P.vertices) (ha : v ≠ a) (hb : v ≠ b) :
    IsSuspension (P.link v) a b where
  mem_faces := by
    have hl := h.label_insert {v} hv (by simpa using ha.symm) (by simpa using hb.symm)
    refine mem_faces_link.2 ⟨by simpa using ha, singleton_nonempty a, ?_⟩
    rw [pair_comm, StratifiedComplex.mem_faces, hl]
    exact hv
  notMem s hs has hbs := h.notMem _ (mem_faces_link.1 hs).2.2 (mem_insert_of_mem has)
    (mem_insert_of_mem hbs)
  label_insert s hs has hbs := by
    obtain ⟨hvs, hne, hf⟩ := mem_faces_link.1 hs
    have hl := h.label_insert _ hf (by simp [ha.symm, has]) (by simp [hb.symm, hbs])
    rw [insert_comm] at hl
    rw [label_link_of_mem hs, ← hl]
    exact if_neg (by simp [ha, hvs])
  map_swap := by
    have hl := link_map (f := Equiv.swap a b) (Equiv.injective _).injOn hv
    rw [Equiv.swap_apply_of_ne_of_ne ha hb, h.map_swap, link_reverse] at hl
    exact hl.symm

end IsSuspension

/-- The order in which links of two vertices are taken matters for the orientation only. -/
theorem link_link {v w : ℕ} (hvw : v ≠ w) :
    (P.link v).link w = ((P.link w).link v).reverse := by
  have hl : ∀ u, ((P.link v).link w).label u = ((P.link w).link v).reverse.label u := fun u => by
    change (if w ∈ u ∨ u = ∅ then none else
        if v ∈ insert w u ∨ insert w u = ∅ then none else P.label (insert v (insert w u))) =
      if v ∈ u ∨ u = ∅ then none else
        if w ∈ insert v u ∨ insert v u = ∅ then none else P.label (insert w (insert v u))
    rw [insert_comm v w]
    simp only [mem_insert, hvw, hvw.symm, false_or, insert_ne_empty, or_false]
    split_ifs <;> simp_all
  refine ext_of_isTop hl fun u hu => ?_
  have hu' : ((P.link w).link v).IsTop u := isTop_reverse.1 (by simpa only [IsTop, hl] using hu)
  rw [orient_reverse hu', orient_link hu, orient_link hu',
    orient_link ((isTop_link hu.mem_faces).1 hu), orient_link ((isTop_link hu'.mem_faces).1 hu'),
    shuffleSign_insert_left (mem_faces_link.1 hu.mem_faces).1,
    shuffleSign_insert_left (mem_faces_link.1 hu'.mem_faces).1, insert_comm,
    shuffleSign_singleton_swap hvw]
  simp only [neg_mul, mul_neg, neg_neg]
  ac_rfl

/-- A top simplex of the underlying manifold is top in its stratum and keeps its sign. -/
theorem orient_underlying {s : Finset ℕ} (hs : P.underlying.IsTop s) :
    P.IsTop s ∧ P.underlying.orient s = P.orient s := by
  refine ⟨?_, if_pos hs⟩
  obtain ⟨x, hx, hc⟩ := hs
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  refine ⟨y, hy, le_antisymm (P.card_le hy) ?_⟩
  rw [hc, Fin.val_last]
  exact Nat.succ_le_succ y.1.is_le

/-- The simplices of the underlying manifold. -/
theorem faces_underlying (P : StratifiedComplex L c) : P.underlying.faces = P.faces := by
  ext s
  simp [mem_faces, underlying]

/-- The link in the underlying manifold. -/
theorem link_underlying (P : StratifiedComplex L c) (v : ℕ) :
    P.underlying.link v = (P.link v).underlying := by
  have hl : ∀ u, (P.underlying.link v).label u = (P.link v).underlying.label u := fun u => by
    simp only [StratifiedComplex.link, StratifiedComplex.underlying]
    split_ifs <;> rfl
  refine ext_of_isTop hl fun u hu => ?_
  have hu' : (P.link v).underlying.IsTop u := by simpa only [IsTop, hl] using hu
  rw [orient_link hu, (orient_underlying ((isTop_link hu.mem_faces).1 hu)).2,
    (orient_underlying hu').2, orient_link (orient_underlying hu').1]

/-- Renaming the vertices of the underlying manifold. -/
theorem map_underlying {f : ℕ → ℕ} (hf : Function.Injective f) :
    (P.map f).underlying = P.underlying.map f := by
  have hl : ∀ s, s ∈ P.faces → (P.map f).label (s.image f) = P.label s := fun s hs =>
    label_map_image hf.injOn (subset_vertexFinset hs)
  refine eq_map hf.injOn (fun s hs => ?_) (fun t ht => ?_) fun s hs => ?_
  · exact congrArg (Option.map _) (hl s (faces_underlying P ▸ hs))
  · rw [faces_underlying] at ht ⊢
    exact exists_of_mem_faces_map ht
  · obtain ⟨hT, ho⟩ := orient_underlying hs
    have hT' : (P.map f).underlying.IsTop (s.image f) := by
      obtain ⟨x, hx, hc⟩ := hs
      exact ⟨x, (congrArg (Option.map _) (hl s hT.mem_faces)).trans hx,
        by rwa [card_image_of_injective _ hf]⟩
    rw [ho, (orient_underlying hT').2, (orient_map_image hf.injOn hT).2]

/-- The underlying manifold of a suspension is one. -/
theorem IsSuspension.underlying (h : IsSuspension P a b) : IsSuspension P.underlying a b := by
  have hf := faces_underlying P
  exact ⟨hf ▸ h.mem_faces, fun s hs => h.notMem s (hf ▸ hs), fun s hs ha hb =>
    congrArg (Option.map _) (h.label_insert s (hf ▸ hs) ha hb), by
    rw [← map_underlying (Equiv.injective _), h.map_swap, underlying_reverse]⟩

end DefectTQFT.StratifiedComplex

end
