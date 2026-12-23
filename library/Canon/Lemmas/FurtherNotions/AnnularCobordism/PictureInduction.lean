/-
Every picture without compact components is a stack of elementary ones, up to isotopy.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PictureEnds
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Zigzag
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Generators

/-!
# The induction principle for pictures

A property of pictures that does not change under isotopies, that passes from the parts of a
picture to the picture, and that the pictures of the cups, the caps and the vertical strands have,
holds for all pictures without compact components.  Two neighbouring ends at one edge that belong
to the same arc may be pulled into the collar of the picture, since pictures are classified by
their arcs.  If there are none, the picture is isotopic to vertical strands.

## Main definitions

* `FurtherNotions.AnnularCobordism.Picture.IsInductive`: the hypotheses of the principle.

## Main results

* `FurtherNotions.AnnularCobordism.Picture.IsInductive.induction`: the induction principle.
-/

open Set Function Filter Topology Metric Manifold FoamCat
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

open Block

/-- A strand that turns up among vertical ones. -/
theorem mem_genPicture_cup {a b n m : ℕ} (hn : a + DottedTLGen.cup.dom + b = n)
    (hm : a + DottedTLGen.cup.cod + b = m) (p : ℂ) :
    p ∈ (genPicture .cup a b hn hm).carrier ↔
      (∃ k < n, p.re = if k < a then (k : ℝ) + 1 else k + 3 - 2 * (1 - cupWidth p.im)) ∨
        p ∈ Picture.turn (fun _ => a + 3 / 2) cupSq := by
  have hn' : a + 0 + b = n := hn
  change p.re - 1 / 2 ∈ slice (List.replicate a strand ++
    (cup :: List.replicate b strand)) 0 p.im ↔ _
  rw [mem_slice_append, totalWidth_replicate_strand, mem_slice_replicate_strand, slice,
    mem_ofPred_eq, mem_slice_replicate_strand, or_left_comm, or_comm]
  refine or_congr ⟨?_, ?_⟩ ?_
  · rintro (⟨k, hk, hp⟩ | ⟨k, hk, hp⟩)
    · refine ⟨k, by omega, ?_⟩
      rw [if_pos hk]
      linarith
    · refine ⟨a + k, by omega, ?_⟩
      rw [if_neg (by omega)]
      have h1 : cup.width 0 p.im = 2 * cupWidth p.im := rfl
      rw [h1] at hp
      push_cast
      linarith
  · rintro ⟨k, hk, hp⟩
    split_ifs at hp with h1
    · exact Or.inl ⟨k, h1, by linarith⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
      refine Or.inr ⟨j, by omega, ?_⟩
      have h1 : cup.width 0 p.im = 2 * cupWidth p.im := rfl
      rw [h1]
      push_cast at hp
      linarith
  · change (p.re - 1 / 2 - a - cupWidth p.im) ^ 2 - cupSq p.im = 0 ↔
      (p.re - (a + 3 / 2)) ^ 2 = cupSq p.im
    rw [sub_eq_zero]
    rcases lt_or_ge p.im (1 / 2) with h1 | h1
    · have h2 : cupSq p.im < 0 := by
        rw [cupSq_of_le (by linarith)]
        linarith
      exact iff_of_false (fun h => (h ▸ h2).not_ge (sq_nonneg _))
        fun h => (h ▸ h2).not_ge (sq_nonneg _)
    · rw [cupWidth_of_ge (by linarith), show p.re - 1 / 2 - a - 1 = p.re - (a + 3 / 2) by ring]

namespace Picture

/-- A property of pictures which does not change under isotopies, which a picture has if it may be
cut at some level into two pictures with this property, and which the pictures of vertical strands
and of one turning strand among vertical ones have. -/
structure IsInductive (P : ∀ {n m : ℕ}, Picture n m → Prop) : Prop where
  isotopy : ∀ {n m : ℕ} {α β : Picture n m} {Θ : ℝ → ℂ → ℂ}, IsSupportedFamily halfSlab Θ →
    Θ 1 '' α.carrier = β.carrier → P β → P α
  cut : ∀ {n m l : ℕ} {α : Picture n l} {β : Picture n m} {γ : Picture m l} {c δ : ℝ}, 0 < c →
    c < 1 → 0 < δ → (∀ p : ℂ, p.im < c + δ → (p ∈ β.carrier ↔ p ∈ α.carrier)) →
    (∀ p : ℂ, c - δ < p.im → (p ∈ β.carrier ↔ ∃ i < m, p.re = i + 1)) →
    (∀ p : ℂ, c - δ < p.im → (p ∈ γ.carrier ↔ p ∈ α.carrier)) →
    (∀ p : ℂ, p.im < c + δ → (p ∈ γ.carrier ↔ ∃ i < m, p.re = i + 1)) → P β → P γ → P α
  strands : ∀ (n : ℕ) (hn : ((List.replicate n strand).map dom).sum = n)
    (hm : ((List.replicate n strand).map cod).sum = n),
    P (picture (List.replicate n strand) 0 hn hm)
  cup : ∀ {a b n m : ℕ} (hn : a + DottedTLGen.cup.dom + b = n)
    (hm : a + DottedTLGen.cup.cod + b = m), P (genPicture .cup a b hn hm)
  cap : ∀ {a b n m : ℕ} (hn : a + DottedTLGen.cap.dom + b = n)
    (hm : a + DottedTLGen.cap.cod + b = m), P (genPicture .cap a b hn hm)

/-- Pictures of pieces which look the same upside down. -/
theorem flip_picture {L L' : List Block} {n m : ℕ} {hn : (L.map dom).sum = n}
    {hm : (L.map cod).sum = m} {hm' : (L'.map dom).sum = m} {hn' : (L'.map cod).sum = n}
    (h : ∀ t, SameSlice L' L 0 t 0 (1 - t)) :
    (picture L 0 hn hm).flip = picture L' 0 hm' hn' := by
  refine Picture.ext (ext fun p => ?_)
  change p.re - 1 / 2 ∈ slice L 0 (1 - p.im) ↔ p.re - 1 / 2 ∈ slice L' 0 p.im
  rw [(h p.im).2]

/-- The property may be tested upside down. -/
theorem IsInductive.flip {P : ∀ {n m : ℕ}, Picture n m → Prop} (h : IsInductive P) :
    IsInductive fun {n m} (α : Picture n m) => P α.flip where
  isotopy {n m α β Θ} hΘ hαβ hβ := by
    have hinj : Injective mirror := LeftInverse.injective mirror_mirror
    have hm : ∀ p, mirror p ∈ halfSlab ↔ p ∈ halfSlab := fun p => by
      simp only [halfSlab, mirror, mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    obtain ⟨R, hR, hRΘ⟩ := hΘ.exists_conj (φ := mirror) (G := halfSlab)
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
      contDiff_mirror.contDiffOn hinj.injOn fun p _ => bijective_fderiv_mirror p
    have hR' : IsSupportedFamily halfSlab R := hR.mono (by
      rintro _ ⟨p, hp, rfl⟩
      exact (hm p).2 hp)
    refine h.isotopy hR' ?_ hβ
    have hΘm : ∀ p, Θ 1 p ∈ β.carrier ↔ p ∈ α.carrier := fun p => by
      rw [← hαβ, (hΘ.bijective 1).1.mem_set_image]
    have key : ∀ p, R 1 p ∈ β.flip.carrier ↔ p ∈ α.flip.carrier := fun p => by
      by_cases hp : p ∈ halfSlab
      · have h1 := hRΘ 1 (mirror p) ((hm p).2 hp)
        rw [mirror_mirror] at h1
        rw [h1, mem_flip, mirror_mirror, hΘm, mem_flip]
      · rw [hR'.eq_of_notMem 1 hp, mem_flip, mem_flip, ← hΘm (mirror p),
          hΘ.eq_of_notMem 1 fun h1 => hp ((hm p).1 h1)]
    ext q
    obtain ⟨p, rfl⟩ := (hR'.bijective 1).2 q
    rw [(hR'.bijective 1).1.mem_set_image, key]
  cut {n m l α β γ c δ} hc0 hc1 hδ hβ hβ' hγ hγ' h1 h2 := by
    have him : ∀ p, (mirror p).im = 1 - p.im := fun p => rfl
    exact h.cut (α := α.flip) (β := γ.flip) (γ := β.flip) (c := 1 - c) (δ := δ) (by linarith)
      (by linarith) hδ (fun p hp => hγ (mirror p) (by rw [him]; linarith))
      (fun p hp => hγ' (mirror p) (by rw [him]; linarith))
      (fun p hp => hβ (mirror p) (by rw [him]; linarith))
      (fun p hp => hβ' (mirror p) (by rw [him]; linarith)) h2 h1
  strands n hn hm := by
    rw [flip_picture (hm' := hn) (hn' := hm) fun t => sameSlice_replicate n 0 t 0 (1 - t)]
    exact h.strands n _ _
  cup {a b n m} hn hm := by
    rw [show (genPicture .cup a b hn hm).flip = genPicture .cap a b hm hn from
      flip_picture fun t => (sameSlice_cap t).layer a b]
    exact h.cap _ _
  cap {a b n m} hn hm := by
    rw [show (genPicture .cap a b hn hm).flip = genPicture .cup a b hm hn from
      flip_picture fun t => (sameSlice_cup t).layer a b]
    exact h.cup _ _

/-- The radii that slide to the natural numbers but `a + 1` and `a + 2`. -/
theorem exists_slide_eq_iff {a m : ℕ} (ha : a ≤ m) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (r : ℝ) :
    (∃ k < m + 2, k ≠ a ∧ k ≠ a + 1 ∧ slide a w r = k + 1) ↔
      ∃ k < m, r = if k < a then (k : ℝ) + 1 else k + 3 - 2 * w := by
  have h1 : ∀ k : ℕ, k < a → slide a w (k + 1) = k + 1 := fun k hk => slide_of_le w (by
    have : (k + 1 : ℝ) ≤ a := by exact_mod_cast hk
    linarith)
  have h2 : ∀ k : ℕ, a ≤ k → slide a w (k + 3 - 2 * w) = k + 3 := fun k hk => by
    have : (a : ℝ) ≤ k := by exact_mod_cast hk
    rw [slide_of_ge w (by linarith)]
    ring
  constructor
  · rintro ⟨k, hk, h3, h4, h5⟩
    rcases lt_or_ge k a with h6 | h6
    · exact ⟨k, by omega, by
        rw [if_pos h6]
        exact (bijective_slide hw0).1 (h5.trans (h1 k h6).symm)⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      refine ⟨j, by omega, ?_⟩
      rw [if_neg (by omega)]
      refine (bijective_slide hw0).1 (h5.trans ?_)
      rw [h2 j (by omega)]
      push_cast
      ring
  · rintro ⟨k, hk, rfl⟩
    split_ifs with h3
    · exact ⟨k, by omega, by omega, by omega, h1 k h3⟩
    · refine ⟨k + 2, by omega, by omega, by omega, ?_⟩
      rw [h2 k (by omega)]
      push_cast
      ring

/-- A strand that turns up between the levels `t₀` and `t₁`, and `m` graphs, which make room for it
between the levels `c₀` and `t₀`, form a picture.  The ends of its arcs do not depend on the
choices. -/
theorem exists_isArcs_cup {a m : ℕ} (ha : a ≤ m) {w v : ℝ → ℝ} {c₀ t₀ t₁ : ℝ}
    (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1) (hc₀ : 0 < c₀) (hct : c₀ < t₀)
    (ht₁ : t₁ < 1) (hwl : ∀ t ≤ c₀, w t = 1) (hwr : ∀ t, t₀ ≤ t → w t = 0) (hv : ContDiff ℝ ∞ v)
    (hneg : ∀ t < t₀, v t < 0) (hpos : ∀ t, t₀ < t → 0 < v t) (hle : ∀ t, v t ≤ 1 / 4)
    (heq : ∀ t, t₁ ≤ t → v t = 1 / 4) (hd : 0 < deriv v t₀) :
    ∃ (γ : Picture m (m + 2)) (G : Option (Fin m) → Set ℂ), γ.IsArcs G
      (fun o => o.elim (true, (a : ℝ) + 1) fun k => (false, (k : ℝ) + 1))
      (fun o => o.elim (true, (a : ℝ) + 2) fun k =>
        (true, if (k : ℕ) < a then (k : ℝ) + 1 else k + 3)) ∧
      ∀ p, p ∈ γ.carrier ↔ (∃ k < m, p.re = if k < a then (k : ℝ) + 1 else k + 3 - 2 * w p.im) ∨
        p ∈ turn (fun _ => a + 3 / 2) v := by
  set u : ℕ → ℝ → ℝ := fun k t => if k < a then (k : ℝ) + 1 else k + 3 - 2 * w t with hu
  have huc : ∀ k, ContDiff ℝ ∞ (u k) := fun k => by
    by_cases h : k < a
    · simp only [hu, if_pos h]
      exact contDiff_const
    · simp only [hu, if_neg h]
      exact contDiff_const.sub (contDiff_const.mul hw)
  have hult : ∀ i j t, i < j → u i t < u j t := fun i j t hij => by
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    simp only [hu]
    split_ifs with h2 h3 h3
    · linarith
    · linarith [hw1 t]
    · omega
    · linarith
  have hu1 : ∀ (k : ℕ) (t : ℝ), (k : ℝ) + 1 ≤ u k t ∧ u k t ≤ k + 3 := fun k t => by
    simp only [hu]
    split_ifs
    · constructor <;> linarith
    · constructor <;> linarith [hw0 t, hw1 t]
  have ht₀ : 0 < t₀ := hc₀.trans hct
  have h01 : t₀ < 1 := by
    by_contra! h1
    linarith [hneg t₁ (by linarith), heq t₁ le_rfl]
  -- the strand and the graphs do not meet
  have hturn : ∀ p ∈ turn (fun _ => (a : ℝ) + 3 / 2) v, t₀ ≤ p.im ∧ (a : ℝ) + 1 ≤ p.re ∧
      p.re ≤ a + 2 := fun p hp => by
    have h1 : (p.re - (a + 3 / 2)) ^ 2 = v p.im := hp
    have h2 := hle p.im
    refine ⟨?_, by nlinarith, by nlinarith⟩
    by_contra! h3
    linarith [hneg _ h3, sq_nonneg (p.re - (a + 3 / 2))]
  have huout : ∀ k t, t₀ ≤ t → u k t ≤ a ∨ (a : ℝ) + 3 ≤ u k t := fun k t ht => by
    simp only [hu]
    split_ifs with h1
    · have : (k : ℝ) + 1 ≤ a := by exact_mod_cast h1
      exact Or.inl this
    · have : (a : ℝ) ≤ k := by exact_mod_cast not_lt.1 h1
      rw [hwr t ht]
      exact Or.inr (by linarith)
  let G : Option (Fin m) → Set ℂ := fun o => o.elim (turn (fun _ => (a : ℝ) + 3 / 2) v)
    fun k => {p | p.re = u k p.im}
  set f : Option (Fin m) → Bool × ℝ := fun o => o.elim (true, (a : ℝ) + 1)
    fun k => (false, (k : ℝ) + 1) with hf
  set f' : Option (Fin m) → Bool × ℝ := fun o => o.elim (true, (a : ℝ) + 2)
    fun k => (true, if (k : ℕ) < a then (k : ℝ) + 1 else k + 3) with hf'
  have hG : ∀ o, IsArc (G o) (f o) (f' o) := by
    rintro (_ | k)
    · have h1 := isArc_turn (c := (a : ℝ) + 3 / 2) (by
        have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
        linarith) ht₀ ht₁ hv hneg hpos hle heq hd
      rw [show (a : ℝ) + 3 / 2 - 1 / 2 = a + 1 by ring,
        show (a : ℝ) + 3 / 2 + 1 / 2 = a + 2 by ring] at h1
      exact h1
    · refine isArc_graph (huc k) (ε := min c₀ (1 - t₀)) (a := 1) (b := k + 3)
        (lt_min hc₀ (by linarith)) (fun t ht => ?_) (fun t ht => ?_) one_pos (fun t => ?_)
        fun t => (hu1 k t).2
      · simp only [hu, hwl t (ht.le.trans (min_le_left _ _))]
        split_ifs
        · rfl
        · ring
      · simp only [hu, hwr t (by linarith [min_le_right c₀ (1 - t₀)])]
        split_ifs
        · rfl
        · ring
      · have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
        linarith [(hu1 k t).1]
  have hGd : Pairwise (Disjoint on G) := by
    have h1 : ∀ k : Fin m, Disjoint (G none) (G (some k)) := fun k =>
      disjoint_left.2 fun p hp hpk => by
        obtain ⟨h2, h3, h4⟩ := hturn p hp
        have h5 : p.re = u k p.im := hpk
        rcases huout k _ h2 with h6 | h6 <;> linarith
    rintro (_ | k) (_ | j) hkj
    · exact absurd rfl hkj
    · exact h1 j
    · exact (h1 k).symm
    · refine disjoint_left.2 fun p (hp : p.re = u k p.im) (hpj : p.re = u j p.im) => ?_
      rcases lt_trichotomy (k : ℕ) j with h2 | h2 | h2
      · linarith [hult k j p.im h2]
      · exact hkj (congrArg some (Fin.ext h2))
      · linarith [hult j k p.im h2]
  obtain ⟨γ, hγ⟩ := exists_picture hG hGd (n := m) (m := m + 2)
    (fun r => by
      constructor
      · rintro ⟨_ | k, hk⟩
        · simp [f, f'] at hk
        · simp only [f, f', Option.elim_some, Prod.mk.injEq, true_and, Bool.false_eq_true,
            false_and, or_false] at hk
          exact ⟨k, k.2, hk⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨some ⟨k, hk⟩, Or.inl rfl⟩)
    (fun r => by
      constructor
      · rintro ⟨_ | k, hk⟩
        · simp only [f, f', Option.elim_none, Prod.mk.injEq, true_and] at hk
          rcases hk with rfl | rfl
          · exact ⟨a, by omega, rfl⟩
          · refine ⟨a + 1, by omega, ?_⟩
            push_cast
            ring
        · simp only [f, f', Option.elim_some, Prod.mk.injEq, true_and, Bool.true_eq_false,
            false_and, false_or] at hk
          subst hk
          split_ifs
          · exact ⟨k, by omega, rfl⟩
          · refine ⟨k + 2, by omega, ?_⟩
            push_cast
            ring
      · rintro ⟨k, hk, rfl⟩
        rcases lt_or_ge k a with h1 | h1
        · exact ⟨some ⟨k, by omega⟩, Or.inr (by simp [f', h1])⟩
        · rcases eq_or_ne k a with rfl | h2
          · exact ⟨none, Or.inl rfl⟩
          · rcases eq_or_ne k (a + 1) with rfl | h3
            · refine ⟨none, Or.inr ?_⟩
              simp only [f', Option.elim_none, Prod.mk.injEq, true_and]
              push_cast
              ring
            · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
              refine ⟨some ⟨j, by omega⟩, Or.inr ?_⟩
              simp only [f', Option.elim_some, Prod.mk.injEq, true_and,
                if_neg (show ¬ j < a by omega)]
              push_cast
              ring)
  refine ⟨γ, G, ⟨hG, ?_, hGd, hγ.symm⟩, fun p => ?_⟩
  · rintro (_ | k) h1
    · simp [hf, hf'] at h1
    · simp [hf, hf'] at h1
  · rw [hγ, mem_iUnion, or_comm]
    constructor
    · rintro ⟨_ | k, hk⟩
      · exact Or.inl hk
      · exact Or.inr ⟨k, k.2, hk⟩
    · rintro (hk | ⟨k, hk, hp⟩)
      · exact ⟨none, hk⟩
      · exact ⟨some ⟨k, hk⟩, hp⟩

/-- A strand that turns up, and `m` graphs, which make room for it, have the property. -/
theorem IsInductive.exists_cup {P : ∀ {n m : ℕ}, Picture n m → Prop} (hP : IsInductive P)
    {a m : ℕ} (ha : a ≤ m) {w v : ℝ → ℝ} {c₀ t₀ t₁ : ℝ}
    (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1) (hc₀ : 0 < c₀) (hct : c₀ < t₀)
    (ht₁ : t₁ < 1) (hwl : ∀ t ≤ c₀, w t = 1) (hwr : ∀ t, t₀ ≤ t → w t = 0) (hv : ContDiff ℝ ∞ v)
    (hneg : ∀ t < t₀, v t < 0) (hpos : ∀ t, t₀ < t → 0 < v t) (hle : ∀ t, v t ≤ 1 / 4)
    (heq : ∀ t, t₁ ≤ t → v t = 1 / 4) (hd : 0 < deriv v t₀) :
    ∃ γ : Picture m (m + 2), P γ ∧ ∀ p, p ∈ γ.carrier ↔
      (∃ k < m, p.re = if k < a then (k : ℝ) + 1 else k + 3 - 2 * w p.im) ∨
        p ∈ turn (fun _ => a + 3 / 2) v := by
  obtain ⟨γ, G, hG, hγ⟩ :=
    exists_isArcs_cup ha hw hw0 hw1 hc₀ hct ht₁ hwl hwr hv hneg hpos hle heq hd
  obtain ⟨γ', G', hG', hγ'⟩ := exists_isArcs_cup ha (w := fun t => 1 - cupWidth t) (v := cupSq)
    (c₀ := 1 / 8) (t₀ := 1 / 2) (t₁ := 9 / 16) (contDiff_const.sub contDiff_cupWidth)
    (fun t => sub_nonneg.2 (Real.smoothTransition.le_one _))
    (fun t => sub_le_self _ (Real.smoothTransition.nonneg _)) (by norm_num) (by norm_num)
    (by norm_num) (fun t ht => by simp only [cupWidth_of_le ht, sub_zero])
    (fun t ht => by simp only [cupWidth_of_ge (show 1 / 4 ≤ t by linarith), sub_self])
    contDiff_cupSq (fun t ht => by
      rw [cupSq_of_le (by linarith)]
      linarith) (fun t => cupSq_pos) cupSq_le (fun t => cupSq_of_ge)
    (hasDerivAt_cupSq.deriv ▸ four_pos)
  obtain ⟨Θ, hΘ, hΘγ⟩ := hG.exists_isotopy hG'
  refine ⟨γ, hP.isotopy hΘ hΘγ ?_, hγ⟩
  have h1 : a + DottedTLGen.cup.dom + (m - a) = m := by
    change a + 0 + (m - a) = m
    omega
  have h2 : a + DottedTLGen.cup.cod + (m - a) = m + 2 := by
    change a + 2 + (m - a) = m + 2
    omega
  rw [show γ' = genPicture .cup a (m - a) h1 h2 from Picture.ext (ext fun p =>
    (hγ' p).trans (mem_genPicture_cup h1 h2 p).symm)]
  exact hP.cup h1 h2

/-- A smooth function which rises from `0` to `1` between two levels. -/
theorem exists_rise {x y : ℝ} (h : x < y) : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ t, 0 ≤ w t) ∧
    (∀ t, w t ≤ 1) ∧ (∀ t ≤ x, w t = 0) ∧ ∀ t, y ≤ t → w t = 1 := by
  have hxy : 0 < y - x := sub_pos.2 h
  refine ⟨fun t => Real.smoothTransition ((t - x) / (y - x)), Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _), fun t => Real.smoothTransition.nonneg _,
    fun t => Real.smoothTransition.le_one _, fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hxy.le), fun t ht =>
        Real.smoothTransition.one_of_one_le ((one_le_div hxy).2 (by linarith))⟩

/-- **Two neighbouring upper ends of one arc** are pulled into the collar. -/
theorem IsArcs.of_cup {P : ∀ {n m : ℕ}, Picture n m → Prop} (hP : IsInductive P) {n m : ℕ}
    {α : Picture n (m + 2)} {ι : Type} [Finite ι] {K : ι → Set ℂ} {e e' : ι → Bool × ℝ}
    (h : α.IsArcs K e e') {i₀ : ι} {a : ℕ} (ha : a ≤ m) (hi : e i₀ = (true, (a : ℝ) + 1))
    (hi' : e' i₀ = (true, (a : ℝ) + 2))
    (ih : ∀ (β : Picture n m) (L : {i // i ≠ i₀} → Set ℂ) (f f' : {i // i ≠ i₀} → Bool × ℝ),
      β.IsArcs L f f' → P β) : P α := by
  classical
  obtain ⟨ε, hε, hε1, hc⟩ := exists_common_collar h.isArc
  -- the levels
  set u : ℝ := ε / 10 with hu
  set s : ℝ → ℝ := fun k => 1 - ε + k * u with hs
  have hu0 : 0 < u := by positivity
  have hs0 : ∀ k, 0 < k → 1 - ε < s k := fun k hk => by
    simp only [hs]
    linarith [mul_pos hk hu0]
  have hsm : ∀ j k, j < k → s j < s k := fun j k hjk => by
    simp only [hs]
    linarith [mul_lt_mul_of_pos_right hjk hu0]
  have hs9 : s 9 = 1 - u := by
    simp only [hs, hu]
    ring
  obtain ⟨w₁, hw₁, hw₁0, hw₁1, hw₁l, hw₁r⟩ := exists_rise (hsm 1 2 (by norm_num))
  obtain ⟨w₂, hw₂, hw₂0, hw₂1, hw₂l, hw₂r⟩ := exists_rise (hsm 6 7 (by norm_num))
  obtain ⟨v, hv, hneg, hpos, hle, heq, hd⟩ := exists_turnProfile (hsm 8 9 (by norm_num))
  set w₃ : ℝ → ℝ := fun t => 1 - w₂ t with hw₃
  set w : ℝ → ℝ := fun t => w₁ t * w₃ t with hw
  have hw₃c : ContDiff ℝ ∞ w₃ := contDiff_const.sub hw₂
  have hw₃0 : ∀ t, 0 ≤ w₃ t := fun t => sub_nonneg.2 (hw₂1 t)
  have hw₃1 : ∀ t, w₃ t ≤ 1 := fun t => sub_le_self _ (hw₂0 t)
  have hwc : ContDiff ℝ ∞ w := hw₁.mul hw₃c
  have hw0 : ∀ t, 0 ≤ w t := fun t => mul_nonneg (hw₁0 t) (hw₃0 t)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hs1 : u ≤ s 1 := by
    simp only [hs]
    linarith
  have hlow : ∀ t < u, w₁ t = 0 := fun t ht => hw₁l t (ht.le.trans hs1)
  -- the new strand
  obtain ⟨γ, hγ, hγc⟩ := hP.exists_cup ha hw₃c hw₃0 hw₃1
    (hu0.trans_le (hs1.trans (hsm 1 6 (by norm_num)).le)) (hsm 6 8 (by norm_num)) (by linarith)
    (fun t ht => by simp only [hw₃, hw₂l t ht, sub_zero])
    (fun t ht => by simp only [hw₃, hw₂r t ((hsm 7 8 (by norm_num)).le.trans ht), sub_self])
    hv hneg hpos hle heq hd
  set T := turn (fun _ => (a : ℝ) + 3 / 2) v with hT
  have hT0 : ∀ p ∈ T, s 8 ≤ p.im := fun p hp => by
    by_contra! h1
    have h2 : (p.re - (a + 3 / 2)) ^ 2 = v p.im := hp
    linarith [hneg _ h1, sq_nonneg (p.re - (a + 3 / 2))]
  -- the other arcs near the upper edge
  have hK : ∀ p : ℂ, 1 - ε < p.im → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ((∃ i : {i // i ≠ i₀}, (⟨slide a x p.re, p.im⟩ : ℂ) ∈ K i) ↔
        ∃ k < m, p.re = if k < a then (k : ℝ) + 1 else k + 3 - 2 * x) := fun p hp x h0 h1 => by
    rw [← exists_slide_eq_iff ha h0 h1, ← h.top_ne hi hi']
    exact exists_congr fun i => (hc i ⟨slide a x p.re, p.im⟩).2 hp
  -- the isotopic picture
  let K' : ι → Set ℂ := fun i => if i = i₀ then T else slideMap a w ⁻¹' K i
  have hK'0 : K' i₀ = T := if_pos rfl
  have hK' : ∀ i, i ≠ i₀ → K' i = slideMap a w ⁻¹' K i := fun i hi => if_neg hi
  have harc : ∀ i, IsArc (K' i) (e i) (e' i) := fun i => by
    rcases eq_or_ne i i₀ with rfl | hii
    · have h1 := isArc_turn (c := (a : ℝ) + 3 / 2) (by linarith)
        (hu0.trans_le (hs1.trans (hsm 1 8 (by norm_num)).le)) (by linarith) hv hneg hpos hle heq hd
      rw [show (a : ℝ) + 3 / 2 - 1 / 2 = a + 1 by ring,
        show (a : ℝ) + 3 / 2 + 1 / 2 = a + 2 by ring, ← hi, ← hi', ← hT, ← hK'0] at h1
      exact h1
    · rw [hK' i hii]
      refine (h.isArc i).slide hwc hw0 ha0 (w₁ := 0) hu0
        (fun t ht => by simp only [hw, hlow t ht, zero_mul]) (fun t ht => ?_) ?_ ?_
      · have h1 : s 7 ≤ t := by linarith [hsm 7 9 (by norm_num)]
        simp only [hw, hw₃, hw₂r t h1, sub_self, mul_zero]
      · simp [slide_zero]
      · simp [slide_zero]
  have hKd : Pairwise (Disjoint on K') := by
    have h1 : ∀ i, i ≠ i₀ → Disjoint (K' i₀) (K' i) := fun i hii => by
      rw [hK'0, hK' i hii]
      refine disjoint_left.2 fun p hp hpi => ?_
      have h1 := hT0 p hp
      have h2 : w p.im = 0 := by
        simp only [hw, hw₃, hw₂r _ ((hsm 7 8 (by norm_num)).le.trans h1), sub_self, mul_zero]
      obtain ⟨k, -, hk⟩ := (hK p ((hs0 8 (by norm_num)).trans_le h1) 0 le_rfl zero_le_one).1
        ⟨⟨i, hii⟩, by rwa [mem_preimage, slideMap, h2] at hpi⟩
      have h3 : (p.re - (a + 3 / 2)) ^ 2 = v p.im := hp
      have h4 := hle p.im
      split_ifs at hk with h5
      · have h6 : (k : ℝ) + 1 ≤ a := by exact_mod_cast h5
        nlinarith
      · have h6 : (a : ℝ) ≤ k := by exact_mod_cast not_lt.1 h5
        nlinarith
    intro i j hij
    rcases eq_or_ne i i₀ with rfl | hii
    · exact h1 j hij.symm
    · rcases eq_or_ne j i₀ with rfl | hjj
      · exact (h1 i hii).symm
      · change Disjoint (K' i) (K' j)
        rw [hK' i hii, hK' j hjj]
        exact (h.disjoint hij).preimage _
  obtain ⟨α', hα'⟩ := exists_picture harc hKd h.bot h.top
  have hα'm : ∀ p, p ∈ α'.carrier ↔
      (∃ i : {i // i ≠ i₀}, slideMap a w p ∈ K i) ∨ p ∈ T := fun p => by
    rw [hα', mem_iUnion]
    constructor
    · rintro ⟨i, hp⟩
      rcases eq_or_ne i i₀ with rfl | hii
      · exact Or.inr (hK'0 ▸ hp)
      · exact Or.inl ⟨⟨i, hii⟩, by rwa [hK' i hii] at hp⟩
    · rintro (⟨i, hp⟩ | hp)
      · exact ⟨i, by rwa [hK' i i.2]⟩
      · exact ⟨i₀, hK'0.symm ▸ hp⟩
  obtain ⟨Θ, hΘ, hΘα⟩ := h.exists_isotopy ⟨harc, h.ne, hKd, hα'.symm⟩
  refine hP.isotopy hΘ hΘα ?_
  -- the lower part
  have hf : ∀ d : Bool × ℝ, ∃ f : Bool × ℝ, d = (f.1, slide a (if f.1 then 1 else 0) f.2) :=
    fun d => by
      obtain ⟨r, hr⟩ := (bijective_slide (a := (a : ℝ)) (w := if d.1 then 1 else 0)
        (by split_ifs <;> norm_num)).2 d.2
      exact ⟨(d.1, r), Prod.ext rfl hr.symm⟩
  choose f hf using hf
  have hfr : ∀ (d : Bool × ℝ) (x : Bool) (r : ℝ),
      (x, r) = f d ↔ (x, slide a (if x then 1 else 0) r) = d := fun d x r => by
    constructor
    · intro h1
      have := hf d
      rw [← h1] at this
      exact this.symm
    · intro h1
      have h2 := (hf d).symm.trans h1.symm
      have h3 : (f d).1 = x := congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      simp only [h3] at h4
      exact Prod.ext h3.symm ((bijective_slide (by split_ifs <;> norm_num)).1 h4).symm
  have hL : ∀ i : {i // i ≠ i₀}, IsArc (slideMap a w₁ ⁻¹' K i) (f (e i)) (f (e' i)) := fun i =>
    (h.isArc i).slide hw₁ hw₁0 ha0 (w₁ := 1) hu0 hlow (fun t ht => hw₁r t
      (by linarith [hsm 2 9 (by norm_num)])) (hf _) (hf _)
  have hLd : Pairwise (Disjoint on fun i : {i // i ≠ i₀} => slideMap a w₁ ⁻¹' K i) :=
    fun i j hij => (h.disjoint fun h1 => hij (Subtype.ext h1)).preimage _
  have hone : ∀ k : ℕ, (if k < a then (k : ℝ) + 1 else k + 3 - 2 * 1) = k + 1 := fun k => by
    split_ifs
    · rfl
    · ring
  obtain ⟨β, hβ⟩ := exists_picture hL hLd (n := n) (m := m)
    (fun r => by
      simp only [hfr, Bool.false_eq_true, if_false, slide_zero]
      rw [← h.bot r]
      refine ⟨fun ⟨i, hr⟩ => ⟨i, hr⟩, fun ⟨i, hr⟩ => ⟨⟨i, ?_⟩, hr⟩⟩
      rintro rfl
      rw [hi, hi'] at hr
      simp at hr)
    (fun r => by
      simp only [hfr, if_true]
      rw [h.top_ne hi hi', exists_slide_eq_iff ha zero_le_one le_rfl]
      simp only [hone])
  have hβm : ∀ p, p ∈ β.carrier ↔ ∃ i : {i // i ≠ i₀}, slideMap a w₁ p ∈ K i := fun p => by
    rw [hβ, mem_iUnion]
    rfl
  have hs3 : s 4 - u = s 3 := by
    simp only [hs]
    ring
  have hs5 : s 4 + u = s 5 := by
    simp only [hs]
    ring
  have h34 := hsm 3 9 (by norm_num)
  have h56 := hsm 5 6 (by norm_num)
  have h58 := hsm 5 8 (by norm_num)
  have h23 := hsm 2 3 (by norm_num)
  have hup : ∀ p : ℂ, s 3 < p.im → (p ∈ α'.carrier ↔ p ∈ γ.carrier) := fun p hp => by
    have h1 : w p.im = w₃ p.im := by simp only [hw, hw₁r _ (h23.le.trans hp.le), one_mul]
    rw [hα'm, hγc, slideMap, h1, hK p ((hs0 3 (by norm_num)).trans hp) _ (hw₃0 _) (hw₃1 _)]
  refine hP.cut (β := β) (γ := γ) (c := s 4) (δ := u) (by linarith) (by linarith) hu0
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => (hup p (hs3 ▸ hp)).symm) (fun p hp => ?_)
    (ih β _ _ _ ⟨hL, fun i h1 => h.ne i ?_, hLd, hβ.symm⟩) hγ
  · rw [hs5] at hp
    have h1 : w p.im = w₁ p.im := by
      simp only [hw, hw₃, hw₂l _ (hp.le.trans h56.le), sub_zero, mul_one]
    rw [hβm, hα'm, slideMap, slideMap, h1,
      or_iff_left fun h2 => (h58.trans_le (hT0 p h2)).not_gt hp]
  · rw [hs3] at hp
    rw [hβm, slideMap, hw₁r _ (h23.le.trans hp.le), hK p ((hs0 3 (by norm_num)).trans hp) 1
      zero_le_one le_rfl]
    simp only [hone]
  · rw [hs5] at hp
    rw [hγc, or_iff_left fun h2 => (h58.trans_le (hT0 p h2)).not_gt hp, hw₃]
    simp only [hw₂l _ (hp.le.trans h56.le), sub_zero, hone]
  · rw [hf (e i), h1, ← hf]

namespace IsArcs

variable {P : ∀ {n m : ℕ}, Picture n m → Prop} {n m : ℕ} {α : Picture n m} {ι : Type} [Finite ι]
  {K : ι → Set ℂ} {e e' : ι → Bool × ℝ}

/-- If an arc returns to the upper edge, one with neighbouring ends does. -/
theorem of_upper (h : α.IsArcs K e e') (hP : IsInductive P)
    (hi : ∃ i, (e i).1 = true ∧ (e' i).1 = true)
    (ih : ∀ (i₀ : ι) {n m : ℕ} (β : Picture n m) (L : {i // i ≠ i₀} → Set ℂ)
      (f f' : {i // i ≠ i₀} → Bool × ℝ), β.IsArcs L f f' → P β) : P α := by
  classical
  wlog hle : ∀ i, (e i).2 ≤ (e' i).2 generalizing e e'
  · refine this (h.swap fun i => (e' i).2 < (e i).2) ?_ fun i => ?_
    · obtain ⟨i, h1, h2⟩ := hi
      exact ⟨i, by split_ifs <;> assumption, by split_ifs <;> assumption⟩
    · split_ifs with h1
      · exact h1.le
      · exact not_lt.1 h1
  obtain ⟨i₀, ⟨h1, h2⟩, hmin⟩ := exists_min_image {i | (e i).1 = true ∧ (e' i).1 = true}
    (fun i => (e' i).2 - (e i).2) (toFinite _) hi
  obtain ⟨a, ha, h3⟩ := (h.top (e i₀).2).1 ⟨i₀, Or.inl (Prod.ext h1.symm rfl)⟩
  obtain ⟨b, hb, h4⟩ := (h.top (e' i₀).2).1 ⟨i₀, Or.inr (Prod.ext h2.symm rfl)⟩
  have hi₀ : e i₀ = (true, (a : ℝ) + 1) := Prod.ext h1 h3
  have hi₀' : e' i₀ = (true, (b : ℝ) + 1) := Prod.ext h2 h4
  have hab : a < b := by
    have h5 := hle i₀
    rw [h3, h4, add_le_add_iff_right, Nat.cast_le] at h5
    refine lt_of_le_of_ne h5 ?_
    rintro rfl
    exact h.ne i₀ (hi₀.trans hi₀'.symm)
  obtain rfl : b = a + 1 := by
    by_contra h5
    have h6 : (a + 1 : ℕ) < (b : ℝ) := by exact_mod_cast (show a + 1 < b by omega)
    obtain ⟨j, hj⟩ := (h.top (((a + 1 : ℕ) : ℝ) + 1)).2 ⟨a + 1, by omega, rfl⟩
    have h7 : ((a + 1 : ℕ) : ℝ) + 1 ∈ Ioo ((a : ℝ) + 1) (b + 1) :=
      ⟨by push_cast; linarith, by linarith⟩
    obtain ⟨h8, h8'⟩ := h.mem_Ioo_of_mem_Ioo hi₀ hi₀' h7 hj (Or.inl rfl)
    obtain ⟨h9, h9'⟩ := h.mem_Ioo_of_mem_Ioo hi₀ hi₀' h7 hj (Or.inr rfl)
    have h10 := hmin j ⟨h8, h9⟩
    simp only [h3, h4] at h10
    linarith [h8'.1, h9'.2]
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine h.of_cup hP (by omega) hi₀ (hi₀'.trans ?_) (ih i₀)
  push_cast
  ring_nf

/-- If all arcs join the lower edge to the upper one, the picture is isotopic to vertical
strands. -/
theorem of_ne (h : α.IsArcs K e e') (hP : IsInductive P) (hne : ∀ i, (e i).1 ≠ (e' i).1) :
    P α := by
  wlog h0 : ∀ i, (e i).1 = false generalizing e e'
  · refine this (h.swap fun i => (e i).1 = true) (fun i => ?_) fun i => ?_
    · split_ifs
      · exact (hne i).symm
      · exact hne i
    · split_ifs with h1
      · exact Bool.eq_false_iff.2 fun h2 => hne i (h1.trans h2.symm)
      · exact Bool.eq_false_iff.2 h1
  have h1 : ∀ i, (e' i).1 = true := fun i =>
    Bool.eq_true_of_not_eq_false fun h2 => hne i ((h0 i).trans h2.symm)
  choose k hkn hk using fun i => (h.bot (e i).2).1 ⟨i, Or.inl (Prod.ext (h0 i).symm rfl)⟩
  choose l hlm hl using fun i => (h.top (e' i).2).1 ⟨i, Or.inr (Prod.ext (h1 i).symm rfl)⟩
  have he : ∀ i, e i = (false, (k i : ℝ) + 1) := fun i => Prod.ext (h0 i) (hk i)
  have he' : ∀ i, e' i = (true, (l i : ℝ) + 1) := fun i => Prod.ext (h1 i) (hl i)
  have hkl : ∀ i j, k i < k j → l i < l j := fun i j hij => by
    have h2 := h.lt_of_lt (he i) (he' i) (he j) (he' j) (by
      rwa [add_lt_add_iff_right, Nat.cast_lt])
    rwa [add_lt_add_iff_right, Nat.cast_lt] at h2
  -- the radii at the upper edge as a function of those at the lower edge
  have hsur : ∀ x : Fin n, ∃ i, k i = x := fun x => by
    obtain ⟨i, hi⟩ := (h.bot ((x : ℕ) + 1)).2 ⟨x, x.2, rfl⟩
    rw [he, he', Prod.mk.injEq, Prod.mk.injEq, add_left_inj, Nat.cast_inj] at hi
    exact ⟨i, (hi.resolve_right fun h => Bool.false_ne_true h.1).2.symm⟩
  choose g hg using hsur
  have hinj : ∀ i j, k i = k j → i = j := fun i j hij =>
    h.eq_of_end (Or.inl rfl) (Or.inl (by rw [he, he, hij]))
  have hgk : ∀ i, g ⟨k i, hkn i⟩ = i := fun i => hinj _ _ (hg _)
  have hmono : StrictMono fun x => l (g x) := fun x y hxy => hkl _ _ (by
    rw [hg, hg]
    exact hxy)
  have hrange : range (fun x => l (g x)) = range (Fin.val : Fin m → ℕ) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨l (g x), hlm _⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨i, hi⟩ := (h.top ((y : ℕ) + 1)).2 ⟨y, y.2, rfl⟩
      rw [he, he', Prod.mk.injEq, Prod.mk.injEq] at hi
      have h2 := add_right_cancel (hi.resolve_left fun h => Bool.false_ne_true h.1.symm).2
      refine ⟨⟨k i, hkn i⟩, ?_⟩
      simp only [hgk]
      exact_mod_cast h2.symm
  obtain rfl : n = m := by
    have h2 := Nat.card_range_of_injective hmono.injective
    rw [hrange, Nat.card_range_of_injective Fin.val_injective, Nat.card_fin, Nat.card_fin] at h2
    exact h2.symm
  have hlk : ∀ i, l i = k i := fun i => by
    have h2 := congrFun ((hmono.range_inj Fin.val_strictMono).1 hrange) ⟨k i, hkn i⟩
    simp only [hgk] at h2
    exact h2
  -- the vertical strands
  have hd : ((List.replicate n strand).map dom).sum = n := by simp [strand]
  have hc : ((List.replicate n strand).map cod).sum = n := by simp [strand]
  have hσ : (picture (List.replicate n strand) 0 hd hc).IsArcs
      (fun i => {p : ℂ | p.re = k i + 1}) e e' := by
    refine ⟨fun i => ?_, h.ne, fun i j hij => disjoint_left.2 fun p hi hj => hij (hinj i j ?_), ?_⟩
    · rw [he, he', hlk]
      exact isArc_graph contDiff_const one_pos (fun _ _ => rfl) (fun _ _ => rfl)
        (Nat.cast_add_one_pos (k i)) (fun _ => le_rfl) fun _ => le_rfl
    · exact_mod_cast add_right_cancel (hi.symm.trans hj)
    · ext p
      change p ∈ ⋃ i, {p : ℂ | p.re = k i + 1} ↔
        p.re - 1 / 2 ∈ slice (List.replicate n strand) 0 p.im
      rw [mem_iUnion, mem_slice_replicate_strand]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨k i, hkn i, by linarith [show p.re = k i + 1 from hi]⟩
      · rintro ⟨x, hx, hp⟩
        refine ⟨g ⟨x, hx⟩, ?_⟩
        rw [mem_ofPred_eq, hg]
        linarith
  obtain ⟨Θ, hΘ, hΘα⟩ := h.exists_isotopy hσ
  exact hP.isotopy hΘ hΘα (hP.strands n _ _)

/-- The induction principle for pictures that consist of arcs. -/
theorem induction (h : α.IsArcs K e e') (hP : IsInductive P) : P α := by
  obtain ⟨N, hN⟩ : ∃ N, Nat.card ι = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing n m ι with
  | _ N ih =>
    have ih' : ∀ (i₀ : ι) {n m : ℕ} (β : Picture n m) (L : {i // i ≠ i₀} → Set ℂ)
        (f f' : {i // i ≠ i₀} → Bool × ℝ), β.IsArcs L f f' → P β := fun i₀ n m β L f f' hβ =>
      ih _ (hN ▸ Finite.card_subtype_lt (x := i₀) (not_not.2 rfl)) hβ rfl
    by_cases h1 : ∃ i, (e i).1 = true ∧ (e' i).1 = true
    · exact h.of_upper hP h1 ih'
    by_cases h2 : ∃ i, (e i).1 = false ∧ (e' i).1 = false
    · obtain ⟨i, h3, h4⟩ := h2
      have := h.flip.of_upper hP.flip ⟨i, by simp [h3], by simp [h4]⟩
        fun i₀ n m β L f f' hβ => ih' i₀ β.flip _ _ _ hβ.flip
      rwa [flip_flip] at this
    · refine h.of_ne hP fun i h3 => ?_
      rcases h4 : (e i).1
      · exact h2 ⟨i, h4, h3 ▸ h4⟩
      · exact h1 ⟨i, h4, h3 ▸ h4⟩

end IsArcs

/-- **The induction principle for pictures without compact components.** -/
theorem IsInductive.induction {P : ∀ {n m : ℕ}, Picture n m → Prop} (hP : IsInductive P) {n m : ℕ}
    (α : Picture n m)
    (hα : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p)) : P α := by
  obtain ⟨ι, _, K, e, e', h1, h2, h3, h4⟩ := α.exists_arcs hα
  exact IsArcs.induction ⟨h1, h2, h3, h4⟩ hP

end Picture

end FurtherNotions.AnnularCobordism
