/-
The piece with standard walls in other surroundings is a foam.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Surroundings.Stars
import Canon.Lemmas.FloerLinks.RootValue.DiscBoundary
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.StandardWalls
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepStars

/-!
# The foam of a piece in other surroundings

The triangles of the piece and the cells over the segments of the new web that leave the set are
a foam between the new webs: the planes see the fans of the two collars, and off the planes every
vertex is lawful.  It has the pieces of the old foam over the set and walls outside.

## Main definitions

* `Surroundings.IsSurrounding.between`: the foam between the new webs.

## Main results

* `Surroundings.IsSurrounding.isRealizedBy_between`: it realises the piece over the set.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps.Surroundings

set_option maxSynthPendingDepth 3

/-- A side in a plane of a triangulation whose triangles there are the fans over a web has no
other along it. -/
theorem edgeShape_plane {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {label : Fin T → ℕ}
    {A : PlaneWeb} {fan : Fin A.numEdges × Fin 4 → Fin T} {a b : Fin A.numEdges → ℝ × ℝ}
    (hab : ∀ e, s(a e, b e) = s(A.tail e, A.head e)) {z z' : ℝ} (hz : z ≠ z')
    (hz01 : z = 0 ∨ z = 1)
    (hfan : ∀ e j, ∃ r, ∀ k, vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (vertex t k).2 = z → t ∈ range fan) {s : Fin T × Fin 3}
    (ht : (tail vertex s).2 = z) (hh : (head vertex s).2 = z) : EdgeShape vertex label s := by
  classical
  choose r hr using hfan
  have key : ∀ x : Fin T × Fin 3, (tail vertex x).2 = z → (head vertex x).2 = z →
      ∃ e, x = (fan (e, 0), r e 0) ∧ edge vertex x = s((a e, z), (b e, z)) := by
    intro x hxt hxh
    obtain ⟨⟨e, j⟩, he⟩ := hcover x.1 x.2 hxt
    obtain ⟨t, i⟩ := x
    dsimp only at he
    subst he
    obtain ⟨k, rfl⟩ : ∃ k, i = k + r e j := ⟨i - r e j, (sub_add_cancel _ _).symm⟩
    have h₀ : tail vertex (fan (e, j), k + r e j) = collarFan (a e) (b e) z z' j k := hr e j k
    have h₁ : head vertex (fan (e, j), k + r e j) = collarFan (a e) (b e) z z' j (k + 1) := by
      rw [← hr, show k + 1 + r e j = k + r e j + 1 by abel]
      rfl
    have e₀ := (congrArg Prod.snd h₀).symm.trans hxt
    have e₁ := (congrArg Prod.snd h₁).symm.trans hxh
    have hne : z' ≠ z := hz.symm
    have hmid : (z + z') / 2 ≠ z := fun q => hne (by linarith)
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by
      fin_cases j <;> fin_cases k <;> simp [collarFan, hne, hmid] at e₀ e₁ ⊢
    exact ⟨e, by rw [zero_add], congrArg₂ (fun u v => s(u, v)) h₀ h₁⟩
  obtain ⟨e, hse, hed⟩ := key s ht hh
  refine Or.inl ⟨Finset.card_eq_one.2 ⟨s, Finset.eq_singleton_iff_unique_mem.2
    ⟨self_mem_sidesAlong s, fun x hx => ?_⟩⟩, ?_⟩
  · have hxs : edge vertex x = edge vertex s := by simpa [sidesAlong] using hx
    have hlev : ∀ w ∈ edge vertex s, w.2 = z := fun w hw => by
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      exacts [ht, hh]
    rw [← hxs] at hlev
    obtain ⟨e', hxe, hxd⟩ :=
      key x (hlev _ (Sym2.mem_mk_left _ _)) (hlev _ (Sym2.mem_mk_right _ _))
    have he : Sym2.map Prod.fst (edge vertex x) = Sym2.map Prod.fst (edge vertex s) := by rw [hxs]
    rw [hxd, hed, Sym2.map_mk, Sym2.map_mk, hab, hab] at he
    obtain rfl : e' = e := A.eq_of_ends he
    rw [hxe, hse]
  · rcases hz01 with rfl | rfl
    exacts [Or.inl ⟨ht, hh⟩, Or.inr ⟨ht, hh⟩]

/-- A collar triangle over the set is over a segment that lies in it. -/
theorem ends_mem_of_fan {A : PlaneWeb} {U : Set (ℝ × ℝ)} (hU : StrictConvex ℝ U)
    (hA : IsArcEnd U A) {e : Fin A.numEdges} {a b : ℝ × ℝ}
    (hab : s(a, b) = s(A.tail e, A.head e)) {z z' : ℝ} {j : Fin 4}
    (hloc : ∀ m, (collarFan a b z z' j m).1 ∈ U) : A.tail e ∈ U ∧ A.head e ∈ U := by
  by_contra hin
  have hseg : ∀ m, (collarFan a b z z' j m).1 ∈ segment ℝ (A.tail e) (A.head e) := fun m => by
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact collarFan_mem_segment _ _ _ _ _ _
    · rw [segment_symm]; exact collarFan_mem_segment _ _ _ _ _ _
  have heq := eq_of_mem_outer hU hA (not_and_or.1 hin) (hseg 0) (hloc 0) (hseg 2) (hloc 2)
  obtain ⟨hmid, hend⟩ := collarFan_middle_end a b z z' j
  have hsum : (1 / 2 : ℝ) • (a + b) = A.segmentMiddle e := by
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, by rw [add_comm]; rfl]
  rw [hmid, hsum] at heq
  obtain ⟨g₁, g₂⟩ := A.segmentMiddle_ne e
  rcases hend with q | q <;> rw [q] at heq <;> rcases Sym2.eq_iff.1 hab with ⟨i, j'⟩ | ⟨i, j'⟩
  exacts [g₁ (heq.symm.trans i), g₂ (heq.symm.trans i), g₂ (heq.symm.trans j'),
    g₁ (heq.symm.trans j')]

namespace IsSurrounding

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {Δ Δ' : PlaneWeb}
  {G : FoamBetween Δ Δ} {ε ε' : ℝ} (h : IsSurrounding U W G Δ' ε ε')
include h

/-- **The collar below.** -/
theorem exists_lower_fan :
    ∃ fan : Fin Δ.numEdges × Fin 4 → Fin (size U W Δ ε ε'),
      (∀ e j, labelOf U W Δ ε ε' (fan (e, j)) = Δ.thickness e ∧
        ∃ r, ∀ k, vertexOf U W Δ ε ε' (fan (e, j)) (k + r) =
          collarFan (Δ.head e) (Δ.tail e) 0 ε j k) ∧
      ∀ t k, (vertexOf U W Δ ε ε' t k).2 = 0 → t ∈ range fan := by
  classical
  obtain ⟨f, hf, hcov⟩ := h.frame.lower
  have hold : ∀ e, ¬ (Δ.tail e ∉ U ∨ Δ.head e ∉ U) → ∃ e₀ : Fin Γ.numEdges,
      Γ.tail e₀ = Δ.tail e ∧ Γ.head e₀ = Δ.head e ∧ Γ.thickness e₀ = Δ.thickness e := by
    intro e hin
    rw [not_or, not_not, not_not] at hin
    obtain ⟨e₀, -, -, q⟩ : (Δ.tail e, Δ.head e, Δ.thickness e) ∈ innerSegments U Γ :=
      h.inner ▸ ⟨e, hin.1, hin.2, rfl⟩
    simp only [Prod.mk.injEq] at q
    exact ⟨e₀, q.1.symm, q.2.1.symm, q.2.2.symm⟩
  choose old hot hoh hol using hold
  have hloc : ∀ e j (hin : ¬ (Δ.tail e ∉ U ∨ Δ.head e ∉ U)),
      IsLocal U W (f (old e hin, j)) := by
    intro e j hin i
    obtain ⟨r, hr⟩ := (hf (old e hin) j).2
    rw [not_or, not_not, not_not] at hin
    rw [← sub_add_cancel i r, hr, hot, hoh]
    exact h.frame.strict.convex.segment_subset hin.2 hin.1 (collarFan_mem_segment _ _ _ _ _ _)
  choose s hs hst using fun e j =>
    (exists_lower_side (ε := ε) (ε' := ε') (localPieces U W) (Δ.tail e) (Δ.head e)).1 j
  let idx : Fin Δ.numEdges × Fin 4 → Index U W Δ ε ε' := fun x =>
    if he : Δ.tail x.1 ∉ U ∨ Δ.head x.1 ∉ U then
      .inr ⟨(⟨x.1, he⟩, 0), ⟨s x.1 x.2, hs x.1 x.2⟩⟩
    else .inl ⟨f (old x.1 he, x.2), hloc x.1 x.2 he⟩
  refine ⟨fun x => index U W Δ ε ε' (idx x), fun e j => ?_, fun t k hk => ?_⟩
  · rw [labelOf_index, vertexOf_index]
    by_cases he : Δ.tail e ∉ U ∨ Δ.head e ∉ U
    · simp only [idx, dif_pos he, Sum.elim_inr, cellPoints, hst]
      exact ⟨trivial, 0, fun k => by rw [add_zero]⟩
    · simp only [idx, dif_neg he, Sum.elim_inl]
      have h' := hf (old e he) j
      rw [hot, hoh, hol] at h'
      exact h'
  · rcases index_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [vertexOf_index] at hk <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hk
    · obtain ⟨⟨e, j⟩, he⟩ := hcov u.1 k hk
      obtain ⟨r, hr⟩ := (hf e j).2
      obtain ⟨ht, hh⟩ := ends_mem_of_fan h.frame.strict h.frame.rim (e := e) Sym2.eq_swap
        (j := j) (z := (0 : ℝ)) (z' := ε) fun m => by rw [← hr m, he]; exact u.2 _
      obtain ⟨e', -, -, q⟩ : (Γ.tail e, Γ.head e, Γ.thickness e) ∈ innerSegments U Δ :=
        h.inner ▸ ⟨e, ht, hh, rfl⟩
      simp only [Prod.mk.injEq] at q
      have hin : ¬ (Δ.tail e' ∉ U ∨ Δ.head e' ∉ U) := by
        rw [← q.1, ← q.2.1]; tauto
      have hold : old e' hin = e := Γ.eq_of_ends (by rw [hot, hoh, q.1, q.2.1])
      refine ⟨(e', j), congrArg (index U W Δ ε ε') ?_⟩
      simp only [idx, dif_neg hin]
      exact congrArg Sum.inl (Subtype.ext ((congrArg (fun x => f (x, j)) hold).trans he))
    · obtain ⟨⟨e, l⟩, σ, hσ⟩ := c
      have hz := (h.cell_mem_box ⟨(e, l), σ, hσ⟩ (subset_convexHull ℝ _ (mem_range_self k))).2
      dsimp only at hz
      rw [hk] at hz
      obtain rfl : l = 0 := by
        by_contra hl
        have h₁ : wallLevel ε ε' (0 : Fin 3).succ ≤ wallLevel ε ε' l.castSucc :=
          h.frame.wallLevel_mono (Fin.pos_iff_ne_zero.2 hl)
        have h₂ := hz.1
        have h₃ : (0 : ℝ) < ε := h.frame.pos
        change ε ≤ _ at h₁
        linarith
      obtain ⟨j, hj⟩ := (exists_lower_side (localPieces U W) (Δ.tail e.1) (Δ.head e.1)).2 σ hσ
      refine ⟨(e.1, j), congrArg (index U W Δ ε ε') ?_⟩
      simp only [idx, dif_pos e.2]
      refine congrArg Sum.inr (h.cell_eq_of_range ?_)
      simp only [cellPoints, hst, hj]

/-- **The collar above.** -/
theorem exists_upper_fan :
    ∃ fan : Fin Δ'.numEdges × Fin 4 → Fin (size U W Δ ε ε'),
      (∀ e j, labelOf U W Δ ε ε' (fan (e, j)) = Δ'.thickness e ∧
        ∃ r, ∀ k, vertexOf U W Δ ε ε' (fan (e, j)) (k + r) =
          collarFan (Δ'.tail e) (Δ'.head e) 1 (1 - ε') j k) ∧
      ∀ t k, (vertexOf U W Δ ε ε' t k).2 = 1 → t ∈ range fan := by
  classical
  obtain ⟨f, hf, hcov⟩ := h.frame.upper
  have hold : ∀ e, ¬ (Δ'.tail e ∉ U ∨ Δ'.head e ∉ U) → ∃ e₀ : Fin Γ'.numEdges,
      Γ'.tail e₀ = Δ'.tail e ∧ Γ'.head e₀ = Δ'.head e ∧ Γ'.thickness e₀ = Δ'.thickness e := by
    intro e hin
    rw [not_or, not_not, not_not] at hin
    obtain ⟨e₀, -, -, q⟩ : (Δ'.tail e, Δ'.head e, Δ'.thickness e) ∈ innerSegments U Γ' :=
      h.innerTop ▸ ⟨e, hin.1, hin.2, rfl⟩
    simp only [Prod.mk.injEq] at q
    exact ⟨e₀, q.1.symm, q.2.1.symm, q.2.2.symm⟩
  choose old hot hoh hol using hold
  have hloc : ∀ e j (hin : ¬ (Δ'.tail e ∉ U ∨ Δ'.head e ∉ U)),
      IsLocal U W (f (old e hin, j)) := by
    intro e j hin i
    obtain ⟨r, hr⟩ := (hf (old e hin) j).2
    rw [not_or, not_not, not_not] at hin
    rw [← sub_add_cancel i r, hr, hot, hoh]
    exact h.frame.strict.convex.segment_subset hin.1 hin.2 (collarFan_mem_segment _ _ _ _ _ _)
  have hlow : ∀ e : Fin Δ'.numEdges, Δ'.tail e ∉ U ∨ Δ'.head e ∉ U →
      ∃ e₀ : {e : Fin Δ.numEdges // Δ.tail e ∉ U ∨ Δ.head e ∉ U},
        Δ.tail e₀.1 = Δ'.tail e ∧ Δ.head e₀.1 = Δ'.head e := fun e he => by
    obtain ⟨e₀, he₀, eq⟩ : (Δ'.tail e, Δ'.head e) ∈ outerSegments U Δ := h.outer ▸ ⟨e, he, rfl⟩
    exact ⟨⟨e₀, he₀⟩, (congrArg Prod.fst eq).symm, (congrArg Prod.snd eq).symm⟩
  choose low hlt hlh using hlow
  choose s hs hst using fun e j =>
    (exists_upper_side (ε := ε) (ε' := ε') (localPieces U W) (Δ.tail e) (Δ.head e)).1 j
  let idx : Fin Δ'.numEdges × Fin 4 → Index U W Δ ε ε' := fun x =>
    if he : Δ'.tail x.1 ∉ U ∨ Δ'.head x.1 ∉ U then
      .inr ⟨(low x.1 he, 2), ⟨s (low x.1 he).1 x.2, hs _ x.2⟩⟩
    else .inl ⟨f (old x.1 he, x.2), hloc x.1 x.2 he⟩
  refine ⟨fun x => index U W Δ ε ε' (idx x), fun e j => ?_, fun t k hk => ?_⟩
  · rw [labelOf_index, vertexOf_index]
    by_cases he : Δ'.tail e ∉ U ∨ Δ'.head e ∉ U
    · simp only [idx, dif_pos he, Sum.elim_inr, cellPoints]
      rw [hst, hlt, hlh]
      exact ⟨(h.thickTop _ e (low e he).2 (hlt e he).symm (hlh e he).symm).symm, 0,
        fun k => by rw [add_zero]⟩
    · simp only [idx, dif_neg he, Sum.elim_inl]
      have h' := hf (old e he) j
      rw [hot, hoh, hol] at h'
      exact h'
  · rcases index_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [vertexOf_index] at hk <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hk
    · obtain ⟨⟨e, j⟩, he⟩ := hcov u.1 k hk
      obtain ⟨r, hr⟩ := (hf e j).2
      obtain ⟨ht, hh⟩ := ends_mem_of_fan h.frame.strict h.frame.rimTop (e := e) rfl
        (j := j) (z := (1 : ℝ)) (z' := 1 - ε') fun m => by rw [← hr m, he]; exact u.2 _
      obtain ⟨e', -, -, q⟩ : (Γ'.tail e, Γ'.head e, Γ'.thickness e) ∈ innerSegments U Δ' :=
        h.innerTop ▸ ⟨e, ht, hh, rfl⟩
      simp only [Prod.mk.injEq] at q
      have hin : ¬ (Δ'.tail e' ∉ U ∨ Δ'.head e' ∉ U) := by
        rw [← q.1, ← q.2.1]; tauto
      have hold : old e' hin = e := Γ'.eq_of_ends (by rw [hot, hoh, q.1, q.2.1])
      refine ⟨(e', j), congrArg (index U W Δ ε ε') ?_⟩
      simp only [idx, dif_neg hin]
      exact congrArg Sum.inl (Subtype.ext ((congrArg (fun x => f (x, j)) hold).trans he))
    · obtain ⟨⟨e, l⟩, σ, hσ⟩ := c
      have hz := (h.cell_mem_box ⟨(e, l), σ, hσ⟩ (subset_convexHull ℝ _ (mem_range_self k))).2
      dsimp only at hz
      rw [hk] at hz
      obtain rfl : l = 2 := by
        by_contra hl
        have h₁ : wallLevel ε ε' l.succ ≤ wallLevel ε ε' (2 : Fin 3).castSucc :=
          h.frame.wallLevel_mono (by omega)
        have h₂ := hz.2
        have h₃ : (0 : ℝ) < ε' := h.frame.posTop
        change _ ≤ 1 - ε' at h₁
        linarith
      obtain ⟨j, hj⟩ := (exists_upper_side (localPieces U W) (Δ.tail e.1) (Δ.head e.1)).2 σ hσ
      obtain ⟨e₁, he₁, q⟩ : (Δ.tail e.1, Δ.head e.1) ∈ outerSegments U Δ' :=
        h.outer ▸ ⟨e.1, e.2, rfl⟩
      obtain ⟨q₁, q₂⟩ := Prod.mk.inj q
      have hlow₁ : low e₁ he₁ = e := Subtype.ext (Δ.eq_of_ends (by rw [hlt, hlh, q₁, q₂]))
      refine ⟨(e₁, j), congrArg (index U W Δ ε ε') ?_⟩
      simp only [idx, dif_pos he₁]
      refine congrArg Sum.inr (h.cell_eq_of_range ?_)
      simp only [cellPoints]
      rw [hst, hj, hlow₁]

/-- No triangle has points in both planes. -/
theorem not_both_planes {t : Fin (size U W Δ ε ε')} {k k' : Fin 3}
    (hk : (vertexOf U W Δ ε ε' t k).2 = 0) : (vertexOf U W Δ ε ε' t k').2 ≠ 1 := by
  obtain ⟨fan, hfan, hcov⟩ := h.exists_lower_fan
  obtain ⟨⟨e, j⟩, rfl⟩ := hcov t k hk
  obtain ⟨r, hr⟩ := (hfan e j).2
  rw [← sub_add_cancel k' r, hr, collarFan_height]
  have h₁ := h.frame.pos
  have h₂ := h.frame.posTop
  have h₃ := h.frame.room
  split_ifs <;> intro q <;> linarith

/-- **Every edge is that of a foam.** -/
theorem edgeShape (s : Fin (size U W Δ ε ε') × Fin 3) :
    EdgeShape (vertexOf U W Δ ε ε') (labelOf U W Δ ε ε') s := by
  obtain ⟨t, k⟩ := s
  by_cases ht : (tail (vertexOf U W Δ ε ε') (t, k)).2 ∈ Ioo (0 : ℝ) 1
  · exact (h.isLawfulAt ht (mem_range_self k)).1 _ (Sym2.mem_mk_left _ _)
  by_cases hh : (head (vertexOf U W Δ ε ε') (t, k)).2 ∈ Ioo (0 : ℝ) 1
  · exact (h.isLawfulAt hh (mem_range_self (k + 1))).1 _ (Sym2.mem_mk_right _ _)
  have plane : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → x ∉ Ioo (0 : ℝ) 1 → x = 0 ∨ x = 1 :=
    fun {x} hx hx' => by
      rcases hx.1.eq_or_lt with q | q
      · exact Or.inl q.symm
      · exact Or.inr (le_antisymm hx.2 (not_lt.1 fun r => hx' ⟨q, r⟩))
  rcases plane (h.mem_slab t k) ht with a | a <;>
    rcases plane (h.mem_slab t (k + 1)) hh with b | b
  · obtain ⟨fan, hfan, hcov⟩ := h.exists_lower_fan
    exact edgeShape_plane (fun e => Sym2.eq_swap) h.frame.pos.ne (Or.inl rfl)
      (fun e j => (hfan e j).2) hcov a b
  · exact absurd b (h.not_both_planes a)
  · exact absurd a (h.not_both_planes b)
  · obtain ⟨fan, hfan, hcov⟩ := h.exists_upper_fan
    exact edgeShape_plane (fun e => rfl) (by linarith [h.frame.posTop]) (Or.inr rfl)
      (fun e j => (hfan e j).2) hcov a b

/-- The cyclic orders of the right-hand rule are lawful at the bindings. -/
theorem isRightHanded :
    IsRightHanded (vertexOf U W Δ ε ε') (rightHandNext (vertexOf U W Δ ε ε')) where
  vertex_injective := h.vertex_injective
  prev_of_binding := next_of_binding_of_edgeShape h.vertex_injective h.edgeShape
  exists_thick := exists_thick_of_edgeShape h.vertex_injective h.edgeShape
  order s hs := (thick_of_edgeShape h.vertex_injective h.edgeShape s hs).2

/-- **The two laws of a foam hold at every vertex.** -/
theorem laws : ∀ v ∈ points (vertexOf U W Δ ε ε'),
    (IsInteriorLink (linkGraph (vertexOf U W Δ ε ε') v) ∨
        IsBoundaryLink (linkGraph (vertexOf U W Δ ε ε') v)) ∧
      IsCompatibleAt (vertexOf U W Δ ε ε') (rightHandNext (vertexOf U W Δ ε ε')) v := by
  intro v hv
  obtain ⟨⟨t, k⟩, -, hk⟩ := Finset.mem_image.1 hv
  change vertexOf U W Δ ε ε' t k = v at hk
  have hslab := h.mem_slab t k
  rw [hk] at hslab
  obtain ⟨p, z⟩ := v
  rcases hslab.1.eq_or_lt with h0 | h0
  · change (0 : ℝ) = z at h0
    subst h0
    obtain ⟨fan, hfan, hcov⟩ := h.exists_lower_fan
    obtain ⟨⟨e, j⟩, rfl⟩ := hcov t k (congrArg Prod.snd hk)
    obtain ⟨r, hr⟩ := (hfan e j).2
    have hk' : collarFan (Δ.head e) (Δ.tail e) 0 ε j (k - r) = (p, 0) := by
      rw [← hr, sub_add_cancel, hk]
    have hp : Nonempty (Δ.SegmentsAt p) := by
      have := RootValue.collarFan_end h.frame.pos.ne _ _ (congrArg Prod.snd hk')
      rw [hk'] at this
      exact ⟨⟨e, this.symm.imp Eq.symm Eq.symm⟩⟩
    have key := plane_link h.isRightHanded Δ fan Δ.head Δ.tail (fun _ => Or.inr ⟨rfl, rfl⟩)
      h.frame.pos.ne (fun e j => (hfan e j).2) hcov hp
    exact ⟨.inr key.1, key.2⟩
  rcases hslab.2.eq_or_lt with h1 | h1
  · change z = 1 at h1
    subst h1
    obtain ⟨fan, hfan, hcov⟩ := h.exists_upper_fan
    obtain ⟨⟨e, j⟩, rfl⟩ := hcov t k (congrArg Prod.snd hk)
    obtain ⟨r, hr⟩ := (hfan e j).2
    have hne : (1 : ℝ) ≠ 1 - ε' := by linarith [h.frame.posTop]
    have hk' : collarFan (Δ'.tail e) (Δ'.head e) 1 (1 - ε') j (k - r) = (p, 1) := by
      rw [← hr, sub_add_cancel, hk]
    have hp : Nonempty (Δ'.SegmentsAt p) := by
      have := RootValue.collarFan_end hne _ _ (congrArg Prod.snd hk')
      rw [hk'] at this
      exact ⟨⟨e, this.imp Eq.symm Eq.symm⟩⟩
    have key := plane_link h.isRightHanded Δ' fan Δ'.tail Δ'.head (fun _ => Or.inl ⟨rfl, rfl⟩)
      hne (fun e j => (hfan e j).2) hcov hp
    exact ⟨.inr key.1, key.2⟩
  have key := (h.isLawfulAt (v := (p, z)) ⟨h0, h1⟩ ⟨k, hk⟩).2 h.isRightHanded
  exact ⟨.inl key.1, key.2⟩

/-- The foam without decorations. -/
def foam : Foam ((ℝ × ℝ) × ℝ) where
  numTriangles := size U W Δ ε ε'
  vertex := vertexOf U W Δ ε ε'
  prev := rightHandNext (vertexOf U W Δ ε ε')
  vertex_injective := h.vertex_injective
  triangle_injective := h.triangle_injective
  sides_le := sides_le_of_edgeShape h.edgeShape
  regular_opposite := regular_opposite_of_edgeShape h.edgeShape
  prev_of_not_binding _ hs := rightHandNext_of_not_binding hs
  prev_of_binding := next_of_binding_of_edgeShape h.vertex_injective h.edgeShape
  exists_thick := exists_thick_of_edgeShape h.vertex_injective h.edgeShape
  thickness := Quot.lift (labelOf U W Δ ε ε') (label_eq_of_edgeShape h.edgeShape)
  thickness_pos f := by
    induction f using Quot.ind with
    | _ t =>
      change 0 < labelOf U W Δ ε ε' t
      rcases index_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [labelOf_index]
      exacts [W.thickness_pos _, Δ.thickness_pos _]
  flow s hs := (thick_of_edgeShape h.vertex_injective h.edgeShape s hs).1
  link v hv := (h.laws v hv).1
  compatible v hv := (h.laws v hv).2

/-- It lies in space as drawn. -/
theorem foam_isEmbedded : h.foam.IsEmbedded id :=
  ⟨Function.injective_id.injOn, h.affineIndependent, fun t t' => (h.inter t t').trans
      (by rw [image_id]; exact subset_rfl),
    fun s hs => (thick_of_edgeShape h.vertex_injective h.edgeShape s hs).2⟩

/-- **The foam between the new webs.** -/
def between : FoamBetween Δ Δ' where
  toFoam := h.foam
  decoration _ := 1
  embedded := h.foam_isEmbedded
  mem_slab := fun v hv => by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact h.mem_slab t k
  lower_collar := ⟨ε, ⟨h.frame.pos, by linarith [h.frame.room, h.frame.posTop]⟩,
    h.exists_lower_fan⟩
  upper_collar := ⟨ε', ⟨h.frame.posTop, by linarith [h.frame.room, h.frame.pos]⟩,
    h.exists_upper_fan⟩
  boundary_mem_planes := boundary_of_edgeShape h.edgeShape

/-- Over the set it has the triangles of the piece. -/
theorem localPieces_between : localPieces U h.between = localPieces U W := by
  ext p
  constructor
  · rintro ⟨t, r, hall, e, e'⟩
    change Fin (size U W Δ ε ε') at t
    change ∀ i, (vertexOf U W Δ ε ε' t i).1 ∈ U at hall
    change p.1 = (fun i => vertexOf U W Δ ε ε' t (i + r)) at e
    change p.2 = labelOf U W Δ ε ε' t at e'
    rcases index_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩
    · rw [vertexOf_index] at e
      rw [labelOf_index] at e'
      exact ⟨u.1, r, u.2, e, e'⟩
    · obtain ⟨k, hk⟩ := h.cell_not_local c
      rw [vertexOf_index] at hall
      exact absurd (hall k) hk
  · rintro ⟨t, r, hall, e, e'⟩
    refine ⟨index U W Δ ε ε' (.inl ⟨t, hall⟩), r, fun i => ?_, ?_, ?_⟩
    · change (vertexOf U W Δ ε ε' _ i).1 ∈ U
      rw [vertexOf_index]
      exact hall i
    · change p.1 = fun i => vertexOf U W Δ ε ε' _ (i + r)
      rw [vertexOf_index]
      exact e
    · change p.2 = labelOf U W Δ ε ε' _
      rw [labelOf_index]
      exact e'

/-- **It realises the piece made of those triangles.** -/
theorem isRealizedBy_between {N : ℕ} :
    LocalTerm.IsRealizedBy ((1, localPieces U W, []) : LocalTerm N) U h.between := by
  refine ⟨h.localPieces_between.symm, fun t ht => ?_, fun x hx => ?_,
    by simp [LocalTerm.dots], ?_⟩
  · change Fin (size U W Δ ε ε') at t
    change ∃ i, (vertexOf U W Δ ε ε' t i).1 ∉ U at ht
    change convexHull ℝ (range (vertexOf U W Δ ε ε' t)) ⊆ _
    rcases index_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [vertexOf_index] at ht ⊢
    · exact absurd (u.2 ht.choose) ht.choose_spec
    · intro x hx
      obtain ⟨h₁, h₂⟩ := h.cell_mem_box c hx
      exact ⟨⟨mem_iUnion.2 ⟨_, h₁⟩, h.model.rim.notMem_interior c.1.1.2 h₁⟩,
        (h.frame.wallLevel_mem _).1.trans h₂.1, h₂.2.trans (h.frame.wallLevel_mem _).2⟩
  · obtain ⟨⟨hxw, hxU⟩, hz⟩ := hx
    obtain ⟨e, he⟩ := mem_iUnion.1 hxw
    have hout : Δ.tail e ∉ U ∨ Δ.head e ∉ U :=
      not_and_or.1 fun hb => hxU (h.frame.strict.convex.segment_subset hb.1 hb.2 he)
    obtain ⟨l, hl⟩ : ∃ l : Fin 3,
        x.2 ∈ Icc (wallLevel ε ε' l.castSucc) (wallLevel ε ε' l.succ) := by
      rcases le_total x.2 ε with h₁ | h₁
      · exact ⟨0, hz.1, h₁⟩
      rcases le_total x.2 (1 - ε') with h₂ | h₂
      · exact ⟨1, h₁, h₂⟩
      · exact ⟨2, h₂, hz.2⟩
    obtain ⟨s, hs, hc⟩ := (h.isLayer (⟨e, hout⟩, l)).exists_cover he hl
    refine mem_iUnion.2 ⟨index U W Δ ε ε' (.inr ⟨(⟨e, hout⟩, l), s, hs⟩), ?_⟩
    change x ∈ convexHull ℝ (range (vertexOf U W Δ ε ε' _))
    rw [vertexOf_index]
    exact hc
  · exact ⟨fun k => k.elim0, fun k => k.elim0,
      fun f => (Finset.prod_eq_one fun k _ => k.elim0).symm⟩

end IsSurrounding

end FloerLinks.TangleMaps.Surroundings

end
