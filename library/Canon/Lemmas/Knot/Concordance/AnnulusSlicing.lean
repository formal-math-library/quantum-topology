/-
The slicing of the annulus of a concordance whose height is a Morse function.
-/
import Canon.Lemmas.Knot.Concordance.AnnulusBordism
import Canon.Lemmas.Knot.Concordance.MorseHeight
import Canon.Lemmas.Knot.Concordance.LevelLink
import Canon.Lemmas.Bordism.CylinderSlicing
import Canon.Lemmas.Bordism.SlicingConnected

/-!
# The slicing of the annulus of a concordance

Let `g` be the height of a concordance, a Morse function on the periodic strip with distinct
critical values.  The induced function on the annulus `[0, 1] × S¹` is a Morse function adapted
to the cylinder over the circle, so it has slicings.  This file reads a slicing in the parameter
plane: levels `0 = t₀ < ⋯ < t_N = 1`, one critical point of `g` in each slab up to deck
translations, the circles of a level as the images of the curves of a level link, and the
components of the slabs through paths in the plane.

## Main results

* `Knot.IsAnnulusHeight.exists_equiv_circle_eq`: the circles of a level of a slicing are the
  images of the curves of a level link.
* `Knot.SlabJoined.annulusPoint_mem_connectedComponentIn`: points of the plane joined inside a
  slab lie over one connected component of the slab of the annulus.
* `Knot.IsMorseHeight.isMinAt_iff_morseIndex`, `Knot.IsMorseHeight.isMaxAt_iff_morseIndex`,
  `Knot.IsMorseHeight.isSaddleAt_iff_morseIndex`: the three kinds of critical points are the
  indices `0`, `2` and `1`.
* `Knot.IsConcordance.exists_slicing`: the levels and critical points of a concordance with
  Morse height; minima plus maxima equal saddles; the components of the level links of all
  levels are connected to each other through the slabs.
-/

open Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

section Topology

variable {X ι : Type*} [TopologicalSpace X]

/-- A family of preconnected, pairwise disjoint subsets covering a set `A`, each of them
relatively open in `A`, consists of connected components of `A`. -/
theorem connectedComponentIn_eq_of_cover {A : Set X} {C : ι → Set X}
    (hconn : ∀ j, IsPreconnected (C j)) (hsub : ∀ j, C j ⊆ A) (hcover : A ⊆ ⋃ j, C j)
    (hdisj : ∀ j j', (C j ∩ C j').Nonempty → j = j')
    (hopen : ∀ j, ∀ x ∈ C j, ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ C j) {j : ι} {x : X} (hx : x ∈ C j) :
    connectedComponentIn A x = C j := by
  refine Subset.antisymm ?_ ((hconn j).subset_connectedComponentIn hx (hsub j))
  have hU : ∀ j, ∃ U : Set X, IsOpen U ∧ A ∩ U = C j := by
    intro j
    have h1 : ∀ x : X, ∃ V : Set X, x ∈ C j → (∀ y ∈ V, y ∈ A → y ∈ C j) ∧ IsOpen V ∧ x ∈ V := by
      intro x
      by_cases hx : x ∈ C j
      · obtain ⟨V, hV⟩ := eventually_nhds_iff.1 (hopen j x hx)
        exact ⟨V, fun _ => hV⟩
      · exact ⟨∅, fun h => absurd h hx⟩
    choose V hV using h1
    refine ⟨⋃ x ∈ C j, V x, isOpen_biUnion fun x hx => (hV x hx).2.1, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hyA, x, hx, hy⟩
      exact (hV x hx).1 y hy hyA
    · intro hy
      exact ⟨hsub j hy, y, hy, (hV y hy).2.2⟩
  choose U hUo hU using hU
  intro y hy
  by_contra hyj
  have hyA : y ∈ A := connectedComponentIn_subset A x hy
  obtain ⟨i, hyi⟩ := mem_iUnion.1 (hcover hyA)
  have hij : i ≠ j := fun h => hyj (h ▸ hyi)
  have hpre : IsPreconnected (connectedComponentIn A x) := isPreconnected_connectedComponentIn
  have hcov : connectedComponentIn A x ⊆ U j ∪ ⋃ i ∈ {i | i ≠ j}, U i := by
    intro z hz
    have hzA : z ∈ A := connectedComponentIn_subset A x hz
    obtain ⟨i', hzi'⟩ := mem_iUnion.1 (hcover hzA)
    by_cases h : i' = j
    · exact Or.inl ((hU j).symm ▸ (h ▸ hzi') : z ∈ A ∩ U j).2
    · exact Or.inr (mem_biUnion (show i' ∈ {i | i ≠ j} from h)
        ((hU i').symm ▸ hzi' : z ∈ A ∩ U i').2)
  obtain ⟨z, hz, hzu, hzv⟩ := hpre (U j) (⋃ i ∈ {i | i ≠ j}, U i) (hUo j)
    (isOpen_biUnion fun i _ => hUo i) hcov
    ⟨x, mem_connectedComponentIn (hsub j hx), ((hU j).symm ▸ hx : x ∈ A ∩ U j).2⟩
    ⟨y, hy, mem_biUnion (show i ∈ {i | i ≠ j} from hij) ((hU i).symm ▸ hyi : y ∈ A ∩ U i).2⟩
  obtain ⟨i', hi', hzi'⟩ := mem_iUnion₂.1 hzv
  have hzA : z ∈ A := connectedComponentIn_subset A x hz
  have h1 : z ∈ C j := (hU j) ▸ (⟨hzA, hzu⟩ : z ∈ A ∩ U j)
  have h2 : z ∈ C i' := (hU i') ▸ (⟨hzA, hzi'⟩ : z ∈ A ∩ U i')
  exact hi' (hdisj j i' ⟨z, h1, h2⟩).symm

end Topology

namespace Knot

open BordismB

variable {g : ℝ × ℝ → ℝ}

namespace IsAnnulusHeight

/-- A point with height in `[0, 1]` lies in the closed strip. -/
theorem snd_mem_Icc_of_mem (hg : IsAnnulusHeight g) {p : ℝ × ℝ} (hp : g p ∈ Icc (0 : ℝ) 1) :
    p.2 ∈ Icc (0 : ℝ) 1 := by
  have h := hg.snd_mem_Icc p
  rwa [min_eq_right hp.1, max_eq_right hp.2] at h

/-- **The circles of a level of the annulus are the images of the curves of a level link.**  Let
`g` be a Morse height function on the periodic strip and take a slicing of the induced Morse
function on the annulus.  Let `γ` be a family of `n` curves in the plane, in the level of `g` at
the `i`-th level of the slicing, which meet every point of that level up to deck translations,
are pairwise disjoint up to deck translations, and each of which contains all points of the
level near any of its points.  Then the circles of the `i`-th level of the slicing are, in some
order, the images of these curves in the annulus. -/
theorem exists_equiv_circle_eq (hg : IsAnnulusHeight g)
    (hnd : ∀ p, fderiv ℝ g p = 0 →
      ∀ v : ℝ × ℝ, v ≠ 0 → ∃ v' : ℝ × ℝ, fderiv ℝ (fderiv ℝ g) p v v' ≠ 0)
    (hinj : ∀ p q, fderiv ℝ g p = 0 → fderiv ℝ g q = 0 → g p = g q → ∃ k : ℤ, p = q + deck k)
    {p q : ℕ} {oin : Fin p ≃ ConnectedComponents circle.carrier}
    {oout : Fin q ≃ ConnectedComponents circle.carrier}
    (s : (hg.adaptedMorseFunction hnd hinj).Slicing oin oout) (i : Fin (s.slabs + 1))
    {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγc : ∀ j, Continuous (γ j))
    (hγ : ∀ j t, g (γ j t) = s.level i)
    (hsurj : ∀ p, g p = s.level i → ∃ j t, ∃ k : ℤ, p = γ j t + deck k)
    (hdisj : ∀ j j' t t', ∀ k : ℤ, γ j t = γ j' t' + deck k → j = j')
    (hopen : ∀ j t, ∀ᶠ q in 𝓝 (γ j t), g q = s.level i → ∃ t', q = γ j t') :
    ∃ e : Fin n ≃ Fin (s.count i), ∀ j, s.circle i (e j) = annulusPoint '' range (γ j) := by
  set c := s.level i with hc
  have hstrip : ∀ j t, (γ j t).2 ∈ Icc (0 : ℝ) 1 := fun j t =>
    hg.snd_mem_Icc_of_mem (by rw [hγ j t]; exact s.level_mem_Icc i)
  set A : Set (cylinder circle).carrier := annulusFun g ⁻¹' {c} with hA
  set C : Fin n → Set (cylinder circle).carrier := fun j => annulusPoint '' range (γ j) with hC
  have hconn : ∀ j, IsPreconnected (C j) := fun j =>
    ((isPreconnected_range (hγc j)).image _ continuous_annulusPoint.continuousOn)
  have hsub : ∀ j, C j ⊆ A := by
    rintro j _ ⟨_, ⟨t, rfl⟩, rfl⟩
    show annulusFun g (annulusPoint (γ j t)) = c
    rw [hg.annulusFun_annulusPoint (hstrip j t), hγ j t]
  have hcover : A ⊆ ⋃ j, C j := by
    intro w hw
    obtain ⟨j, t, k, hk⟩ := hsurj (annulusLift 0 w) hw
    refine mem_iUnion.2 ⟨j, γ j t, ⟨t, rfl⟩, ?_⟩
    rw [← annulusPoint_add_deck (γ j t) k, ← hk, annulusPoint_annulusLift]
  have hdisj' : ∀ j j', (C j ∩ C j').Nonempty → j = j' := by
    rintro j j' ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, ⟨_, ⟨t', rfl⟩, h⟩⟩
    obtain ⟨k, hk⟩ := exists_eq_add_deck_of_annulusPoint_eq (hstrip j t) (hstrip j' t') h.symm
    exact hdisj j j' t t' k hk
  have hopen' : ∀ j, ∀ x ∈ C j, ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ C j := by
    rintro j _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have hlift : annulusLift (γ j t).1 (annulusPoint (γ j t)) = γ j t :=
      annulusLift_fst_annulusPoint (hstrip j t)
    have hcont : ContinuousAt (annulusLift (γ j t).1) (annulusPoint (γ j t)) :=
      (contMDiffAt_annulusLift _
        (annulusAngle_annulusPoint_mul_inv_mem_slitPlane (γ j t))).continuousAt
    have h1 := hcont.eventually (by rw [hlift]; exact hopen j t)
    filter_upwards [h1] with y hy hyA
    obtain ⟨t', ht'⟩ := hy ((hg.annulusFun_eq (γ j t).1 y).symm.trans hyA)
    exact ⟨γ j t', ⟨t', rfl⟩, by rw [← ht', annulusPoint_annulusLift]⟩
  have hmem : ∀ j, annulusPoint (γ j 0) ∈ C j := fun j => ⟨γ j 0, ⟨0, rfl⟩, rfl⟩
  have hCinj : Function.Injective C := by
    intro j j' h
    exact hdisj' j j' ⟨_, hmem j, h ▸ hmem j⟩
  have hrange : range C = range (s.circle i) := by
    rw [s.range_circle i]
    ext S
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨annulusPoint (γ j 0), hsub j (hmem j),
        (connectedComponentIn_eq_of_cover hconn hsub hcover hdisj' hopen' (hmem j)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hx)
      exact ⟨j, (connectedComponentIn_eq_of_cover hconn hsub hcover hdisj' hopen' hj).symm⟩
  obtain ⟨e, he⟩ := exists_equiv_of_range_eq hCinj (s.injective_circle i) hrange
  exact ⟨e, fun j => (he j).symm⟩

end IsAnnulusHeight

/-! ### Points joined inside a slab -/

/-- The first of two points of the plane joined inside a slab `a ≤ g ≤ b`, `0 ≤ a`, `b ≤ 1`, lies
over the slab of the annulus. -/
theorem SlabJoined.annulusPoint_mem_preimage (hg : IsAnnulusHeight g) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) {p q : ℝ × ℝ} (h : SlabJoined g a b p q) :
    annulusPoint p ∈ annulusFun g ⁻¹' Icc a b := by
  obtain ⟨δ, -, hmem, h0, -⟩ := h
  have h1 := hmem 0 (left_mem_Icc.2 zero_le_one)
  rw [h0] at h1
  show annulusFun g (annulusPoint p) ∈ Icc a b
  rw [hg.annulusFun_annulusPoint (hg.snd_mem_Icc_of_mem ⟨ha.trans h1.1, h1.2.trans hb⟩)]
  exact h1

/-- Two points of the plane joined inside a slab `a ≤ g ≤ b`, `0 ≤ a`, `b ≤ 1`, lie over one
connected component of the slab of the annulus. -/
theorem SlabJoined.annulusPoint_mem_connectedComponentIn (hg : IsAnnulusHeight g) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) {p q : ℝ × ℝ} (h : SlabJoined g a b p q) :
    annulusPoint q ∈ connectedComponentIn (annulusFun g ⁻¹' Icc a b) (annulusPoint p) := by
  obtain ⟨δ, hδ, hmem, h0, k, h1⟩ := h
  have hpre : IsPreconnected ((fun r => annulusPoint (δ r)) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (continuous_annulusPoint.comp hδ).continuousOn
  have hsub : (fun r => annulusPoint (δ r)) '' Icc (0 : ℝ) 1 ⊆ annulusFun g ⁻¹' Icc a b := by
    rintro _ ⟨r, hr, rfl⟩
    have h2 := hmem r hr
    show annulusFun g (annulusPoint (δ r)) ∈ Icc a b
    rw [hg.annulusFun_annulusPoint (hg.snd_mem_Icc_of_mem ⟨ha.trans h2.1, h2.2.trans hb⟩)]
    exact h2
  have hp : annulusPoint p ∈ (fun r => annulusPoint (δ r)) '' Icc (0 : ℝ) 1 :=
    ⟨0, left_mem_Icc.2 zero_le_one, congrArg annulusPoint h0⟩
  have hq : annulusPoint q ∈ (fun r => annulusPoint (δ r)) '' Icc (0 : ℝ) 1 :=
    ⟨1, right_mem_Icc.2 zero_le_one, (congrArg annulusPoint h1).trans (annulusPoint_add_deck q k)⟩
  exact hpre.subset_connectedComponentIn hp hsub hq

/-! ### The three kinds of critical points and the index -/

/-- The quadratic form of the second derivative of `g` at `p`. -/
private abbrev hessQ (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : QuadraticForm ℝ (ℝ × ℝ) :=
  LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ g) p).toLinearMap₁₂

private theorem hessQ_apply (g : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) :
    hessQ g p v = fderiv ℝ (fderiv ℝ g) p v v := rfl

variable {p : ℝ × ℝ}

/-- At a nondegenerate local minimum the second derivative has no negative eigenvalue. -/
theorem IsMinAt.sigNeg_eq (h : IsMinAt g p) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ g) p).toLinearMap₁₂) = 0 := by
  refine Manifold.sigNeg_eq_zero_of_nonneg fun u => ?_
  by_cases hu : u = 0
  · simp [hu]
  · exact (h.2 u hu).le

/-- At a nondegenerate local maximum the second derivative has two negative eigenvalues. -/
theorem IsMaxAt.sigNeg_eq (h : IsMaxAt g p) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ g) p).toLinearMap₁₂) = 2 := by
  rw [Manifold.sigNeg_eq_finrank_of_neg fun u hu => h.2 u hu]
  simp

/-- At a nondegenerate saddle point the second derivative has one negative eigenvalue. -/
theorem IsSaddleAt.sigNeg_eq (h : IsSaddleAt g p) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ g) p).toLinearMap₁₂) = 1 := by
  obtain ⟨-, ⟨v, hv⟩, ⟨w, hw⟩⟩ := h
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  show sigNeg (hessQ g p) = 1
  refine le_antisymm ?_ ?_
  · obtain ⟨W, hW, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef (hessQ g p)
    by_contra hlt
    have h2 : Module.finrank ℝ W = Module.finrank ℝ (ℝ × ℝ) := by
      have h3 : sigNeg (hessQ g p) ≤ Module.finrank ℝ (ℝ × ℝ) := sigPos_le_finrank (-hessQ g p)
      have h4 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
      omega
    have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq h2
    have h5 := hneg ⟨w, hWtop ▸ Submodule.mem_top⟩ (fun h0 => hw0 (congrArg Subtype.val h0))
    simp only [QuadraticMap.restrict_apply, neg_apply] at h5
    rw [hessQ_apply] at h5
    linarith
  · have hV : ((-hessQ g p).restrict (Submodule.span ℝ {v})).PosDef := by
      rintro ⟨x, hx⟩ hx0
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have ht : t ≠ 0 := by
        rintro rfl
        exact hx0 (Subtype.ext (by simp))
      simp only [QuadraticMap.restrict_apply, neg_apply]
      rw [hessQ_apply]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have : 0 < t * t := mul_self_pos.2 ht
      nlinarith
    have := le_sigNeg_of_negDef (hessQ g p) hV
    rwa [finrank_span_singleton hv0] at this

/-! ### The slicing in the plane -/

namespace IsMorseHeight

/-- The Morse function on the annulus induced by a Morse height function on the periodic
strip. -/
def adaptedMorseFunction (hM : IsMorseHeight g) (hg : IsAnnulusHeight g) :
    AdaptedMorseFunction (cylinder circle) :=
  hg.adaptedMorseFunction
    (fun p h0 v hv => by
      by_contra hne
      push Not at hne
      exact hv (hM.nondegenerate p h0
        (by rw [map_zero]; exact ContinuousLinearMap.ext fun v' => by simpa using hne v')))
    (fun p q hp hq hpq => by
      obtain ⟨k, hk⟩ := hM.injOn p q hp hq hpq
      exact ⟨-k, by rw [hk, deck_neg]; abel⟩)

/-- The induced Morse function is the function induced by `g` on the annulus. -/
@[simp]
theorem adaptedMorseFunction_toFun (hM : IsMorseHeight g) (hg : IsAnnulusHeight g) :
    (hM.adaptedMorseFunction hg).toFun = annulusFun g := rfl

variable {p : ℝ × ℝ}

/-- A critical point of a Morse height function is a local minimum if and only if its image in
the annulus has index `0`. -/
theorem isMinAt_iff_morseIndex (hM : IsMorseHeight g) (hg : IsAnnulusHeight g)
    (h0 : fderiv ℝ g p = 0) :
    IsMinAt g p ↔ morseIndexB (𝓡∂ 2) (annulusFun g) (annulusPoint p) = 0 := by
  rw [hg.morseIndex_annulusFun_annulusPoint (hg.snd_mem_Ioo_of_fderiv_eq_zero h0) h0]
  refine ⟨fun h => h.sigNeg_eq, fun h => ?_⟩
  rcases isMinAt_or_isMaxAt_or_isSaddleAt hg.contDiff h0 (hM.nondegenerate p h0) with h1 | h1 | h1
  · exact h1
  · rw [h1.sigNeg_eq] at h
    exact absurd h (by norm_num)
  · rw [h1.sigNeg_eq] at h
    exact absurd h (by norm_num)

/-- A critical point of a Morse height function is a local maximum if and only if its image in
the annulus has index `2`. -/
theorem isMaxAt_iff_morseIndex (hM : IsMorseHeight g) (hg : IsAnnulusHeight g)
    (h0 : fderiv ℝ g p = 0) :
    IsMaxAt g p ↔ morseIndexB (𝓡∂ 2) (annulusFun g) (annulusPoint p) = 2 := by
  rw [hg.morseIndex_annulusFun_annulusPoint (hg.snd_mem_Ioo_of_fderiv_eq_zero h0) h0]
  refine ⟨fun h => h.sigNeg_eq, fun h => ?_⟩
  rcases isMinAt_or_isMaxAt_or_isSaddleAt hg.contDiff h0 (hM.nondegenerate p h0) with h1 | h1 | h1
  · rw [h1.sigNeg_eq] at h
    exact absurd h (by norm_num)
  · exact h1
  · rw [h1.sigNeg_eq] at h
    exact absurd h (by norm_num)

/-- A critical point of a Morse height function is a saddle point if and only if its image in
the annulus has index `1`. -/
theorem isSaddleAt_iff_morseIndex (hM : IsMorseHeight g) (hg : IsAnnulusHeight g)
    (h0 : fderiv ℝ g p = 0) :
    IsSaddleAt g p ↔ morseIndexB (𝓡∂ 2) (annulusFun g) (annulusPoint p) = 1 := by
  rw [hg.morseIndex_annulusFun_annulusPoint (hg.snd_mem_Ioo_of_fderiv_eq_zero h0) h0]
  refine ⟨fun h => h.sigNeg_eq, fun h => ?_⟩
  rcases isMinAt_or_isMaxAt_or_isSaddleAt hg.contDiff h0 (hM.nondegenerate p h0) with h1 | h1 | h1
  · rw [h1.sigNeg_eq] at h
    exact absurd h (by norm_num)
  · rw [h1.sigNeg_eq] at h
    exact absurd h (by norm_num)
  · exact h1

variable {m n : ℕ} {oin : Fin m ≃ ConnectedComponents circle.carrier}
  {oout : Fin n ≃ ConnectedComponents circle.carrier}

/-- A critical point of `g` gives a critical point of the induced function, with the same
value. -/
theorem isCriticalPoint_annulusPoint (hM : IsMorseHeight g) (hg : IsAnnulusHeight g)
    (h0 : fderiv ℝ g p = 0) :
    IsCriticalPoint (𝓡∂ 2) (hM.adaptedMorseFunction hg).toFun (annulusPoint p) ∧
      (hM.adaptedMorseFunction hg).toFun (annulusPoint p) = g p :=
  ⟨(hg.isCriticalPoint_annulusFun_annulusPoint_iff (hg.snd_mem_Ioo_of_fderiv_eq_zero h0)).2 h0,
    hg.annulusFun_annulusPoint (Ioo_subset_Icc_self (hg.snd_mem_Ioo_of_fderiv_eq_zero h0))⟩

/-- The levels of a slicing of the induced function are regular values of `g`. -/
theorem ne_level (hM : IsMorseHeight g) (hg : IsAnnulusHeight g)
    (s : (hM.adaptedMorseFunction hg).Slicing oin oout) (i : Fin (s.slabs + 1))
    (h0 : fderiv ℝ g p = 0) : g p ≠ s.level i := by
  obtain ⟨h1, h2⟩ := hM.isCriticalPoint_annulusPoint hg h0
  rw [← h2]
  exact s.regular _ h1 i

/-- **The critical points of the slabs.**  For a slicing of the function induced on the annulus
by a Morse height function `g`, either every slab contains exactly one critical point of `g` up
to deck translations, or there is one slab and `g` has no critical point. -/
theorem exists_critical (hM : IsMorseHeight g) (hg : IsAnnulusHeight g)
    (s : (hM.adaptedMorseFunction hg).Slicing oin oout) :
    ∃ c : Fin s.slabs → ℝ × ℝ,
      (∀ i, fderiv ℝ g (c i) = 0 ∧ g (c i) ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        ∀ p, fderiv ℝ g p = 0 → g p ∈ Icc (s.level i.castSucc) (s.level i.succ) →
          ∃ k : ℤ, p = c i + deck k) ∨
      (s.slabs = 1 ∧ ∀ p, fderiv ℝ g p ≠ 0) := by
  by_cases hcrit : ∃ p, fderiv ℝ g p = 0
  · obtain ⟨p₀, hp₀⟩ := hcrit
    have h : ∀ i : Fin s.slabs, ∃ c : ℝ × ℝ, fderiv ℝ g c = 0 ∧
        g c ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        ∀ p, fderiv ℝ g p = 0 → g p ∈ Icc (s.level i.castSucc) (s.level i.succ) →
          ∃ k : ℤ, p = c + deck k := by
      intro i
      rcases s.existsUnique_critical i with ⟨x, ⟨hx, hxI⟩, huniq⟩ | ⟨-, hno⟩
      swap
      · exact absurd (hM.isCriticalPoint_annulusPoint hg hp₀).1 (hno _)
      obtain ⟨c, hc, rfl, hc0⟩ := hg.exists_of_isCriticalPoint hx
      refine ⟨c, hc0, ?_, fun p hp hpI => ?_⟩
      · rwa [(hM.isCriticalPoint_annulusPoint hg hc0).2] at hxI
      · obtain ⟨h1, h2⟩ := hM.isCriticalPoint_annulusPoint hg hp
        have h3 : g p ∈ Ioo (s.level i.castSucc) (s.level i.succ) :=
          ⟨lt_of_le_of_ne hpI.1 (hM.ne_level hg s _ hp).symm,
            lt_of_le_of_ne hpI.2 (hM.ne_level hg s _ hp)⟩
        have h4 := huniq (annulusPoint p) ⟨h1, by rw [h2]; exact h3⟩
        exact exists_eq_add_deck_of_annulusPoint_eq
          (Ioo_subset_Icc_self (hg.snd_mem_Ioo_of_fderiv_eq_zero hp)) (Ioo_subset_Icc_self hc) h4
    choose c hc using h
    exact ⟨c, Or.inl hc⟩
  · push Not at hcrit
    refine ⟨fun _ => 0, Or.inr ⟨?_, hcrit⟩⟩
    have hpos : 0 < s.slabs := by
      rcases Nat.eq_zero_or_pos s.slabs with h | h
      · have h1 : (0 : Fin (s.slabs + 1)) = Fin.last s.slabs := by
          ext
          simp [h]
        have h2 := s.level_zero
        rw [h1, s.level_last] at h2
        exact absurd h2 one_ne_zero
      · exact h
    rcases s.existsUnique_critical ⟨0, hpos⟩ with ⟨x, ⟨hx, -⟩, -⟩ | ⟨h, -⟩
    · obtain ⟨c, -, -, hc0⟩ := hg.exists_of_isCriticalPoint hx
      exact absurd hc0 (hcrit c)
    · exact h

/-- The kind of the critical point of a slab, read on the annulus: a property `T` of critical
points of `g` which is equivalent to the index being `k` holds at the critical point of the
`i`-th slab if and only if the slab contains a critical point of index `k` of the induced
function. -/
theorem iff_exists_morseIndex (hM : IsMorseHeight g) (hg : IsAnnulusHeight g)
    (s : (hM.adaptedMorseFunction hg).Slicing oin oout) {c : Fin s.slabs → ℝ × ℝ}
    (hc : (∀ i, fderiv ℝ g (c i) = 0 ∧ g (c i) ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        ∀ p, fderiv ℝ g p = 0 → g p ∈ Icc (s.level i.castSucc) (s.level i.succ) →
          ∃ k : ℤ, p = c i + deck k) ∨
      (s.slabs = 1 ∧ ∀ p, fderiv ℝ g p ≠ 0))
    {T : ℝ × ℝ → Prop} {k : ℕ} (hT : ∀ p, T p → fderiv ℝ g p = 0)
    (hTk : ∀ p, fderiv ℝ g p = 0 →
      (T p ↔ morseIndexB (𝓡∂ 2) (annulusFun g) (annulusPoint p) = k)) (i : Fin s.slabs) :
    T (c i) ↔ ∃ x, IsCriticalPoint (𝓡∂ 2) (hM.adaptedMorseFunction hg).toFun x ∧
      (hM.adaptedMorseFunction hg).toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
      morseIndexB (𝓡∂ 2) (hM.adaptedMorseFunction hg).toFun x = k := by
  constructor
  · intro h
    have h0 := hT _ h
    obtain ⟨h1, h2⟩ := hM.isCriticalPoint_annulusPoint hg h0
    refine ⟨annulusPoint (c i), h1, ?_, (hTk _ h0).1 h⟩
    rw [h2]
    rcases hc with hA | ⟨-, hB⟩
    · exact (hA i).2.1
    · exact absurd h0 (hB _)
  · rintro ⟨x, hx, hxI, hxk⟩
    obtain ⟨p, hp, rfl, hp0⟩ := hg.exists_of_isCriticalPoint hx
    rcases hc with hA | ⟨-, hB⟩
    · rw [(hM.isCriticalPoint_annulusPoint hg hp0).2] at hxI
      obtain ⟨k', hk'⟩ := (hA i).2.2 p hp0 (Ioo_subset_Icc_self hxI)
      rw [hk', annulusPoint_add_deck] at hxk
      exact (hTk _ (hA i).1).2 hxk
    · exact absurd hp0 (hB _)

/-- **Minima plus maxima equal saddles.**  For a slicing of the function induced on the annulus
by a Morse height function, with critical points `c i` in the slabs, the number of slabs whose
critical point is a minimum or a maximum is the number of slabs whose critical point is a
saddle. -/
theorem card_isMinAt_add_card_isMaxAt (hM : IsMorseHeight g) (hg : IsAnnulusHeight g)
    (s : (hM.adaptedMorseFunction hg).Slicing oin oout) {c : Fin s.slabs → ℝ × ℝ}
    (hc : (∀ i, fderiv ℝ g (c i) = 0 ∧ g (c i) ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        ∀ p, fderiv ℝ g p = 0 → g p ∈ Icc (s.level i.castSucc) (s.level i.succ) →
          ∃ k : ℤ, p = c i + deck k) ∨
      (s.slabs = 1 ∧ ∀ p, fderiv ℝ g p ≠ 0)) :
    Nat.card {i // IsMinAt g (c i)} + Nat.card {i // IsMaxAt g (c i)} =
      Nat.card {i // IsSaddleAt g (c i)} := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (hM.iff_exists_morseIndex hg s hc
      (T := IsMinAt g) (fun p h => h.1) fun p h0 => hM.isMinAt_iff_morseIndex hg h0)),
    Nat.card_congr (Equiv.subtypeEquivRight (hM.iff_exists_morseIndex hg s hc
      (T := IsMaxAt g) (fun p h => h.1) fun p h0 => hM.isMaxAt_iff_morseIndex hg h0)),
    Nat.card_congr (Equiv.subtypeEquivRight (hM.iff_exists_morseIndex hg s hc
      (T := IsSaddleAt g) (fun p h => h.1) fun p h0 => hM.isSaddleAt_iff_morseIndex hg h0))]
  exact s.card_index_zero_add_card_index_two

end IsMorseHeight

/-! ### The slicing of a concordance -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K₀ K₁ : Link 𝓘(ℝ, E) E 1} {F : ℝ × ℝ → E × ℝ}

/-- **The level links of a slicing are connected through the slabs.**  Take a slicing of the
function induced on the annulus by the Morse height of a concordance, with critical points `c i`
in the slabs, level links at all levels, and relations `R i` between the components of
consecutive levels which hold only between components joined inside the slab and which have a
partner for every component of the lower level except one joined to a maximum `c i`, and for
every component of the upper level except one joined to a minimum `c i`.  Then a choice of
components of all levels that is respected by the relations and chooses nothing at the first
level chooses nothing. -/
theorem IsConcordance.eq_false_of_slabJoined (hF : IsConcordance K₀ K₁ F)
    (hM : IsMorseHeight fun p => (F p).2) {oin oout : Fin 1 ≃ ConnectedComponents circle.carrier}
    (s : (hM.adaptedMorseFunction hF.isAnnulusHeight).Slicing oin oout)
    {c : Fin s.slabs → ℝ × ℝ} {n : Fin (s.slabs + 1) → ℕ} {L : ∀ i, Link 𝓘(ℝ, E) E (n i)}
    {γ : ∀ i, Fin (n i) → ℝ → ℝ × ℝ} (hL : ∀ i, IsLevelLink F (s.level i) (L i) (γ i))
    (R : ∀ i : Fin s.slabs, Fin (n i.castSucc) → Fin (n i.succ) → Prop)
    (hR : ∀ i a b, R i a b → SlabJoined (fun p => (F p).2) (s.level i.castSucc) (s.level i.succ)
      (γ i.castSucc a 0) (γ i.succ b 0))
    (hleft : ∀ i a, (∃ b, R i a b) ∨ (IsMaxAt (fun p => (F p).2) (c i) ∧
      SlabJoined (fun p => (F p).2) (s.level i.castSucc) (s.level i.succ) (c i)
        (γ i.castSucc a 0)))
    (hright : ∀ i b, (∃ a, R i a b) ∨ (IsMinAt (fun p => (F p).2) (c i) ∧
      SlabJoined (fun p => (F p).2) (s.level i.castSucc) (s.level i.succ) (c i) (γ i.succ b 0)))
    (S : ∀ i, Fin (n i) → Bool)
    (hS : ∀ (i : Fin s.slabs) a b, R i a b → S i.castSucc a = S i.succ b)
    (h0 : ∀ a, S 0 a = false) : ∀ i a, S i a = false := by
  have hg : IsAnnulusHeight fun p => (F p).2 := hF.isAnnulusHeight
  have he : ∀ i, ∃ e : Fin (n i) ≃ Fin (s.count i),
      ∀ j, s.circle i (e j) = annulusPoint '' range (γ i j) := fun i =>
    hg.exists_equiv_circle_eq _ _ s i (fun j => ((hL i).contDiff j).continuous)
      (fun j t => by rw [(hL i).apply j t]) (fun p hp => (hL i).surj p hp)
      (fun j j' t t' k h => (hL i).eq_of_eq_add_deck hF.isSlabMap h)
      (fun j t => (hL i).eventually_exists_eq hF.isSlabMap (mem_univ _) j t)
  choose e he using he
  have hmem : ∀ i j, annulusPoint (γ i j 0) ∈ s.circle i (e i j) := fun i j => by
    rw [he]
    exact ⟨_, ⟨0, rfl⟩, rfl⟩
  have hlo : ∀ i : Fin s.slabs, 0 ≤ s.level i.castSucc := fun i => (s.level_mem_Icc _).1
  have hhi : ∀ i : Fin s.slabs, s.level i.succ ≤ 1 := fun i => (s.level_mem_Icc _).2
  have hin : ∀ (i : Fin s.slabs) (a : Fin (n i.castSucc)), s.incoming i (e _ a) =
      connectedComponentIn (s.slab i) (annulusPoint (γ i.castSucc a 0)) := fun i a =>
    s.incoming_eq_connectedComponentIn i _ (hmem _ a)
  have hout : ∀ (i : Fin s.slabs) (b : Fin (n i.succ)), s.outgoing i (e _ b) =
      connectedComponentIn (s.slab i) (annulusPoint (γ i.succ b 0)) := fun i b =>
    s.outgoing_eq_connectedComponentIn i _ (hmem _ b)
  have key := s.eq_false_of_relation Nat.one_pos
    (fun i a' b' => R i ((e _).symm a') ((e _).symm b'))
    (fun i a' b' h => by
      have h1 := hin i ((e _).symm a')
      have h2 := hout i ((e _).symm b')
      rw [Equiv.apply_symm_apply] at h1 h2
      rw [h1, h2]
      exact connectedComponentIn_eq
        ((hR i _ _ h).annulusPoint_mem_connectedComponentIn hg (hlo i) (hhi i)))
    (fun i a' => by
      rcases hleft i ((e _).symm a') with ⟨b, hb⟩ | ⟨hmax, hJ⟩
      · exact Or.inl ⟨e _ b, by simpa using hb⟩
      · refine Or.inr ⟨annulusPoint (c i), (hM.isCriticalPoint_annulusPoint hg hmax.1).1,
          (hM.isMaxAt_iff_morseIndex hg hmax.1).1 hmax, ?_⟩
        have h1 := hin i ((e _).symm a')
        rw [Equiv.apply_symm_apply] at h1
        have h2 : connectedComponentIn (s.slab i) (annulusPoint (c i)) =
            connectedComponentIn (s.slab i) _ := connectedComponentIn_eq
          (hJ.annulusPoint_mem_connectedComponentIn hg (hlo i) (hhi i))
        rw [h1, ← h2]
        exact mem_connectedComponentIn (hJ.annulusPoint_mem_preimage hg (hlo i) (hhi i)))
    (fun i b' => by
      rcases hright i ((e _).symm b') with ⟨a, ha⟩ | ⟨hmin, hJ⟩
      · exact Or.inl ⟨e _ a, by simpa using ha⟩
      · refine Or.inr ⟨annulusPoint (c i), (hM.isCriticalPoint_annulusPoint hg hmin.1).1,
          (hM.isMinAt_iff_morseIndex hg hmin.1).1 hmin, ?_⟩
        have h1 := hout i ((e _).symm b')
        rw [Equiv.apply_symm_apply] at h1
        have h2 : connectedComponentIn (s.slab i) (annulusPoint (c i)) =
            connectedComponentIn (s.slab i) _ := connectedComponentIn_eq
          (hJ.annulusPoint_mem_connectedComponentIn hg (hlo i) (hhi i))
        rw [h1, ← h2]
        exact mem_connectedComponentIn (hJ.annulusPoint_mem_preimage hg (hlo i) (hhi i)))
    (fun j a' => S j ((e j).symm a')) (fun i a' b' h => hS i _ _ h) (fun a' => h0 _)
  intro i a
  have := key i (e i a)
  simpa using this

/-- **The slicing of a concordance with Morse height.**  A concordance whose height is a Morse
function with distinct critical values has regular levels `0 = t 0 < ⋯ < t N = 1` with exactly
one critical point `c i`, up to deck translations, in each slab (or no critical point at all and
one slab), such that

* minima plus maxima equal saddles;
* for any level links at these levels and any relations `R i` between the components of
  consecutive levels that hold only between components joined inside the slab, and that have a
  partner for every component of the lower level except one joined to a maximum `c i` and for
  every component of the upper level except one joined to a minimum `c i`: a choice of
  components of all levels that is respected by the relations and chooses nothing at level `0`
  chooses nothing. -/
theorem IsConcordance.exists_slicing (hF : IsConcordance K₀ K₁ F)
    (hM : IsMorseHeight fun p => (F p).2) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (c : Fin N → ℝ × ℝ), StrictMono t ∧ t 0 = 0 ∧
      t (Fin.last N) = 1 ∧
      (∀ i p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ≠ t i) ∧
      ((∀ i, fderiv ℝ (fun p => (F p).2) (c i) = 0 ∧
          (F (c i)).2 ∈ Ioo (t i.castSucc) (t i.succ) ∧
          ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc (t i.castSucc) (t i.succ) →
            ∃ k : ℤ, p = c i + deck k) ∨
        (N = 1 ∧ ∀ p, fderiv ℝ (fun p => (F p).2) p ≠ 0)) ∧
      Nat.card {i // IsMinAt (fun p => (F p).2) (c i)} +
          Nat.card {i // IsMaxAt (fun p => (F p).2) (c i)} =
        Nat.card {i // IsSaddleAt (fun p => (F p).2) (c i)} ∧
      ∀ (n : Fin (N + 1) → ℕ) (L : ∀ i, Link 𝓘(ℝ, E) E (n i))
        (γ : ∀ i, Fin (n i) → ℝ → ℝ × ℝ), (∀ i, IsLevelLink F (t i) (L i) (γ i)) →
        ∀ R : ∀ i : Fin N, Fin (n i.castSucc) → Fin (n i.succ) → Prop,
          (∀ i a b, R i a b → SlabJoined (fun p => (F p).2) (t i.castSucc) (t i.succ)
            (γ i.castSucc a 0) (γ i.succ b 0)) →
          (∀ i a, (∃ b, R i a b) ∨ (IsMaxAt (fun p => (F p).2) (c i) ∧
            SlabJoined (fun p => (F p).2) (t i.castSucc) (t i.succ) (c i) (γ i.castSucc a 0))) →
          (∀ i b, (∃ a, R i a b) ∨ (IsMinAt (fun p => (F p).2) (c i) ∧
            SlabJoined (fun p => (F p).2) (t i.castSucc) (t i.succ) (c i) (γ i.succ b 0))) →
          ∀ S : ∀ i, Fin (n i) → Bool,
            (∀ (i : Fin N) a b, R i a b → S i.castSucc a = S i.succ b) →
            (∀ a, S 0 a = false) → ∀ i a, S i a = false := by
  have hg : IsAnnulusHeight fun p => (F p).2 := hF.isAnnulusHeight
  have hfin : Finite (ConnectedComponents circle.carrier) :=
    Nat.finite_of_card_ne_zero (by rw [card_connectedComponents_circle]; exact one_ne_zero)
  obtain ⟨s⟩ := (hM.adaptedMorseFunction hg).nonempty_slicing
    (Finite.equivFinOfCardEq card_connectedComponents_circle).symm
    (Finite.equivFinOfCardEq card_connectedComponents_circle).symm
  obtain ⟨c, hc⟩ := hM.exists_critical hg s
  exact ⟨s.slabs, s.level, c, s.strictMono_level, s.level_zero, s.level_last,
    fun i p h0 => hM.ne_level hg s i h0, hc, hM.card_isMinAt_add_card_isMaxAt hg s hc,
    fun n L γ hL R hR hleft hright S hS h0 =>
      hF.eq_false_of_slabJoined hM s hL R hR hleft hright S hS h0⟩

end Knot
