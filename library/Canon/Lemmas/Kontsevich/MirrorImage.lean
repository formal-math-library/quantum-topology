/-
The Kontsevich integral of the mirror image of a link.
-/
import Canon.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.Integrand
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.ChordDiagram.EndpointsOrder
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The Kontsevich integral of the mirror image

The reflection `(z, t) ↦ (z, -t)` of `ℝ³ = ℂ × ℝ` turns the levels of a link upside down. It
changes the sign of the form of every chord, keeps the product of the signs of its two feet and
reverses the order of the levels, so that the part of degree `m` of the Kontsevich integral is
multiplied by `(-1) ^ m`. This holds for every link, degree by degree and diagram by diagram.

## Main results

* `Kontsevich.integral.isOpen_setOf_isRegularLevel`, `Kontsevich.integral.measurableSet_levels`:
  the regular levels of a link form an open set, and the decreasing sequences of regular levels
  a measurable set.
* `Kontsevich.integral.coefficient_mirror`: the coefficient of a chord diagram with `m` chords in
  the Kontsevich integral of the mirror image is `(-1) ^ m` times its coefficient for the link.
* `Kontsevich.integral_mirror_apply`: the part of degree `m` of the Kontsevich integral of the
  mirror image is `(-1) ^ m` times that of the link.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory Set

variable {n : ℕ}

/-! ### Regular levels -/

/-- The derivative of the height along a component of a link has period `2π`. -/
theorem integral.periodic_deriv_height
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    Function.Periodic (deriv (L.height i)) (2 * Real.pi) := by
  intro x
  have h : (fun y => L.height i (y + 2 * Real.pi)) = L.height i :=
    funext (L.periodic_height i)
  rw [← deriv_comp_add_const, h]

/-- The critical values of the height on a link form a closed set. -/
theorem integral.isClosed_setOf_criticalValue
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    IsClosed {τ : ℝ | ∃ (i : Fin n) (s : ℝ), L.height i s = τ ∧ deriv (L.height i) s = 0} := by
  have h : {τ : ℝ | ∃ (i : Fin n) (s : ℝ), L.height i s = τ ∧ deriv (L.height i) s = 0} =
      ⋃ i : Fin n, L.height i '' (Icc 0 (2 * Real.pi) ∩ {s | deriv (L.height i) s = 0}) := by
    ext τ
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_inter_iff]
    constructor
    · rintro ⟨i, s, hs, hd⟩
      have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 s
      rw [zero_add] at hmem
      refine ⟨i, toIcoMod Real.two_pi_pos 0 s, ⟨⟨hmem.1, hmem.2.le⟩, ?_⟩, ?_⟩
      · rw [← self_sub_toIcoDiv_zsmul, (integral.periodic_deriv_height L i).sub_zsmul_eq]
        exact hd
      · rw [← self_sub_toIcoDiv_zsmul, (L.periodic_height i).sub_zsmul_eq]
        exact hs
    · rintro ⟨i, s, ⟨-, hd⟩, hs⟩
      exact ⟨i, s, hs, hd⟩
  rw [h]
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  refine IsCompact.image ?_ (L.contDiff_height i).continuous
  exact isCompact_Icc.inter_right
    (isClosed_eq ((L.contDiff_height i).continuous_deriv (by simp)) continuous_const)

/-- The regular levels of a link form an open set. -/
theorem integral.isOpen_setOf_isRegularLevel
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    IsOpen {τ : ℝ | integral.IsRegularLevel L τ} := by
  have h : {τ : ℝ | integral.IsRegularLevel L τ} =
      (⋃ p : Fin n × ℝ, ⋃ q : Fin n × ℝ, Ioo (L.height p.1 p.2) (L.height q.1 q.2)) ∩
        {τ : ℝ | ∃ (i : Fin n) (s : ℝ), L.height i s = τ ∧ deriv (L.height i) s = 0}ᶜ := by
    ext τ
    simp only [integral.IsRegularLevel, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_Ioo,
      mem_compl_iff, not_exists, not_and]
  rw [h]
  exact (isOpen_iUnion fun p => isOpen_iUnion fun q => isOpen_Ioo).inter
    (integral.isClosed_setOf_criticalValue L).isOpen_compl

/-- The decreasing sequences of regular levels of a link form a measurable set. -/
theorem integral.measurableSet_levels
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ) :
    MeasurableSet (integral.levels L m) := by
  have h : integral.levels L m =
      (⋂ i : Fin m, ⋂ j : Fin m, {τ : Fin m → ℝ | i < j → τ j < τ i}) ∩
        ⋂ j : Fin m, (fun τ : Fin m → ℝ => τ j) ⁻¹' {t | integral.IsRegularLevel L t} := by
    ext τ
    simp only [integral.levels, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    exact ⟨fun h => ⟨fun i j hij => h.1 hij, h.2⟩, fun h => ⟨fun i j hij => h.1 i j hij, h.2⟩⟩
  rw [h]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
    (MeasurableSet.iInter fun j => ?_)
  · by_cases hij : i < j
    · simp only [hij, forall_true_left]
      exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    · simp [hij]
  · exact (integral.isOpen_setOf_isRegularLevel L).measurableSet.preimage (measurable_pi_apply j)

/-! ### The ingredients of the integral for the mirror image -/

/-- The mirror image has the same complex coordinate. -/
theorem integral.planar_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    integral.planar L.mirror i = integral.planar L i :=
  rfl

/-- The derivative of the height along the mirror image is the opposite one. -/
theorem integral.deriv_height_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (s : ℝ) : deriv (L.mirror.height i) s = -deriv (L.height i) s := by
  rw [Knot.Link.height_mirror, deriv.fun_neg]

/-- The regular levels of the mirror image are the opposites of the regular levels. -/
theorem integral.isRegularLevel_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (τ : ℝ) :
    integral.IsRegularLevel L.mirror τ ↔ integral.IsRegularLevel L (-τ) := by
  unfold integral.IsRegularLevel
  simp only [integral.deriv_height_mirror]
  simp only [Knot.Link.height_mirror]
  refine and_congr ⟨?_, ?_⟩ (forall₂_congr fun i s => ?_)
  · rintro ⟨p, q, hp, hq⟩
    exact ⟨q, p, by linarith, by linarith⟩
  · rintro ⟨p, q, hp, hq⟩
    exact ⟨q, p, by linarith, by linarith⟩
  · rw [neg_eq_iff_eq_neg, neg_ne_zero]

/-- The chords of the mirror image at a level are the chords of the link at the opposite
level. -/
theorem integral.isChord_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (τ : ℝ)
    (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    integral.IsChord L.mirror τ q ↔ integral.IsChord L (-τ) q := by
  unfold integral.IsChord
  simp only [Knot.Link.height_mirror, neg_eq_iff_eq_neg]

/-- The slope of a branch of the mirror image is the opposite one. -/
theorem integral.slope_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p : Fin n × ℝ) : integral.slope L.mirror p = -integral.slope L p := by
  unfold integral.slope
  rw [integral.planar_mirror, integral.deriv_height_mirror, Complex.ofReal_neg, div_neg]

/-- The form of a chord of the mirror image is the opposite one. -/
theorem integral.chordForm_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    integral.chordForm L.mirror q = -integral.chordForm L q := by
  unfold integral.chordForm
  rw [integral.slope_mirror, integral.slope_mirror, integral.planar_mirror,
    integral.planar_mirror, ← neg_div]
  congr 1
  ring

/-- At a point that is not critical, the sign of the mirror image is the opposite one. -/
theorem integral.sign_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {p : Fin n × ℝ} (h : deriv (L.height p.1) p.2 ≠ 0) :
    integral.sign L.mirror p = -integral.sign L p := by
  unfold integral.sign
  rw [integral.deriv_height_mirror]
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [if_neg (by linarith), if_pos h1, neg_neg]
  · rw [if_pos (by linarith), if_neg (by linarith)]

/-! ### The change of levels -/

/-- The opposite levels in the opposite order, as a measurable equivalence of the space of
sequences of `m` levels. -/
def integral.oppositeLevels (m : ℕ) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) Fin.revPerm).trans
    (MeasurableEquiv.neg (Fin m → ℝ))

/-- The `j`-th of the opposite levels is the opposite of the level number `m - 1 - j`. -/
theorem integral.oppositeLevels_apply (m : ℕ) (τ : Fin m → ℝ) (j : Fin m) :
    integral.oppositeLevels m τ j = -τ j.rev := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ : Fin m => ℝ) τ j.rev
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h
  rw [integral.oppositeLevels, MeasurableEquiv.trans_apply]
  exact congrArg Neg.neg h

/-- Passing to the opposite levels in the opposite order preserves the volume. -/
theorem integral.measurePreserving_oppositeLevels (m : ℕ) :
    MeasurePreserving (integral.oppositeLevels m) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) Fin.revPerm).trans
    (Measure.measurePreserving_neg volume)

/-- The decreasing sequences of regular levels of the mirror image are the opposites, in the
opposite order, of those of the link. -/
theorem integral.levels_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ) :
    integral.levels L.mirror m = integral.oppositeLevels m ⁻¹' integral.levels L m := by
  ext τ
  simp only [integral.levels, mem_ofPred_eq, mem_preimage, integral.isRegularLevel_mirror]
  refine and_congr ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩ ⟨fun h j => ?_, fun h j => ?_⟩
  · rw [integral.oppositeLevels_apply, integral.oppositeLevels_apply, neg_lt_neg_iff]
    exact h (Fin.rev_lt_rev.2 hij)
  · have h1 := h (Fin.rev_lt_rev.2 hij)
    rw [integral.oppositeLevels_apply, integral.oppositeLevels_apply, neg_lt_neg_iff,
      Fin.rev_rev, Fin.rev_rev] at h1
    exact h1
  · rw [integral.oppositeLevels_apply]
    exact h j.rev
  · have h1 := h j.rev
    rw [integral.oppositeLevels_apply, Fin.rev_rev] at h1
    exact h1

/-- The opposite levels in the opposite order of a decreasing sequence are decreasing. -/
theorem integral.strictAnti_oppositeLevels {m : ℕ} {τ : Fin m → ℝ} (hτ : StrictAnti τ) :
    StrictAnti (integral.oppositeLevels m τ) := by
  intro i j hij
  rw [integral.oppositeLevels_apply, integral.oppositeLevels_apply, neg_lt_neg_iff]
  exact hτ (Fin.rev_lt_rev.2 hij)

/-! ### The pairings -/

/-- The feet of a pairing whose chords lie at pairwise different levels are pairwise distinct. -/
theorem integral.feet_injective
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    {τ : Fin m → ℝ} (hτ : Function.Injective τ) {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (hP : ∀ j, integral.IsChord L (τ j) (P j)) (j : Fin m) (s : Bool) (j' : Fin m) (s' : Bool)
    (h : (bif s then (P j).2 else (P j).1) = bif s' then (P j').2 else (P j').1) :
    j = j' ∧ s = s' := by
  have h1 : ∀ (j : Fin m) (s : Bool), L.height (bif s then (P j).2 else (P j).1).1
      (bif s then (P j).2 else (P j).1).2 = τ j := by
    intro j s
    cases s
    · exact (hP j).2.2.1
    · exact (hP j).2.2.2.1
  have hj : j = j' := by
    apply hτ
    rw [← h1 j s, ← h1 j' s', h]
  subst hj
  refine ⟨rfl, ?_⟩
  have hlt := (hP j).2.2.2.2
  cases s <;> cases s'
  · rfl
  · exact absurd (congrArg toLex h) hlt.ne
  · exact absurd (congrArg toLex h.symm) hlt.ne
  · rfl

/-- The diagram of a pairing whose chords lie at pairwise different levels does not depend on
the order in which the chords are listed. -/
theorem integral.ofEndpoints_rev
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    {τ : Fin m → ℝ} (hτ : Function.Injective τ) {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (hP : ∀ j, integral.IsChord L (τ j) (P j)) :
    ofEndpoints (fun j b => bif b then (P j.rev).2 else (P j.rev).1) =
      ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) := by
  have h := ofEndpoints_relabel (fun j b => bif b then (P j).2 else (P j).1)
    (integral.feet_injective L hτ hP) Fin.revPerm fun _ => false
  simpa using h

/-- Listing the chords of a pairing in the opposite order is a bijection from the pairings of the
mirror image at decreasing levels onto the pairings of the link at the opposite levels, with the
same diagram. -/
theorem integral.bijOn_pairings_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    (D : OnCircles n) {τ : Fin m → ℝ} (hτ : StrictAnti τ) :
    BijOn (fun (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) (j : Fin m) => P j.rev)
      (integral.pairings L.mirror D τ)
      (integral.pairings L D (integral.oppositeLevels m τ)) := by
  have hinj : Function.Injective fun j => -τ j := fun i j h => hτ.injective (neg_injective h)
  refine ⟨?_, ?_, ?_⟩
  · rintro P ⟨hP, hD⟩
    have hP' : ∀ j, integral.IsChord L (-τ j) (P j) :=
      fun j => (integral.isChord_mirror L _ _).1 (hP j)
    refine ⟨fun j => ?_, ?_⟩
    · rw [integral.oppositeLevels_apply]
      exact hP' j.rev
    · rw [← hD]
      exact integral.ofEndpoints_rev L hinj hP'
  · intro P _ Q _ h
    funext j
    have h1 := congrFun h j.rev
    simpa using h1
  · rintro Q ⟨hQ, hD⟩
    refine ⟨fun j => Q j.rev, ⟨fun j => ?_, ?_⟩, ?_⟩
    · have h1 := hQ j.rev
      rw [integral.oppositeLevels_apply, Fin.rev_rev] at h1
      exact (integral.isChord_mirror L _ _).2 h1
    · rw [← hD]
      exact integral.ofEndpoints_rev L (integral.strictAnti_oppositeLevels hτ).injective hQ
    · funext j
      simp

/-- The weight of a pairing at regular levels for the mirror image is `(-1) ^ m` times its
weight for the link, `m` being the number of chords: the form of each chord changes sign and so
do the signs of its two feet. -/
theorem integral.weight_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    {τ : Fin m → ℝ} (hτ : ∀ j, integral.IsRegularLevel L (τ j))
    {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)} (hP : ∀ j, integral.IsChord L (τ j) (P j)) :
    integral.weight L.mirror P = (-1) ^ m * integral.weight L P := by
  unfold integral.weight
  have h : ∀ j, integral.sign L.mirror (P j).1 * integral.sign L.mirror (P j).2 *
      integral.chordForm L.mirror (P j) =
        -(integral.sign L (P j).1 * integral.sign L (P j).2 * integral.chordForm L (P j)) := by
    intro j
    rw [integral.sign_mirror L ((hτ j).2 _ _ (hP j).2.2.1),
      integral.sign_mirror L ((hτ j).2 _ _ (hP j).2.2.2.1), integral.chordForm_mirror]
    ring
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

/-- The integrand of the mirror image at decreasing regular levels is `(-1) ^ m` times the
integrand of the link at the opposite levels. -/
theorem integral.integrand_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) {τ : Fin m → ℝ} (hτ : τ ∈ integral.levels L.mirror m) :
    integral.integrand L.mirror m D τ =
      (-1) ^ m * integral.integrand L m D (integral.oppositeLevels m τ) := by
  unfold integral.integrand
  rw [mul_finsum_mem]
  refine finsum_mem_eq_of_bijOn _ (integral.bijOn_pairings_mirror L D hτ.1) fun P hP => ?_
  have hreg : ∀ j, integral.IsRegularLevel L (-τ j) :=
    fun j => (integral.isRegularLevel_mirror L _).1 (hτ.2 j)
  have hch : ∀ j, integral.IsChord L (-τ j) (P j) :=
    fun j => (integral.isChord_mirror L _ _).1 (hP.1 j)
  rw [integral.weight_mirror L hreg hch]
  congr 1
  exact (Equiv.prod_comp Fin.revPerm _).symm

/-! ### The integral -/

/-- The coefficient of a chord diagram with `m` chords in the Kontsevich integral of the mirror
image of a link is `(-1) ^ m` times its coefficient in the Kontsevich integral of the link. -/
theorem integral.coefficient_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) :
    integral.coefficient L.mirror m D = (-1) ^ m * integral.coefficient L m D := by
  rw [integral.coefficient_eq, integral.coefficient_eq,
    setIntegral_congr_fun (integral.measurableSet_levels L.mirror m)
      (fun τ hτ => integral.integrand_mirror L m D hτ),
    integral_const_mul, integral.levels_mirror,
    (integral.measurePreserving_oppositeLevels m).setIntegral_preimage_emb
      (integral.oppositeLevels m).measurableEmbedding]
  ring

/-- The part of degree `m` of the Kontsevich integral of the mirror image of a link is
`(-1) ^ m` times the part of degree `m` of the Kontsevich integral of the link. -/
theorem integral.term_mirror
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ) :
    integral.term L.mirror m = (-1 : ℂ) ^ m • integral.term L m := by
  unfold integral.term
  rw [smul_finsum]
  refine finsum_congr fun D => ?_
  rw [smul_finsum]
  refine finsum_congr fun _ => ?_
  rw [integral.coefficient_mirror, mul_smul]

/-- The Kontsevich integral of the mirror image of a link: its part of degree `m` is `(-1) ^ m`
times that of the Kontsevich integral of the link. -/
theorem integral_mirror_apply
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ) :
    (integral L.mirror m : ReducedSpace ℂ n) = (-1 : ℂ) ^ m • (integral L m : ReducedSpace ℂ n) :=
  integral.term_mirror L m

end Kontsevich
