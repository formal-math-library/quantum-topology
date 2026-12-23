/-
The mirror image of a skein triple of oriented links: reversing the orientation of the manifold.
-/
import Canon.Lemmas.Knot.SkeinTriple.Pictures
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.FlatLink

/-!
# Reversing the orientation exchanges the two crossings of a skein triple

The reflection `Knot.mirrorMap` of `ℝ³` in the plane `z = 0` exchanges the standard positive
crossing with its mirror image, keeps the standard smoothing and reverses the orientation.  Hence
a skein triple `(L₊, L₋, L₀)` of an oriented manifold with the reversed orientation is a skein
triple `(L₋, L₊, L₀)` of the manifold: which of the two crossings is positive depends on the
orientation of the manifold, and the smoothing does not.

## Main results

* `Knot.reverses_mirrorMap`: the reflection in the plane `z = 0` reverses the standard
  orientation of `ℝ³`.
* `Skein.IsOrientedBall.comp_mirrorMap`: an oriented coordinate ball of the manifold with the
  reversed orientation, composed with the reflection, is an oriented coordinate ball of the
  manifold.
* `Knot.IsSkeinTriple.ne`: the links `L₊` and `L₋` of a skein triple are different.
* `Knot.IsSkeinTriple.finrank_eq`, `Knot.IsTrivialKnot.finrank_eq`: skein triples and trivial
  knots in coordinate balls exist only in dimension three.
* `Knot.IsSkeinTriple.of_neg`, `Knot.isSkeinTriple_neg_iff`:
  `IsSkeinTriple (-o) L₊ L₋ L₀ ↔ IsSkeinTriple o L₋ L₊ L₀` in a Hausdorff manifold.
* `Knot.IsTrivialKnot.of_neg`, `Knot.isTrivialKnot_neg_iff`: trivial knots do not depend on the
  orientation.
-/

open scoped Manifold ContDiff

open Set Skein

noncomputable section

namespace Knot

/-! ### The reflection in the plane of height zero -/

/-- The reflection in the plane `z = 0` fixes the points of that plane. -/
theorem mirrorMap_eq_self {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 = 0) : mirrorMap p = p := by
  ext k
  fin_cases k <;> simp [mirrorMap_apply, h]

/-- The reflection in the plane `z = 0` maps the standard cube onto itself. -/
theorem image_mirrorMap_standardBall : mirrorMap '' standardBall = standardBall := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact mirrorMap_mem_standardBall hq
  · intro hp
    exact ⟨mirrorMap p, mirrorMap_mem_standardBall hp, mirrorMap_mirrorMap p⟩

/-- The reflection in the plane `z = 0` has determinant `-1`. -/
theorem det_mirrorMap :
    LinearMap.det (mirrorMap.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (mirrorMap.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      !![1, 0, 0; 0, 1, 0; 0, 0, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [mirrorMap_apply]
  rw [h]
  simp [Matrix.det_fin_three]

/-- The reflection in the plane `z = 0` reverses the standard orientation of `ℝ³`. -/
theorem reverses_mirrorMap :
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) mirrorMap := by
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv mirrorMap
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  have hmap : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      mirrorMap.toLinearEquiv
      (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      -Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp), det_mirrorMap]
    norm_num
  rw [hmap] at h
  exact h

end Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An oriented coordinate ball of the manifold with the reversed orientation, composed with the
reflection of `ℝ³` in the plane `z = 0`, is an oriented coordinate ball of the manifold. -/
theorem Skein.IsOrientedBall.comp_mirrorMap {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall (-o) φ) :
    IsOrientedBall o (φ ∘ Knot.mirrorMap) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have h2' : (-Manifold.Orientation.euclidean 3).Preserves o φ := by
    rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
    exact h2
  have hm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      Knot.mirrorMap := (Knot.mirrorMap.contDiff (n := ∞)).contMDiff
  refine ⟨h1.comp hm, fun x => ?_, ?_⟩
  · have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (Knot.mirrorMap x) :=
      h1.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        Knot.mirrorMap x := hm.mdifferentiableAt (by simp)
    exact (h2' (Knot.mirrorMap x)).comp (Knot.reverses_mirrorMap x) hd1 hd2
  · intro p hp q hq hpq
    have e := h3 (Knot.mirrorMap_mem_standardBall hp) (Knot.mirrorMap_mem_standardBall hq) hpq
    rw [← Knot.mirrorMap_mirrorMap p, e, Knot.mirrorMap_mirrorMap]

namespace Knot

variable {n m : ℕ}

/-! ### The two crossings of a skein triple -/

/-- **The links `L₊` and `L₋` of a skein triple are different**: over the centre of the crossing
the upper strand of `L₊` is at the height `1` and the strand of `L₋` with the same parameter is
at the height `-1`. -/
theorem IsSkeinTriple.ne {o : Manifold.Orientation I M} {Lp Lm : Link I M n} {L0 : Link I M m}
    (h : IsSkeinTriple o Lp Lm L0) : Lp ≠ Lm := by
  obtain ⟨φ, hφ, ⟨i, j, a, b, c, d, -, -, hov, -⟩, -⟩ := h
  rintro rfl
  obtain ⟨h1, h2⟩ := hov 0 (by norm_num)
  have hmem : overArc 0 ∈ standardBall := overArc_mem_standardBall (by norm_num)
  have e := hφ.2.2 hmem (mirrorMap_mem_standardBall hmem) (h1.symm.trans h2)
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp [overArc, mirrorMap_apply, hill_zero] at e2
  linarith

/-- A skein triple exists only in a manifold of dimension three. -/
theorem IsSkeinTriple.finrank_eq {o : Manifold.Orientation I M} {Lp Lm : Link I M n}
    {L0 : Link I M m} (h : IsSkeinTriple o Lp Lm L0) : Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  exact hφ.finrank_eq

/-- A trivial knot in a coordinate ball exists only in a manifold of dimension three. -/
theorem IsTrivialKnot.finrank_eq {o : Manifold.Orientation I M} {T : Link I M 1}
    (h : IsTrivialKnot o T) : Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  exact hφ.finrank_eq

/-- The points of the standard crossing in the standard cube are the points of its two
strands. -/
theorem exists_arc_of_mem_crossingArcs {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ crossingArcs ∩ standardBall) :
    ∃ t ∈ Icc (-3 : ℝ) 3, p = overArc t ∨ p = underArc t := by
  obtain ⟨hp1 | hp1, hp2⟩ := hp
  · refine ⟨p 0, abs_le.1 (hp2 0), Or.inl ?_⟩
    ext k
    fin_cases k <;> simp [overArc, hp1.1, hp1.2]
  · refine ⟨p 1, abs_le.1 (hp2 1), Or.inr ?_⟩
    ext k
    fin_cases k <;> simp [underArc, hp1.1, hp1.2]

omit [IsManifold I ∞ M] in
/-- In a skein triple, where `L₊` is in the ball it is on the standard crossing and `L₋` is at
the mirror image of the same point. -/
theorem exists_mirrorMap_of_mem_image_standardBall {Lp Lm : Link I M n}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {i j : Fin n} {a b c d : ℝ}
    (hov : ∀ t ∈ Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
      Lm i (a + c * t) = φ (mirrorMap (overArc t)))
    (hun : ∀ t ∈ Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
      Lm j (b + d * t) = φ (mirrorMap (underArc t)))
    (hcar : Lp.carrier ∩ φ '' standardBall = φ '' (crossingArcs ∩ standardBall)) (k : Fin n)
    (s : ℝ) (hks : Lp k s ∈ φ '' standardBall) :
    ∃ p ∈ crossingArcs ∩ standardBall, Lp k s = φ p ∧ Lm k s = φ (mirrorMap p) := by
  have hmem : Lp k s ∈ Lp.carrier ∩ φ '' standardBall := ⟨Link.apply_mem_carrier Lp k s, hks⟩
  rw [hcar] at hmem
  obtain ⟨p, hp, hpe⟩ := hmem
  refine ⟨p, hp, hpe.symm, ?_⟩
  obtain ⟨t, ht, rfl | rfl⟩ := exists_arc_of_mem_crossingArcs hp
  · obtain ⟨rfl, z, hz⟩ := Lp.injective ((hov t ht).1.trans hpe)
    have e : a + c * t = s + z * (2 * Real.pi) := le_antisymm (sub_le_iff_le_add'.1 hz.le)
        (le_sub_iff_add_le'.1 hz.ge)
    rw [← (hov t ht).2, e]
    exact ((Lm.periodic i).int_mul z s).symm
  · obtain ⟨rfl, z, hz⟩ := Lp.injective ((hun t ht).1.trans hpe)
    have e : b + d * t = s + z * (2 * Real.pi) := le_antisymm (sub_le_iff_le_add'.1 hz.le)
        (le_sub_iff_add_le'.1 hz.ge)
    rw [← (hun t ht).2, e]
    exact ((Lm.periodic j).int_mul z s).symm

/-- **Reversing the orientation of the manifold exchanges the two crossings**: a skein triple
`(L₊, L₋, L₀)` for the reversed orientation is a skein triple `(L₋, L₊, L₀)` for the
orientation.  The ball of the second triple is the ball of the first composed with the
reflection in the plane `z = 0`. -/
theorem IsSkeinTriple.of_neg [T2Space M] {o : Manifold.Orientation I M} {Lp Lm : Link I M n}
    {L0 : Link I M m} (h : IsSkeinTriple (-o) Lp Lm L0) : IsSkeinTriple o Lm Lp L0 := by
  obtain ⟨φ, hφ, ⟨i, j, a, b, c, d, hc, hd, hov, hun⟩, hcar, hout, h0in, h0out, hdir⟩ := h
  have hball : (φ ∘ mirrorMap) '' standardBall = φ '' standardBall := by
    rw [image_comp, image_mirrorMap_standardBall]
  -- the three links and the ball
  have key := fun k s => exists_mirrorMap_of_mem_image_standardBall hov hun hcar k s
  have hin : ∀ k s, Lp k s ∈ φ '' standardBall → Lm k s ∈ φ '' standardBall := by
    intro k s hks
    obtain ⟨p, hp, -, hpm⟩ := key k s hks
    exact hpm ▸ mem_image_of_mem φ (mirrorMap_mem_standardBall hp.2)
  have hout' : ∀ k s, Lm k s ∉ φ '' standardBall → Lp k s = Lm k s := fun k s hks =>
    (hout k s fun hp => hks (hin k s hp)).symm
  -- the image of the ball is closed
  have hclosed : IsClosed (φ '' standardBall) :=
    ((isCompact_centredCube (r := 3) (by norm_num)).image hφ.1.continuous).isClosed
  refine ⟨φ ∘ mirrorMap, hφ.comp_mirrorMap, ⟨i, j, a, b, c, d, hc, hd, fun t ht => ?_,
    fun t ht => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(hov t ht).2, by
      rw [Function.comp_apply, mirrorMap_mirrorMap]
      exact (hov t ht).1⟩
  · exact ⟨(hun t ht).2, by
      rw [Function.comp_apply, mirrorMap_mirrorMap]
      exact (hun t ht).1⟩
  · -- the crossing of `Lm` in the ball
    rw [hball]
    ext q
    constructor
    · rintro ⟨hq, hqb⟩
      obtain ⟨k, s, rfl⟩ := Link.mem_carrier.1 hq
      have hks : Lp k s ∈ φ '' standardBall := by
        by_contra hks
        exact hks (hout k s hks ▸ hqb)
      obtain ⟨p, hp, -, hpm⟩ := key k s hks
      exact ⟨p, hp, hpm.symm⟩
    · rintro ⟨p, hp, rfl⟩
      have hmem : φ p ∈ Lp.carrier ∩ φ '' standardBall := by
        rw [hcar]
        exact mem_image_of_mem φ hp
      obtain ⟨k, s, hks⟩ := Link.mem_carrier.1 hmem.1
      obtain ⟨p', hp', hpe, hpm⟩ := key k s (hks ▸ hmem.2)
      have e : p' = p := hφ.2.2 hp'.2 hp.2 (hpe.symm.trans hks)
      rw [e] at hpm
      refine ⟨?_, mem_image_of_mem φ (mirrorMap_mem_standardBall hp.2)⟩
      rw [Function.comp_apply, ← hpm]
      exact Link.apply_mem_carrier Lm k s
  · intro k s hks
    rw [hball] at hks
    exact hout' k s hks
  · -- the smoothing lies in the plane of the reflection
    rw [hball, h0in]
    refine (image_congr fun p hp => ?_).symm
    rw [Function.comp_apply, mirrorMap_eq_self hp.1.1]
  · rw [hball, h0out]
    ext q
    constructor
    · rintro ⟨hq, hqb⟩
      obtain ⟨k, s, rfl⟩ := Link.mem_carrier.1 hq
      exact ⟨hout k s hqb ▸ Link.apply_mem_carrier Lm k s, hqb⟩
    · rintro ⟨hq, hqb⟩
      obtain ⟨k, s, rfl⟩ := Link.mem_carrier.1 hq
      exact ⟨hout' k s hqb ▸ Link.apply_mem_carrier Lp k s, hqb⟩
  · -- the direction of the smoothing outside the ball
    intro k u l s hkl hls
    rw [hball] at hls
    have hls' : Lp l s ∉ φ '' standardBall := hout' l s hls ▸ hls
    obtain ⟨r, hr, hrd⟩ := hdir k u l s (hkl.trans (hout' l s hls).symm) hls'
    refine ⟨r, hr, ?_⟩
    have hev : Lm l =ᶠ[nhds s] Lp l := by
      have hopen : IsOpen {s' : ℝ | Lp l s' ∉ φ '' standardBall} :=
        hclosed.isOpen_compl.preimage (Lp.contMDiff l).continuous
      filter_upwards [hopen.mem_nhds hls'] with s' hs'
      exact hout l s' hs'
    rw [hrd, hev.mfderiv_eq]
    rfl

/-- Reversing the orientation of a Hausdorff manifold exchanges the two crossings of a skein
triple. -/
theorem isSkeinTriple_neg_iff [T2Space M] {o : Manifold.Orientation I M} {Lp Lm : Link I M n}
    {L0 : Link I M m} : IsSkeinTriple (-o) Lp Lm L0 ↔ IsSkeinTriple o Lm Lp L0 :=
  ⟨IsSkeinTriple.of_neg, fun h => IsSkeinTriple.of_neg (o := -o) (by
    rw [Manifold.Orientation.neg_neg]
    exact h)⟩

/-! ### Trivial knots -/

/-- **A trivial knot of the manifold with the reversed orientation is a trivial knot of the
manifold**: the standard unknot lies in the plane `z = 0`, which the reflection fixes. -/
theorem IsTrivialKnot.of_neg {o : Manifold.Orientation I M} {T : Link I M 1}
    (h : IsTrivialKnot (-o) T) : IsTrivialKnot o T := by
  obtain ⟨φ, hφ, hT⟩ := h
  refine ⟨φ ∘ mirrorMap, hφ.comp_mirrorMap, fun t => ?_⟩
  rw [hT t, Function.comp_apply, mirrorMap_eq_self (unknot_apply_two 0 t)]

/-- Trivial knots do not depend on the orientation of the manifold. -/
theorem isTrivialKnot_neg_iff {o : Manifold.Orientation I M} {T : Link I M 1} :
    IsTrivialKnot (-o) T ↔ IsTrivialKnot o T :=
  ⟨IsTrivialKnot.of_neg, fun h => IsTrivialKnot.of_neg (o := -o) (by
    rw [Manifold.Orientation.neg_neg]
    exact h)⟩

end Knot
