/-
Moving a frame of a hyperbolic manifold by the isometries along the universal covering.
-/
import Canon.Lemmas.Hyperbolic.SpinLift.Frames
import Canon.Lemmas.Manifold.FrameBundleLift
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.FundamentalGroup.Product

/-!
# Transported frames

The transporters of a developing pair at `q₀` are the pairs `(q, A)` of a point of the universal
covering and a matrix of `SL(2, ℂ)` whose isometry carries `dev q₀` to `dev q`. They form a
simply connected space, the product of the covering with `SU(2)`. A transporter moves a positive
frame `p` at the projection of `q₀` to a positive frame at the projection of `q`: the one whose
developed frame is the image of that of `p`.

* `Hyperbolic.DevelopingPair.transporters P q₀`, with
  `Hyperbolic.DevelopingPair.simplyConnectedSpace_transporters`.
* `Hyperbolic.DevelopingPair.transportFrame`: the moved frame, continuous in the transporter.
-/

open Filter Topology
open scoped Manifold MatrixGroups
open Module Manifold Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace OrientedFrameBundle

/-- A matrix of `SL(2, ℂ)` fixes the base point of the upper half-space exactly when it is
unitary. -/
theorem moebius_basePoint_eq_iff (A : SL(2, ℂ)) :
    moebius A basePoint = basePoint ↔
      (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.det_coe
    rwa [Matrix.det_fin_two] at this
  have hden : denom A basePoint = Complex.normSq (A 1 1) + Complex.normSq (A 1 0) := by
    simp [denom, basePoint_z, basePoint_t]
  have hmoe : moebius A basePoint = A • basePoint := rfl
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, hmoe]
  constructor
  · intro h
    have ht : Complex.normSq (A 1 1) + Complex.normSq (A 1 0) = 1 := by
      have h1 := congrArg UpperHalfSpace.t h
      rw [smul_t, hden, basePoint_t, one_div, inv_eq_one] at h1
      exact h1
    have hz : A 0 1 * (starRingEnd ℂ) (A 1 1) + A 0 0 * (starRingEnd ℂ) (A 1 0) = 0 := by
      have h1 := congrArg UpperHalfSpace.z h
      rw [smul_z, hden, ht] at h1
      simpa [basePoint_z, basePoint_t] using h1
    have htC : A 1 1 * (starRingEnd ℂ) (A 1 1) + A 1 0 * (starRingEnd ℂ) (A 1 0) = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]
      exact_mod_cast ht
    have ha : A 0 0 = (starRingEnd ℂ) (A 1 1) := by
      linear_combination (starRingEnd ℂ) (A 1 1) * hdet + A 1 0 * hz - A 0 0 * htC
    have hb : A 0 1 = -(starRingEnd ℂ) (A 1 0) := by
      linear_combination -(starRingEnd ℂ) (A 1 0) * hdet + A 1 1 * hz - A 0 1 * htC
    refine ⟨?_, A.det_coe⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb] <;>
      first
        | linear_combination htC
        | ring1
  · rintro ⟨hu, -⟩
    have h11 := congrFun (congrFun hu 1) 1
    have h01 := congrFun (congrFun hu 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj] at h11 h01
    have ht : Complex.normSq (A 1 1) + Complex.normSq (A 1 0) = 1 := by
      have h2 : Complex.normSq (A 1 0) + Complex.normSq (A 1 1) = 1 := by exact_mod_cast h11
      linarith
    refine UpperHalfSpace.ext ?_ ?_
    · rw [smul_z, hden, ht]
      simp [basePoint_z, basePoint_t]
      linear_combination h01
    · rw [smul_t, hden, ht, div_one]

/-- The inverse of the Möbius transformation of the matrix of a point carries the point to the
base point. -/
theorem moebius_toPointMatrix_inv (z : UpperHalfSpace) :
    moebius (toPointMatrix z)⁻¹ z = basePoint := by
  have h : moebius ((toPointMatrix z)⁻¹ * toPointMatrix z) basePoint = basePoint := by
    rw [inv_mul_cancel, map_one]
    rfl
  rwa [map_mul, IsometryEquiv.mul_apply, moebius_toPointMatrix] at h

/-- For a continuous map `f` from a simply connected space to `H³`, the pairs of a point `y` and
a matrix whose isometry carries `z₀` to `f y` form a simply connected space. -/
theorem simplyConnectedSpace_setOf_moebius_eq {Y : Type*} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] {f : Y → UpperHalfSpace} (hf : Continuous f) (z₀ : UpperHalfSpace) :
    SimplyConnectedSpace {x : Y × SL(2, ℂ) | moebius x.2 z₀ = f x.1} := by
  have : SimplyConnectedSpace (specialUnitaryGroup (Fin 2) ℂ) :=
    Gauge.simplyConnectedSpace_specialUnitaryGroup_two
  have : SimplyConnectedSpace (Y × specialUnitaryGroup (Fin 2) ℂ) := SimplyConnectedSpace.prod
  let S : specialUnitaryGroup (Fin 2) ℂ → SL(2, ℂ) := fun U =>
    ⟨U.1, (mem_specialUnitaryGroup_iff.1 U.2).2⟩
  have hS : Continuous S := Continuous.subtype_mk continuous_subtype_val _
  have hS' : ∀ U, moebius (S U) basePoint = basePoint := fun U =>
    (moebius_basePoint_eq_iff (S U)).2 U.2
  have hU : ∀ x : {x : Y × SL(2, ℂ) | moebius x.2 z₀ = f x.1},
      moebius ((toPointMatrix (f x.1.1))⁻¹ * x.1.2 * toPointMatrix z₀) basePoint = basePoint :=
    fun x => by
      rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        moebius_toPointMatrix, show moebius x.1.2 z₀ = f x.1.1 from x.2,
        moebius_toPointMatrix_inv]
  have hW : ∀ (y : Y) (U : specialUnitaryGroup (Fin 2) ℂ),
      moebius (toPointMatrix (f y) * S U * (toPointMatrix z₀)⁻¹) z₀ = f y := fun y U => by
    rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      moebius_toPointMatrix_inv, hS', moebius_toPointMatrix]
  let h : {x : Y × SL(2, ℂ) | moebius x.2 z₀ = f x.1} ≃ₜ
      Y × specialUnitaryGroup (Fin 2) ℂ :=
    { toFun := fun x => (x.1.1, ⟨_, (moebius_basePoint_eq_iff _).1 (hU x)⟩)
      invFun := fun y =>
        ⟨(y.1, toPointMatrix (f y.1) * S y.2 * (toPointMatrix z₀)⁻¹), hW y.1 y.2⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (by
        show toPointMatrix _ * ((toPointMatrix _)⁻¹ * x.1.2 * toPointMatrix _) *
          (toPointMatrix _)⁻¹ = x.1.2
        group))
      right_inv := fun y => Prod.ext rfl (Subtype.ext (congrArg
        (fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ))
        (show (toPointMatrix (f y.1))⁻¹ *
            (toPointMatrix (f y.1) * S y.2 * (toPointMatrix z₀)⁻¹) * toPointMatrix z₀ = S y.2 by
          group)))
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp
          ((((continuous_toPointMatrix.comp
            (hf.comp (continuous_fst.comp continuous_subtype_val))).inv).mul
              (continuous_snd.comp continuous_subtype_val)).mul continuous_const)) _)
      continuous_invFun := Continuous.subtype_mk (continuous_fst.prodMk
        (((continuous_toPointMatrix.comp (hf.comp continuous_fst)).mul
          (hS.comp continuous_snd)).mul continuous_const)) _ }
  exact h.toHomotopyEquiv.simplyConnectedSpace

namespace DevelopingPair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {o : Manifold.Orientation I X}
  {P : DevelopingPair e}

/-- The transporters at `q₀`: the pairs of a point `q` of the covering space and a matrix whose
isometry carries `dev q₀` to `dev q`. -/
def transporters (P : DevelopingPair e) (q₀ : E) : Set (E × SL(2, ℂ)) :=
  {x | moebius x.2 (P.dev q₀) = P.dev x.1}

omit [IsManifold I 1 X] [ChartedSpace H X] in
/-- The transporters form a simply connected space. -/
theorem simplyConnectedSpace_transporters (P : DevelopingPair e) (q₀ : E) :
    SimplyConnectedSpace (transporters P q₀) :=
  have := P.simplyConnectedSpace
  simplyConnectedSpace_setOf_moebius_eq P.continuous_dev (P.dev q₀)

/-- The developed frame of a transported frame: the image of the developed frame of `p` at `q₀`
under the differential of the isometry of the transporter. -/
def transportVectors (P : DevelopingPair e) (q₀ : E) (p : OrientedFrameBundle o)
    (A : SL(2, ℂ)) (i : Fin (finrank ℝ V)) : ℂ × ℝ :=
  fderiv ℝ (coordinateMap (moebius A)) (coords (P.dev q₀)) (P.developedFrame q₀ p i)

/-- The determinant of a tuple in a fixed basis is continuous in the tuple. -/
theorem continuous_basis_det {ι W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (B : Basis ι ℝ W) : Continuous fun w : ι → W => B.det w := by
  have : FiniteDimensional ℝ W := B.finiteDimensional_of_finite
  simp only [Basis.det_apply]
  refine (continuous_matrix fun i j => ?_).matrix_det
  simp only [Basis.toMatrix_apply]
  exact (B.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

/-- A transporter moves a positive frame to vectors of the orientation of the positive frames at
its point. -/
theorem exists_transported (hP : P.IsImmersion I) {q₀ : E} (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) (x : transporters P q₀) :
    ∃ p' : OrientedFrameBundle o, p'.1.1 = e.symm (Quotient.mk _ x.1.1) ∧
      (∀ i, p'.1.2 i = pullVector hP (x.1.1, transportVectors P q₀ p x.1.2 i)) ∧
      P.developedFrame x.1.1 p' = transportVectors P q₀ p x.1.2 := by
  have := simplyConnectedSpace_transporters P q₀
  let x₀ : transporters P q₀ := ⟨(q₀, 1), by show moebius 1 _ = _; rw [map_one]; rfl⟩
  let c : Path x₀ x := PathConnectedSpace.somePath x₀ x
  have hcq : Continuous fun t => (c t).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp c.continuous)
  have hcA : Continuous fun t => (c t).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp c.continuous)
  have hγ : Continuous fun t => e.symm (Quotient.mk (MulAction.orbitRel Γ E) (c t).1.1) :=
    P.isQuotientCoveringMap_proj.continuous.comp hcq
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_lift o ⟨_, hγ⟩ p (by
    show p.1.1 = e.symm (Quotient.mk _ (c 0).1.1)
    rw [c.source]
    exact hp)
  obtain ⟨b, L, -, -, -, hLb⟩ := exists_equiv_developedFrame hP q₀ p hp
  set B := b.map L with hB
  have hg : Continuous fun t => fun i => P.developedFrame (c t).1.1 (ℓ t) i :=
    continuous_pi fun i => continuous_developedFrame_comp hP hcq ℓ.continuous hℓ i
  have hw : Continuous fun t => fun i => transportVectors P q₀ p (c t).1.2 i :=
    continuous_pi fun i => by
      have h1 := Continuous.comp (continuous_fderiv_moebius_apply (P.dev q₀))
        (hcA.prodMk (continuous_const (y := P.developedFrame q₀ p i)))
      simpa only [Function.comp_def, transportVectors] using h1
  have hd : Continuous fun t =>
      B.det (P.developedFrame (c t).1.1 (ℓ t)) * B.det (transportVectors P q₀ p (c t).1.2) :=
    ((continuous_basis_det B).comp hg).mul ((continuous_basis_det B).comp hw)
  have hne : ∀ t, B.det (P.developedFrame (c t).1.1 (ℓ t)) *
      B.det (transportVectors P q₀ p (c t).1.2) ≠ 0 := fun t => by
    obtain ⟨b', L', -, -, -, hLb'⟩ := exists_equiv_developedFrame hP _ (ℓ t) (hℓ t)
    refine mul_ne_zero (hLb' ▸ (B.isUnit_det (b'.map L')).ne_zero) ?_
    have h1 : transportVectors P q₀ p (c t).1.2 =
        (fderiv ℝ (coordinateMap (moebius (c t).1.2)) (coords (P.dev q₀))).toLinearMap ∘ B := by
      funext i
      rw [hLb]
      rfl
    rw [h1, Basis.det_comp, Basis.det_self, mul_one]
    exact det_fderiv_coordinateMap_ne_zero _ _
  have h0 : B.det (P.developedFrame (c 0).1.1 (ℓ 0)) *
      B.det (transportVectors P q₀ p (c 0).1.2) = 1 := by
    have h1 : transportVectors P q₀ p (c 0).1.2 = P.developedFrame q₀ p := by
      funext i
      rw [c.source]
      show fderiv ℝ (coordinateMap (moebius 1)) (coords (P.dev q₀)) _ = _
      rw [map_one, fderiv_coordinateMap_one]
      rfl
    have h2 : P.developedFrame (c 0).1.1 (ℓ 0) = P.developedFrame q₀ p := by
      rw [hℓ0, c.source]
    rw [h1, h2, ← hLb, Basis.det_self, one_mul]
  have hpos : 0 < B.det (P.developedFrame (c 1).1.1 (ℓ 1)) *
      B.det (transportVectors P q₀ p (c 1).1.2) := by
    by_contra hn
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hd
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨le_of_not_gt hn, by rw [h0]; norm_num⟩)
    exact hne t ht
  have h1 : (ℓ 1).1.1 = e.symm (Quotient.mk _ x.1.1) := by
    have h := hℓ 1
    simp only [ContinuousMap.coe_mk, c.target] at h
    exact h
  rw [c.target] at hpos
  exact exists_developedFrame_eq hP x.1.1 (ℓ 1) h1 B hpos

/-- The frame moved by a transporter. -/
def transportFrame (hP : P.IsImmersion I) {q₀ : E} (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) (x : transporters P q₀) : OrientedFrameBundle o :=
  ⟨(e.symm (Quotient.mk _ x.1.1),
    fun i => pullVector hP (x.1.1, transportVectors P q₀ p x.1.2 i)), by
    obtain ⟨⟨⟨y, v⟩, hy⟩, h1, h2, -⟩ := exists_transported hP p hp x
    have h1' : y = e.symm (Quotient.mk _ x.1.1) := h1
    subst h1'
    have h2' : v = fun i => pullVector hP (x.1.1, transportVectors P q₀ p x.1.2 i) := funext h2
    subst h2'
    exact hy⟩

/-- A transported frame lies over the point of its transporter. -/
theorem proj_transportFrame (hP : P.IsImmersion I) {q₀ : E} (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) (x : transporters P q₀) :
    (transportFrame hP p hp x).1.1 = e.symm (Quotient.mk _ x.1.1) :=
  rfl

/-- The developed frame of a transported frame. -/
theorem developedFrame_transportFrame (hP : P.IsImmersion I) {q₀ : E}
    (p : OrientedFrameBundle o) (hp : p.1.1 = e.symm (Quotient.mk _ q₀))
    (x : transporters P q₀) :
    P.developedFrame x.1.1 (transportFrame hP p hp x) = transportVectors P q₀ p x.1.2 :=
  funext fun i => congrArg Bundle.TotalSpace.snd
    (tangentMap_pullVector hP (x.1.1, transportVectors P q₀ p x.1.2 i))

/-- The transported frame depends continuously on the frame and the transporter together. -/
theorem continuous_transportFrame (hP : P.IsImmersion I) {q₀ : E} :
    Continuous fun y : {p : OrientedFrameBundle o // p.1.1 = e.symm (Quotient.mk _ q₀)} ×
        transporters P q₀ => transportFrame hP y.1.1 y.1.2 y.2 := by
  refine Continuous.subtype_mk ?_ _
  have hq : Continuous fun y : {p : OrientedFrameBundle o //
      p.1.1 = e.symm (Quotient.mk _ q₀)} × transporters P q₀ => y.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  refine (P.isQuotientCoveringMap_proj.continuous.comp hq).prodMk (continuous_pi fun i => ?_)
  refine (continuous_pullVector hP).comp (hq.prodMk ?_)
  have hA : Continuous fun y : {p : OrientedFrameBundle o //
      p.1.1 = e.symm (Quotient.mk _ q₀)} × transporters P q₀ => y.2.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hdev : Continuous fun y : {p : OrientedFrameBundle o //
      p.1.1 = e.symm (Quotient.mk _ q₀)} × transporters P q₀ => P.developedFrame q₀ y.1.1 i :=
    continuous_developedFrame_comp hP continuous_const
      (continuous_subtype_val.comp continuous_fst) (fun y => y.1.2) i
  have h1 := Continuous.comp (continuous_fderiv_moebius_apply (P.dev q₀)) (hA.prodMk hdev)
  simpa only [Function.comp_def, transportVectors] using h1

/-- A frame whose developed frame is the moved one is the transported frame. -/
theorem transportFrame_eq (hP : P.IsImmersion I) {q₀ : E} (p : OrientedFrameBundle o)
    (hp : p.1.1 = e.symm (Quotient.mk _ q₀)) (x : transporters P q₀) {p' : OrientedFrameBundle o}
    (hp' : p'.1.1 = e.symm (Quotient.mk _ x.1.1))
    (h : ∀ i, fderiv ℝ (coordinateMap (moebius x.1.2)) (coords (P.dev q₀))
      (P.developedFrame q₀ p i) = P.developedFrame x.1.1 p' i) :
    transportFrame hP p hp x = p' :=
  eq_of_developedFrame_eq hP x.1.1 (proj_transportFrame hP p hp x) hp'
    ((developedFrame_transportFrame hP p hp x).trans (funext h))

end DevelopingPair

end Hyperbolic
