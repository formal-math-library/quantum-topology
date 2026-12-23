/-
Every path of orthonormal frames is moved by a path of matrices.
-/
import Canon.Lemmas.Hyperbolic.SpinLift.Existence
import Canon.Lemmas.Topology.PathLiftLocal

/-!
# The isometries along a path of orthonormal frames

The stabiliser of a point of `H³` in `SL(2, ℂ)` acts on the orthonormal tuples of each orientation
at the point transitively, with kernel `±1`. So a path of positive frames with orthonormal
developed frames is moved by exactly one path of matrices starting at `1`.

* `Hyperbolic.fderiv_moebius_basePoint_vertical`: the image of the vertical unit vector at the
  base point.
* `Hyperbolic.exists_moebius_mapsFrame`: transitivity on orthonormal tuples of one orientation.
* `Hyperbolic.DevelopingPair.exists_path_mapsFrame`: the path of matrices.
-/

open Filter Topology
open scoped Manifold MatrixGroups
open Module Manifold Matrix ComplexConjugate

noncomputable section

namespace Hyperbolic

open UpperHalfSpace OrientedFrameBundle

/-- The image of the vertical unit vector at the base point under a matrix that fixes the base
point. -/
theorem fderiv_moebius_basePoint_vertical (A : SL(2, ℂ))
    (h : moebius A basePoint = basePoint) :
    fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) (0, 1) =
      (2 * A 0 0 * conj (A 1 0), 1 - 2 * Complex.normSq (A 1 0)) := by
  set a := A 0 0 with ha
  set b := A 0 1 with hb
  set c := A 1 0 with hc
  set d := A 1 1 with hd
  have hden : denom A basePoint = Complex.normSq d + Complex.normSq c := by
    simp [denom, basePoint_z, basePoint_t, hc, hd]
  have ht : Complex.normSq d + Complex.normSq c = 1 := by
    have h1 : (A • basePoint).t = basePoint.t := congrArg UpperHalfSpace.t h
    rw [smul_t, hden, basePoint_t, one_div, inv_eq_one] at h1
    exact h1
  have hz : b * conj d + a * conj c = 0 := by
    have h1 : (A • basePoint).z = basePoint.z := congrArg UpperHalfSpace.z h
    rw [smul_z, hden, ht] at h1
    simpa [basePoint_z, basePoint_t, ha, hb, hc, hd] using h1
  have h1 : HasDerivAt
      (fun s : ℝ => coordinateMap (moebius A) (coords basePoint + s • ((0, 1) : ℂ × ℝ)))
      (fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) (0, 1)) 0 :=
    (differentiableAt_coordinateMap (moebius A) basePoint).hasFDerivAt.hasLineDerivAt (0, 1)
  have hev : (fun s : ℝ => coordinateMap (moebius A) (coords basePoint + s • ((0, 1) : ℂ × ℝ)))
      =ᶠ[𝓝 0] fun s : ℝ =>
        ((b * conj d + a * conj c * ((1 + s : ℝ) : ℂ) ^ 2) /
          ((Complex.normSq d + Complex.normSq c * (1 + s) ^ 2 : ℝ) : ℂ),
        (1 + s) / (Complex.normSq d + Complex.normSq c * (1 + s) ^ 2)) := by
    have ht0 : Tendsto (fun s : ℝ => coords basePoint + s • ((0, 1) : ℂ × ℝ)) (𝓝 0)
        (𝓝 (coords basePoint)) := by
      have h2 : Continuous fun s : ℝ => coords basePoint + s • ((0, 1) : ℂ × ℝ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using h2.tendsto 0
    filter_upwards [(coordinateMap_moebius_eventuallyEq A (y := coords basePoint)
      basePoint.t_pos).comp_tendsto ht0] with s hs
    refine hs.trans ?_
    simp [entryFormula, basePoint_z, basePoint_t, ← ha, ← hb, ← hc, ← hd]
  have hn : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
  have hm : HasDerivAt (fun s : ℝ => Complex.normSq d + Complex.normSq c * (1 + s) ^ 2)
      (2 * Complex.normSq c) 0 := by
    refine (((hn.pow 2).const_mul (Complex.normSq c)).const_add (Complex.normSq d)).congr_deriv ?_
    simp [mul_comm]
  have hfst : HasDerivAt (fun s : ℝ => (b * conj d + a * conj c * ((1 + s : ℝ) : ℂ) ^ 2) /
      ((Complex.normSq d + Complex.normSq c * (1 + s) ^ 2 : ℝ) : ℂ)) (2 * a * conj c) 0 := by
    refine (((((hn.ofReal_comp).pow 2).const_mul (a * conj c)).const_add (b * conj d)).div
      hm.ofReal_comp (by simp [ht])).congr_deriv ?_
    simp [ht]
    linear_combination (-2 * (Complex.normSq c : ℂ)) * hz
  have hsnd : HasDerivAt (fun s : ℝ =>
      (1 + s) / (Complex.normSq d + Complex.normSq c * (1 + s) ^ 2))
      (1 - 2 * Complex.normSq c) 0 := by
    refine (hn.div hm (by simp [ht])).congr_deriv ?_
    simp [ht]
  exact (h1.congr_of_eventuallyEq hev.symm).unique (hfst.prodMk hsnd)

/-- Every unit vector is the image of the vertical one at the base point. -/
theorem exists_fderiv_vertical_eq (u : ℂ × ℝ) (hu : Complex.normSq u.1 + u.2 ^ 2 = 1) :
    ∃ A : SL(2, ℂ), moebius A basePoint = basePoint ∧
      fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) (0, 1) = u := by
  have hle : u.2 ≤ 1 := by nlinarith [Complex.normSq_nonneg u.1]
  rcases eq_or_lt_of_le hle with h1 | h1
  · refine ⟨1, by rw [map_one]; rfl, ?_⟩
    rw [map_one, fderiv_coordinateMap_one]
    refine Prod.ext (Eq.symm ?_) h1.symm
    refine Complex.normSq_eq_zero.1 ?_
    rw [h1] at hu
    linarith
  set c := Real.sqrt ((1 - u.2) / 2) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 = (1 - u.2) / 2 := Real.sq_sqrt (by linarith)
  set a : ℂ := u.1 / (2 * (c : ℂ)) with ha
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcpos.ne'
  have hna : Complex.normSq a + c ^ 2 = 1 := by
    rw [ha, map_div₀, map_mul, Complex.normSq_ofReal, Complex.normSq_ofNat,
      show Complex.normSq u.1 = 1 - u.2 ^ 2 by linarith]
    field_simp
    nlinarith
  let A : SL(2, ℂ) := ⟨!![a, -(c : ℂ); (c : ℂ), conj a], by
    rw [det_fin_two_of, Complex.mul_conj]
    have h : (Complex.normSq a : ℂ) + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hna
    linear_combination h⟩
  have hfix : moebius A basePoint = basePoint := by
    show A • basePoint = basePoint
    have hden : denom A basePoint = 1 := by
      simp [denom, A, basePoint_z, basePoint_t, Complex.normSq_conj]
      linarith
    refine UpperHalfSpace.ext ?_ ?_
    · rw [smul_z, hden]
      simp [A, basePoint_z, basePoint_t]
      ring
    · rw [smul_t, hden, div_one]
  refine ⟨A, hfix, ?_⟩
  rw [fderiv_moebius_basePoint_vertical A hfix]
  refine Prod.ext ?_ ?_
  · simp [A, ha]
    field_simp
  · simp [A]
    linarith

/-- The tuple `(1, 0)`, `(ε i, 0)`, `(0, 1)`. -/
def verticalTuple (ε : ℝ) (k : Fin 3) : ℂ × ℝ :=
  ![((1 : ℂ), (0 : ℝ)), ((ε : ℂ) * Complex.I, 0), (0, 1)] k

/-- Every orthonormal triple at the base point is the image of one of the two triples
`verticalTuple (±1)` under the differential of a matrix fixing the base point. -/
theorem exists_fderiv_verticalTuple_eq {u : Fin 3 → ℂ × ℝ}
    (hu : IsHyperbolicOrthonormal basePoint u) :
    ∃ (A : SL(2, ℂ)) (ε : ℝ), ε ^ 2 = 1 ∧ moebius A basePoint = basePoint ∧
      ∀ k, fderiv ℝ (coordinateMap (moebius A)) (coords basePoint) (verticalTuple ε k) = u k := by
  have hu2 : Complex.normSq (u 2).1 + (u 2).2 ^ 2 = 1 := by
    have h := hu 2 2
    rw [if_pos rfl, basePoint_t, Complex.mul_conj, Complex.ofReal_re] at h
    linarith [h]
  obtain ⟨A₁, hA₁, hA₁v⟩ := exists_fderiv_vertical_eq (u 2) hu2
  have hA₁' : moebius A₁⁻¹ basePoint = basePoint := by
    rw [map_inv]
    conv_lhs => rw [← hA₁]
    exact IsometryEquiv.symm_apply_apply _ _
  let v : Fin 3 → ℂ × ℝ := fun k =>
    fderiv ℝ (coordinateMap (moebius A₁⁻¹)) (coords basePoint) (u k)
  have hv : IsHyperbolicOrthonormal basePoint v := fun i j => by
    have h := inner_fderiv_coordinateMap (moebius A₁⁻¹) basePoint (u i) (u j)
    rw [hA₁', hu i j, basePoint_t, one_pow, mul_one, mul_one] at h
    rw [basePoint_t, one_pow]
    exact h
  have hback : ∀ w, fderiv ℝ (coordinateMap (moebius A₁⁻¹)) (coords basePoint)
      (fderiv ℝ (coordinateMap (moebius A₁)) (coords basePoint) w) = w := fun w => by
    conv_lhs => enter [1, 3, 1]; rw [← hA₁]
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_coordinateMap_mul, ← map_mul, inv_mul_cancel,
      map_one, fderiv_coordinateMap_one]
    rfl
  have hforth : ∀ w, fderiv ℝ (coordinateMap (moebius A₁)) (coords basePoint)
      (fderiv ℝ (coordinateMap (moebius A₁⁻¹)) (coords basePoint) w) = w := fun w => by
    conv_lhs => enter [1, 3, 1]; rw [← hA₁']
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_coordinateMap_mul, ← map_mul, mul_inv_cancel,
      map_one, fderiv_coordinateMap_one]
    rfl
  have hv2 : v 2 = (0, 1) := by
    show fderiv ℝ _ _ (u 2) = _
    rw [← hA₁v, hback]
  have h00 := hv 0 0
  have h11 := hv 1 1
  have h01 := hv 0 1
  have h02 := hv 0 2
  have h12 := hv 1 2
  simp [hv2] at h02 h12
  simp [h02, h12, basePoint_t] at h00 h11 h01
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Complex.exp ((2 * θ : ℝ) * Complex.I) = (v 0).1 := by
    refine ⟨(v 0).1.arg / 2, ?_⟩
    have hn : ‖(v 0).1‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, h00, Real.sqrt_one]
    rw [mul_div_cancel₀ _ two_ne_zero]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (v 0).1, hn]
    simp
  set ε := -(v 0).1.im * (v 1).1.re + (v 0).1.re * (v 1).1.im with hε
  have hε2 : ε ^ 2 = 1 := by
    rw [hε]
    linear_combination h11 + h00 * ((v 1).1.re * (v 1).1.re + (v 1).1.im * (v 1).1.im) -
      h01 * ((v 0).1.re * (v 1).1.re + (v 0).1.im * (v 1).1.im)
  refine ⟨A₁ * circleMatrix θ, ε, hε2, by
    rw [map_mul, IsometryEquiv.mul_apply, moebius_circleMatrix_basePoint, hA₁], fun k => ?_⟩
  rw [map_mul, fderiv_coordinateMap_mul, moebius_circleMatrix_basePoint,
    ContinuousLinearMap.comp_apply, fderiv_circleMatrix, hθ]
  conv_rhs => rw [← hforth (u k)]
  congr 1
  show _ = v k
  fin_cases k
  · exact Prod.ext (by simp [verticalTuple]) (by simp [verticalTuple, h02])
  · refine Prod.ext (Complex.ext ?_ ?_) (by simp [verticalTuple, h12])
    · simp [verticalTuple, hε]
      linear_combination ((v 1).1.re) * h00 - (v 0).1.re * h01
    · simp [verticalTuple, hε]
      linear_combination ((v 1).1.im) * h00 - (v 0).1.im * h01
  · exact Prod.ext (by simp [verticalTuple, hv2]) (by simp [verticalTuple, hv2])

/-- Two orthonormal tuples at two points, of determinants of the same sign, correspond under the
differential of a Möbius transformation. -/
theorem exists_moebius_mapsFrame {n : ℕ} (hn : n = 3) (B : Basis (Fin n) ℝ (ℂ × ℝ))
    {z z' : UpperHalfSpace} {w w' : Fin n → ℂ × ℝ} (hw : IsHyperbolicOrthonormal z w)
    (hw' : IsHyperbolicOrthonormal z' w') (hdet : 0 < B.det w * B.det w') :
    ∃ A : SL(2, ℂ), MapsFrame A z w z' w' := by
  subst hn
  have step : ∀ (z : UpperHalfSpace) (w : Fin 3 → ℂ × ℝ), IsHyperbolicOrthonormal z w →
      ∃ (A : SL(2, ℂ)) (ε : ℝ), ε ^ 2 = 1 ∧
        MapsFrame A basePoint (verticalTuple ε) z w := by
    intro z w hw
    have hT : moebius (toPointMatrix z)⁻¹ z = basePoint := moebius_toPointMatrix_inv z
    have h := isHyperbolicOrthonormal_fderiv_iso (moebius (toPointMatrix z)⁻¹) hw
    rw [hT] at h
    obtain ⟨A, ε, hε, hA, hAw⟩ := exists_fderiv_verticalTuple_eq h
    refine ⟨toPointMatrix z * A, ε, hε, ?_, fun k => ?_⟩
    · rw [map_mul, IsometryEquiv.mul_apply, hA, moebius_toPointMatrix]
    · rw [map_mul, fderiv_coordinateMap_mul, hA, ContinuousLinearMap.comp_apply, hAw,
        ← hT, ← ContinuousLinearMap.comp_apply, ← fderiv_coordinateMap_mul, ← map_mul,
        mul_inv_cancel, map_one, fderiv_coordinateMap_one]
      rfl
  obtain ⟨A, ε, hε, hA⟩ := step z w hw
  obtain ⟨A', ε', hε', hA'⟩ := step z' w' hw'
  have hval : ∀ (A : SL(2, ℂ)) (ε : ℝ) (z : UpperHalfSpace) (w : Fin 3 → ℂ × ℝ),
      MapsFrame A basePoint (verticalTuple ε) z w → B.det w = ε *
        ((fderiv ℝ (coordinateMap (moebius A)) (coords basePoint)).det *
          B.det (verticalTuple 1)) := by
    intro A ε z w h
    have h1 : w = (fderiv ℝ (coordinateMap (moebius A)) (coords basePoint)).toLinearMap ∘
        verticalTuple ε := funext fun k => (h.2 k).symm
    have h2 : verticalTuple ε =
        Function.update (verticalTuple 1) 1 (ε • verticalTuple 1 1) := by
      funext k
      fin_cases k <;> simp [verticalTuple, Complex.real_smul]
    rw [h1, Basis.det_comp, h2, AlternatingMap.map_update_smul, Function.update_eq_self,
      smul_eq_mul, ContinuousLinearMap.det]
    ring
  rw [hval A ε z w hA, hval A' ε' z' w' hA'] at hdet
  have hεε : ε = ε' := by
    rcases sq_eq_one_iff.1 hε with h | h <;> rcases sq_eq_one_iff.1 hε' with h' | h' <;>
      subst h h' <;> first
        | rfl
        | (exfalso
           have hA1 := det_fderiv_moebius_pos A basePoint
           have hA2 := det_fderiv_moebius_pos A' basePoint
           nlinarith [mul_nonneg (mul_nonneg hA1.le hA2.le)
             (mul_self_nonneg (B.det (verticalTuple 1)))])
  subst hεε
  have hinv : moebius A⁻¹ z = basePoint := by
    rw [map_inv, ← hA.1]
    exact IsometryEquiv.symm_apply_apply _ _
  refine ⟨A' * A⁻¹, ?_, fun k => ?_⟩
  · rw [map_mul, IsometryEquiv.mul_apply, hinv, hA'.1]
  · rw [map_mul, fderiv_coordinateMap_mul, hinv, ContinuousLinearMap.comp_apply, ← hA.2 k, ← hA.1,
      ← ContinuousLinearMap.comp_apply (fderiv ℝ (coordinateMap (moebius A⁻¹)) _),
      ← fderiv_coordinateMap_mul, ← map_mul, inv_mul_cancel, map_one, fderiv_coordinateMap_one]
    exact hA'.2 k

namespace DevelopingPair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {o : Manifold.Orientation I X}
  {P : DevelopingPair e} {q₀ : E}

/-- A path of positive frames over a path of the covering with orthonormal developed frames is
moved from its first frame by a path of matrices that starts at `1`. -/
theorem exists_path_mapsFrame (hP : P.IsImmersion I) (q : C(unitInterval, E))
    (F : C(unitInterval, OrientedFrameBundle o)) (hq : q 0 = q₀)
    (hproj : ∀ t, (F t).1.1 = e.symm (Quotient.mk _ (q t)))
    (horth : ∀ t, IsHyperbolicOrthonormal (P.dev (q t)) (P.developedFrame (q t) (F t))) :
    ∃ A : C(unitInterval, SL(2, ℂ)), A 0 = 1 ∧ ∀ t,
      MapsFrame (A t) (P.dev q₀) (P.developedFrame q₀ (F 0)) (P.dev (q t))
        (P.developedFrame (q t) (F t)) := by
  subst hq
  have hp := hproj 0
  obtain ⟨b, L, -, -, -, hLb⟩ := exists_equiv_developedFrame hP (q 0) (F 0) hp
  set R : SL(2, ℂ) → unitInterval → Prop := fun A t =>
    MapsFrame A (P.dev (q 0)) (P.developedFrame (q 0) (F 0)) (P.dev (q t))
      (P.developedFrame (q t) (F t)) with hR
  have hex : ∀ t, ∃ A, R A t := fun t => by
    let A := toPointMatrix (P.dev (q t)) * (toPointMatrix (P.dev (q 0)))⁻¹
    let x : transporters P (q 0) := ⟨(q t, A), by
      show moebius A _ = _
      rw [map_mul, IsometryEquiv.mul_apply, moebius_toPointMatrix_inv, moebius_toPointMatrix]⟩
    obtain ⟨p', hp', -, hd'⟩ := exists_transported hP (F 0) hp x
    have hsign := det_developedFrame_mul_pos hP (q t) hp' (hproj t) (b.map L)
    rw [hd'] at hsign
    have h2 : transportVectors P (q 0) (F 0) A =
        (fderiv ℝ (coordinateMap (moebius A)) (coords (P.dev (q 0)))).toLinearMap ∘ b.map L :=
      funext fun i => by rw [hLb]; rfl
    rw [h2, Basis.det_comp, Basis.det_self, mul_one] at hsign
    refine exists_moebius_mapsFrame (hP.finrank_eq (q 0)) (b.map L) (horth 0) (horth t) ?_
    rw [← hLb, Basis.det_self, one_mul]
    exact (mul_pos_iff_of_pos_left (det_fderiv_moebius_pos A (P.dev (q 0)))).1 hsign
  have hunique : ∀ t A A', R A t → R A' t → A = A' ∨ A = -A' := fun t A A' hA hA' =>
    eq_or_eq_neg_of_fderiv_moebius_eq (hA.1.trans hA'.1.symm)
      (ContinuousLinearMap.coe_injective ((b.map L).ext fun i => by
        show fderiv ℝ _ _ ((b.map L) i) = fderiv ℝ _ _ ((b.map L) i)
        rw [hLb, hA.2 i, hA'.2 i]))
  have hnegR : ∀ t A, R A t → R (-A) t := fun t A hA => by
    show MapsFrame (-A) _ _ _ _
    unfold MapsFrame
    rw [moebius_neg]
    exact hA
  have hdev : Continuous fun x : unitInterval × SL(2, ℂ) => P.dev (q x.1) :=
    P.continuous_dev.comp (q.continuous.comp continuous_fst)
  set G : Set (unitInterval × SL(2, ℂ)) := {x | R x.2 x.1} with hG
  have hGc : IsClosed G := by
    have h1 : Continuous fun x : unitInterval × SL(2, ℂ) => moebius x.2 (P.dev (q 0)) := by
      have h := Continuous.comp continuous_moebius_apply
        ((continuous_snd (X := unitInterval) (Y := SL(2, ℂ))).prodMk
          (continuous_const (y := P.dev (q 0))))
      simpa only [Function.comp_def] using h
    have h2 : ∀ i, Continuous fun x : unitInterval × SL(2, ℂ) =>
        fderiv ℝ (coordinateMap (moebius x.2)) (coords (P.dev (q 0)))
          (P.developedFrame (q 0) (F 0) i) := fun i => by
      have h := Continuous.comp (continuous_fderiv_moebius_apply (P.dev (q 0)))
        ((continuous_snd (X := unitInterval) (Y := SL(2, ℂ))).prodMk
          (continuous_const (y := P.developedFrame (q 0) (F 0) i)))
      simpa only [Function.comp_def] using h
    have h3 : ∀ i, Continuous fun x : unitInterval × SL(2, ℂ) =>
        P.developedFrame (q x.1) (F x.1) i := fun i =>
      continuous_developedFrame_comp hP (q.continuous.comp continuous_fst)
        (F.continuous.comp continuous_fst) (fun x => hproj x.1) i
    simp only [hG, hR, MapsFrame, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq h1 hdev).inter (isClosed_iInter fun i => isClosed_eq (h2 i) (h3 i))
  have hGk : IsCompact G := by
    let S : specialUnitaryGroup (Fin 2) ℂ → SL(2, ℂ) := fun U =>
      ⟨U.1, (mem_specialUnitaryGroup_iff.1 U.2).2⟩
    have hS : Continuous S := Continuous.subtype_mk continuous_subtype_val _
    have hcont : Continuous fun y : unitInterval × specialUnitaryGroup (Fin 2) ℂ =>
        (y.1, toPointMatrix (P.dev (q y.1)) * S y.2 * (toPointMatrix (P.dev (q 0)))⁻¹) :=
      continuous_fst.prodMk (((continuous_toPointMatrix.comp
        (P.continuous_dev.comp (q.continuous.comp continuous_fst))).mul
          (hS.comp continuous_snd)).mul continuous_const)
    have : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) :=
      Gauge.sphereHomeomorphSpecialUnitaryGroup.compactSpace
    refine (isCompact_range hcont).of_isClosed_subset hGc fun x hx => ?_
    let U := (toPointMatrix (P.dev (q x.1)))⁻¹ * x.2 * toPointMatrix (P.dev (q 0))
    have hU : moebius U basePoint = basePoint := by
      rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        moebius_toPointMatrix, hx.1, moebius_toPointMatrix_inv]
    refine ⟨(x.1, ⟨U.1, (moebius_basePoint_eq_iff U).1 hU⟩), Prod.ext rfl ?_⟩
    show toPointMatrix _ * U * _ = x.2
    simp only [U]
    group
  have hbad : ∀ O : Set SL(2, ℂ), IsOpen O →
      IsClosed (Prod.fst '' (G ∩ Prod.snd ⁻¹' (O ∪ {A | -A ∈ O})ᶜ)) := fun O hO =>
    ((hGk.inter_right ((hO.union (hO.preimage continuous_specialLinearGroup_neg)
      ).isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed
  suffices hloc : ∀ t₀ : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
      ∀ δ : C(unitInterval, unitInterval), (∀ s, δ s ∈ U) → ∀ (s₀ : unitInterval) (A : SL(2, ℂ)),
        R A (δ s₀) → ∃ m : C(unitInterval, SL(2, ℂ)), m s₀ = A ∧ ∀ s, R (m s) (δ s) by
    obtain ⟨ℓ, hℓ0, hℓ⟩ := ContinuousMap.exists_lift_of_forall_local_rel R
      (ContinuousMap.id unitInterval) hloc 1
      (by
        refine ⟨by rw [map_one]; rfl, fun i => ?_⟩
        rw [map_one, fderiv_coordinateMap_one, ContinuousLinearMap.id_apply]
        rfl)
    exact ⟨ℓ, hℓ0, hℓ⟩
  intro t₀
  obtain ⟨A₀, hA₀⟩ := hex t₀
  obtain ⟨U₁, U₂, hU₁, hU₂, hA₁, hA₂, hdisj⟩ := t2_separation (ne_neg_self A₀)
  set N := U₁ ∩ {A | -A ∈ U₂} with hN
  have hNo : IsOpen N := hU₁.inter (hU₂.preimage continuous_specialLinearGroup_neg)
  have hNdisj : ∀ A ∈ N, -A ∉ N := fun A hA hA' =>
    Set.disjoint_left.1 hdisj hA'.1 hA.2
  set U : Set unitInterval := (Prod.fst '' (G ∩ Prod.snd ⁻¹' (N ∪ {A | -A ∈ N})ᶜ))ᶜ with hU
  have hmem : ∀ t ∈ U, ∀ A, R A t → A ∈ N ∨ -A ∈ N := fun t ht A hA => by
    by_contra hn
    exact ht ⟨(t, A), ⟨hA, hn⟩, rfl⟩
  have hsec : ∀ t ∈ U, ∃ A ∈ N, R A t := fun t ht => by
    obtain ⟨A, hA⟩ := hex t
    rcases hmem t ht A hA with h | h
    · exact ⟨A, h, hA⟩
    · exact ⟨-A, h, hnegR t A hA⟩
  choose! sec hsecN hsecR using hsec
  have ht₀ : t₀ ∈ U := by
    rintro ⟨⟨t, A⟩, ⟨hA, hn⟩, rfl⟩
    refine hn ?_
    rcases hunique _ A A₀ hA hA₀ with h | h
    · exact Or.inl (h ▸ ⟨hA₁, hA₂⟩)
    · refine Or.inr ?_
      show -A ∈ N
      rw [h, neg_neg]
      exact ⟨hA₁, hA₂⟩
  have hcont : ContinuousOn sec U := by
    intro t ht
    refine ContinuousAt.continuousWithinAt fun O hO => ?_
    obtain ⟨O', hO'sub, hO'o, hO'mem⟩ := mem_nhds_iff.1 hO
    have hNO : IsOpen (O' ∩ N) := hO'o.inter hNo
    have hgood : t ∉ Prod.fst '' (G ∩ Prod.snd ⁻¹' (O' ∩ N ∪ {A | -A ∈ O' ∩ N})ᶜ) := by
      rintro ⟨⟨t', A⟩, ⟨hA, hn⟩, rfl⟩
      refine hn ?_
      rcases hunique _ A _ hA (hsecR _ ht) with h | h
      · exact Or.inl (h ▸ ⟨hO'mem, hsecN _ ht⟩)
      · refine Or.inr ?_
        show -A ∈ O' ∩ N
        rw [h, neg_neg]
        exact ⟨hO'mem, hsecN _ ht⟩
    show ∀ᶠ s in 𝓝 t, sec s ∈ O
    filter_upwards [(hbad _ hNO).isOpen_compl.mem_nhds hgood,
      (hbad _ hNo).isOpen_compl.mem_nhds ht] with s hs hsU
    by_contra hnot
    refine hs ⟨(s, sec s), ⟨hsecR s hsU, ?_⟩, rfl⟩
    rintro (h | h)
    · exact hnot (hO'sub h.1)
    · exact hNdisj _ (hsecN s hsU) h.2
  refine ⟨U, (hbad _ hNo).isOpen_compl, ht₀, fun δ hδ s₀ A hA => ?_⟩
  have hc : Continuous fun s => sec (δ s) := hcont.comp_continuous δ.continuous hδ
  rcases hunique _ A _ hA (hsecR _ (hδ s₀)) with h | h
  · exact ⟨⟨_, hc⟩, h.symm, fun s => hsecR _ (hδ s)⟩
  · exact ⟨⟨_, continuous_specialLinearGroup_neg.comp hc⟩, h.symm,
      fun s => hnegR _ _ (hsecR _ (hδ s))⟩

end DevelopingPair

end Hyperbolic
