/-
The complex structure of a family of flat bundles in terms of periods.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting
import Canon.Lemmas.FurtherProofs.ThetaMetric.Rotation
import Canon.Lemmas.FurtherProofs.ThetaMetric.SurfaceGroup
import Canon.Lemmas.FurtherProofs.UnitaryBundles.FrameShift
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Orbits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RealPeriods

/-!
# Periods of families of flat bundles

On a smooth family of flat bundles a complex tangent vector that is tangent to an orbit of the
change of frames moves the flat frames by a holomorphic function.  Its periods are the velocities of
the representations, so multiplication by `i` on the family rotates the velocities.

## Main results

* `UnitaryBundles.Cover.IsFlatNear.isRotation`: the complex structure of the family in terms of
  periods.
* `UnitaryBundles.Cover.IsFlatNear.exists_velocity_eq`: a curve of flat bundles that is tangent to
  an orbit is tangent to the conjugates of a representation.
-/

noncomputable section

open Filter Topology UpperHalfPlane TensorProduct TrivSqZeroExt WithConv BundleQuotient
open FlatConnection Goldman RightComodule LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open LieGroup QuantumRep.SUn ThetaMetric
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (PointDerivation IsComplexification)
open scoped ContDiff Manifold MatrixGroups DualNumber Matrix.Norms.L2Operator

namespace UnitaryBundles

section Matrix

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] {n : ℕ} {c : Fin n → Fin n → A}

/-- The coefficients of a product of points. -/
theorem mul_apply_comatrix {S : Type*} [CommRing S] [Algebra ℂ S]
    (hc : FDComod.IsComatrix (k := ℂ) c) (g g' : WithConv (A →ₐ[ℂ] S)) (i j : Fin n) :
    (g * g').ofConv (c i j) = ∑ k, g.ofConv (c i k) * g'.ofConv (c k j) := by
  rw [AlgHom.convMul_apply, hc.1, map_sum]
  simp

variable (c) in
/-- The derivative of a point with values in the dual numbers, moved to the unit, with the opposite
sign. -/
def periodMatrix (g : WithConv (A →ₐ[ℂ] ℂ[ε])) : Matrix (Fin n) (Fin n) ℂ :=
  -(Matrix.of (fun i j => (g.ofConv (HopfAlgebra.antipode ℂ (c i j))).fst) *
    Matrix.of fun i j => (g.ofConv (c i j)).snd)

/-- The derivative of a point that changes by deformations of a unitary matrix. -/
theorem periodMatrix_eq (hc : FDComod.IsComatrix (k := ℂ) c) {g g' r r' : WithConv (A →ₐ[ℂ] ℂ[ε])}
    (hg : r * g = g' * r') {R R' : Matrix (Fin n) (Fin n) ℂ}
    (hr : ∀ i j, r.ofConv (c i j) = inl (R i j))
    (hr' : ∀ i j, r'.ofConv (c i j) = inl (R i j) + inr (R' i j)) (hR : R * star R = 1) :
    periodMatrix c g' = R' * star R + R * periodMatrix c g * star R := by
  -- values and derivatives of the entries
  let M : WithConv (A →ₐ[ℂ] ℂ[ε]) → Matrix (Fin n) (Fin n) ℂ := fun g =>
    Matrix.of fun i j => (g.ofConv (c i j)).fst
  let M' : WithConv (A →ₐ[ℂ] ℂ[ε]) → Matrix (Fin n) (Fin n) ℂ := fun g =>
    Matrix.of fun i j => (g.ofConv (c i j)).snd
  let N : WithConv (A →ₐ[ℂ] ℂ[ε]) → Matrix (Fin n) (Fin n) ℂ := fun g =>
    Matrix.of fun i j => (g.ofConv (HopfAlgebra.antipode ℂ (c i j))).fst
  have hN : ∀ g, N g * M g = 1 := fun g => by
    ext i j
    have h1 := congrArg (fun x => (g.ofConv x).fst) (hc.sum_antipode_mul i j)
    simp only [map_sum, map_mul, fst_sum, fst_mul] at h1
    simpa [N, M, Matrix.mul_apply, Matrix.one_apply, apply_ite] using h1
  have h1 : R * M g = M g' * R := by
    ext i j
    have h2 := congrArg (fun x : WithConv (A →ₐ[ℂ] ℂ[ε]) => (x.ofConv (c i j)).fst) hg
    simpa [mul_apply_comatrix hc, hr, hr', Matrix.mul_apply, M, fst_sum] using h2
  have h2 : R * M' g = M g' * R' + M' g' * R := by
    ext i j
    have h2 := congrArg (fun x : WithConv (A →ₐ[ℂ] ℂ[ε]) => (x.ofConv (c i j)).snd) hg
    simpa [mul_apply_comatrix hc, hr, hr', Matrix.mul_apply, M, M', snd_sum,
      Finset.sum_add_distrib] using h2
  have h3 : N g' * R = R * N g := by
    have h4 : N g' * (R * M g) * N g = R * N g := by rw [h1, ← mul_assoc, hN, one_mul]
    rwa [← mul_assoc, mul_assoc, mul_eq_one_comm.1 (hN g), mul_one] at h4
  have h4 : R * (N g * M' g) = R' + N g' * M' g' * R := by
    rw [← mul_assoc, ← h3, mul_assoc, h2, mul_add, ← mul_assoc, hN, one_mul, mul_assoc]
  have h5 : N g' * M' g' = R * (N g * M' g) * star R - R' * star R := by
    rw [h4, add_mul, mul_assoc _ R, hR, mul_one, add_sub_cancel_left]
  change -(N g' * M' g') = R' * star R + R * -(N g * M' g) * star R
  rw [h5, mul_neg, neg_mul]
  abel

end Matrix

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : RelatorGroup g →* G}
  {D : Setting C A} {V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- A unitary representation in coefficients of the complexification is continuous. -/
theorem continuous_of_coefficients (hι : IsComplexification ι)
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j)) : Continuous V := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  have h1 : IsRepresentativeFunction fun k => (ι k).ofConv (D.c i j) :=
    hι.range_eq.subset ⟨D.c i j, rfl⟩
  exact h1.1.congr fun k => (hV k i j).symm

/-- The coefficients along a smooth curve are differentiable. -/
theorem differentiableAt_coefficient {Γ : Type} [Group Γ] (hι : IsComplexification ι)
    (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j)) {a : ℝ → Γ →* G}
    (ha : IsSmoothCurve 𝓘(ℝ, E) a) (γ : Γ) (f : A) :
    DifferentiableAt ℝ (fun t => (ι (a t γ)).ofConv f) 0 := by
  have : FiniteDimensional ℝ (Matrix (Fin D.n) (Fin D.n) ℂ) := Module.Finite.trans ℂ _
  have hf : f ∈ Algebra.adjoin ℂ (Set.range fun p : Fin D.n × Fin D.n => D.c p.1 p.2) := by
    rw [D.adjoin_eq_top]
    trivial
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ := hf
    have h1 : HasFDerivAt (fun t => (Matrix.specialUnitaryGroup (Fin D.n) ℂ).subtype.comp V (a t γ))
        _ 0 := hasFDerivAt_rep_comp_right (E := E) (continuous_subtype_val.comp
          (continuous_of_coefficients hι hV)) (ha.contMDiffAt γ)
    have h2 := (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h1 p.1) p.2).differentiableAt
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (hV _ _ _).symm)
  | algebraMap r => simp
  | add f f' _ _ h h' => simpa using h.fun_add h'
  | mul f f' _ _ h h' => simpa using h.fun_mul h'

/-- The points that do not lie over a chart form a closed set. -/
theorem IsChart.isClosed (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {D : Set ℍ} {E : Type}
    [CommRing E] [Algebra ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} (hv : IsChart (mirrorHom h) D v) :
    IsClosed D := by
  obtain ⟨S, hS, -, hD⟩ := hv.exists_finite
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
  rw [isOpenEmbedding_coe.isInducing.nhds_eq_comap]
  filter_upwards [preimage_mem_comap (eventually_nhdsWithin_iff.1
    (eventually_notMem (isProperCocompact_mirrorHom hg hh) hS hD z))] with w hw
  by_cases hwz : w = z
  · exact hwz ▸ hz
  · obtain ⟨w', hw', e⟩ := hw fun h => hwz (UpperHalfPlane.ext h)
    exact UpperHalfPlane.ext e ▸ hw'

variable {B L : Type} [CommRing B] [Algebra ℂ B] [CommRing L] [HopfAlgebra ℂ L]
  {T : TwoChartTorsor A C B} {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
  {γ : Fin D.a → Fin D.a → L} {P : RightComodule ℂ L B} {hP : P.IsAlgebraCoaction}
  {χ : (RelatorGroup g →* G) → B →ₐ[ℂ] ℂ} {e : RelatorGroup g ≃* SurfaceGroup g}

/-- The words in the generators of the two groups. -/
theorem symm_lift_pairGenerator (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x)
    (w : FreeGroup (Fin g × Fin 2)) :
    e.symm (FreeGroup.lift (pairGenerator g) w) = PresentedGroup.mk _ w := by
  rw [MulEquiv.symm_apply_eq]
  exact DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift (pairGenerator g))
    (e.toMonoidHom.comp (PresentedGroup.mk _)) fun x => FreeGroup.lift_apply_of.trans (he x).symm) w

/-- If the complex tangent vector `b' - i a'` of two curves of flat bundles is tangent to an orbit,
it gives the periods of a holomorphic function. -/
theorem Cover.IsFlatNear.exists_periods (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x) (hv : D.IsFrameAction T v γ hP)
    (hχ : U.IsFlatNear ι ρ T χ) {a b : ℝ → RelatorGroup g →* G} (ha : IsSmoothCurve 𝓘(ℝ, E) a)
    (hb : IsSmoothCurve 𝓘(ℝ, E) b) (ha₀ : a 0 = ρ) (hb₀ : b 0 = ρ) {ξ : PointDerivation ℂ L}
    (hξ : ∀ f, deriv (fun t => χ (b t) f) 0 - Complex.I * deriv (fun t => χ (a t) f) 0 =
      χ ρ (P.lieAction ξ f)) :
    ∃ H : ℂ → Matrix (Fin D.n) (Fin D.n) ℂ, DifferentiableOn ℂ H upperHalfPlaneSet ∧
      ∀ (w : FreeGroup (Fin g × Fin 2)) (z : ℍ),
        H (mirrorHom h (PresentedGroup.mk _ w) • z : ℍ) =
          ThetaMetric.velocity (fun t => rep V e (b t)) 0 1 w -
            Complex.I • ThetaMetric.velocity (fun t => rep V e (a t)) 0 1 w +
              holonomy (rep V e ρ) w * H z * star (holonomy (rep V e ρ) w) := by
  obtain ⟨σ₀, σ₁, σ, s, hs, hσ⟩ := hχ
  -- the two curves and the constant one
  have hac := differentiableAt_coefficient hι hV ha
  have hbc := differentiableAt_coefficient hι hV hb
  have hq : IsCurvePair ι ρ {φ | s.1 φ ≠ 0} (fun _ => ρ) fun _ => ρ :=
    ⟨rfl, rfl, fun _ _ => differentiableAt_const _, fun _ _ => differentiableAt_const _,
      Eventually.of_forall fun _ => hs, Eventually.of_forall fun _ => hs⟩
  have hq' : IsCurvePair ι ρ {φ | s.1 φ ≠ 0} a b :=
    ⟨ha₀, hb₀, hac, hbc, (continuousAt_smoothAt ha₀ hac s).eventually_ne (by rwa [ha₀]),
      (continuousAt_smoothAt hb₀ hbc s).eventually_ne (by rwa [hb₀])⟩
  -- the two maps of the family to one with parameters in the dual numbers
  let θ : B →ₐ[ℂ] ℂ[ε] := (inlAlgHom ℂ ℂ ℂ).comp (χ ρ)
  let δ : L →ₐ[ℂ] ℂ[ε] := HopfAlgebra.tangentAlgHom ⟨PointDerivation.toForm ℂ L ξ, fun a b =>
    PointDerivation.toForm_mul ξ a b⟩
  obtain ⟨T', ⟨q⟩⟩ := TwoChartTorsor.exists_hom T θ
  obtain ⟨q', -⟩ := hv ℂ[ε] θ δ T' q
  have hθ' : ∀ f, (Algebra.TensorProduct.lift θ δ fun _ _ => Commute.all _ _).comp hP.algHom f =
      inl (χ ρ f) + inr (deriv (fun t => χ (b t) f) 0 -
        Complex.I * deriv (fun t => χ (a t) f) 0) := fun f => by
    have h1 : ∀ w : B ⊗[ℂ] L, Algebra.TensorProduct.lift θ δ (fun _ _ => Commute.all _ _) w =
        inl (χ ρ (TensorProduct.rid ℂ B ((Coalgebra.counit (R := ℂ) (A := L)).lTensor B w))) +
          inr (χ ρ (TensorProduct.rid ℂ B ((PointDerivation.toForm ℂ L ξ).lTensor B w))) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, hx, hy, inl_add, inr_add]
        abel
      | tmul b l => ext <;> simp [θ, δ, mul_comm]
    refine (h1 (P.coact f)).trans ?_
    rw [hξ, P.rid_lTensor_counit_coact]
    rfl
  obtain ⟨F, hF, hF'⟩ := U.exists_shift (U.isChart₀.isClosed hg hh) (U.isChart₁.isClosed hg hh) hq
    hq' (χ := χ) (θ := θ) (by simp [θ]) hθ' q q' hσ
  have hH : DifferentiableOn ℂ (fun w => periodMatrix D.c (F (ofComplex w))) upperHalfPlaneSet := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => fun w hw => ?_
    lift w to ℍ using hw
    simp only [periodMatrix, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply]
    exact (DifferentiableAt.fun_sum fun k _ =>
      (hF _ w).1.fun_mul (hF _ w).2).neg.differentiableWithinAt
  refine ⟨_, hH, fun w z => ?_⟩
  have hw : ∀ φ : RelatorGroup g →* G,
      holonomy (rep V e φ) w = (V (φ (PresentedGroup.mk _ w))).1 := fun φ => by
    rw [holonomy_rep, symm_lift_pairGenerator he]
  have hvel : ∀ c : ℝ → RelatorGroup g →* G, c 0 = ρ →
      ThetaMetric.velocity (fun t => rep V e (c t)) 0 1 w = Matrix.of (fun i j =>
        deriv (fun t => (ι (c t (PresentedGroup.mk _ w))).ofConv (D.c i j)) 0) *
          star (V (ρ (PresentedGroup.mk _ w))).1 := fun c hc => by
    simp only [ThetaMetric.velocity, hw, hc, lineDeriv, hV, zero_add, smul_eq_mul, mul_one]
  have h1 : ∀ i j, (hq.rep (PresentedGroup.mk _ w)).ofConv (D.c i j) =
      inl ((V (ρ (PresentedGroup.mk _ w))).1 i j) := fun i j => by
    rw [hq.rep_apply, hV]
    simp
  have h2 : ∀ i j, (hq'.rep (PresentedGroup.mk _ w)).ofConv (D.c i j) =
      inl ((V (ρ (PresentedGroup.mk _ w))).1 i j) + inr ((Matrix.of (fun i j =>
        deriv (fun t => (ι (b t (PresentedGroup.mk _ w))).ofConv (D.c i j)) 0) -
          Complex.I • Matrix.of fun i j =>
            deriv (fun t => (ι (a t (PresentedGroup.mk _ w))).ofConv (D.c i j)) 0) i j) :=
    fun i j => by
      rw [hq'.rep_apply, hV]
      rfl
  simp only [ofComplex_apply]
  rw [periodMatrix_eq D.isComatrix (hF' (PresentedGroup.mk _ w) z) h1 h2
    (Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (V _).2).1), hvel b hb₀,
    hvel a ha₀, sub_mul, Matrix.smul_mul, hw]

/-- **The complex structure of the family is multiplication by `i` on periods.** -/
theorem Cover.IsFlatNear.isRotation (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x) (hv : D.IsFrameAction T v γ hP)
    (hχ : U.IsFlatNear ι ρ T χ) {a b : ℝ → RelatorGroup g →* G} (ha : IsSmoothCurve 𝓘(ℝ, E) a)
    (hb : IsSmoothCurve 𝓘(ℝ, E) b) (ha₀ : a 0 = ρ) (hb₀ : b 0 = ρ) {ξ : PointDerivation ℂ L}
    (hξ : ∀ f, deriv (fun t => χ (b t) f) 0 - Complex.I * deriv (fun t => χ (a t) f) 0 =
      χ ρ (P.lieAction ξ f)) :
    IsRotation h (rep V e ρ) (ThetaMetric.velocity (fun t => rep V e (a t)) 0 1)
      (ThetaMetric.velocity (fun t => rep V e (b t)) 0 1) := by
  obtain ⟨H, hH, hH'⟩ := hχ.exists_periods hg hh hι hV he hv ha hb ha₀ hb₀ hξ
  refine ⟨H, hH, fun i j => ?_, fun x z _ => ?_⟩
  · exact (differentiableOn_pi.1 (differentiableOn_pi.1 hH i) j).mono fun z hz => hz.1
  · have h1 := hH' (FreeGroup.of x) z
    rwa [show PresentedGroup.mk _ (FreeGroup.of x) = PresentedGroup.of x from rfl,
      mirrorHom_of hg hh, show holonomy (rep V e ρ) (FreeGroup.of x) = (rep V e ρ).value x from
        congrArg Subtype.val FreeGroup.lift_apply_of] at h1

/-- A holomorphic function on the conjugate of the curve of `h` with skew-Hermitian periods is
constant. -/
theorem exists_eq_of_mirror_periods {n : ℕ} (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {R c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : ∀ x, star (c x) = -c x) {H : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hH : DifferentiableOn ℂ H upperHalfPlaneSet)
    (hp : ∀ (x : Fin g × Fin 2) (z : ℍ), H (mirrorHom h (PresentedGroup.of x) • z : ℍ) =
      c x + R x * H z * star (R x)) : ∃ A, ∀ z : ℍ, H z = A := by
  have h1 : ∀ i j, DifferentiableOn ℂ (fun z => star (H (mirror z)) i j) {z | 0 < z.im} := by
    intro i j z hz
    have h2 : DifferentiableAt ℂ (fun w => H w j i) (-(starRingEnd ℂ z)) :=
      (differentiableOn_pi.1 (differentiableOn_pi.1 hH j) i).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds (mirror_mem.2 hz))
    have h3 := (h2.comp (starRingEnd ℂ z) differentiableAt_id.neg).conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have h2 : ∀ (x : Fin g × Fin 2) (z : ℍ), star (H (mirror (markedGenerator h x • z : ℍ))) =
      star (c x) + R x * star (H (mirror z)) * star (R x) := fun x z => by
    have h3 := hp x ⟨mirror z, mirror_mem.2 z.im_pos⟩
    have h4 := moebius_reflectConj (markedGenerator h x) (mirror z)
    rw [mirror_mirror] at h4
    rw [mirrorHom_of hg hh, ← moebius_coe, show markedGenerator (mirrorMarking h) x =
      reflectConj (markedGenerator h x) from rfl, h4, moebius_coe] at h3
    rw [h3]
    simp [mul_assoc]
  obtain ⟨A, hA⟩ := exists_eq_of_skewHermitian_periods hg hh hR (fun x => by simp [hc]) h1 h2
  refine ⟨star A, fun z => ?_⟩
  have h3 := hA ⟨mirror z, mirror_mem.2 z.im_pos⟩
  rw [← h3, star_star]
  exact congrArg H (mirror_mirror z).symm

/-- Curves of flat bundles that are tangent to an orbit are tangent to the conjugates of a
representation. -/
theorem Cover.IsFlatNear.exists_velocity_eq (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V) (hv : D.IsFrameAction T v γ hP) (hχ : U.IsFlatNear ι ρ T χ)
    {a : ℝ → RelatorGroup g →* G} (ha : IsSmoothCurve 𝓘(ℝ, E) a) (ha₀ : a 0 = ρ)
    {ξ : PointDerivation ℂ L} (hξ : ∀ f, deriv (fun t => χ (a t) f) 0 = χ ρ (P.lieAction ξ f)) :
    ∃ X : GroupLieAlgebra 𝓘(ℝ, E) G, ∀ w, Goldman.velocity 𝓘(ℝ, E) a w =
      X - LieGroup.adRepresentation 𝓘(ℝ, E) G (ρ w) X := by
  have hc := continuous_of_coefficients hι hV
  obtain ⟨e, he⟩ := exists_pairGenerator_equiv g
  obtain ⟨H, hH, hH'⟩ := hχ.exists_periods hg hh hι hV he hv (a := fun _ => ρ)
    (IsSmoothCurve.of_contMDiff fun _ => contMDiff_const) ha rfl ha₀ (by simpa using hξ)
  let φ := (Matrix.specialUnitaryGroup (Fin D.n) ℂ).subtype.comp V
  -- the periods are the velocities in the unitary representation
  have hp : ∀ (w : RelatorGroup g) (z : ℍ), H (mirrorHom h w • z : ℍ) =
      repDeriv (E := E) φ (Goldman.velocity 𝓘(ℝ, E) a w) + (V (ρ w)).1 * H z * star (V (ρ w)).1 :=
    fun w z => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ w
    have h0 : ThetaMetric.velocity (fun _ : ℝ => rep V e ρ) 0 1 w = 0 := by
      ext i j
      simp [ThetaMetric.velocity, lineDeriv, Matrix.mul_apply]
    rw [hH', h0, smul_zero, sub_zero, velocity_rep hc ha, holonomy_rep, symm_lift_pairGenerator he]
  obtain ⟨A, hA⟩ := exists_eq_of_mirror_periods hg hh
    (R := fun x => (V (ρ (PresentedGroup.of x))).1)
    (fun x => (Matrix.mem_specialUnitaryGroup_iff.1 (V _).2).1) (fun x => star_repDeriv hc _) hH
    fun x z => hp (PresentedGroup.of x) z
  obtain ⟨p, hpφ, -, hpV⟩ := exists_retraction (E := E) hc hV'
  refine ⟨p A, fun w => ?_⟩
  have h1 := congrArg p (hp w I)
  rw [hA, hA, map_add, hpV] at h1
  have h2 := eq_sub_of_add_eq ((congrArg (fun X : E => X + _) (hpφ _)).symm.trans h1.symm)
  exact h2.trans (congrArg (fun X : E => p A - X) (adRepresentation_apply (ρ w) (p A)).symm)

end UnitaryBundles
