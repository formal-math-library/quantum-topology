/-
Group cocycles of the adjoint holonomy of a flat connection and the cohomology of forms.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Gauge.Holonomy.Classification
import Canon.Lemmas.Gauge.TorsionExistence.Chase
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Cocycles of the adjoint holonomy

For a flat `SU(2)`-connection whose first cohomology of forms vanishes, every cocycle of the
fundamental group with values in the Lie algebra, twisted by the adjoint of the holonomy, is a
coboundary.  The cocycle and the holonomy form a homomorphism to the semidirect product, hence a
path transport; a partition of unity glues its potentials to a section whose covariant derivative
is a closed form, and a primitive of this form corrects the section to a gauge transformation to
the transport of the connection.

## Main results

* `Gauge.IsTransport.exists_eq_conj_sub`: cocycles are coboundaries.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set Filter IsReidemeisterTorsion SemidirectProduct

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

/-- Conjugation of a matrix by an element of `SU(2)`. -/
private def adj (g : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (g : Matrix (Fin 2) (Fin 2) ℂ) * X * star (g : Matrix (Fin 2) (Fin 2) ℂ)

private theorem adj_mul (g g' : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adj (g * g') X = adj g (adj g' X) := by
  simp only [adj, Submonoid.coe_mul, star_mul, mul_assoc]

private theorem adj_one (X : Matrix (Fin 2) (Fin 2) ℂ) : adj 1 X = X := by
  simp [adj]

private theorem adj_sub (g : specialUnitaryGroup (Fin 2) ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    adj g (X - Y) = adj g X - adj g Y := by
  simp only [adj, mul_sub, sub_mul]

private theorem adj_inv_adj (g : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adj g⁻¹ (adj g X) = X := by
  rw [← adj_mul, inv_mul_cancel, adj_one]

private theorem adj_mem (g : specialUnitaryGroup (Fin 2) ℂ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))) :
    adj g X ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
  obtain ⟨h1, h2⟩ := conjTranspose_eq_neg_of_mem_span_lieAlgebra hX
  refine Submodule.subset_span ((mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩)
  · simp only [adj, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h1, mul_neg, neg_mul, mul_assoc]
  · rw [adj, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.1 g.2.1, one_mul, h2]

/-- The adjoint action on the Lie algebra, as an action by automorphisms of a group. -/
private def adjHom : specialUnitaryGroup (Fin 2) ℂ →*
    MulAut (Multiplicative (Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)))) where
  toFun g :=
    { toFun := fun X => Multiplicative.ofAdd ⟨adj g X.toAdd.1, adj_mem g X.toAdd.2⟩
      invFun := fun X => Multiplicative.ofAdd ⟨adj g⁻¹ X.toAdd.1, adj_mem g⁻¹ X.toAdd.2⟩
      left_inv := fun X => Subtype.ext (adj_inv_adj g _)
      right_inv := fun X => Subtype.ext (by
        change adj g (adj g⁻¹ X.toAdd.1) = X.toAdd.1
        rw [← adj_mul, mul_inv_cancel, adj_one])
      map_mul' := fun X Y => Subtype.ext (by
        change adj g (X.toAdd.1 + Y.toAdd.1) = adj g X.toAdd.1 + adj g Y.toAdd.1
        simp only [adj, mul_add, add_mul]) }
  map_one' := MulEquiv.ext fun X => Subtype.ext (adj_one _)
  map_mul' g g' := MulEquiv.ext fun X => Subtype.ext (adj_mul g g' _)

/-- A function seen as a form of degree zero. -/
private abbrev zeroForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] (s : M → Matrix (Fin 2) (Fin 2) ℂ) :
    (y : M) → TangentSpace I y [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (s y)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- In the coordinates of a primitive the covariant derivative of a function is its derivative. -/
private theorem mfderiv_adj_apply {U : Set M} {h : M → specialUnitaryGroup (Fin 2) ℂ}
    (hh : IsPrimitiveOn A U h) {x : M} (hx : x ∈ U) {s : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hs : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x) :
    MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => adj (h y) (s y)) x ∧
      ∀ v : TangentSpace I x, NormedSpace.fromTangentSpace (adj (h x) (s x))
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => adj (h y) (s y)) x v) =
          adj (h x) (A.covariantExtDeriv (zeroForm I s) x ![v]) := by
  have hq := (hh.hasMFDerivAt hx).mul' hs.hasMFDerivAt
  obtain ⟨hd, hd'⟩ := mfderiv_mul_star_apply (hh.hasMFDerivAt hx).mdifferentiableAt
    (show MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ) * s z) x from hq.mdifferentiableAt)
  refine ⟨hd, fun v => (hd' v).trans ?_⟩
  have h1 : NormedSpace.fromTangentSpace ((h x : Matrix (Fin 2) (Fin 2) ℂ) * s x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ) * s z) x v) =
      (h x : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace (s x)
          (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x v) +
        (h x : Matrix (Fin 2) (Fin 2) ℂ) * A x ![v] * s x := by
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
      hq.mfderiv).trans ?_
    change (h x : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace (s x)
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x v) +
      NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ)) x v) * s x = _
    rw [hh.deriv_eq x hx v]
  rw [A.covariantExtDeriv_constOfIsEmpty_apply s x hs v, hh.deriv_eq x hx v, h1, star_mul,
    star_connection_apply, adj]
  noncomm_ring

/-- Functions with the same coordinates in a primitive up to a constant have the same covariant
derivative. -/
private theorem covariantExtDeriv_eq_of_eventually {U : Set M}
    {h : M → specialUnitaryGroup (Fin 2) ℂ} (hh : IsPrimitiveOn A U h) {x : M} (hx : x ∈ U)
    {s t : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hs : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) s x)
    (ht : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) t x)
    {C : Matrix (Fin 2) (Fin 2) ℂ} (he : ∀ᶠ y in 𝓝 x, adj (h y) (s y) = adj (h y) (t y) + C) :
    A.covariantExtDeriv (zeroForm I s) x = A.covariantExtDeriv (zeroForm I t) x := by
  obtain ⟨-, hs'⟩ := mfderiv_adj_apply hh hx hs
  obtain ⟨htd, ht'⟩ := mfderiv_adj_apply hh hx ht
  have hd : mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => adj (h y) (s y)) x =
      mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => adj (h y) (t y)) x := by
    rw [EventuallyEq.mfderiv_eq he]
    have h2 := (htd.hasMFDerivAt.add (hasMFDerivAt_const C x)).mfderiv
    exact h2.trans (add_zero _)
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  have h3 : adj (h x) (A.covariantExtDeriv (zeroForm I s) x ![v 0]) =
      adj (h x) (A.covariantExtDeriv (zeroForm I t) x ![v 0]) := by
    rw [← hs' (v 0), ← ht' (v 0)]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L (v 0)) hd
  simpa only [adj_inv_adj] using congrArg (adj (h x)⁻¹) h3

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- A section that the transport preserves on an open set is constant in the coordinates of a
primitive, so it is smooth. -/
private theorem exists_adj_eq_const (hA : A.IsFlat) (hτ : IsTransport A τ) {W : Set M}
    (hW : IsOpen W) {d : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hd : ∀ ⦃a b : M⦄ (γ : Path a b), (∀ t, γ t ∈ W) → adj (τ.toFun γ) (d b) = d a) {x : M}
    (hx : x ∈ W) :
    ∃ (U : Set M) (h : M → specialUnitaryGroup (Fin 2) ℂ), x ∈ U ∧ IsPrimitiveOn A U h ∧
      (∀ᶠ y in 𝓝 x, adj (h y) (d y) = adj (h x) (d x)) ∧
      ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ d x := by
  have : LocallyPathConnectedSpace H := I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨U, h, hU, -, hxU, hh⟩ := exists_isPrimitiveOn A hA x
  have hev : ∀ᶠ y in 𝓝 x, adj (h y) (d y) = adj (h x) (d x) := by
    filter_upwards [((hU.inter hW).pathComponentIn x).mem_nhds
      (mem_pathComponentIn_self ⟨hxU, hx⟩)] with y hy
    have h1 := hd hy.somePath fun t => (hy.somePath_mem t).2
    rw [hτ hU hh _ fun t => (hy.somePath_mem t).1, adj_mul] at h1
    calc adj (h y) (d y) = adj (h x) (adj (h x)⁻¹ (adj (h y) (d y))) := by
          rw [← adj_mul (h x), mul_inv_cancel, adj_one]
      _ = _ := by rw [h1]
  refine ⟨U, h, hxU, hh, hev, ?_⟩
  have hs : ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun z => star (h z : Matrix (Fin 2) (Fin 2) ℂ)) x :=
    (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp_contMDiffAt
      (hh.contMDiffAt x hxU)
  refine (((contDiff_fst (𝕜 := ℝ)).mul (contDiff_const (c := adj (h x) (d x)))).mul
    contDiff_snd).comp_contMDiffAt (hs.prodMk_space (hh.contMDiffAt x hxU))
      |>.congr_of_eventuallyEq ?_
  filter_upwards [hev] with y hy
  change d y = star (h y : Matrix (Fin 2) (Fin 2) ℂ) * adj (h x) (d x) * h y
  rw [← hy]
  exact (adj_inv_adj (h y) (d y)).symm.trans
    (by simp only [adj, coe_inv_specialUnitaryGroup, star_star])

variable [T2Space M] [CompactSpace M] [PathConnectedSpace M]

/-- **Cocycles are coboundaries.**  If the first cohomology of a flat connection vanishes, every
cocycle of the adjoint holonomy with values in the Lie algebra is the coboundary of an element of
the Lie algebra. -/
theorem IsTransport.exists_eq_conj_sub (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hH : Subsingleton (A.twistedCohomology 1)) (x₀ : M)
    (z : FundamentalGroup M x₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (hz : ∀ γ, z γ ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)))
    (hc : ∀ γ δ, z (γ * δ) = z γ + (τ.holonomyHom x₀ γ : Matrix (Fin 2) (Fin 2) ℂ) * z δ *
      star (τ.holonomyHom x₀ γ : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ v ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)), ∀ γ,
      z γ = (τ.holonomyHom x₀ γ : Matrix (Fin 2) (Fin 2) ℂ) * v *
        star (τ.holonomyHom x₀ γ : Matrix (Fin 2) (Fin 2) ℂ) - v := by
  classical
  have : LocallyPathConnectedSpace H := I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  set S := Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ))
  -- the transport with values in the semidirect product
  let Φ : FundamentalGroup M x₀ →*
      Multiplicative S ⋊[adjHom] specialUnitaryGroup (Fin 2) ℂ :=
    MonoidHom.mk' (fun γ => ⟨Multiplicative.ofAdd ⟨z γ, hz γ⟩, τ.holonomyHom x₀ γ⟩) fun γ δ =>
      SemidirectProduct.ext (Subtype.ext (hc γ δ)) (map_mul _ γ δ)
  obtain ⟨θ₀, hθ₀⟩ := PathTransport.exists_holonomyHom_eq x₀ Φ
  obtain ⟨k, hk, hkτ⟩ := PathTransport.exists_eq_gauge_of_forall_loop (θ₀.map rightHom) τ x₀
    fun p => by
      have h1 := congrArg (fun φ => (φ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p))).right) hθ₀
      exact inv_injective h1.symm
  let θ := θ₀.gauge fun y => inr (k y)
  have hθr : ∀ {a b : M} (γ : Path a b), (θ.toFun γ).right = τ.toFun γ := fun γ => by
    rw [hkτ]
    exact congrArg (fun τ' => τ'.toFun γ) (θ₀.gauge_map rightHom fun y => inr (k y))
  have hθh : θ.holonomyHom x₀ = Φ := MonoidHom.ext fun γ => by
    rw [PathTransport.holonomyHom_gauge, hθ₀, hk, map_one, inv_one, one_mul, mul_one]
  let Z : ∀ {a b : M}, Path a b → Matrix (Fin 2) (Fin 2) ℂ := fun γ => (θ.toFun γ).left.toAdd.1
  -- potentials
  choose P hPo hxP _ hPp hPs using fun x : M =>
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M).exists_isOpen_isPathConnected
      (x := x) Filter.univ_mem
  let pot : M → M → Multiplicative S ⋊[adjHom] specialUnitaryGroup (Fin 2) ℂ := fun c y =>
    if hy : y ∈ P c then θ.toFun ((hPp c).joinedIn c (hxP c) y hy).somePath else 1
  have hpot : ∀ c, θ.IsPotentialOn (P c) (pot c) := by
    intro c a b γ hγ
    have ha : a ∈ P c := by simpa using hγ 0
    have hb : b ∈ P c := by simpa using hγ 1
    simp only [pot, dif_pos ha, dif_pos hb]
    set pa := ((hPp c).joinedIn c (hxP c) a ha)
    set pb := ((hPp c).joinedIn c (hxP c) b hb)
    rw [eq_inv_mul_iff_mul_eq, ← θ.map_trans]
    exact θ.map_homotopic (hPs c _ _ (Path.trans_mem pa.somePath_mem hγ) pb.somePath_mem)
  let g : M → M → Matrix (Fin 2) (Fin 2) ℂ := fun c y =>
    adj (pot c y).right⁻¹ (pot c y).left.toAdd.1
  have hgS : ∀ c y, g c y ∈ S := fun c y => adj_mem _ (pot c y).left.toAdd.2
  have hg : ∀ c, ∀ ⦃a b : M⦄ (γ : Path a b), (∀ t, γ t ∈ P c) →
      Z γ = adj (τ.toFun γ) (g c b) - g c a := by
    intro c a b γ hγ
    rw [← hθr γ]
    simp only [Z, g, hpot c γ hγ]
    change adj (pot c a).right⁻¹ (-(pot c a).left.toAdd.1) +
      adj (pot c a).right⁻¹ (pot c b).left.toAdd.1 = _
    rw [← adj_mul _ (pot c b).right⁻¹]
    simp only [mul_right, inv_right, mul_inv_cancel_right]
    simp only [adj, mul_neg, neg_mul]
    abel
  -- the glued section
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover P hPo fun x _ => mem_iUnion.2 ⟨x, hxP x⟩
  have hcov : ∀ x, ∃ i : F, x ∈ P i := fun x => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hF (mem_univ x))
    exact ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (M := M) isClosed_univ
    (fun i : F => P i) (fun i => hPo i) fun x _ => mem_iUnion.2 (hcov x)
  let σ₀ : M → Matrix (Fin 2) (Fin 2) ℂ := fun y => ∑ i, ρ i y • g i y
  let f : F → M → Matrix (Fin 2) (Fin 2) ℂ := fun i y => σ₀ y - g i y
  have hfS : ∀ i y, f i y ∈ S := fun i y =>
    S.sub_mem (S.sum_mem fun k _ => S.smul_mem _ (hgS k y)) (hgS i y)
  have hdiff : ∀ i j : F, ∀ ⦃a b : M⦄ (γ : Path a b), (∀ t, γ t ∈ P i ∩ P j) →
      adj (τ.toFun γ) (g i b - g j b) = g i a - g j a := fun i j a b γ hγ => by
    have h1 := (hg i γ fun t => (hγ t).1).symm.trans (hg j γ fun t => (hγ t).2)
    rw [adj_sub, sub_eq_sub_iff_add_eq_add]
    rw [sub_eq_sub_iff_add_eq_add] at h1
    rw [h1, add_comm]
  have hfsm : ∀ i : F, ∀ y ∈ P i, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (f i) y := by
    intro i y hy
    have he : f i = fun w => ∑ j, ρ j w • (g j w - g i w) := funext fun w => by
      have h1 : ∑ j, ρ j w = 1 := by
        rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ w)
      simp only [f, σ₀, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
    rw [he]
    refine ContMDiffAt.sum fun j _ => ?_
    by_cases hj : y ∈ tsupport (ρ j)
    · obtain ⟨-, -, -, -, -, hs⟩ := exists_adj_eq_const hA hτ ((hPo j).inter (hPo i))
        (hdiff j i) ⟨hρ j hj, hy⟩
      exact ((ρ j).contMDiff.contMDiffAt).smul hs
    · refine (contMDiffAt_const (c := (0 : Matrix (Fin 2) (Fin 2) ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hj] with w hw
      simp [hw]
  have hwd : ∀ i j : F, ∀ y ∈ P i ∩ P j,
      A.covariantExtDeriv (zeroForm I (f i)) y = A.covariantExtDeriv (zeroForm I (f j)) y := by
    intro i j y hy
    obtain ⟨U, h, hyU, hh, hev, -⟩ := exists_adj_eq_const hA hτ ((hPo j).inter (hPo i))
      (hdiff j i) ⟨hy.2, hy.1⟩
    refine covariantExtDeriv_eq_of_eventually hh hyU ((hfsm i y hy.1).mdifferentiableAt (by simp))
      ((hfsm j y hy.2).mdifferentiableAt (by simp)) (C := adj (h y) (g j y - g i y)) ?_
    filter_upwards [hev] with w hw
    rw [← hw]
    simp only [f, adj, mul_sub, sub_mul]
    abel
  choose ι hι using hcov
  let η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    fun y => A.covariantExtDeriv (zeroForm I (f (ι y))) y
  have hL : HasLocalFrames A (traceForm 2) 3 := fun x => exists_isParallelFrameOn A hA x
  have hloc : ∀ x, ∃ (V : Set M)
      (θ' : (y : M) → TangentSpace I y [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      IsOpen V ∧ x ∈ V ∧ IsLieForm (specialUnitaryGroup (Fin 2) ℂ) univ θ' ∧
        ∀ y ∈ V, η y = A.covariantExtDeriv θ' y := by
    intro x
    obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
      ((hPo (ι x)).mem_nhds (hι x))
    have hS : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ fun y => χ y • f (ι x) y :=
      contMDiff_of_tsupport fun y hy => (χ.contMDiff.contMDiffAt).smul
        (hfsm _ y (hχ (tsupport_smul_subset_left _ _ hy)))
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 χ.eventuallyEq_one
    refine ⟨V ∩ P (ι x), zeroForm I fun y => χ y • f (ι x) y, hVo.inter (hPo _), ⟨hxV, hι x⟩,
      isLieForm_of_mem ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff _).2 hS,
        fun y _ => S.smul_mem _ (hfS _ y)⟩ _, fun y hy => (hwd _ _ y ⟨hι y, hy.2⟩).trans ?_⟩
    exact covariantExtDeriv_congr_of_eqOn hVo (fun w hw => by
      simp [zeroForm, show χ w = 1 from hV w hw]) hy.1
  have hη : η ∈ lieAlgebraForms I M (specialUnitaryGroup (Fin 2) ℂ) 1 := IsLieForm.mem fun x _ => by
    obtain ⟨V, θ', hVo, hxV, hθ', he⟩ := hloc x
    obtain ⟨h1, h2⟩ := hL.isLieForm_covariantExtDeriv isOpen_univ hθ' x (mem_univ x)
    have h3 := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := I) x
      (mem_extChartAt_target x)
      (by rw [extChartAt_to_inv]; filter_upwards [hVo.mem_nhds hxV] with y hy using he y hy)
    exact ⟨h1.congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin (mem_range_self _)),
      fun v => by rw [he x hxV]; exact h2 v⟩
  obtain ⟨ζ, hζ, hζη⟩ := (A.subsingleton_twistedCohomology_succ_iff 0).1 hH η hη (funext fun x => by
    obtain ⟨V, θ', hVo, hxV, hθ', he⟩ := hloc x
    exact (covariantExtDeriv_congr_of_eqOn hVo he hxV).trans
      (hL.covariantExtDeriv_covariantExtDeriv isOpen_univ hθ' (mem_univ x)))
  let s : M → Matrix (Fin 2) (Fin 2) ℂ := fun y => ζ y ![]
  have hsζ : zeroForm I s = ζ := funext fun y => ContinuousAlternatingMap.ext fun v => by
    simp [zeroForm, s, Subsingleton.elim v ![]]
  have hssm : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ s :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff s).1 (show Manifold.IsSmoothForm I (zeroForm I s) from
      hsζ.symm ▸ hζ.1)
  -- the corrected section trivialises the cocycle
  let σ : M → Matrix (Fin 2) (Fin 2) ℂ := fun y => σ₀ y - s y
  have hσS : ∀ y, σ y ∈ S := fun y =>
    S.sub_mem (S.sum_mem fun k _ => S.smul_mem _ (hgS k y)) (hζ.2 y _)
  have hθσ : θ = (τ.map inr).gauge fun y => inl (Multiplicative.ofAdd (⟨σ y, hσS y⟩ : S)) := by
    refine PathTransport.ext' fun γ => PathTransport.eq_of_forall_nhds _ _ (fun x => ?_) γ
    set i := ι x
    obtain ⟨U, h, hU, -, hxU, hh⟩ := exists_isPrimitiveOn A hA x
    have hW : IsOpen (U ∩ P i) := hU.inter (hPo i)
    have h1 : ∀ y ∈ U ∩ P i, MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun w => adj (h w) (f i w) - adj (h w) (s w)) y ∧
        mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
          (fun w => adj (h w) (f i w) - adj (h w) (s w)) y = 0 := by
      intro y hy
      obtain ⟨hfd, hf'⟩ := mfderiv_adj_apply hh hy.1 ((hfsm i y hy.2).mdifferentiableAt (by simp))
      obtain ⟨hsd, hs'⟩ := mfderiv_adj_apply hh hy.1 ((hssm y).mdifferentiableAt (by simp))
      refine ⟨hfd.sub hsd, ?_⟩
      refine (hfd.hasMFDerivAt.sub hsd.hasMFDerivAt).mfderiv.trans
        (sub_eq_zero.2 (ContinuousLinearMap.ext fun v => ?_))
      refine (hf' v).trans (Eq.trans ?_ (hs' v).symm)
      rw [hsζ, hζη, hwd i (ι y) y ⟨hy.2, hι y⟩]
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (Manifold.eventually_eq_of_mfderiv_eq_zero hW
      (fun y hy => (h1 y hy).1) (fun y hy => (h1 y hy).2) ⟨hxU, hι x⟩)
    refine ⟨V ∩ (U ∩ P i), (hVo.inter hW).mem_nhds ⟨hxV, hxU, hι x⟩, fun a b δ hδ => ?_⟩
    have ha : a ∈ V := by simpa using (hδ 0).1
    have hb : b ∈ V := by simpa using (hδ 1).1
    have e : adj (τ.toFun δ) (σ b - g i b) = σ a - g i a := by
      have e1 : adj (h b) (σ b - g i b) = adj (h a) (σ a - g i a) := by
        have e2 := (hV b hb).trans (hV a ha).symm
        simp only [σ, f, adj, mul_sub, sub_mul] at e2 ⊢
        linear_combination (norm := abel) e2
      rw [hτ hU hh δ fun t => (hδ t).2.1, adj_mul, e1, adj_inv_adj]
    refine SemidirectProduct.ext (Subtype.ext ?_) ?_
    · refine (hg i δ fun t => (hδ t).2.2).trans ?_
      rw [PathTransport.gauge_toFun]
      change _ = adj 1⁻¹ (-σ a) + adj (1⁻¹ : specialUnitaryGroup (Fin 2) ℂ)
        (0 : Matrix (Fin 2) (Fin 2) ℂ) + adj (1⁻¹ * τ.toFun δ) (σ b)
      rw [inv_one, one_mul, adj_one, adj_one, add_zero]
      rw [adj_sub] at e
      linear_combination (norm := abel) -e
    · rw [hθr, PathTransport.gauge_toFun]
      simp
      rfl
  refine ⟨σ x₀, hσS x₀, fun γ => ?_⟩
  have h1 := congrArg (fun θ' => ((θ'.holonomyHom x₀ γ).left.toAdd.1)) hθσ
  simp only [PathTransport.holonomyHom_gauge] at h1
  rw [hθh] at h1
  have h2 : (τ.map inr).holonomyHom x₀ γ = (inr (τ.holonomyHom x₀ γ) :
      Multiplicative S ⋊[adjHom] specialUnitaryGroup (Fin 2) ℂ) := by
    induction γ using Quotient.inductionOn with
    | _ p => exact (map_inv inr _).symm
  rw [h2] at h1
  refine h1.trans ?_
  change adj 1⁻¹ (-σ x₀) + adj (1⁻¹ : specialUnitaryGroup (Fin 2) ℂ)
    (0 : Matrix (Fin 2) (Fin 2) ℂ) + adj (1⁻¹ * τ.holonomyHom x₀ γ) (σ x₀) = _
  rw [inv_one, one_mul, adj_one, adj_one, add_zero, adj]
  abel

end

end Gauge
