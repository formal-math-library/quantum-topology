/-
Complex linear parts of the linearised equation along a path of connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.MovingConnection
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CylinderSymbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.TimeFactor
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StructureAlgebra

/-!
# Complex linear parts along a path of connections

The linearised equation of instantons along a path of connections over the cylinder over a closed
three-orbifold is deformed to its complex linear part.  On smooth sections with compact support the
deformed operator is given by the perturbed Hessians at the connections of the path and the complex
structure.  The sections are multiplied by an exponential function of the time, as the operator acts
on spaces with a weight.

## Main results

* `FurtherProofs.Orbifold.coeFn_evolution_exp_smul`: operators `d/dt + D(t)`.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.product_coe`,
  `FurtherProofs.Orbifold.SliceDatum.UnitForm.commutator_coe`: the complex structure on smooth
  pairs, and its commutator with the extended Hessian.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.coeFn_toPairs_line`: the linearised equation.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace Quaternion
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot (cylinderSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Products with an exponential function of the time have compact support. -/
private theorem hasCompactSupport_exp_smul {N V : Type*} [TopologicalSpace N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℝ × N → V} (ε : ℝ) (hu : HasCompactSupport u) :
    HasCompactSupport fun p => Real.exp (ε * p.1) • u p := hu.smul_left

section Evolution

variable {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V} {P C : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {K K' : F.cylinder.jets} {u u' : ℝ × N → V}

/-- The operator `d/dt + D + b(t)` on the slices. -/
private theorem coeFn_sliceEquiv_evolution (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (hu : F.cylinder.IsJet K.1 u) : F.sliceEquiv (F.evolution β b K) =ᵐ[volume] fun t =>
      ((hu.isSmooth.cylinder_deriv_zero.path t + h.operator (hu.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) + b t (hu.isSmooth.path t) := by
  have h1 := (h.isTimeOperator hs hcl).ae_eq hu
  have h2 := (hu.isSmooth.cylinder_deriv_zero.add
    (h.isSmooth_operator_path hu.isSmooth)).coeFn_sliceEquiv
      (h1.trans (.of_forall fun p => sub_neg_eq_add _ _))
  have h3 := Lp.coeFn_add (F.sliceEquiv (F.cylinder.diracOperator (cylinderSymbol β) 0 K))
    (F.sliceEquiv (F.sliceTerm b (F.cylinder.jetValue K)))
  rw [MetricBundle.evolution, add_apply, map_add]
  filter_upwards [h2, MetricBundle.coeFn_sliceEquiv_sliceTerm b (F.cylinder.jetValue K),
    hu.isSmooth.coeFn_sliceEquiv hu.fst_ae_eq, h3] with t h4 h5 h6 h7
  exact h7.trans (congrArg₂ (· + ·) h4 (h5.trans (congrArg (b t) h6)))

omit [T2Space N] [MeasurableSpace N] [BorelSpace N] in
/-- The derivatives of paths in the completion. -/
private theorem hasDerivAt_coe_path (hu : F.cylinder.IsSmooth u) (t : ℝ) :
    HasDerivAt (fun t => (hu.path t : Completion (SmoothSection F)))
      (hu.cylinder_deriv_zero.path t) t :=
  (Completion.toComplL (𝕜 := ℝ) (E := SmoothSection F)).hasFDerivAt.comp_hasDerivAt t
    (hu.hasDerivAt_path t)

/-- Operators which carry sections over the cylinder to each other do so on the slices. -/
private theorem coe_path_eq (hu : F.cylinder.IsJet K.1 u) (hu' : F.cylinder.IsJet K'.1 u')
    (hK : F.cylinder.jetValue K' = F.sliceTerm (.const ℝ P) (F.cylinder.jetValue K)) (t : ℝ) :
    (hu'.isSmooth.path t : Completion (SmoothSection F)) = P (hu.isSmooth.path t) := by
  have h1 {w : ℝ × N → V} (hw : F.cylinder.IsSmooth w) :
      Continuous fun t => (hw.path t : Completion (SmoothSection F)) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_coe_path hw t).continuousAt
  refine congrFun ((Continuous.ae_eq_iff_eq volume (h1 hu'.isSmooth)
    (P.continuous.comp (h1 hu.isSmooth))).1 ?_) t
  have h2 := hu'.isSmooth.coeFn_sliceEquiv hu'.fst_ae_eq
  have h3 := MetricBundle.coeFn_sliceEquiv_sliceTerm (.const ℝ P) (F.cylinder.jetValue K)
  filter_upwards [h2, h3, hu.isSmooth.coeFn_sliceEquiv hu.fst_ae_eq] with t h4 h5 h6
  exact h4.symm.trans ((congrArg (fun f => F.sliceEquiv f t) hK).trans (h5.trans (congrArg P h6)))

/-- The operator `D` and an operator which carries solutions to each other. -/
private theorem coe_operator_eq (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hu : F.cylinder.IsJet K.1 u) (hu' : F.cylinder.IsJet K'.1 u')
    (hK : F.cylinder.jetValue K' = F.sliceTerm (.const ℝ P) (F.cylinder.jetValue K))
    (hK' : F.evolution β 0 K' = F.sliceTerm (.const ℝ P) (F.evolution β 0 K) +
      F.sliceTerm (.const ℝ C) (F.cylinder.jetValue K)) :
    ∀ᵐ t : ℝ, (h.operator (hu'.isSmooth.path t) : Completion (SmoothSection F)) =
      P (h.operator (hu.isSmooth.path t)) + C (hu.isSmooth.path t) := by
  have h1 := Lp.coeFn_add (F.sliceEquiv (F.sliceTerm (.const ℝ P) (F.evolution β 0 K)))
    (F.sliceEquiv (F.sliceTerm (.const ℝ C) (F.cylinder.jetValue K)))
  rw [← map_add, ← hK'] at h1
  have h2 := MetricBundle.coeFn_sliceEquiv_sliceTerm (.const ℝ P) (F.evolution β 0 K)
  have h3 := MetricBundle.coeFn_sliceEquiv_sliceTerm (.const ℝ C) (F.cylinder.jetValue K)
  have h0 : F.cylinder.jetValue K =ᵐ[T.cylinder.volume] u := hu.fst_ae_eq
  filter_upwards [h1, h2, h3, coeFn_sliceEquiv_evolution h hs hcl 0 hu,
    coeFn_sliceEquiv_evolution h hs hcl 0 hu', hu.isSmooth.coeFn_sliceEquiv h0]
    with t h4 h5 h6 h7 h8 h9
  have h10 : (hu'.isSmooth.cylinder_deriv_zero.path t : Completion (SmoothSection F)) =
      P (hu.isSmooth.cylinder_deriv_zero.path t) :=
    (hasDerivAt_coe_path hu'.isSmooth t).unique (((P.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_coe_path hu.isSmooth t))).congr_of_eventuallyEq
        (.of_forall fun s => coe_path_eq hu hu' hK s))
  rw [h8, Pi.add_apply, h5, h6, h7, h9] at h4
  simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_apply, add_zero,
    BoundedContinuousFunction.const_apply, Completion.coe_add, map_add, h10] at h4
  rwa [add_assoc, add_left_cancel_iff] at h4

/-- An operator on the slices and its commutator with `D` on a smooth section. -/
private theorem coe_eq_of_forall (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {u u' : SmoothSection F} {Q : N → V →L[ℝ] V} (hu : ∀ x, u' x = Q x (u x))
    (hP : ∀ {w w'}, F.cylinder.IsSmooth w → HasCompactSupport w → F.cylinder.IsSmooth w' →
      HasCompactSupport w' → (∀ p, w' p = Q p.2 (w p)) → ∃ K K', F.cylinder.IsJet K.1 w ∧
        F.cylinder.IsJet K'.1 w' ∧
        F.cylinder.jetValue K' = F.sliceTerm (.const ℝ P) (F.cylinder.jetValue K) ∧
          F.evolution β 0 K' = F.sliceTerm (.const ℝ P) (F.evolution β 0 K) +
            F.sliceTerm (.const ℝ C) (F.cylinder.jetValue K)) :
    P u = u' ∧ C u = (h.operator u' : Completion (SmoothSection F)) - P (h.operator u) := by
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hw (u : SmoothSection F) : F.cylinder.IsSmooth fun p => θ p.1 • u p.2 :=
    MetricBundle.IsSmooth.smul (φ := fun p : ℝ × N => θ p.1)
      (θ.contDiff.contMDiff.comp contMDiff_fst) u.isSmooth.comp_snd
  have hc (u : SmoothSection F) : HasCompactSupport fun p : ℝ × N => θ p.1 • u p.2 :=
    .intro (θ.hasCompactSupport.isCompact.prod isCompact_univ) fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩, zero_smul]
  obtain ⟨K, K', hK, hK', h1, h2⟩ := hP (hw u) (hc u) (hw u') (hc u') fun p =>
    (congrArg (θ p.1 • ·) (hu p.2)).trans (map_smul (Q p.2) _ _).symm
  have h3 {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (u : SmoothSection F) : (hw u).path t = u :=
    DFunLike.ext _ _ fun y => by
      have h4 : θ t = 1 := θ.one_of_mem_closedBall (by simpa [abs_le] using ⟨ht.1.le, ht.2.le⟩)
      exact (congrArg (· • u y) h4).trans (one_smul ℝ _)
  obtain ⟨t, ht, h4 : _ = _⟩ := (Measure.dense_of_ae (coe_operator_eq h hs hcl hK hK' h1
    h2)).inter_open_nonempty (Ioo (-1) 1) isOpen_Ioo ⟨0, by simp⟩
  have h5 := coe_path_eq hK hK' h1 t
  rw [show hK.isSmooth.path t = u from h3 ht u,
    show hK'.isSmooth.path t = u' from h3 ht u'] at h4 h5
  exact ⟨h5.symm, eq_sub_of_add_eq' h4.symm⟩

variable {D : ℝ → Module.End ℝ (SmoothSection F)}
  {Λ : ℝ → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {s : ℝ → ℝ} {ε : ℝ}

/-- The complex linear part of the operator `d/dt + D(t)` on the slices. -/
private theorem coeFn_sliceEquiv_evolution_eq (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hu : F.cylinder.IsJet K.1 u) (hu' : F.cylinder.IsJet K'.1 u')
    (hK : F.cylinder.jetValue K' = F.sliceTerm (.const ℝ P) (F.cylinder.jetValue K))
    (hK' : F.evolution β 0 K' = F.sliceTerm (.const ℝ P) (F.evolution β 0 K) +
      F.sliceTerm (.const ℝ C) (F.cylinder.jetValue K)) (hP : ∀ x, P (P x) = -x)
    (hΛ : ∀ t (w : SmoothSection F), Λ t w = (D t w - h.operator w : SmoothSection F))
    (hb : ∀ t, b t = (1 - s t) • Λ t + s t • (1 / 2 : ℝ) •
      (Λ t - P ∘L Λ t ∘L P - P ∘L C) - ε • .id ℝ _) :
    F.sliceEquiv (F.evolution β b K) =ᵐ[volume] fun t =>
      ((hu.isSmooth.cylinder_deriv_zero.path t - ε • hu.isSmooth.path t +
        D t (hu.isSmooth.path t) : SmoothSection F) : Completion (SmoothSection F)) -
          (s t / 2) • ((D t (hu.isSmooth.path t) : Completion (SmoothSection F)) +
            P (D t (hu'.isSmooth.path t))) := by
  filter_upwards [coeFn_sliceEquiv_evolution h hs hcl b hu,
    coe_operator_eq h hs hcl hu hu' hK hK'] with t h1 h2
  rw [h1, hb]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ← coe_path_eq hu hu' hK t, hΛ, Completion.coe_sub,
    Completion.coe_add, Completion.coe_smul, map_sub, h2, map_add, hP]
  module

/-- Bounded continuous functions of the time with given values on a compact set. -/
private theorem exists_eqOn {s : ℝ → ℝ} (hs : Continuous s) {S : Set ℝ} (hS : IsCompact S) :
    ∃ c : ℝ →ᵇ ℝ, ∀ t ∈ S, c t = s t := by
  have := isCompact_iff_compactSpace.1 hS
  obtain ⟨c, -, hc⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (.mkOfCompact ⟨fun t : S => s t, hs.comp continuous_subtype_val⟩) hS.isClosed
  exact ⟨c, fun t ht => DFunLike.congr_fun hc ⟨t, ht⟩⟩

variable {Q : N → V →L[ℝ] V}

/-- The complex linear part of the operator `d/dt + D(t)` on smooth sections. -/
private theorem coeFn_evolution_eq (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hu : F.cylinder.IsJet K.1 u) (hc : HasCompactSupport u) (hu' : F.cylinder.IsJet K'.1 u')
    (hc' : HasCompactSupport u')
    (hK : F.cylinder.jetValue K' = F.sliceTerm (.const ℝ P) (F.cylinder.jetValue K))
    (hK' : F.evolution β 0 K' = F.sliceTerm (.const ℝ P) (F.evolution β 0 K) +
      F.sliceTerm (.const ℝ C) (F.cylinder.jetValue K)) (hP : ∀ x, P (P x) = -x)
    (hPQ : ∀ f, F.sliceTerm (.const ℝ P) f =ᵐ[T.cylinder.volume] fun p => Q p.2 (f p))
    (hD : ∀ {w : ℝ × N → V} (hw : F.cylinder.IsSmooth w),
      F.cylinder.IsSmooth fun p => D p.1 (hw.path p.1) p.2)
    (hΛ : ∀ t (w : SmoothSection F), Λ t w = (D t w - h.operator w : SmoothSection F))
    (hsc : Continuous s) (hb : ∀ t, b t = (1 - s t) • Λ t + s t • (1 / 2 : ℝ) •
      (Λ t - P ∘L Λ t ∘L P - P ∘L C) - ε • .id ℝ _) :
    F.evolution β b K =ᵐ[T.cylinder.volume] fun p =>
      F.cylinder.deriv 0 u p - ε • u p + D p.1 (hu.isSmooth.path p.1) p.2 - (s p.1 / 2) •
        (D p.1 (hu.isSmooth.path p.1) p.2 + Q p.2 (D p.1 (hu'.isSmooth.path p.1) p.2)) := by
  have hS := (hc.isCompact.image continuous_fst).union (hc'.isCompact.image continuous_fst)
  obtain ⟨c, hcs⟩ := exists_eqOn (hsc.div_const 2) hS
  have h0 (t : ℝ) : c t = s t / 2 ∨ hu.isSmooth.path t = 0 ∧ hu'.isSmooth.path t = 0 := by
    refine or_iff_not_imp_left.2 fun ht => ?_
    have h1 := mt (hcs t) ht
    exact ⟨DFunLike.ext _ _ fun y => image_eq_zero_of_notMem_tsupport (f := u) (x := (t, y))
      fun h2 => h1 (.inl ⟨_, h2, rfl⟩), DFunLike.ext _ _ fun y =>
        image_eq_zero_of_notMem_tsupport (f := u') (x := (t, y)) fun h2 => h1 (.inr ⟨_, h2, rfl⟩)⟩
  have hcD {w : ℝ × N → V} (hw : F.cylinder.IsSmooth w) (hwc : HasCompactSupport w) :
      HasCompactSupport fun p : ℝ × N => D p.1 (hw.path p.1) p.2 := by
    refine .intro ((hwc.isCompact.image continuous_fst).prod isCompact_univ) fun p hp => ?_
    have h1 : hw.path p.1 = 0 := DFunLike.ext _ _ fun y =>
      image_eq_zero_of_notMem_tsupport (f := w) (x := (p.1, y)) fun h2 =>
        hp ⟨⟨_, h2, rfl⟩, mem_univ _⟩
    rw [h1, map_zero]
    rfl
  have hdc : HasCompactSupport (F.cylinder.deriv 0 u) :=
    .intro hc.isCompact fun p hp => MetricBundle.deriv_eq_zero_of_notMem_tsupport 0 hp
  have hg := hD hu.isSmooth
  have hg' := hD hu'.isSmooth
  have hq := (hu.isSmooth.cylinder_deriv_zero.sub (hu.isSmooth.const_smul ε)).add hg
  have hgl := hg.memLp 2 (hcD hu.isSmooth hc)
  have hgl' := hg'.memLp 2 (hcD hu'.isSmooth hc')
  have hql := hq.memLp 2 ((hdc.sub (hc.comp_left (smul_zero ε))).add (hcD hu.isSmooth hc))
  let B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (.id ℝ _)).compLeftContinuousBounded ℝ c
  have hB (t x) : B t x = c t • x := rfl
  have key : F.evolution β b K = hql.toLp - F.sliceTerm B
      (hgl.toLp + F.sliceTerm (.const ℝ P) hgl'.toLp) := by
    refine F.sliceEquiv.injective (Lp.ext ?_)
    have k1 := Lp.coeFn_sub (F.sliceEquiv hql.toLp) (F.sliceEquiv (F.sliceTerm B
      (hgl.toLp + F.sliceTerm (.const ℝ P) hgl'.toLp)))
    have k2 := MetricBundle.coeFn_sliceEquiv_sliceTerm B
      (hgl.toLp + F.sliceTerm (.const ℝ P) hgl'.toLp)
    have k3 := Lp.coeFn_add (F.sliceEquiv hgl.toLp) (F.sliceEquiv (F.sliceTerm (.const ℝ P)
      hgl'.toLp))
    have k4 := MetricBundle.coeFn_sliceEquiv_sliceTerm (.const ℝ P) hgl'.toLp
    rw [← map_sub] at k1
    rw [← map_add] at k3
    filter_upwards [coeFn_sliceEquiv_evolution_eq h hs hcl hu hu' hK hK' hP hΛ hb, k1, k2, k3, k4,
      hq.coeFn_sliceEquiv hql.coeFn_toLp, hg.coeFn_sliceEquiv hgl.coeFn_toLp,
      hg'.coeFn_sliceEquiv hgl'.coeFn_toLp] with t e1 e2 e3 e4 e5 e6 e7 e8
    rw [e1, e2, Pi.sub_apply, e3, e4, Pi.add_apply, e5, e6, e7, e8, hB]
    obtain h1 | ⟨h1, h2⟩ := h0 t
    · rw [h1]
      rfl
    · have z1 : D t (hu.isSmooth.path t) = 0 := by rw [h1, map_zero]
      have z2 : D t (hu'.isSmooth.path t) = 0 := by rw [h2, map_zero]
      refine congrArg₂ (· - ·) rfl ?_
      rw [z1, z2, show hg.path t = 0 from z1, show hg'.path t = 0 from z2, Completion.coe_zero,
        map_zero, map_zero, add_zero, smul_zero, smul_zero]
  have k1 := Lp.coeFn_sub hql.toLp (F.sliceTerm B (hgl.toLp + F.sliceTerm (.const ℝ P) hgl'.toLp))
  have k2 := MetricBundle.coeFn_sliceTerm_smul hB (hgl.toLp + F.sliceTerm (.const ℝ P) hgl'.toLp)
  have k3 := Lp.coeFn_add hgl.toLp (F.sliceTerm (.const ℝ P) hgl'.toLp)
  rw [key]
  filter_upwards [k1, hql.coeFn_toLp, k2, k3, hgl.coeFn_toLp, hPQ hgl'.toLp, hgl'.coeFn_toLp]
    with p e1 e2 e3 e4 e5 e6 e7
  rw [e1, Pi.sub_apply, e2, e3, e4, Pi.add_apply, e5, e6, e7]
  obtain h1 | ⟨h1, h2⟩ := h0 p.1
  · rw [h1]
  · have z1 : D p.1 (hu.isSmooth.path p.1) p.2 = 0 := by
      rw [h1, map_zero]
      rfl
    have z2 : D p.1 (hu'.isSmooth.path p.1) p.2 = 0 := by
      rw [h2, map_zero]
      rfl
    rw [z1, z2, map_zero, add_zero, add_zero, smul_zero, smul_zero]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] in
/-- Products with an exponential function of the time are smooth. -/
theorem isSmooth_exp_smul (ε : ℝ) (hu : F.cylinder.IsSmooth u) :
    F.cylinder.IsSmooth fun p => Real.exp (ε * p.1) • u p :=
  MetricBundle.IsSmooth.smul (φ := fun p : ℝ × N => Real.exp (ε * p.1))
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst) hu

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] in
/-- The derivative in time of a product with an exponential function. -/
private theorem deriv_exp_smul (ε : ℝ) (hu : F.cylinder.IsSmooth u) (p : ℝ × N) :
    F.cylinder.deriv 0 (fun p => Real.exp (ε * p.1) • u p) p - ε • Real.exp (ε * p.1) • u p =
      Real.exp (ε * p.1) • F.cylinder.deriv 0 u p := by
  have h1 := MetricBundle.hasDerivAt_cylinder ((isSmooth_exp_smul ε hu).isDiffAt p)
  have h2 := (((hasDerivAt_id p.1).const_mul ε).exp).smul
    (MetricBundle.hasDerivAt_cylinder (hu.isDiffAt p))
  rw [h1.unique h2]
  simp [smul_smul, mul_comm]

/-- **The complex linear part** of the operator `d/dt + D(t)` on sections with a weight. -/
theorem coeFn_evolution_exp_smul (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hu : F.cylinder.IsSmooth u) (hc : HasCompactSupport u) (hu' : F.cylinder.IsSmooth u')
    (hc' : HasCompactSupport u')
    (hJ : F.cylinder.IsJet K.1 fun p => Real.exp (ε * p.1) • u p)
    (hJ' : F.cylinder.IsJet K'.1 fun p => Real.exp (ε * p.1) • u' p)
    (hK : F.cylinder.jetValue K' = F.sliceTerm (.const ℝ P) (F.cylinder.jetValue K))
    (hK' : F.evolution β 0 K' = F.sliceTerm (.const ℝ P) (F.evolution β 0 K) +
      F.sliceTerm (.const ℝ C) (F.cylinder.jetValue K)) (hP : ∀ x, P (P x) = -x)
    (hPQ : ∀ f, F.sliceTerm (.const ℝ P) f =ᵐ[T.cylinder.volume] fun p => Q p.2 (f p))
    (hD : ∀ {w : ℝ × N → V} (hw : F.cylinder.IsSmooth w),
      F.cylinder.IsSmooth fun p => D p.1 (hw.path p.1) p.2)
    (hΛ : ∀ t (w : SmoothSection F), Λ t w = (D t w - h.operator w : SmoothSection F))
    (hsc : Continuous s) (hb : ∀ t, b t = (1 - s t) • Λ t + s t • (1 / 2 : ℝ) •
      (Λ t - P ∘L Λ t ∘L P - P ∘L C) - ε • .id ℝ _) :
    F.evolution β b K =ᵐ[T.cylinder.volume] fun p => Real.exp (ε * p.1) •
      (F.cylinder.deriv 0 u p + D p.1 (hu.path p.1) p.2 - (s p.1 / 2) •
        (D p.1 (hu.path p.1) p.2 + Q p.2 (D p.1 (hu'.path p.1) p.2))) := by
  refine (coeFn_evolution_eq h hs hcl hJ (hasCompactSupport_exp_smul ε hc) hJ'
    (hasCompactSupport_exp_smul ε hc') hK hK' hP hPQ hD hΛ hsc
    hb).trans (.of_forall fun p => ?_)
  have h1 : hJ.isSmooth.path p.1 = Real.exp (ε * p.1) • hu.path p.1 := rfl
  have h2 : hJ'.isSmooth.path p.1 = Real.exp (ε * p.1) • hu'.path p.1 := rfl
  have h3 (x : SmoothSection F) :
      (Real.exp (ε * p.1) • x) p.2 = Real.exp (ε * p.1) • x p.2 := rfl
  beta_reduce
  rw [h1, h2, map_smul, map_smul, h3, h3, deriv_exp_smul ε hu, map_smul]
  module

end Evolution

namespace SliceDatum

open InstantonKnot (ImaginaryForm fieldForm hessianMap_hessianMap hessianSymbol imaginary
  imaginaryPair imaginaryProduct inner_hessianMap pairProduct pairsIn valuesIn)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

variable {N : SliceDatum I}

/-- Smooth sections with compact support and a weight are of class `L²_1`. -/
theorem exists_isJet_exp_smul (ε : ℝ) {u : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u) (hc : HasCompactSupport u) :
    ∃ J, N.bundle.imaginaryPairs.cylinder.IsJet (N.bundle.toPairJets J).1
      fun p => Real.exp (ε * p.1) • u p := by
  obtain ⟨K, hK⟩ := (isSmooth_exp_smul ε hu).exists_isJet (hasCompactSupport_exp_smul ε hc)
  exact ⟨N.bundle.toPairJets.symm K, (N.bundle.toPairJets.apply_symm_apply K).symm ▸ hK⟩

private theorem toPairs_valueTerm (b : ℝ →ᵇ N.ZeroTerm)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    toPairs N.frame (N.valueTerm b f) =
      N.bundle.imaginaryPairs.sliceTerm b (toPairs N.frame f) :=
  (toPairs N.frame).apply_symm_apply _

namespace UnitForm

variable (v : N.UnitForm)

/-- The complex structure of the square integrable pairs over the cylinder. -/
private theorem coeFn_sliceTerm_product
    (f : Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 N.frame.cylinder.volume) :
    N.bundle.imaginaryPairs.sliceTerm (.const ℝ v.product) f =ᵐ[N.frame.cylinder.volume]
      fun p => -pairProduct (v.toFun p.2) (f p) := by
  let g := (toPairs N.frame).symm f
  have hg : toPairs N.frame g = f := (toPairs N.frame).apply_symm_apply f
  rw [← hg, ← toPairs_valueTerm]
  filter_upwards [coeFn_toPairs (N.valueTerm (.const ℝ v.product) g), v.coeFn_valueTerm g,
    coeFn_toPairs g] with p h2 h3 h4
  refine h2.trans ((congrArg imaginaryPair h3).trans ((map_neg imaginaryPair _).trans
    (congrArg Neg.neg ?_)))
  rw [h4]
  exact congrArg (fun a => imaginaryPair (imaginaryProduct (fieldForm (v.toFun p.2)) a))
    (imaginaryPair.symm_apply_apply (g p)).symm

variable {A : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : N.bundle.IsConnectionPath A)
  {Λ : ℝ → N.ZeroTerm} {s : ℝ → ℝ} {ε : ℝ} {b : ℝ →ᵇ N.ZeroTerm}
  {J : N.bundle.cylinder.imaginaryForms.jets}
  {u u' : ℝ × N.Slice → pairsIn imaginary (valuesIn 3 imaginary)}

/-- The complex structure of the forms over the cylinder in terms of pairs. -/
private theorem jetValue_toPairJets (J : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.imaginaryPairs.cylinder.jetValue (N.bundle.toPairJets (v.jetStructure J)) =
      N.bundle.imaginaryPairs.sliceTerm (.const ℝ v.product)
        (N.bundle.imaginaryPairs.cylinder.jetValue (N.bundle.toPairJets J)) :=
  (QuaternionBundle.jetValue_toPairJets (v.jetStructure J)).trans ((congrArg (toPairs N.frame)
    (v.jetValue_jetStructure J)).trans ((toPairs_valueTerm _ _).trans (congrArg
      (N.bundle.imaginaryPairs.sliceTerm (.const ℝ v.product))
        (QuaternionBundle.jetValue_toPairJets J).symm)))

/-- The operator `d/dt + D₀` and the complex structure in terms of pairs. -/
private theorem evolution_toPairJets (J : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.imaginaryPairs.evolution (fun i => (hessianSymbol ℍ[ℝ] i).restrict
      (hessianSymbol_mem i)) 0 (N.bundle.toPairJets (v.jetStructure J)) =
        N.bundle.imaginaryPairs.sliceTerm (.const ℝ v.product)
          (N.bundle.imaginaryPairs.evolution (fun i => (hessianSymbol ℍ[ℝ] i).restrict
            (hessianSymbol_mem i)) 0 (N.bundle.toPairJets J)) +
          N.bundle.imaginaryPairs.sliceTerm (.const ℝ v.commutator)
            (N.bundle.imaginaryPairs.cylinder.jetValue (N.bundle.toPairJets J)) :=
  (toPairs_line 0 (v.jetStructure J)).symm.trans ((congrArg (toPairs N.frame)
    (v.line_jetStructure J)).trans ((map_add (toPairs N.frame) _ _).trans (congrArg₂ (· + ·)
      ((toPairs_valueTerm _ _).trans (congrArg (N.bundle.imaginaryPairs.sliceTerm
        (.const ℝ v.product)) (toPairs_line 0 J))) ((toPairs_valueTerm _ _).trans (congrArg
          (N.bundle.imaginaryPairs.sliceTerm (.const ℝ v.commutator))
            (QuaternionBundle.jetValue_toPairJets J).symm)))))

/-- The complex structure on smooth sections with compact support. -/
private theorem isJet_jetStructure
    (hu : N.bundle.imaginaryPairs.cylinder.IsJet (N.bundle.toPairJets J).1 u)
    (hu' : N.bundle.imaginaryPairs.cylinder.IsSmooth u') (hc' : HasCompactSupport u')
    (h : ∀ᵐ p ∂N.frame.cylinder.volume, u' p = -pairProduct (v.toFun p.2) (u p)) :
    N.bundle.imaginaryPairs.cylinder.IsJet (N.bundle.toPairJets (v.jetStructure J)).1 u' := by
  obtain ⟨K, hK⟩ := hu'.exists_isJet hc'
  suffices h1 : K = N.bundle.toPairJets (v.jetStructure J) from h1 ▸ hK
  refine N.bundle.imaginaryPairs.cylinder.injective_jetValue (Lp.ext ?_)
  have h1 := v.coeFn_sliceTerm_product
    (N.bundle.imaginaryPairs.cylinder.jetValue (N.bundle.toPairJets J))
  rw [← v.jetValue_toPairJets J] at h1
  filter_upwards [h, h1, hu.fst_ae_eq, hK.fst_ae_eq] with p h2 h3 h4 h5
  exact h5.trans (h2.trans ((congrArg (-pairProduct (v.toFun p.2) ·) h4.symm).trans h3.symm))

/-- The complex structure of smooth pairs over the cylinder. -/
private theorem exists_isJet_product (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u)
    (hc : HasCompactSupport u) (hu' : N.bundle.imaginaryPairs.cylinder.IsSmooth u')
    (hc' : HasCompactSupport u') (h : ∀ p, u' p = -pairProduct (v.toFun p.2) (u p)) :
    ∃ K K', N.bundle.imaginaryPairs.cylinder.IsJet K.1 u ∧
      N.bundle.imaginaryPairs.cylinder.IsJet K'.1 u' ∧
      N.bundle.imaginaryPairs.cylinder.jetValue K' = N.bundle.imaginaryPairs.sliceTerm
        (.const ℝ v.product) (N.bundle.imaginaryPairs.cylinder.jetValue K) ∧
      N.bundle.imaginaryPairs.evolution
          (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) 0 K' =
        N.bundle.imaginaryPairs.sliceTerm (.const ℝ v.product) (N.bundle.imaginaryPairs.evolution
          (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) 0 K) +
        N.bundle.imaginaryPairs.sliceTerm (.const ℝ v.commutator)
          (N.bundle.imaginaryPairs.cylinder.jetValue K) := by
  refine (hu.exists_isJet hc).elim fun K hK => ?_
  have h0 : N.bundle.imaginaryPairs.cylinder.IsJet
      (N.bundle.toPairJets (N.bundle.toPairJets.symm K)).1 u :=
    (N.bundle.toPairJets.apply_symm_apply K).symm ▸ hK
  exact ⟨_, _, h0, v.isJet_jetStructure h0 hu' hc' (.of_forall h), v.jetValue_toPairJets _,
    v.evolution_toPairJets _⟩

private theorem product_commutator_coe {u u' : SmoothSection N.bundle.imaginaryPairs}
    (h : ∀ x, u' x = -pairProduct (v.toFun x) (u x)) :
    v.product u = u' ∧ v.commutator u = (N.bundle.isParallelSymbol_imaginaryPairs.operator u' :
      Completion (SmoothSection N.bundle.imaginaryPairs)) -
        v.product (N.bundle.isParallelSymbol_imaginaryPairs.operator u) :=
  coe_eq_of_forall (F := N.bundle.imaginaryPairs)
    (β := fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i))
    (P := v.product) (C := v.commutator)
    (Q := fun x => -(pairProduct (v.toFun x)).toContinuousLinearMap)
    N.bundle.isParallelSymbol_imaginaryPairs (fun i p q => inner_hessianMap i p.1 q.1)
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) h v.exists_isJet_product

/-- **The complex structure** on smooth pairs. -/
theorem product_coe {u u' : SmoothSection N.bundle.imaginaryPairs}
    (h : ∀ x, u' x = -pairProduct (v.toFun x) (u x)) : v.product u = u' :=
  (v.product_commutator_coe h).1

/-- **The commutator with the extended Hessian** on smooth pairs. -/
theorem commutator_coe {u u' : SmoothSection N.bundle.imaginaryPairs}
    (h : ∀ x, u' x = -pairProduct (v.toFun x) (u x)) :
    v.commutator u = (N.bundle.isParallelSymbol_imaginaryPairs.operator u' :
      Completion (SmoothSection N.bundle.imaginaryPairs)) -
        v.product (N.bundle.isParallelSymbol_imaginaryPairs.operator u) :=
  (v.product_commutator_coe h).2

/-- **The complex linear part** of the linearised equation along a path of connections. -/
theorem coeFn_toPairs_line (hs : Continuous s) (hb : ∀ t, b t =
      (1 - s t) • N.term.limitTerm (hA.isConnection t) +
        s t • v.complexPart (N.term.limitTerm (hA.isConnection t)) - ε • .id ℝ _)
    (hu : N.bundle.imaginaryPairs.cylinder.IsSmooth u) (hc : HasCompactSupport u)
    (hu' : N.bundle.imaginaryPairs.cylinder.IsSmooth u') (hc' : HasCompactSupport u')
    (h : ∀ᵐ p ∂N.frame.cylinder.volume, u' p = -pairProduct (v.toFun p.2) (u p))
    (hJ : N.bundle.imaginaryPairs.cylinder.IsJet (N.bundle.toPairJets J).1
      fun p => Real.exp (ε * p.1) • u p) :
    toPairs N.frame (N.line b J) =ᵐ[N.frame.cylinder.volume] fun p => Real.exp (ε * p.1) •
      (N.bundle.imaginaryPairs.cylinder.deriv 0 u p +
        N.term.hessian (hA.isConnection p.1) (hu.path p.1) p.2 - (s p.1 / 2) •
          (N.term.hessian (hA.isConnection p.1) (hu.path p.1) p.2 +
            -pairProduct (v.toFun p.2)
              (N.term.hessian (hA.isConnection p.1) (hu'.path p.1) p.2))) := by
  have hJ' := v.isJet_jetStructure hJ (isSmooth_exp_smul ε hu') (hasCompactSupport_exp_smul ε hc')
    (h.mono fun p hp => (congrArg (Real.exp (ε * p.1) • ·) hp).trans ((smul_neg _ _).trans
      (congrArg Neg.neg (map_smul (pairProduct (v.toFun p.2)) _ _).symm)))
  have h1 := coeFn_evolution_exp_smul (F := N.bundle.imaginaryPairs)
    (β := fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i))
    (D := fun t => N.term.hessian (hA.isConnection t))
    (Λ := fun t => N.term.limitTerm (hA.isConnection t))
    (Q := fun x => -(pairProduct (v.toFun x)).toContinuousLinearMap)
    N.bundle.isParallelSymbol_imaginaryPairs (fun i p q => inner_hessianMap i p.1 q.1)
      (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) hu hc hu' hc' hJ hJ'
        (v.jetValue_toPairJets J) (v.evolution_toPairJets J)
          (DFunLike.congr_fun v.product_comp_self) v.coeFn_sliceTerm_product
            (fun hw => N.term.isSmooth_hessian_path hA hw)
              (fun t w => N.term.limitTerm_coe (hA.isConnection t) w) hs hb
  rw [← toPairs_line] at h1
  exact h1

end UnitForm

end SliceDatum

end FurtherProofs.Orbifold
