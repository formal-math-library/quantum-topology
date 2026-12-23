import Canon.FurtherTheory.StolzTeichner.ModuleSheaf
import Canon.Lemmas.FurtherTheory.StolzTeichner.Coordinates
import Canon.Lemmas.FurtherTheory.StolzTeichner.SmoothConvergence

/-!
# The topology of the functions on a supermanifold with complex functions

Functions converge if in every trivialisation all derivatives of all coefficients converge uniformly
on compact sets.

## Main results

* `FurtherTheory.CSManifold.tendsto_functions_iff`: convergence of functions.
* `FurtherTheory.CSManifold.continuous_pullback`: pullback of functions is continuous.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherTheory

open Supermanifold (chartPreimage chartPreimage_mono)

/-- A multilinear form is determined by its values on coordinate vectors. -/
theorem exists_eq_sum_apply (p k : ℕ) :
    ∃ L : (Fin k → Fin p) → ℂ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin p)) ℂ,
      ∀ M, M = ∑ w, L w (M fun j => EuclideanSpace.single (w j) 1) := by
  classical
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin p)) ℂ →ₗ[ℝ]
      (Fin k → Fin p) → ℂ :=
    { toFun := fun M w => M fun j => EuclideanSpace.single (w j) 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.2 fun M N h =>
    ContinuousMultilinearMap.toMultilinearMap_injective
      (Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin p) ℝ).toBasis)
        fun w => by
          simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
          exact congrFun h w)
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective hT
  refine ⟨fun w => LinearMap.toContinuousLinearMap (L ∘ₗ LinearMap.single ℝ (fun _ => ℂ) w),
    fun M => (DFunLike.congr_fun hL M).symm.trans ?_⟩
  conv_lhs => rw [LinearMap.comp_apply, ← Finset.univ_sum_single (T M), map_sum]
  rfl

namespace SuperTrivialization

variable {M : CSManifold.{u}} {p q : ℕ} (t : M.Trivialization p q) {U : Opens M.space}

theorem le_coords {V : Opens (EuclideanSpace ℝ (Fin p))} (hV : V ≤ t.image)
    (hU : chartPreimage t.chart V ≤ U) : V ≤ t.coords U := fun z hz =>
  ⟨⟨z, hV hz⟩, hU ⟨t.chart.symm ⟨z, hV hz⟩, by simpa using hz, rfl⟩, rfl⟩

variable (U) in
/-- The coefficient of a product of odd generators, as a smooth function. -/
abbrev coeff (s : Finset (Fin q)) : M.functions U →ₗ[ℂ] smoothFunctions (t.coords U) :=
  coeffFunction s ∘ₗ (t.onCoords U).toLinearMap

end SuperTrivialization

namespace CSManifold

variable {S : CSManifold.{u}} {U : Opens S.space}

theorem coefficient_eq (t : S.Trivialization S.evenDim S.oddDim)
    {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ t.image)
    (hU : chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim)) (a : S.functions U) :
    EqOn (coefficient t hV hU s a) (extendZero (t.coeff U s a).1) V := fun z hz => by
  have hz' := t.le_coords hV hU hz
  rw [coefficient, dif_pos (show z ∈ V from hz), ← S.restrict_restrict
    (chartPreimage_mono t.chart (t.le_coords hV hU)) (t.preimage_coords_le U),
    t.triv_restrict V _ (t.le_coords hV hU) (t.coords_le U)]
  exact (extendZero_apply (t.coeff U s a).1 ⟨z, hz'⟩).symm

theorem iteratedFDeriv_coefficient (t : S.Trivialization S.evenDim S.oddDim)
    {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ t.image)
    (hU : chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim)) (a : S.functions U) (k : ℕ)
    {z : EuclideanSpace ℝ (Fin S.evenDim)} (hz : z ∈ V) :
    iteratedFDeriv ℝ k (coefficient t hV hU s a) z =
      iteratedFDeriv ℝ k (extendZero (t.coeff U s a).1) z :=
  (((coefficient_eq t hV hU s a).eventuallyEq_of_mem
    (V.2.mem_nhds hz)).iteratedFDeriv ℝ k).eq_of_nhds

variable (U) in
/-- A derivative of a coefficient, as a continuous function. -/
def jet (i : S.Trivialization S.evenDim S.oddDim × Finset (Fin S.oddDim) × List (Fin S.evenDim)) :
    S.functions U →ₗ[ℂ] C(i.1.coords U, ℂ) :=
  toContinuousMap.toLinearMap ∘ₗ derivative i.2.2 ∘ₗ i.1.coeff U i.2.1

/-- The topology of the functions on an open set is induced by linear maps to spaces of continuous
functions. -/
theorem functionsTopology_eq (U : Opens S.space) :
    S.functionsTopology U = ⨅ i, TopologicalSpace.induced (jet U i) inferInstance := by
  have hmain : ∀ (a : S.functions U) (l : Filter (S.functions U)),
      (∀ (t : S.Trivialization S.evenDim S.oddDim) V (hV : V ≤ t.image)
        (hU : chartPreimage t.chart V ≤ U) s (k : ℕ) K, IsCompact K → K ⊆ V →
          TendstoUniformlyOn (fun b => iteratedFDeriv ℝ k (coefficient t hV hU s b))
            (iteratedFDeriv ℝ k (coefficient t hV hU s a)) l K) ↔
      ∀ (t : S.Trivialization S.evenDim S.oddDim) s,
        TendstoSmooth (t.coeff U s) l (t.coeff U s a) := by
    refine fun a l => ⟨fun h t s w => ?_, fun h t V hV hU s k K hK hKV => ?_⟩
    · refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun K hK u hu => ?_
      have := (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin w.length => EuclideanSpace ℝ (Fin S.evenDim)) ℂ fun j =>
          EuclideanSpace.single (w.get j) 1).uniformContinuous.comp_tendstoUniformlyOn
            (h t _ (t.coords_le U) (t.preimage_coords_le U) s w.length _
              (hK.image continuous_subtype_val) (Subtype.coe_image_subset _ K)) u hu
      filter_upwards [this] with b hb z hz
      have := hb z.1 ⟨z, hz, rfl⟩
      simp only [Function.comp_apply, iteratedFDeriv_coefficient t _ _ s _ _ z.2,
        ContinuousMultilinearMap.apply_apply, iteratedFDeriv_extendZero, List.ofFn_get] at this
      exact this
    · obtain ⟨L, hL⟩ := exists_eq_sum_apply S.evenDim k
      have := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
        (tendsto_finsetSum Finset.univ fun w _ => ((ContinuousMap.continuous_postcomp
          ⟨L w, (L w).continuous⟩).tendsto _).comp (h t s (List.ofFn w)))
        (Subtype.val ⁻¹' K) (Topology.IsInducing.subtypeVal.isCompact_preimage' hK
          fun z hz => ⟨⟨z, t.le_coords hV hU (hKV hz)⟩, rfl⟩)
      intro u hu
      filter_upwards [this u hu] with b hb z hz
      have hz' := hb ⟨z, t.le_coords hV hU (hKV hz)⟩ hz
      have e : ∀ b, iteratedFDeriv ℝ k (coefficient t hV hU s b) z = (∑ w,
          (ContinuousMap.mk (L w) (L w).continuous).comp (toContinuousMap
            (derivative (List.ofFn w) (t.coeff U s b)))) ⟨z, t.le_coords hV hU (hKV hz)⟩ :=
        fun b => by
        rw [iteratedFDeriv_coefficient t hV hU s b k (hKV hz), hL (iteratedFDeriv ℝ k _ z),
          ContinuousMap.sum_apply]
        exact Finset.sum_congr rfl fun w _ => congrArg (L w)
          (iteratedFDeriv_extendZero _ w ⟨z, t.le_coords hV hU (hKV hz)⟩)
      rw [e, e]
      exact hz'
  refine TopologicalSpace.ext_nhds fun a => eq_of_forall_le_iff fun l => ?_
  rw [functionsTopology]
  simp only [nhds_iInf, nhds_induced, le_iInf_iff, ← tendsto_iff_comap]
  refine Iff.trans ?_ ((hmain a l).trans ⟨fun h i => h i.1 i.2.1 i.2.2, fun h t s w => h (t, s, w)⟩)
  refine forall₅_congr fun t V hV hU s => forall₄_congr fun k K hK hKV => ?_
  exact UniformFun.tendsto_iff_tendstoUniformly.trans
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.symm

/-- Functions converge if all their coefficients do. -/
theorem tendsto_functions_iff {X : Type*} {l : Filter X} {F : X → S.functions U}
    {a : S.functions U} :
    Tendsto F l (@nhds _ (S.functionsTopology U) a) ↔ ∀ t : S.Trivialization S.evenDim S.oddDim,
      TendstoGrassmann (fun x => t.onCoords U (F x)) l (t.onCoords U a) := by
  rw [functionsTopology_eq, nhds_iInf, tendsto_iInf]
  simp only [nhds_induced, tendsto_comap_iff]
  exact ⟨fun h t s w => h (t, s, w), fun h i => h i.1 i.2.1 i.2.2⟩

theorem coeffFunction_onCoords_restrict (t : S.Trivialization S.evenDim S.oddDim)
    {U' : Opens S.space} (h : U ≤ U') (a : S.functions U') (s : Finset (Fin S.oddDim)) :
    coeffFunction s (t.onCoords U (S.restrict h a)) =
      restrictSmooth (t.coords_mono h) (coeffFunction s (t.onCoords U' a)) := by
  have e : S.restrict (t.preimage_coords_le U) (S.restrict h a) =
      S.restrict (chartPreimage_mono t.chart (t.coords_mono h))
        (S.restrict (t.preimage_coords_le U') a) := by
    rw [S.restrict_restrict, S.restrict_restrict]
  refine Subtype.ext (funext fun y => ?_)
  change (grassmannBasis _).repr ((t.triv _ (t.coords_le U)
    (S.restrict (t.preimage_coords_le U) (S.restrict h a))).1 y) s = _
  rw [e, t.triv_restrict _ _ (t.coords_mono h) (t.coords_le U')]
  rfl

section

variable {X : Type*} {l : Filter X} {U' : Opens S.space} {F : X → S.functions U'}
  {a : S.functions U'}

theorem tendsto_restrict (hF : Tendsto F l (@nhds _ (S.functionsTopology U') a)) (h : U ≤ U') :
    Tendsto (fun x => S.restrict h (F x)) l (@nhds _ (S.functionsTopology U) (S.restrict h a)) := by
  refine tendsto_functions_iff.2 fun t s => ?_
  simp only [coeffFunction_onCoords_restrict]
  exact (tendsto_functions_iff.1 hF t s).comp _ _

/-- Convergence of functions is local. -/
theorem tendsto_functions_of_local (h : ∀ x ∈ U', ∃ (V : Opens S.space) (hV : V ≤ U'), x ∈ V ∧
    Tendsto (fun x => S.restrict hV (F x)) l (@nhds _ (S.functionsTopology V) (S.restrict hV a))) :
    Tendsto F l (@nhds _ (S.functionsTopology U') a) := by
  refine tendsto_functions_iff.2 fun t s => .of_local fun y => ?_
  obtain ⟨_, z, hz, rfl⟩ := y
  obtain ⟨V, hV, hxV, hF⟩ := h _ hz
  refine ⟨t.coords V, t.coords_mono hV, ⟨z, hxV, rfl⟩, ?_⟩
  simpa only [coeffFunction_onCoords_restrict] using tendsto_functions_iff.1 hF t s

end

variable {T : CSManifold.{u}}

/-- Pullback of functions on the domain of a trivialisation is continuous for the convergence of
coefficients in this trivialisation. -/
theorem tendsto_pullback_of_le (f : Hom T S) (t' : S.Trivialization S.evenDim S.oddDim)
    (hU : U ≤ t'.domain) {X : Type*} {l : Filter X} {F : X → S.functions U} {a : S.functions U}
    (hF : TendstoGrassmann (fun x => t'.onCoords U (F x)) l (t'.onCoords U a)) :
    Tendsto (fun x => f.pullback U (F x)) l
      (@nhds _ (T.functionsTopology (Opens.comap f.toContinuousMap U)) (f.pullback U a)) := by
  refine tendsto_functions_iff.2 fun t => ?_
  have hle : U ≤ chartPreimage t'.chart (t'.coords U) := fun x hx =>
    t'.mem_preimage_coords (hU hx) hx
  let Φ : grassmannFunctions S.evenDim S.oddDim (t'.coords U) →ₐ[ℂ] S.functions U :=
    (S.restrict hle).toAlgHom.comp (t'.triv _ (t'.coords_le U)).symm.toAlgHom
  have hΦ : ∀ a, Φ (t'.onCoords U a) = a := fun a => by
    change S.restrict hle ((t'.triv _ _).symm ((t'.triv _ _) (S.restrict _ a))) = a
    rw [AlgEquiv.symm_apply_apply, S.restrict_restrict, S.restrict_refl]
  let Ψ := (t.onCoords (Opens.comap f.toContinuousMap U)).comp ((f.pullback U).toAlgHom.comp Φ)
  have hΨ : ∀ a, Ψ (t'.onCoords U a) = t.onCoords _ (f.pullback U a) := fun a =>
    congrArg (fun b => t.onCoords _ (f.pullback U b)) (hΦ a)
  have hΦ' : ∀ g, t'.onCoords U (Φ g) = g := fun g => by
    change (t'.triv _ _) (S.restrict _ (S.restrict hle ((t'.triv _ _).symm g))) = g
    rw [S.restrict_restrict, S.restrict_refl, AlgEquiv.apply_symm_apply]
  choose x hx hxU hy using t.exists_eval (U := Opens.comap f.toContinuousMap U)
  have hpar : ∀ g g' : grassmannFunctions S.evenDim S.oddDim (t'.coords U),
      (∀ z, CliffordAlgebra.involute (g.1 z) = g'.1 z) →
        ∀ y, CliffordAlgebra.involute ((Ψ g).1 y) = (Ψ g').1 y := fun g g' h y => by
    have e : (S.functions U).parity (Φ g) = Φ g' := by
      rw [← hΦ ((S.functions U).parity (Φ g))]
      refine congrArg Φ (Subtype.ext (funext fun z => ?_))
      change (t'.triv _ _ (S.restrict _ ((S.functions U).parity (Φ g)))).1 z = _
      rw [(S.restrict _).map_parity, t'.triv_parity, ← h, ← congrArg (fun g => g.1 z) (hΦ' g)]
      rfl
    change CliffordAlgebra.involute ((t.onCoords _ (f.pullback U (Φ g))).1 y) =
      (t.onCoords _ (f.pullback U (Φ g'))).1 y
    rw [hy, hy, ← t.eval_parity, ← (f.pullback U).map_parity, ← e]
  have := hF.map (Ψ := Ψ) (comp_ofSmooth_mem_span Ψ (fun i y => ?_) (fun j y => ?_)
    (fun y => t'.point (hU (hxU y)) (hxU y)) fun i y => ?_)
  · simpa only [hΨ] using this
  · exact hpar _ _ (fun z => AlgHom.commutes CliffordAlgebra.involute _) y
  · refine (hpar _ (-ofGrassmann _ (ExteriorAlgebra.ι ℂ (Pi.single j 1))) (fun z =>
      CliffordAlgebra.involute_ι _) y).trans ?_
    rw [map_neg]
    rfl
  · change ExteriorAlgebra.algebraMapInv ((t.onCoords _ (f.pullback U (Φ _))).1 y) = _
    rw [hy]
    refine (hasValue_iff t (hx y) (hxU y)).1 (HasValue.pullback f ((hasValue_iff t' (hU (hxU y))
      (hxU y)).2 ?_))
    change ExteriorAlgebra.algebraMapInv ((t'.onCoords U (Φ _)).1 _) = _
    rw [hΦ']
    exact AlgHom.commutes _ _

/-- Pullback of functions is continuous. -/
theorem continuous_pullback (f : Hom T S) (U : Opens S.space) :
    Continuous[S.functionsTopology U, T.functionsTopology (Opens.comap f.toContinuousMap U)]
      (f.pullback U) := by
  let _ := S.functionsTopology U
  let _ := T.functionsTopology (Opens.comap f.toContinuousMap U)
  refine continuous_iff_continuousAt.2 fun a => tendsto_functions_of_local fun x hx => ?_
  obtain ⟨t, ht⟩ := S.locallyTrivial (f x)
  refine ⟨Opens.comap f.toContinuousMap (U ⊓ t.domain),
    OrderHomClass.mono (Opens.comap f.toContinuousMap) inf_le_left, ⟨hx, ht⟩, ?_⟩
  simp only [← f.pullback_restrict (inf_le_left : U ⊓ t.domain ≤ U)]
  exact tendsto_pullback_of_le f t inf_le_right
    (tendsto_functions_iff.1 (tendsto_restrict tendsto_id _) t)

end CSManifold

end FurtherTheory

end
