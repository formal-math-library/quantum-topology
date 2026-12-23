/-
The field of rational functions of a component of a curve with nodes.
-/
import Canon.Lemmas.Checks.AlgebraicCurves.Genus
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.GromovWitten.PointSurface.OpenSets
import Canon.Lemmas.GromovWitten.PointSurface.RegularFunctions
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Components
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Ramification
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions

/-!
# The rational functions on a component

Let a nodal Riemann surface be the surface of the complex points of a curve.  The rational functions
on a component of the curve are the meromorphic functions on the connected component of the surface
over it.  So the places of the component are the points of the surface over it, and the genus of its
function field is that of the surface.

## Main definitions

* `GromovWitten.HasValues`: a rational function on a component and its values on the surface.

## Main results

* `GromovWitten.IsPointSurface.exists_algEquiv`: the rational functions on a component.
* `GromovWitten.IsPointSurface.exists_bijective_place`: its places and its genus.
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open AlgebraicSet Checks.AlgebraicCurves TopologicalSpace
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open StatementNotions.SchemePoints
open scoped Manifold Topology

noncomputable section

namespace GromovWitten

section Restriction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A function is meromorphic on an open part where it is on the surface. -/
theorem meromorphicAt_comp_val_iff (U : Opens S) (f : S → ℂ) (y : U) :
    RiemannSurface.MeromorphicAt (f ∘ Subtype.val) y ↔ RiemannSurface.MeromorphicAt f (y : S) := by
  refine MeromorphicAt.meromorphicAt_congr (nhdsWithin_le_nhds ?_)
  filter_upwards [(chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)] with w hw
  exact congrArg f ((chartAt ℂ (y : S)).subtypeRestr_symm_apply ⟨y⟩ hw)

/-- The restriction of a meromorphic function to an open part. -/
def restrictMeromorphic (U : Opens S) : meromorphicFunctions S →ₐ[ℂ] meromorphicFunctions U where
  toFun f := ⟨(f : S → ℂ) ∘ Subtype.val, fun y _ =>
    (meromorphicAt_comp_val_iff U f y).2 (f.2 y trivial)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- A meromorphic function on an open and closed part extends by zero. -/
theorem exists_restrictMeromorphic_eq {K : Opens S} (hK : IsClosed (K : Set S))
    (f : meromorphicFunctions K) : ∃ g : meromorphicFunctions S, restrictMeromorphic K g = f ∧
      ∀ x ∉ K, (g : S → ℂ) x = 0 := by
  classical
  let g (x : S) : ℂ := if hx : x ∈ K then (f : K → ℂ) ⟨x, hx⟩ else 0
  have hg : g ∘ Subtype.val = (f : K → ℂ) := funext fun y => dif_pos y.2
  have hg0 {x : S} (hx : x ∉ K) : g x = 0 := dif_neg hx
  refine ⟨⟨g, fun x _ => ?_⟩, Subtype.ext hg, fun x => hg0⟩
  by_cases hx : x ∈ K
  · exact (meromorphicAt_comp_val_iff K g ⟨x, hx⟩).1 (hg ▸ f.2 _ trivial)
  · have h0 : ∀ᶠ y in 𝓝 x, (0 : ℂ) = g y := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      exact (hg0 hy).symm
    exact (MeromorphicAt.const 0 _).congr (nhdsWithin_le_nhds
      (((chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)).eventually h0))

end Restriction

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} {E : Scheme.{0}} {i : E ⟶ X.left} [IsClosedImmersion i]

/-- A regular function that restricts to zero on a closed subscheme has the value zero at its
points. -/
theorem evalOrZero_eq_zero_of_app_eq_zero {U : X.left.Opens} {s : Γ(X.left, U)}
    (hs : i.app U s = 0) {p : analyticPoints X} (hp : p ∈ pointsIn U) (hi : basePoint p ∈ range i) :
    evalOrZero s p = 0 := by
  let f : Over.mk (i ≫ X.hom) ⟶ X := Over.homMk i
  have : IsClosedImmersion f.left := ‹_›
  obtain ⟨r, rfl⟩ : p ∈ range (FurtherTheory.AnalyticPoints.map f) := by
    rw [FurtherTheory.AnalyticPoints.range_map_eq_compl]
    exact fun h => mem_pointsIn_iff.1 h hi
  refine (dif_pos hp).trans ((FurtherTheory.AnalyticPoints.evalHom_map f r hp s).trans ?_)
  exact (congrArg (evalHom r _) hs).trans (map_zero _)

namespace IsPointSurface

variable (h : IsPointSurface N q) [IsIntegral E] [IsProper X.hom]
  (hX : ∀ x, HasAxesChart X.hom x) {K : Opens N.carrier}
  (hK : ∀ y ∈ K, basePoint (q y) ∈ range i)

include h hX hK

/-- An open set that meets a component of the curve contains almost all points of a component of the
surface over it. -/
theorem finite_notMem [ConnectedSpace K] (U : X.left.Opens) [Nonempty (i ⁻¹ᵁ U)] :
    {y | y ∈ K ∧ q y ∉ pointsIn U}.Finite := by
  have hKc : IsPreconnected (K : Set N.carrier) := isPreconnected_iff_preconnectedSpace.2
    (inferInstanceAs (PreconnectedSpace K))
  by_cases hne : ∃ y ∈ K, q y ∈ pointsIn U
  · obtain ⟨y, hy, hyU⟩ := hne
    refine ((h.isOpen_preimage_and_finite hX U).2 y hyU).subset fun z hz => ⟨?_, hz.2⟩
    exact hKc.subset_connectedComponent hy hz.1
  · push Not at hne
    have := noetherianSpace_of_isProper X.hom
    have : NoetherianSpace E := i.isClosedEmbedding.isInducing.noetherianSpace
    have h1 : ((i ⁻¹ᵁ U : Set E)ᶜ).Finite := StatementNotions.GromovWitten.finite_of_isClosed
      (topologicalKrullDim_le_of_isClosedImmersion i hX) (i ⁻¹ᵁ U).2.isClosed_compl fun h => by
        obtain ⟨x, hx⟩ := ‹Nonempty (i ⁻¹ᵁ U)›
        exact h.ge (mem_univ x) hx
    refine Finite.subset (Finite.preimage' ((h1.image i).preimage injective_basePoint.injOn)
      fun p _ => h.finite_fibre p) fun y hy => ?_
    obtain ⟨e, he⟩ := hK y hy.1
    exact ⟨e, fun heU => hy.2 (mem_pointsIn_iff.2 (he ▸ heU)), he⟩

end IsPointSurface

section Values

variable [IsIntegral E]

variable (q i) in
/-- A rational function on a component of the curve has a meromorphic function for its *values* on a
part of the surface if near the generic point it is a regular function whose values are those of the
meromorphic one. -/
def HasValues (K : Opens N.carrier) [ConnectedSpace K] (z : E.functionField)
    (φ : FunctionField K) : Prop :=
  ∃ (U : X.left.Opens) (hU : i (genericPoint E) ∈ U) (s : Γ(X.left, U))
    (f : meromorphicFunctions K),
      i.stalkMap (genericPoint E) (X.left.presheaf.germ U _ hU s) = z ∧ toField f = φ ∧
        ∀ y : K, q y ∈ pointsIn U → (f : K → ℂ) y = evalOrZero s (q y)

omit [IsClosedImmersion i] in
/-- Two rational functions are given by regular functions on one open set. -/
theorem HasValues.exists_common {K : Opens N.carrier} [ConnectedSpace K] {z w : E.functionField}
    {φ ψ : FunctionField K} (h : HasValues q i K z φ) (h' : HasValues q i K w ψ) :
    ∃ (U : X.left.Opens) (hU : i (genericPoint E) ∈ U) (s t : Γ(X.left, U))
      (f g : meromorphicFunctions K),
      (i.stalkMap (genericPoint E) (X.left.presheaf.germ U _ hU s) = z ∧ toField f = φ ∧
        ∀ y : K, ∀ hy : q y ∈ pointsIn U, (f : K → ℂ) y = evalHom (q y) hy s) ∧
      (i.stalkMap (genericPoint E) (X.left.presheaf.germ U _ hU t) = w ∧ toField g = ψ ∧
        ∀ y : K, ∀ hy : q y ∈ pointsIn U, (g : K → ℂ) y = evalHom (q y) hy t) := by
  obtain ⟨U, hU, s, f, rfl, hf, hfs⟩ := h
  obtain ⟨V, hV, t, g, rfl, hg, hgt⟩ := h'
  refine ⟨U ⊓ V, ⟨hU, hV⟩, X.left.presheaf.map (homOfLE inf_le_left).op s,
    X.left.presheaf.map (homOfLE inf_le_right).op t, f, g, ⟨?_, hf, fun y hy => ?_⟩,
    ?_, hg, fun y hy => ?_⟩
  · exact congrArg (i.stalkMap _)
      (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE inf_le_left) _ ⟨hU, hV⟩ s)
  · have h1 := pointsIn_mono inf_le_left hy
    rw [evalHom_res, hfs y h1]
    exact StatementNotions.evalOrZero_of_mem _ h1
  · exact congrArg (i.stalkMap _)
      (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE inf_le_right) _ ⟨hU, hV⟩ t)
  · have h1 := pointsIn_mono inf_le_right hy
    rw [evalHom_res, hgt y h1]
    exact StatementNotions.evalOrZero_of_mem _ h1

variable (q i) in
/-- The rational functions with their values. -/
def valueGraph (K : Opens N.carrier) [ConnectedSpace K] :
    letI := functionFieldAlgebra (i ≫ X.hom)
    Subalgebra ℂ (E.functionField × FunctionField K) :=
  letI := functionFieldAlgebra (i ≫ X.hom)
  { carrier := {p | HasValues q i K p.1 p.2}
    mul_mem' := by
      intro a b ha hb
      obtain ⟨U, hU, s, t, f, g, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := ha.exists_common hb
      refine ⟨U, hU, s * t, f * g, ?_, ?_, fun y hy => ?_⟩
      · rw [map_mul, map_mul, h1, h4]
        rfl
      · rw [map_mul, h2, h5]
        rfl
      · exact (congrArg₂ (· * ·) (h3 y hy) (h6 y hy)).trans
          ((map_mul (evalHom (q y) hy) s t).symm.trans (StatementNotions.evalOrZero_of_mem _ hy).symm)
    add_mem' := by
      intro a b ha hb
      obtain ⟨U, hU, s, t, f, g, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := ha.exists_common hb
      refine ⟨U, hU, s + t, f + g, ?_, ?_, fun y hy => ?_⟩
      · rw [map_add, map_add, h1, h4]
        rfl
      · rw [map_add, h2, h5]
        rfl
      · exact (congrArg₂ (· + ·) (h3 y hy) (h6 y hy)).trans
          ((map_add (evalHom (q y) hy) s t).symm.trans (StatementNotions.evalOrZero_of_mem _ hy).symm)
    algebraMap_mem' := by
      intro c
      refine ⟨⊤, trivial, constHom ⊤ c, algebraMap ℂ _ c, ?_, toField.commutes c, fun y hy => ?_⟩
      · refine (Scheme.Hom.germ_stalkMap_apply i ⊤ _ trivial _).trans ?_
        refine congrArg (E.presheaf.germ ⊤ (genericPoint E) trivial) ?_
        change i.app ⊤ (constHom ⊤ c) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (i ≫ X.hom).appTop) c
        have h1 : X.hom.appLE ⊤ ⊤ (le_preimage_top ⊤) = X.hom.appTop := X.hom.app_eq_appLE.symm
        rw [constHom, h1, Scheme.Hom.comp_appTop]
        rfl
      · exact (DFunLike.congr_fun (evalHom_comp_constHom (q y) hy) c).symm.trans
          (StatementNotions.evalOrZero_of_mem _ hy).symm }

end Values

/-- A regular function that is not invertible at a point has the value zero there. -/
theorem evalHom_eq_zero_of_germ_mem {U : X.left.Opens} {s : Γ(X.left, U)} {p : analyticPoints X}
    (hp : p ∈ pointsIn U) {x : X.left} (hxp : x = basePoint p) (hx : x ∈ U)
    (hs : X.left.presheaf.germ U x hx s ∈ IsLocalRing.maximalIdeal (X.left.presheaf.stalk x)) :
    evalHom p hp s = 0 := by
  subst hxp
  by_contra hne
  obtain ⟨V, hV, hpV, hVU : V ≤ U⟩ := exists_isAffineOpen_mem_and_subset hx
  have h1 := (mem_pointsIn_basicOpen hV (X.left.presheaf.map (homOfLE hVU).op s) p
    (mem_pointsIn_iff.2 hpV)).2 (by rwa [evalHom_res])
  have h2 := (X.left.mem_basicOpen _ _ hpV).1 (mem_pointsIn_iff.1 h1)
  exact hs ((TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE hVU) _ hpV s) ▸ h2)

namespace IsPointSurface

variable (h : IsPointSurface N q) [IsIntegral E] [IsProper X.hom]
  (hX : ∀ x, HasAxesChart X.hom x) {K : Opens N.carrier} [ConnectedSpace K]
  (hK : ∀ y ∈ K, basePoint (q y) ∈ range i)

include h hX hK in
/-- Only zero is the function of the values of zero. -/
theorem eq_zero_of_hasValues {φ : FunctionField K} (hφ : HasValues q i K 0 φ) : φ = 0 := by
  obtain ⟨U, hU, s, f, hs, rfl, hf⟩ := hφ
  have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨genericPoint E, hU⟩⟩
  have h1 : i.app U s = 0 := E.germToFunctionField_injective (i ⁻¹ᵁ U)
    (((Scheme.Hom.germ_stalkMap_apply i U _ hU s).symm.trans hs).trans (map_zero _).symm)
  rw [← map_zero toField, toField_eq_iff]
  filter_upwards [((h.finite_notMem hX hK U).preimage
    Subtype.val_injective.injOn).compl_mem_codiscrete] with y hy
  have h2 : q y ∈ pointsIn U := by_contra fun h2 => hy ⟨y.2, h2⟩
  exact (hf y h2).trans (evalOrZero_eq_zero_of_app_eq_zero h1 h2 (hK y y.2))

omit [IsProper X.hom] in
include h in
/-- Every rational function has values. -/
theorem exists_hasValues (z : E.functionField) : ∃ φ, HasValues q i K z φ := by
  obtain ⟨b, rfl⟩ := i.stalkMap_surjective (genericPoint E) z
  obtain ⟨U, hU, s, rfl⟩ := X.left.presheaf.exists_germ_eq b
  obtain ⟨F, hF, hFs⟩ := h.exists_function s
  exact ⟨_, U, hU, s, restrictMeromorphic K ⟨F, hF⟩, rfl, rfl, fun y hy => (hFs y hy).2⟩

omit [IsClosedImmersion i] in
include h hK in
/-- A meromorphic function on the surface is the function of the values of a rational function. -/
theorem exists_rational (g : meromorphicFunctions N.carrier) : ∃ z : E.functionField,
    ∀ (K' : Opens N.carrier) [ConnectedSpace K'],
      HasValues q i K' z (toField (restrictMeromorphic K' g)) := by
  obtain ⟨F, hFg, hF, hFd⟩ := RiemannSurface.MeromorphicOn.exists_eventuallyEq g.2
  let A : Set N.carrier := N.branchSet ∪ {x | RiemannSurface.order (g : N.carrier → ℂ) x < 0}
  have hT : (q '' A).Finite := ((finite_range _).union g.2.finite_setOf_order_neg).image q
  obtain ⟨U, hU⟩ := exists_pointsIn_eq_compl hT
  have hA {x} (hx : q x ∈ pointsIn U) : x ∉ A := fun h' => hU.le hx ⟨x, h', rfl⟩
  obtain ⟨s, hs⟩ := h.exists_section (U := U) hF (fun x hx => hFd x (not_lt.1 fun h' =>
    hA hx (.inr h'))) fun x y hx hxy => by
      rcases h.apply_eq_iff.1 hxy with rfl | hn
      · rfl
      · exact (hA hx (.inl (mem_branchSet_of_mem_nodePairs hn).1)).elim
  obtain ⟨x⟩ : Nonempty K := inferInstance
  obtain ⟨y, -, hy⟩ := exists_mem_connectedComponent_notMem
    ((hT.preimage' fun p _ => h.finite_fibre p).preimage
      (Subtype.val_injective (p := (· ∈ K))).injOn) x
  obtain ⟨e, he⟩ := hK y y.2
  have heU : i e ∈ U := he ▸ mem_pointsIn_iff.1 (hU.ge hy)
  refine ⟨_, fun K' _ => ⟨U, (genericPoint_specializes e).mem_open (i ⁻¹ᵁ U).2 heU, s,
    restrictMeromorphic K' ⟨F, hF⟩, rfl, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 fun y =>
      (order_comp_val K' (F - g) y).trans ?_, fun y hy => hs y hy⟩⟩
  exact (RiemannSurface.order_congr hFg.sub_eq y).trans
    (meromorphicOrderAt_eq_top_iff.2 (.of_forall fun _ => rfl))

include h hX hK in
/-- **The rational functions on a component** of the curve are the meromorphic functions on the
component of the surface over it. -/
theorem exists_algEquiv [CompactSpace K] :
    letI := functionFieldAlgebra (i ≫ X.hom)
    ∃ e : E.functionField ≃ₐ[ℂ] FunctionField K, ∀ z φ, HasValues q i K z φ → e z = φ := by
  let _ := functionFieldAlgebra (i ≫ X.hom)
  let G := valueGraph q i K
  let p₁ : G →ₐ[ℂ] E.functionField := (AlgHom.fst ℂ E.functionField (FunctionField K)).comp G.val
  let p₂ : G →ₐ[ℂ] FunctionField K := (AlgHom.snd ℂ E.functionField (FunctionField K)).comp G.val
  have h₁ : Bijective p₁ := by
    refine ⟨(injective_iff_map_eq_zero p₁).2 fun ⟨⟨z, φ⟩, hz⟩ h0 => ?_, fun z => ?_⟩
    · obtain rfl : z = 0 := h0
      obtain rfl := h.eq_zero_of_hasValues hX hK hz
      rfl
    · obtain ⟨φ, hφ⟩ := h.exists_hasValues (i := i) (K := K) z
      exact ⟨⟨(z, φ), hφ⟩, rfl⟩
  let ρ : E.functionField →ₐ[ℂ] FunctionField K :=
    p₂.comp (AlgEquiv.ofBijective p₁ h₁).symm.toAlgHom
  have hρ (z φ) (hz : HasValues q i K z φ) : ρ z = φ :=
    congrArg p₂ ((AlgEquiv.ofBijective p₁ h₁).symm_apply_apply ⟨(z, φ), hz⟩)
  refine ⟨AlgEquiv.ofBijective ρ ⟨ρ.toRingHom.injective, fun φ => ?_⟩, hρ⟩
  obtain ⟨f, rfl⟩ := toField_surjective φ
  obtain ⟨g, rfl, -⟩ := exists_restrictMeromorphic_eq
    (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace K))).isClosed f
  obtain ⟨z, hz⟩ := h.exists_rational hK g
  exact ⟨z, hρ z _ (hz K)⟩

include h hX hK in
/-- **The places of a component** are the points of the surface over it, and its function field has
the genus of the surface. -/
theorem exists_bijective_place [CompactSpace K] (hi : range i ∈ irreducibleComponents X.left) :
    letI := functionFieldAlgebra (i ≫ X.hom)
    ∃ v : K → Place ℂ E.functionField, Bijective v ∧
      (∀ y x, v y ∈ placesAt (i ≫ X.hom) x ↔ i x = basePoint (q y)) ∧
      CurveField.genus ℂ E.functionField = Surface.genus K := by
  let _ := functionFieldAlgebra (i ≫ X.hom)
  have hE := isNodalCurve_component i hX hi
  have := hE.isCurveField
  obtain ⟨e, he⟩ := h.exists_algEquiv hX hK
  have key (y : K) (x : E) (hx : i x = basePoint (q y)) :
      (toSurface e y).place ∈ placesAt (i ≫ X.hom) x := fun a => by
    obtain ⟨b, rfl⟩ := i.stalkMap_surjective x a
    obtain ⟨U, hU, s, rfl⟩ := X.left.presheaf.exists_germ_eq b
    obtain ⟨F, hF, hFs⟩ := h.exists_function s
    have hy : q y ∈ pointsIn U := mem_pointsIn_iff.2 (hx ▸ hU)
    have h1 : e (algebraMap _ E.functionField (i.stalkMap x (X.left.presheaf.germ U _ hU s))) =
        toField (restrictMeromorphic K ⟨F, hF⟩) := by
      refine he _ _ ⟨U, (genericPoint_specializes x).mem_open (i ⁻¹ᵁ U).2 hU, s, _, ?_, rfl,
        fun y hy => (hFs y hy).2⟩
      refine Eq.trans ?_ (i.stalkSpecializes_stalkMap_apply (genericPoint E) x
        (genericPoint_specializes x) (X.left.presheaf.germ U _ hU s))
      exact congrArg (i.stalkMap _)
        (TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hU _ s).symm
    have h2 : (e (algebraMap _ E.functionField
        (i.stalkMap x (X.left.presheaf.germ U _ hU s)))).order y = RiemannSurface.order F y := by
      rw [h1, FunctionField.order_toField]
      exact order_comp_val K F y
    refine ⟨(mem_ring_toSurface_iff e).2 (h2 ▸ hF.order_nonneg (hFs y hy).1), fun ha => ?_⟩
    have h3 : 0 < RiemannSurface.order F y := (hF.order_pos_iff (hFs y hy).1).2
      ((hFs y hy).2.trans ((StatementNotions.evalOrZero_of_mem s hy).trans
        (evalHom_eq_zero_of_germ_mem hy hx hU fun hu => ha (hu.map (i.stalkMap x).hom))))
    rw [ValuationSubring.mem_nonunits_iff_or, or_iff_not_imp_left]
    intro h0 h4
    have h5 := FunctionField.order_mul (e _) (e _) y ▸ (congrArg (FunctionField.order · y)
      ((map_mul e _ _).symm.trans ((congrArg e (mul_inv_cancel₀ h0)).trans (map_one e))))
    exact (add_pos_of_pos_of_nonneg (h2 ▸ h3) ((mem_ring_toSurface_iff e).1 h4)).ne'
      (h5.trans (FunctionField.valuation y).map_one)
  refine ⟨fun y => (toSurface e y).place, ⟨toSurface_injective e, toSurface_surjective e⟩,
    fun y x => ⟨fun hx => ?_, key y x⟩, genus_eq_surfaceGenus e⟩
  obtain ⟨x', hx'⟩ := hK y y.2
  exact ((hE.existsUnique_mem_placesAt _).unique hx (key y x' hx')) ▸ hx'

end IsPointSurface

end GromovWitten
