/-
The surfaces of the fibres of a family of stable maps have common coordinates.
-/
import Canon.Lemmas.AlgebraicGeometry.EtaleDiagonal
import Canon.Lemmas.GromovWitten.BehrendFantechi.FamilyNodeCharts
import Canon.Lemmas.GromovWitten.BehrendFantechi.FamilyPoints
import Canon.Lemmas.GromovWitten.BehrendFantechi.FibreCharts
import Canon.Lemmas.GromovWitten.BehrendFantechi.SmoothPoints
import Canon.Lemmas.GromovWitten.PointSurface.StableMaps
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.FibreCharts

/-!
# The surfaces of the fibres of a family of stable maps

The complex points of a fibre of a family of stable maps are a nodal Riemann surface in the space of
the complex points of the total space.  The regular functions on the total space are holomorphic on
these surfaces, and near every point some of them are coordinates for all the surfaces.

## Main definitions

* `GromovWitten.IsFibreSurface`: a nodal surface is the fibre of a family over a parameter.

## Main results

* `GromovWitten.IsPointSurface.isFibreSurface`: the surface of the points of a fibre.
* `GromovWitten.isFibreSurface_of_isPointMap`: the domain of the stable map of a fibre.
* `GromovWitten.hasFibreChart_or_hasNodeChart`: the common coordinates.
-/

open CategoryTheory AlgebraicGeometry Limits Filter Function Set StableMappingClass.Moduli Topology
open AlgebraicGeometry.Scheme.Modules (baseToSections)
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open FurtherTheory.AnalyticPoints FurtherNotions.StableMap
open StatementNotions (evalOrZero_of_mem)
open StatementNotions.GromovWitten (IsStableMap IsStableFamily)
open StatementNotions.SchemePoints
open scoped Manifold

noncomputable section

namespace GromovWitten

attribute [local instance] Algebra.pointTopology

variable {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}} {π : C ⟶ Spec (CommRingCat.of A)}
  {p : A →ₐ[ℂ] ℂ} {n : ℕ} {N : NodalCurve n}

/-- A nodal Riemann surface, mapped to the complex points of the total space of a family, is the
*surface of the fibre* over the parameter `p`: the map is onto the fibre, identifies exactly the two
branches of each node, and regular functions of the total space are holomorphic on the surface. -/
structure IsFibreSurface (π : C ⟶ Spec (CommRingCat.of A)) (p : A →ₐ[ℂ] ℂ)
    (i : N.carrier → analyticPoints (totalSpace π)) : Prop where
  continuous : Continuous i
  apply_eq_iff {x y : N.carrier} : i x = i y ↔ x = y ∨ s(x, y) ∈ N.nodePairs
  range_eq : range i = familyParameter π ⁻¹' {p}
  mdifferentiableAt {U : C.Opens} (s : Γ(C, U)) {x : N.carrier}
    (hx : i x ∈ pointsIn (X := totalSpace π) U) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => evalOrZero (X := C) s (i y)) x

/-- **The complex points of a fibre** are its surface. -/
theorem IsPointSurface.isFibreSurface {F : Scheme.{0}} {i : F ⟶ C} {r : F ⟶ Spec (.of ℂ)}
    [IsProper r] (hF : ∀ x, HasAxesChart r x)
    (h : IsPullback i r π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))))
    {q : N.carrier → analyticPoints (Over.mk r)} (hq : IsPointSurface N q) :
    IsFibreSurface π p fun x => map (fibreInclusion h) (q x) := by
  have : IsProper (Over.mk r).hom := ‹IsProper r›
  have hc : Continuous q := hq.continuous hF
  refine ⟨(continuous_map _).comp hc, (isClosedEmbedding_fibre h).injective.eq_iff.trans
    hq.apply_eq_iff, (hq.surjective.range_comp _).trans (range_fibre h), fun {U} s x hx => ?_⟩
  obtain ⟨G, -, hG⟩ := hq.exists_function ((fibreInclusion h).left.app U s)
  have hx' := map_mem_pointsIn.1 hx
  refine (hG x hx').1.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((isOpen_pointsIn _).mem_nhds hx')] with y hy
  exact (evalOrZero_map (fibreInclusion h) s hy).trans (hG y hy).2.symm

/-- The fibre of a family of stable maps over a parameter. -/
theorem isPullback_fibre {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ} (h : IsStableFamily π f g d)
    (p : A →ₐ[ℂ] ℂ) : IsPullback (pullback.fst π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))))
      ((pullback.fst π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))) ≫ f) ≫ (projectiveLine ℂ).hom) π
      (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))) := by
  convert IsPullback.of_hasPullback π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ)))
  rw [Category.assoc, h.comp_hom, pullback.condition_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, p.comp_algebraMap]
  exact (congrArg (pullback.snd π _ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)

variable (π) in
/-- The constants are functions of the parameters. -/
theorem constHom_eq_comp (U : C.Opens) :
    constHom (X := totalSpace π) U = (baseToSections π U).hom.comp (algebraMap ℂ A) := by
  have h : (totalSpace π).hom.appLE ⊤ U (le_preimage_top (X := totalSpace π) U) =
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).appTop ≫ π.appLE ⊤ U le_top :=
    Scheme.Hom.comp_appLE π _ ⊤ U _
  have h' := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ A))
  rw [constHom, h, ← Category.assoc, ← h']
  rfl

/-- A chart of an open part of a space is a chart of the space. -/
theorem exists_openPartialHomeomorph_of_isOpen {E Z Z' : Type*} [TopologicalSpace E]
    [TopologicalSpace Z] [TopologicalSpace Z'] {O : Set E} (hO : IsOpen O) (e₀ : O ≃ₜ Z')
    (e : OpenPartialHomeomorph Z' Z) {x : O} (hx : e₀ x ∈ e.source) :
    ∃ e' : OpenPartialHomeomorph E Z, x.1 ∈ e'.source ∧
      ∀ y ∈ e'.source, ∃ hy : y ∈ O, e₀ ⟨y, hy⟩ ∈ e.source ∧ e' y = e (e₀ ⟨y, hy⟩) := by
  have : Nonempty O := ⟨x⟩
  let v := hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have hv (y : O) : v.symm y = y := hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _
  refine ⟨v.symm.trans (e₀.toOpenPartialHomeomorph.trans e), ?_, fun y hy => ?_⟩
  · simpa [v, hv] using hx
  · obtain ⟨h1, -, h2⟩ := hy
    obtain ⟨y, rfl⟩ : y ∈ range (Subtype.val : O → E) := by simpa [v] using h1
    exact ⟨y.2, by simpa [hv] using h2, by simp [hv]⟩

/-- Every point of the total space has an affine neighbourhood, the points of which are the
characters of an algebra of regular functions. -/
theorem exists_affineNeighbourhood (x : analyticPoints (totalSpace π)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra ℂ R) (_ : IsScalarTower ℂ A R)
      (k : Spec (CommRingCat.of R) ⟶ C) (_ : IsOpenImmersion k)
      (O : Set (analyticPoints (totalSpace π))) (e : O ≃ₜ (R →ₐ[ℂ] ℂ)),
      k ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A R)) ∧ IsOpen O ∧ x ∈ O ∧
      (∀ y : O, (e y).comp (IsScalarTower.toAlgHom ℂ A R) = familyParameter π y.1) ∧
      ∃ U : C.Opens, O ⊆ pointsIn (X := totalSpace π) U ∧
        ∀ s : R, ∃ s' : Γ(C, U), ∀ y : O, e y s = evalOrZero (X := C) s' y.1 := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := C) (x := basePoint x) (U := ⊤)
    trivial
  refine ⟨Γ(C, U), inferInstance, (baseToSections π U).hom.toAlgebra,
    (constHom (X := totalSpace π) U).toAlgebra,
    @IsScalarTower.of_algebraMap_eq' _ _ _ _ _ _ _ (_) (_) (constHom_eq_comp π U),
    hU.fromSpec, inferInstance, pointsIn (X := totalSpace π) U,
    @openHomeomorph (totalSpace π) U (constHom (X := totalSpace π) U).toAlgebra hU rfl,
    hU.fromSpec_comp_eq, isOpen_pointsIn _, mem_pointsIn_iff.2 hxU, fun y => ?_, U, Subset.rfl,
    fun s => ⟨s, fun y => (evalOrZero_of_mem (X := totalSpace π) s y.2).symm⟩⟩
  exact AlgHom.ext fun a => evalHom_appLE π y.2 a

/-- A function on the total space that on each fibre is a holomorphic function of two regular
functions is holomorphic on the surface of a fibre. -/
theorem IsFibreSurface.mdifferentiableOn {i : N.carrier → analyticPoints (totalSpace π)}
    (hi : IsFibreSurface π p i) {U : C.Opens} (s w : Γ(C, U))
    {O : Set (analyticPoints (totalSpace π))} (hO : IsOpen O)
    (hOU : O ⊆ pointsIn (X := totalSpace π) U) {u : analyticPoints (totalSpace π) → ℂ}
    (h : ∀ y ∈ O, ∃ G : ℂ × ℂ → ℂ,
      DifferentiableAt ℂ G (evalOrZero (X := C) s y, evalOrZero (X := C) w y) ∧
      ∀ y' ∈ O, familyParameter π y' = familyParameter π y →
        u y' = G (evalOrZero (X := C) s y', evalOrZero (X := C) w y')) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => u (i y)) (i ⁻¹' O) := fun x hx => by
  obtain ⟨G, hG, hu⟩ := h _ hx
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  have h1 := (hi.mdifferentiableAt s (hOU hx)).prodMk_space (hi.mdifferentiableAt w (hOU hx))
  refine (hG.mdifferentiableAt.comp x h1).congr_of_eventuallyEq ?_
  have hp (y) : familyParameter π (i y) = p := hi.range_eq.subset (mem_range_self y)
  filter_upwards [hi.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hx)] with y hy
  exact hu _ hy ((hp y).trans (hp x).symm)

section Charts

variable {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ} (h : IsStableFamily π f g d) {α : Type*}
  {l : Filter α} {b : α → A →ₐ[ℂ] ℂ} {m : ℕ} {N' : α → NodalCurve m}
  {i : N.carrier → analyticPoints (totalSpace π)}
  {j : ∀ a, (N' a).carrier → analyticPoints (totalSpace π)}

include h

/-- The functions on an affine open part are flat and of finite presentation over the base. -/
theorem flat_and_finitePresentation {R : Type} [CommRing R] [Algebra A R]
    (k : Spec (CommRingCat.of R) ⟶ C) [IsOpenImmersion k]
    (hk : k ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A R))) :
    Module.Flat A R ∧ Algebra.FinitePresentation A R := by
  have := h.finiteType
  have := h.isProper
  have := h.flat
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A R))) :=
    hk ▸ inferInstance
  have h2 : Flat (Spec.map (CommRingCat.ofHom (algebraMap A R))) := hk ▸ inferInstance
  exact ⟨RingHom.flat_algebraMap_iff.1 ((HasRingHomProperty.Spec_iff (P := @Flat)).1 h2),
    Algebra.FinitePresentation.of_finiteType.1 (RingHom.finiteType_algebraMap.1
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1))⟩

/-- A point of an affine open part of the total space has a coordinate of the fibre or node
coordinates that are holomorphic on the surfaces of the fibres. -/
theorem exists_isFibreCoordinate_or_hasNodeChart (hi : IsFibreSurface π p i)
    (hj : ∀ a, IsFibreSurface π (b a) (j a)) {R : Type} [CommRing R] [Algebra A R] [Algebra ℂ R]
    [IsScalarTower ℂ A R] (k : Spec (CommRingCat.of R) ⟶ C) [IsOpenImmersion k]
    (hk : k ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    {O : Set (analyticPoints (totalSpace π))} (hO : IsOpen O) (e₀ : O ≃ₜ (R →ₐ[ℂ] ℂ))
    (hp₀ : ∀ y : O, (e₀ y).comp (IsScalarTower.toAlgHom ℂ A R) = familyParameter π y.1)
    {U : C.Opens} (hOU : O ⊆ pointsIn (X := totalSpace π) U)
    (hU : ∀ s : R, ∃ s' : Γ(C, U), ∀ y : O, e₀ y s = evalOrZero (X := C) s' y.1) (x : O) :
    (∃ s, IsFibreCoordinate A (e₀ x) s) ∨ HasNodeChart l i j (familyParameter π) x.1 := by
  have := h.finiteType
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨_, _⟩ := flat_and_finitePresentation h k hk
  have hfib := isPullback_fibre h (familyParameter π x)
  have hst := h.isStableMap (familyParameter π x)
  rw [← hp₀] at hfib hst
  refine (exists_frame (A := A) (e₀ x) hst hfib k hk).imp_right ?_
  rintro ⟨s, w, hs⟩
  obtain ⟨t, e, ht, hxe, hx0, he⟩ := hs.exists_nodeChart
  obtain ⟨e', hx', he'⟩ := exists_openPartialHomeomorph_of_isOpen hO e₀ e hxe
  obtain ⟨s', hs'⟩ := hU s
  obtain ⟨w', hw'⟩ := hU w
  have key {m : ℕ} {N : NodalCurve m} {p} {i : N.carrier → analyticPoints (totalSpace π)}
      (hi : IsFibreSurface π p i) (β : Bool) :
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (e' (i y)).1.1 β) (i ⁻¹' e'.source) := by
    refine hi.mdifferentiableOn s' w' (u := fun y => (e' y).1.1 β) e'.open_source
      (fun y hy => hOU (he' y hy).1) fun y hy => ?_
    obtain ⟨h1, h2, h3⟩ := he' y hy
    obtain ⟨G, hG, hGe⟩ := (he _ h2).2 β
    refine ⟨G, by rwa [hs', hw'] at hG, fun y' hy' hyy' => ?_⟩
    obtain ⟨h1', h2', h3'⟩ := he' y' hy'
    rw [h3', hGe _ h2' (by rw [hp₀, hp₀, hyy']), hs', hw']
  refine ⟨t, e', hp₀ x ▸ ht, hx', ?_, fun y hy => ?_, fun β => ⟨key hi β, .of_forall fun a =>
    key (hj a) β⟩⟩
  · rw [(he' x hx').2.2]
    exact hx0
  · obtain ⟨h1, h2, h3⟩ := he' y hy
    rw [h3, (he _ h2).1, hp₀]

/-- **The total space of a family of stable maps has coordinates** near every point that are
holomorphic on the surfaces of the fibres. -/
theorem hasFibreChart_or_hasNodeChart (hi : IsFibreSurface π p i)
    (hj : ∀ a, IsFibreSurface π (b a) (j a)) (x : analyticPoints (totalSpace π)) :
    HasFibreChart l i j (familyParameter π) x ∨ HasNodeChart l i j (familyParameter π) x := by
  obtain ⟨R, _, _, _, _, k, _, O, e₀, hk, hO, hx, hp₀, U, hOU, hU⟩ := exists_affineNeighbourhood x
  obtain ⟨_, _⟩ := flat_and_finitePresentation h k hk
  refine (exists_isFibreCoordinate_or_hasNodeChart h hi hj k hk hO e₀ hp₀ hOU hU
    ⟨x, hx⟩).imp_left ?_
  rintro ⟨s, hs⟩
  obtain ⟨e, hxe, he, -⟩ := hs.exists_openPartialHomeomorph
  obtain ⟨e', hx', he'⟩ := exists_openPartialHomeomorph_of_isOpen hO e₀ e hxe
  obtain ⟨s', hs'⟩ := hU s
  have he'₁ (y) (hy : y ∈ e'.source) : e' y = (evalOrZero (X := C) s' y, familyParameter π y) := by
    obtain ⟨h1, h2, h3⟩ := he' y hy
    rw [h3, he _ h2, hs', hp₀]
  have key {m : ℕ} {N : NodalCurve m} {p} {i : N.carrier → analyticPoints (totalSpace π)}
      (hi : IsFibreSurface π p i) :
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (e' (i y)).1) (i ⁻¹' e'.source) :=
    hi.mdifferentiableOn s' s' (u := fun y => (e' y).1) e'.open_source
      (fun y hy => hOU (he' y hy).1) fun y _ =>
        ⟨Prod.fst, differentiableAt_fst, fun y' hy' _ => congrArg Prod.fst (he'₁ y' hy')⟩
  exact ⟨e', hx', fun y hy => congrArg Prod.snd (he'₁ y hy), key hi, .of_forall fun a => key (hj a)⟩

end Charts

/-- The map of the total space of a family of stable maps to the projective line. -/
def lineProjection {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ} (h : IsStableFamily π f g d) :
    totalSpace π ⟶ projectiveLine ℂ :=
  Over.homMk f h.comp_hom

section PointMap

open FixedMaps.StableMap

variable {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ} (h : IsStableFamily π f g d)
  {F : FixedMaps.StableMap g 0 d} {q : F.curve.carrier → analyticPoints
    (Over.mk ((pullback.fst π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))) ≫ f) ≫
      (projectiveLine ℂ).hom))}
  (hq : IsPointMap (lineHom (Over.mk
    (pullback.fst π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))) ≫ f))) F q)

include hq

/-- The domain of the stable map of a fibre is the surface of the fibre. -/
theorem isFibreSurface_of_isPointMap :
    IsFibreSurface π p fun x => map (fibreInclusion (isPullback_fibre h p)) (q x) :=
  have : IsProper ((pullback.fst π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))) ≫ f) ≫
      (projectiveLine ℂ).hom) := (h.isStableMap p).isProper
  hq.isPointSurface.isFibreSurface (h.isStableMap p).exists_etale (isPullback_fibre h p)

/-- The stable map of a fibre is the restriction of the map of the total space. -/
theorem map_lineProjection (x : F.curve.carrier) :
    map (lineProjection h) (map (fibreInclusion (isPullback_fibre h p)) (q x)) =
      StatementNotions.lineSphere (F.toFun x) :=
  (toHom_injective (Category.assoc _ _ _)).trans (hq.map_apply x)

end PointMap

end GromovWitten
