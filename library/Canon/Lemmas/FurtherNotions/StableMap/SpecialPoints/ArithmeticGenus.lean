import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Centres
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.GluedPlaces
import Mathlib.Tactic.ENatToNat

/-!
# The arithmetic genus of a nodal curve

On an integral curve the first cohomology of the structure sheaf is the quotient of the families of
rational functions at the closed points, almost all of them regular, by the regular and the constant
families. So the arithmetic genus of an integral curve with only nodes is the genus of its function
field plus the number of nodes.

## Main definitions

* `FurtherNotions.StableMap.regularAt`: the rational functions that are regular at a point.
* `FurtherNotions.StableMap.polarParts`: the principal parts of a family of rational functions.

## Main results

* `FurtherNotions.StableMap.exists_cohomologyClass`: first cohomology by families of functions.
* `FurtherNotions.StableMap.IsNodalCurve.finrank_cohomology`: the arithmetic genus.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet Module RestrictedProduct
open ClassicalLanglands.CurveBridge
open Scheme.Modules (structureModule sectionsFunctor cohomologyModule)

noncomputable section

namespace FurtherNotions.StableMap

universe w w' u

section Families

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))

/-- The rational functions that are regular at a point. -/
def regularAt (x : X) : letI := functionFieldAlgebra f; Submodule k X.functionField :=
  letI := functionFieldAlgebra f
  { toAddSubmonoid :=
      (algebraMap (X.presheaf.stalk x) X.functionField).range.toAddSubgroup.toAddSubmonoid
    smul_mem' c z hz := by
      rw [Algebra.smul_def]
      exact (algebraMap (X.presheaf.stalk x) X.functionField).range.mul_mem
        ⟨_, algebraMap_germ_constants f x c⟩ hz }

variable (X) in
/-- The rational functions as vectors of the generic fibre of the structure sheaf. -/
def functionVector : X.functionField →ₗ[X.functionField] GenericFibre (structureModule X) :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  LinearMap.toSpanSingleton _ _ ((isFrame_one (X := X)).fibreBasis 0)

/-- A function lies in the stalk at a point if and only if it is regular there. -/
theorem functionVector_mem_stalkSubgroup_iff {x : X} {z : X.functionField} :
    functionVector X z ∈ stalkSubgroup (structureModule X) x ↔ z ∈ regularAt f x := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  rw [isFrame_one.mem_stalkSubgroup_iff trivial]
  have h : isFrame_one.fibreBasis.repr (functionVector X z) 0 = z := by
    rw [functionVector, LinearMap.toSpanSingleton_apply, map_smul, Basis.repr_self]
    simp
  exact ⟨fun H ↦ h ▸ H 0, fun H i ↦ by rw [Subsingleton.elim i 0, h]; exact H⟩

/-- Every vector of the generic fibre is a rational function. -/
theorem surjective_functionVector : Function.Surjective (functionVector X) := fun v ↦ by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  refine ⟨isFrame_one.fibreBasis.repr v 0, ?_⟩
  have h := isFrame_one.fibreBasis.sum_repr v
  rwa [Fin.sum_univ_one] at h

variable [NoetherianSpace X] (hcl : ∀ x : X, x = genericPoint X ∨ IsClosed {x})

omit [NoetherianSpace X] in
/-- The members of a family lie in almost all stalks. -/
theorem finite_setOf_functionVector (a : letI := functionFieldAlgebra f
      Πʳ x : closedPoints X, [X.functionField, regularAt f x.1]) :
    {x : closedPoints X |
      functionVector X (a.1 x) ∉ stalkSubgroup (structureModule X) x.1}.Finite :=
  Set.Finite.subset a.2 fun _ hx h ↦ hx ((functionVector_mem_stalkSubgroup_iff f).2 h)

/-- The principal parts of a family of rational functions. -/
def polarParts : letI := functionFieldAlgebra f
    (Πʳ x : closedPoints X, [X.functionField, regularAt f x.1]) →ₗ[k]
      (sectionsFunctor f).obj (partFamily (structureModule X)).sheaf :=
  letI := functionFieldAlgebra f
  { toFun a := show Γ((partFamily (structureModule X)).sheaf, ⊤) from
      closedPart (structureModule X) (fun x ↦ functionVector X (a.1 x))
        (finite_setOf_functionVector f a)
    map_add' a b := partFamily_ext _ hcl fun x ↦ by
      refine (closedPart_apply _ x).trans (Eq.trans ?_ (congrArg₂ (· + ·)
        (closedPart_apply _ (hb := finite_setOf_functionVector f a) x)
        (closedPart_apply _ (hb := finite_setOf_functionVector f b) x)).symm)
      exact congrArg (toPart _ x.1) (map_add (functionVector X) (a.1 x) (b.1 x))
    map_smul' c a := by
      refine Eq.trans ?_ (sectionsFunctor_smul_eq f _ c
        (show Γ((partFamily (structureModule X)).sheaf, ⊤) from
          closedPart _ _ (finite_setOf_functionVector f a))).symm
      refine partFamily_ext _ hcl fun x ↦ ?_
      refine (closedPart_apply _ x).trans (Eq.trans ?_ (congrArg
        (X.presheaf.germ ⊤ x.1 trivial (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) c) • ·)
        (closedPart_apply _ (hb := finite_setOf_functionVector f a) x)).symm)
      have h := ((functionVector X).congr_arg (Algebra.smul_def c (a.1 x))).trans
        (map_smul (functionVector X) (algebraMap k X.functionField c) (a.1 x))
      exact (congrArg (toPart _ x.1) h).trans (congrArg
        (fun t : X.functionField ↦ toPart _ x.1 (t • functionVector X (a.1 x)))
        (algebraMap_germ_constants f x.1 c).symm) }

/-- The principal part of a family at a closed point. -/
theorem polarParts_apply (x : closedPoints X) : letI := functionFieldAlgebra f
    ∀ a : Πʳ x : closedPoints X, [X.functionField, regularAt f x.1],
      (show (partFamily (structureModule X)).sections ⊤ from polarParts f hcl a).1 ⟨x.1, trivial⟩ =
        toPart (structureModule X) x.1 (functionVector X (a.1 x)) := by
  intro a
  exact closedPart_apply _ (hb := finite_setOf_functionVector f a) x

/-- Every family of principal parts comes from rational functions. -/
theorem surjective_polarParts : Function.Surjective (polarParts f hcl) := fun p ↦ by
  let _ := functionFieldAlgebra f
  let p' : (partFamily (structureModule X)).sections ⊤ := p
  choose v hv using fun x : closedPoints X ↦
    Submodule.mkQ_surjective (stalkSubmodule (structureModule X) x.1) (p'.1 ⟨x.1, trivial⟩)
  choose a ha using fun x ↦ surjective_functionVector (X := X) (v x)
  have hmem : {x | a x ∉ regularAt f x.1}.Finite := by
    refine (p'.2.preimage (f := fun x : closedPoints X ↦ (⟨x.1, trivial⟩ : (⊤ : X.Opens)))
      fun x _ y _ h ↦ Subtype.ext (congrArg (fun z : (⊤ : X.Opens) ↦ z.1) h)).subset
      fun x hx h0 ↦ hx ?_
    rw [← functionVector_mem_stalkSubgroup_iff, ha]
    exact (Submodule.Quotient.mk_eq_zero _).1 ((hv x).trans h0)
  refine ⟨⟨a, hmem⟩, partFamily_ext _ hcl fun x ↦ (polarParts_apply f hcl x ⟨a, hmem⟩).trans ?_⟩
  exact (congrArg (toPart _ x.1) (ha x)).trans (hv x)

variable (hcof : ∀ U : X.Opens, (U : Set X).Nonempty → (Set.univ \ (U : Set X)).Finite)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

include hcl hcof in
/-- **The first cohomology of the structure sheaf** is the quotient of the families of rational
functions by those that differ from a constant family by a regular one. -/
theorem exists_cohomologyClass : letI := functionFieldAlgebra f
    ∃ α : (Πʳ x : closedPoints X, [X.functionField, regularAt f x.1]) →ₗ[k]
      cohomologyModule f (structureModule X) 1, Function.Surjective α ∧
        ∀ a, α a = 0 ↔ ∃ w, ∀ x, a x - w ∈ regularAt f x.1 := by
  let _ := functionFieldAlgebra f
  have := Scheme.Modules.sectionsFunctor_additive f
  have := Scheme.Modules.sectionsFunctor_preservesFiniteLimits f
  have hO : HasFrames (structureModule X) := fun x ↦ ⟨⊤, trivial, 1, _, isFrame_one⟩
  have hS := shortExact_resolution hcof hO hcl
  have hepi := Functor.epi_twoTermConnecting (Scheme.Modules.isAcyclicClass_isFlasque f) hS
    (isFlasque_constantFamily _) (isFlasque_partFamily _)
  have hex := Functor.exact_twoTermConnecting (Scheme.Modules.isAcyclicClass_isFlasque f) hS
    (isFlasque_constantFamily _) (isFlasque_partFamily _)
  refine ⟨(Functor.twoTermConnecting (F := sectionsFunctor f) hS).hom ∘ₗ polarParts f hcl,
    ((ModuleCat.epi_iff_surjective _).1 hepi).comp (surjective_polarParts f hcl), fun a ↦ ?_⟩
  have hker := (congrArg (polarParts f hcl a ∈ ·) hex.moduleCat_range_eq_ker).symm.to_iff
  refine Iff.trans hker ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    let b' : (constantFamily (structureModule X)).sections ⊤ := b
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    obtain ⟨v, hv⟩ := exists_eq_of_mem_constantFamily (structureModule X) b'
    obtain ⟨w, rfl⟩ := surjective_functionVector v
    refine ⟨w, fun x ↦ (functionVector_mem_stalkSubgroup_iff f).1 ?_⟩
    have h : (show (partFamily (structureModule X)).sections ⊤ from
        (toParts _ hcof).app ⊤ b').1 ⟨x.1, trivial⟩ = _ :=
      congrArg (fun q : (partFamily (structureModule X)).sections ⊤ ↦ q.1 ⟨x.1, trivial⟩) hb
    have h' := (Submodule.Quotient.eq (stalkSubmodule _ x.1)).1
      (h.trans (polarParts_apply f hcl x a)).symm
    rw [map_sub, ← hv ⟨x.1, trivial⟩]
    exact h'
  · rintro ⟨w, hw⟩
    refine ⟨(⟨fun _ ↦ functionVector X w, fun _ _ ↦ rfl⟩ :
      (constantFamily (structureModule X)).sections ⊤), partFamily_ext _ hcl fun x ↦
        Eq.trans ?_ (polarParts_apply f hcl x a).symm⟩
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    have h := (functionVector_mem_stalkSubgroup_iff f).2 (hw x)
    rw [map_sub] at h
    exact h

end Families

/-- The functions that vanish at a place. -/
theorem mem_nonunits_iff_mem_ordGE {k K : Type*} [Field k] [Field K] [Algebra k K]
    (v : Place k K) {z : K} : z ∈ v.ring.nonunits ↔ z ∈ CurveField.ordGE v 1 := by
  rw [ValuationSubring.mem_nonunits_iff_or, CurveField.mem_ordGE]
  refine or_congr_right' fun hz ↦ ?_
  rw [CurveField.mem_ring_iff v (inv_ne_zero hz), CurveField.ord_inv]
  omega

variable {X : Scheme.{0}} [IsIntegral X] {f : X ⟶ Spec (.of ℂ)}

/-- A non-empty open subset of a nodal curve misses only finitely many points. -/
theorem IsNodalCurve.finite_compl (h : IsNodalCurve f) [NoetherianSpace X] (U : X.Opens)
    (hU : (U : Set X).Nonempty) : (Set.univ \ (U : Set X)).Finite := by
  obtain ⟨S, hS, hcl, hirr, hSU⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (Set.compl_eq_univ_sdiff (U : Set X) ▸ U.isOpen.isClosed_compl)
  rw [hSU]
  refine hS.sUnion fun Z hZ ↦ ?_
  obtain ⟨η, hη⟩ := QuasiSober.sober (hirr Z hZ) (hcl Z hZ)
  have hne : η ≠ genericPoint X := fun he ↦ by
    have : η ∈ Set.univ \ (U : Set X) := hSU ▸ Set.mem_sUnion_of_mem hη.mem hZ
    exact this.2 (he ▸ ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using hU))
  rw [← hη.def, ((h.isClosed_singleton_iff η).2 hne).closure_eq]
  exact Set.finite_singleton η

/-- **The arithmetic genus of an integral nodal curve** is the genus of its function field plus the
number of its nodes. -/
theorem IsNodalCurve.finrank_cohomology (h : IsNodalCurve f) [HasDerivedCategory.{1} X.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)] :
    letI := functionFieldAlgebra f
    Module.finrank ℂ (Scheme.Modules.cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1) =
      CurveField.genus ℂ X.functionField + (nodes f).ncard := by
  let _ := functionFieldAlgebra f
  have := h.isCurveField
  have := h.isProper
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  choose c hc huniq using fun v ↦ h.existsUnique_mem_placesAt v
  have hcl (v : Place ℂ X.functionField) : IsClosed {c v} := h.isClosed_singleton_of_mem v (hc v)
  let c' (v : Place ℂ X.functionField) : closedPoints X := ⟨c v, hcl v⟩
  have hmem (v : Place ℂ X.functionField) (x : closedPoints X) : c' v = x ↔ v ∈ placesAt f x.1 := by
    refine ⟨?_, fun hv ↦ Subtype.ext (huniq v _ hv).symm⟩
    rintro rfl
    exact hc v
  have hc' (x : closedPoints X) : c' ⁻¹' {x} = placesAt f x.1 := Set.ext fun v ↦ hmem v x
  obtain ⟨α, hα, hker⟩ := exists_cohomologyClass f (fun x ↦ or_iff_not_imp_left.2
    (h.isClosed_singleton_iff x).2) h.finite_compl
  have hN : (Subtype.val '' {x : closedPoints X | (c' ⁻¹' {x}).encard = 2}) = nodes f := by
    ext x
    simp only [hc', Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_left,
      exists_prop, exists_eq_right_right]
    refine and_iff_left_of_imp fun hx ↦ ?_
    obtain ⟨v, hv⟩ := Set.encard_ne_zero.1 (hx.trans_ne two_ne_zero)
    exact h.isClosed_singleton_of_mem v hv
  have h1 (x : closedPoints X) (z : X.functionField) : z ∈ regularAt f x.1 ↔
      ∃ a : ℂ, ∀ v, c' v = x → z - algebraMap ℂ X.functionField a ∈ CurveField.ordGE v 1 := by
    simp only [hmem, ← mem_nonunits_iff_mem_ordGE]
    exact h.mem_range_iff x.2
  have h2 (x : closedPoints X) : (c' ⁻¹' {x}).encard = 1 ∨ (c' ⁻¹' {x}).encard = 2 := by
    rw [hc']
    have h1 := Set.one_le_encard_iff_nonempty.2 (h.nonempty_placesAt x.2)
    have h2 := (h.isNodalAt x.1 x.2).encard_le
    generalize (placesAt f x.1).encard = n at *
    enat_to_nat
    omega
  have h3 : {x : closedPoints X | (c' ⁻¹' {x}).encard = 2}.Finite :=
    Set.Finite.of_finite_image (hN ▸ h.finite_nodes) Subtype.val_injective.injOn
  rw [← hN, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (finrank_eq_genus_add_ncard h1 h2 h3 α hα hker :)

end FurtherNotions.StableMap
