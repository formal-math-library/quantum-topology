/-
The functor from maps of quotient modules to the homology of Koszul factorizations.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.KoszulLift
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# From maps of modules to homology of factorizations

A factorization here is a Koszul factorization over a free algebra `P` over `R` of an element
`w` of an ideal `J` of `R`, with lowering entries that form an exact sequence.  It stabilises the
module `P ⧸ I` of its lowering entries, so a map of these modules over `R` lifts to a morphism,
unique up to homotopy, and gives one map of the homologies of the factorizations modulo `J`.

## Main definitions

* `FoamCat.Koszul.Stabilisation`: the factorizations.
* `FoamCat.Koszul.Stabilisation.homology`: the homology modulo `J`.
* `FoamCat.Koszul.Stabilisation.homologyMap`: the map of a map of modules.

## Main results

* `FoamCat.Koszul.Stabilisation.exists_lift`: lifts exist.
* `FoamCat.Koszul.Stabilisation.homologyMap_eq`: every lift gives the map.
* `FoamCat.Koszul.Stabilisation.homologyMap_id`, `homologyMap_comp`, `homologyMap_add`,
  `homologyMap_smul`: it is a linear functor.
-/

noncomputable section

namespace FoamCat.Koszul

variable {R : Type*} [CommRing R]

/-- A Koszul factorization of `w` over a free algebra with exact lowering entries. -/
structure Stabilisation (w : R) where
  /-- The algebra. -/
  P : Type
  /-- Its ring structure. -/
  [ring : CommRing P]
  /-- Its structure of an algebra over `R`. -/
  [algebra : Algebra R P]
  [free : Module.Free R P]
  /-- The number of rows. -/
  rows : ℕ
  /-- The raising entries. -/
  left : Fin rows → P
  /-- The lowering entries. -/
  right : Fin rows → P
  /-- The rows factor `w`. -/
  sum_eq : ∑ r, left r * right r = algebraMap R P w
  /-- The lowering entries are exact away from the empty set. -/
  exact : IsExact right

namespace Stabilisation

instance instCommRing {w : R} (C : Stabilisation w) : CommRing C.P := C.ring

instance instAlgebra {w : R} (C : Stabilisation w) : Algebra R C.P := C.algebra

instance instFree {w : R} (C : Stabilisation w) : Module.Free R C.P := C.free

variable {w : R} (C D E : Stabilisation w) (J : Ideal R)

/-- The module of the factorization. -/
abbrev Space : Type :=
  Finset (Fin C.rows) →₀ C.P

/-- The differential over `R`. -/
def d : C.Space →ₗ[R] C.Space :=
  (Koszul.differential C.left C.right).restrictScalars R

/-- The module that is stabilised. -/
abbrev Quot : Type :=
  C.P ⧸ (Ideal.span (Set.range C.right)).restrictScalars R

/-- The class of the value at the empty set. -/
def value : C.Space →ₗ[R] C.Quot :=
  ((Ideal.span (Set.range C.right)).restrictScalars R).mkQ ∘ₗ Finsupp.lapply ∅

/-- The module modulo `J`. -/
abbrev Fibre : Type :=
  C.Space ⧸ J • (⊤ : Submodule R C.Space)

/-- The cycles modulo `J`. -/
def cycles : Submodule R (C.Fibre J) :=
  LinearMap.ker (Submodule.mapQ _ _ C.d (Submodule.smul_top_le_comap_smul_top _ C.d))

/-- The boundaries modulo `J`. -/
def boundaries : Submodule R (C.Fibre J) :=
  LinearMap.range (Submodule.mapQ _ _ C.d (Submodule.smul_top_le_comap_smul_top _ C.d))

/-- The homology of the factorization modulo `J`. -/
abbrev homology : Type :=
  (C.cycles J) ⧸ (C.boundaries J).submoduleOf (C.cycles J)

variable {C D E}

/-- A morphism of factorizations that does not lower sizes and lifts a map of the modules. -/
structure IsLift (φ : C.Quot →ₗ[R] D.Quot) (f : C.Space →ₗ[R] D.Space) : Prop where
  /-- It commutes with the differentials. -/
  comm : ∀ x, f (C.d x) = D.d (f x)
  /-- It does not lower sizes. -/
  atLeast : ∀ i x, InCard i x → AtLeast i (f x)
  /-- Its value at the empty set is the map. -/
  value_apply : ∀ x, D.value (f x) = φ (C.value x)

/-- Every map of the modules has a lift. -/
theorem exists_lift (φ : C.Quot →ₗ[R] D.Quot) : ∃ f, IsLift φ f := by
  obtain ⟨f₀, hf₀⟩ := Module.projective_lifting_property
    ((Ideal.span (Set.range D.right)).restrictScalars R).mkQ
    (φ ∘ₗ ((Ideal.span (Set.range C.right)).restrictScalars R).mkQ)
    (Submodule.mkQ_surjective _)
  obtain ⟨f, hf, hf0, hcomm⟩ := exists_morphism (b := C.right) (b' := D.right) D.exact C.sum_eq
    D.sum_eq f₀ fun p hp => by
      have h := LinearMap.congr_fun hf₀ p
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply] at h
      rw [show (Submodule.Quotient.mk p : C.Quot) = 0 from
        (Submodule.Quotient.mk_eq_zero _).2 hp, map_zero] at h
      exact (Submodule.Quotient.mk_eq_zero _).1 h
  exact ⟨f, hcomm, hf, fun x => (congrArg _ (hf0 x)).trans (LinearMap.congr_fun hf₀ (x ∅))⟩

/-- The identity lifts the identity. -/
theorem isLift_id : IsLift (LinearMap.id : C.Quot →ₗ[R] C.Quot) LinearMap.id :=
  ⟨fun _ => rfl, fun _ _ h => h.atLeast le_rfl, fun _ => rfl⟩

/-- A map that does not lower sizes keeps a least size. -/
theorem atLeast_map {f : C.Space →ₗ[R] D.Space} (hf : ∀ i x, InCard i x → AtLeast i (f x))
    {i : ℕ} {y : C.Space} (hy : AtLeast i y) : AtLeast i (f y) := fun S hS => by
  rw [← sum_cardPart y, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l < i
  · rw [hy.cardPart_eq_zero hl, map_zero, Finsupp.zero_apply]
  · exact hf l _ (inCard_cardPart l _) S (by omega)

/-- Lifts compose. -/
theorem IsLift.comp {φ : C.Quot →ₗ[R] D.Quot} {ψ : D.Quot →ₗ[R] E.Quot}
    {f : C.Space →ₗ[R] D.Space} {g : D.Space →ₗ[R] E.Space} (hf : IsLift φ f) (hg : IsLift ψ g) :
    IsLift (ψ ∘ₗ φ) (g ∘ₗ f) :=
  ⟨fun x => by simp [hf.comm, hg.comm], fun i x hx => atLeast_map hg.atLeast (hf.atLeast i x hx),
    fun x => by simp [hg.value_apply, hf.value_apply]⟩

/-- Lifts add. -/
theorem IsLift.add {φ ψ : C.Quot →ₗ[R] D.Quot} {f g : C.Space →ₗ[R] D.Space}
    (hf : IsLift φ f) (hg : IsLift ψ g) : IsLift (φ + ψ) (f + g) :=
  ⟨fun x => by simp [hf.comm, hg.comm],
    fun i x hx S hS => by simp [hf.atLeast i x hx S hS, hg.atLeast i x hx S hS],
    fun x => by simp [hf.value_apply, hg.value_apply]⟩

/-- Lifts take multiples. -/
theorem IsLift.smul {φ : C.Quot →ₗ[R] D.Quot} {f : C.Space →ₗ[R] D.Space} (r : R)
    (hf : IsLift φ f) : IsLift (r • φ) (r • f) :=
  ⟨fun x => by simp [hf.comm], fun i x hx S hS => by simp [hf.atLeast i x hx S hS],
    fun x => by simp [hf.value_apply]⟩

/-- Two lifts of one map are homotopic. -/
theorem IsLift.exists_homotopy {φ : C.Quot →ₗ[R] D.Quot} {f g : C.Space →ₗ[R] D.Space}
    (hf : IsLift φ f) (hg : IsLift φ g) :
    ∃ h : C.Space →ₗ[R] D.Space, ∀ x, f x - g x = h (C.d x) + D.d (h x) :=
  exists_nullHomotopy (b := C.right) (b' := D.right) D.exact C.sum_eq D.sum_eq (f - g)
    (fun i x hx S hS => by simp [hf.atLeast i x hx S hS, hg.atLeast i x hx S hS])
    (fun x _ => (Submodule.Quotient.eq _).1 ((hf.value_apply x).trans (hg.value_apply x).symm))
    fun x => by
      change (f - g) (C.d x) = D.d ((f - g) x)
      simp [hf.comm, hg.comm]

variable (C D)

/-- The map of a morphism on the module modulo `J`. -/
abbrev fibreMap (f : C.Space →ₗ[R] D.Space) : C.Fibre J →ₗ[R] D.Fibre J :=
  Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top _ f)

variable {C D}

/-- A morphism maps cycles to cycles modulo `J`. -/
theorem fibreMap_mem_cycles {f : C.Space →ₗ[R] D.Space} (hf : ∀ x, f (C.d x) = D.d (f x))
    {z : C.Fibre J} (hz : z ∈ C.cycles J) : fibreMap C D J f z ∈ D.cycles J := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [cycles, LinearMap.mem_ker, fibreMap, Submodule.mapQ_apply] at hz ⊢
  rw [← hf, ← Submodule.mapQ_apply _ _ f (h := Submodule.smul_top_le_comap_smul_top _ f), hz,
    map_zero]

/-- The map of homology of a morphism. -/
def classMap (f : C.Space →ₗ[R] D.Space) (hf : ∀ x, f (C.d x) = D.d (f x)) :
    C.homology J →ₗ[R] D.homology J :=
  Submodule.mapQ _ _ (((fibreMap C D J f).comp (C.cycles J).subtype).codRestrict _
    fun z => fibreMap_mem_cycles J hf z.2) <| by
    rintro ⟨z, hz⟩ ⟨y, hy⟩
    refine ⟨fibreMap C D J f y, ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    simp only [Submodule.mapQ_apply] at hy
    simp only [fibreMap, Submodule.mapQ_apply, Submodule.subtype_apply, LinearMap.codRestrict_apply,
      LinearMap.comp_apply]
    rw [← show Submodule.Quotient.mk (C.d x) = z from hy, Submodule.mapQ_apply, hf]

/-- The value of the map of homology on a class. -/
theorem classMap_mk (f : C.Space →ₗ[R] D.Space) (hf : ∀ x, f (C.d x) = D.d (f x))
    (z : C.cycles J) :
    classMap J f hf (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨fibreMap C D J f z, fibreMap_mem_cycles J hf z.2⟩ :=
  rfl

/-- Homotopic morphisms give one map of homology. -/
theorem classMap_eq_of_homotopy {f g h : C.Space →ₗ[R] D.Space}
    (hf : ∀ x, f (C.d x) = D.d (f x)) (hg : ∀ x, g (C.d x) = D.d (g x))
    (hh : ∀ x, f x - g x = h (C.d x) + D.d (h x)) : classMap J f hf = classMap J g hg := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [classMap_mk, classMap_mk, Submodule.Quotient.eq]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine ⟨fibreMap C D J h (Submodule.Quotient.mk x), ?_⟩
  have h0 : (Submodule.Quotient.mk (h (C.d x)) : D.Fibre J) = 0 := by
    have hz' : Submodule.Quotient.mk (C.d x) = (0 : C.Fibre J) := hz
    rw [← Submodule.mapQ_apply _ _ h (h := Submodule.smul_top_le_comap_smul_top _ h), hz',
      map_zero]
  simp only [fibreMap, Submodule.mapQ_apply, AddSubgroupClass.coe_sub, Submodule.subtype_apply]
  rw [← Submodule.Quotient.mk_sub, hh, Submodule.Quotient.mk_add, h0, zero_add]

/-- The map of homology of a map of the modules. -/
def homologyMap (φ : C.Quot →ₗ[R] D.Quot) : C.homology J →ₗ[R] D.homology J :=
  classMap J (exists_lift φ).choose (exists_lift φ).choose_spec.comm

/-- Every lift gives the map of homology. -/
theorem homologyMap_eq {φ : C.Quot →ₗ[R] D.Quot} {f : C.Space →ₗ[R] D.Space} (hf : IsLift φ f) :
    homologyMap J φ = classMap J f hf.comm := by
  obtain ⟨h, hh⟩ := (exists_lift φ).choose_spec.exists_homotopy hf
  exact classMap_eq_of_homotopy J _ _ hh

/-- The identity goes to the identity. -/
theorem homologyMap_id : homologyMap J (LinearMap.id : C.Quot →ₗ[R] C.Quot) = LinearMap.id := by
  rw [homologyMap_eq J isLift_id]
  refine LinearMap.ext fun q => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [classMap_mk]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

/-- Composites go to composites. -/
theorem homologyMap_comp (φ : C.Quot →ₗ[R] D.Quot) (ψ : D.Quot →ₗ[R] E.Quot) :
    homologyMap J (ψ ∘ₗ φ) = homologyMap J ψ ∘ₗ homologyMap J φ := by
  obtain ⟨f, hf⟩ := exists_lift φ
  obtain ⟨g, hg⟩ := exists_lift ψ
  rw [homologyMap_eq J hf, homologyMap_eq J hg, homologyMap_eq J (hf.comp hg)]
  refine LinearMap.ext fun q => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.comp_apply, classMap_mk, classMap_mk, classMap_mk]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

/-- Sums go to sums. -/
theorem homologyMap_add (φ ψ : C.Quot →ₗ[R] D.Quot) :
    homologyMap J (φ + ψ) = homologyMap J φ + homologyMap J ψ := by
  obtain ⟨f, hf⟩ := exists_lift φ
  obtain ⟨g, hg⟩ := exists_lift ψ
  rw [homologyMap_eq J hf, homologyMap_eq J hg, homologyMap_eq J (hf.add hg)]
  refine LinearMap.ext fun q => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.add_apply, classMap_mk, classMap_mk, classMap_mk]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

/-- Multiples go to multiples. -/
theorem homologyMap_smul (r : R) (φ : C.Quot →ₗ[R] D.Quot) :
    homologyMap J (r • φ) = r • homologyMap J φ := by
  obtain ⟨f, hf⟩ := exists_lift φ
  rw [homologyMap_eq J hf, homologyMap_eq J (hf.smul r)]
  refine LinearMap.ext fun q => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.smul_apply, classMap_mk, classMap_mk]
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

end Stabilisation

end FoamCat.Koszul

end
