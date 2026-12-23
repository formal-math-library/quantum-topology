/-
Existence of the class of the divisor at infinity.
-/
import Canon.Lemmas.GromovWitten.ChernClass.InfinityClass
import Canon.Lemmas.GromovWitten.ChernClass.Relative

/-!
# Existence of the class of the divisor at infinity

The finite part of the projective completion consists of the vectors, and that of the homotopy
quotient of the cone of the vectors with a family of sequences.  So the map between the finite parts
is bijective in cohomology.  When the map of the homotopy quotient of the cone to the projective
completion is so as well, there is a class of the divisor at infinity.

## Main results

* `GromovWitten.bijective_map_restrictPreimage`.
* `GromovWitten.exists_isInfinityClass`.
-/

open AlgebraicTopology Set Topology OpenCochains StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- An injective map with a continuous section along a quotient map is a homeomorphism. -/
theorem isHomeomorph_of_isQuotientMap {Q Y Z : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    [TopologicalSpace Z] {π : Q → Z} (hπ : IsQuotientMap π) {f : Y → Z} (hf : Continuous f)
    (hi : Function.Injective f) {g : Q → Y} (hg : Continuous g) (h : ∀ q, f (g q) = π q) :
    IsHomeomorph f := by
  refine ⟨hf, fun O hO => ?_, hi, fun z => ?_⟩
  · rw [← hπ.isOpen_preimage, show π ⁻¹' (f '' O) = g ⁻¹' O from Set.ext fun q => by
      rw [mem_preimage, ← h, hi.mem_set_image, mem_preimage]]
    exact hO.preimage hg
  · obtain ⟨q, rfl⟩ := hπ.surjective z
    exact ⟨g q, h q⟩

variable (V : Type) [MulAction ℂ V] [TopologicalSpace V]

/-- The pairs of a vector and the number one. -/
def finitePair : C(V, CompletionCone V) :=
  ⟨fun x => ⟨(x, 1), Or.inr one_ne_zero⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- The vectors as lines of the finite part. -/
def finiteLine : C(V, ↥(ProjectiveCompletion.finitePart V)) :=
  ⟨fun x => ⟨CompletionCone.toCompletion V (finitePair V x), x, rfl⟩, by fun_prop⟩

/-- The vectors with families of sequences in the finite part of the homotopy quotient. -/
def borelFinitePair : C(V × (Unit → NonzeroSeq), ↥(CompletionCone.borelFinite V)) :=
  ⟨fun a => ⟨toHomotopyQuotient (finitePair V a.1, a.2), a.1, rfl⟩, by fun_prop⟩

/-- The vector and the number of a pair are continuous. -/
theorem continuous_coneVal : Continuous fun q : CompletionCone V => q.1 :=
  continuous_subtype_val

variable {V} in
omit [TopologicalSpace V] in
/-- Pairs with the number one in one orbit are equal. -/
theorem eq_of_smul_finitePair [TopologicalSpace V] {x y : V} {t : Unit → ℂˣ}
    (h : t • finitePair V x = finitePair V y) : t = 1 :=
  funext fun _ => Units.ext ((mul_one _).symm.trans (congrArg (fun q => q.1.2) h))

variable [ContinuousSMul ℂ V]

/-- The finite part consists of the vectors. -/
theorem isHomeomorph_finiteLine : IsHomeomorph (finiteLine V) := by
  have hv : Continuous fun q : ↥(CompletionCone.toCompletion V ⁻¹'
      ProjectiveCompletion.finitePart V) => q.1.1 :=
    (continuous_coneVal V).comp continuous_subtype_val
  refine isHomeomorph_of_isQuotientMap ((CompletionCone.isQuotientMap_toCompletion
    V).restrictPreimage_isOpen (CompletionCone.isOpen_finitePart V)) (finiteLine V).continuous
      (fun x y h => ?_) (g := fun q => q.1.1.2⁻¹ • q.1.1.1)
      ((hv.snd.inv₀ fun q => CompletionCone.toCompletion_mem_finitePart_iff.1 q.2).smul hv.fst)
      fun q => ?_
  · obtain ⟨t, ht⟩ := CompletionCone.toCompletion_eq_iff.1 (congrArg Subtype.val h)
    rw [eq_of_smul_finitePair ht, one_smul] at ht
    exact congrArg (fun q => q.1.1) ht
  · have h := CompletionCone.toCompletion_mem_finitePart_iff.1 q.2
    exact Subtype.ext (CompletionCone.toCompletion_eq_iff.2 ⟨fun _ => Units.mk0 _ h, Subtype.ext
      (Prod.ext (smul_inv_smul₀ h q.1.1.1) (mul_one _))⟩)

/-- The finite part of the homotopy quotient consists of the vectors with a family of sequences. -/
theorem isHomeomorph_borelFinitePair : IsHomeomorph (borelFinitePair V) := by
  let Q : Set (CompletionCone V × (Unit → NonzeroSeq)) :=
    toHomotopyQuotient ⁻¹' CompletionCone.borelFinite V
  have hn : ∀ q : ↥Q, q.1.1.1.2 ≠ 0 := fun q => CompletionCone.mem_borelFinite_iff.1 q.2
  let u : ↥Q → (Unit → ℂˣ) := fun q _ => unitsHomeomorphNeZero.symm ⟨q.1.1.1.2, hn q⟩
  have hv : Continuous fun q : ↥Q => q.1.1.1 :=
    (continuous_coneVal V).comp (continuous_fst.comp continuous_subtype_val)
  have h1 : ∀ q, (((u q)⁻¹ () : ℂˣ) : ℂ) * q.1.1.1.2 = 1 := fun q => by
    have h := congrArg Subtype.val (unitsHomeomorphNeZero.apply_symm_apply ⟨q.1.1.1.2, hn q⟩)
    exact (congrArg (fun z : ℂ => (((u q)⁻¹ () : ℂˣ) : ℂ) * z) h.symm).trans
      (Units.inv_mul (u q ()))
  have hu : Continuous u := continuous_pi fun _ => unitsHomeomorphNeZero.symm.continuous.comp
    (hv.snd.subtype_mk _)
  refine isHomeomorph_of_isQuotientMap ((isOpenQuotientMap_toOrbitSpace
    (⊤ : Subgroup (Unit → ℂˣ))).isQuotientMap.restrictPreimage_isOpen
      ((CompletionCone.isOpen_finitePart V).preimage
        (CompletionCone.borelToCompletion V).continuous))
      (borelFinitePair V).continuous (fun x y h => ?_)
      (g := fun q => (((u q)⁻¹ • q.1.1).1.1, (u q)⁻¹ • q.1.2)) ?_ fun q => ?_
  · obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 (congrArg Subtype.val h)
    have ht' : t.1 • (finitePair V y.1, y.2) = (finitePair V x.1, x.2) := ht
    rw [eq_of_smul_finitePair (congrArg Prod.fst ht), one_smul] at ht'
    exact Prod.ext (congrArg (fun q => q.1.1.1) ht').symm (congrArg Prod.snd ht').symm
  · exact ((continuous_coneVal V).comp (hu.inv.smul continuous_subtype_val.fst)).fst.prodMk
      (hu.inv.smul continuous_subtype_val.snd)
  · exact Subtype.ext (toOrbitSpace_eq_iff.2 ⟨⟨(u q)⁻¹, Subgroup.mem_top _⟩, Prod.ext
      (Subtype.ext (Prod.ext rfl (h1 q))) rfl⟩)

/-- The map between the finite parts is bijective in cohomology. -/
theorem bijective_map_restrictPreimage (R : Type) [CommRing R] (n : ℕ) :
    Function.Bijective (singularCohomologyB.map R R n ((CompletionCone.borelToCompletion
      V).restrictPreimage (ProjectiveCompletion.finitePart V))) := by
  let b : C(V × (Unit → NonzeroSeq), ↥(CompletionCone.borelToCompletion V ⁻¹'
    ProjectiveCompletion.finitePart V)) := borelFinitePair V
  have h₁ := singularCohomologyB.bijective_map_of_homotopyEquiv (R := R) (A := R)
    ((isHomeomorph_finiteLine V).homeomorph _).toHomotopyEquiv (finiteLine V) rfl n
  have h₂ : Function.Bijective (singularCohomologyB.map R R n b) :=
    singularCohomologyB.bijective_map_of_homotopyEquiv
      ((isHomeomorph_borelFinitePair V).homeomorph _).toHomotopyEquiv (borelFinitePair V) rfl n
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  convert (bijective_map_fst (P := V) (ι := Unit) R n).comp h₁ using 1
  refine funext fun a => ?_
  rw [Function.comp_apply, Function.comp_apply, singularCohomologyB.map_map,
    singularCohomologyB.map_map]
  rfl

variable {V} in
/-- **There is a class of the divisor at infinity** when the homotopy quotient of the cone has the
cohomology of the projective completion. -/
theorem exists_isInfinityClass
    (h : Function.Surjective (singularCohomologyB.map ℂ ℂ 2 (CompletionCone.borelToCompletion V))) :
    ∃ ζ : ComplexCohomology (ProjectiveCompletion V), ProjectiveCompletion.IsInfinityClass ζ := by
  obtain ⟨c, hc, -⟩ := exists_borelInfinityClass (V := V)
  obtain ⟨c', hc'⟩ : ∃ c', relativeCohomology.map ℂ ℂ 2 (CompletionCone.borelToCompletion V)
      (mapsTo_preimage _ (ProjectiveCompletion.finitePart V)) c' = c := by
    exact exists_relative_map_eq (n := 0) (CompletionCone.borelToCompletion V)
      (ProjectiveCompletion.finitePart V) h (bijective_map_restrictPreimage V ℂ 2).1
        (bijective_map_restrictPreimage V ℂ 1).2 c
  refine ⟨_, isInfinityClass_iff.2 ⟨c', fun x => ?_, rfl⟩⟩
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
  subst hc'
  exact hc x fun _ => NonzeroSeq.basic

end GromovWitten
