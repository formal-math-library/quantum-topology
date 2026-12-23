/-
The class of the hyperplanes of a projective completion.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Existence
import Canon.Lemmas.RelativeCohomology.BundlePullback

/-!
# The class of the hyperplanes

The cone of pairs of a vector and a number, not both zero, is a principal bundle over the projective
completion when it has finitely many homogeneous functions without a common zero.  The Euler class
of the line bundle of the pairs is then the class of the divisor at infinity.  It vanishes on the
lines on which a given homogeneous function is not zero.

## Main definitions

* `FurtherNotions.ChernClass.IsHomogeneous`: the homogeneous functions of degree one.
* `FurtherNotions.ChernClass.frame`: finitely many of them without a common zero.
* `FurtherNotions.ChernClass.hyperplaneClass`: the class of the hyperplanes.

## Main results

* `FurtherNotions.ChernClass.map_hyperplaneClass`: its pull-backs.
* `FurtherNotions.ChernClass.isInfinityClass_hyperplaneClass`: it is the class of the divisor at
  infinity.
-/

open Set AlgebraicTopology StableMappingClass.Recon OpenCochains GromovWitten

noncomputable section

namespace FurtherNotions.ChernClass

section Frame

variable {Q : Type} [TopologicalSpace Q] [MulAction (Unit → ℂˣ) Q]

/-- The functions **homogeneous** of degree one, for an action of the numbers other than zero. -/
abbrev IsHomogeneous (f : C(Q, ℂ)) : Prop :=
  ∀ (k : (⊤ : Subgroup (Unit → ℂˣ))) x, f (k • x) = (scalarCharacter k : ℂ) * f x

/-- Finitely many homogeneous functions without a common zero. -/
def frame {m : ℕ} {f : Fin m → C(Q, ℂ)} (hf : ∀ i, IsHomogeneous (f i))
    (h : ∀ x, ∃ i, f i x ≠ 0) : CharacterFrame Q ⊤ scalarCharacter where
  domain i := {x | ∃ h : i < m, f ⟨i, h⟩ x ≠ 0}
  isOpen i := by
    by_cases h : i < m
    · simpa [h] using isOpen_ne_fun (f ⟨i, h⟩).continuous continuous_const
    · simp [h]
  cover := eq_univ_of_forall fun x => by
    obtain ⟨i, hi⟩ := h x
    exact mem_iUnion.2 ⟨i, i.2, hi⟩
  smul_mem i k x := fun ⟨h, hx⟩ => ⟨h, by
    rw [hf]
    exact mul_ne_zero (scalarCharacter k).ne_zero hx⟩
  toFun i x := if h : i < m then f ⟨i, h⟩ x else 1
  continuousOn i := by
    by_cases h : i < m
    · simpa [h] using (f ⟨i, h⟩).continuous.continuousOn
    · simp [h]
  ne_zero i x := fun ⟨h, hx⟩ => by rwa [dif_pos h]
  smul_eq i k x := fun ⟨h, _⟩ => by rw [dif_pos h, dif_pos h, hf]

end Frame

/-- The Euler class comes from a class relative to the points at which a function of its weight is
not zero. -/
theorem forget_map_thomClass {G : Type} [Group G] {Q : Type} [TopologicalSpace Q] [MulAction G Q]
    {K : Subgroup G} {χ : K →* ℂˣ} [ContinuousConstSMul G Q] (F : CharacterFrame Q K χ)
    {f : C(Q, ℂ)} (hf : ∀ (k : K) x, f (k • x) = (χ k : ℂ) * f x) :
    relativeCohomology.forget ℂ _ ℂ _ 2 (relativeCohomology.map ℂ ℂ 2 (characterSection hf)
      (mapsTo_preimage _ (offZero Q K χ)) (F.lineAtlas.thomClass ℂ)) = F.euler ℂ := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (F.lineAtlas.thomClass ℂ)
  rw [← hη]
  exact map_characterSection_absoluteClass F hf hη

variable (V : Type) [MulAction ℂ V] [TopologicalSpace V]

variable {V} in
/-- The projection of the projective completion of a bundle. -/
theorem exists_completionProj {B : Type} [TopologicalSpace B] {p : C(V, B)}
    (hp : ∀ (a : ℂ) x, p (a • x) = p x) :
    ∃ π : C(ProjectiveCompletion V, B), ∀ x t h, π (.mk x t h) = p x :=
  ⟨⟨Quot.lift (fun q => p q.1.1) fun q q' ⟨a, _, h, _⟩ => by rw [← h, hp],
    continuous_quot_lift _ (p.continuous.comp (continuous_fst.comp continuous_subtype_val))⟩,
    fun _ _ _ => rfl⟩

/-- The line of an orbit of the cone. -/
def orbitLine : C(OrbitSpace (⊤ : Subgroup (Unit → ℂˣ)) (CompletionCone V),
    ProjectiveCompletion V) :=
  ⟨Quotient.lift (CompletionCone.toCompletion V) fun _ _ hab => by
    obtain ⟨t, rfl⟩ := hab
    exact (CompletionCone.toCompletion_eq_iff.2 ⟨t.1, rfl⟩).symm,
    (CompletionCone.toCompletion V).continuous.quotient_lift _⟩

/-- The projective completion is the space of orbits of the cone. -/
theorem isHomeomorph_orbitLine : IsHomeomorph (orbitLine V) := by
  refine isHomeomorph_of_isQuotientMap (CompletionCone.isQuotientMap_toCompletion V)
    (orbitLine V).continuous (fun x y h => ?_) (toOrbitSpace ⊤).continuous fun _ => rfl
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨q', rfl⟩ := Quotient.mk_surjective y
  obtain ⟨t, ht⟩ := CompletionCone.toCompletion_eq_iff.1 h
  exact (toOrbitSpace_eq_iff.2 ⟨⟨t, Subgroup.mem_top t⟩, ht⟩).symm

/-- The orbit of a line. -/
def lineOrbit : C(ProjectiveCompletion V,
    OrbitSpace (⊤ : Subgroup (Unit → ℂˣ)) (CompletionCone V)) :=
  ((isHomeomorph_orbitLine V).homeomorph _).symm

/-- The line through a pair is its orbit. -/
theorem lineOrbit_toCompletion (q : CompletionCone V) :
    lineOrbit V (CompletionCone.toCompletion V q) = toOrbitSpace ⊤ q :=
  ((isHomeomorph_orbitLine V).homeomorph _).symm_apply_eq.2 rfl

variable {V} [ContinuousSMul ℂ V] (F : CharacterFrame (CompletionCone V) ⊤ scalarCharacter)

/-- The class of the hyperplanes in the fibres of the projective completion. -/
def hyperplaneClass : singularCohomologyB ℂ (ProjectiveCompletion V) ℂ 2 :=
  singularCohomologyB.map ℂ ℂ 2 (lineOrbit V) (F.euler ℂ)

/-- **The class of the hyperplanes pulls back to the Euler class** along a map that lifts to the
pairs. -/
theorem map_hyperplaneClass {Q : Type} [TopologicalSpace Q] [MulAction (Unit → ℂˣ) Q]
    [ContinuousConstSMul (Unit → ℂˣ) Q] (F' : CharacterFrame Q ⊤ scalarCharacter)
    {k : C(OrbitSpace (⊤ : Subgroup (Unit → ℂˣ)) Q, ProjectiveCompletion V)}
    (g : C(Q, CompletionCone V)) (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t • g x)
    (hk : ∀ x, k (toOrbitSpace ⊤ x) = CompletionCone.toCompletion V (g x)) :
    singularCohomologyB.map ℂ ℂ 2 k (hyperplaneClass F) = F'.euler ℂ := by
  rw [hyperplaneClass, singularCohomologyB.map_map,
    ← F.map_euler F' ℂ (MonoidHom.id _) (fun _ => rfl) g fun t x => hg t x]
  refine congrArg (fun j => singularCohomologyB.map ℂ ℂ 2 j (F.euler ℂ))
    (ContinuousMap.ext fun z => ?_)
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
  exact (congrArg (lineOrbit V) (hk x)).trans (lineOrbit_toCompletion V _)

variable {f : C(CompletionCone V, ℂ)} (hf : IsHomogeneous f) {S : Set (ProjectiveCompletion V)}
  (hS : ∀ q, CompletionCone.toCompletion V q ∈ S → f q ≠ 0)

omit [ContinuousSMul ℂ V] in
include hS in
/-- A homogeneous function as a section over the projective completion. -/
theorem mapsTo_completionSection : MapsTo ((characterSection hf).comp (lineOrbit V)) S
    (offZero (CompletionCone V) ⊤ scalarCharacter) := fun p hp => by
  obtain ⟨q, rfl⟩ := (CompletionCone.isQuotientMap_toCompletion V).surjective p
  rw [ContinuousMap.comp_apply, lineOrbit_toCompletion]
  exact mem_offZero_iff.2 (hS q hp)

/-- The class of the hyperplanes comes from a class relative to the lines on which a homogeneous
function is not zero. -/
theorem forget_completionSection : relativeCohomology.forget ℂ _ ℂ S 2
    (relativeCohomology.map ℂ ℂ 2 _ (mapsTo_completionSection hf hS) (F.lineAtlas.thomClass ℂ)) =
      hyperplaneClass F := by
  rw [hyperplaneClass, ← forget_map_thomClass F hf, relativeCohomology.forget_map,
    relativeCohomology.forget_map, singularCohomologyB.map_map]

/-- **The class of the hyperplanes is the class of the divisor at infinity.** -/
theorem isInfinityClass_hyperplaneClass :
    ProjectiveCompletion.IsInfinityClass (ComplexCohomology.of 2 (hyperplaneClass F)) := by
  let f : C(CompletionCone V, ℂ) := ⟨fun q => q.1.2, (continuous_coneVal V).snd⟩
  have hf : IsHomogeneous f := fun _ _ => rfl
  have hS : ∀ q, CompletionCone.toCompletion V q ∈ ProjectiveCompletion.finitePart V → f q ≠ 0 :=
    fun _ => CompletionCone.toCompletion_mem_finitePart_iff.1
  refine isInfinityClass_iff.2 ⟨relativeCohomology.map ℂ ℂ 2 _ (mapsTo_completionSection hf hS)
    (F.lineAtlas.thomClass ℂ), fun x => ?_, congrArg _ (forget_completionSection F hf hS)⟩
  have h : MapsTo (((characterSection hf).comp (lineOrbit V)).comp (infinityDisc x)) ({0}ᶜ : Set ℂ)
      (offZero (CompletionCone V) ⊤ scalarCharacter) :=
    (mapsTo_completionSection hf hS).comp (mapsTo_infinityDisc x)
  rw [relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ h,
    ← map_characterFibre_thomClass F (R := ℂ) (NonzeroVector.pair V (x, 0))]
  have hd : ∀ z, ((characterSection hf).comp (lineOrbit V)).comp (infinityDisc x) z =
      characterLineMk (NonzeroVector.pair V (x, z), z) := fun z =>
    congrArg (characterSection hf) (lineOrbit_toCompletion V (NonzeroVector.pair V (x, z)))
  refine LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℂ ℂ 2 h _
    ⟨fun q => characterLineMk (NonzeroVector.pair V (x, (1 - ((q.1 : ℝ) : ℂ)) * q.2), q.2),
      by fun_prop⟩ (fun z => ?_) (fun z => ?_) fun _ _ hz => mem_offZero_iff.2 hz) _
  · rw [hd]
    exact congrArg (fun t => characterLineMk (NonzeroVector.pair V (x, t), z)) (by simp)
  · exact congrArg (fun t => characterLineMk (NonzeroVector.pair V (x, t), z)) (by simp)

end FurtherNotions.ChernClass
