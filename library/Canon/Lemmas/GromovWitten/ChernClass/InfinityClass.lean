/-
The class of the divisor at infinity in equivariant cohomology.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Discs
import Canon.Lemmas.GromovWitten.ChernClass.PlaneClass

/-!
# The class of the divisor at infinity

A class is that of the divisor at infinity of a projective completion when it comes from a class
relative to the finite part which is the class of the origin on the disc of every vector.  It pulls
back to the class of the coordinate on the homotopy quotient of the cone.

## Main definitions

* `GromovWitten.infinityDisc`: the disc of a vector.

## Main results

* `GromovWitten.isInfinityClass_iff`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set OpenCochains ModuliIntersectionData
open StableMappingClass.Recon StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {V : Type} [MulAction ℂ V] [TopologicalSpace V]

/-- The lines through a vector other than zero and a number. -/
def infinityDisc (x : NonzeroVector V) : C(ℂ, ProjectiveCompletion V) :=
  (CompletionCone.toCompletion V).comp ((NonzeroVector.pair V).comp ⟨fun z => (x, z), by fun_prop⟩)

/-- The disc respects the finite part. -/
theorem mapsTo_infinityDisc (x : NonzeroVector V) :
    MapsTo (infinityDisc x) ({0}ᶜ : Set ℂ) (ProjectiveCompletion.finitePart V) :=
  fun _ hz => CompletionCone.toCompletion_mem_finitePart_iff.2 hz

/-- **The class of the divisor at infinity** comes from a class relative to the finite part which is
the class of the origin on every disc. -/
theorem isInfinityClass_iff {ζ : ComplexCohomology (ProjectiveCompletion V)} :
    ProjectiveCompletion.IsInfinityClass ζ ↔
      ∃ c : relativeCohomology ℂ _ ℂ (ProjectiveCompletion.finitePart V) 2,
        (∀ x, relativeCohomology.map ℂ ℂ 2 (infinityDisc x) (mapsTo_infinityDisc x) c =
          complexClass ℂ) ∧
        ComplexCohomology.of 2 (relativeCohomology.forget ℂ _ ℂ _ 2 c) = ζ := by
  constructor
  · rintro ⟨u, hζ, hu, h⟩
    obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero 1
    let s : (TopCat.toSSet.obj (TopCat.of ℂ)) _⦋2⦌ :=
      SingularSimplex.ofMap ⟨fun t => SingularSimplex.affine p t 0, by fun_prop⟩
    have hs : ∀ t, SingularSimplex.toMap s t = SingularSimplex.affine p t 0 := fun t => by
      rw [SingularSimplex.toMap_ofMap]
      rfl
    refine ⟨Submodule.Quotient.mk ⟨u.1, hu, u.2⟩, fun x => ?_, hζ⟩
    rw [relativeCohomology.map_mk, mk_eq_complexClass_iff hp hs]
    exact h x.1 x.2 p _ hp fun t _ => congrArg (infinityDisc x)
      ((hs t).trans (congrFun (affine_eq_sum_complex p t) 0))
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ⟨⟨u.1, u.2.2⟩, rfl, u.2.1, fun x hx p s hp hs => ?_⟩
    let s' : (TopCat.toSSet.obj (TopCat.of ℂ)) _⦋2⦌ :=
      SingularSimplex.ofMap ⟨fun t => SingularSimplex.affine p t 0, by fun_prop⟩
    have hs' : ∀ t, SingularSimplex.toMap s' t = SingularSimplex.affine p t 0 := fun t => by
      rw [SingularSimplex.toMap_ofMap]
      rfl
    refine Eq.trans (congrArg u.1 (SingularSimplex.ext_toMap fun t => ?_))
      ((mk_eq_complexClass_iff hp hs').1 (hc ⟨x, hx⟩))
    exact (hs t (sum_complex_mem_ball hp.1 t)).trans (congrArg (infinityDisc ⟨x, hx⟩)
      ((hs' t).trans (congrFun (affine_eq_sum_complex p t) 0)).symm)

variable (V) in
/-- The number of a pair, as a section of the line bundle of the coordinate. -/
def coneSection : C(HomotopyQuotient Unit (CompletionCone V),
    CharacterLine ⊤ scalarCharacter (CompletionCone V × (Unit → NonzeroSeq))) :=
  characterSection (f := ⟨fun a => a.1.1.2,
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)⟩) fun _ _ => rfl

variable (V) in
/-- The section is not zero on the finite part. -/
theorem mapsTo_coneSection : MapsTo (coneSection V) (CompletionCone.borelFinite V)
    (StableMappingClass.Recon.offZero _ ⊤ scalarCharacter) := fun z hz => by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective z
  exact mem_offZero_iff.2 (CompletionCone.mem_borelFinite_iff.1 hz)

/-- **The class of the coordinate** comes from a class relative to the finite part which is the
class of the origin on every line. -/
theorem exists_borelInfinityClass [ContinuousSMul ℂ V] :
    ∃ c : relativeCohomology ℂ _ ℂ (CompletionCone.borelFinite V) 2,
      (∀ x e, relativeCohomology.map ℂ ℂ 2 (discFibre V x e) (mapsTo_discFibre V x e) c =
        complexClass ℂ) ∧
      relativeCohomology.forget ℂ _ ℂ _ 2 c = coordinateClass Unit (CompletionCone V) ℂ () := by
  let F := coordinateFrame (P := CompletionCone V) (⊤ : Subgroup (Unit → ℂˣ)) ()
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (F.lineAtlas.thomClass ℂ)
  refine ⟨relativeCohomology.map ℂ ℂ 2 (coneSection V) (mapsTo_coneSection V)
    (F.lineAtlas.thomClass ℂ), fun x e => ?_, ?_⟩
  · have h : MapsTo ((coneSection V).comp (discFibre V x e)) ({0}ᶜ : Set ℂ)
      (StableMappingClass.Recon.offZero _ ⊤ scalarCharacter) := fun z hz =>
        mapsTo_coneSection V (mapsTo_discFibre V x e hz)
    rw [relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ h,
      ← map_characterFibre_thomClass F (R := ℂ) (NonzeroVector.pair V (x, 0), e)]
    refine LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℂ ℂ 2 h _
      ⟨fun q => characterLineMk ((NonzeroVector.pair V (x, (1 - ((q.1 : ℝ) : ℂ)) * q.2), e), q.2),
        by fun_prop⟩ (fun z => ?_) (fun z => ?_) fun _ _ hz => mem_offZero_iff.2 hz) _
    · exact congrArg (fun t => characterLineMk ((NonzeroVector.pair V (x, t), e), z)) (by simp)
    · exact congrArg (fun t => characterLineMk ((NonzeroVector.pair V (x, t), e), z)) (by simp)
  · rw [← hη]
    exact map_characterSection_absoluteClass F _ hη

/-- **The class of the divisor at infinity is the class of the coordinate** on the homotopy quotient
of the cone. -/
theorem pullback_of_isInfinityClass [T2Space V] [ContinuousSMul ℂ V]
    {ζ : ComplexCohomology (ProjectiveCompletion V)} (hζ : ProjectiveCompletion.IsInfinityClass ζ) :
    ComplexCohomology.pullback (CompletionCone.borelToCompletion V) ζ =
      ComplexCohomology.of 2 (coordinateClass Unit (CompletionCone V) ℂ ()) := by
  obtain ⟨c, hc, rfl⟩ := isInfinityClass_iff.1 hζ
  obtain ⟨c', hc', h'⟩ := exists_borelInfinityClass (V := V)
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [← h', ← eq_of_forall_discFibre (a := relativeCohomology.map ℂ ℂ 2
    (CompletionCone.borelToCompletion V) (mapsTo_preimage _ _) (Submodule.Quotient.mk u)) (b := c')
    (fun x e => hc x) hc', ComplexCohomology.of, ComplexCohomology.of, DirectSum.lof_eq_of,
    DirectSum.lof_eq_of]
  exact singularCohomologyRingMap_of _ _ _ _

end GromovWitten
