import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.Checks.CharacterVariety.UniversalRings
import Canon.Other.Proofs.CharacterVariety.CurveLift
import Canon.Skein.CharacterVariety.TraceFunction

/-!
# The regular functions on the characters of a group

Some proofs use a coordinate ring `Canon.CharacterVariety.coordinateRing G` of the set of
`SL₂(ℂ)`-characters of a group `G`, and in it the trace functions
`Canon.CharacterVariety.regularTraceFunction G g`.  The ring is the official one.  For a finitely
generated group it is also isomorphic to the official ring of invariants modulo nilpotents, and the
isomorphism matches the trace functions.

## Main results

* `Published3.Links.characterVariety_eq`, `Published3.Links.coordinateRing_eq`: the sets of
  characters and their coordinate rings are the same.
* `Published3.Links.exists_surjective_traceRegularFunction`: for every group the invariants modulo
  nilpotents map onto the coordinate ring, and trace functions go to trace functions.
* `Published3.Links.exists_equiv_traceRegularFunction`: for a finitely generated group this is an
  isomorphism.
-/

noncomputable section

open CharacterVariety

namespace Published3.Links

variable (G : Type*) [Group G]

/-- The two sets of characters of representations in `SL₂(ℂ)` are the same. -/
theorem characterVariety_eq : Canon.CharacterVariety.characterVariety G = characterSet G :=
  rfl

/-- **Coordinate ring of the set of characters.** The two rings of functions that the trace
functions generate are the same. -/
theorem coordinateRing_eq :
    Canon.CharacterVariety.coordinateRing G = characterCoordinateRing G :=
  rfl

/-- The rings of invariants of the two universal representation rings are isomorphic. -/
def invariantsEquiv : Skein.characterRing ℂ 2 G ≃ₐ[ℂ] CharRing ℂ G :=
  (Subalgebra.equivOfEq _ _ (Checks.UniversalRings.map_charRing ℂ G).symm).trans
    ((CharRing ℂ G).equivMapOfInjective (Checks.UniversalRings.repRingEquiv ℂ G).toAlgHom
      (Checks.UniversalRings.repRingEquiv ℂ G).injective).symm

/-- The isomorphism matches the traces of the universal matrices. -/
theorem invariantsEquiv_trace (g : G) :
    invariantsEquiv G ⟨(Skein.universalRep ℂ 2 G g).1.trace,
      Skein.trace_universalRep_mem_characterRing g⟩ = CharRing.tr ℂ G g := by
  refine ((invariantsEquiv G).symm_apply_eq.1 (Subtype.ext ?_)).symm
  change Checks.UniversalRings.repRingEquiv ℂ G (RepRing.univMatrix ℂ G g).trace = _
  simp [Matrix.trace, ← Checks.UniversalRings.map_univMatrix]

/-- An invariant of the universal representation ring, as a function on the set of characters. -/
def toCoordinateRing : Skein.characterRing ℂ 2 G →ₐ[ℂ] characterCoordinateRing G :=
  (characterCoordinateRingEquivInvariantRing (G := G)).symm.toAlgHom.comp
    ((charRingToInvariantRing G).comp (invariantsEquiv G).toAlgHom)

/-- The functions on characters and on representations that an invariant gives are the same. -/
theorem equiv_toCoordinateRing (x : Skein.characterRing ℂ 2 G) :
    characterCoordinateRingEquivInvariantRing (toCoordinateRing G x) =
      charRingToInvariantRing G (invariantsEquiv G x) :=
  (characterCoordinateRingEquivInvariantRing (G := G)).apply_symm_apply _

/-- The trace of the universal matrix of `g` is the trace function of `g`. -/
theorem toCoordinateRing_trace (g : G) :
    toCoordinateRing G ⟨(Skein.universalRep ℂ 2 G g).1.trace,
      Skein.trace_universalRep_mem_characterRing g⟩ =
        Canon.CharacterVariety.regularTraceFunction G g := by
  refine characterCoordinateRingEquivInvariantRing.injective ?_
  rw [equiv_toCoordinateRing, invariantsEquiv_trace]
  exact Subtype.ext (charRingToInvariantRing_tr g)

/-- Every function in the coordinate ring comes from an invariant. -/
theorem toCoordinateRing_surjective : Function.Surjective (toCoordinateRing G) := fun f => by
  obtain ⟨x, hx⟩ := charRingToInvariantRing_surjective (characterCoordinateRingEquivInvariantRing f)
  refine ⟨(invariantsEquiv G).symm x, characterCoordinateRingEquivInvariantRing.injective ?_⟩
  rw [equiv_toCoordinateRing, AlgEquiv.apply_symm_apply, hx]

/-- For a finitely generated group the invariants that vanish on all characters are the nilpotent
ones. -/
theorem ker_toCoordinateRing [Group.FG G] :
    RingHom.ker (toCoordinateRing G) = nilradical (Skein.characterRing ℂ 2 G) := by
  ext x
  rw [RingHom.mem_ker, mem_nilradical,
    ← EmbeddingLike.map_eq_zero_iff (f := characterCoordinateRingEquivInvariantRing (G := G)),
    equiv_toCoordinateRing, ← RingHom.mem_ker, ker_charRingToInvariantRing, mem_nilradical]
  exact ⟨fun h => by simpa using h.map (invariantsEquiv G).symm, fun h => h.map _⟩

/-- **Trace functions.** For every group the invariants modulo nilpotents map onto the coordinate
ring of the set of characters, the official trace function of `g` going to the trace function of
`g` that the proofs use. -/
theorem exists_surjective_traceRegularFunction :
    ∃ φ : (Skein.characterRing ℂ 2 G ⧸ nilradical (Skein.characterRing ℂ 2 G)) →ₐ[ℂ]
        Canon.CharacterVariety.coordinateRing G, Function.Surjective φ ∧
      ∀ g, φ (Skein.traceRegularFunction ℂ 2 G g) =
        Canon.CharacterVariety.regularTraceFunction G g := by
  have : IsReduced (characterCoordinateRing G) :=
    isReduced_of_injective (characterCoordinateRing G).val Subtype.val_injective
  exact ⟨Ideal.Quotient.liftₐ _ (toCoordinateRing G) fun _ ha =>
      ((mem_nilradical.1 ha).map (toCoordinateRing G)).eq_zero,
    Ideal.Quotient.lift_surjective_of_surjective _ _ (toCoordinateRing_surjective G),
    toCoordinateRing_trace G⟩

/-- **Trace functions.** For a finitely generated group the invariants modulo nilpotents are the
coordinate ring of the set of characters: the two rings are isomorphic, and the official trace
function of `g` goes to the trace function of `g` that the proofs use. -/
theorem exists_equiv_traceRegularFunction [Group.FG G] :
    ∃ e : (Skein.characterRing ℂ 2 G ⧸ nilradical (Skein.characterRing ℂ 2 G)) ≃ₐ[ℂ]
        Canon.CharacterVariety.coordinateRing G,
      ∀ g, e (Skein.traceRegularFunction ℂ 2 G g) =
        Canon.CharacterVariety.regularTraceFunction G g :=
  ⟨(Ideal.quotientEquivAlgOfEq ℂ (ker_toCoordinateRing G).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (toCoordinateRing_surjective G)),
    toCoordinateRing_trace G⟩

end Published3.Links
