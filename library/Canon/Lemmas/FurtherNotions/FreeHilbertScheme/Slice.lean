import Canon.Lemmas.OblomkovRozansky.ChartTorsor

/-!
# Slices for the action of `B` on the stable triples

Every orbit of `B` on an intersection of charts of the free flag Hilbert scheme meets a closed slice
in one point.  So the points of the quotient are the orbits: the characters of the ring of functions
that `B` fixes are the values at the points of the intersection, and two points have the same values
exactly if they lie in one orbit.
-/

noncomputable section

open FurtherTheory MatrixFactorization

namespace OblomkovRozansky.FreeHilbertQuotient

open FreeTriple

variable {n : ℕ} {J : Finset (ChartIndex n)} {j : ChartIndex n} (hj : j ∈ J)

/-- The point of the slice in the orbit of a point. -/
def slicePoint (p : LocusPoint J) : LocusPoint J :=
  (borelElement (borelPart hj p))⁻¹ • p

theorem slicePoint_smul (b : borelSubgroup n) (p : LocusPoint J) :
    slicePoint hj (borelElement b • p) = slicePoint hj p := by
  rw [slicePoint, borelPart_smul, map_mul, mul_inv_rev, SemigroupAction.mul_smul, inv_smul_smul]
  rfl

theorem value_borelPoint_apply (F : regularMaps (borelRing n) (locusFunctions J))
    (p : LocusPoint J) :
    (FreeDescent.value (borelPoint hj) F).1 p = (F.1 (borelPart hj p)).1 p := by
  induction F using FreeDescent.regular_induction with
  | smul_vec f a =>
    rw [FreeDescent.value_smul_vec]
    rfl
  | add F F' h h' =>
    rw [map_add]
    exact congrArg₂ (· + ·) h h'

/-- The restriction of the functions to the slice, as functions on the quotient. -/
def sliceHom : locusFunctions J →ₐ[ℂ] quotientFunctions J where
  toFun a := ⟨fun p => a.1 (slicePoint hj p), by
    have h : (fun g => locusRep J (borelElement g) a) ∈ regularMaps (borelRing n) _ :=
      comp_mem_regularMaps (borelElement (n := n)) (fun _ ha => comp_borelIncl_mem ha)
        (isRationalRep_locusRep a)
    exact (funext (value_borelPoint_apply hj ⟨_, h⟩) :
      _ = fun p => a.1 (slicePoint hj p)) ▸ (FreeDescent.value (borelPoint hj) ⟨_, h⟩).2,
    fun b p => congrArg a.1 (slicePoint_smul hj b p)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem sliceHom_algebraMap (a : quotientFunctions J) :
    sliceHom hj (algebraMap _ (locusFunctions J) a) = a :=
  Subtype.ext (funext fun p => by
    show a.1 ((borelElement (borelPart hj p))⁻¹ • p) = a.1 p
    rw [← map_inv, a.2.2])

/-- The value of a function at a point. -/
def locusEval (p : LocusPoint J) : locusFunctions J →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (locusFunctions J).val

/-- The value of a function on the quotient at the image of a point. -/
def quotientEval (p : LocusPoint J) : quotientFunctions J →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (quotientFunctions J).val

theorem exists_eq_locusEval (χ : locusFunctions J →ₐ[ℂ] ℂ) : ∃ p, χ = locusEval p := by
  obtain ⟨p, hp⟩ :=
    isCoordinateRing_functions.2.2 (χ.comp (IsScalarTower.toAlgHom ℂ (functions n) _))
  have h (f : functions n) : χ (algebraMap _ _ f) = evalAt p f := (DFunLike.congr_fun hp f).symm
  have h0 : evalAt p (coverFunction J) ≠ 0 :=
    h _ ▸ (isUnit_algebraMap_coverFunction.map χ).ne_zero
  exact ⟨⟨p, h0⟩, AlgHom.ext (RingHom.congr_fun (IsLocalization.ringHom_ext
    (Submonoid.powers (coverFunction J)) (j := χ.toRingHom) (k := (locusEval ⟨p, h0⟩).toRingHom)
    (RingHom.ext h)))⟩

theorem locusEval_injective : Function.Injective (locusEval (J := J)) := fun _ _ h =>
  Subtype.ext (isCoordinateRing_functions.2.1 (AlgHom.ext fun f =>
    DFunLike.congr_fun h (algebraMap (functions n) (locusFunctions J) f)))

theorem exists_eq_quotientEval (hJ : J.Nonempty) (χ : quotientFunctions J →ₐ[ℂ] ℂ) :
    ∃ p, χ = quotientEval p := by
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨p, hp⟩ := exists_eq_locusEval (χ.comp (sliceHom hj))
  refine ⟨p, AlgHom.ext fun a => ?_⟩
  conv_lhs => rw [← sliceHom_algebraMap hj a]
  exact DFunLike.congr_fun hp _

theorem quotientEval_eq_iff (hJ : J.Nonempty) {p q : LocusPoint J} :
    quotientEval p = quotientEval q ↔ ∃ b : borelSubgroup n, borelElement b • p = q := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hJ
    have h1 : slicePoint hj p = slicePoint hj q :=
      locusEval_injective (AlgHom.ext fun a => DFunLike.congr_fun h (sliceHom hj a))
    refine ⟨borelPart hj q * (borelPart hj p)⁻¹, ?_⟩
    rw [map_mul, map_inv, SemigroupAction.mul_smul]
    exact (congrArg _ h1).trans (smul_inv_smul _ _)
  · rintro ⟨b, rfl⟩
    exact AlgHom.ext fun a => (a.2.2 b p).symm

end OblomkovRozansky.FreeHilbertQuotient
