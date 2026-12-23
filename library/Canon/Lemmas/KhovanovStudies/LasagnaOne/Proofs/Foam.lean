/-
The constant lasagna algebra is that of foam homology with one pigment.
-/
import Canon.FoamCategories.SweepAround.Proofs.OnePigment.MoveEvents
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Proofs.Seifert
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Proofs.Union
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Surfaces
import Canon.Lemmas.Lasagna.ConstantTheory

/-!
# The lasagna algebra of foam homology for `N = 1`

The homology of a drawn link is the coefficients, by the constant term of a chain with the sign
whose exponent is half of the root level with the components.  In this normalisation movies act
as the identity and split products multiply, so the constant algebra of rank one is the algebra of
foam homology, over every commutative ring.

## Main definitions

* `KhovanovStudies.LasagnaOne.normValue R X`: the normalised number of a class.
* `KhovanovStudies.LasagnaOne.lineEquiv R X p`: the identification of a bidegree.

## Main results

* `KhovanovStudies.LasagnaOne.exists_isFoamKhRAlgebra_one`
-/

noncomputable section

open GlFoam FoamCat Knot
open scoped Manifold ContDiff DirectSum TensorProduct
open FloerLinks FloerLinks.OnePigment
open AlgebraicTopology Lasagna.ConstantTheory FurtherNotions.CobordismSign

namespace KhovanovStudies.LasagnaOne

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Half the root level with the components. -/
def normExponent (X : DrawnLink) : ℤ :=
  (LocalMaps.rootLevel X.diagram + X.numComponents) / 2

/-- Twice the exponent. -/
theorem two_mul_normExponent (X : DrawnLink) :
    2 * normExponent X = LocalMaps.rootLevel X.diagram + X.numComponents := by
  obtain ⟨q, hq⟩ := even_rootLevel_add_numComponents X
  unfold normExponent
  omega

variable (R : Type) [CommRing R]

/-- The normalised number of a class of a drawn link. -/
def normValue (X : DrawnLink) : KhR 1 R X.diagram →ₗ[R] R :=
  (normExponent X).negOnePow • homValue R X.uncoloured

/-- A class is its normalised number. -/
theorem bijective_normValue (X : DrawnLink) : Function.Bijective (normValue R X) :=
  (MulAction.bijective (normExponent X).negOnePow).comp (bijective_homValue (k := R) X.uncoloured)

/-- With one pigment the framed degree is the degree. -/
theorem framedDegree_one (X : DrawnLink) (p : ℤ × ℤ) : framedDegree 1 X p = p :=
  Prod.ext rfl (by simp [framedDegree])

/-- The class of an element of a bidegree of the line. -/
def lineClass (X : DrawnLink) (p : ℤ × ℤ) : Line R p →ₗ[R] KhR 1 R X.diagram :=
  (LinearEquiv.ofBijective _ (bijective_normValue R X)).symm.toLinearMap.comp (coefficient R p)

/-- Its number is the coefficient. -/
theorem normValue_lineClass (X : DrawnLink) (p : ℤ × ℤ) (x : Line R p) :
    normValue R X (lineClass R X p x) = coefficient R p x :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (bijective_normValue R X)) _

/-- It lies in its bidegree. -/
theorem lineClass_mem (X : DrawnLink) (p : ℤ × ℤ) (x : Line R p) :
    lineClass R X p x ∈ KhR.part 1 R X.diagram (framedDegree 1 X p) := by
  rw [framedDegree_one]
  rcases eq_or_ne p 0 with rfl | hp
  · rw [part_zero_eq_top X.uncoloured]
    exact Submodule.mem_top
  · simp [lineClass, coefficient_of_ne R hp]

/-- The elements of a bidegree are the classes of that bidegree. -/
theorem bijective_lineClass (X : DrawnLink) (p : ℤ × ℤ) :
    Function.Bijective ((lineClass R X p).codRestrict _ (lineClass_mem R X p)) := by
  refine ⟨fun a b h => ?_, fun z => ⟨scalar R p (normValue R X z.1), Subtype.ext
    ((bijective_normValue R X).1 ?_)⟩⟩
  · have h' := congrArg (fun z => normValue R X z.1) h
    simp only [LinearMap.codRestrict_apply, normValue_lineClass] at h'
    rw [← scalar_coefficient R p a, h', scalar_coefficient]
  · show normValue R X (lineClass R X p _) = _
    rw [normValue_lineClass]
    rcases eq_or_ne p 0 with rfl | hp
    · exact coefficient_scalar R _
    · have hz : z.1 = 0 := by
        have h := z.2
        simpa [framedDegree_one, part_eq_bot X.uncoloured hp] using h
      simp [hz]

/-- The identification of a bidegree of a drawn link. -/
def lineEquiv (X : DrawnLink) (p : ℤ × ℤ) :
    Line R p ≃ₗ[R] KhR.part 1 R X.diagram (framedDegree 1 X p) :=
  LinearEquiv.ofBijective _ (bijective_lineClass R X p)

/-- The number of an identified element. -/
theorem normValue_lineEquiv (X : DrawnLink) (p : ℤ × ℤ) (x : Line R p) :
    normValue R X (lineEquiv R X p x).1 = coefficient R p x :=
  normValue_lineClass R X p x

/-- The coefficient of the value of a diagram. -/
theorem coefficient_evaluate {ι : Type} [Fintype ι] [LinearOrder ι]
    {L : ι → Lasagna.SphereLink} {T : Lasagna.SphereLink} (D : Lasagna.Diagram L T)
    (d : ι → ℤ × ℤ) (v : ∀ i, Line R (d i)) :
    coefficient R (D.surface.degree 1 d) ((constantTheory R).evaluate D d v) =
      ∏ i, coefficient R (d i) (v i) :=
  coefficient_scalar_prod (degree_one _ d) v

/-- **The map of a movie is the identity in the normalisation.** -/
theorem normValue_movie {X Y : DrawnLink} {S : LinkCobordism X.link Y.link}
    {f : KhR 1 R X.diagram →ₗ[R] KhR 1 R Y.diagram} (hf : IsMovieMap 1 R X Y S f)
    (z : KhR 1 R X.diagram) : normValue R Y (f z) = normValue R X z := by
  obtain ⟨p, d, F, hF', hp, hF⟩ := hasSphereValue_of_isMovieMap hasEventValues hf
  obtain rfl : f = sign S • F.homologyMap R := by
    rw [← hF', smul_smul, sign_mul_self, one_smul]
  have hpar : (normExponent Y).negOnePow * (sign S * p.negOnePow) =
      (normExponent X).negOnePow := by
    obtain ⟨a, ha⟩ := even_rootLevel_add_numComponents X
    obtain ⟨b, hb⟩ := even_rootLevel_add_numComponents Y
    obtain ⟨c, hc⟩ := even_eulerCharacteristic_add S
    have hX := two_mul_normExponent X
    have hY := two_mul_normExponent Y
    rw [sign, ← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨b - a + c - Y.numComponents, by omega⟩
  rw [normValue, normValue, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    ← hpar, mul_smul, mul_smul, Units.smul_def (sign S), map_zsmul, ← Units.smul_def,
    homValue_homologyMap X.uncoloured Y.uncoloured hF, ← zsmul_eq_mul, ← Units.smul_def]

/-- Root levels and components of a split union add, so the normalisations multiply. -/
theorem normExponent_splitUnion {X Y Z : DrawnLink} (hU : IsSplitUnion X Y Z) :
    normExponent Z = normExponent X + normExponent Y := by
  obtain ⟨B⟩ := FurtherProofs.SplitProduct.exists_beside hU.2.2.2.1 X.uncoloured Y.uncoloured
    Z.uncoloured
  have := two_mul_normExponent X
  have := two_mul_normExponent Y
  have := two_mul_normExponent Z
  have := rootLevel_union B
  have := numComponents_splitUnion hU
  omega

/-- Split products multiply normalised numbers. -/
theorem normValue_isSplitProduct {X Y Z : DrawnLink} (hU : IsSplitUnion X Y Z)
    {x : KhR 1 R X.diagram} {y : KhR 1 R Y.diagram} {z : KhR 1 R Z.diagram}
    (hz : IsSplitProduct 1 R x y z) : normValue R Z z = normValue R X x * normValue R Y y := by
  rw [normValue, normValue, normValue, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, normExponent_splitUnion hU, Int.negOnePow_add, smul_mul_smul_comm,
    homValue_isSplitProduct X.uncoloured Y.uncoloured Z.uncoloured R hU.2.2.2.1 hz]

/-- The transport of an isotopy is the map of a movie of its track. -/
theorem isTransportNatural_lineEquiv :
    IsTransportNatural (constantTheory R) fun X _ _ p => lineEquiv R X p := by
  intro X Y K K' hK hK' g hg hgK G hG _ _ S f hS hf p x
  refine (bijective_normValue R Y).1 ?_
  rw [normValue_movie R hf]
  exact (normValue_lineEquiv R Y p x).trans (normValue_lineEquiv R X p x).symm

/-- **The constant algebra is that of foam homology.** -/
theorem isFoamKhRAlgebra_constantTheory : IsFoamKhRAlgebra (constantTheory R) := by
  refine ⟨fun X _ _ p => lineEquiv R X p, isTransportNatural_lineEquiv R, ?_, ?_⟩
  · intro X Y Z L T hX hY hZ E hU hE d v z hz
    refine (bijective_normValue R Z).1 ?_
    refine (normValue_lineEquiv R Z _ _).trans ((coefficient_evaluate R E d v).trans ?_)
    rw [Fintype.prod_bool]
    refine Eq.trans ?_ (normValue_isSplitProduct R hU hz).symm
    exact (mul_comm _ _).trans (congrArg₂ (· * ·) (normValue_lineEquiv R X _ _).symm
      (normValue_lineEquiv R Y _ _).symm)
  · intro X Y K K' hK hK' S f E hE hf p x
    refine (bijective_normValue R Y).1 ?_
    refine (normValue_lineEquiv R Y _ _).trans ((coefficient_evaluate R E _ _).trans ?_)
    rw [normValue_movie R hf, Fintype.prod_unique]
    exact (normValue_lineEquiv R X p x).symm

/-- **The algebra of foam homology for `N = 1` exists over every commutative ring.** -/
theorem exists_isFoamKhRAlgebra_one :
    ∃ A : Lasagna.Theory.{0} R 1, IsFoamKhRAlgebra A :=
  ⟨constantTheory R, isFoamKhRAlgebra_constantTheory R⟩

end KhovanovStudies.LasagnaOne

end
