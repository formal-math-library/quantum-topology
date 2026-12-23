/-
The holonomy of the figure-eight structures of any shape and Riley's representations.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Links2.Proofs.FigureEight.RileyForm
import Canon.Lemmas.Links2.Proofs.FigureEight.RileyPolynomial
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Develop
import Canon.Published2.RileyRepresentation

/-!
# The holonomy of the figure-eight structures is Riley's representation

Every Riley pair `P`, the eigenvalue of the meridians and Riley's parameter, gives two ideal
tetrahedra, and in the proofs `Canon.UpperHalfSpace3.FigureEight.Parameters.holonomy` is the
homomorphism from the group of isometries of the figure-eight knot complement for which they develop
to hyperbolic 3-space.  Officially Riley's representation with the same parameters is a homomorphism
from the presented group of the knot to the matrices of determinant one.  The two groups are
isomorphic, and the isometries of the proofs are the Möbius transformations of these matrices.

## Main definitions and results

* `Published2.Links.FigureEight.groupEquiv`: the presented group of the figure-eight knot is the
  group of isometries.
* `Published2.Links.FigureEight.holonomy_groupEquiv`: the holonomy is Riley's representation, for
  every Riley pair.
* `Published2.Links.FigureEight.holonomy_groupEquiv_iff`: the two agree exactly for the nonzero
  roots of Riley's polynomial.  At the root zero, where the matrices are upper triangular, the
  proofs take the trivial homomorphism.
-/

noncomputable section

open Canon.UpperHalfSpace3.FigureEight
open Published2.FigureEightGroup (a b relator rileyPolynomial rileyRepresentation)
open scoped MatrixGroups

namespace Published2.Links.FigureEight

/-- The images of the four face pairings for given images of the two meridians. -/
def pairings {G : Type*} [Group G] (x y : G) : Fin 4 → G := ![y * x⁻¹ * y⁻¹, x⁻¹, 1, y * x⁻¹]

/-- The images of the four face pairings are natural for homomorphisms of groups. -/
theorem map_pairings {G H : Type*} [Group G] [Group H] (φ : G →* H) (x y : G) (f : Fin 4) :
    φ (pairings x y f) = pairings (φ x) (φ y) f := by
  fin_cases f <;> simp [pairings]

/-- The product round the first cycle of edges is trivial for any two elements. -/
theorem cycleRelator_pairings_zero {G : Type*} [Group G] (x y : G) :
    cycleRelator (pairings x y) 0 = 1 := by
  simp [pairings, cycleRelator, cycleElt, crossing]

/-- The product round the second cycle of edges is trivial exactly if the relation of the presented
group holds. -/
theorem cycleRelator_pairings_one {G : Type*} [Group G] (x y : G) :
    cycleRelator (pairings x y) 1 = 1 ↔ FreeGroup.lift ![x, y] relator = 1 := by
  have h : FreeGroup.lift ![x, y] relator = MulAut.conj (y * x * y⁻¹)
      (cycleRelator (pairings x y) 1)⁻¹ := by
    simp [pairings, relator, cycleRelator, cycleElt, crossing]
    group
  rw [h, map_eq_one_iff _ (MulEquiv.injective _), inv_eq_one]

/-- The isometries of the two meridians. -/
def meridians : Fin 2 → figureEightGroup :=
  ![toGroup ⟨meridian, meridian_mem⟩, toGroup ⟨secondMeridian, secondMeridian_mem⟩]

/-- The face pairings are words in the meridians. -/
theorem groupPairing_eq : groupPairing = pairings (meridians 0) (meridians 1) := by
  funext f
  refine Eq.trans ?_ (map_pairings toGroup ⟨meridian, meridian_mem⟩
    ⟨secondMeridian, secondMeridian_mem⟩ f)
  exact congrArg toGroup (Subtype.ext (map_pairings riley.subtype ⟨meridian, meridian_mem⟩
    ⟨secondMeridian, secondMeridian_mem⟩ f).symm)

/-- The presented group of the figure-eight knot maps to the group of isometries. -/
def ofPresentation : FigureEightGroup →* figureEightGroup :=
  PresentedGroup.toGroup (f := meridians) (by
    rintro _ rfl
    have h : meridians = ![meridians 0, meridians 1] := by
      funext i
      fin_cases i <;> rfl
    rw [h, ← cycleRelator_pairings_one, ← groupPairing_eq]
    exact cycleRelator_groupPairing 1)

theorem ofPresentation_a : ofPresentation a = meridians 0 :=
  PresentedGroup.toGroup.of _

theorem ofPresentation_b : ofPresentation b = meridians 1 :=
  PresentedGroup.toGroup.of _

/-- Homomorphisms from the presented group are determined by the images of the meridians. -/
theorem hom_ext {G : Type*} [Group G] {φ ψ : FigureEightGroup →* G} (ha : φ a = ψ a)
    (hb : φ b = ψ b) : φ = ψ :=
  PresentedGroup.ext fun i => by
    fin_cases i
    exacts [ha, hb]

/-- The images of the meridians under a homomorphism, from those of the face pairings. -/
theorem map_meridians {G : Type*} [Group G] {φ : figureEightGroup →* G} {x y : G}
    (h : ∀ f, φ (groupPairing f) = pairings x y f) : φ (meridians 0) = x ∧ φ (meridians 1) = y := by
  rw [groupPairing_eq] at h
  have h0 : φ (meridians 0) = x := inv_injective ((map_inv φ _).symm.trans (h 1))
  have h1 : φ (meridians 1) * (φ (meridians 0))⁻¹ = y * x⁻¹ := by
    rw [← map_inv, ← map_mul]
    exact h 3
  rw [h0] at h1
  exact ⟨h0, mul_right_cancel h1⟩

/-- The map from the presented group is bijective. -/
theorem ofPresentation_bijective : Function.Bijective ofPresentation := by
  constructor
  · have hrel : FreeGroup.lift ![a, b] relator = 1 := by
      have h : FreeGroup.lift ![a, b] = PresentedGroup.mk {relator} := by
        ext i
        fin_cases i <;> rfl
      rw [h]
      exact PresentedGroup.one_of_mem rfl
    obtain ⟨ψ, hψ⟩ := exists_hom_groupPairing (P := pairings a b) rfl fun c => by
      fin_cases c
      exacts [cycleRelator_pairings_zero a b, (cycleRelator_pairings_one a b).2 hrel]
    have h : ψ.comp ofPresentation = MonoidHom.id _ := hom_ext
      ((congrArg ψ ofPresentation_a).trans (map_meridians hψ).1)
      ((congrArg ψ ofPresentation_b).trans (map_meridians hψ).2)
    exact Function.LeftInverse.injective (DFunLike.congr_fun h)
  · intro γ
    have h : figureEightGroup ≤ (figureEightGroup.subtype.comp ofPresentation).range := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ (rfl | rfl)
      · exact ⟨a, congrArg Subtype.val ofPresentation_a⟩
      · exact ⟨b, congrArg Subtype.val ofPresentation_b⟩
    obtain ⟨g, hg⟩ := h γ.2
    exact ⟨g, Subtype.ext hg⟩

/-- **The group of the figure-eight knot**: the presented group is isomorphic to the group of
isometries of hyperbolic 3-space, by the isometries of the two meridians. -/
def groupEquiv : FigureEightGroup ≃* figureEightGroup :=
  MulEquiv.ofBijective ofPresentation ofPresentation_bijective

/-- Riley's representation sends the first meridian to its upper triangular matrix. -/
theorem rileyRepresentation_a {μ : ℂˣ} {τ : ℂ} (h : (rileyPolynomial μ).IsRoot τ) :
    rileyRepresentation μ τ h a = RileyForm.firstMeridian μ :=
  PresentedGroup.toGroup.of _

/-- Riley's representation sends the second meridian to its lower triangular matrix. -/
theorem rileyRepresentation_b {μ : ℂˣ} {τ : ℂ} (h : (rileyPolynomial μ).IsRoot τ) :
    rileyRepresentation μ τ h b = RileyForm.secondMeridian μ τ :=
  PresentedGroup.toGroup.of _

/-- **The holonomy is Riley's representation.**  For every Riley pair `P` the homomorphism of the
proofs sends an element of the group of the knot to the Möbius transformation of its matrix under
the official representation with the same parameters. -/
theorem holonomy_groupEquiv {P : Parameters} (hu : P.root ≠ 0) (h0 : P.eigen ≠ 0)
    (h : (rileyPolynomial (Units.mk0 P.eigen h0)).IsRoot P.root) (g : FigureEightGroup) :
    P.holonomy (groupEquiv g) = Hyperbolic.isometryGroupEquiv
      (Hyperbolic.moebius (rileyRepresentation (Units.mk0 P.eigen h0) P.root h g)) := by
  have hP := (isRiley_iff P).2 ⟨hu, h0, h⟩
  have hm := map_meridians (φ := P.holonomy)
    (x := Canon.UpperHalfSpace3.toIsometryEquiv P.meridianMatrix)
    (y := Canon.UpperHalfSpace3.toIsometryEquiv P.secondMeridianMatrix) fun f =>
      (Parameters.holonomy_groupPairing hP f).trans (map_pairings _ _ _ f)
  rw [meridianMatrix_eq P h0, secondMeridianMatrix_eq P h0, ← Hyperbolic.isometryGroupEquiv_moebius,
    ← Hyperbolic.isometryGroupEquiv_moebius] at hm
  refine DFunLike.congr_fun (f := P.holonomy.comp ofPresentation)
    (g := (Hyperbolic.isometryGroupEquiv.toMonoidHom.comp Hyperbolic.moebius).comp
      (rileyRepresentation (Units.mk0 P.eigen h0) P.root h)) (hom_ext ?_ ?_) g
  · exact (congrArg P.holonomy ofPresentation_a).trans (hm.1.trans (congrArg _ (congrArg _
      (rileyRepresentation_a h).symm)))
  · exact (congrArg P.holonomy ofPresentation_b).trans (hm.2.trans (congrArg _ (congrArg _
      (rileyRepresentation_b h).symm)))

/-- At a root zero, where the matrices are upper triangular, the two differ: the proofs take the
trivial homomorphism there. -/
theorem holonomy_groupEquiv_iff {P : Parameters} (h0 : P.eigen ≠ 0)
    (h : (rileyPolynomial (Units.mk0 P.eigen h0)).IsRoot P.root) :
    (∀ g, P.holonomy (groupEquiv g) = Hyperbolic.isometryGroupEquiv
      (Hyperbolic.moebius (rileyRepresentation (Units.mk0 P.eigen h0) P.root h g))) ↔
        P.root ≠ 0 := by
  refine ⟨fun H hu => ?_, fun hu => holonomy_groupEquiv hu h0 h⟩
  have hP : P.holonomy = 1 := dif_neg fun hP => hP.root_ne_zero hu
  have h1 := H a
  rw [hP, MonoidHom.one_apply, eq_comm, map_eq_one_iff _ (MulEquiv.injective _),
    ← map_one Hyperbolic.moebius] at h1
  rw [rileyRepresentation_a] at h1
  rcases Hyperbolic.eq_or_eq_neg_of_moebius_eq h1 with h2 | h2 <;>
  · have h3 := congrArg (fun A : SL(2, ℂ) => A 0 1) h2
    simp [RileyForm.firstMeridian] at h3

end Published2.Links.FigureEight

end
