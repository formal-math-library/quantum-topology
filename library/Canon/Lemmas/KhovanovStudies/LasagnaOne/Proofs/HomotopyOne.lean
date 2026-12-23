/-
With one pigment all foam complexes of uncoloured diagrams are homotopy equivalent.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.OnePigmentMaps
import Canon.Lemmas.FoamCategories.Lasagna.ChainMapLink
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Proofs.Value
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# The homotopy type of the foam complex with one pigment

With one pigment the complex of an uncoloured diagram is the state space of its oriented resolution,
which is free of rank one over the polynomials in one variable, with a generator of degree zero.  So
any two such diagrams have homotopy equivalent complexes, whatever their links are.

* `KhovanovStudies.LasagnaOne.isSymDegree_statePoly`: the polynomial of a state has its degree.
* `KhovanovStudies.LasagnaOne.exists_generator`: the generator.
* `GlFoam.gradedHomotopyEquivalent_one`: the equivalence.
-/

open GlFoam GlFoam.FoamBetween GlFoam.Triangulation FoamCat
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.OnePigment

namespace KhovanovStudies.LasagnaOne

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D : DrawnDiagram} (hD : D.IsUncoloured)

/-- A sign is the value of a polynomial of degree zero. -/
theorem exists_isSymDegree_neg_one_zpow (n : ℤ) :
    ∃ s : SymPoly 1 ℤ, IsSymDegree s 0 ∧ toFraction s.1 = (-1) ^ n := by
  rcases Int.even_or_odd n with h | h
  · exact ⟨1, .one, by rw [OneMemClass.coe_one, map_one, h.neg_one_zpow]⟩
  · exact ⟨-1, IsSymDegree.one.neg, by
      rw [NegMemClass.coe_neg, OneMemClass.coe_one, map_neg, map_one, h.neg_one_zpow]⟩

/-- A polynomial of degree `j` takes states of degree zero to degree `j`. -/
theorem smul_mem_part_of_isSymDegree {Γ : PlaneWeb} {q : SymPoly 1 ℤ} {j : ℤ}
    (hq : IsSymDegree q j) {w : StateSpace 1 ℤ Γ} (hw : w ∈ StateSpace.part 1 ℤ Γ 0) :
    q • w ∈ StateSpace.part 1 ℤ Γ j := by
  rcases hq.eq_zero_or_isHomogeneous with rfl | ⟨m, rfl, h⟩
  · rw [zero_smul]
    exact zero_mem _
  · have := StateSpace.smul_mem_part 1 ℤ h hw
    rwa [zero_add] at this

/-- Between two modules with a coordinate, one of them injective, the maps that keep the coordinate
undo each other. -/
theorem smulRight_comp_smulRight {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {P : V →ₗ[R] R} {Q : W →ₗ[R] R} (hP : Function.Injective P)
    {v : V} {w : W} (hv : P v = 1) (hw : Q w = 1) :
    (Q.smulRight v).comp (P.smulRight w) = LinearMap.id :=
  LinearMap.ext fun u => hP (by simp [hv, hw])

/-- The value of a foam into a web, in the factor of the web, is a polynomial of the degree of the
foam. -/
theorem exists_isSymDegree_colourVector {Γ : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (hF : F.toDecoratedFoam.IsHomogeneous)
    (hfill : IsFillable (monochrome (Γ := Γ) (0 : Fin 1))) :
    ∃ q : SymPoly 1 ℤ, IsSymDegree q (F.toDecoratedFoam.degree 1) ∧
      toFraction q.1 = colourVector 1 F (monochrome 0) * (rootGauge Γ (0 : Fin 1))⁻¹ := by
  classical
  by_cases hthin : ∀ f, F.thickness f = 1
  swap
  · exact ⟨0, .zero _, by
      rw [ZeroMemClass.coe_zero, map_zero, colourVector_eq_zero_of_thick F hthin, zero_mul]⟩
  obtain ⟨s, hs, e⟩ := exists_isSymDegree_neg_one_zpow
    ((eulerChar F.vertex Finset.univ + Γ.circlesOf Finset.univ) / 2)
  have hq : IsSymDegree (⟨F.numerator (singleColouring (N := 1) hthin 0), isSymmetric_one _⟩ :
      SymPoly 1 ℤ) (F.toDecoratedFoam.degree 1) := by
    let : Fintype (Facet F.vertex) := Fintype.ofFinite _
    have h := F.toDecoratedFoam.numerator_isHomogeneous hF (singleColouring (N := 1) hthin 0)
    have h' := IsSymDegree.of_isHomogeneous (x := ⟨_, isSymmetric_one _⟩) h
    rwa [finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.mul_sum, ← finsum_eq_sum_of_fintype,
      ← zero_add (∑ᶠ _, _), ← degree_eq_zero_of_thin F hthin] at h'
  have h := hq.mul hs
  rw [add_zero] at h
  refine ⟨_, h, ?_⟩
  have n0 := rootGauge_ne_zero hfill
  rw [colourVector_monochrome_of_thin F hthin hfill, MulMemClass.coe_mul, map_mul, e]
  field_simp

/-- The polynomial of a chain depends only on its state at the oriented resolution. -/
theorem chainPoly_eq_of_apply_eq {x y : D.Chain 1 ℤ 0}
    (h : x (orientedIndex D) = y (orientedIndex D)) : chainPoly hD x = chainPoly hD y := by
  refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) (RatFunInt 1) ?_)
  refine (algebraMap_chainPoly hD x).trans (Eq.trans ?_ (algebraMap_chainPoly hD y).symm)
  exact congrArg (fun v => stateVector 1 D (orientedState D) v (monochrome 0) *
    (rootGauge (D.resolution (orientedState D)) (0 : Fin 1))⁻¹) h

/-- The states of the resolutions of homological degree zero. -/
abbrev ZeroState (D : DrawnDiagram) (r : {r : D.State // D.stateDegree r = 0}) : Type :=
  StateSpace 1 ℤ (D.resolution r.1)

open Classical in
/-- A state of the oriented resolution, as a chain. -/
noncomputable def orientedChain (D : DrawnDiagram) :
    StateSpace 1 ℤ (D.resolution fun _ => 0) →ₗ[SymPoly 1 ℤ] D.Chain 1 ℤ 0 :=
  LinearMap.single (SymPoly 1 ℤ) (ZeroState D) (orientedIndex D)

open Classical in
/-- Its value. -/
theorem orientedChain_apply (v : StateSpace 1 ℤ (D.resolution fun _ => 0)) :
    orientedChain D v (orientedIndex D) = v :=
  Pi.single_eq_same (M := ZeroState D) (orientedIndex D) v

/-- The polynomial of a state of the oriented resolution. -/
noncomputable def statePoly :
    StateSpace 1 ℤ (D.resolution fun _ => 0) →ₗ[SymPoly 1 ℤ] SymPoly 1 ℤ :=
  (chainPoly hD).comp (orientedChain D)

/-- The polynomial of a chain is that of its state at the oriented resolution. -/
theorem statePoly_apply (x : D.Chain 1 ℤ 0) : statePoly hD (x (orientedIndex D)) = chainPoly hD x :=
  chainPoly_eq_of_apply_eq hD (orientedChain_apply _)

/-- The polynomial of a foam has the degree of the foam, the variable having degree two. -/
theorem isSymDegree_statePoly_foamClass (F : FoamBetween PlaneWeb.empty (D.resolution fun _ => 0))
    (hF : F.toDecoratedFoam.IsHomogeneous) :
    IsSymDegree (statePoly hD (StateSpace.foamClass 1 ℤ F)) (F.toDecoratedFoam.degree 1) := by
  obtain ⟨q, hq, e⟩ := exists_isSymDegree_colourVector F hF (isFillable_monochrome (N := 1) hD 0)
  convert hq
  refine Subtype.ext (IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) (RatFunInt 1) ?_)
  refine (algebraMap_chainPoly hD _).trans (Eq.trans ?_ e.symm)
  show stateVector 1 D (orientedState D) (orientedChain D _ (orientedIndex D)) (monochrome 0) * _ =
    _
  rw [orientedChain_apply]
  exact congrArg (fun w : ColourFunction 1 _ => w (monochrome 0) * _) (stateVector_foamClass F)

/-- The polynomial of a state of degree `j` has degree `j`. -/
theorem isSymDegree_statePoly {j : ℤ} {v : StateSpace 1 ℤ (D.resolution fun _ => 0)}
    (hv : v ∈ StateSpace.part 1 ℤ (D.resolution fun _ => 0) j) :
    IsSymDegree (statePoly hD v) j := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨p, d, F, hp, hF, rfl, rfl⟩ := hv
    rw [map_smul]
    exact (IsSymDegree.of_isHomogeneous hp).mul (isSymDegree_statePoly_foamClass hD F hF)
  | zero => rw [map_zero]; exact .zero _
  | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
  | smul m a _ ha =>
    rw [map_zsmul]
    exact fun s hs => ha s (MvPolynomial.support_smul hs)

/-- **A generator:** a state of degree zero with polynomial one. -/
theorem exists_generator :
    ∃ v ∈ StateSpace.part 1 ℤ (D.resolution fun _ => 0) 0, statePoly hD v = 1 := by
  have h : ∀ v : StateSpace 1 ℤ (D.resolution fun _ => 0),
      ∃ w ∈ StateSpace.part 1 ℤ (D.resolution fun _ => 0) 0,
        MvPolynomial.constantCoeff (statePoly hD w).1 =
          MvPolynomial.constantCoeff (statePoly hD v).1 := fun v => by
    induction (StateSpace.iSup_part 1 ℤ (D.resolution fun _ => 0)).ge
      (Submodule.mem_top (x := v)) using Submodule.iSup_induction' with
    | mem j v hv =>
      rcases eq_or_ne j 0 with rfl | hj
      · exact ⟨v, hv, rfl⟩
      · exact ⟨0, zero_mem _, by
          rw [(isSymDegree_statePoly hD hv).constantCoeff_eq_zero hj, map_zero]
          exact map_zero _⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add v v' _ _ hv hv' =>
      obtain ⟨w, hw, e⟩ := hv
      obtain ⟨w', hw', e'⟩ := hv'
      exact ⟨w + w', add_mem hw hw', by
        rw [map_add, map_add, AddMemClass.coe_add, AddMemClass.coe_add, map_add, map_add, e, e']⟩
  obtain ⟨x, hx⟩ := (bijective_chainPoly hD).2 1
  obtain ⟨w, hw, e⟩ := h (x (orientedIndex D))
  refine ⟨w, hw, (isSymDegree_statePoly hD hw).eq_algebraMap.trans ?_⟩
  rw [e, statePoly_apply, hx, OneMemClass.coe_one, map_one, map_one]

/-- A state is determined by its polynomial. -/
theorem statePoly_injective : Function.Injective (statePoly hD) := fun v w h => by
  have := congrFun ((bijective_chainPoly hD).1 h) (orientedIndex D)
  rwa [orientedChain_apply, orientedChain_apply] at this

end KhovanovStudies.LasagnaOne

namespace GlFoam

open KhovanovStudies.LasagnaOne

set_option maxSynthPendingDepth 3

/-- **With one pigment all uncoloured diagrams have one complex up to homotopy.** -/
theorem gradedHomotopyEquivalent_one {D D' : DrawnDiagram} (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) : DrawnDiagram.GradedHomotopyEquivalent 1 ℤ D D' := by
  obtain ⟨v, hv, e⟩ := exists_generator hD
  obtain ⟨w, hw, e'⟩ := exists_generator hD'
  obtain ⟨F, G, h, -⟩ := exists_isHomotopyInverse_of_inverse hD hD'
    (φ := (statePoly hD).smulRight w) (ψ := (statePoly hD').smulRight v)
    (fun _ _ hx => smul_mem_part_of_isSymDegree (isSymDegree_statePoly hD hx) hw)
    (fun _ _ hx => smul_mem_part_of_isSymDegree (isSymDegree_statePoly hD' hx) hv)
    (smulRight_comp_smulRight (statePoly_injective hD) e e')
    (smulRight_comp_smulRight (statePoly_injective hD') e' e)
  exact GradedChainMap.exists_isHomotopyInverse_iff.1 ⟨F, G, h⟩

end GlFoam
