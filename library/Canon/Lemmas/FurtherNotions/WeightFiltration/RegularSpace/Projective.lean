/-
Projective varieties as spaces with regular maps.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.SmoothCover
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Hypercovering
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.WeightPolynomial
import Canon.Lemmas.FurtherNotions.WeightFiltration.Vanishing

/-!
# The regular space of a projective variety

The weight filtration of the regular maps to a projective variety `Z` is the vanishing filtration.

## Main definitions

* `FurtherNotions.WeightFiltration.regularSpace`: the regular maps to a projective variety.

## Main results

* `FurtherNotions.WeightFiltration.weightFiltration_regularSpace`
-/

open AlgebraicTopology FurtherTheory Module Module.Grassmannian Topology

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- The regular maps to a projective variety. -/
def regularSpace (hZ : IsZariskiClosedPair Z) : RegularSpace Z where
  IsRegular ε := IsRegularPairMap _ _ ε ∧ Continuous ε
  continuous := And.right
  comp hε hf := ⟨isRegularPairMap_comp hε.1 hf, hε.2.comp (continuous_of_isRegularPairMap hf)⟩
  isRegular_sumElim hε hε' :=
    ⟨isRegularPairMap_sumElim hε.1 hε'.1, continuous_sumElim hε.2 hε'.2⟩
  isClosedLocus_eq i j _ _ hε hε' := isClosedLocus_eq i j hε.1 hε'.1
  exists_surjective := by
    obtain ⟨S, g, hg, hcg, hsurj⟩ := exists_smoothCover hZ
    exact ⟨S, g, ⟨hg, hcg⟩, hsurj⟩
  exists_homeomorph := hZ.exists_homeomorph_zeroSet (finBasis ℂ V)

/-- The weight filtration of the regular space of `Z` has the same members as the vanishing
filtration. -/
theorem mem_weightFiltration_regularSpace (hZ : IsZariskiClosedPair Z) {i k : ℕ}
    {c : singularCohomologyB ℚ Z ℚ i} :
    c ∈ (regularSpace hZ).weightFiltration i k ↔ c ∈ vanishingFiltration Z hZ i k := by
  rw [RegularSpace.mem_weightFiltration]
  simp only [vanishingFiltration, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall₂_congr fun r _ => ⟨fun h D => ?_, fun h D ε hε => ?_⟩
  · let D' : SmoothTruncation pointPair r :=
      { obj := D.obj
        face := D.face
        isRegular_face := D.isRegular_face
        continuous_face := D.continuous_face
        face_face := D.face_face
        toBase := fun _ _ => point
        isRegular_toBase := fun _ => isRegularPairMap_pointPair _
        continuous_toBase := fun _ => continuous_const
        toBase_face := fun _ _ _ _ => rfl }
    have hε := congrArg (singularCohomologyB.map ℚ ℚ i) (realisationMap_levelAugmentation D)
    exact (LinearMap.congr_fun hε c).symm.trans
      (h D' (levelAugmentation D) fun _ => ⟨D.isRegular_toBase _, D.continuous_toBase _⟩)
  · have hreg : ∀ p (hp : p < r), IsRegularPairMap _ _ (ε.toBase p hp) := by
      intro p
      induction p with
      | zero => exact fun h0 => (hε h0).1
      | succ p ih =>
        intro hp
        have := isRegularPairMap_comp (ih (Nat.lt_of_succ_lt hp)) (D.isRegular_face p hp 0)
        exact this
    let D' : SmoothTruncation Z r :=
      { obj := D.obj
        face := D.face
        isRegular_face := D.isRegular_face
        continuous_face := D.continuous_face
        face_face := D.face_face
        toBase := fun p => ε.toBase p.1 p.2
        isRegular_toBase := fun p => hreg p.1 p.2
        continuous_toBase := fun p => (ε.toBase p.1 p.2).continuous
        toBase_face := ε.toBase_face }
    have hε : ε.realisationMap = D'.realisationMap := by
      ext u : 1
      exact Quot.inductionOn u fun u => rfl
    exact (LinearMap.congr_fun (congrArg (singularCohomologyB.map ℚ ℚ i) hε) c).trans (h D')

/-- The weight filtration of the regular space of `Z` is the vanishing filtration. -/
theorem weightFiltration_regularSpace (hZ : IsZariskiClosedPair Z) :
    (regularSpace hZ).weightFiltration = vanishingFiltration Z hZ := by
  funext i
  have h : ((regularSpace hZ).weightFiltration i).toFun = (vanishingFiltration Z hZ i).toFun :=
    funext fun k => Submodule.ext fun c => mem_weightFiltration_regularSpace hZ
  generalize (regularSpace hZ).weightFiltration i = F at h
  generalize vanishingFiltration Z hZ i = G at h
  cases F
  cases G
  congr

end FurtherNotions.WeightFiltration
