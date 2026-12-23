/-
Lemmas only: the groups of selected generators do not depend on paths or data.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.RegularPaths
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedComplex
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedGroups

/-!
# One diagram, any data, selected generators

On a set of generators closed under the hat classes the signed hat complex is the part of the
matrix of all counts.  The continuation map of a regular family has units on the diagonal and its
other entries lower a weight, so its part gives one homology at both ends; hence a selected set of
generators has one group for all paths and data.

## Main results

* `FarFloer.Sutured.signedCount_isHatClass_eq_orbitCount`: counts of hat classes and of orbits.
* `FarFloer.Sutured.nonempty_hatGroupOn_equiv_restrict`: the part of the matrix of counts.
* `FarFloer.Sutured.hasSelectedPartners_self`: independence of paths and data.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Based
open FarFloer.Signs (HatOrbit HatMember RegularJoining orbitCount weightedDifferential memberSign
  restrictPaths)

noncomputable section

namespace FarFloer.Sutured

variable {D : BasedDiagram} {A : AnalyticData D}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (õ : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The entries of the weighted differential are the counts. -/
theorem weightedDifferential_single (x y : D.Generator) :
    weightedDifferential õ (fun _ _ _ => 1) J (Finsupp.single x 1) y =
      orbitCount õ (fun _ _ _ => 1) J x y := by
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  simp [FarFloer.finsum_single_apply]

/-- A set closed under the hat classes is closed under the matrix of counts. -/
theorem IsClassClosed.isClosedUnder {S : Set D.Generator} (hS : IsClassClosed S) :
    IsClosedUnder (weightedDifferential õ (fun _ _ _ => 1) J) S := fun x y hxy => by
  rw [weightedDifferential_single] at hxy
  by_contra h
  have : IsEmpty (HatOrbit J x y) := ⟨fun t => h (hS x y t.1.1 (isHatClass_iff_avoids.2 t.1.2))⟩
  exact hxy (finsum_of_isEmpty _)

/-- **The count of hat classes is the count of orbits**, for a system that gives the discs of the
path the signs of the first. -/
theorem signedCount_isHatClass_eq_orbitCount (o : Systems A)
    (h : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      õ.diskSign J φ O = o.diskSign J φ O)
    (hfin : ∀ x y, Finite (HatOrbit J x y)) (x y : D.Generator) :
    o.signedCount J x y (IsHatClass D x y) = orbitCount õ (fun _ _ _ => 1) J x y := by
  let E : (Σ φ : {φ // IsHatClass D x y φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (Based.TR.lowerTorus D)
        (Based.TR.upperTorus D) x.1 y.1 φ.1)) ≃ HatOrbit J x y :=
    { toFun := fun t => ⟨⟨t.1.1, isHatClass_iff_avoids.1 t.1.2⟩, t.2⟩
      invFun := fun t => ⟨⟨t.1.1, isHatClass_iff_avoids.2 t.1.2⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := hfin x y
  rw [Signs.signedCount_eq_finsum o (Finite.of_equiv _ E.symm)]
  refine finsum_eq_of_bijective E E.bijective fun t => ?_
  rw [Units.val_one, one_mul]
  exact (h x y t.1.1 t.2.1).symm

/-- **The part of the matrix of counts.**  When a second system gives the discs of the path the
signs of the first, the group of a set of generators is the homology of the part of the matrix of
counts of the second on the set. -/
theorem nonempty_hatGroupOn_equiv_restrict (o : Systems A) (S : Set D.Generator)
    (h : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      õ.diskSign J φ O = o.diskSign J φ O)
    (hfin : ∀ x y, Finite (HatOrbit J x y)) :
    Nonempty (hatGroupOn o J S ≃+ FarFloer.CyclesModBoundaries
      (restrictMap S S (weightedDifferential õ (fun _ _ _ => 1) J))) := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have := Fintype.ofFinite ↥S
  have hcount := signedCount_isHatClass_eq_orbitCount õ o h hfin
  have hd : o.signedDifferential J (IsHatClass D) S =
      restrictMap S S (weightedDifferential õ (fun _ _ _ => 1) J) := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, restrictMap_single,
      CoherentOrientation.signedDifferential,
      Finsupp.linearCombination_single, one_smul, FarFloer.finsum_single_apply, hcount]
  unfold hatGroupOn CoherentOrientation.signedHomology
  rw [hd]
  exact ⟨AddEquiv.refl _⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **A regular family gives one homology of the selected parts at its two ends.** -/
theorem nonempty_restrict_equiv_of_regularJoining (H : RegularJoining A p J₀ J₁ K)
    (h𝒥 : ∀ J, A.IsPath J → J ∈ 𝒥) {S : Set D.Generator} (hS : IsClassClosed S) :
    Nonempty (FarFloer.CyclesModBoundaries
        (restrictMap S S (weightedDifferential õ (fun _ _ _ => 1) J₀)) ≃ₗ[ℤ]
      FarFloer.CyclesModBoundaries
        (restrictMap S S (weightedDifferential õ (fun _ _ _ => 1) J₁))) := by
  classical
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have := H.finite_hatOrbit_left
  have := H.finite_hatOrbit_right
  have := H.finite_hatMember
  let k : D.Generator → D.Generator → ℤ := fun x y => ∑ᶠ t : HatMember K x y,
    memberSign (a := x) (b := y) õ K t.1.1 t.2.1
  let F : (D.Generator →₀ ℤ) →ₗ[ℤ] (D.Generator →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun x => ∑ᶠ y, Finsupp.single y (k x y)
  have hF : ∀ x y, F (Finsupp.single x 1) y = k x y := fun x y => by
    simp [F, FarFloer.finsum_single_apply]
  have hbal : ∀ x v, ∑ y, orbitCount õ (fun _ _ _ => 1) J₀ x y * k y v =
      ∑ y, k x y * orbitCount õ (fun _ _ _ => 1) J₁ y v := fun x v => by
    simp only [orbitCount, Units.val_one, one_mul, k]
    exact Signs.sum_finsum_mul_finsum_eq _ _ _ _
      (fun y (s : HatOrbit J₀ x y) (t : HatMember K y v) => juxtapose s.1.1 t.1.1)
      (fun y (s : HatMember K x y) (t : HatOrbit J₁ y v) => juxtapose s.1.1 t.1.1)
      fun χ => H.finsum_pairs_eq h𝒥 õ x v χ
  have hcomm : F ∘ₗ weightedDifferential õ (fun _ _ _ => 1) J₀ =
      weightedDifferential õ (fun _ _ _ => 1) J₁ ∘ₗ F := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [map_apply_eq_sum F, map_apply_eq_sum (weightedDifferential õ (fun _ _ _ => 1) J₁),
      Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
    simp only [hF, weightedDifferential_single]
    exact hbal x v
  obtain ⟨w, hw⟩ := H.exists_weight_lt
  refine nonempty_equiv_restrict_of_triangular hcomm (Equiv.refl _) (fun x => ?_) (fun x hx => ?_)
    (hS.isClosedUnder õ) (hS.isClosedUnder õ) fun _ => Iff.rfl
  · obtain ⟨hsub, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 (H.natCard_hatMember_self x)
    have : Unique (HatMember K x x) := ⟨⟨t⟩, fun a => Subsingleton.elim a t⟩
    rw [Equiv.refl_apply, hF]
    simp only [k]
    rw [finsum_unique]
    exact Int.isUnit_iff.2 (H.memberSign_eq_one_or h𝒥 õ _)
  · have hlt : ∀ a b, a ≠ b ∧ F (Finsupp.single a 1) (Equiv.refl _ b) ≠ 0 → w b < w a :=
      fun a b h => hw a b (by
        by_contra hne
        rw [not_nonempty_iff] at hne
        exact h.2 (by rw [Equiv.refl_apply, hF]; exact finsum_of_isEmpty _)) h.1
    have key : ∀ a b, Relation.TransGen
        (fun a b => a ≠ b ∧ F (Finsupp.single a 1) (Equiv.refl _ b) ≠ 0) a b → w b < w a := by
      intro a b hab
      induction hab with
      | single h => exact hlt _ _ h
      | tail _ h ih => exact (hlt _ _ h).trans ih
    exact lt_irrefl _ (key x x hx)

/-- **One group of selected generators at all regular paths** of a system for all tamed paths. -/
theorem nonempty_restrict_equiv_of_isHatRegular (hD : D.IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤)
    (h𝒥 : ∀ J, A.IsPath J → J ∈ 𝒥) {S : Set D.Generator} (hS : IsClassClosed S)
    (hJ₀ : A.IsPath J₀) (hJ₁ : A.IsPath J₁) (hr₀ : D.IsHatRegular p J₀)
    (hr₁ : D.IsHatRegular p J₁) :
    Nonempty (FarFloer.CyclesModBoundaries
        (restrictMap S S (weightedDifferential õ (fun _ _ _ => 1) J₀)) ≃ₗ[ℤ]
      FarFloer.CyclesModBoundaries
        (restrictMap S S (weightedDifferential õ (fun _ _ _ => 1) J₁))) := by
  obtain ⟨K, h, hK, hreg⟩ := Based.Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  exact nonempty_restrict_equiv_of_regularJoining õ (K := K)
    ⟨hD, hp, hp', h, hK, hr₀, hr₁, fun x y φ _ u hu => hreg x y φ u hu⟩ h𝒥 hS

/-- **Independence of paths and data.**  A set of generators closed under the hat classes of an
admissible based diagram has itself as partner. -/
theorem hasSelectedPartners_self (hD : D.IsAdmissible) {S : Set D.Generator}
    (hS : IsClassClosed S) : HasSelectedPartners D D S S := by
  intro A A' o'
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨õ, hõ⟩ := exists_tamed_extension o'
  set o : Systems A := restrictPaths õ (paths_subset_tamed A)
  refine ⟨o, ?_⟩
  have key : ∀ B : AnalyticData D, ∀ J J', B.IsPath J → B.IsPath J' →
      D.IsHatRegular 3 J → D.IsHatRegular 3 J' →
      Nonempty (FarFloer.CyclesModBoundaries
          (restrictMap S S (weightedDifferential õ (fun _ _ _ => 1) J)) ≃ₗ[ℤ]
        FarFloer.CyclesModBoundaries
          (restrictMap S S (weightedDifferential õ (fun _ _ _ => 1) J'))) :=
    fun B J J' hJ hJ' hr hr' => nonempty_restrict_equiv_of_isHatRegular (A := B) õ hD hp hp'
      (fun _ h => isTamedPath_of_isPath h) hS hJ hJ' hr hr'
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A'.holdsForGenericPath_isHatRegular (p := 3) hp hp')) fun J' ⟨hr', hJ'⟩ => ?_
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A.holdsForGenericPath_isHatRegular (p := 3) hp hp')) fun J ⟨hr, hJ⟩ => ?_
  obtain ⟨e'⟩ := nonempty_hatGroupOn_equiv_restrict õ o' S (hõ J' hJ')
    (Signs.finite_hatOrbit A' hp hp' hD hJ' hr')
  obtain ⟨e⟩ := nonempty_hatGroupOn_equiv_restrict õ o S
    (fun x y φ O => Signs.diskSign_eq_of_sign_eq (o := o) hJ (paths_subset_tamed A hJ)
      (fun _ _ _ _ => rfl) O)
    (Signs.finite_hatOrbit A hp hp' hD hJ hr)
  obtain ⟨L, hL', hL, hLr⟩ := A'.exists_common_path A _
    fun A'' _ => A''.holdsForGenericPath_isHatRegular (p := 3) hp hp'
  exact ⟨((e'.trans (key A' J' L hJ' hL' hr' hLr).some.toAddEquiv).trans
    (key A L J hL hJ hLr hr).some.toAddEquiv).trans e.symm⟩

end FarFloer.Sutured

end
