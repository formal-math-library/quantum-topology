/-
Split stabilisations keep the groups of selected generators.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SamePaths
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.SelectedPair

/-!
# Selected partners of a split stabilisation

On an admissible based diagram the group of a closed set of generators does not depend on the
regular path or the data, once the system is continued to all tamed paths.  So selected partners
follow from one pair of regular paths, and a split stabilisation gives selected partners for every
closed set of generators and the set of their images with the new crossing.

## Main results

* `FarFloer.Sutured.nonempty_hatGroupOn_equiv_of_extension`: one extension, any data and paths.
* `FarFloer.Sutured.hasSelectedPartners_of_regular_pair`: partners from one pair of paths.
* `FarFloer.Sutured.hasSelectedPartners_of_split`: split stabilisations.
* `FarFloer.Sutured.hasSelectedPartners_of_split_points`: the same, with the points of the tuples.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Based
open FarFloer.Signs (restrictPaths)

noncomputable section

namespace FarFloer.Sutured

/-- **One extension, any data and paths**: systems of two choices of data that give the discs the
signs of one system for all tamed paths have the same groups of a closed set at regular paths. -/
theorem nonempty_hatGroupOn_equiv_of_extension {D : BasedDiagram} (hD : D.IsAdmissible)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {A A₂ : AnalyticData D} (o : Systems A)
    (o₂ : Systems A₂)
    (õ : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {J J₂ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hJ₂ : A₂.IsPath J₂) (hr : D.IsHatRegular p J) (hr₂ : D.IsHatRegular p J₂)
    (hõ : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      õ.diskSign J φ O = o.diskSign J φ O)
    (hõ₂ : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y)
      (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      õ.diskSign J₂ φ O = o₂.diskSign J₂ φ O)
    {S : Set D.Generator} (hS : IsClassClosed S) :
    Nonempty (hatGroupOn o J S ≃+ hatGroupOn o₂ J₂ S) := by
  have key : ∀ A' : AnalyticData D, ∀ K K', A'.IsPath K → A'.IsPath K' →
      D.IsHatRegular p K → D.IsHatRegular p K' →
      Nonempty (FarFloer.CyclesModBoundaries
          (restrictMap S S (Signs.weightedDifferential õ (fun _ _ _ => 1) K)) ≃ₗ[ℤ]
        FarFloer.CyclesModBoundaries
          (restrictMap S S (Signs.weightedDifferential õ (fun _ _ _ => 1) K'))) :=
    fun A' K K' hK hK' hk hk' => nonempty_restrict_equiv_of_isHatRegular (A := A') õ hD hp hp'
      (fun _ h => isTamedPath_of_isPath h) hS hK hK' hk hk'
  obtain ⟨e⟩ :=
    nonempty_hatGroupOn_equiv_restrict õ o S hõ (Signs.finite_hatOrbit A hp hp' hD hJ hr)
  obtain ⟨e₂⟩ :=
    nonempty_hatGroupOn_equiv_restrict õ o₂ S hõ₂ (Signs.finite_hatOrbit A₂ hp hp' hD hJ₂ hr₂)
  obtain ⟨L, hL, hL₂, hLr⟩ := A.exists_common_path A₂ _
    fun A'' _ => A''.holdsForGenericPath_isHatRegular (p := p) hp hp'
  exact ⟨((e.trans (key A J L hJ hL hr hLr).some.toAddEquiv).trans
    (key A₂ L J₂ hL₂ hJ₂ hLr hr₂).some.toAddEquiv).trans e₂.symm⟩

/-- **Partners from one pair of paths.**  When for one choice of data and one pair of regular
paths every system of the second diagram has one on the first with the same group of the selected
generators, these have selected partners. -/
theorem hasSelectedPartners_of_regular_pair {P Q : BasedDiagram} (hP : P.IsAdmissible)
    (hQ : Q.IsAdmissible) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {A₁ : AnalyticData P} {A₁' : AnalyticData Q}
    {L : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    {L' : EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d)}
    (hL : A₁.IsPath L) (hL' : A₁'.IsPath L') (hr : P.IsHatRegular p L) (hr' : Q.IsHatRegular p L')
    {S : Set P.Generator} {S' : Set Q.Generator} (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (h : ∀ o' : Systems A₁', ∃ o : Systems A₁,
      Nonempty (hatGroupOn o' L' S' ≃+ hatGroupOn o L S)) :
    HasSelectedPartners P Q S S' := by
  intro A A' o'
  obtain ⟨õ', hõ'⟩ := exists_tamed_extension o'
  obtain ⟨o₁, ⟨e⟩⟩ := h (restrictPaths õ' (paths_subset_tamed A₁'))
  obtain ⟨õ, hõ⟩ := exists_tamed_extension o₁
  refine ⟨restrictPaths õ (paths_subset_tamed A), ?_⟩
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A'.holdsForGenericPath_isHatRegular (p := p) hp hp')) fun J' ⟨hJ'r, hJ'⟩ => ?_
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A.holdsForGenericPath_isHatRegular (p := p) hp hp')) fun J ⟨hJr, hJ⟩ => ?_
  obtain ⟨e₁⟩ := nonempty_hatGroupOn_equiv_of_extension hQ hp hp' o'
    (restrictPaths õ' (paths_subset_tamed A₁')) õ' hJ' hL' hJ'r hr' (hõ' J' hJ')
    (fun x y φ O => Signs.diskSign_eq_of_sign_eq (o := restrictPaths õ' (paths_subset_tamed A₁'))
      hL' (paths_subset_tamed A₁' hL') (fun _ _ _ _ => rfl) O) hS'
  obtain ⟨e₂⟩ := nonempty_hatGroupOn_equiv_of_extension hP hp hp' o₁
    (restrictPaths õ (paths_subset_tamed A)) õ hL hJ hr hJr (hõ L hL)
    (fun x y φ O => Signs.diskSign_eq_of_sign_eq (o := restrictPaths õ (paths_subset_tamed A))
      hJ (paths_subset_tamed A hJ) (fun _ _ _ _ => rfl) O) hS
  exact ⟨(e₁.trans e).trans e₂⟩

/-- **Split stabilisations.**  Closed sets of generators that correspond by adding the new
crossing have selected partners in both directions. -/
theorem hasSelectedPartners_of_split {B B' : BasedDiagram}
    {f : OpenPartialHomeomorph B.Surface B'.Surface} {W : Set B'.Surface}
    {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
    (h : IsSplitStabilisation B B' f W σ τ c K) (hB : B.IsAdmissible) (hB' : B'.IsAdmissible)
    {S : Set B.Generator} {S' : Set (B'.recount (IsSplitStabilisation.d_eq σ)).Generator}
    (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (he : ∀ x, x ∈ S ↔ h.generatorEquiv x ∈ S') :
    HasSelectedPartners B (B'.recount (IsSplitStabilisation.d_eq σ)) S S' ∧
      HasSelectedPartners (B'.recount (IsSplitStabilisation.d_eq σ)) B S' S := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hD' : (B'.recount (IsSplitStabilisation.d_eq σ)).IsAdmissible := by rwa [B'.recount_eq]
  have himg : h.generatorEquiv '' S = S' := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := h.generatorEquiv.surjective y
    rw [h.generatorEquiv.injective.mem_set_image, he]
  obtain ⟨A, A', J, J', hJ, hJ', hr, hr', hto, hfrom⟩ :=
    exists_selected_split_pair h hB hp hp'
  refine ⟨hasSelectedPartners_of_regular_pair hB hD' hp hp' hJ hJ' hr hr' hS hS' fun o' => ?_,
    hasSelectedPartners_of_regular_pair hD' hB hp hp' hJ' hJ hr' hr hS' hS fun o => ?_⟩
  · obtain ⟨o, ho⟩ := hfrom o'
    obtain ⟨e⟩ := ho S
    rw [himg] at e
    exact ⟨o, ⟨e.symm⟩⟩
  · obtain ⟨o', ho'⟩ := hto o
    obtain ⟨e⟩ := ho' S
    rw [himg] at e
    exact ⟨o', ⟨e⟩⟩

/-- **The number of circles renamed.**  A set of generators read on a diagram with the number of
circles renamed has the same partners. -/
theorem exists_recount_selection (P : BasedDiagram) {n : ℕ} (h : P.d = n) (S : Set P.Generator) :
    ∃ S₁ : Set (P.recount h).Generator,
      (∀ (x : P.Generator) (y : (P.recount h).Generator),
        points x.1 = points y.1 → (x ∈ S ↔ y ∈ S₁)) ∧
      (IsClassClosed S → IsClassClosed S₁) ∧
      ∀ Q (U : Set Q.Generator),
        (HasSelectedPartners (P.recount h) Q S₁ U → HasSelectedPartners P Q S U) ∧
          (HasSelectedPartners Q (P.recount h) U S₁ → HasSelectedPartners Q P U S) := by
  subst h
  refine ⟨S, fun x y hxy => ?_, id, fun Q U => ⟨id, id⟩⟩
  obtain rfl : x = y := Subtype.ext (Sym.coe_injective hxy)
  exact Iff.rfl

/-- **Split stabilisations, read by points.**  Closed sets of generators that correspond under
adding the new crossing to the image points have selected partners in both directions. -/
theorem hasSelectedPartners_of_split_points {B B' : BasedDiagram}
    {f : OpenPartialHomeomorph B.Surface B'.Surface} {W : Set B'.Surface}
    {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
    (h : IsSplitStabilisation B B' f W σ τ c K) (hB : B.IsAdmissible) (hB' : B'.IsAdmissible)
    {S : Set B.Generator} {S' : Set B'.Generator} (hS : IsClassClosed S) (hS' : IsClassClosed S')
    (he : ∀ (x : B.Generator) (y : B'.Generator),
      points y.1 = points (Stab.gluePoint f (x.1, c)) → (x ∈ S ↔ y ∈ S')) :
    HasSelectedPartners B B' S S' ∧ HasSelectedPartners B' B S' S := by
  obtain ⟨S₁, hpts, hclosed, hsame⟩ :=
    exists_recount_selection B' (IsSplitStabilisation.d_eq σ) S'
  obtain ⟨h₁, h₂⟩ := hasSelectedPartners_of_split h hB hB' hS (hclosed hS') fun x => by
    obtain ⟨y, hy⟩ : ∃ y : B'.Generator, points y.1 = points (Stab.gluePoint f (x.1, c)) := by
      suffices ∀ {n : ℕ} (hn : B'.d = n) (z : (B'.recount hn).Generator),
          ∃ y : B'.Generator, points y.1 = points z.1 from this _ (h.generatorEquiv x)
      intro n hn z
      subst hn
      exact ⟨z, rfl⟩
    exact (he x y hy).trans (hpts y (h.generatorEquiv x) hy)
  exact ⟨(hsame B S).2 h₁, (hsame B S).1 h₂⟩

end FarFloer.Sutured

end
