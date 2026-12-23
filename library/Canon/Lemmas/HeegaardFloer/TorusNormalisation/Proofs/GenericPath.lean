/-
The absolute Maslov grading of a diagram of a link in the three-sphere, by the homology of a torus.
-/
import Canon.Lemmas.ComparisonTheorems.LinkGrading.GradingOfEquivalence
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.GridModel
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.Joined
import Canon.Lemmas.HeegaardFloer.TorusNormalisation.HatHomology

/-!
# The homology of the disks that miss the basepoints

Let an admissible diagram of a link in the three-sphere have `n + 1` pairs of basepoints, and let
the path of almost complex structures be generic.  Then the complex that counts the disks missing
every basepoint `w_i` has the homology of the torus `T^n`, up to a shift.  So the Maslov grading of
the generators may be normalised by this homology, as by Manolescu, Ozsváth and Sarkar, instead of
by the top class of the homology over `F₂[U_1, …, U_{n+1}]`.

## Main results

* `HeegaardFloer.TorusNormalisation.holdsForGenericPath_exists_hasTorusHomology`.
* `HeegaardFloer.TorusNormalisation.holdsForGenericPath_isGrading_iff`: the two normalisations.
-/

open Set Function FloerAnalysis FloerAnalysis.Link Metric

open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.TorusNormalisation

open ComparisonTheorems.LinkGrading MaslovNormalisation

variable {n r : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
  {comp : Fin (n + 1) → Fin r}

/-- **With circles** the disks that miss the basepoints give the homology of a torus, for a generic
path. -/
theorem holdsForGenericPath_of_linkPointed (hsurj : Surjective comp) {P : LinkPointed (n + 1)}
    (hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L comp) (hadm : P.D.IsAdmissible)
    (A : NearlySymmetricData P.D)
    (hA : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper))) :
    A.HoldsForGenericPath fun J =>
      (∀ c, minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J
        (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J c) = 0) ∧
      ∀ M : P.D.Generator → ℤ, (∀ (x y : P.D.Generator)
        (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ)
        (nw : Fin (n + 1) → ℤ),
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
          (P.w i) φ (nw i)) → M x - M y = maslovDifference μ nw) →
        ∃ s, HasTorusHomology (hatFloerDifferential SymmetricProductSpace.mk (range ∘ P.D.lower)
          (range ∘ P.D.upper) P.w P.w J) M n s := by
  obtain ⟨U, hU, hd, h⟩ := holdsForGenericPath_exists_gridModel hsurj hP hadm A hA
  refine ⟨U, hU, hd, fun J hJ => ?_⟩
  obtain ⟨-, M, A', hML, hY, m, G, start, u, hG, hu, huc, hqi⟩ := h J hJ
  have := P.D.finite_generator
  refine ⟨LinearMap.congr_fun hY.d_comp_d, fun M' hM' => ?_⟩
  exact exists_hasTorusHomology_of_gridModel hML.1 hu (Equiv.ofBijective _ hG.bijective)
    (fun i => (huc i).symm) (isFilteredComplex_minusDifferential_grid hY hG huc) hqi (fun x y => by
      obtain ⟨φ, μ, nw, -, hμ, hw, -⟩ := exists_class_of_isDiagramOfLink hP x y
      exact ⟨φ, μ, nw, hμ, hw⟩) hM'

variable {g : ℕ} {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {α β : Fin (g + (n + 1) - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w z : Fin (n + 1) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hL : Manifold3.IsLinkDiagram g (n + 1) H₁ H₂ α β w z L) (hsurj : Surjective comp)
  (hcomp : ∀ i, w i ∈ range (L (comp i)) ∧ z i ∈ range (L (comp i)))
  (hadm : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hι : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g (n + 1) H₁ H₂ α β w ι)
  {a b : Fin (g + (n + 1) - 1) → Circle → S} {w' z' : Fin (n + 1) → S}
  (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
  (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i)
  {B : Set S} {W : Set (SymmetricProductSpace S (g + (n + 1) - 1))}
  {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hT : ∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀)
  (hB : MeetsEveryRegion (range ∘ a) (range ∘ b) B)
  (hW : Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b)))

include hL hsurj hcomp hadm hι hab hwz hB hW in
/-- **The homology of the disks that miss the basepoints** (Ozsváth and Szabó).  For an admissible
diagram of a link in the three-sphere with `n + 1` pairs of basepoints and a generic path of almost
complex structures, the differential of `CF⁻` squares to zero, and with every variable set to zero
the homology is that of the torus `T^n`, up to a shift of the Maslov grading. -/
theorem holdsForGenericPath_exists_hasTorusHomology :
    HoldsForGenericPath hT fun J =>
      (∀ c, minusDifferential (range ∘ a) (range ∘ b) w' J
        (minusDifferential (range ∘ a) (range ∘ b) w' J c) = 0) ∧
      ∀ M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ,
        (∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
          (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ : ℤ)
          (nw : Fin (n + 1) → ℤ),
          HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) φ μ →
          (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (w' i) φ
            (nw i)) → M x - M y = maslovDifference μ nw) →
        ∃ s, HasTorusHomology (hatFloerDifferential SymmetricProductSpace.mk (range ∘ a)
          (range ∘ b) w' w' J) M n s := by
  rcases Nat.eq_zero_or_pos (g + (n + 1) - 1) with h0 | hd
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 0 := ⟨by omega, by omega⟩
    exact ⟨univ, IsGδ.univ, dense_univ, fun J _ => ⟨fun c => by
      rw [minusDifferential_eq_zero_of_genus_zero (range ∘ a) (range ∘ b) w' J.1]
      rfl, fun M _ =>
      exists_hasTorusHomology_of_genus_zero (range ∘ a) (range ∘ b) w' J.1 M⟩⟩
  · obtain rfl : z = ι ∘ z' := funext fun i => (hwz i).2.symm
    have hw := fun i => (hwz i).1
    exact holdsForGenericPath_of_linkPointed hsurj
      (P := LinkPointed.ofComplex hι hd hab hw z')
      (LinkPointed.isDiagramOfLink_ofComplex hι hd hab hw (fun _ => rfl) hL hcomp)
      ((PointedDiagram.isAdmissible_ofComplex_iff hι hd hab hw).2 hadm)
      ⟨B, W, η, hT.elim fun _ h => h.1, hB⟩ hW

omit [Nonempty S] in
include hι hab hwz in
/-- There are finitely many generators. -/
theorem finite_torus_inter_of_isComplexHeegaardDiagram :
    Finite ↥(torus (range ∘ a) ∩ torus (range ∘ b)) := by
  rcases Nat.eq_zero_or_pos (g + (n + 1) - 1) with h0 | hd
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 0 := ⟨by omega, by omega⟩
    obtain ⟨_⟩ := PointModel.nonempty_unique_torus_inter (range ∘ a) (range ∘ b)
    infer_instance
  · exact (LinkPointed.ofComplex hι hd hab (fun i => (hwz i).1) z').D.finite_generator

include hL hsurj hcomp hadm hι hab hwz hB hW in
/-- **The absolute Maslov grading of a diagram of the three-sphere.**  For an admissible diagram of
a link in the three-sphere with `n + 1` pairs of basepoints and a generic path of almost complex
structures, the definition of the gradings `HeegaardFloer.IsGrading` may be stated with the
normalisation of Manolescu, Ozsváth and Sarkar: instead of the top class of the homology over
`F₂[U_1, …, U_{n+1}]`, the homology with every variable set to zero is, in the grading `e`, the
group `H_{e + n}(T^n; F₂)`. -/
theorem holdsForGenericPath_isGrading_iff :
    HoldsForGenericPath hT fun J => ∀ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
      (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin r → ℚ),
      IsGrading (range ∘ a) (range ∘ b) w' z' J comp M A ↔
        (∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
          (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (μ : ℤ)
          (nw : Fin (n + 1) → ℤ),
          HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) φ μ →
          (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (w' i) φ
            (nw i)) → M x - M y = maslovDifference μ nw) ∧
        (∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
          (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) (j : Fin r)
          (nw nz : Fin (n + 1) → ℤ),
          (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b)
            (w' i) φ (nw i)) →
          (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b)
            (z' i) φ (nz i)) → A x j - A y j = alexanderDifference comp nw nz j) ∧
        HasTorusHomology (hatFloerDifferential SymmetricProductSpace.mk (range ∘ a) (range ∘ b)
          w' w' J) M n n ∧
        ∀ s : Fin r → ℚ,
          ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (hatLinkHomology.model SymmetricProductSpace.mk
              (range ∘ a) (range ∘ b) w' z' J M A e s) =
            ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (hatLinkHomology.model SymmetricProductSpace.mk
              (range ∘ a) (range ∘ b) w' z' J M A e (alexanderReflection comp s)) := by
  obtain ⟨U, hU, hd, h⟩ := holdsForGenericPath_exists_hasTorusHomology hL hsurj hcomp hadm hι hab
    hwz hT hB hW
  have := finite_torus_inter_of_isComplexHeegaardDiagram hι hab hwz
  refine ⟨U, hU, hd, fun J hJ M A => ?_⟩
  obtain ⟨hδ, hs⟩ := h J hJ
  refine ⟨fun hMA => ?_, fun hMA => ?_⟩
  · exact (isGrading_iff_hasTorusHomology (range ∘ a) (range ∘ b) w' z' J.1 hδ (hs M hMA.1)).1 hMA
  · exact (isGrading_iff_hasTorusHomology (range ∘ a) (range ∘ b) w' z' J.1 hδ (hs M hMA.1)).2 hMA

end HeegaardFloer.TorusNormalisation
