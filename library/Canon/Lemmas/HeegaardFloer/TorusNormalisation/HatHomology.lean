/-
The homology of the hat complex of a diagram whose complex is that of a grid diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.GenusZero
import Canon.Lemmas.HeegaardFloer.TorusNormalisation.Transfer

/-!
# Disks that miss the basepoints

Let the complex `CF⁻` of curves with `n + 1` basepoints be quasi-isomorphic as a filtered complex to
the complex of a grid diagram, and let any two generators be joined by a class of Whitney disks.
Then the complex that counts the disks missing every basepoint has the homology of a torus of
dimension `n`, up to a shift, for every Maslov grading of the generators.

## Main results

* `HeegaardFloer.TorusNormalisation.exists_hasTorusHomology_of_gridModel`.
* `HeegaardFloer.TorusNormalisation.exists_hasTorusHomology_of_genus_zero`: no curves.
-/

noncomputable section

namespace HeegaardFloer.TorusNormalisation

open FloerAnalysis FloerAnalysis.Link MaslovNormalisation MvPolynomial

open scoped Manifold ContDiff

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **With a model of the grid complex** the disks that miss every basepoint give the homology of a
torus, up to a shift. -/
theorem exists_hasTorusHomology_of_gridModel {d k r n : ℕ} {a b : Fin d → Set S}
    {w : Fin (k + 1) → S} {comp : Fin (k + 1) → Fin r}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Finite ↥(torus a ∩ torus b)] {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin r → ℚ}
    (hM : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
      (nw : Fin (k + 1) → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw)
    {G : Grid.Diagram n} {u : Fin (k + 1) → Fin n} (hu : Function.Injective u)
    (c : Fin r ≃ G.Component) (hc : ∀ i, c (comp i) = G.comp (u i))
    (hY : Grid.IsFilteredComplex (fun i : Fin (k + 1) => Pi.single (G.comp (u i)) (1 : ℚ))
      (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (c j)) (minusDifferential a b w J))
    (h : letI := (MvPolynomial.rename u : MvPolynomial (Fin (k + 1)) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      Grid.FilteredQuasiIsomorphic (fun i : Fin (k + 1) => Pi.single (G.comp (u i)) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin (k + 1)) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin (k + 1)) (ZMod 2)))
        (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (c j))
        (minusDifferential a b w J))
    (hjoin : ∀ x y : ↥(torus a ∩ torus b),
      ∃ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
        (nw : Fin (k + 1) → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ∧
          ∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i))
    {M' : ↥(torus a ∩ torus b) → ℤ}
    (hM' : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
      (nw : Fin (k + 1) → ℤ), HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
        M' x - M' y = maslovDifference μ nw) :
    ∃ s, HasTorusHomology (hatFloerDifferential SymmetricProductSpace.mk a b w w J) M' k s := by
  obtain ⟨t, ht⟩ : ∃ t, ∀ x, M' x = M x + t := by
    rcases isEmpty_or_nonempty ↥(torus a ∩ torus b) with h0 | ⟨⟨y⟩⟩
    · exact ⟨0, fun x => h0.elim x⟩
    refine ⟨M' y - M y, fun x => ?_⟩
    obtain ⟨φ, μ, nw, hμ, hw⟩ := hjoin x y
    linarith [hM x y φ μ nw hμ hw, hM' x y φ μ nw hμ hw]
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  exact ⟨_, hasTorusHomology_of_card fun e => (card_bigradedHomology_of_eq_add _ ht e).trans
    (card_bigradedHomology_of_gridModel hu c hc
      (fun x y => (constantCoeff_minusDifferential_apply hM x y).trans
        (HatDifferential.single_apply (q := SymmetricProductSpace.mk) (w := w) x y).symm) hY h _)⟩

/-- A complex with one generator has the homology of a point. -/
theorem card_bigradedHomology_zero {Γ : Type*} [Unique Γ] (M : Γ → ℤ) (e : ℤ) :
    Nat.card (bigradedHomology 0 M (fun _ => (0 : Fin 0 → ℚ)) e 0) =
      torusCard 0 (e - M default) := by
  unfold bigradedHomology
  rw [Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype, LinearMap.ker_zero,
    inf_top_eq]
  refine (Nat.card_congr (Submodule.quotEquivOfEqBot _ rfl).toEquiv).trans ?_
  by_cases h : M default = e
  · have h1 : bigradedPiece M (fun _ => (0 : Fin 0 → ℚ)) e 0 = ⊤ := by
      refine (congrArg (Finsupp.supported (ZMod 2) (ZMod 2)) ?_).trans Finsupp.supported_univ
      exact Set.eq_univ_of_forall fun x => ⟨(congrArg M (Subsingleton.elim x _)).trans h, rfl⟩
    rw [h1, Nat.card_congr (Submodule.topEquiv.trans
      (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) (default : Γ))).toEquiv]
    simp [torusCard, h]
  · have h1 : bigradedPiece M (fun _ => (0 : Fin 0 → ℚ)) e 0 = ⊥ := by
      refine (congrArg (Finsupp.supported (ZMod 2) (ZMod 2)) ?_).trans Finsupp.supported_empty
      exact Set.eq_empty_of_forall_notMem fun x hx =>
        h ((congrArg M (Subsingleton.elim _ x)).trans hx.1)
    rw [h1, torusCard]
    split_ifs with h2
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-- **Without curves** there is one generator and no disk. -/
theorem exists_hasTorusHomology_of_genus_zero (a b : Fin 0 → Set S) (w : Fin 1 → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)
    (M : ↥(torus a ∩ torus b) → ℤ) :
    ∃ s, HasTorusHomology (hatFloerDifferential SymmetricProductSpace.mk a b w w J) M 0 s := by
  obtain ⟨_⟩ := PointModel.nonempty_unique_torus_inter a b
  exact ⟨_, hasTorusHomology_of_card fun e =>
    (congrArg (fun δ : (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] _ =>
      Nat.card (bigradedHomology δ M (fun _ => (0 : Fin 0 → ℚ)) e 0))
      (hatFloerDifferential_eq_zero_of_genus_zero a b w w J)).trans
        (card_bigradedHomology_zero M e)⟩

end HeegaardFloer.TorusNormalisation
