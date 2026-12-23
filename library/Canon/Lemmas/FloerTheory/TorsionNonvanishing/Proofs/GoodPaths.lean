/-
Good paths of a pair of a multi-diagram are generic for every data of the pair.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericPaths

/-!
# Good paths for other data

Being a good path of a pair of a multi-diagram concerns the discs of the path alone, once it is a
path of the data of the multi-diagram.  So it holds for generic paths of every analytic data of
the pair among those that are such paths.

## Main results

* `FloerTheory.TorsionNonvanishing.holdsForGenericPath_isGoodPath_of_data`: the genericity.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Duality

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {N : ℕ} {D : MultiDiagram N}

/-- The data of a pair read for the pair in the other order. -/
def swapData {i j : Fin N} {hij : i ≠ j} (B : AnalyticData (D.pair i j hij)) :
    AnalyticData (D.pair j i hij.symm) where
  marked := B.marked
  nearDiagonal := B.nearDiagonal
  metric := B.metric
  isData := by
    obtain ⟨hfin, hoff, hV⟩ := B.isData
    refine ⟨hfin, ?_, ?_⟩
    · simpa only [union_comm] using hoff
    · simpa only [union_comm] using hV
  meetsEveryRegion := by
    have h := B.meetsEveryRegion
    unfold MeetsEveryRegion at h ⊢
    simpa only [union_comm] using h
  disjoint_closure := by simpa only [union_comm] using B.disjoint_closure
  w_mem := B.w_mem

variable (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Good paths are generic for every data of an admissible pair**, among the paths of the data
of the multi-diagram. -/
theorem holdsForGenericPath_isGoodPath_of_data (hp : 2 < p) (hp' : p ≠ ⊤) {i j : Fin N}
    (hij : i ≠ j) (hadm : (D.pair i j hij).IsAdmissible) (B : AnalyticData (D.pair i j hij)) :
    B.HoldsForGenericPath fun P =>
      (Δ.pairData i j hij).IsPath P → Δ.IsGoodPath p i j hij P := by
  have hreg : B.HoldsForGenericPath fun P =>
      B.IsPath P ∧ ∀ x y u, (∀ h, TR.IsDisc B ⟨P, h⟩ x y u) → (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc p P (TR.lowerTorus (D.pair i j hij)) (TR.upperTorus (D.pair i j hij))
          x.1 y.1 u :=
    TR.holdsForGenericPath_regularDiscs B hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs B))
      fun J hJ => ⟨J.2, fun x y u hu hne => hJ x y u (hu J.2) hne⟩
  have hswap : (swapData B).HoldsForGenericPath fun P =>
      ∀ x y u, (∀ h, TR.IsDisc (swapData B) ⟨P, h⟩ x y u) → (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc p P (TR.lowerTorus (D.pair j i hij.symm))
          (TR.upperTorus (D.pair j i hij.symm)) x.1 y.1 u :=
    TR.holdsForGenericPath_regularDiscs (swapData B) hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs (swapData B)))
      fun J hJ x y u hu hne => hJ x y u (hu J.2) hne
  have hrev : B.HoldsForGenericPath _ := Duality.holdsForGenericPath_reverse hswap
  obtain ⟨G₀, hG₀, hd₀, hT⟩ := transversality_for_discs_proved (D.pair i j hij) B
  obtain ⟨G, hG, hd, hall⟩ := B.toNearlySymmetricData.holdsForGenericPath_forall (ι := Fin 3)
    (P := ![_, _, fun P => ∃ J ∈ G₀, J.1 = P]) (by
      intro c
      fin_cases c
      exacts [hreg, hrev, ⟨G₀, hG₀, hd₀, fun J hJ => ⟨J, hJ, rfl⟩⟩])
  refine ⟨G, hG, hd, fun P hP hpath => ?_⟩
  obtain ⟨Q, hQ, hQP⟩ := hall P hP 2
  have hT' := hT Q hQ
  rw [hQP] at hT'
  refine ⟨⟨hpath, fun _ x y u hu hne => (hall P hP 0).2 x y u (fun _ => hu) hne,
    fun _ x y u hu hne => hall P hP 1 x y u (fun _ => hu) hne⟩,
    MultiDiagram.hasPositiveDiscs_of_transversality fun x y φ => ?_, fun x y => ?_⟩
  · obtain ⟨μ, hμ, hem, -⟩ := hT' x y φ
    exact ⟨μ, (hμ μ).2 rfl, hem⟩
  · have hmod : ∀ φ : D.DiscClass x y, IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ →
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P.1 (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 y.1 φ).Finite := fun φ hfree hμ =>
      (Δ.pairData i j hij).finite_unparametrizedModuli_of_transversality hpath
        (fun x y ψ _ => hT' x y ψ) hfree hμ
    have hcls := finite_classes_with_disc (Δ.pairData i j hij).toNearlySymmetricData hpath
      hadm (x := x.1) (y := y.1) 1
      (fun M => finite_bounded_classes (Δ.pairData i j hij) hpath x y 1 M)
    let T := {φ : D.DiscClass x y | IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P.1 (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 y.1 φ).Nonempty}
    have : Finite T := hcls.to_subtype
    have : ∀ φ : T, Finite ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P.1
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 φ.1) :=
      fun φ => (hmod φ.1 φ.2.1 φ.2.2.1).to_subtype
    refine Finite.of_injective (β := Σ φ : T, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) P.1
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 φ.1))
      (fun r => ⟨⟨r.1.1, r.1.2.1, r.1.2.2, r.2.1, r.2.2⟩, r.2⟩) ?_
    rintro ⟨⟨φ, hφ⟩, u⟩ ⟨⟨φ', hφ'⟩, u'⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl : φ = φ' := congrArg Subtype.val h₁
    exact congrArg _ (eq_of_heq h₂)

end FloerTheory.TorsionNonvanishing

end
