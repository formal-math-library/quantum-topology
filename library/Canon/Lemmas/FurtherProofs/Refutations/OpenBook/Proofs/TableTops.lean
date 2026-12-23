/-
The top generator of two families with a table of lenses.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopTable
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.SubordinateClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopPaths

/-!
# The top generator of a table of lenses

Two families of circles may meet in pairs of points, at the ends of lenses, and in one more point.
Then the top generator for generic paths is the one generator without lower corners.

## Main results

* `FurtherProofs.OpenBook.isBandChoice_choiceTuple`: the generators choose corners.
* `FurtherProofs.OpenBook.holdsForGenericPath_isTopGenerator`: the top generator.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FurtherTheory.FloerNaturality FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

section Choice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {a b : Fin (n + 1) → Set S}
  {W : Set S} (T : RegionTable a b W (Fin n × Bool) ((Fin n × Bool) ⊕ Unit))

/-- A choice of crossings takes one in every band. -/
theorem isBandChoice_choiceTuple (s : Fin n → Bool) :
    IsBandChoice T Sum.inl (choiceTuple T s) := by
  classical
  refine ⟨fun p hp => ?_, fun i => ?_⟩
  · rw [choiceTuple, SymmetricProductSpace.mem_points_mk] at hp
    obtain ⟨i, rfl⟩ := hp
    induction i using Fin.lastCases with
    | last => exact ⟨_, by rw [Fin.snoc_last]⟩
    | cast i => exact ⟨_, by rw [Fin.snoc_castSucc]⟩
  · have h1 := count_choiceTuple T s (i, true)
    have h2 := count_choiceTuple T s (i, false)
    have : ((SymmetricProductSpace.points (choiceTuple T s)).count (T.crossing (.inl (i, true)) : S)
        + (SymmetricProductSpace.points (choiceTuple T s)).count
          (T.crossing (.inl (i, false)) : S) : ℤ) = 1 := by
      rw [h1, h2]
      cases s i <;> rfl
    exact_mod_cast this

/-- Only the choice of all upper crossings has no lower one. -/
theorem lowerCount_eq_zero_iff_of_eq_choiceTuple {x : SymmetricProductSpace S (n + 1)}
    (hx : ∃ s, x = choiceTuple T s) :
    lowerCount T Sum.inl x = 0 ↔ x = choiceTuple T fun _ => true := by
  classical
  have key : ∀ s, lowerCount T Sum.inl (choiceTuple T s) = 0 ↔ s = fun _ => true := fun s => by
    rw [lowerCount, Finset.sum_eq_zero_iff]
    simp only [Finset.mem_univ, true_imp_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [← Int.natCast_eq_zero, count_choiceTuple T s (i, false)]
    cases s i <;> simp
  obtain ⟨s, rfl⟩ := hx
  exact ⟨fun h => congrArg _ ((key s).1 h), fun h => h ▸ (key _).2 rfl⟩

end Choice

variable {N n : ℕ} {M : MultiDiagram N} (Δ : MultiAnalyticData M) {i j : Fin N} {hij : i ≠ j}
  [Fact ((1 : ℝ≥0∞) ≤ 3)]

/-- **The top generator of a table of lenses** is one generator, for generic paths. -/
theorem holdsForGenericPath_isTopGenerator (hk : M.k = 1) (hM : M.IsAdmissible) {m : Fin M.k}
    (ht : HasTopClass (M.pair i j hij) m)
    (T : RegionTable (range ∘ M.curve i) (range ∘ M.curve j) (range M.w) (Fin n × Bool)
      ((Fin n × Bool) ⊕ Unit))
    (hq : ∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hq' : ∀ j, T.quarter (.inr ()) j = none) (hd : Nonempty (Fin n) → 2 ≤ M.d)
    (hclosed : ∀ c, Nonempty (closure (T.region c) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hchoice : ∀ x : M.Generator i j, IsBandChoice T Sum.inl x.1) {top : M.Generator i j}
    (htop : ∀ x : M.Generator i j, lowerCount T Sum.inl x.1 = 0 ↔ x = top) :
    (Δ.pairData i j hij).HoldsForGenericPath fun J =>
      (∀ y n, DiscLevels.count (M.curve i) (M.curve j) (M.w m) J top y n = 0) ∧
      (Δ.IsRegularPath 3 i j hij J → IsTopGenerator (range ∘ M.curve i) (range ∘ M.curve j)
        (M.w m) J (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1)) := by
  have hne : ∀ c ∉ range (Sum.inl : Fin n × Bool → (Fin n × Bool) ⊕ Unit), ∀ j,
      T.quarter c j = none := by
    rintro (c | ⟨⟩) hc
    exacts [absurd ⟨c, rfl⟩ hc, hq']
  obtain ⟨G, hG, hdense, hP⟩ := holdsForGenericPath_count_eq_zero (D := M.pair i j hij)
    Sum.inl_injective hq hne hk hchoice hd hclosed (Δ.pairData i j hij) m
  refine ⟨G, hG, hdense, fun J hJ => ⟨hP J hJ top ((htop top).2 rfl), fun hreg => ?_⟩⟩
  obtain ⟨θ, hθ⟩ := ht.exists_isTopGenerator_of_isRegularPath hk hM hreg
  exact eq_single_of_isTopGenerator (D := M.pair i j hij) Sum.inl_injective hq hne hk hchoice m
    ((htop top).2 rfl) (fun x hx => (htop x).1 hx) (hP J hJ top ((htop top).2 rfl)) hθ ▸ hθ

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
