/-
Graph-like vectors without circles round the holes.
-/
import Canon.FurtherTheorems.GraphLikeBasis

/-!
# Graph-like vectors without circles

If no loop of the graph has a larger colour than half its stick, then there are no circles above the
coloured graph, and its vector is the graph-like one up to the power of `1 - A²`.

## Main results

* `FurtherTheorems.GraphLikeBasis.isGraphLikeVector_iff_of_loopExponent_eq_zero`
-/

open scoped Manifold ContDiff
open BordismB WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {p : ℕ} {A : ℂˣ}

/-- Without circles round the holes the graph-like vector is that of the coloured graph, times the
power of `1 - A²`. -/
theorem isGraphLikeVector_iff_of_loopExponent_eq_zero {σ : Fin nE → ℕ}
    (hb : ∀ i, loopExponent G loop σ i = 0) (hσ : halfStickColouring G loop σ = σ)
    {v : PointStateSpace p A P} : IsGraphLikeVector G loop o point H κ σ v ↔
      (IsLollipopTree G loop ∨ g = 0 ∧ IsUnitrivalentGraph G g) ∧
      IsPlanarHandlebody G o point P H κ ∧ σ ∈ lollipopColourings G loop p point ∧
      ∃ w : (∀ e, TemperleyLiebB.Diagram (σ e) (σ e)) → PointStateSpace p A P,
        (∀ D, IsFlatVector G loop H κ σ D (∅ : Finset (Σ _ : Fin g, Fin 0)) (w D)) ∧
        v = relLollipopFactor G loop A σ • ∑ D,
          (∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (σ e)).repr
            (TemperleyLiebB.jonesWenzl ℂ _ (σ e)) (D e)) • w D := by
  have key : ∀ (σ' : Fin nE → ℕ) (n : Fin g → ℕ) (c : ℂ), σ' = σ → n = (fun _ => 0) →
      ((∃ w : (∀ e, TemperleyLiebB.Diagram (σ' e) (σ' e)) → Finset (Σ i, Fin (n i)) →
          PointStateSpace p A P,
        (∀ D s, IsFlatVector G loop H κ σ' D s (w D s)) ∧
        v = c • ∑ D, ∑ s, ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, n i) * 2 ^ sᶜ.card *
          ∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (σ' e)).repr
            (TemperleyLiebB.jonesWenzl ℂ _ (σ' e)) (D e)) • w D s) ↔
      ∃ w : (∀ e, TemperleyLiebB.Diagram (σ e) (σ e)) → PointStateSpace p A P,
        (∀ D, IsFlatVector G loop H κ σ D (∅ : Finset (Σ _ : Fin g, Fin 0)) (w D)) ∧
        v = c • ∑ D, (∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
          (σ e)).repr (TemperleyLiebB.jonesWenzl ℂ _ (σ e)) (D e)) • w D) := by
    rintro _ _ c rfl rfl
    have : IsEmpty (Σ i : Fin g, Fin ((fun _ => 0 : Fin g → ℕ) i)) := ⟨fun q => q.2.elim0⟩
    have h1 : ∀ f : Finset (Σ i : Fin g, Fin ((fun _ => 0 : Fin g → ℕ) i)) → PointStateSpace p A P,
        ∑ s, f s = f ∅ := fun f => Fintype.sum_subsingleton f ∅
    have h2 : (∅ : Finset (Σ i : Fin g, Fin ((fun _ => 0 : Fin g → ℕ) i)))ᶜ.card = 0 :=
      Finset.card_eq_zero.2 (Subsingleton.elim _ _)
    simp only [h1, h2, Finset.sum_const_zero, pow_zero, one_mul]
    exact ⟨fun ⟨w, hw, hv⟩ => ⟨fun D => w D ∅, fun D => hw D ∅, hv⟩,
      fun ⟨w, hw, hv⟩ => ⟨fun D _ => w D, fun D s => Subsingleton.elim ∅ s ▸ hw D, hv⟩⟩
  have h := key (halfStickColouring G loop σ) (loopExponent G loop σ)
    (relLollipopFactor G loop A σ) hσ (funext hb)
  exact ⟨fun hv => ⟨hv.tree, hv.handlebody, hv.small, h.1 hv.eq_sum⟩,
    fun ⟨ht, hH, hs, hw⟩ => ⟨ht, hH, hs, h.2 hw⟩⟩

end FurtherTheorems.GraphLikeBasis
