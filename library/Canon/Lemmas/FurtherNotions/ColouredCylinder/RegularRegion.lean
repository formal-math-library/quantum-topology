/-
A regular region of a bordism is a bordism with outgoing end.
-/
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.OutgoingRegion.Transport
import Canon.Lemmas.Bordism.RegularBicollar
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold

/-!
# Regular regions

The region `0 ≤ f` of a bordism, for a smooth function `f` with `0` as a regular value and negative
on the boundary, is realised by a bordism from the empty manifold to the level set `f = 0`.

## Main results

* `FurtherNotions.ColouredCylinder.exists_isOutgoingRegion_of_regular`
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Filter

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **A regular region is a bordism**, with the points of positive height as its interior.  The
boundary points of the ambient bordism are at heights at most `a < 0`. -/
theorem exists_isOutgoingRegion_of_regular (W : BordismB M N) {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {a : ℝ} (ha : a < 0)
    (hint : ∀ x, a < f x → (𝓡∂ (m + 1)).IsInteriorPoint x)
    (hreg : ∀ x, f x = 0 → ¬ IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (T : ClosedOrientedManifold m) (H : BordismB (ClosedOrientedManifold.empty m) T)
      (j : H.carrier → W.carrier), IsOutgoingRegion W.orientation {x | 0 ≤ f x} H j ∧
        ∀ w, 0 < f (j w) ↔ w ∈ (𝓡∂ (m + 1)).interior H.carrier := by
  -- the bicollar of the level for the opposite function, turned round
  obtain ⟨L, δ, β, hδ, hδa, -, hβd, hβi, hβo, hβf, hβc⟩ :=
    exists_bicollar_of_regular W (f := fun x => -f x) hf.neg (a := -1) (b := -a) (c := 0)
      (fun x hx => hint x (neg_lt_neg_iff.1 hx.2)) (by norm_num) (by linarith)
      fun x hx hc => hreg x (neg_eq_zero.1 hx) (by
        have h1 : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x :=
          (hf x).mdifferentiableAt (by simp)
        refine ⟨h1, ?_⟩
        have h2 := h1.hasMFDerivAt.neg.mfderiv
        have h3 : -mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x = 0 := h2.symm.trans hc.2
        exact neg_eq_zero.1 h3)
  let βn : ℝ × L.carrier → W.carrier := fun p => β (-p.1, p.2)
  have hneg : ∀ p : ℝ × L.carrier, |p.1| < δ → |((-p.1, p.2) : ℝ × L.carrier).1| < δ :=
    fun p hp => by simpa using hp
  have hn : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ βn p := fun p hp => by
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (fun q : ℝ × L.carrier => (-q.1, q.2)) p :=
      ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.prodCongr
        (Diffeomorph.refl (𝓡 m) L.carrier ∞)).isLocalDiffeomorph p
    exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier h1 (hβd _ (hneg p hp))
  have hninj : Set.InjOn βn {p | |p.1| < δ} := fun p hp q hq h => by
    have h1 := hβi (hneg p hp) (hneg q hq) h
    exact Prod.ext (neg_injective (Prod.mk.inj h1).1) (Prod.mk.inj h1).2
  have hfβ : ∀ p : ℝ × L.carrier, |p.1| < δ → f (βn p) = p.1 := fun p hp => by
    have h1 : -f (βn p) = 0 + -p.1 := hβf _ (hneg p hp)
    linarith
  obtain ⟨H, j, h1, h2, h3, h4, h5, ε, hε, h6⟩ := exists_outgoing_of_bicollar W.orientation L
    (ClosedOrientedManifold.empty m) βn f hδ hf.continuous
    (isClosed_le continuous_const hf.continuous).isCompact (fun x hx => hint x (ha.trans hx)) hn
    hninj (fun p hp => by
      have hp' : |(-halfLineCoord p.1, p.2).1| < δ := by
        rw [abs_neg, abs_of_nonneg (halfLineCoord_nonneg p.1)]
        exact hp
      exact Orientation.PreservesAt.halfCollar_neg (hβo _ hp')
        ((hβd _ hp').mdifferentiableAt (by simp))) hfβ fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hβc x (by simpa using hx)
      exact ⟨(-p.1, p.2), by simpa using hp, by simp [βn]⟩
  have hlt : ∀ y : L.carrier, ∀ᶠ p in 𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier),
      p.1.1 0 < ε := fun y => setOf_coord_lt_mem_nhds hε y
  exact ⟨L, H, j, ⟨h1.continuous, h2, h3, fun w hw => (h4 w hw).1, fun w hw => (h4 w hw).2,
    fun y => ⟨βn, hn _ (by simpa using hδ), (hlt y).mono fun p hp => h6 p hp⟩⟩, h5⟩

end FurtherNotions.ColouredCylinder
