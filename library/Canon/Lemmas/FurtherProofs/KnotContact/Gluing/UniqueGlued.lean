/-
The glued disc for each long neck is the only disc near the building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarUniqueness

/-!
# One glued disc for each neck

Discs near a building of framed discs that are normalised by the equations of these discs agree if
their necks are long and have the same length.

## Main results

* `KnotContact.Gluing.IsStar.eventually_eq`
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc TendstoStar)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Finite ι] {V : Cylinders ν}
  {N : Phase → Phase} {δ δ₀ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- **There is one glued disc** for each long neck. -/
theorem IsStar.eventually_eq (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ (s : ℕ → ℝ) (u : Bool → ℕ → ℂ → Phase) (a : Bool → ℕ → StarIndex p k' → ℝ)
      (q t r : Bool → ℕ → Fin k → ℝ), Tendsto s atTop atTop →
      (∀ b m, IsEndDisc (T (s m)) L R V (a b m) c (starEnds p e e') (u b m)) →
      (∀ b, TendstoStar (source p k') (range p) (a b) (u b) D.point D.map (starPoint p E)
        (lowerMap p E) (q b) (t b) (fun m _ => Real.exp (s m)) (r b)) →
      (∀ b, ∀ᶠ m in atTop, D.IsNormal N ρ ρ (u b m) ∧ ∀ i, (E i).IsNormal N ρ ρ fun z =>
        scaleFibre (Real.exp (s m)) (u b m (q b m (p i) + t b m (p i) * z))) →
      ∀ᶠ m in atTop, ∀ z : ℂ, 0 < z.im → u true m z = u false m z := by
  cases nonempty_fintype ι
  classical
  obtain ⟨M⟩ := h.nonempty_starMap hV hN hδ hδ₀ hr
  exact M.eventually_eq h hV hN hδ hδ₀ hr

end KnotContact.Gluing
