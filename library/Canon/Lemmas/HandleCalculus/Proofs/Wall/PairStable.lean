/-
Pairs of spheres give stably diffeomorphic manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Assembly
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Position.Crossed

/-!
# Pairs of spheres

The two manifolds of a pair of spheres are stably diffeomorphic: when the common surgery is even
it is a stabilisation of both, and otherwise the crossings are removed one step at a time until
the spheres are disjoint.

## Main results

* `HandleCalculus.Wall.isStablyDiffeomorphic_of_even_surgery`: an even common surgery.
* `HandleCalculus.Wall.isStablyDiffeomorphic_of_spherePair`: the induction on the crossings.
-/

open Set Function Manifold
open BordismB (IsStabilisation)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {Z Z' M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- An exchange between even simply connected manifolds is a stabilisation. -/
theorem IsExchange.exists_stabilisation_equiv [SimplyConnectedSpace Z.carrier]
    [SimplyConnectedSpace M.carrier] {T : CircleModel → Z.carrier} {h : Z.carrier → M.carrier}
    (e : IsExchange Z M T F h) (hev : HasEvenForm Z) (hevM : HasEvenForm M) :
    ∃ W, IsStabilisation 1 Z W ∧ W.Equiv M := by
  have hg := e.isGood (isSpinOn_univ_of_hasEvenForm hev) (isSpinOn_univ_of_hasEvenForm hevM)
  obtain ⟨r, W, G, k, hr, hW, ek⟩ := hg.exists_exchange hev
  exact ⟨W, ⟨Z, BordismB.Equiv.refl Z, hW⟩, ek.equiv_target (e.thin hr)⟩

/-- **An even common surgery** is a stabilisation of both manifolds of the pair. -/
theorem isStablyDiffeomorphic_of_even_surgery (hp : IsSpherePair Z Z' M F F')
    (hM : HasEvenForm M) : Z.IsStablyDiffeomorphic Z' := by
  have := hp.simplyConnected
  have := hp.left.1
  have := hp.right.1
  obtain ⟨T, h, e⟩ := hp.exchange
  obtain ⟨T', h', e'⟩ := hp.exchange'
  obtain ⟨W, hW, hWM⟩ := e.exists_stabilisation_equiv hp.left.2 hM
  obtain ⟨W', hW', hWM'⟩ := e'.exists_stabilisation_equiv hp.right.2 hM
  exact ⟨1, W, W', hW, hW', hWM.trans (BordismB.Equiv.symm hWM')⟩

/-- **The induction on the crossings**: if crossed spheres lose crossings after stabilising and
disjoint ones give stably diffeomorphic manifolds, so does every pair. -/
theorem isStablyDiffeomorphic_of_spherePair
    (hstep : ∀ (Z Z' M : ClosedFour) (F F' : SphereModel → M.carrier) (s : Finset S2),
      IsSpherePair Z Z' M F F' → ¬ HasEvenForm M → IsCrossed F F' s → s.Nonempty →
        ∃ (j : ℕ) (Z₁ Z₁' M₁ : ClosedFour) (F₁ F₁' : SphereModel → M₁.carrier) (s₁ : Finset S2),
          IsStabilisation j Z Z₁ ∧ IsStabilisation j Z' Z₁' ∧ IsSpherePair Z₁ Z₁' M₁ F₁ F₁' ∧
            IsCrossed F₁ F₁' s₁ ∧ s₁.card < s.card)
    (hdisj : ∀ (Z Z' M : ClosedFour) (F F' : SphereModel → M.carrier),
      IsSpherePair Z Z' M F F' → ¬ HasEvenForm M → Disjoint (sphereCore F) (sphereCore F') →
        Z.IsStablyDiffeomorphic Z')
    (hp : IsSpherePair Z Z' M F F') : Z.IsStablyDiffeomorphic Z' := by
  suffices ∀ (n : ℕ) (Z Z' M : ClosedFour) (F F' : SphereModel → M.carrier) (s : Finset S2),
      s.card = n → IsSpherePair Z Z' M F F' → IsCrossed F F' s → Z.IsStablyDiffeomorphic Z' by
    obtain ⟨F'', s, hp', hs⟩ := hp.exists_isCrossed
    exact this _ Z Z' M F F'' s rfl hp' hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Z Z' M F F' s hn hp hs
    by_cases hM : HasEvenForm M
    · exact isStablyDiffeomorphic_of_even_surgery hp hM
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine hdisj Z Z' M F F' hp hM (disjoint_iff_inter_eq_empty.2 ?_)
      rw [hs.1]
      simp
    · obtain ⟨j, Z₁, Z₁', M₁, F₁, F₁', s₁, hZ, hZ', hp₁, hs₁, hlt⟩ :=
        hstep Z Z' M F F' s hp hM hs hne
      exact stablyDiffeomorphic_of_stabilisation hZ hZ'
        (ih _ (hn ▸ hlt) Z₁ Z₁' M₁ F₁ F₁' s₁ rfl hp₁ hs₁)

end HandleCalculus.Wall
