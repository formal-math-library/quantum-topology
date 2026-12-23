/-
State spaces of webs through mirror images of foams.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.TurnedFoams

/-!
# State spaces through mirror images

The state space of a web `Γ` is the free module on the foams from the empty web to `Γ`, modulo the
combinations that every foam from `Γ` to the empty web closes up to zero.  Every foam out of `Γ` is
the mirror image `Ḡ`, in a horizontal plane, of a foam `G` into `Γ`.  So the state space is also the
free module on the foams into `Γ` modulo the kernel of the pairing that evaluates `Ḡ ∘ F`.

## Main results

* `FoamCat.turnedFoam_turnedFoam`: the mirror image of the mirror image of a foam is the foam.
* `GlFoam.StateSpace.mk_eq_zero_iff`: the kernel of the pairing with mirror images.
-/

open GlFoam Triangulation

namespace FoamCat

/-- Decorated foams with the same triangles, cyclic orders, thicknesses and decorations agree. -/
theorem decoratedFoam_ext {α : Type} [DecidableEq α] {F G : DecoratedFoam α}
    (hn : F.numTriangles = G.numTriangles)
    (hv : ∀ t k, F.vertex t k = G.vertex (Fin.cast hn t) k)
    (hp : ∀ s, Prod.map (Fin.cast hn) id (F.prev s) = G.prev (Prod.map (Fin.cast hn) id s))
    (ht : ∀ t, F.thickness (F.toFoam.facet t) = G.thickness (G.toFoam.facet (Fin.cast hn t)))
    (hd : ∀ t, F.decoration (F.toFoam.facet t) ≍ G.decoration (G.toFoam.facet (Fin.cast hn t))) :
    F = G := by
  obtain ⟨⟨n, v, p, _, _, _, _, _, _, _, τ, _, _, _, _⟩, d⟩ := F
  obtain ⟨⟨n', v', p', _, _, _, _, _, _, _, τ', _, _, _, _⟩, d'⟩ := G
  obtain rfl : n = n' := hn
  obtain rfl : v = v' := funext fun t => funext fun k => hv t k
  obtain rfl : p = p' := funext fun s => hp s
  obtain rfl : τ = τ' := funext fun f => by
    induction f using Quot.ind with | mk t => exact ht t
  obtain rfl : d = d' := funext fun f => by
    induction f using Quot.ind with | mk t => exact eq_of_heq (hd t)
  rfl

/-- **The mirror image of the mirror image of a foam is the foam.** -/
theorem turnedFoam_turnedFoam {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') :
    turnedFoam (turnedFoam W) = W := by
  have h : (turnedFoam (turnedFoam W)).toDecoratedFoam = W.toDecoratedFoam := by
    refine decoratedFoam_ext rfl (fun t k => ?_) (fun s => ?_) (fun t => rfl) fun t => HEq.rfl
    · exact (mirrorHeight_mirrorHeight _).trans (congrArg (W.vertex t) (neg_neg k))
    · have e : ∀ s, upendedSide (upended W.toDecoratedFoam) (upendedSide W.toDecoratedFoam s) = s :=
        sideBack_sideBack
      exact (congrArg (upended (upended W.toDecoratedFoam)).prev (e s).symm).trans
        ((upended_prev _ _).trans ((congrArg _ (upended_prev W.toDecoratedFoam s)).trans (e _)))
  obtain ⟨F, _, _, _, _, _⟩ := W
  generalize hG : turnedFoam (turnedFoam _) = G at h ⊢
  obtain ⟨G, _, _, _, _, _⟩ := G
  obtain rfl : G = F := h
  rfl

end FoamCat

/-- **The state space of a web through mirror images.**  A combination of foams from the empty web
to `Γ` is zero in the state space exactly when it pairs to zero with every foam `G` from the empty
web to `Γ`, the pairing of `F` and `G` being the evaluation of `Ḡ ∘ F` for the mirror image `Ḡ`. -/
theorem GlFoam.StateSpace.mk_eq_zero_iff (N : ℕ) (k : Type) [CommRing k] {Γ : PlaneWeb}
    (x : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N k) :
    (Submodule.Quotient.mk x : StateSpace N k Γ) = 0 ↔
      ∀ G : FoamBetween PlaneWeb.empty Γ, Finsupp.linearCombination (SymPoly N k)
        (fun F => (F.stack (FoamCat.turnedFoam G)).toDecoratedFoam.polynomialValue N k) x = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  have h : ∀ G : FoamBetween Γ PlaneWeb.empty, foamPairing N k Γ x (Finsupp.single G 1) =
      Finsupp.linearCombination (SymPoly N k)
        (fun F => (F.stack G).toDecoratedFoam.polynomialValue N k) x := fun G => by
    rw [foamPairing, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun F _ => by
      rw [LinearMap.smul_apply, Finsupp.linearCombination_single, one_smul]
  refine ⟨fun hx G => by rw [← h, hx, LinearMap.zero_apply], fun hx => ?_⟩
  refine Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_
  have hG := hx (FoamCat.turnedFoam G)
  rw [FoamCat.turnedFoam_turnedFoam] at hG
  exact (h G).trans hG
