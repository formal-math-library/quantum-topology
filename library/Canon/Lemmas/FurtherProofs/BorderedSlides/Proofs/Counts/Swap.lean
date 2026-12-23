/-
Domains on the map with alpha and beta exchanged.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Distance
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Isos

/-!
# Exchange of alpha and beta

The generators and the domains of a map are those of the map with alpha and beta exchanged.

## Main definitions

* `FurtherProofs.BorderedSlides.Curves.swap`: the exchanged curves.
* `FurtherProofs.BorderedSlides.swapIso`: isomorphisms of the exchanged maps.

## Main results

* `FurtherProofs.BorderedSlides.isTuple_swap`: generators.
* `FurtherProofs.BorderedSlides.rigid_swap`: domains.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {ι κ : Type}

/-- The curves with alpha and beta exchanged. -/
def Curves.swap (C : Curves M ι κ) : Curves (swapMap M) κ ι where
  alpha := C.beta
  beta := C.alpha
  free := C.free
  fullA := C.fullB
  fullB := C.fullA
  alpha_sA := C.beta_sB
  alpha_fA := C.beta_fB
  alpha_fB := C.beta_fA
  beta_sB := C.alpha_sA
  beta_fA := C.alpha_fB
  beta_fB := C.alpha_fA
  free_fA := C.free_fB
  free_fB := C.free_fA

/-- An isomorphism of maps is one of the exchanged maps. -/
def swapIso {N : SquareMap} (φ : M.Iso N) : (swapMap M).Iso (swapMap N) where
  toEquiv := φ.toEquiv
  map_sA := φ.map_sB
  map_sB := φ.map_sA
  map_fA := φ.map_fB
  map_fB := φ.map_fA
  map_marked := φ.map_marked

/-- An isomorphism that keeps the curves keeps the exchanged ones. -/
theorem KeepsCurves.swap {N : SquareMap} {φ : M.Iso N} {C : Curves M ι κ} {C' : Curves N ι κ}
    (h : KeepsCurves φ C C') : KeepsCurves (swapIso φ) C.swap C'.swap where
  parity := h.parity
  alpha := h.beta
  beta := h.alpha
  free := h.free
  fullA := h.fullB
  fullB := h.fullA

/-- The crossings are the same. -/
theorem atCrossing_swap {x y : M.Dart} :
    AtCrossing (M := swapMap M) x y ↔ AtCrossing (M := M) x y := by
  show (y = x ∨ y = M.fB x ∨ y = M.fA x ∨ y = M.fB (M.fA x)) ↔ _
  rw [← M.fA_fB]
  exact or_congr_right or_left_comm

/-- **The generators are the same.** -/
theorem isTuple_swap {C : Curves M ι κ} {X : Set M.Dart} : IsTuple C.swap X ↔ IsTuple C X :=
  ⟨fun h => ⟨h.free, h.fB_mem, h.fA_mem,
      fun x hx y hy e => atCrossing_swap.1 (h.beta_unique x hx y hy e),
      fun x hx y hy e => atCrossing_swap.1 (h.alpha_unique x hx y hy e), h.beta_exists,
      h.alpha_exists⟩,
    fun h => ⟨h.free, h.fB_mem, h.fA_mem,
      fun x hx y hy e => atCrossing_swap.2 (h.beta_unique x hx y hy e),
      fun x hx y hy e => atCrossing_swap.2 (h.alpha_unique x hx y hy e), h.beta_exists,
      h.alpha_exists⟩⟩

/-- The alternating sums are the same. -/
theorem cornerSum_swap (v : M.Dart → ℤ) (d : M.Dart) :
    cornerSum (M := swapMap M) v d = cornerSum (M := M) v d := by
  show v d - v (M.fB d) - v (M.fA d) + v (M.fB (M.fA d)) = _
  rw [← M.fA_fB, cornerSum]
  ring

/-- The domains are the same. -/
theorem isDomain_swap {F X Y : Set M.Dart} {v : M.Dart → ℤ} :
    IsDomain (M := swapMap M) F X Y v ↔ IsDomain (M := M) F X Y v :=
  ⟨fun h => ⟨h.sB, h.sA, h.marked, h.nonneg, fun d hd =>
      (cornerSum_swap v d).symm.trans (h.corner d hd)⟩,
    fun h => ⟨h.sB, h.sA, h.marked, h.nonneg, fun d hd =>
      (cornerSum_swap v d).trans (h.corner d hd)⟩⟩

/-- **The rigid domains are the same.** -/
theorem rigid_swap (F : Set M.Dart) {σ : Type} (z : σ → M.Dart) (f : σ → ℤ) (c : ℤ)
    (X Y : Set M.Dart) : rigid (M := swapMap M) F z f c X Y = rigid (M := M) F z f c X Y := by
  have hb : bigonDarts (swapMap M) = bigonDarts M := Set.ext fun _ => eq_comm
  ext v
  refine and_congr isDomain_swap (and_congr_right' ?_)
  rw [weight, weight, hb]
  rfl

end FurtherProofs.BorderedSlides
