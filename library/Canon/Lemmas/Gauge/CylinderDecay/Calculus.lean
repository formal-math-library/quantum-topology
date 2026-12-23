/-
Covariant calculus of a connection on an open set of coordinate three-space.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Fibre
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Matrix.Basic

/-!
# Covariant calculus in coordinates

A connection on a trivial bundle over an open set of `ℝ³` with fibre `so(3)` is given by its three
components.  One-forms with values in the fibre are given by their components in the same way.

## Main definitions

* `Gauge.CylinderDecay.pd`: partial derivatives.
* `Gauge.CylinderDecay.covd`, `Gauge.CylinderDecay.covIter`: covariant derivatives and their
  iterates.
* `Gauge.CylinderDecay.curv`: the curvature, its component `i` taken on the coordinate directions
  `i + 1`, `i + 2`.
* `Gauge.CylinderDecay.covRot`, `Gauge.CylinderDecay.covDiv`: the covariant rotation and
  divergence of a one-form.
* `Gauge.CylinderDecay.weight`: the action of a matrix of coefficients on the components of a
  one-form.

## Main results

* `Gauge.CylinderDecay.covd_covd_sub`: covariant derivatives commute up to the curvature.
* `Gauge.CylinderDecay.covDiv_curv`: the Bianchi identity.
* `Gauge.CylinderDecay.covDiv_covRot`: the divergence of a rotation is the bracket with curvature.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set

noncomputable section

namespace Gauge.CylinderDecay

/-- Coordinate three-space. -/
abbrev Coord : Type := Fin 3 → ℝ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The `i`-th partial derivative. -/
def pd (i : Fin 3) (f : Coord → V) (x : Coord) : V :=
  fderiv ℝ f x (Pi.single i 1)

/-- The covariant derivative in the direction `i` for the connection with components `a`. -/
def covd (a : Fin 3 → Coord → Fib) (i : Fin 3) (v : Coord → Fib) (x : Coord) : Fib :=
  pd i v x + br (a i x) (v x)

/-- The iterated covariant derivatives along a list of directions, the first one outermost. -/
def covIter (a : Fin 3 → Coord → Fib) : List (Fin 3) → (Coord → Fib) → Coord → Fib
  | [], v => v
  | i :: l, v => covd a i (covIter a l v)

/-- The curvature of the connection with components `a` on the directions `i + 1`, `i + 2`. -/
def curv (a : Fin 3 → Coord → Fib) (i : Fin 3) (x : Coord) : Fib :=
  pd (i + 1) (a (i + 2)) x - pd (i + 2) (a (i + 1)) x + br (a (i + 1) x) (a (i + 2) x)

/-- The covariant rotation of a one-form, the components of its covariant exterior derivative. -/
def covRot (a : Fin 3 → Coord → Fib) (u : Fin 3 → Coord → Fib) (i : Fin 3) (x : Coord) : Fib :=
  covd a (i + 1) (u (i + 2)) x - covd a (i + 2) (u (i + 1)) x

/-- The covariant divergence of the components of a one-form. -/
def covDiv (a : Fin 3 → Coord → Fib) (u : Fin 3 → Coord → Fib) (x : Coord) : Fib :=
  ∑ i, covd a i (u i) x

/-- A matrix of coefficients applied to the components of a one-form. -/
def weight (N : Coord → Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → Coord → Fib) (i : Fin 3)
    (x : Coord) : Fib :=
  ∑ j, N x i j • u j x

variable {a : Fin 3 → Coord → Fib} {u : Fin 3 → Coord → Fib} {v w : Coord → Fib} {x : Coord}
  {s : Set Coord}

/-- Partial derivatives depend only on the germ. -/
theorem pd_congr {f f' : Coord → V} (h : f =ᶠ[𝓝 x] f') (i : Fin 3) : pd i f x = pd i f' x := by
  rw [pd, pd, h.fderiv_eq]

/-- Partial derivatives are additive. -/
theorem pd_add {f f' : Coord → V} (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' x)
    (i : Fin 3) : pd i (fun y => f y + f' y) x = pd i f x + pd i f' x := by
  simp [pd, fderiv_fun_add hf hf']

/-- Partial derivatives respect differences. -/
theorem pd_sub {f f' : Coord → V} (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' x)
    (i : Fin 3) : pd i (fun y => f y - f' y) x = pd i f x - pd i f' x := by
  simp [pd, fderiv_fun_sub hf hf']

/-- The Leibniz rule for a real factor. -/
theorem pd_smul {c : Coord → ℝ} {f : Coord → V} (hc : DifferentiableAt ℝ c x)
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pd i (fun y => c y • f y) x = pd i c x • f x + c x • pd i f x := by
  simp [pd, fderiv_fun_smul hc hf, add_comm]

/-- The Leibniz rule for brackets. -/
theorem pd_br (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    pd i (fun y => br (v y) (w y)) x = br (pd i v x) (w x) + br (v x) (pd i w x) := by
  rw [pd, br.fderiv_of_bilinear hv hw]
  simp [pd, add_comm]

/-- The Leibniz rule for inner products. -/
theorem pd_inner (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    pd i (fun y => ⟪v y, w y⟫) x = ⟪pd i v x, w x⟫ + ⟪v x, pd i w x⟫ := by
  rw [pd, fderiv_inner_apply ℝ hv hw, add_comm]
  rfl

/-- A partial derivative of a smooth function on an open set is smooth there. -/
theorem contDiffOn_pd (hs : IsOpen s) {f : Coord → V} (hf : ContDiffOn ℝ ∞ f s) (i : Fin 3) :
    ContDiffOn ℝ ∞ (pd i f) s :=
  (hf.fderiv_of_isOpen hs le_rfl).clm_apply contDiffOn_const

/-- Covariant derivatives of smooth sections are smooth. -/
theorem contDiffOn_covd (hs : IsOpen s) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) s)
    (hv : ContDiffOn ℝ ∞ v s) (i : Fin 3) : ContDiffOn ℝ ∞ (covd a i v) s :=
  (contDiffOn_pd hs hv i).add ((contDiffOn_const.clm_apply (ha i)).clm_apply hv)

/-- Iterated covariant derivatives of smooth sections are smooth. -/
theorem contDiffOn_covIter (hs : IsOpen s) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) s)
    (hv : ContDiffOn ℝ ∞ v s) : ∀ l, ContDiffOn ℝ ∞ (covIter a l v) s
  | [] => hv
  | i :: l => contDiffOn_covd hs ha (contDiffOn_covIter hs ha hv l) i

/-- A smooth function on an open set is differentiable at its points. -/
theorem differentiableAt_of_contDiffOn (hs : IsOpen s) {f : Coord → V}
    (hf : ContDiffOn ℝ ∞ f s) (hx : x ∈ s) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)

/-- The covariant derivative is a derivation of the bracket. -/
theorem covd_br (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    covd a i (fun y => br (v y) (w y)) x = br (covd a i v x) (w x) + br (v x) (covd a i w x) := by
  simp only [covd, pd_br hv hw, map_add, add_apply, br_br (a i x) (v x) (w x)]
  abel

/-- The covariant derivative is compatible with the inner product. -/
theorem pd_inner_covd (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    pd i (fun y => ⟪v y, w y⟫) x = ⟪covd a i v x, w x⟫ + ⟪v x, covd a i w x⟫ := by
  rw [pd_inner hv hw]
  simp only [covd, inner_add_left, inner_add_right, inner_br_left (a i x) (v x) (w x)]
  ring

/-- Covariant derivatives are additive. -/
theorem covd_add (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    covd a i (fun y => v y + w y) x = covd a i v x + covd a i w x := by
  simp only [covd, pd_add hv hw, map_add]
  abel

/-- Covariant derivatives respect differences. -/
theorem covd_sub (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    covd a i (fun y => v y - w y) x = covd a i v x - covd a i w x := by
  simp only [covd, pd_sub hv hw, map_sub]
  abel

/-- The Leibniz rule of the covariant derivative for a real factor. -/
theorem covd_smul {c : Coord → ℝ} (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x)
    (i : Fin 3) : covd a i (fun y => c y • v y) x = pd i c x • v x + c x • covd a i v x := by
  simp only [covd, pd_smul hc hv, map_smul, smul_add, add_assoc]

/-- The partial derivatives of a smooth function commute. -/
theorem pd_comm (hs : IsOpen s) {f : Coord → V} (hf : ContDiffOn ℝ ∞ f s) (hx : x ∈ s)
    (i j : Fin 3) : pd i (pd j f) x = pd j (pd i f) x := by
  have h := (hf.contDiffAt (hs.mem_nhds hx)).isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have h2 : ∀ k l : Fin 3, pd k (pd l f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    intro k l
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      differentiableAt_of_contDiffOn hs (hf.fderiv_of_isOpen hs le_rfl) hx
    show fderiv ℝ (fun y => fderiv ℝ f y (Pi.single l 1)) x (Pi.single k 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h2, h2, h.eq]

/-- Covariant derivatives commute up to the bracket with the curvature. -/
theorem covd_covd_sub (hs : IsOpen s) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) s)
    (hv : ContDiffOn ℝ ∞ v s) (hx : x ∈ s) (i : Fin 3) :
    covd a (i + 1) (covd a (i + 2) v) x - covd a (i + 2) (covd a (i + 1) v) x =
      br (curv a i x) (v x) := by
  have d : ∀ {f : Coord → Fib}, ContDiffOn ℝ ∞ f s → DifferentiableAt ℝ f x := fun hf =>
    differentiableAt_of_contDiffOn hs hf hx
  have hb : ∀ k, ContDiffOn ℝ ∞ (fun y => br (a k y) (v y)) s := fun k =>
    (contDiffOn_const.clm_apply (ha k)).clm_apply hv
  have e : ∀ k l, pd k (covd a l v) x =
      pd k (pd l v) x + (br (pd k (a l) x) (v x) + br (a l x) (pd k v x)) := fun k l => by
    rw [← pd_br (d (ha l)) (d hv)]
    exact pd_add (d (contDiffOn_pd hs hv l)) (d (hb l)) k
  show (pd (i + 1) (covd a (i + 2) v) x + br (a (i + 1) x) (covd a (i + 2) v x)) -
    (pd (i + 2) (covd a (i + 1) v) x + br (a (i + 2) x) (covd a (i + 1) v x)) = _
  rw [e, e, pd_comm hs hv hx (i + 1) (i + 2)]
  simp only [covd, curv, map_add, add_apply, map_sub, sub_apply,
    br_br (a (i + 1) x) (a (i + 2) x) (v x)]
  abel

/-- The rotation of the covariant differential of a section is the bracket with the curvature. -/
theorem covRot_covd (hs : IsOpen s) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) s)
    (hv : ContDiffOn ℝ ∞ v s) (hx : x ∈ s) (i : Fin 3) :
    covRot a (fun j => covd a j v) i x = br (curv a i x) (v x) :=
  covd_covd_sub hs ha hv hx i

/-- The curvature of a smooth connection is smooth. -/
theorem contDiffOn_curv (hs : IsOpen s) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) s) (i : Fin 3) :
    ContDiffOn ℝ ∞ (curv a i) s :=
  ((contDiffOn_pd hs (ha _) _).sub (contDiffOn_pd hs (ha _) _)).add
    ((contDiffOn_const.clm_apply (ha _)).clm_apply (ha _))

/-- The divergence of a covariant rotation is the bracket with the curvature. -/
theorem covDiv_covRot (hs : IsOpen s) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) s)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) s) (hx : x ∈ s) :
    covDiv a (covRot a u) x = ∑ i, br (curv a i x) (u i x) := by
  have hd : ∀ k l m, covd a k (fun y => covd a l (u m) y) x = covd a k (covd a l (u m)) x :=
    fun _ _ _ => rfl
  have e : ∀ k : Fin 3, covd a k (covRot a u k) x =
      covd a k (covd a (k + 1) (u (k + 2))) x - covd a k (covd a (k + 2) (u (k + 1))) x :=
    fun k => covd_sub
      (differentiableAt_of_contDiffOn hs (contDiffOn_covd hs ha (hu _) _) hx)
      (differentiableAt_of_contDiffOn hs (contDiffOn_covd hs ha (hu _) _) hx) k
  rw [covDiv, Finset.sum_congr rfl fun k _ => e k]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h := fun i => (covd_covd_sub hs ha (hu i) hx i).symm
  rw [h 0, h 1, h 2]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  abel

/-- The Bianchi identity: the covariant divergence of the curvature vanishes. -/
theorem covDiv_curv (hs : IsOpen s) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) s) (hx : x ∈ s) :
    covDiv a (curv a) x = 0 := by
  have d : ∀ {f : Coord → Fib}, ContDiffOn ℝ ∞ f s → DifferentiableAt ℝ f x := fun hf =>
    differentiableAt_of_contDiffOn hs hf hx
  have e : ∀ k, covd a k (curv a k) x =
      (pd k (pd (k + 1) (a (k + 2))) x - pd k (pd (k + 2) (a (k + 1))) x +
        (br (pd k (a (k + 1)) x) (a (k + 2) x) + br (a (k + 1) x) (pd k (a (k + 2)) x))) +
      br (a k x) (curv a k x) := fun k => by
    have h1 : pd k (curv a k) x =
        pd k (fun y => pd (k + 1) (a (k + 2)) y - pd (k + 2) (a (k + 1)) y) x +
          pd k (fun y => br (a (k + 1) y) (a (k + 2) y)) x :=
      pd_add (d ((contDiffOn_pd hs (ha _) _).sub (contDiffOn_pd hs (ha _) _)))
        (d ((contDiffOn_const.clm_apply (ha _)).clm_apply (ha _))) k
    show pd k (curv a k) x + br (a k x) (curv a k x) = _
    rw [h1, pd_sub (d (contDiffOn_pd hs (ha _) _)) (d (contDiffOn_pd hs (ha _) _)),
      pd_br (d (ha _)) (d (ha _))]
  rw [covDiv, Finset.sum_congr rfl fun k _ => e k, Fin.sum_univ_three]
  simp only [curv, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    pd_comm hs (ha 2) hx 1 0, pd_comm hs (ha 1) hx 2 0, pd_comm hs (ha 0) hx 2 1,
    map_add, map_sub]
  rw [br_swap (pd 0 (a 1) x) (a 2 x), br_swap (pd 1 (a 2) x) (a 0 x),
    br_swap (pd 2 (a 0) x) (a 1 x), br_br (a 0 x) (a 1 x) (a 2 x),
    br_swap (a 2 x) (br (a 0 x) (a 1 x)), br_swap (a 2 x) (a 0 x), map_neg]
  abel

end Gauge.CylinderDecay

end
