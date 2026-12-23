import Canon.Lemmas.LatticeConjectures.LevinWen.General.FaceNet
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Locality
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GroupWithZero.Idempotent

/-!
# The projection of a region

The product of the plaquette operators at the faces of a set and of the projection onto the
families of states that agree on the glued edges. When these commute, are idempotent and the
plaquette operators absorb that projection, it absorbs each of them.

## Main definitions

* `LatticeConjectures.LevinWenNet.regionProjection`: the product.
* `LatticeConjectures.LevinWenNet.KeepsLabels`: the entries keep the labels at some darts.

## Main results

* `LatticeConjectures.list_prod_mul_of_mem`: a product of commuting idempotents absorbs them.
-/

namespace LatticeConjectures

/-- The product of commuting idempotents absorbs each of them, on both sides. -/
theorem list_prod_mul_of_mem {R : Type*} [Monoid R] {l : List R}
    (hcomm : ∀ a ∈ l, ∀ b ∈ l, Commute a b) (hidem : ∀ a ∈ l, a * a = a) {b : R} (hb : b ∈ l) :
    l.prod * b = l.prod ∧ b * l.prod = l.prod := by
  have key : l.prod * b = l.prod := by
    induction l with
    | nil => exact absurd hb List.not_mem_nil
    | cons a t ih =>
      rw [List.prod_cons, mul_assoc]
      by_cases hbt : b ∈ t
      · rw [ih (fun x hx y hy => hcomm x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
          (fun x hx => hidem x (List.mem_cons_of_mem _ hx)) hbt]
      · obtain rfl : b = a := (List.mem_cons.1 hb).resolve_right hbt
        have hc : Commute b t.prod :=
          Commute.list_prod_right _ _ fun x hx => hcomm b hb x (List.mem_cons_of_mem _ hx)
        rw [← hc.eq, ← mul_assoc, hidem b hb]
  exact ⟨key, by rw [(Commute.list_prod_right _ _ fun x hx => hcomm b hb x hx).eq, key]⟩

/-- The product of commuting idempotents is idempotent. -/
theorem list_prod_mul_self {R : Type*} [Monoid R] {l : List R}
    (hcomm : ∀ a ∈ l, ∀ b ∈ l, Commute a b) (hidem : ∀ a ∈ l, a * a = a) :
    l.prod * l.prod = l.prod := by
  suffices h : ∀ t : List R, (∀ x ∈ t, x ∈ l) → l.prod * t.prod = l.prod from h l fun _ h => h
  intro t
  induction t with
  | nil => exact fun _ => mul_one _
  | cons a t ih =>
    intro ht
    rw [List.prod_cons, ← mul_assoc, (list_prod_mul_of_mem hcomm hidem (ht a (by simp))).1,
      ih fun x hx => ht x (List.mem_cons_of_mem _ hx)]

namespace LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The product of the plaquette operators of the faces in `H` on the region of `H`, after the
projection onto agreement on its edges. -/
noncomputable def regionProjection [DecidableEq F] (H : Finset F) :
    Matrix (V → State T) (V → State T) ℂ :=
  (H.toList.map (netPlaquette T Γ dir (regionVerts Γ H) (regionDarts Γ H))).prod *
    loopNet T Γ dir (regionVerts Γ H) (regionDarts Γ H) fun _ => T.one

/-- A non-zero entry keeps the labels at the darts in `K`. -/
def KeepsLabels (K : Set D) (A : Matrix (V → State T) (V → State T) ℂ) : Prop :=
  ∀ y' y, A y' y ≠ 0 → ∀ d ∈ K,
    stateLabel Γ dir (y' (Γ.vert d)) d = stateLabel Γ dir (y (Γ.vert d)) d

variable {T Γ dir}

/-- A product of operators that keep labels keeps them. -/
theorem KeepsLabels.mul {K : Set D} {A B : Matrix (V → State T) (V → State T) ℂ}
    (hA : KeepsLabels T Γ dir K A) (hB : KeepsLabels T Γ dir K B) :
    KeepsLabels T Γ dir K (A * B) := by
  intro y' y h d hd
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rwa [Matrix.mul_apply] at h)
  rw [hA _ _ (left_ne_zero_of_mul hx) d hd, hB _ _ (right_ne_zero_of_mul hx) d hd]

omit [Fintype V] [DecidableEq V] in
/-- A sum of operators that keep labels keeps them. -/
theorem keepsLabels_sum {ι : Type*} (s : Finset ι) {K : Set D}
    {A : ι → Matrix (V → State T) (V → State T) ℂ}
    (hA : ∀ i ∈ s, KeepsLabels T Γ dir K (A i)) : KeepsLabels T Γ dir K (∑ i ∈ s, A i) := by
  intro y' y h d hd
  rw [Matrix.sum_apply] at h
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hA i hi y' y hne d hd

omit [Fintype V] [DecidableEq V] in
/-- A multiple of an operator that keeps labels keeps them. -/
theorem KeepsLabels.smul {K : Set D} {A : Matrix (V → State T) (V → State T) ℂ}
    (hA : KeepsLabels T Γ dir K A) (c : ℂ) : KeepsLabels T Γ dir K (c • A) :=
  fun y' y h => hA y' y fun h0 => h (by rw [Matrix.smul_apply, h0, smul_zero])

/-- A product of a list of operators on a region that keep labels does both. -/
theorem list_prod_local_keeps {W : Finset V} {K : Set D}
    {l : List (Matrix (V → State T) (V → State T) ℂ)}
    (h : ∀ A ∈ l, IsLocalOn W A ∧ KeepsLabels T Γ dir K A) :
    IsLocalOn W l.prod ∧ KeepsLabels T Γ dir K l.prod := by
  induction l with
  | nil =>
    refine ⟨by rw [List.prod_nil, ← Matrix.diagonal_one]; exact isLocalOn_diagonal fun _ _ _ => rfl,
      fun y' y h d _ => ?_⟩
    rw [List.prod_nil] at h
    rw [show y' = y from by_contra fun e => h (Matrix.one_apply_ne e)]
  | cons A t ih =>
    obtain ⟨h1, h2⟩ := ih fun B hB => h B (List.mem_cons_of_mem _ hB)
    obtain ⟨h3, h4⟩ := h A (by simp)
    rw [List.prod_cons]
    exact ⟨h3.mul h1, h4.mul h2⟩

/-- A column that the agreement on the glued edges kills is killed by the projection of the
region. -/
theorem regionProjection_apply_eq_zero [DecidableEq F] {H : Finset F} {y : V → State T}
    (h : ∀ z, loopNet T Γ dir (regionVerts Γ H) (regionDarts Γ H) (fun _ => T.one) z y = 0)
    (y' : V → State T) : regionProjection T Γ dir H y' y = 0 := by
  rw [regionProjection, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ (h z)

/-- The projection of a region commutes with what commutes with all its factors. -/
theorem commute_regionProjection [DecidableEq F] {H : Finset F}
    {S : Matrix (V → State T) (V → State T) ℂ}
    (hB : ∀ p ∈ H, Commute S (netPlaquette T Γ dir (regionVerts Γ H) (regionDarts Γ H) p))
    (hQ : Commute S
      (loopNet T Γ dir (regionVerts Γ H) (regionDarts Γ H) fun _ => T.one)) :
    Commute S (regionProjection T Γ dir H) := by
  refine Commute.mul_right (Commute.list_prod_right _ _ fun b hb => ?_) hQ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
  exact hB p (Finset.mem_toList.1 hp)

end LevinWenNet

end LatticeConjectures
