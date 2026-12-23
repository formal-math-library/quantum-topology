/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LimitValues
import Canon.Lemmas.KTheory.Boxes
import Canon.Lemmas.KTheory.Sections.Cover
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Equivariant `K_0` of the sections over boxes

For a twisting on a space with an invariant map to a real coordinate space, the suspended
sections over the preimages of the closed boxes have equivariant `K_0` groups that glue along
faces, vanish from the halves and are continuous at points.  So, near every point of a box over
which there are split subgroups, restriction to the fibres over points is bijective.

## Main results

* `KTheory.CompactOperatorBundle.boxRestriction`: the groups of boxes and their restrictions.
* `KTheory.CompactOperatorBundle.isBoxSystem`: they form a system of boxes.
-/

open Function Set Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory

/-- A point of the line and a point of a Euclidean space give a point of the next one. -/
def euclideanCons (j : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin j) ≃ₜ EuclideanSpace ℝ (Fin (j + 1)) :=
  let e : ℝ × (Fin j → ℝ) ≃ₜ (Fin (j + 1) → ℝ) :=
    { toEquiv := Fin.consEquiv fun _ : Fin (j + 1) => ℝ
      continuous_toFun := continuous_pi (Fin.cases continuous_fst fun k => by
        exact (continuous_apply k).comp continuous_snd)
      continuous_invFun := (continuous_apply (0 : Fin (j + 1))).prodMk
        (continuous_pi fun k => continuous_apply k.succ) }
  ((Homeomorph.refl ℝ).prodCongr (EuclideanSpace.equiv (Fin j) ℝ).toHomeomorph).trans
    (e.trans (EuclideanSpace.equiv (Fin (j + 1)) ℝ).symm.toHomeomorph)

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {α : AlgAction G A} {β : AlgAction G B}

/-- A map onto the `K_0` of the suspension of one degree more is onto the `K_0` of the suspended
suspension. -/
theorem surjective_k0Map_mapValues_real {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f)
    (hfc : Continuous f) (j : ℕ)
    (h : Surjective (k0Map (mapValues (EuclideanSpace ℝ (Fin (j + 1))) f hfc)
      (hf.mapValues (X := EuclideanSpace ℝ (Fin (j + 1))) hfc))) :
    Surjective (k0Map
      (mapValues ℝ (mapValues (EuclideanSpace ℝ (Fin j)) f hfc) (continuous_mapValues _ f hfc))
      ((hf.mapValues (X := EuclideanSpace ℝ (Fin j)) hfc).mapValues
        (continuous_mapValues _ f hfc))) := fun y => by
  obtain ⟨z, rfl⟩ := ((β.k0EquivHomeomorph (euclideanCons j)).trans
    (β.k0EquivCurry ℝ (EuclideanSpace ℝ (Fin j)))).surjective y
  obtain ⟨w, rfl⟩ := h z
  refine ⟨((α.k0EquivHomeomorph (euclideanCons j)).trans
    (α.k0EquivCurry ℝ (EuclideanSpace ℝ (Fin j)))) w, ?_⟩
  simp only [AddEquiv.trans_apply, k0EquivHomeomorph, k0EquivCurry, k0Equiv, AddEquiv.coe_mk,
    Equiv.coe_fn_mk, k0Map_k0Map]
  exact k0Map_congr _ _ (fun _ => rfl) w

end AlgAction

namespace CompactOperatorBundle

variable {G X H P ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {c : X → ι → ℝ}

/-- The preimage of a box under an invariant map. -/
def boxSet (hG : ∀ (g : G) x, c (g • x) = c x) (a b : ι → ℝ) : SubMulAction G X where
  carrier := c ⁻¹' Icc a b
  smul_mem' g x hx := by simpa only [Set.mem_preimage, hG] using hx

variable (τ : CompactOperatorBundle G X H P) (hG : ∀ (g : G) x, c (g • x) = c x) (hc : Continuous c)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
include hc in
/-- The preimage of a box is closed. -/
theorem isClosed_boxSet (a b : ι → ℝ) : IsClosed (boxSet hG a b : Set X) :=
  isClosed_Icc.preimage hc

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]
  [TopologicalSpace X] in
/-- The preimages of nested boxes are nested. -/
theorem boxSet_mono {a b a' b' : ι → ℝ} (h₁ : a ≤ a') (h₂ : b' ≤ b) :
    (boxSet hG a' b' : Set X) ⊆ boxSet hG a b :=
  fun _ hx => Icc_subset_Icc h₁ h₂ hx

/-- The action on the sections over a box, suspended `j` times. -/
abbrev boxAction (j : ℕ) (a b : ι → ℝ) :
    AlgAction G C₀(EuclideanSpace ℝ (Fin j), (τ.restrict (boxSet hG a b)).Sections) :=
  (τ.restrict (boxSet hG a b)).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))

/-- The equivariant `K_0` of the suspended sections over a box. -/
abbrev BoxK (j : ℕ) (a b : ι → ℝ) : Type _ :=
  (τ.boxAction hG j a b).k0

/-- **The groups of boxes with their restrictions.** -/
def boxRestriction : BoxRestriction (τ.BoxK hG) where
  res {_ _ _ a' b'} h₁ h₂ := AlgAction.k0Map
    (mapValues _ (τ.restrictMap (boxSet_mono hG h₁ h₂) (isClosed_boxSet hG hc a' b'))
      (τ.continuous_restrictMap _ _))
    ((τ.isEquivariant_restrictMap _ _).mapValues _)
  res_self x := AlgAction.k0Map_eq_id _ (fun _ => rfl) x
  res_res _ _ _ _ x := (AlgAction.k0Map_k0Map _ _ x).trans
    (AlgAction.k0Map_congr _ _ (fun _ => rfl) x)

variable [T2Space X] [LocallyCompactSpace X]

section Faces

variable [DecidableEq ι] {a b : ι → ℝ} {i : ι} {t : ℝ}

/-- The sections over a box, its two halves and their face form a pullback square. -/
theorem isPullbackSquare_boxSet (hl : a i ≤ t) (hu : t ≤ b i) :
    AlgAction.IsPullbackSquare (τ.restrict (boxSet hG a b)).sectionsAction
      (τ.restrict (boxSet hG a (update b i t))).sectionsAction
      (τ.restrict (boxSet hG (update a i t) b)).sectionsAction
      (τ.restrict (boxSet hG (update a i t) (update b i t))).sectionsAction
      (τ.restrictMap (boxSet_mono hG le_rfl (update_le_self_iff.2 hu)) (isClosed_boxSet hG hc _ _))
      (τ.restrictMap (boxSet_mono hG (le_update_self_iff.2 hl) le_rfl) (isClosed_boxSet hG hc _ _))
      (τ.restrictMap (boxSet_mono hG (le_update_self_iff.2 hl) le_rfl) (isClosed_boxSet hG hc _ _))
      (τ.restrictMap (boxSet_mono hG le_rfl (update_le_self_iff.2 hu))
        (isClosed_boxSet hG hc _ _)) :=
  τ.isPullbackSquare_restrictMap
    (boxSet_mono hG le_rfl (update_le_self_iff.2 hu))
    (boxSet_mono hG (le_update_self_iff.2 hl) le_rfl)
    (boxSet_mono hG (le_update_self_iff.2 hl) le_rfl)
    (boxSet_mono hG le_rfl (update_le_self_iff.2 hu))
    (fun x hx => (le_total (c x i) t).imp
      (fun h => ⟨hx.1, le_update_iff.2 ⟨h, fun k _ => hx.2 k⟩⟩)
      fun h => ⟨update_le_iff.2 ⟨h, fun k _ => hx.1 k⟩, hx.2⟩)
    (fun _ hx => ⟨hx.2.1, hx.1.2⟩) (isClosed_boxSet hG hc _ _) (isClosed_boxSet hG hc _ _)
    (isClosed_boxSet hG hc _ _)

end Faces

/-- The radii of the boxes that shrink to a point. -/
private theorem eq_of_forall_abs_le {x y : ℝ} (h : ∀ k : ℕ, |x - y| ≤ 1 / ((k : ℝ) + 1)) :
    x = y := by
  refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_forall_gt fun ε hε => ?_) (abs_nonneg _)))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (h k).trans_lt hk

/-- A class over the first of a shrinking sequence of boxes that dies over the point where they
meet dies over one of them. -/
theorem exists_res_eq_zero {j : ℕ} {q : ι → ℝ} (lo hi : ℕ → ι → ℝ) (hlo : Monotone lo)
    (hhi : Antitone hi) (h₁ : ∀ k, lo k ≤ q) (h₂ : ∀ k, q ≤ hi k)
    (hmeet : ∀ y : ι → ℝ, (∀ k, lo k ≤ y ∧ y ≤ hi k) → y = q) (x : τ.BoxK hG j (lo 0) (hi 0))
    (hx : (τ.boxRestriction hG hc).res (h₁ 0) (h₂ 0) x = 0) :
    ∃ k, (τ.boxRestriction hG hc).res (hlo (Nat.zero_le k)) (hhi (Nat.zero_le k)) x = 0 := by
  have hL := τ.isLimitCone_restrictMap (S := boxSet hG q q) (fun k => boxSet hG (lo k) (hi k))
    (fun {k l} h => boxSet_mono hG (hlo h) (hhi h))
    (fun k l => ⟨max k l, le_max_left _ _, le_max_right _ _⟩)
    (fun k => isClosed_boxSet hG hc _ _) (isClosed_boxSet hG hc q q)
    (fun k => boxSet_mono hG (h₁ k) (h₂ k))
    (fun y hy => by
      have hy' : c y = q := hmeet _ fun k => Set.mem_iInter.1 hy k
      exact ⟨hy'.ge, hy'.le⟩)
  have hL' := hL.mapValues (EuclideanSpace ℝ (Fin j))
    (fun k => τ.surjective_restrictMap _ _ (isClosed_boxSet hG hc _ _))
    (fun h => τ.continuous_restrictMap _ _)
  obtain ⟨k, _, hk⟩ := hL'.exists_k0Map_eq_zero (i := 0) x hx
  exact ⟨k, hk⟩

/-- A class that dies over a point dies over the boxes near it. -/
theorem exists_nhds_boxRestriction [Fintype ι] {j : ℕ} {a b q : ι → ℝ} (ha : a ≤ q) (hb : q ≤ b)
    (x : τ.BoxK hG j a b) (hx : (τ.boxRestriction hG hc).res ha hb x = 0) :
    ∃ W ∈ 𝓝 q, ∀ a' b' (h₁ : a ≤ a') (_ : a' ≤ b') (h₃ : b' ≤ b), Icc a' b' ⊆ W →
      (τ.boxRestriction hG hc).res h₁ h₃ x = 0 := by
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr : ∀ k, 0 < r k := fun k => by positivity
  have hr' : ∀ {k l}, k ≤ l → r l ≤ r k := fun {k l} h => Nat.one_div_le_one_div h
  let lo : ℕ → ι → ℝ := fun k i => max (a i) (q i - r k)
  let hi : ℕ → ι → ℝ := fun k i => min (b i) (q i + r k)
  have hlo : ∀ k, lo k ≤ q := fun k i => max_le (ha i) (by linarith [hr k])
  have hhi : ∀ k, q ≤ hi k := fun k i => le_min (hb i) (by linarith [hr k])
  have hlo' : ∀ k, a ≤ lo k := fun k i => le_max_left _ _
  have hhi' : ∀ k, hi k ≤ b := fun k i => min_le_left _ _
  obtain ⟨k, hk⟩ := τ.exists_res_eq_zero hG hc lo hi
    (fun k l h i => max_le_max le_rfl (sub_le_sub_left (hr' h) _))
    (fun k l h i => min_le_min le_rfl (add_le_add le_rfl (hr' h))) hlo hhi
    (fun y hy => funext fun i => eq_of_forall_abs_le fun k => abs_sub_le_iff.2
      ⟨by linarith [((hy k).2 i).trans (min_le_right (b i) (q i + r k))],
        by linarith [(le_max_right (a i) (q i - r k)).trans ((hy k).1 i)]⟩)
    ((τ.boxRestriction hG hc).res (hlo' 0) (hhi' 0) x) (by rw [BoxRestriction.res_res, hx])
  rw [BoxRestriction.res_res] at hk
  refine ⟨Metric.ball q (r k), Metric.ball_mem_nhds q (hr k), fun a' b' h₁ h₂ h₃ hsub => ?_⟩
  have hmem : ∀ y ∈ Icc a' b', ∀ i, |y i - q i| < r k := fun y hy i => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y q i).trans_lt (Metric.mem_ball.1 (hsub hy))
  have e₁ : lo k ≤ a' := fun i => max_le (h₁ i)
    (by linarith [(abs_lt.1 (hmem a' ⟨le_rfl, h₂⟩ i)).1])
  have e₂ : b' ≤ hi k := fun i => le_min (h₃ i)
    (by linarith [(abs_lt.1 (hmem b' ⟨h₂, le_rfl⟩ i)).2])
  rw [← (τ.boxRestriction hG hc).res_res (hlo' k) (hhi' k) e₁ e₂ x, hk, map_zero]

/-- **The groups of boxes glue, vanish from the halves and are continuous at points.** -/
theorem isBoxSystem [Fintype ι] [DecidableEq ι] (a₀ b₀ : ι → ℝ) :
    IsBoxSystem (τ.boxRestriction hG hc) a₀ b₀ where
  exists_glue {j _ _ _ _} _ _ _ hl hu _ _ he :=
    ((τ.isPullbackSquare_boxSet hG hc hl hu).zeroAtInfty
      (EuclideanSpace ℝ (Fin j))).exists_k0Map_eq he
  eq_zero {j _ _ _ _} _ _ _ hl hu _ hs h₁ h₂ :=
    ((τ.isPullbackSquare_boxSet hG hc hl hu).zeroAtInfty
      (EuclideanSpace ℝ (Fin j))).eq_zero_of_k0Map_eq_zero
      (AlgAction.surjective_k0Map_mapValues_real
        (τ.isPullbackSquare_boxSet hG hc hl hu).equivariant_left
        (τ.continuous_restrictMap _ _) j hs) h₁ h₂
  exists_nhds _ _ ha hb x hx := τ.exists_nhds_boxRestriction hG hc ha hb x hx

end CompactOperatorBundle

end KTheory
