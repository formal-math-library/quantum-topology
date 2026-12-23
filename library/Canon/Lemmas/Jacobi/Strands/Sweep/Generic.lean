/-
Lines of configurations that stay on one level, and crossings on a given line of parameters.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Classify
import Canon.Lemmas.Jacobi.Strands.Sweep.Level

/-!
# Lines of configurations in general position

Let the velocity `v` of the feet separate whatever the velocity `w` separates.  Then for almost all
slopes the line of configurations of a connected diagram without rigid sets is not on one level,
unless it has no direction at all; and a crossing of a constraint with distinct feet is not on a
given line of parameters.

## Main results

* `Jacobi.Strands.volume_fiber`: collapsed configurations with equations on the parameters.
* `Jacobi.Strands.ae_direction_eq_zero`
* `Jacobi.Strands.ae_crossing_off_line`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Module
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))
  {T : Finset (HalfEdge (Fin t) (Fin s))}

/-- The half-edges whose edge joins vertices with one representative. -/
def sameSlots (r : Fin t ⊕ Fin s → Fin t ⊕ Fin s) : Finset (HalfEdge (Fin t) (Fin s)) :=
  Finset.univ.filter fun h => r (vertexOf h) = r (vertexOf (D.pair h))

theorem mem_sameSlots {r : Fin t ⊕ Fin s → Fin t ⊕ Fin s} {h : HalfEdge (Fin t) (Fin s)} :
    h ∈ sameSlots D r ↔ r (vertexOf h) = r (vertexOf (D.pair h)) := by
  rw [sameSlots, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- The slopes of the configurations on a fibre of an affine map that has too few dimensions. -/
theorem volume_fiber {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Finset (HalfEdge (Fin t) (Fin s)))
    (Z : Finset (HalfEdge (Fin t) (Fin s))) (f : PlaneCoord t s →ᵃ[ℝ] V) (y : V)
    (hdim : finrank ℝ (LinearMap.ker f.linear) + Z.card <
      Fintype.card (HalfEdge (Fin t) (Fin s))) :
    volume {u : HalfEdge (Fin t) (Fin s) → ℝ | ∃ x, f x = y ∧ ∀ h ∉ Z,
      (planeSystem p v w col D T).den h x ≠ 0 ∧
        (planeSystem p v w col D T).num h x = u h * (planeSystem p v w col D T).den h x} = 0 := by
  set W := (AffineSubspace.mk' y (⊥ : Submodule ℝ V)).comap f
  have hdir : W.direction ≤ LinearMap.ker f.linear := by
    rw [AffineSubspace.direction_eq_vectorSpan, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y', hy, rfl⟩
    simp only [W, AffineSubspace.coe_comap, mem_preimage, SetLike.mem_coe,
      AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_bot, sub_eq_zero] at hx hy ⊢
    rw [LinearMap.mem_ker, ← vsub_eq_sub, AffineMap.linearMap_vsub, hx, hy, vsub_self]
  refine measure_mono_null (fun u hu => ?_)
    ((planeSystem p v w col D T).volume_collapsed Z W
      (lt_of_le_of_lt (Nat.add_le_add_right (Submodule.finrank_mono hdir) _) hdim))
  obtain ⟨x, hx, hx'⟩ := hu
  exact ⟨x, by simp [W, AffineSubspace.mem_mk', hx], hx'⟩

/-- The offsets, the mean height and affine functions of the parameters. -/
def collapseMap {k : ℕ} (r : Fin t ⊕ Fin s → Fin t ⊕ Fin s)
    (G : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin k → ℝ)) :
    PlaneCoord t s →ᵃ[ℝ] ((movedSlots r → ℝ) × ℝ) × (Fin k → ℝ) :=
  ((offset p v w col r).prod (planeSystem p v w col D ∅).norm).prod
    (G.comp (LinearMap.funLeft ℝ ℝ (Sum.inr : Fin 2 → LineIndex (HalfEdge (Fin t) (Fin s))) :
      PlaneCoord t s →ₗ[ℝ] (Fin 2 → ℝ)).toAffineMap)

theorem collapseMap_apply {k : ℕ} (r : Fin t ⊕ Fin s → Fin t ⊕ Fin s)
    (G : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin k → ℝ)) (x : PlaneCoord t s) :
    collapseMap p v w col D r G x =
      ((offset p v w col r x, (planeSystem p v w col D T).norm x), G (planeParameter x)) := rfl

/-- The dimension of the collapsed configurations with equations on the parameters. -/
theorem finrank_collapseMap_ker {k : ℕ} (hs : 0 < s) {r : Fin t ⊕ Fin s → Fin t ⊕ Fin s}
    (hr : IsRepresentative col r) {G : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin k → ℝ)}
    (hG : Function.Surjective G.linear) :
    finrank ℝ (LinearMap.ker (collapseMap p v w col D r G).linear) + ((movedSlots r).card + 1 + k) =
      Fintype.card (HalfEdge (Fin t) (Fin s)) + 2 := by
  set τ : PlaneCoord t s := Sum.elim (fun h => if slotIndex h = 2 then 1 else 0) 0 with hτ
  have hτo : (offset p v w col r).linear τ = 0 := by
    funext h
    have hτp : ∀ a (i : Fin 3), (planePoint p v w col a i).linear τ = if i = 2 then 1 else 0 := by
      rintro (a | l) i <;> fin_cases i <;>
        simp [planePoint, footMap, planeCoordinate, hτ, slotIndex]
    rw [offset_linear_apply, hτp, hτp, sub_self]
    rfl
  have hτn : (planeSystem p v w col D ∅).norm.linear τ = 1 := by
    simp [planeSystem, hτ, slotIndex, show (s : ℝ) ≠ 0 by positivity]
  have hsurj : Function.Surjective (collapseMap p v w col D r G).linear := fun y => by
    obtain ⟨P, hP⟩ := hG y.2
    set x₁ : PlaneCoord t s := Sum.elim 0 P
    set x₂ := x₁ + movedPart r (y.1.1 - (offset p v w col r).linear x₁)
    refine ⟨x₂ + (y.1.2 - (planeSystem p v w col D ∅).norm.linear x₂) • τ, ?_⟩
    set ρ := LinearMap.funLeft ℝ ℝ (Sum.inr : Fin 2 → LineIndex (HalfEdge (Fin t) (Fin s)))
    have hρ1 : ρ x₁ = P := rfl
    have hρ2 : ∀ z, ρ (movedPart r z) = 0 := fun z => rfl
    have hρ3 : ρ τ = 0 := rfl
    simp [collapseMap, AffineMap.prod_linear, x₂, hρ1, hρ2, hρ3, hP, hτo, hτn,
      linear_offset_movedPart p v w col hr, ρ]
  have := LinearMap.finrank_range_add_finrank_ker (collapseMap p v w col D r G).linear
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_prod, finrank_prod, finrank_self,
    finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
    Fintype.card_coe, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at this
  omega

variable {p v w col D} in
/-- The coincidences of a configuration of a line as representatives. -/
theorem exists_representative (hT : D.IsEdgeDirection T) (hs : 0 < s)
    {u : HalfEdge (Fin t) (Fin s) → ℝ} {x : PlaneCoord t s}
    (hx : (planeSystem p v w col D T).OnLine u x)
    (hcol : ∀ l l', (∀ i, planePoint (t := t) p v w col (Sum.inr l) i x =
      planePoint p v w col (Sum.inr l') i x) → col l = col l') :
    ∃ r, IsRepresentative col r ∧ offset p v w col r x = 0 ∧
      (∀ h ∉ sameSlots D r, (planeSystem p v w col D T).den h x ≠ 0) ∧
      (∀ l, ∃ l', r (Sum.inr l) = Sum.inr l') ∧
      ∀ a b, r a = r b ↔ ∀ i, planePoint p v w col a i x = planePoint p v w col b i x := by
  set P : Fin t ⊕ Fin s → Finset (Fin t ⊕ Fin s) := pointSet p v w col x
  have hself : ∀ a, a ∈ P a := fun a => (mem_pointSet col).2 fun _ => rfl
  have hex : ∀ Q : Finset (Fin t ⊕ Fin s), ∃ g, Q.Nonempty →
      g ∈ Q ∧ ∀ l, Sum.inr l ∈ Q → ∃ l', g = Sum.inr l' := fun Q => by
    by_cases hl : ∃ l, Sum.inr l ∈ Q
    · obtain ⟨l, hl⟩ := hl
      exact ⟨_, fun _ => ⟨hl, fun _ _ => ⟨l, rfl⟩⟩⟩
    · rcases Q.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨Sum.inr ⟨0, hs⟩, fun h => absurd h (by simp)⟩
      · exact ⟨a, fun _ => ⟨ha, fun l h => absurd ⟨l, h⟩ hl⟩⟩
  choose g hg using hex
  have hgr : ∀ a, g (P a) ∈ P a := fun a => (hg _ ⟨a, hself a⟩).1
  have hleg : ∀ l, ∃ l', g (P (Sum.inr l)) = Sum.inr l' := fun l =>
    (hg _ ⟨_, hself _⟩).2 l (hself _)
  have hiff : ∀ a b, g (P a) = g (P b) ↔
      ∀ i, planePoint p v w col a i x = planePoint p v w col b i x := fun a b =>
    ⟨fun e i => by
      rw [← (mem_pointSet col).1 (hgr a) i, e, (mem_pointSet col).1 (hgr b) i],
    fun e => congrArg g (pointSet_eq col ((mem_pointSet col).2 e))⟩
  refine ⟨fun a => g (P a), ⟨fun a => congrArg g (pointSet_eq col (hgr a)), fun l => ?_⟩, ?_,
    fun h hh h0 => ?_, hleg, hiff⟩
  · obtain ⟨l', hl'⟩ := hleg l
    refine ⟨l', hl', hcol _ _ fun i => ?_⟩
    have := (mem_pointSet col).1 (hgr (Sum.inr l)) i
    rw [hl'] at this
    exact this.symm
  · funext h
    rw [offset_apply, Pi.zero_apply, sub_eq_zero]
    exact ((mem_pointSet col).1 (hgr _) _).symm
  · refine hh ((mem_sameSlots D).2 ?_)
    have key : ∀ h, planeDiff p v w col D h 2 x = 0 →
        g (P (vertexOf h)) = g (P (vertexOf (D.pair h))) := fun h h0 => (hiff _ _).2 fun i => by
      have := planeDiff_eq_zero p v w col D hT hx h0 i
      simp only [planeDiff, AffineMap.coe_sub, Pi.sub_apply, sub_eq_zero] at this
      exact this.symm
    rw [planeSystem_den, tailIn] at h0
    split_ifs at h0
    · exact key h h0
    · exact (by simpa [D.pair_pair] using (key _ h0).symm)

variable {col D} in
/-- Where nothing is rigid and not all vertices coincide, the coincidences lose no dimension. -/
theorem card_sameSlots_le {col' : Fin s → Fin n} (hR : ∀ S', ¬IsRigid col D S')
    (hconn : ∀ a b, D.Linked a b) {r : Fin t ⊕ Fin s → Fin t ⊕ Fin s}
    (hr : IsRepresentative col' r) (hleg : ∀ l, ∃ l', r (Sum.inr l) = Sum.inr l')
    (hall : ¬∀ a b, r a = r b) : (sameSlots D r).card ≤ (movedSlots r).card := by
  set R := fun h : HalfEdge (Fin t) (Fin s) => r (vertexOf h)
  suffices h : (Finset.univ \ movedSlots r).card ≤ (Finset.univ \ sameSlots D r).card by
    have e1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (movedSlots r))
    have e2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (sameSlots D r))
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := R) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ \ sameSlots D r) (f := R)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_le_sum fun a _ => ?_
  set P := Finset.univ.filter fun b => r b = a
  have hmemP : ∀ b, b ∈ P ↔ r b = a := fun b => by simp [P]
  have houter : (Finset.univ \ sameSlots D r).filter (fun h => R h = a) = outerSlots D P := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_sameSlots,
      mem_outerSlots, hmemP, R]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun e => h1 (h2.trans e.symm)⟩,
      fun ⟨h1, h2⟩ => ⟨fun e => h2 (e.symm.trans h1), h1⟩⟩
  have hslots : (Finset.univ \ movedSlots r).filter (fun h => R h = a) =
      Finset.univ.filter fun h => vertexOf h = a ∧ r a = a := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_movedSlots,
      not_not, R]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm.trans h2, by rw [← h2, hr.idem]⟩,
      fun ⟨h1, h2⟩ => ⟨by rw [h1, h2], by rw [h1, h2]⟩⟩
  rw [houter, hslots]
  by_cases ha : r a = a
  swap
  · simp [ha]
  simp only [ha, and_true]
  rcases (innerSlots D P).eq_empty_or_nonempty with h0 | h0
  · refine Finset.card_le_card fun h hh => mem_outerSlots.2 ?_
    have hv := (Finset.mem_filter.1 hh).2
    have hP : vertexOf h ∈ P := (hmemP _).2 (by rw [hv, ha])
    exact ⟨hP, fun h' => by simpa [h0] using mem_innerSlots.2 ⟨hP, h'⟩⟩
  rcases a with b | l
  · -- no leg is at the point of a vertex that represents it
    have hno : ∀ l, Sum.inr l ∉ P := fun l hl => by
      obtain ⟨l', hl'⟩ := hleg l
      rw [hmemP, hl'] at hl
      exact Sum.inr_ne_inl hl
    have hcost : pointCost P = 3 := if_neg fun ⟨l, hl⟩ => hno l hl
    have h3 : 3 < (outerSlots D P).card := by
      by_contra hle
      exact hR P ⟨fun l _ hl => absurd hl (hno l), h0, hcost ▸ not_lt.1 hle⟩
    refine le_trans (le_trans (Finset.card_le_card
      (t := Finset.univ.image fun i : Fin 3 => Sum.inl (b, i)) fun h hh => ?_)
      (le_trans Finset.card_image_le (by simp))) h3.le
    have := (Finset.mem_filter.1 hh).2
    rcases h with ⟨c, i⟩ | l
    · obtain rfl : c = b := Sum.inl_injective this
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · exact absurd this Sum.inr_ne_inl
  · refine le_trans (Finset.card_le_one.2 fun h hh h' hh' => ?_) (Finset.card_pos.2 ?_)
    · have e := (Finset.mem_filter.1 hh).2
      have e' := (Finset.mem_filter.1 hh').2
      rcases h with ⟨c, i⟩ | k
      · exact absurd e Sum.inl_ne_inr
      rcases h' with ⟨c, i⟩ | k'
      · exact absurd e' Sum.inl_ne_inr
      exact congrArg Sum.inr ((Sum.inr_injective e).trans (Sum.inr_injective e').symm)
    · rw [Finset.nonempty_iff_ne_empty]
      intro hnone
      have hclosed : ∀ b c, D.Adj b c → (b ∈ P ↔ c ∈ P) := by
        rintro b c ⟨h, rfl, rfl⟩
        have h1 : h ∉ outerSlots D P := by simp [hnone]
        have h2 : D.pair h ∉ outerSlots D P := by simp [hnone]
        rw [mem_outerSlots] at h1 h2
        rw [D.pair_pair] at h2
        tauto
      have hmem : ∀ b, b ∈ P := fun b => by
        induction hconn (Sum.inr l) b with
        | refl => exact (hmemP _).2 ha
        | tail _ h ih => exact (hclosed _ _ h).1 ih
      exact hall fun b c => ((hmemP b).1 (hmem b)).trans ((hmemP c).1 (hmem c)).symm

/-- A point of another plane with the same linear part. -/
theorem planePoint_zero_eq {v' w' : Feet n} {col' : Fin s → Fin n} {x : PlaneCoord t s}
    (hfeet : ∀ l j, x (Sum.inr 0) * v' (col' l) j + x (Sum.inr 1) * w' (col' l) j =
      x (Sum.inr 0) * v (col l) j + x (Sum.inr 1) * w (col l) j)
    (a : Fin t ⊕ Fin s) (i : Fin 3) :
    planePoint 0 v' w' col' a i x = (planePoint p v w col a i).linear x := by
  rcases a with b | l
  · rfl
  · have h0 := hfeet l 0
    have h1 := hfeet l 1
    fin_cases i <;> simp [planePoint, footMap, planeCoordinate]
    · linarith
    · linarith

/-- A multiple of the direction is a configuration of the plane with the same linear part. -/
theorem onLine_smul_direction {v' w' : Feet n} {col' : Fin s → Fin n}
    {u : HalfEdge (Fin t) (Fin s) → ℝ} (c : ℝ)
    (hfeet : ∀ l j, (c • (planeSystem p v w col D T).direction u) (Sum.inr 0) * v' (col' l) j +
      (c • (planeSystem p v w col D T).direction u) (Sum.inr 1) * w' (col' l) j =
      (c • (planeSystem p v w col D T).direction u) (Sum.inr 0) * v (col l) j +
      (c • (planeSystem p v w col D T).direction u) (Sum.inr 1) * w (col l) j) :
    (planeSystem 0 v' w' col' D T).OnLine u (c • (planeSystem p v w col D T).direction u) := by
  set L := planeSystem p v w col D T with hL
  set x := c • L.direction u
  have e : ∀ h i, planeDiff 0 v' w' col' D h i x = (planeDiff p v w col D h i).linear x :=
    fun h i => by
      simp [planeDiff, planePoint_zero_eq p v w col hfeet]
  refine ⟨fun h => ?_, ?_⟩
  · have := L.num_direction u h
    simp only [hL, planeSystem_num, planeSystem_den] at this
    simp only [planeSystem_num, planeSystem_den, e]
    simp only [x, map_smul, smul_eq_mul, hL, this]
    ring
  · have := L.norm_direction u
    have e1 : (planeSystem 0 v' w' col' D T).norm x = L.norm.linear x := by
      simp [hL, planeSystem]
    rw [e1, map_smul, this, smul_zero]

/-- Feet moving by a translation leave no direction. -/
theorem direction_eq_zero_of_translation (hs : 0 < s)
    (hv : ∀ l l', v (col l) = v (col l') ∧ w (col l) = w (col l'))
    (u : HalfEdge (Fin t) (Fin s) → ℝ) : (planeSystem p v w col D T).direction u = 0 := by
  set L := planeSystem p v w col D T with hL
  obtain ⟨l₀⟩ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  -- the translation along a direction of the parameters
  set π : ℝ → ℝ → PlaneCoord t s := fun a b => Sum.elim
    (Sum.elim (fun q => ![a * v (col l₀) 0 + b * w (col l₀) 0,
      a * v (col l₀) 1 + b * w (col l₀) 1, 0] q.2) fun _ => 0) ![a, b]
  have hpt : ∀ a b z i, (planePoint p v w col z i).linear (π a b) =
      ![a * v (col l₀) 0 + b * w (col l₀) 0, a * v (col l₀) 1 + b * w (col l₀) 1, 0] i := by
    intro a b z i
    rcases z with z | l
    · simp [planePoint, planeCoordinate, π]
    · fin_cases i <;> simp [planePoint, footMap, planeCoordinate, π, (hv l l₀).1, (hv l l₀).2,
        mul_comm]
  have hdiff : ∀ a b h i, (planeDiff p v w col D h i).linear (π a b) = 0 := fun a b h i => by
    simp [planeDiff, hpt]
  have key : ∀ c : PlaneCoord t s →ᵃ[ℝ] ℝ, (L.borderedMatrix c u).det = 0 := fun c => by
    obtain ⟨a, b, hne, hc⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ c.linear (π a b) = 0 := by
      have hlin : ∀ a b, π a b = a • π 1 0 + b • π 0 1 := fun a b => by
        funext i
        rcases i with (⟨z, i⟩ | l) | i
        · fin_cases i
          · simp [π]
          · simp [π]
          · simp [π]
        · simp [π]
        · fin_cases i <;> simp [π]
      by_cases h : c.linear (π 0 1) = 0
      · exact ⟨0, 1, Or.inr one_ne_zero, h⟩
      · refine ⟨c.linear (π 0 1), -c.linear (π 1 0), Or.inl h, ?_⟩
        rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨π a b, fun h => ?_, funext fun i => ?_⟩
    · have h0 := congrFun h (Sum.inr 0)
      have h1 := congrFun h (Sum.inr 1)
      simp [π] at h0 h1
      exact hne.elim (· h0) (· h1)
    · rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec]
      rcases i with h | i
      · simp [LineSystem.bordered, hL, planeSystem_num, planeSystem_den, hdiff]
      · fin_cases i
        · simp [LineSystem.bordered, LineSystem.extendSlopes, hL, planeSystem, π]
        · simp [LineSystem.bordered, LineSystem.extendSlopes, hc]
  funext i
  have := L.linear_direction (planeCoordinate i) u
  rw [key] at this
  simpa [planeCoordinate] using this

/-- **A line is for almost all slopes not on one level**, unless it has no direction. -/
theorem ae_direction_eq_zero (hT : D.IsEdgeDirection T) (hgen : ∀ a b, v a = v b → w a = w b)
    (hconn : ∀ a b, D.Linked a b) (hR : ∀ S', ¬IsRigid col D S') :
    ∀ᵐ u : HalfEdge (Fin t) (Fin s) → ℝ, levelRate p v w col D T u = 0 →
      (planeSystem p v w col D T).direction u = 0 := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    refine ae_of_all _ fun u _ => funext fun i => ?_
    have := (planeSystem p v w col D T).linear_direction (planeCoordinate i) u
    rw [Matrix.det_eq_zero_of_row_eq_zero (Sum.inr 0) fun j => by
      rw [LineSystem.borderedMatrix_inr_zero]; simp [planeSystem]] at this
    simpa [planeCoordinate] using this
  obtain ⟨l₀⟩ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  by_cases hv : ∀ l l', v (col l) = v (col l')
  · exact ae_of_all _ fun u _ => direction_eq_zero_of_translation p v w col D hs
      (fun l l' => ⟨hv l l', hgen _ _ (hv l l')⟩) u
  -- the colours by the classes of the velocities, and a single colour
  have hexc : ∀ c : Fin n, ∃ c', v c' = v c ∧ ∀ b, v b = v c → c' ≤ b := fun c =>
    let ⟨c', h1, h2⟩ := Finset.exists_min_image (Finset.univ.filter fun b => v b = v c) id
      ⟨c, by simp⟩
    ⟨c', (Finset.mem_filter.1 h1).2, fun b hb => h2 b (by simp [hb])⟩
  choose rep hrep hmin using hexc
  set col₁ : Fin s → Fin n := fun l => rep (col l)
  set col₂ : Fin s → Fin n := fun _ => col l₀
  have hclass : ∀ {a b}, v a = v b → rep a = rep b := fun {a b} e =>
    le_antisymm (hmin a _ ((hrep b).trans e.symm)) (hmin b _ ((hrep a).trans e))
  have h1 : ∀ᵐ u : HalfEdge (Fin t) (Fin s) → ℝ, ∀ r, IsRepresentative col₁ r →
      (sameSlots D r).card ≤ (movedSlots r).card →
      ¬∃ x, collapseMap 0 v w col₁ D r (AffineMap.id ℝ (Fin 2 → ℝ)) x = ((0, 0), ![1, 0]) ∧
        ∀ h ∉ sameSlots D r, (planeSystem 0 v w col₁ D T).den h x ≠ 0 ∧
          (planeSystem 0 v w col₁ D T).num h x = u h * (planeSystem 0 v w col₁ D T).den h x := by
    refine ae_all_iff.2 fun r => ?_
    by_cases hr : IsRepresentative col₁ r ∧ (sameSlots D r).card ≤ (movedSlots r).card
    · have hd := finrank_collapseMap_ker 0 v w col₁ D hs hr.1
        (G := AffineMap.id ℝ (Fin 2 → ℝ)) Function.surjective_id
      rw [ae_iff]
      refine measure_mono_null (fun u hu => ?_) (volume_fiber 0 v w col₁ D T (sameSlots D r)
        (collapseMap 0 v w col₁ D r (AffineMap.id ℝ (Fin 2 → ℝ))) ((0, 0), ![1, 0])
        (by have := hr.2; omega))
      simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hu
      exact hu.2.2
    · exact ae_of_all _ fun u h1 h2 => absurd ⟨h1, h2⟩ hr
  have h2 : ∀ᵐ u : HalfEdge (Fin t) (Fin s) → ℝ,
      ∀ (r : Fin t ⊕ Fin s → Fin t ⊕ Fin s) (j : HalfEdge (Fin t) (Fin s)),
      IsRepresentative col₂ r → (sameSlots D r).card ≤ (movedSlots r).card →
      ¬∃ x, (collapseMap 0 0 0 col₂ D r (AffineMap.id ℝ (Fin 2 → ℝ))).prod
          (planeCoordinate (Sum.inl j)) x = (((0, 0), 0), 1) ∧
        ∀ h ∉ sameSlots D r, (planeSystem 0 0 0 col₂ D T).den h x ≠ 0 ∧
          (planeSystem 0 0 0 col₂ D T).num h x = u h * (planeSystem 0 0 0 col₂ D T).den h x := by
    refine ae_all_iff.2 fun r => ae_all_iff.2 fun j => ?_
    by_cases hr : IsRepresentative col₂ r ∧ (sameSlots D r).card ≤ (movedSlots r).card
    · have hd := finrank_collapseMap_ker 0 0 0 col₂ D hs hr.1
        (G := AffineMap.id ℝ (Fin 2 → ℝ)) Function.surjective_id
      have hle : finrank ℝ (LinearMap.ker
          ((collapseMap 0 0 0 col₂ D r (AffineMap.id ℝ (Fin 2 → ℝ))).prod
            (planeCoordinate (Sum.inl j))).linear) ≤
          finrank ℝ (LinearMap.ker
            (collapseMap 0 0 0 col₂ D r (AffineMap.id ℝ (Fin 2 → ℝ))).linear) :=
        Submodule.finrank_mono fun x hx => by
          rw [LinearMap.mem_ker, AffineMap.prod_linear, LinearMap.prod_apply] at hx
          exact LinearMap.mem_ker.2 (congrArg Prod.fst hx)
      rw [ae_iff]
      refine measure_mono_null (fun u hu => ?_) (volume_fiber 0 0 0 col₂ D T (sameSlots D r)
        ((collapseMap 0 0 0 col₂ D r (AffineMap.id ℝ (Fin 2 → ℝ))).prod
            (planeCoordinate (Sum.inl j))) (((0, 0), 0), 1) (by have := hr.2; omega))
      simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hu
      exact hu.2.2
    · exact ae_of_all _ fun u h1 h2 => absurd ⟨h1, h2⟩ hr
  filter_upwards [h1, h2] with u hu1 hu2 hrate
  by_contra hne
  set d := (planeSystem p v w col D T).direction u with hd
  rw [levelRate, ← hd] at hrate
  have honly : ∀ (v' w' : Feet n) (col' : Fin s → Fin n) (c : ℝ),
      (∀ l j, (c • d) (Sum.inr 0) * v' (col' l) j + (c • d) (Sum.inr 1) * w' (col' l) j =
        (c • d) (Sum.inr 0) * v (col l) j + (c • d) (Sum.inr 1) * w (col l) j) →
      (∀ l l', (∀ i, planePoint (t := t) 0 v' w' col' (Sum.inr l) i (c • d) =
        planePoint 0 v' w' col' (Sum.inr l') i (c • d)) → col' l = col' l') →
      (¬∀ a b i, planePoint 0 v' w' col' a i (c • d) = planePoint 0 v' w' col' b i (c • d)) →
      ∃ r, IsRepresentative col' r ∧ offset 0 v' w' col' r (c • d) = 0 ∧
        (planeSystem 0 v' w' col' D T).norm (c • d) = 0 ∧
        (sameSlots D r).card ≤ (movedSlots r).card ∧
        ∀ h ∉ sameSlots D r, (planeSystem 0 v' w' col' D T).den h (c • d) ≠ 0 ∧
          (planeSystem 0 v' w' col' D T).num h (c • d) =
            u h * (planeSystem 0 v' w' col' D T).den h (c • d) := by
    intro v' w' col' c hfeet hcol hall
    have hline := onLine_smul_direction p v w col D (T := T) (u := u) c hfeet
    rw [← hd] at hline
    obtain ⟨r, hr, ho, hden, hleg, hiff⟩ := exists_representative hT hs hline hcol
    exact ⟨r, hr, ho, hline.2, card_sameSlots_le hR hconn hr hleg
      (fun h => hall fun a b => (hiff a b).1 (h a b)), fun h hh => ⟨hden h hh, hline.1 h⟩⟩
  by_cases hα : d (Sum.inr 0) = 0
  · obtain ⟨j, hj⟩ : ∃ j, d (Sum.inl j) ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hne (funext fun i => ?_)
      rcases i with i | i
      · exact hall i
      · fin_cases i
        · exact hα
        · exact hrate
    obtain ⟨r, hr, ho, hn, hc, hout⟩ := honly 0 0 col₂ (d (Sum.inl j))⁻¹
      (fun l i => by simp [hα, hrate]) (fun _ _ _ => rfl) (fun hall => by
        -- all vertices at the foot and on the height zero
        set x := (d (Sum.inl j))⁻¹ • d
        have hn : (s : ℝ)⁻¹ * ∑ l : Fin s, x (Sum.inl (Sum.inr l)) = 0 := by
          rw [← planeSystem_norm_apply 0 (0 : Feet n) 0 col₂ D T]
          exact (onLine_smul_direction p v w col D (T := T) (u := u) (col' := col₂) (v' := 0)
            (w' := 0) _ fun l i => by simp [← hd, hα, hrate]).2
        have hzero : ∀ l, x (Sum.inl (Sum.inr l)) = 0 := fun l => by
          have e : ∀ l', x (Sum.inl (Sum.inr l')) = x (Sum.inl (Sum.inr l)) :=
            fun l' => hall (Sum.inr l') (Sum.inr l) 2
          simpa [Finset.sum_congr rfl fun l' _ => e l', show (s : ℝ) ≠ 0 by positivity] using hn
        have hone : x (Sum.inl j) = 1 := inv_mul_cancel₀ hj
        rcases j with ⟨a, i⟩ | l
        · have hi := hall (Sum.inl a) (Sum.inr l₀) i
          fin_cases i <;>
            simp [planePoint, footMap, planeCoordinate] at hi hone <;>
            first
              | (rw [hi, hzero] at hone; exact zero_ne_one hone)
              | (rw [hi] at hone; exact zero_ne_one hone)
        · exact zero_ne_one ((hzero l).symm.trans hone))
    refine hu2 r j hr hc ⟨_, Prod.ext ?_ (by simp [planeCoordinate, hj]), hout⟩
    change collapseMap 0 0 0 col₂ D r _ _ = _
    rw [collapseMap_apply _ _ _ _ D (T := T), ho, hn]
    simp [planeParameter, funext_iff, Fin.forall_fin_two, hα, hrate]
  · obtain ⟨r, hr, ho, hn, hc, hout⟩ := honly v w col₁ (d (Sum.inr 0))⁻¹
      (fun l i => by simp [col₁, hrep, hgen _ _ (hrep (col l))]) (fun l l' h => hclass (funext fun i => by
        have := h i.castSucc
        fin_cases i <;>
          simpa [planePoint, footMap, planeCoordinate, hrate, hα, col₁, hrep] using this))
      (fun hall => hv fun l l' => funext fun i => by
        have := hall (Sum.inr l) (Sum.inr l') i.castSucc
        fin_cases i <;>
          simpa [planePoint, footMap, planeCoordinate, hrate, hα, col₁, hrep] using this)
    refine hu1 r hr hc ⟨_, ?_, hout⟩
    rw [collapseMap_apply _ _ _ _ D (T := T), ho, hn]
    simp [planeParameter, funext_iff, Fin.forall_fin_two, hα, hrate]

variable (Φ : (LegPair col → SignType) → ℝ)

/-- Next to a crossing in a rigid position the oriented weight vanishes. -/
theorem sideWeight_eq_zero_of_isRigid {S : Finset (Fin t ⊕ Fin s)} (hS : IsRigid col D S)
    {c : Constraint t col} {u : HalfEdge (Fin t) (Fin s) → ℝ}
    (hc : constraintRate p v w col D T u c ≠ 0) (r : ℝ) (σ : SignType) :
    orientedWeight col T Φ (sideSigns (crossingValue p v w col D T c u)
      (fun c => constraintRate p v w col D T u c / r) σ) = 0 := by
  obtain ⟨h₀, hh₀⟩ := hS.2.1
  have hdet : ((planeSystem p v w col D T).borderedMatrix
      (planeConstraint p v w col D c) u).det ≠ 0 := by
    rwa [← LineSystem.linear_direction]
  have hline := (LineSystem.onLine_crossing hdet).1
  refine if_pos ⟨Sum.inl h₀, ?_⟩
  have ev : crossingValue p v w col D T c u (Sum.inl h₀) = 0 :=
    planeDiff_eq_zero_of_isRigid p v w col D hS hh₀ hdet hline
  have er : constraintRate p v w col D T u (Sum.inl h₀) = 0 := by
    have := planeDiff_eq_zero_of_isRigid p v w col D hS hh₀ hdet (hline.add_smul 1)
    rw [SlopeSystem.affine_add_smul, one_mul] at this
    exact (add_eq_left (a := crossingValue p v w col D T c u (Sum.inl h₀))).1 (this.trans ev.symm)
  simp [sideSigns, ev, er]

/-- A size that is not zero: no set is rigid. -/
theorem not_isRigid_of_levelSize {u : HalfEdge (Fin t) (Fin s) → ℝ}
    {k : Constraint t col × Bool} (hk : levelSize p v w col D T Φ u k ≠ 0)
    (S : Finset (Fin t ⊕ Fin s)) : ¬IsRigid col D S := by
  intro hS
  rw [levelSize] at hk
  split_ifs at hk with hc
  · exact hk rfl
  refine hk (mul_eq_zero_of_right _ ?_)
  simp [halfJump, sideWeight_eq_zero_of_isRigid p v w col D Φ hS hc]

/-- **For almost all slopes a jump with distinct feet is off a given line of parameters.** -/
theorem ae_crossing_off_line (hT : D.IsEdgeDirection T) {a b c₀ : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ u : HalfEdge (Fin t) (Fin s) → ℝ, ∀ k, levelSize p v w col D T Φ u k ≠ 0 →
      FeetDistinct p v w (planeParameter
        ((planeSystem p v w col D T).crossing (planeConstraint p v w col D k.1) u)) →
      a * (planeSystem p v w col D T).crossing (planeConstraint p v w col D k.1) u (Sum.inr 0) +
        b * (planeSystem p v w col D T).crossing (planeConstraint p v w col D k.1) u (Sum.inr 1) +
          c₀ ≠ 0 := by
  set G : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 1 → ℝ) := AffineMap.pi fun _ =>
    a • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).toAffineMap +
      b • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).toAffineMap +
      AffineMap.const ℝ (Fin 2 → ℝ) c₀ with hG
  have hGsurj : Function.Surjective G.linear := fun y => by
    rcases hab with h | h
    · refine ⟨![y 0 / a, 0], funext fun i => ?_⟩
      fin_cases i
      simp [hG, AffineMap.pi_linear]
      field_simp
    · refine ⟨![0, y 0 / b], funext fun i => ?_⟩
      fin_cases i
      simp [hG, AffineMap.pi_linear]
      field_simp
  have hgood : ∀ᵐ u : HalfEdge (Fin t) (Fin s) → ℝ, ∀ r, IsRepresentative col r →
      (sameSlots D r).card + 1 ≤ (movedSlots r).card → 0 < s →
      ¬∃ x, collapseMap p v w col D r G x = ((0, 0), 0) ∧
        ∀ h ∉ sameSlots D r, (planeSystem p v w col D T).den h x ≠ 0 ∧
          (planeSystem p v w col D T).num h x = u h * (planeSystem p v w col D T).den h x := by
    refine ae_all_iff.2 fun r => ?_
    by_cases hr : IsRepresentative col r ∧ (sameSlots D r).card + 1 ≤ (movedSlots r).card ∧ 0 < s
    · have hd := finrank_collapseMap_ker p v w col D hr.2.2 hr.1 (G := G) hGsurj
      rw [ae_iff]
      refine measure_mono_null (fun u hu => ?_) (volume_fiber p v w col D T (sameSlots D r)
        (collapseMap p v w col D r G) ((0, 0), 0) (by have := hr.2.1; omega))
      simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hu
      exact hu.2.2.2
    · exact ae_of_all _ fun u h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hr
  filter_upwards [hgood, ae_block_of_crossing p v w col D hT] with u hu hblock k hk hfeet hzero
  have hc : constraintRate p v w col D T u k.1 ≠ 0 := fun e => hk (if_pos e)
  have hdet : ((planeSystem p v w col D T).borderedMatrix
      (planeConstraint p v w col D k.1) u).det ≠ 0 := by
    rwa [← LineSystem.linear_direction]
  have hs : 0 < s := by
    by_contra h
    obtain rfl : s = 0 := by omega
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero (Sum.inr 0) fun j => by
      rw [LineSystem.borderedMatrix_inr_zero]; simp [planeSystem])
  set x := (planeSystem p v w col D T).crossing (planeConstraint p v w col D k.1) u
  obtain ⟨hline, -⟩ := LineSystem.onLine_crossing hdet
  have hR := not_isRigid_of_levelSize p v w col D Φ hk
  obtain ⟨S, hS, hSx⟩ := hblock k.1 hdet hfeet hR
  obtain ⟨a₀, ha₀, hrep, hcost⟩ := exists_anchor col
    (Finset.card_pos.1 (lt_of_lt_of_le Nat.zero_lt_two hS.two_le)) hS.col_eq
  set r := setRepresentative S a₀
  have hsame : sameSlots D r = innerSlots D S := by
    ext h
    rw [mem_sameSlots, mem_innerSlots]
    have hne := pair_vertex_ne hR h
    by_cases h1 : vertexOf h ∈ S <;> by_cases h2 : vertexOf (D.pair h) ∈ S <;>
      simp [r, setRepresentative, h1, h2, hne.symm]
    · exact fun e => h2 (e ▸ ha₀)
    · exact fun e => h1 (e.symm ▸ ha₀)
  have hcard := card_movedSlots_setRepresentative D ha₀
  rw [hcost, hS.card_outer] at hcard
  have hcoin : ∀ y z, r y = r z → ∀ i, planePoint p v w col y i x = planePoint p v w col z i x := by
    intro y z e i
    have aux : ∀ y, planePoint p v w col y i x = planePoint p v w col (r y) i x := fun y => by
      by_cases hy : y ∈ S
      · simpa [r, setRepresentative, hy] using (hSx y a₀).2 (Or.inr ⟨hy, ha₀⟩) i
      · simp [r, setRepresentative, hy]
    rw [aux y, e, ← aux z]
  refine hu r hrep (by
    rw [hsame]
    have e : r = setRepresentative S a₀ := rfl
    rw [← e] at hcard
    omega) hs ⟨x, ?_, fun h hh => ⟨fun h0 => hh ?_, hline.1 h⟩⟩
  · rw [collapseMap_apply (T := T)]
    refine Prod.ext (Prod.ext ?_ hline.2) (funext fun i => ?_)
    · funext h
      simp only [offset_apply, Pi.zero_apply, sub_eq_zero]
      exact hcoin _ _ (by rw [hrep.idem]) _
    · simpa [hG, planeParameter] using hzero
  · rw [hsame]
    have key : ∀ h, planeDiff p v w col D h 2 x = 0 → h ∈ innerSlots D S := fun h h0 => by
      rw [mem_innerSlots]
      refine ((hSx _ _).1 fun i => ?_).resolve_left (pair_vertex_ne hR h).symm
      have := planeDiff_eq_zero p v w col D hT hline h0 i
      simp only [planeDiff, AffineMap.coe_sub, Pi.sub_apply, sub_eq_zero] at this
      exact this.symm
    rw [planeSystem_den, tailIn] at h0
    split_ifs at h0
    · exact key h h0
    · have := key _ h0
      rw [mem_innerSlots, D.pair_pair] at this
      exact mem_innerSlots.2 this.symm

end Jacobi.Strands

end
