/-
Lemmas only: levels that meet a convex set in a contractible one, and sums over slabs.
-/
import Canon.Bridge.Proofs.Topology.GraphCoverEuler
import Mathlib.Analysis.Convex.Contractible

/-!
# Levels in convex sets and sums over slabs

If from each point of a level in a convex set the segment to one point rises and the segment to
another falls, the two moves to the level retract the convex set onto it, so the level meets the
set in a contractible one.  A set cut by a coordinate into overlapping slabs has as Euler
characteristic the sum over the slabs less the sum over their overlaps.

## Main results

* `FloerLinks.GrigsbyNi.contractibleSpace_level`
* `FloerLinks.GrigsbyNi.hasEulerChar_of_slabs`
-/

noncomputable section

open Set Topology Finset
open Canon (HasEulerChar)
open scoped unitInterval

namespace FloerLinks.GrigsbyNi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E} {f : E → ℝ} {c : ℝ}
  {h : E}

/-- Moving part of the way to a point and then again is moving once. -/
theorem add_smul_sub_add_smul_sub (p h : E) (t s : ℝ) :
    p + t • (h - p) + s • (h - (p + t • (h - p))) = p + (t + s * (1 - t)) • (h - p) := by
  module

/-- **The move up to a level**: if the segments to one point rise from the level, each point under
the level has on its segment just one point on it, and this depends continuously on the point. -/
theorem exists_rise (hf : Continuous f) (hh : c < f h)
    (hB : ∀ p ∈ B, ∀ t ∈ Ico (0 : ℝ) 1, p + t • (h - p) ∈ B)
    (hrise : ∀ p ∈ B, f p = c → ∀ t ∈ Ioc (0 : ℝ) 1, c < f (p + t • (h - p))) :
    ∃ R : C(B, B), ∀ p, c ≤ f (R p) ∧ (c ≤ f p → R p = p) ∧ (f p ≤ c → f (R p) = c) := by
  let G : B × I → ℝ := fun z => f ((z.1 : E) + (z.2 : ℝ) • (h - z.1))
  have hG : Continuous G := hf.comp (by fun_prop)
  let C : Set (B × I) := {z | f z.1 ≤ c ∧ G z = c ∨ c ≤ f z.1 ∧ z.2 = 0}
  have hfB : Continuous fun z : B × I => f z.1 := hf.comp (by fun_prop)
  have hC : IsClosed C := ((isClosed_le hfB continuous_const).inter
    (isClosed_eq hG continuous_const)).union
    ((isClosed_le continuous_const hfB).inter (isClosed_eq continuous_snd continuous_const))
  have huniq : ∀ p : B, ∀ t t' : I, f p ≤ c → G (p, t) = c → G (p, t') = c → t = t' := by
    intro p t t' _ ht ht'
    by_contra hne
    wlog hlt : t < t' generalizing t t'
    · exact this t' t ht' ht (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hlt' : (t : ℝ) < t' := hlt
    have h1 : (0 : ℝ) < 1 - t := by linarith [t'.2.2]
    have := hrise _ (hB p p.2 t ⟨t.2.1, by linarith⟩) ht ((t' - t) / (1 - t))
      ⟨div_pos (by linarith) h1, (div_le_one h1).2 (by linarith [t'.2.2])⟩
    rw [add_smul_sub_add_smul_sub, div_mul_cancel₀ _ h1.ne', add_sub_cancel] at this
    exact this.ne ht'.symm
  have hex : ∀ p : B, ∃ t : I, (p, t) ∈ C := fun p => by
    rcases le_total (f p) c with hp | hp
    · obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1
        (hG.comp (continuous_const.prodMk continuous_id))
        (show c ∈ Icc (G (p, 0)) (G (p, 1)) from ⟨by simpa [G] using hp, by simpa [G] using hh.le⟩)
      exact ⟨t, .inl ⟨hp, ht⟩⟩
    · exact ⟨0, .inr ⟨hp, rfl⟩⟩
  choose T hT using hex
  have hmem : ∀ p t, (p, t) ∈ C → t = T p := by
    intro p t ht
    rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, rfl⟩ <;> rcases hT p with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact huniq p t (T p) h₁ h₂ h₄
    · exact huniq p t (T p) h₁ h₂ (by
          simp only at h₁ h₃ h₄
          rw [h₄]; simpa [G] using le_antisymm h₁ h₃)
    · exact huniq p 0 (T p) h₃ (by simpa [G] using le_antisymm h₃ h₁) h₄
    · exact h₄.symm
  have hTc : Continuous T := continuous_iff_isClosed.2 fun A hA => by
    rw [show T ⁻¹' A = Prod.fst '' (C ∩ Prod.snd ⁻¹' A) from ext fun p =>
      ⟨fun hp => ⟨(p, T p), ⟨hT p, hp⟩, rfl⟩,
        fun ⟨⟨q, t⟩, ⟨hq, hqA⟩, e⟩ => by cases e; exact hmem q t hq ▸ hqA⟩]
    exact isClosedMap_fst_of_compactSpace _ (hC.inter (hA.preimage continuous_snd))
  have hT1 : ∀ p, (T p : ℝ) < 1 := fun p => lt_of_le_of_ne (T p).2.2 fun e => by
    rcases hT p with ⟨-, h₂⟩ | ⟨-, h₂⟩
    · simp [G, e] at h₂
      linarith
    · simp only at h₂
      simp [h₂] at e
  refine ⟨⟨fun p => ⟨p + (T p : ℝ) • (h - p), hB p p.2 _ ⟨(T p).2.1, hT1 p⟩⟩,
    (continuous_subtype_val.add ((continuous_subtype_val.comp hTc).smul
      (continuous_const.sub continuous_subtype_val))).subtype_mk _⟩,
    fun p => ⟨?_, fun hp => Subtype.ext ?_, fun hp => ?_⟩⟩
  · rcases hT p with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
    exacts [h₂.ge, by simpa [show T p = 0 from h₂] using h₁]
  · simp [← hmem p 0 (.inr ⟨hp, rfl⟩)]
  · rcases hT p with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
    exacts [h₂, by simpa [show T p = 0 from h₂] using le_antisymm hp h₁]

/-- **A level in a convex set is contractible** if from it the segments to one point rise and
those to another fall. -/
theorem contractibleSpace_level (hconv : Convex ℝ B) (hne : B.Nonempty) (hf : Continuous f)
    {l : E} (hh : c < f h) (hl : f l < c)
    (hBh : ∀ p ∈ B, ∀ t ∈ Ico (0 : ℝ) 1, p + t • (h - p) ∈ B)
    (hBl : ∀ p ∈ B, ∀ t ∈ Ico (0 : ℝ) 1, p + t • (l - p) ∈ B)
    (hrise : ∀ p ∈ B, f p = c → ∀ t ∈ Ioc (0 : ℝ) 1, c < f (p + t • (h - p)))
    (hfall : ∀ p ∈ B, f p = c → ∀ t ∈ Ioc (0 : ℝ) 1, f (p + t • (l - p)) < c) :
    ContractibleSpace ↥(B ∩ f ⁻¹' {c}) := by
  obtain ⟨U, hU⟩ := exists_rise hf hh hBh hrise
  obtain ⟨D, hD⟩ := exists_rise (f := -f) (c := -c) hf.neg (by simpa using hl) hBl
    fun p hp e t ht => by simpa using hfall p hp (by simpa using e) t ht
  have hr : ∀ p : B, f (D (U p)) = c := fun p => by
    simpa using (hD (U p)).2.2 (neg_le_neg (hU p).1)
  let r : C(B, ↥(B ∩ f ⁻¹' {c})) :=
    ⟨fun p => ⟨D (U p), (D (U p)).2, hr p⟩, by fun_prop⟩
  let i : C(↥(B ∩ f ⁻¹' {c}), B) := ContinuousMap.inclusion inter_subset_left
  have := hconv.contractibleSpace hne
  refine (contractible_iff_id_nullhomotopic _).2 ?_
  convert ((id_nullhomotopic B).comp_left i).comp_right r using 1
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  have e₁ : U (i x) = i x := (hU (i x)).2.1 x.2.2.ge
  have e₂ : D (i x) = i x := (hD (i x)).2.1 (neg_le_neg x.2.2.le)
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, r, ContinuousMap.coe_mk, e₁, e₂]
  rfl

/-- The slab round a lattice level. -/
def slab (k : ℤ) : Set ℝ := Ioo (k - 5 / 8) (k + 5 / 8)

/-- The overlap of a slab with the next one. -/
def overlapSlab (k : ℤ) : Set ℝ := Ioo (k + 3 / 8) (k + 5 / 8)

/-- **Sums over slabs.**  A set between two levels of a coordinate has as Euler characteristic
the sum over the slabs less the sum over their overlaps. -/
theorem hasEulerChar_of_slabs {X : Type} [TopologicalSpace X] {s : Set X} {φ : X → ℝ}
    (hφ : Continuous φ) {lo hi : ℤ} (hlohi : lo ≤ hi)
    (hs : s ⊆ φ ⁻¹' Ioo (lo - 5 / 8) (hi + 3 / 8)) {a b : ℤ → ℤ}
    (ha : ∀ k, HasEulerChar ↥(s ∩ φ ⁻¹' slab k) (a k))
    (hb : ∀ k, HasEulerChar ↥(s ∩ φ ⁻¹' overlapSlab k) (b k)) :
    HasEulerChar s (∑ k ∈ Finset.Icc lo hi, (a k - b k)) := by
  have hopen : ∀ S : Set ℝ, IsOpen S → IsOpen (Subtype.val ⁻¹' (φ ⁻¹' S) : Set s) :=
    fun S hS => (hS.preimage hφ).preimage continuous_subtype_val
  let part : ∀ S : Set X, (Subtype.val ⁻¹' S : Set s) ≃ₜ ↥(s ∩ S) := fun S =>
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let U : ℕ → Set s := fun n => Subtype.val ⁻¹' (φ ⁻¹' Ioo ((lo : ℝ) - 5 / 8) (lo + n + 5 / 8))
  have hstep : ∀ n : ℕ, HasEulerChar (U n)
      (∑ k ∈ Finset.Icc lo (lo + n), (a k - b k) + b (lo + n)) := by
    intro n
    induction n with
    | zero =>
      have e : U 0 = Subtype.val ⁻¹' (φ ⁻¹' slab lo) := by simp [U, slab]
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton, sub_add_cancel]
      exact ((ha lo).of_homeomorph (part _).symm).of_homeomorph (Homeomorph.setCongr e.symm)
    | succ n ih =>
      have e₁ : U (n + 1) = U n ∪ Subtype.val ⁻¹' (φ ⁻¹' slab (lo + n + 1)) := by
        ext x
        simp only [U, slab, Set.mem_preimage, Set.mem_union, Set.mem_Ioo]
        push_cast
        constructor
        · rintro ⟨h₁, h₂⟩
          rcases lt_or_ge (φ x) (lo + n + 5 / 8) with h | h
          · exact .inl ⟨h₁, h⟩
          · exact .inr ⟨by linarith, by linarith⟩
        · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
          rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> constructor <;> linarith
      have e₂ : U n ∩ Subtype.val ⁻¹' (φ ⁻¹' slab (lo + n + 1)) =
          Subtype.val ⁻¹' (φ ⁻¹' overlapSlab (lo + n)) := by
        ext x
        simp only [U, slab, overlapSlab, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo]
        push_cast
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        constructor
        · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
          constructor <;> linarith
        · rintro ⟨h₁, h₂⟩
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      have := HasEulerChar.union_of_inter (hopen _ isOpen_Ioo) (hopen _ isOpen_Ioo) ih
        ((ha (lo + n + 1)).of_homeomorph (part _).symm)
        (((hb (lo + n)).of_homeomorph (part _).symm).of_homeomorph (Homeomorph.setCongr e₂.symm))
      replace this := this.of_homeomorph (Homeomorph.setCongr e₁.symm)
      convert this using 1
      rw [show Finset.Icc lo (lo + ↑(n + 1)) = insert (lo + n + 1) (Finset.Icc lo (lo + n)) from
        by ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp [Finset.mem_Icc])]
      push_cast
      rw [← add_assoc (lo : ℤ) n 1]
      ring
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, hi = lo + n := ⟨(hi - lo).toNat, by omega⟩
  have hempty : IsEmpty ↥(s ∩ φ ⁻¹' overlapSlab (lo + n)) := ⟨fun x => by
    have := (hs x.2.1).2
    have := x.2.2.1
    push_cast at *
    linarith⟩
  have h := hstep n
  rw [(hb _).unique Canon.hasEulerChar_of_isEmpty, add_zero] at h
  refine h.of_homeomorph ((Homeomorph.setCongr (Set.eq_univ_of_forall fun x => ?_)).trans
    (Homeomorph.Set.univ s))
  have := hs x.2
  simp only [Set.mem_preimage, Set.mem_Ioo, U] at this ⊢
  push_cast at this ⊢
  exact ⟨this.1, by linarith⟩

end FloerLinks.GrigsbyNi

end
