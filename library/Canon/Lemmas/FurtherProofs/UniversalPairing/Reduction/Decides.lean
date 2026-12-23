/-
Chains of functions which tell two manifolds with the same boundary apart.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Connected
import Canon.Lemmas.FurtherProofs.UniversalPairing.Chain

/-!
# Chains which decide

A chain of real functions of closed manifolds decides two manifolds with the same boundary when the
first defect which is not zero is negative, and all defects vanish only if the two manifolds are
equivalent.  A function may be put before or after a chain.  A chain of additive functions which
decides the parts decides the manifolds.

## Main definitions and results

* `UniversalPairing.Decides c A B`.
* `UniversalPairing.prepend f c`, `UniversalPairing.append c f`: longer chains.
* `UniversalPairing.decides_of_part`: parts.
-/

open BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S} {ι : Type*} [LinearOrder ι]

/-- The first defect which is not zero is negative, and all vanish only for equivalent manifolds. -/
def Decides (c : ι → DiffeoClass (m + 1) → ℝ) (A B : SigmaManifold S) : Prop :=
  LeadsNegative (fun i => defect (c i) (.mk A) (.mk B)) ∧
    ((∀ i, defect (c i) (.mk A) (.mk B) = 0) → A.Equiv B)

/-- A function before a chain. -/
def prepend {α : Type*} (f : α) (c : ι → α) : WithBot ι → α := WithBot.recBotCoe f c

/-- A function after a chain. -/
def append {α : Type*} (c : ι → α) (f : α) : WithTop ι → α := WithTop.recTopCoe f c

variable {c : ι → DiffeoClass (m + 1) → ℝ} {f : DiffeoClass (m + 1) → ℝ}

/-- A function before a chain. -/
theorem decides_prepend (hf : defect f (.mk A) (.mk B) ≤ 0)
    (h : defect f (.mk A) (.mk B) = 0 → Decides c A B) : Decides (prepend f c) A B := by
  refine ⟨fun i => ?_, fun h0 => (h (h0 ⊥)).2 fun i => h0 i⟩
  cases i with
  | bot => exact fun _ => hf
  | coe i =>
    exact fun hi => (h (hi ⊥ (WithBot.bot_lt_coe i))).1 i fun j hj => hi j (WithBot.coe_lt_coe.2 hj)

/-- A function after a chain. -/
theorem decides_append (h : LeadsNegative fun i => defect (c i) (.mk A) (.mk B))
    (hf : (∀ i, defect (c i) (.mk A) (.mk B) = 0) → defect f (.mk A) (.mk B) ≤ 0 ∧
      (defect f (.mk A) (.mk B) = 0 → A.Equiv B)) : Decides (append c f) A B := by
  refine ⟨fun i => ?_, fun h0 => (hf fun i => h0 i).2 (h0 ⊤)⟩
  cases i with
  | top => exact fun hi => (hf fun i => hi i (WithTop.coe_lt_top i)).1
  | coe i => exact fun hi => h i fun j hj => hi j (WithTop.coe_lt_coe.2 hj)

/-- **A chain of additive functions which decides the parts decides the manifolds.** -/
theorem decides_of_part [WellFoundedLT ι] {κ : Type*} [Finite κ] {a : LocallyConstant A.carrier κ}
    {b : LocallyConstant B.carrier κ} {s : LocallyConstant S.carrier κ}
    (ha : ∀ p, a (A.boundaryMap p) = s p) (hb : ∀ p, b (B.boundaryMap p) = s p)
    (h0 : ∀ i, c i (DiffeoClass.mk (.empty (m + 1))) = 0)
    (hc : ∀ i P Q, c i (P.disjointUnion Q) = c i P + c i Q)
    (h : ∀ k, Decides c (part A a s ha k) (part B b s hb k)) : Decides c A B := by
  have := Fintype.ofFinite κ
  have hd : (fun i => defect (c i) (.mk A) (.mk B)) = fun i =>
      ∑ k, defect (c i) (.mk (part A a s ha k)) (.mk (part B b s hb k)) := funext fun i => by
    rw [defect, additive_unionClass_eq_sum (h0 i) (hc i) ha hb,
      additive_unionClass_eq_sum (h0 i) (hc i) ha ha,
      additive_unionClass_eq_sum (h0 i) (hc i) hb hb, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    rfl
  refine ⟨hd ▸ leadsNegative_sum fun k _ => (h k).1, fun h1 => equiv_of_part_equiv ha hb fun k =>
    (h k).2 fun i => eq_zero_of_leadsNegative_sum (fun k _ => (h k).1)
      (fun i => (congrFun hd i).symm.trans (h1 i)) i (Finset.mem_univ k)⟩

end UniversalPairing
