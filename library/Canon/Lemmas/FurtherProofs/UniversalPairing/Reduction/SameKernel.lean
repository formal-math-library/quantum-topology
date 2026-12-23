/-
Manifolds in which the same loops of the common boundary are contractible.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Part
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.RemovePoints
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount

/-!
# The same contractible loops

Two manifolds bounded by the same surface have the same kernel when a loop of the surface is
contractible in one exactly if it is contractible in the other.  Parts of manifolds with the same
kernel have the same kernel.

## Main definitions and results

* `UniversalPairing.SameKernel A B`: the same loops of the surface are contractible.
* `UniversalPairing.sameKernel_iff`: the same with closed paths.
* `UniversalPairing.SameKernel.part`: parts.
-/

open scoped Manifold ContDiff
open Set Function BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B C : SigmaManifold S}

/-- The same loops of the surface are contractible in both manifolds. -/
def SameKernel (A B : SigmaManifold S) : Prop :=
  ∀ (p : S.carrier) (l : FundamentalGroup S.carrier p),
    FundamentalGroup.map (boundaryInclusion A) p l = 1 ↔
      FundamentalGroup.map (boundaryInclusion B) p l = 1

/-- A loop of the surface is contractible when its closed paths are. -/
theorem map_boundaryInclusion_eq_one_iff {p : S.carrier} (γ : Path p p) :
    FundamentalGroup.map (boundaryInclusion A) p (Quotient.mk _ γ) = 1 ↔
      (γ.map (boundaryInclusion A).continuous).Homotopic (Path.refl _) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The same closed paths of the surface are contractible in both manifolds. -/
theorem sameKernel_iff : SameKernel A B ↔ ∀ (p : S.carrier) (γ : Path p p),
    (γ.map (boundaryInclusion A).continuous).Homotopic (Path.refl _) ↔
      (γ.map (boundaryInclusion B).continuous).Homotopic (Path.refl _) := by
  refine forall_congr' fun p => ⟨fun h γ => ?_, fun h l => ?_⟩
  · rw [← map_boundaryInclusion_eq_one_iff, ← map_boundaryInclusion_eq_one_iff]
    exact h _
  · induction l using Quotient.inductionOn with
    | _ γ =>
      exact (map_boundaryInclusion_eq_one_iff γ).trans
        ((h γ).trans (map_boundaryInclusion_eq_one_iff γ).symm)

theorem SameKernel.symm (h : SameKernel A B) : SameKernel B A := fun p l => (h p l).symm

theorem SameKernel.trans (h : SameKernel A B) (h' : SameKernel B C) : SameKernel A C :=
  fun p l => (h p l).trans (h' p l)

variable {κ : Type*} {a : LocallyConstant A.carrier κ} {b : LocallyConstant B.carrier κ}
  {s : LocallyConstant S.carrier κ}

/-- A closed path of a part of the surface is contractible in the part of the manifold exactly when
it is contractible in the manifold. -/
theorem homotopic_refl_part_iff (ha : ∀ p, a (A.boundaryMap p) = s p) {k : κ}
    {p : (closedPart S s k).carrier} (γ : Path p p) :
    (γ.map (boundaryInclusion (part A a s ha k)).continuous).Homotopic (Path.refl _) ↔
      ((γ.map (continuous_subtype_val (p := (· ∈ fibreOpens s k)))).map
        (boundaryInclusion A).continuous).Homotopic (Path.refl _) := by
  classical
  constructor
  · exact fun h => homotopic_refl_of_apply_eq
      (continuous_subtype_val (p := (· ∈ fibreOpens a k))) h fun t => rfl
  · intro h
    let q : fibreOpens a k := ⟨A.boundaryMap p.1, (ha _).trans p.2⟩
    let r : A.carrier → fibreOpens a k := fun x => if hx : x ∈ fibreOpens a k then ⟨x, hx⟩ else q
    have hr : Continuous r := continuous_iff_continuousAt.2 fun x => by
      by_cases hx : x ∈ fibreOpens a k
      · have h1 : r ∘ Subtype.val = id := funext fun y => dif_pos y.2
        exact ((fibreOpens a k).isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff
          (x := ⟨x, hx⟩)).1 (h1 ▸ continuousAt_id)
      · have h1 : ∀ y ∉ fibreOpens a k, r y = q := fun y hy => dif_neg hy
        exact continuousAt_const.congr (Filter.eventually_of_mem
          ((isClosed_fibreOpens a k).isOpen_compl.mem_nhds hx) fun y hy => (h1 y hy).symm)
    exact homotopic_refl_of_apply_eq (Y := (part A a s ha k).carrier) hr h fun t =>
      (dif_pos ((ha _).trans (γ t).2)).symm

/-- **Parts of manifolds with the same kernel have the same kernel.** -/
theorem SameKernel.part (h : SameKernel A B) (ha : ∀ p, a (A.boundaryMap p) = s p)
    (hb : ∀ p, b (B.boundaryMap p) = s p) (k : κ) :
    SameKernel (part A a s ha k) (part B b s hb k) :=
  sameKernel_iff.2 fun _ γ => (homotopic_refl_part_iff ha γ).trans
    ((sameKernel_iff.1 h _ _).trans (homotopic_refl_part_iff hb γ).symm)

end UniversalPairing
