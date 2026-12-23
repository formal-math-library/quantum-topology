/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.BackStep
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SamePath

/-!
# Loops behind the strata

The entries of the matrix of a coloured cobordism do not change when loops are added to the paths
behind the strata.  So for given tracks they do not depend on the map and the paths.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.dressSum_loops_behind`: the state sum.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.entry_path`: the entries.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open FurtherTheorems.GraphHQFT (Region SeesOnly)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} {hS : IsGCentreConstruction γ S}
  {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R) (hP : P.graph.IsTied)
  (ha : P.source.Fits a) (hb : P.target.Fits b) (d : P.Choice a b)

include hR hP ha hb

open scoped Classical in
/-- **Loops at the corners behind the strata** do not change a state sum. -/
theorem dressSum_loops_behind (η : ∀ q, Path (d.map.1.1 q) x) {l : P.space.W → Path x x}
    (hl : ∀ q : ↥P.graph.supportᶜ, (∀ e, (q : P.space.W) ≠ P.graph.thick e (1 / 2, 1 / 2, -1)) →
      l q = .refl x) (n : M.marks ⊕ N.marks → ℕ)
    {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : SeesOnly (P.frameTri a b) Φ) :
    d.dressSum (d.dress hS) (fun q => (η q).trans (l q)) n Φ = d.dressSum (d.dress hS) η n Φ := by
  let l' (t : Finset P.graph.Stratum) (q : P.space.W) : Path x x :=
    if ∃ e ∈ t, q = P.graph.thick e (1 / 2, 1 / 2, -1) then l q else .refl x
  have key : ∀ t, d.dressSum (d.dress hS) (fun q => (η q).trans (l' t q)) n Φ =
      d.dressSum (d.dress hS) η n Φ := fun t => by
    induction t using Finset.induction_on with
    | empty =>
      refine d.dressSum_congr _ η n hΦ hR hP ha hb fun q => ?_
      rw [show l' ∅ q = .refl x from if_neg (by simp)]
      exact (Path.Homotopic.trans_refl _).symm
    | insert e t het ih =>
      refine Eq.trans ?_ ih
      let d' : P.Choice a b := { d.straight with rises := fun _ => !e.isRight }
      have hd' : ∀ η, d'.dressSum (d.dress hS) η n Φ = d.dressSum (d.dress hS) η n Φ := fun η =>
        (dressSum_rises d.straight _ η n hΦ hR hP ha hb _).trans
          (d.dressSum_straight _ η n hΦ hR hP ha hb)
      have hs := sum_loop_behind (hS := hS) hR hP ha hb d' (e := e) rfl
        (fun _ _ _ => by cases e <;> rfl) (fun q => (η q).trans (l' t q))
        (ℓ := fun q => if q = P.graph.thick e (1 / 2, 1 / 2, -1) then l q else .refl x)
        (fun q hq => if_neg hq) n hΦ
      refine (hd' _).symm.trans (Eq.trans ?_ (hs.trans (hd' _)))
      refine d'.dressSum_congr _ _ n hΦ hR hP ha hb fun q => ?_
      by_cases hq : (q : P.space.W) = P.graph.thick e (1 / 2, 1 / 2, -1)
      · have h₁ : l' t q = .refl x := if_neg fun ⟨e', he', h⟩ => het <| by
          rwa [(RibbonGraph.eq_of_thick_centre_eq (z := false) (z' := false) (hq.symm.trans h)).1]
        have h₂ : l' (insert e t) q = l q := if_pos ⟨e, Finset.mem_insert_self _ _, hq⟩
        rw [h₁, h₂, if_pos hq]
        exact .hcomp (Path.Homotopic.trans_refl _) (.refl _)
      · have h₁ : l' (insert e t) q = l' t q :=
          if_congr ((Finset.exists_mem_insert ..).trans (or_iff_right hq)) rfl rfl
        rw [h₁, if_neg hq]
        exact Path.Homotopic.trans_refl _
  refine Eq.trans ?_ (key Finset.univ)
  refine congrArg (fun η => d.dressSum _ η n Φ) (funext fun q => congrArg _ ?_)
  by_cases hq : ∃ e, (q : P.space.W) = P.graph.thick e (1 / 2, 1 / 2, -1)
  · exact (if_pos (hq.imp fun e he => ⟨Finset.mem_univ _, he⟩)).symm
  · exact (hl q fun e he => hq ⟨e, he⟩).trans
      (if_neg fun ⟨e, _, he⟩ => hq ⟨e, he⟩).symm

/-- **For given tracks the entries do not depend on the map and the paths.** -/
theorem entry_path (d' : P.Choice a b) (hp : d'.point = d.point)
    (ht : ∀ e, d'.track e ≍ d.track e) (hs : d'.strips = d.strips) (hr : d'.rises = d.rises) :
    d'.entry hS R = d.entry hS R := by
  classical
  obtain ⟨l, hl, h⟩ := exists_sum_path (hS := hS) hR hP ha hb d d' hp ht hs hr
  let l' (w : P.space.W) : Path x x := if h : w ∈ P.graph.supportᶜ then l ⟨w, h⟩ else .refl x
  have hl' : ∀ q : ↥P.graph.supportᶜ, l' q = l q := fun q => dif_pos q.2
  ext j i
  have key := dressSum_loops_behind (hS := hS) hR hP ha hb d d.path (l := l')
    (fun q hq => (hl' q).trans (hl q hq)) (Sum.elim (fun m => i.2 m) fun n => j.2 n)
    (Φ := fun χ s => d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s)
    (fun _ _ _ _ hχ hs => congrArg₂ (· * ·)
      (Region.frozen_congr _ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (Region.frozen_congr _ (fun t => hχ (.inl t)) fun t => hs (.inl t)))
  simp only [hl'] at key
  exact congrArg (HMul.hMul _) ((h j i).trans key)

end FurtherTheory.GraphHQFT.ColouredCobordism.Choice

end
