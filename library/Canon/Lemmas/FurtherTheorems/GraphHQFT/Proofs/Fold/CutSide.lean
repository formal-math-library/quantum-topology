/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.HalfDegrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Diagonals

/-!
# A side of a region cut in the middle

Two triangles of a region have a common side, opposite the first corner of both or the last one.
Both are cut from this corner to the middle of the side.  The state sum with the halves is one with
the whole triangles.

## Main results

* `FurtherTheorems.GraphHQFT.Region.isOutgoing_cut`: the signs of the halves.
* `FurtherTheorems.GraphHQFT.Region.sum_cut`: the state sum with the halves.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  FieldTheoryResults.DeltaSurface

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {c : Bool → P.Index} {front : Bool}

/-- The halves have the signs of the triangles. -/
theorem isOutgoing_cut (hP : P.IsRegular) (h : P.IsPair c front)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) {o b : Bool}
    (hb : P.IsOutgoing φ (c o) b) (upper : Bool) :
    (P.cut c front).IsOutgoing φ (.inr (o, upper)) b := by
  have hP₁ := h.isRegular_halfway hP hm
  have key : ∀ front b upper, ((b == decide ((midCorner front : ℕ) % 2 = 0)) !=
      decide ((endCorner front upper : ℕ) % 2 = 0)) = b := by decide
  have hmid : ∀ o, (creaseSlant front o).coord (midCorner front) < 0 := fun o =>
    (creaseSlant_neg_iff ..).2 (.inl rfl)
  have hpos : ∀ o upper, 0 < (creaseSlant front o).coord (endCorner front upper) := fun o upper =>
    (creaseSlant_pos_iff ..).2 (.inl ⟨upper, rfl⟩)
  cases o
  · obtain ⟨J⟩ := h.nonempty_pushIsotopy hP
    have h₁ := (h.firstFold hP).isOutgoing_new (h.isRegular_pushed hP) hP₁
      (i := ⟨midCorner front, hmid false⟩) (J.isOutgoing hP hb) (hpos false (!upper))
        (l := .inr (false, upper)) rfl
    rw [key] at h₁
    exact (h.secondFold hP hm).isOutgoing_old hP₁ h₁ (h.flat_end false upper).symm
  · have h₀ : h.secondIndex ⟨midCorner front, hmid true⟩ = .inr (true, true) :=
      congrArg (fun b => Sum.inr (true, b)) (decide_eq_true rfl)
    have h₁ := (h.secondFold hP hm).isOutgoing_new hP₁ (isRegular_cut hP h hm)
      (i := ⟨midCorner front, hmid true⟩) (b := b) (show h.halfwayRegion.IsOutgoing φ
        (h.secondIndex _) b from h₀.symm ▸ h.isOutgoing_halfway hP hb) (hpos true (!upper))
          (l := .inr (true, upper)) (h.flat_end true upper).symm
    rwa [key] at h₁

/-- The other triangles keep their signs. -/
theorem isOutgoing_cut_inl (hP : P.IsRegular) (h : P.IsPair c front)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) {i : {i // i ∉ range c}}
    {b : Bool} (hb : P.IsOutgoing φ i.1 b) : (P.cut c front).IsOutgoing φ (.inl i) b := by
  obtain ⟨J⟩ := h.nonempty_pushIsotopy hP
  exact (h.secondFold hP hm).isOutgoing_old (h.isRegular_halfway hP hm)
    ((h.firstFold hP).isOutgoing_old (h.isRegular_pushed hP) (J.isOutgoing hP hb) (l := .inl i)
      (h.pushed_of_notMem i.2).symm) (l := .inl i) rfl

/-- The degree of the cut. -/
theorem IsProper.isSideDegree_half (hP : P.IsProper) {flat : C(stdSimplex ℝ (Fin 4), P.around.W)}
    {l : Bool → P.Index}
    (hl : ∀ upper, P.face (l upper) = flat.comp (tetraSide (endCorner front (!upper))))
    {g₀ g₁ e : G} (h₀ : P.IsSideDegree φ (l false) (cutSide front) g₀)
    (h₁ : P.IsSideDegree φ (l true) (cutSide front) g₁)
    (h₂ : P.IsSideDegree φ (l !front) (bif front then 2 else 0) e) :
    P.IsSideDegree φ (l false) (bif front then 1 else 0) (bif front then g₀ * e else e * g₁) := by
  cases front
  · refine (hP.isSideDegree_mul h₂ h₁).congr ?_
    rw [hl, hl]
    refine congrArg flat ?_
    rw [tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
    rfl
  · exact hP.isSideDegree_mul h₀ h₂

/-- The degrees of the sides of the gap. -/
theorem IsPair.isSideDegree_gap (hP : P.IsRegular) (h : P.IsPair c front)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) {g₀ g₁ : G}
    (hg₀ : (P.cut c front).IsSideDegree φ (.inr (true, false)) (cutSide front) g₀)
    (hg₁ : P.IsSideDegree φ (c true) (cutSide front) (g₁ * g₀)) (upper : Bool) :
    h.halfwayRegion.IsSideDegree φ (.inr (true, false)) (bif upper then 0 else 2)
      (bif upper then g₁ else g₀) := by
  have hP₁ := h.isRegular_halfway hP hm
  have hpos : ∀ o upper, 0 < (creaseSlant front o).coord (endCorner front upper) := fun o upper =>
    (creaseSlant_pos_iff ..).2 (.inl ⟨upper, rfl⟩)
  have hapex : (creaseSlant front true).coord (apexCorner front) < 0 :=
    (creaseSlant_neg_iff ..).2 (.inr ⟨rfl, rfl⟩)
  have hi : h.secondIndex ⟨apexCorner front, hapex⟩ = .inr (true, false) :=
    congrArg (fun b => Sum.inr (true, b)) (decide_eq_false ((by decide : ∀ front,
      apexCorner front ≠ midCorner front) front))
  have h₂ : h.halfwayRegion.IsSideDegree φ (.inr (true, false)) 2 g₀ := by
    obtain ⟨a, ha⟩ := hP₁.exists_isSideDegree φ (.inr (true, false)) 2
    have h₃ := (h.secondFold hP hm).isSideDegree_of_eq hP₁ (isRegular_cut hP h hm) (hpos true true)
      (j := .inr (true, false)) (h.flat_end true false).symm (i' := ⟨_, hapex⟩) (l' := 2)
        (l := cutSide front) (g := a) (show h.halfwayRegion.IsSideDegree φ (h.secondIndex _) 2 a
          from hi.symm ▸ ha) (by
        rw [tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
        cases front <;> rfl)
    exact h₃.eq (isRegular_cut hP h hm) hg₀ ▸ ha
  cases upper
  · exact h₂
  obtain ⟨J⟩ := h.nonempty_pushIsotopy hP
  obtain ⟨a, ha⟩ := hP₁.exists_isSideDegree φ (.inr (true, false)) 0
  have hmid : (creaseSlant front false).coord (midCorner front) < 0 :=
    (creaseSlant_neg_iff ..).2 (.inl rfl)
  have h₁ := (h.firstFold hP).isSideDegree_of_eq (h.isRegular_pushed hP) hP₁
    (i := apexCorner front) ((creaseSlant_pos_iff ..).2 (.inr ⟨rfl, rfl⟩)) (j := .inr (true, false))
      (h.flat_apex false).symm (i' := ⟨_, hmid⟩) (l' := cutSide front) (l := 1)
        (J.isSideDegree hP (hg₁.congr (h.face_eq _ ((sideMiddlePoint_apply _ _).trans
          (if_pos rfl))))) (by
      rw [tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
      cases front <;> rfl)
  exact mul_right_cancel ((hP₁.isProper.isSideDegree_mul ha h₂).eq hP₁ h₁) ▸ ha

/-- A sum over the states of four triangles. -/
theorem _root_.FurtherTheorems.GraphHQFT.sum_piFinset_four {M : Type*} [AddCommMonoid M]
    (A : Bool × Bool → Finset ℕ) (F : (Bool × Bool → ℕ) → M) :
    ∑ r ∈ Fintype.piFinset A, F r = ∑ n₀ ∈ A (false, false), ∑ n₁ ∈ A (false, true),
      ∑ m₀ ∈ A (true, false), ∑ m₁ ∈ A (true, true), F fun a =>
        bif a.1 then (bif a.2 then m₁ else m₀) else bif a.2 then n₁ else n₀ := by
  simp only [← Finset.sum_product']
  refine Finset.sum_nbij' (fun r => (r (false, false), r (false, true), r (true, false),
    r (true, true))) (fun p a => bif a.1 then (bif a.2 then p.2.2.2 else p.2.2.1) else
      bif a.2 then p.2.1 else p.1) (fun r hr => ?_) (fun p hp => ?_) (fun r _ => ?_)
        (fun p _ => rfl) fun r _ => congrArg F ?_
  · rw [Fintype.mem_piFinset] at hr
    exact Finset.mem_product.2 ⟨hr _, Finset.mem_product.2 ⟨hr _,
      Finset.mem_product.2 ⟨hr _, hr _⟩⟩⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    obtain ⟨h₂, h₃⟩ := Finset.mem_product.1 h₂
    obtain ⟨h₃, h₄⟩ := Finset.mem_product.1 h₃
    rw [Fintype.mem_piFinset]
    rintro ⟨_ | _, _ | _⟩
    exacts [h₁, h₂, h₃, h₄]
  all_goals
    funext ⟨o, upper⟩
    cases o <;> cases upper <;> rfl

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [Nonempty R.Label]

/-- **The state sum with the halves.** -/
theorem sum_cut (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (h : P.IsPair c front)
    (hm : P.face (c true) (sideMiddlePoint (cutSide front)) ∉ P.graph) {b : Bool}
    (hb : P.IsOutgoing φ (c true) b) {g₀ g₁ : G} {e : Bool → G}
    (hg₀ : (P.cut c front).IsSideDegree φ (.inr (true, false)) (cutSide front) g₀)
    (hg₁ : P.IsSideDegree φ (c true) (cutSide front) (g₁ * g₀))
    (he : ∀ o, P.IsSideDegree φ (c o) (bif front then 2 else 0) (e o))
    (Ψ : ((P.cut c front).Index → Fin 3 → R.Label) → ((P.cut c front).Index → ℕ) → k) :
    (P.cut c front).sum φ R (fun χ s => Ψ ((P.cut c front).sides χ) ((P.cut c front).middles s)) =
      P.sum φ R fun χ s => (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ *
        -- the halves of the side
        ∑ u₀ ∈ R.labelsOfDegree g₀, ∑ u₁ ∈ R.labelsOfDegree g₁,
        -- the cuts
        ∑ z₀ ∈ R.labelsOfDegree (bif front then g₀ * e false else e false * g₁),
        ∑ z₁ ∈ R.labelsOfDegree (bif front then g₀ * e true else e true * g₁),
        let u : Bool → R.Label := fun b => bif b then u₁ else u₀
        let z : Bool → R.Label := fun o => bif o then z₁ else z₀
        let L : Bool → Bool → Fin 3 → R.Label := fun o => halfLabel front (P.sides χ (c o)) u (z o)
        R.weight u₀ * R.weight u₁ * R.weight z₀ * R.weight z₁ *
          ∑ t ∈ Finset.range (R.rank u₁ (P.sides χ (c true) (cutSide front)) u₀),
          ∑ r ∈ Fintype.piFinset fun a : Bool × Bool =>
              Finset.range (R.rank (L a.1 a.2 0) (L a.1 a.2 1) (L a.1 a.2 2)),
            (∏ o, halfWeight R front ((b == o) == front) (P.sides χ (c o)) u (z o)
              (P.middles s (c o)) t fun upper => r (o, upper)) *
              Ψ (Sum.elim (fun i => P.sides χ i) fun a => L a.1 a.2)
                (Sum.elim (fun i => P.middles s i) r) := by
  have hP₁ := h.isRegular_halfway hP hm
  have hP₂ := isRegular_cut hP h hm
  have hgap := h.isSideDegree_gap hP hm hg₀ hg₁
  obtain ⟨J⟩ := h.nonempty_pushIsotopy hP
  have hpos : ∀ o upper, 0 < (creaseSlant front o).coord (endCorner front upper) := fun o upper =>
    (creaseSlant_pos_iff ..).2 (.inl ⟨upper, rfl⟩)
  have hmid : ∀ o, (creaseSlant front o).coord (midCorner front) < 0 := fun o =>
    (creaseSlant_neg_iff ..).2 (.inl rfl)
  have hapex : (creaseSlant front true).coord (apexCorner front) < 0 :=
    (creaseSlant_neg_iff ..).2 (.inr ⟨rfl, rfl⟩)
  have hi : h.secondIndex ⟨apexCorner front, hapex⟩ = .inr (true, false) :=
    congrArg (fun b => Sum.inr (true, b)) (decide_eq_false ((by decide : ∀ front,
      apexCorner front ≠ midCorner front) front))
  have hi' : h.secondIndex ⟨midCorner front, hmid true⟩ = .inr (true, true) :=
    congrArg (fun b => Sum.inr (true, b)) (decide_eq_true rfl)
  have hend : ∀ upper, tetraSide (endCorner front (!upper)) (sideMiddlePoint (cutSide front)) =
      tetraSide (apexCorner front) (sideMiddlePoint (bif upper then 0 else 2)) := fun upper => by
    rw [tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
    cases front <;> cases upper <;> rfl
  have hout : tetraSide (endCorner front front) (sideMiddlePoint (bif front then 2 else 0)) =
      tetraSide (midCorner front) (sideMiddlePoint (bif front then 2 else 0)) := by
    rw [tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
    cases front <;> rfl
  refine (h.sum_second hP hγ hd hm hb (e := bif front then g₀ * e true else e true * g₁)
    (hP₂.isProper.isSideDegree_half (l := fun upper => .inr (true, upper))
      (fun upper => (h.flat_end true upper).symm) hg₀ ?_ ?_) Ψ).trans
    ((h.sum_first hP hγ hd hm hb (g := fun upper => bif upper then g₁ else g₀)
      (e := bif front then g₀ * e false else e false * g₁) hgap
        (hP₁.isProper.isSideDegree_half (l := fun upper => .inr (false, upper))
          (fun upper => rfl) ?_ ?_ ?_) _).trans (congrArg _ (funext₂ fun χ s => ?_)))
  · exact (h.secondFold hP hm).isSideDegree_of_eq hP₁ hP₂ (hpos true false) (j := .inr (true, true))
      (h.flat_end true true).symm (i' := ⟨_, hapex⟩) (l' := 0)
        (show h.halfwayRegion.IsSideDegree φ (h.secondIndex _) 0 g₁ from hi.symm ▸ hgap true)
          (hend true)
  · have h₁ : h.halfwayRegion.IsSideDegree φ (.inr (true, true)) (bif front then 2 else 0)
        (e true) :=
      Fold.isSideDegree_old (P := h.pushedRegion) (h.firstFold hP) (h.isRegular_pushed hP) hP₁
        (i := c true) (fun ⟨_, e⟩ => h.ne e.symm) (l := .inr (true, true))
          (h.pushed_apply true).symm (J.isSideDegree hP (he true))
    have h₂ := h.flat_end true (!front)
    rw [Bool.not_not] at h₂
    exact (h.secondFold hP hm).isSideDegree_of_eq hP₁ hP₂ (hpos true front)
      (j := .inr (true, !front)) h₂.symm (i' := ⟨_, hmid true⟩) (l' := bif front then 2 else 0)
        (show h.halfwayRegion.IsSideDegree φ (h.secondIndex _) _ (e true) from hi'.symm ▸ h₁) hout
  · exact (hgap false).congr ((DFunLike.congr_fun (h.flat_apex false) _).symm.trans
      (congrArg (h.flat false) (hend false).symm))
  · exact (hgap true).congr ((DFunLike.congr_fun (h.flat_apex false) _).symm.trans
      (congrArg (h.flat false) (hend true).symm))
  · refine (h.firstFold hP).isSideDegree_of_eq (h.isRegular_pushed hP) hP₁ (hpos false front)
      (j := .inr (false, !front)) ?_ (i' := ⟨_, hmid false⟩) (l' := bif front then 2 else 0)
        (J.isSideDegree hP (he false)) hout
    cases front <;> rfl
  · have hL : P.sides χ (c false) (cutSide front) = P.sides χ (c true) (cutSide front) :=
      congrArg χ (h.face_eq _ (by rw [sideMiddlePoint_apply, if_pos rfl])).symm
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ =>
      Finset.sum_congr rfl fun z₀ _ => ?_)
    set u : Bool → R.Label := fun b => bif b then u₁ else u₀ with hu
    have hu' : ∀ y, (fun upper : Bool => ![u₁, y, u₀] (bif upper then 0 else 2)) = u := fun y =>
      funext fun upper => by cases upper <;> rfl
    simp only [secondWeight, halfSum, Sum.elim_inr, Sum.elim_inl, hu', hL, sum_piFinset_four,
      Fintype.prod_bool, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun t _ => (Finset.sum_congr rfl fun n₀ _ =>
      Finset.sum_comm).trans Finset.sum_comm).trans (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl
          fun n₀ _ => Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun m₀ _ =>
            Finset.sum_congr rfl fun m₁ _ => ?_))
    have hΨ : (fun a : Bool × Bool => bif a.1 then halfLabel front (P.sides χ (c true)) u z₁ a.2
        else halfLabel front (P.sides χ (c false)) u z₀ a.2) = fun a =>
          halfLabel front (P.sides χ (c a.1)) u (bif a.1 then z₁ else z₀) a.2 :=
      funext fun ⟨o, upper⟩ => by cases o <;> rfl
    rw [hΨ, beq_true, beq_false]
    simp only [cond_true, cond_false]
    ring

end FurtherTheorems.GraphHQFT.Region

end
