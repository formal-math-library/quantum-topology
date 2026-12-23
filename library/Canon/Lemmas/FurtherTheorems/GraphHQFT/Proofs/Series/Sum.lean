/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Linear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Tube

/-!
# The state sum of a region with three annuli in place of one

The state sum is one of the region with the old annulus.  The weight there is the sum of the collar
of one slot.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Insertion.Filling.sum_eq`: the two sums are equal if the weights
  are related by the collar.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
  FieldTheoryResults.PinchCollar AlgebraicTopology
open FieldTheoryResults.Orbifold (faceMapping cellCentre map_cellCentre)

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- A point of a triangle that is the middle of a side of another one is the middle of a side. -/
theorem System.exists_side_eq (S : P.System φ) (hP : P.IsProper) {i i' : P.Index} {m : Fin 3}
    {q : stdSimplex ℝ (Fin 3)} (h : P.face i (sideMiddlePoint m) = P.face i' q) :
    ∃ l, sideMiddlePoint l = q := by
  obtain ⟨a, -, ha⟩ := S.exists_faceMapping_eq hP i
  obtain ⟨b, -, hb⟩ := S.exists_faceMapping_eq hP i'
  have hm : m.succAbove 0 ≠ m.succAbove 1 := m.succAbove_right_injective.ne (by decide)
  obtain ⟨K, hK, e⟩ := (exists_cellCentre_of_eqvGen (S.isGlued
    (a.1, stdSimplex.map a.2.succAbove (sideMiddlePoint m)) (b.1, stdSimplex.map b.2.succAbove q)
      (S.isEmbedding.injective ((ha _).trans (h.trans (hb q).symm)))) two_pos).1
    ⟨Finset.map (Fin.succAboveEmb a.2) {m.succAbove 0, m.succAbove 1},
      (Finset.card_map _).trans (Finset.card_pair hm), by
        rw [← edgeMiddle_succAbove m, edgeMiddle_eq_cellCentre hm,
          ← map_cellCentre _ (Finset.insert_nonempty _ _)]
        rfl⟩
  obtain ⟨S, hS, rfl⟩ :=
    exists_of_map_succAbove_eq_cellCentre (Finset.card_pos.1 (hK ▸ two_pos)) e
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 (hS.trans hK)
  rcases hpq.lt_or_gt with hlt | hlt
  · rw [← edgeMiddle_eq_cellCentre hpq]
    exact exists_sideMiddlePoint_eq hlt
  · rw [Finset.pair_comm, ← edgeMiddle_eq_cellCentre hpq.symm]
    exact exists_sideMiddlePoint_eq hlt

namespace Insertion.Filling

variable {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} {h : P.Insertion f} {D : P.Model}
  (F : h.Filling D)

open scoped Classical in
/-- Values on the collar and values off it. -/
def patch {A : Type*} (μ χ : P.around.W → A) : P.around.W → A :=
  (range F.place).piecewise μ χ

theorem patch_of_mem {A : Type*} (μ χ : P.around.W → A) {w : P.around.W} (hw : w ∈ range F.place) :
    F.patch μ χ w = μ w :=
  if_pos hw

theorem patch_of_notMem {A : Type*} (μ χ : P.around.W → A) {w : P.around.W}
    (hw : w ∉ range F.place) : F.patch μ χ w = χ w :=
  if_neg hw

/-- A point of a new triangle is on the collar or on an old triangle. -/
theorem mem_or_exists (j : ι) : (∃ o e m, ∀ q, f j q = F.place (slotFace o e m q)) ∨
    ∃ i ∉ range h.index, f j = P.face i := by
  rcases h.face_cases j with hj | ⟨o, e, m, ho, hj⟩
  · exact .inr hj
  · exact .inl ⟨o, e, m, fun q => (DFunLike.congr_fun hj q).trans (F.place_new o e m q ho).symm⟩

theorem patch_congr_left {A : Type*} (μ : P.around.W → A) {χ χ' : P.around.W → A} (j : ι)
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ i, χ (P.face i q) = χ' (P.face i q)) :
    F.patch μ χ (f j q) = F.patch μ χ' (f j q) := by
  by_cases hz : f j q ∈ range F.place
  · rw [F.patch_of_mem _ _ hz, F.patch_of_mem _ _ hz]
  · rw [F.patch_of_notMem _ _ hz, F.patch_of_notMem _ _ hz]
    rcases F.mem_or_exists j with ⟨o, e, m, hj⟩ | ⟨i, -, hj⟩
    · exact absurd ⟨_, (hj q).symm⟩ hz
    · rw [hj]
      exact hq i

/-- A point of an old triangle on the collar is on the old annulus. -/
theorem exists_slotFace_eq (hP : P.IsProper) {i : P.Index} (hi : i ∉ range h.index)
    {q : stdSimplex ℝ (Fin 3)} (hq : P.face i q ∈ range F.place) :
    ∃ m q', P.face (h.index m) q' = P.face i q ∧
      F.place (slotFace false h.copy m q') = P.face i q := by
  obtain ⟨z, hz⟩ := hq
  have hs : D.push F.depth (P.face i q) = P.face i q := D.push_eq_self F.depth (F.depth_old i hi q)
  obtain ⟨m, q', e⟩ := F.exists_face_eq _ (hP.face_mem i q) z (hs.trans hz.symm)
  exact ⟨m, q', e, (F.place_old m q').trans ((congrArg _ e).trans hs)⟩

theorem patch_congr_right (hP : P.IsProper) {A : Type*} {μ μ' : P.around.W → A}
    (χ : P.around.W → A) (j : ι) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ o e m q', q' = q ∨ (∃ i i', P.face i q = P.face i' q') →
      μ (F.place (slotFace o e m q')) = μ' (F.place (slotFace o e m q'))) :
    F.patch μ χ (f j q) = F.patch μ' χ (f j q) := by
  by_cases hz : f j q ∈ range F.place
  · rw [F.patch_of_mem _ _ hz, F.patch_of_mem _ _ hz]
    rcases F.mem_or_exists j with ⟨o, e, m, hj⟩ | ⟨i, hi, hj⟩
    · rw [hj]
      exact hq o e m q (.inl rfl)
    · rw [hj] at hz ⊢
      obtain ⟨m, q', e, e'⟩ := F.exists_slotFace_eq hP hi hz
      rw [← e']
      exact hq _ _ m q' (.inr ⟨_, _, e.symm⟩)
  · rw [F.patch_of_notMem _ _ hz, F.patch_of_notMem _ _ hz]

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}

theorem isWeight_patch_left (hΨ : (P.withTriangles f).IsWeight R Ψ) (μ : P.around.W → R.Label)
    (r : P.around.W → ℕ) : P.IsWeight R fun χ s => Ψ (F.patch μ χ) (F.patch r s) :=
  fun _ _ _ _ hχ hs => hΨ (fun j m => F.patch_congr_left μ j fun i => hχ i m)
    fun j => F.patch_congr_left r j hs

theorem isWeight_patch_right (S : P.System φ) (hP : P.IsProper)
    (hΨ : (P.withTriangles f).IsWeight R Ψ) (χ : P.around.W → R.Label) (s : P.around.W → ℕ) :
    F.tube.IsWeight R fun μ r => Ψ (F.patch μ χ) (F.patch r s) := fun μ μ' r r' hμ hr =>
  hΨ (fun j m => F.patch_congr_right hP χ j fun o e m' q' h => by
    obtain ⟨l, rfl⟩ : ∃ l, sideMiddlePoint l = q' := by
      rcases h with rfl | ⟨i, i', e⟩
      · exact ⟨m, rfl⟩
      · exact S.exists_side_eq hP e
    exact hμ (o, e, m') l) fun j => F.patch_congr_right hP s j fun o e m' q' h => by
      obtain rfl : stdSimplex.barycenter = q' := by
        rcases h with rfl | ⟨i, i', e⟩
        · rfl
        · exact (S.eq_of_face_eq hP barycenter_ne_zero e).2
      exact hr (o, e, m')

theorem patch_push {A : Type*} (χ : P.around.W → A) (j : ι) (q : stdSimplex ℝ (Fin 3)) :
    F.patch χ (χ ∘ D.push F.depth) (f j q) = χ (f j q) := by
  by_cases hz : f j q ∈ range F.place
  · exact F.patch_of_mem _ _ hz
  · rw [F.patch_of_notMem _ _ hz]
    rcases F.mem_or_exists j with ⟨o, e, m, hj⟩ | ⟨i, hi, hj⟩
    · exact absurd ⟨_, (hj q).symm⟩ hz
    · rw [hj]
      exact congrArg χ (D.push_eq_self F.depth (F.depth_old i hi q))

theorem patch_extend {A : Type*} (μ : slotPattern.Space → A) (b χ : P.around.W → A) :
    F.patch (extend F.place μ b) χ = extend F.place μ χ := funext fun w => by
  by_cases hw : w ∈ range F.place
  · obtain ⟨z, rfl⟩ := hw
    rw [F.patch_of_mem _ _ (mem_range_self z), F.injective_place.extend_apply,
      F.injective_place.extend_apply]
  · rw [F.patch_of_notMem _ _ hw, extend_apply' _ _ _ hw]

variable [Nonempty R.Label]

open scoped Classical in
/-- **The state sum with three annuli in place of one** is that with the old annulus, if the weights
are related by the sum of the collar. -/
theorem sum_eq (hP : P.IsRegular) (hP' : (P.withTriangles f).IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (T : (P.withTriangles f).System φ)
    (hT : ∀ z, T.gauge z = 1) (hs : ∀ z, F.place z ∉ F.tube.rim →
      Manifold.IsLocalCycleAt P.around.orientation.toOrientation
        (singularChainPush 3 F.place (slotPattern.collarSystem id).chain) (F.place z))
    {d : P.Index → Fin 3 → G} (hd : ∀ i m, P.IsSideDegree φ i m (d i m))
    (hΨ : (P.withTriangles f).IsWeight R Ψ) {Ψ₀ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}
    (hA : ∀ (χ : P.around.W → R.Label) (s : P.around.W → ℕ),
      (∀ i m, χ (P.face i (sideMiddlePoint m)) ∈ R.labelsOfDegree (d i m)) →
      (∀ i, s (P.face i stdSimplex.barycenter) < R.rank (χ (P.face i (sideMiddlePoint 0)))
        (χ (P.face i (sideMiddlePoint 1))) (χ (P.face i (sideMiddlePoint 2)))) →
      ∀ c : Colouring (fun m => P.face (h.index m)) (fun m => d (h.index m)) R,
        (∀ m l, χ (P.face (h.index m) (sideMiddlePoint l)) = c.label m l) →
        (∀ m, s (P.face (h.index m) stdSimplex.barycenter) = c.state m) →
        c.norm * systemSumWith (T.degree.comap (F.lift T)) (slotPattern.collarSystem id) R.gp R.gn
          R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
          (PivotalCategoryB.categoryDim k (R.S 1)) (fun μ r =>
            (if (∀ m l, μ (slotFace false h.copy m (sideMiddlePoint l)) = c.label m l) ∧
              ∀ m, r (slotFace false h.copy m stdSimplex.barycenter) = c.state m then 1 else 0) *
                Ψ (extend F.place μ χ) (extend F.place r s)) = Ψ₀ χ s) :
    (P.withTriangles f).sum φ R Ψ = P.sum φ R Ψ₀ := by
  obtain ⟨S₀, -⟩ := hP.exists_system φ
  let g := F.gluing φ hP
  let S₁ := F.system T hT hs
  have hself : ∀ χ s, Ψ (F.patch χ (χ ∘ D.push F.depth)) (F.patch s (s ∘ D.push F.depth)) =
      Ψ χ s := fun χ s =>
    hΨ (fun j m => F.patch_push χ j _) fun j => F.patch_push s j _
  have key := g.sum_nested (R := R) hP.isProper F.isProper_tube hP' hγ hc S₀ S₁ T hT
    (tri := fun m => P.face (h.index m)) (d := fun m => d (h.index m)) (fun _ _ _ _ => Iff.rfl)
    (fun m l z hz => hd _ l (g.left.pull S₀ T hT) z hz)
    (Ψ := fun χ s μ r => Ψ (F.patch μ χ) (F.patch r s))
    (fun μ r => F.isWeight_patch_left hΨ μ r)
    (fun χ s => F.isWeight_patch_right S₀ hP.isProper hΨ χ s)
    (fun χ χ' s s' hχ hs' => (hself χ s).trans ((hΨ hχ hs').trans (hself χ' s').symm))
  let V : Colouring (fun m => P.face (h.index m)) (fun m => d (h.index m)) R →
      (P.around.W → R.Label) → (P.around.W → ℕ) → k := fun c χ s =>
    (g.right.pull S₁ T hT).value R fun μ r =>
      F.tube.frozen g.second c μ r * Ψ (F.patch μ χ) (F.patch r s)
  have hV : ∀ c, P.IsWeight R (V c) := fun c χ χ' s s' hχ hs' =>
    congrArg ((g.right.pull S₁ T hT).value R) (funext₂ fun μ r =>
      congrArg (_ * ·) (F.isWeight_patch_left hΨ μ r hχ hs'))
  calc (P.withTriangles f).sum φ R Ψ
      = _ := (congrArg _ (funext₂ hself)).symm
    _ = _ := key
    _ = ∑ c : Colouring (fun m => P.face (h.index m)) (fun m => d (h.index m)) R,
          c.norm * P.sum φ R fun χ s => P.frozen h.index c χ s * V c χ s :=
        Finset.sum_congr rfl fun c _ => congrArg (c.norm * ·)
          (sum_eq_value hP hγ hc (g.left.pull S₀ T hT) (IsWeight.frozen_mul _ c (hV c))).symm
    _ = P.sum φ R fun χ s => ∑ c : Colouring (fun m => P.face (h.index m))
          (fun m => d (h.index m)) R, c.norm * (P.frozen h.index c χ s * V c χ s) :=
        (sum_sum_mul _ _ _).symm
    _ = P.sum φ R Ψ₀ := hP.isProper.sum_congr hd fun χ s hχ hs' => ?_
  let c₀ : Colouring (fun m => P.face (h.index m)) (fun m => d (h.index m)) R :=
    { label := fun m l => χ (P.face (h.index m) (sideMiddlePoint l))
      state := fun m => s (P.face (h.index m) stdSimplex.barycenter)
      label_mem := fun m l => hχ _ l
      label_eq := fun m l m' l' e => congrArg χ e
      state_lt := fun m => hs' _ }
  rw [Finset.sum_eq_single c₀ (fun c _ hc' => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [show P.frozen h.index c₀ χ s = (1 : k) from if_pos ⟨fun _ _ => rfl, fun _ => rfl⟩, one_mul,
      ← hA χ s hχ hs' c₀ (fun _ _ => rfl) fun _ => rfl]
    refine congrArg (c₀.norm * ·) ?_
    refine Eq.trans (b := systemSumWith (T.degree.comap (F.lift T)) (slotPattern.collarSystem id)
      R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) fun μ r =>
        F.tube.frozen g.second c₀ (extend F.place μ fun _ => Classical.arbitrary R.Label)
          (extend F.place r fun _ => 0) *
            Ψ (F.patch (extend F.place μ fun _ => Classical.arbitrary R.Label) χ)
              (F.patch (extend F.place r fun _ => 0) s)) rfl
      (congrArg _ (funext₂ fun μ r => ?_))
    rw [F.patch_extend, F.patch_extend]
    have hμ : ∀ m l, extend F.place μ (fun _ => Classical.arbitrary R.Label)
        (F.tube.face (g.second m) (sideMiddlePoint l)) =
          μ (slotFace false h.copy m (sideMiddlePoint l)) := fun _ _ =>
      F.injective_place.extend_apply μ _ _
    have hr : ∀ m, extend F.place r (fun _ => 0)
        (F.tube.face (g.second m) stdSimplex.barycenter) =
          r (slotFace false h.copy m stdSimplex.barycenter) := fun _ =>
      F.injective_place.extend_apply r _ _
    refine congrArg (· * _) ?_
    unfold frozen
    split_ifs with h₁ h₂ h₂
    exacts [rfl, absurd ⟨fun m l => (hμ m l).symm.trans (h₁.1 m l),
      fun m => (hr m).symm.trans (h₁.2 m)⟩ h₂, absurd ⟨fun m l => (hμ m l).trans (h₂.1 m l),
      fun m => (hr m).trans (h₂.2 m)⟩ h₁, rfl]
  · rw [show P.frozen h.index c χ s = (0 : k) from if_neg fun H => hc' ?_, zero_mul, mul_zero]
    cases c
    obtain ⟨H₁, H₂⟩ := H
    simp only [c₀, Colouring.mk.injEq]
    exact ⟨funext₂ fun m l => (H₁ m l).symm, funext fun m => (H₂ m).symm⟩

end Insertion.Filling

end FurtherTheorems.GraphHQFT.Region

end
