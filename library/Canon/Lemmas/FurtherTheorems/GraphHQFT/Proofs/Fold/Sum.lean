/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Sign
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Sum

/-!
# The state sum of a region with triangles exchanged across a flat tetrahedron

The state sum with the new triangles is one with the old triangles.  The weight there is the sum of
the tetrahedron.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Fold.sum_eq`: the two sums are equal if the weights are related by
  the tetrahedron.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
  AlgebraicTopology

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Fold

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
  (h : P.Fold f) (D : P.Model)

open scoped Classical in
/-- Values on the tetrahedron and values off it. -/
def patch {A : Type*} (μ χ : P.around.W → A) : P.around.W → A :=
  (range (h.place D)).piecewise μ χ

theorem patch_of_mem {A : Type*} (μ χ : P.around.W → A) {w : P.around.W}
    (hw : w ∈ range (h.place D)) : h.patch D μ χ w = μ w :=
  if_pos hw

theorem patch_of_notMem {A : Type*} (μ χ : P.around.W → A) {w : P.around.W}
    (hw : w ∉ range (h.place D)) : h.patch D μ χ w = χ w :=
  if_neg hw

/-- A new triangle is a side of the tetrahedron or one of the others. -/
theorem mem_or_exists (j : ι) : (∃ i, ∀ q, f j q = h.place D (tetraSide i q)) ∨
    ∃ i ∉ range h.index, f j = P.face i := by
  rcases h.face_cases j with hj | ⟨i, hi, hj⟩
  · exact .inr hj
  · exact .inl ⟨i, fun q => (DFunLike.congr_fun hj q).trans (h.place_new D hi q).symm⟩

theorem patch_congr_left {A : Type*} (μ : P.around.W → A) {χ χ' : P.around.W → A} (j : ι)
    {q : stdSimplex ℝ (Fin 3)} (hq : ∀ i, χ (P.face i q) = χ' (P.face i q)) :
    h.patch D μ χ (f j q) = h.patch D μ χ' (f j q) := by
  by_cases hz : f j q ∈ range (h.place D)
  · rw [h.patch_of_mem _ _ _ hz, h.patch_of_mem _ _ _ hz]
  · rw [h.patch_of_notMem _ _ _ hz, h.patch_of_notMem _ _ _ hz]
    rcases h.mem_or_exists D j with ⟨i, hj⟩ | ⟨i, -, hj⟩
    · exact absurd ⟨_, (hj q).symm⟩ hz
    · rw [hj]
      exact hq i

variable {h} in
/-- A point of another triangle on the tetrahedron is on an old triangle. -/
theorem Filling.exists_tetraSide_eq (F : h.Filling) (hP : P.IsProper) {i : P.Index}
    (hi : i ∉ range h.index) {q : stdSimplex ℝ (Fin 3)} (hq : P.face i q ∈ range (h.place D)) :
    ∃ m q', P.face (h.index m) q' = P.face i q ∧ h.place D (tetraSide m q') = P.face i q := by
  obtain ⟨y, hy⟩ := hq
  have hs : D.push F.depth (P.face i q) = P.face i q := D.push_eq_self F.depth (F.depth_old i hi q)
  obtain ⟨m, q', e⟩ := F.exists_face_eq D hP (hP.face_mem i q) (hs.trans hy.symm)
  exact ⟨m, q', e, (F.place_old D m q').trans ((congrArg _ e).trans hs)⟩

variable {h} in
theorem Filling.patch_congr_right (F : h.Filling) (hP : P.IsProper) {A : Type*}
    {μ μ' : P.around.W → A} (χ : P.around.W → A) (j : ι) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ m q', q' = q ∨ (∃ i i', P.face i q = P.face i' q') →
      μ (h.place D (tetraSide m q')) = μ' (h.place D (tetraSide m q'))) :
    h.patch D μ χ (f j q) = h.patch D μ' χ (f j q) := by
  by_cases hz : f j q ∈ range (h.place D)
  · rw [h.patch_of_mem _ _ _ hz, h.patch_of_mem _ _ _ hz]
    rcases h.mem_or_exists D j with ⟨m, hj⟩ | ⟨i, hi, hj⟩
    · rw [hj]
      exact hq m q (.inl rfl)
    · rw [hj] at hz ⊢
      obtain ⟨m, q', e, e'⟩ := F.exists_tetraSide_eq D hP hi hz
      rw [← e']
      exact hq m q' (.inr ⟨_, _, e.symm⟩)
  · rw [h.patch_of_notMem _ _ _ hz, h.patch_of_notMem _ _ _ hz]

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}

theorem isWeight_patch_left (hΨ : (P.withTriangles f).IsWeight R Ψ) (μ : P.around.W → R.Label)
    (r : P.around.W → ℕ) : P.IsWeight R fun χ s => Ψ (h.patch D μ χ) (h.patch D r s) :=
  fun _ _ _ _ hχ hs => hΨ (fun j m => h.patch_congr_left D μ j fun i => hχ i m)
    fun j => h.patch_congr_left D r j hs

variable {h} in
theorem Filling.isWeight_patch_right (F : h.Filling) (S : P.System φ) (hP : P.IsProper)
    (hΨ : (P.withTriangles f).IsWeight R Ψ) (χ : P.around.W → R.Label) (s : P.around.W → ℕ) :
    (h.block D).IsWeight R fun μ r => Ψ (h.patch D μ χ) (h.patch D r s) := fun μ μ' r r' hμ hr =>
  hΨ (fun j m => F.patch_congr_right D hP χ j fun m' q' hq => by
    obtain ⟨l, rfl⟩ : ∃ l, sideMiddlePoint l = q' := by
      rcases hq with rfl | ⟨i, i', e⟩
      · exact ⟨m, rfl⟩
      · exact S.exists_side_eq hP e
    exact hμ m' l) fun j => F.patch_congr_right D hP s j fun m' q' hq => by
      obtain rfl : stdSimplex.barycenter = q' := by
        rcases hq with rfl | ⟨i, i', e⟩
        · rfl
        · exact (S.eq_of_face_eq hP barycenter_ne_zero e).2
      exact hr m'

variable {h} in
theorem Filling.patch_push (F : h.Filling) {A : Type*} (χ : P.around.W → A) (j : ι)
    (q : stdSimplex ℝ (Fin 3)) : h.patch D χ (χ ∘ D.push F.depth) (f j q) = χ (f j q) := by
  by_cases hz : f j q ∈ range (h.place D)
  · exact h.patch_of_mem D _ _ hz
  · rw [h.patch_of_notMem _ _ _ hz]
    rcases h.mem_or_exists D j with ⟨i, hj⟩ | ⟨i, hi, hj⟩
    · exact absurd ⟨_, (hj q).symm⟩ hz
    · rw [hj]
      exact congrArg χ (D.push_eq_self F.depth (F.depth_old i hi q))

theorem patch_extend {A : Type*} (μ : stdSimplex ℝ (Fin 4) → A) (b χ : P.around.W → A) :
    h.patch D (extend (h.place D) μ b) χ = extend (h.place D) μ χ := funext fun w => by
  have hi := h.injective_place D
  by_cases hw : w ∈ range (h.place D)
  · obtain ⟨z, rfl⟩ := hw
    rw [h.patch_of_mem _ _ _ (mem_range_self z), hi.extend_apply, hi.extend_apply]
  · rw [h.patch_of_notMem _ _ _ hw, extend_apply' _ _ _ hw]

variable [Nonempty R.Label]

open scoped Classical in
/-- **The state sum with the new triangles** is that with the old ones, if the weights are related
by the sum of the tetrahedron. -/
theorem sum_eq (hP : P.IsRegular) (hP' : (P.withTriangles f).IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (T : (P.withTriangles f).System φ)
    (hT : ∀ z, T.gauge z = 1) {pos : Bool} (hs : ∀ y, h.place D y ∉ (h.block D).rim →
      Manifold.IsLocalCycleAt P.around.orientation.toOrientation
        (singularChainPush 3 (h.place D) (h.cell D pos).chain) (h.place D y))
    {d : P.Index → Fin 3 → G} (hd : ∀ i m, P.IsSideDegree φ i m (d i m))
    (hΨ : (P.withTriangles f).IsWeight R Ψ) {Ψ₀ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}
    (hA : ∀ (χ : P.around.W → R.Label) (s : P.around.W → ℕ),
      (∀ i m, χ (P.face i (sideMiddlePoint m)) ∈ R.labelsOfDegree (d i m)) →
      (∀ i, s (P.face i stdSimplex.barycenter) < R.rank (χ (P.face i (sideMiddlePoint 0)))
        (χ (P.face i (sideMiddlePoint 1))) (χ (P.face i (sideMiddlePoint 2)))) →
      ∀ c : Colouring (fun m => P.face (h.index m)) (fun m => d (h.index m)) R,
        (∀ m l, χ (P.face (h.index m) (sideMiddlePoint l)) = c.label m l) →
        (∀ m, s (P.face (h.index m) stdSimplex.barycenter) = c.state m) →
        c.norm * systemSumWith (T.degree.comap (h.lift D T)) (h.cell D pos) R.gp R.gn
          R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
          (PivotalCategoryB.categoryDim k (R.S 1)) (fun μ r =>
            (if (∀ (m : {i // h.slant.coord i < 0}) l,
              μ (tetraSide m (sideMiddlePoint l)) = c.label m l) ∧
                ∀ m : {i // h.slant.coord i < 0}, r (tetraSide m stdSimplex.barycenter) = c.state m
                  then 1 else 0) * Ψ (extend (h.place D) μ χ) (extend (h.place D) r s)) = Ψ₀ χ s) :
    (P.withTriangles f).sum φ R Ψ = P.sum φ R Ψ₀ := by
  obtain ⟨S₀, -⟩ := hP.exists_system φ
  obtain ⟨F⟩ := h.nonempty_filling hP
  let g := F.gluing D φ hP
  let S₁ := h.system D T hT pos hs
  have hself : ∀ χ s, Ψ (h.patch D χ (χ ∘ D.push F.depth)) (h.patch D s (s ∘ D.push F.depth)) =
      Ψ χ s := fun χ s =>
    hΨ (fun j m => F.patch_push D χ j _) fun j => F.patch_push D s j _
  have key := g.sum_nested (R := R) hP.isProper (h.isProper_block D) hP' hγ hc S₀ S₁ T hT
    (tri := fun m => P.face (h.index m)) (d := fun m => d (h.index m)) (fun _ _ _ _ => Iff.rfl)
    (fun m l z hz => hd _ l (g.left.pull S₀ T hT) z hz)
    (Ψ := fun χ s μ r => Ψ (h.patch D μ χ) (h.patch D r s))
    (fun μ r => h.isWeight_patch_left D hΨ μ r)
    (fun χ s => F.isWeight_patch_right D S₀ hP.isProper hΨ χ s)
    (fun χ χ' s s' hχ hs' => (hself χ s).trans ((hΨ hχ hs').trans (hself χ' s').symm))
  let V : Colouring (fun m => P.face (h.index m)) (fun m => d (h.index m)) R →
      (P.around.W → R.Label) → (P.around.W → ℕ) → k := fun c χ s =>
    (g.right.pull S₁ T hT).value R fun μ r =>
      (h.block D).frozen g.second c μ r * Ψ (h.patch D μ χ) (h.patch D r s)
  have hV : ∀ c, P.IsWeight R (V c) := fun c χ χ' s s' hχ hs' =>
    congrArg ((g.right.pull S₁ T hT).value R) (funext₂ fun μ r =>
      congrArg (_ * ·) (h.isWeight_patch_left D hΨ μ r hχ hs'))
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
    refine Eq.trans (b := systemSumWith (T.degree.comap (h.lift D T)) (h.cell D pos)
      R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) fun μ r =>
        (h.block D).frozen g.second c₀ (extend (h.place D) μ fun _ => Classical.arbitrary R.Label)
          (extend (h.place D) r fun _ => 0) *
            Ψ (h.patch D (extend (h.place D) μ fun _ => Classical.arbitrary R.Label) χ)
              (h.patch D (extend (h.place D) r fun _ => 0) s)) rfl
      (congrArg _ (funext₂ fun μ r => ?_))
    rw [h.patch_extend, h.patch_extend]
    have hi := h.injective_place D
    have hμ : ∀ (m : {i // h.slant.coord i < 0}) l,
        extend (h.place D) μ (fun _ => Classical.arbitrary R.Label)
          ((h.block D).face (g.second m) (sideMiddlePoint l)) =
            μ (tetraSide m (sideMiddlePoint l)) := fun _ _ =>
      hi.extend_apply μ _ _
    have hr : ∀ m : {i // h.slant.coord i < 0}, extend (h.place D) r (fun _ => 0)
        ((h.block D).face (g.second m) stdSimplex.barycenter) =
          r (tetraSide m stdSimplex.barycenter) := fun _ =>
      hi.extend_apply r _ _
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

end FurtherTheorems.GraphHQFT.Region.Fold

end
