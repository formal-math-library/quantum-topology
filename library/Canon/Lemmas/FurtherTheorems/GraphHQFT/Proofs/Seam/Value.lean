/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Entry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Linear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Move

/-!
# The state sum of a glued coloured graph

The state sum of the exterior of a coloured graph glued from two is the sum over the summands of the
colours at the seam and over the colourings of the triangles there of the products of the state sums
of the parts.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Gluing.value_eq_sum`: the state sum.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Gluing.entry_eq_sum`: the entries of the matrix are those
  of the product of the matrices of the parts.
-/

open Function Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT HQFT.StateSum
open DefectTQFT TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open CategoryTheory.PivotalCategoryB FieldTheoryResults.DeltaSurface
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A functional of labels and states **sees only** the triangles `f`: the labels at the middles of
their sides and the states at their barycentres. -/
def SeesOnly {W T A K : Type*} [TopologicalSpace W] (f : T → C(stdSimplex ℝ (Fin 3), W))
    (Φ : (W → A) → (W → ℕ) → K) : Prop :=
  ∀ ⦃χ χ' s s'⦄, (∀ t m, χ (f t (sideMiddlePoint m)) = χ' (f t (sideMiddlePoint m))) →
    (∀ t, s (f t stdSimplex.barycenter) = s' (f t stdSimplex.barycenter)) → Φ χ s = Φ χ' s'

open scoped Classical in
/-- Freezing a colouring sees only its triangles. -/
theorem Region.frozen_eq {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
    {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} {Y J : Type}
    [TopologicalSpace Y] {t : J → C(stdSimplex ℝ (Fin 3), Y)} {d : J → Fin 3 → G} (P : Region X x)
    (ι : J → P.Index)
    (c : Colouring t d R) {χ χ' : P.around.W → R.Label} {s s' : P.around.W → ℕ}
    (hχ : ∀ i m, χ (P.face (ι i) (sideMiddlePoint m)) = χ' (P.face (ι i) (sideMiddlePoint m)))
    (hs : ∀ i, s (P.face (ι i) stdSimplex.barycenter) = s' (P.face (ι i) stdSimplex.barycenter)) :
    (P.frozen ι c χ s : k) = P.frozen ι c χ' s' :=
  if_congr (and_congr (forall₂_congr fun i m => by rw [hχ]) (forall_congr' fun i => by rw [hs]))
    rfl rfl

namespace ColouredCutGraph.Gluing

attribute [local instance] leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ}
  [IsIdempotentComplete C] [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  [Nonempty R.Label] {P₀ P₁ P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ}
  (g : Gluing P₀ P₁ P) {η₀ : ∀ q, Path (P₀.map q) x} {η₁ : ∀ q, Path (P₁.map q) x}
  {η : ∀ q, Path (P.map q) x} {T₀ T₁ N : Type} {f₀ : T₀ → C(stdSimplex ℝ (Fin 3), P₀.space.W)}
  {f₁ : T₁ → C(stdSimplex ℝ (Fin 3), P₁.space.W)} {n₀ : N → C(stdSimplex ℝ (Fin 3), P₀.space.W)}
  {n₁ : N → C(stdSimplex ℝ (Fin 3), P₁.space.W)}
  (h₀ : (P₀.region (Sum.elim f₀ n₀) η₀).IsRegular)
  (h₁ : (P₁.region (Sum.elim n₁ f₁) η₁).IsRegular)
  (hP : (P.region (g.outer f₀ f₁) η).IsRegular) (hη : g.PathsAgree η₀ η₁)
  (hf : ∀ t q, g.outer f₀ f₁ t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W)
  (hcorner : ∀ v, (η ⟨_, P.graph.corner_mem v⟩).Homotopic
    (((g.isGlued.halves.way v).map P.map.continuous).trans
      (g.path η₀ η₁ ⟨_, g.isGlued.halves.corner_mem v⟩)))
  (houter : ∀ t l, (η ⟨_, hP.vertex_notMem (.inr t) l⟩).Homotopic
    (g.path η₀ η₁ ⟨_, hP.vertex_notMem (.inr t) l⟩))
  (hn : ∀ i q, g.left.map (n₀ i q) = g.right.map (n₁ i q))
  (hcov : ∀ v ∈ P₀.graph.exterior, ∀ v' ∈ P₁.graph.exterior, g.left.map v = g.right.map v' →
    ∃ i q, n₀ i q = v)

omit [Nonempty R.Label] [IsAdditiveSpherical k C]
    [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
/-- Labels carried along to the halves of an embedded graph. -/
theorem agreeOnSheets_move {J : Type*}
    {Q P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} {F : Q.graph.Embedding P.graph}
    {H : P.graph.Halves} (hF : F.IsOver H) (χ : P.space.W → J) :
    AgreeOnSheets F.toPart (χ ∘ F.map) (χ ∘ H.move) := fun c b _ z' hz =>
  congrArg χ ((H.move_sheet (F.coupon c) b z').trans (hF.sheet_eq c b hz))

section

variable {D : P.Splits R} {m : P.CutSlits R} {L : Type} [Fintype L]
  {seam : L → {r : P.graph.Strand // r.1.1 ∉ P.graph.cut}}
  (hL : Bijective (Sum.elim (Sum.elim g.left.whole g.right.whole) seam))
  {m₀ : (∀ l, (D (seam l)).ι) → P₀.CutSlits R} {m₁ : (∀ l, (D (seam l)).ι) → P₁.CutSlits R}
  (hm₀ : ∀ (κ : ∀ r, (D r).ι) r hr,
    m₀ (fun l => κ (seam l)) r hr = g.isoLeft.slits (P.slits D m κ) r)
  (hm₁ : ∀ (κ : ∀ r, (D r).ι) r hr,
    m₁ (fun l => κ (seam l)) r hr = g.isoRight.slits (P.slits D m κ) r)

omit [Nonempty R.Label] in
include hL hm₀ hm₁ in
open scoped Classical in
/-- The weight of the glued graph over the halves of the arcs of the parts. -/
theorem weight_move (χ : P.space.W → R.Label) (s : P.space.W → ℕ) :
    P.weight D m (χ ∘ g.isGlued.halves.move) (s ∘ g.isGlued.halves.move) =
      ∑ κ, P₀.weight (g.isoLeft.splits D) (m₀ κ) (χ ∘ g.left.map) (s ∘ g.left.map) *
        P₁.weight (g.isoRight.splits D) (m₁ κ) (χ ∘ g.right.map) (s ∘ g.right.map) :=
  weight_eq_sum g.isoLeft g.isoRight g.isGlued.bijective_coupon
    (agreeOnSheets_move g.isGlued.isOver χ) (agreeOnSheets_move g.isGlued.isOver s)
    (agreeOnSheets_move g.isGlued.isOver' χ) (agreeOnSheets_move g.isGlued.isOver' s) D m seam hL
    m₀ m₁ hm₀ hm₁

omit [IsAdditiveSpherical k C] in
include hf hcorner houter in
/-- The region with the triangles of both parts is regular. -/
theorem isRegular_region : (g.region η₀ η₁ f₀ f₁).IsRegular :=
  (P.nonempty_rimIsotopy g.isGlued.halves hf hcorner _ houter).some.isRegular hP

variable [Fintype N] {Y : Type} [TopologicalSpace Y] {tri : N → C(stdSimplex ℝ (Fin 3), Y)}
  {d : N → Fin 3 → G} (htri : ∀ i i' q q', tri i q = tri i' q' ↔ n₀ i q = n₀ i' q')
  (hd : ∀ i l, (P₀.region (Sum.elim f₀ n₀) η₀).IsSideDegree φ (.inr (.inr i)) l (d i l))
  (hc : categoryDim k (R.S 1) ≠ 0)

include hL hm₀ hm₁ h₀ h₁ hη hf hcorner houter hn hcov htri hd hc in
open scoped Classical in
/-- **The state sum of a glued coloured graph**: the sum over the summands of the colours at the
seam and over the colourings of the triangles there. -/
theorem value_eq_sum {Φ₀ : (P₀.space.W → R.Label) → (P₀.space.W → ℕ) → k} (hΦ₀ : SeesOnly f₀ Φ₀)
    {Φ₁ : (P₁.space.W → R.Label) → (P₁.space.W → ℕ) → k} (hΦ₁ : SeesOnly f₁ Φ₁) :
    P.value D m (g.outer f₀ f₁) η (fun χ s => Φ₀ (χ ∘ g.left.map) (s ∘ g.left.map) *
      Φ₁ (χ ∘ g.right.map) (s ∘ g.right.map)) =
    ∑ κ, ∑ c : Colouring tri d R, c.norm *
      P₀.value (g.isoLeft.splits D) (m₀ κ) (Sum.elim f₀ n₀) η₀ (fun χ s =>
        (P₀.region (Sum.elim f₀ n₀) η₀).frozen (.inr ∘ .inr) c χ s * Φ₀ χ s) *
      P₁.value (g.isoRight.splits D) (m₁ κ) (Sum.elim n₁ f₁) η₁ fun χ s =>
        (P₁.region (Sum.elim n₁ f₁) η₁).frozen (.inr ∘ .inl) c χ s * Φ₁ χ s := by
  set H := g.isGlued.halves
  have hmove : ∀ t q, H.move (g.outer f₀ f₁ t q) = g.outer f₀ f₁ t q := fun t q =>
    H.move_of_mem_boundary (hf t q)
  have hw : (P.region (g.outer f₀ f₁) η).IsWeight R fun χ s =>
      Φ₀ (χ ∘ g.left.map) (s ∘ g.left.map) * Φ₁ (χ ∘ g.right.map) (s ∘ g.right.map) *
        P.weight D m χ s := fun χ χ' s s' hχ hs => by
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (hΦ₀ (fun t => hχ (.inr (.inl t)))
      fun t => hs (.inr (.inl t))) (hΦ₁ (fun t => hχ (.inr (.inr t))) fun t => hs (.inr (.inr t))))
      (P.isWeight_weight m _ η hχ hs)
  refine (P.sum_move H hf hcorner hP hc houter hw).symm.trans ?_
  let Ψ₀ κ χ s := Φ₀ χ s * P₀.weight (g.isoLeft.splits D) (m₀ κ) χ s
  let Ψ₁ κ χ s := Φ₁ χ s * P₁.weight (g.isoRight.splits D) (m₁ κ) χ s
  have e : ∀ (χ : P.space.W → R.Label) (s : P.space.W → ℕ),
      Φ₀ ((χ ∘ H.move) ∘ g.left.map) ((s ∘ H.move) ∘ g.left.map) *
        Φ₁ ((χ ∘ H.move) ∘ g.right.map) ((s ∘ H.move) ∘ g.right.map) *
          P.weight D m (χ ∘ H.move) (s ∘ H.move) =
      ∑ κ, 1 * (Ψ₀ κ (χ ∘ g.left.map) (s ∘ g.left.map) *
        Ψ₁ κ (χ ∘ g.right.map) (s ∘ g.right.map)) := fun χ s => by
    rw [g.weight_move hL hm₀ hm₁, Finset.mul_sum,
      hΦ₀ (χ' := χ ∘ g.left.map) (s' := s ∘ g.left.map) (fun t l => congrArg χ (hmove (.inl t) _))
        fun t => congrArg s (hmove (.inl t) _),
      hΦ₁ (χ' := χ ∘ g.right.map) (s' := s ∘ g.right.map) (fun t l => congrArg χ (hmove (.inr t) _))
        fun t => congrArg s (hmove (.inr t) _)]
    exact Finset.sum_congr rfl fun κ _ => (mul_mul_mul_comm _ _ _ _).trans (one_mul _).symm
  refine (congrArg (Region.sum _ φ R) (funext₂ e)).trans ((Region.sum_sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun κ _ => (one_mul _).trans ?_))
  have hΨ₀ : (P₀.region f₀ η₀).IsWeight R (Ψ₀ κ) := fun χ χ' s s' hχ hs =>
    congrArg₂ (· * ·) (hΦ₀ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (P₀.isWeight_weight _ _ η₀ hχ hs)
  have hΨ₁ : (P₁.region f₁ η₁).IsWeight R (Ψ₁ κ) := fun χ χ' s s' hχ hs =>
    congrArg₂ (· * ·) (hΦ₁ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (P₁.isWeight_weight _ _ η₁ hχ hs)
  let : Fintype (g.regionGluing h₀ h₁ hη hn hcov).Common := ‹Fintype N›
  have key := (g.regionGluing h₀ h₁ hη hn hcov).sum_mul (R := R) h₀ h₁
    (g.isRegular_region hP hf hcorner houter) hγ hc htri hd (Ψ₀ := Ψ₀ κ) (Ψ₁ := Ψ₁ κ) ?_ ?_ ?_
  · refine key.trans (Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) (congrArg (c.norm * ·)
      (congrArg (Region.sum _ φ R) (funext₂ fun χ s => ?_)))
        (congrArg (Region.sum _ φ R) (funext₂ fun χ s => ?_)))
    exacts [(mul_assoc _ _ _).symm, (mul_assoc _ _ _).symm]
  · intro χ χ' s s' hχ hs
    exact hΨ₀ (Sum.rec (fun y => hχ (.inl y)) fun t => hχ (.inr (.inl t)))
      (Sum.rec (fun y => hs (.inl y)) fun t => hs (.inr (.inl t)))
  · intro χ χ' s s' hχ hs
    exact hΨ₁ (Sum.rec (fun y => hχ (.inl y)) fun t => hχ (.inr (.inr t)))
      (Sum.rec (fun y => hs (.inl y)) fun t => hs (.inr (.inr t)))
  · intro χ χ' s s' hχ hs
    have e₀ := g.isGlued.isOver.cellFace_cell
    have e₁ := g.isGlued.isOver'.cellFace_cell
    refine congrArg₂ (· * ·) (hΨ₀ ?_ ?_) (hΨ₁ ?_ ?_)
    · rintro (y | t) l
      · exact (congrArg χ (e₀ y _)).symm.trans ((hχ (.inl (g.left.cell y)) l).trans
          (congrArg χ' (e₀ y _)))
      · exact hχ (.inr (.inl t)) l
    · rintro (y | t)
      · exact (congrArg s (e₀ y _)).symm.trans ((hs (.inl (g.left.cell y))).trans
          (congrArg s' (e₀ y _)))
      · exact hs (.inr (.inl t))
    · rintro (y | t) l
      · exact (congrArg χ (e₁ y _)).symm.trans ((hχ (.inl (g.right.cell y)) l).trans
          (congrArg χ' (e₁ y _)))
      · exact hχ (.inr (.inr t)) l
    · rintro (y | t)
      · exact (congrArg s (e₁ y _)).symm.trans ((hs (.inl (g.right.cell y))).trans
          (congrArg s' (e₁ y _)))
      · exact hs (.inr (.inr t))

include hL hm₀ hm₁ h₀ h₁ hη hf hcorner houter hn hcov htri hd hc in
open scoped Classical in
/-- **The matrix of a glued coloured graph**: the product of those of the parts, summed over the
summands of the colours at the seam. -/
theorem entry_eq_sum [Fintype T₀] {Y₀ Y₁ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
    {t₀ : T₀ → C(stdSimplex ℝ (Fin 3), Y₀)} {d₀ : T₀ → Fin 3 → G}
    {t₁ : T₁ → C(stdSimplex ℝ (Fin 3), Y₁)} {d₁ : T₁ → Fin 3 → G} (c₁ : Colouring t₁ d₁ R)
    (c₀ : Colouring t₀ d₀ R) :
    P.entry D m (fun t => g.left.map.comp (f₀ t)) (fun t => g.right.map.comp (f₁ t)) η c₁ c₀ =
      ∑ κ, ∑ c : Colouring tri d R, P₁.entry (g.isoRight.splits D) (m₁ κ) n₁ f₁ η₁ c₁ c *
        P₀.entry (g.isoLeft.splits D) (m₀ κ) f₀ n₀ η₀ c c₀ := by
  have key := g.value_eq_sum h₀ h₁ hP hη hf hcorner houter hn hcov hL hm₀ hm₁ htri hd hc
    (Φ₀ := (P₀.region (Sum.elim f₀ n₀) η₀).frozen (.inr ∘ .inl) c₀)
    (fun _ _ _ _ => (P₀.region (Sum.elim f₀ n₀) η₀).frozen_eq (Sum.inr ∘ Sum.inl) c₀)
    (Φ₁ := (P₁.region (Sum.elim n₁ f₁) η₁).frozen (.inr ∘ .inr) c₁)
    (fun _ _ _ _ => (P₁.region (Sum.elim n₁ f₁) η₁).frozen_eq (Sum.inr ∘ Sum.inr) c₁)
  refine (congrArg (c₀.norm * ·) ((congrArg (P.value D m _ η) (funext₂ fun χ s =>
    mul_comm _ _)).trans key)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : ∀ a b p q : k, a * (b * p * q) = b * q * (a * p) := fun a b p q => by ring
  exact (e _ _ _ _).trans (congrArg (c.norm * · * _) (congrArg (P₁.value _ _ _ η₁)
    (funext₂ fun χ s => mul_comm _ _)))

end

end ColouredCutGraph.Gluing

end FurtherTheorems.GraphHQFT

end
