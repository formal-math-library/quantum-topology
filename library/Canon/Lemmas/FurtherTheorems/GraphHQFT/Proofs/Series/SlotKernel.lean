/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.CollarInner
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpherePrismSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotSides

/-!
# The state sum of the collar of a slot with one annulus frozen

The state sum of a system is a sum over the values on a set of sums over the others.  For the collar
of a slot and its inner end these values are the colourings of two annuli with two sides in common.
With the colouring of one annulus frozen the sum runs over those of the other.

## Main results

* `FurtherTheorems.GraphHQFT.systemSumWith_eq_collarKernel`: the values on a set first.
* `FurtherTheorems.GraphHQFT.norm_mul_systemSumWith_frozen`: the collar of a slot with one annulus
  frozen.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.DeltaSurface
open FieldTheoryResults.CutExterior (cellCorner)
open StateSum (assignSum assignSum_congr mul_assignSum TetWeights)
open scoped Classical

universe w w' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section General

variable {V : Type} [TopologicalSpace V] {B : Set V} {G : Type*} [Group G] {k : Type*} [Field k]
  {J I₀ : Type*} (T : TetraSystem V B) (inner : Set V) (ρ : PathDegree V G)
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k)
  (q : k)

/-- **The state sum with the values on a set first**: the middles of edges and faces in the set, and
for given values there what the system makes of the weight. -/
theorem systemSumWith_eq_collarKernel [Nonempty J] [Nonempty I₀]
    (hst : ∀ χ χ' : V → J, (∀ v ∈ T.edgeCentres, v ∈ inner → χ v = χ' v) →
      ∀ v ∈ T.faceCentres, v ∈ inner → stateSet T st χ v = stateSet T st χ' v)
    (Φ : (V → J) → (V → I₀) → k) :
    systemSumWith ρ T gp gn col st d q Φ =
      q⁻¹ ^ (T.vertexPoints.filter (· ∈ inner)).card *
        assignSum (fun p => col (colourDeg ρ T p)) (T.edgeCentres.filter (· ∈ inner))
          (fun _ => Classical.arbitrary J) fun χ =>
            (∏ p ∈ T.edgeCentres.filter (· ∈ inner), d (χ p)) *
              assignSum (stateSet T st χ) (T.faceCentres.filter (· ∈ inner))
                (fun _ => Classical.arbitrary I₀) fun s =>
                  collarKernel T inner ρ gp gn col st d q Φ χ s := by
  have key := assignSum_nested
    (Finset.disjoint_filter_filter_not T.edgeCentres T.edgeCentres (· ∈ inner))
    (Finset.disjoint_filter_filter_not T.faceCentres T.faceCentres (· ∈ inner))
    (fun p => col (colourDeg ρ T p)) (stateSet T st) d
    (fun χ χ' h y hy => hst _ _ (fun v _ hv => h v fun hv' => (Finset.mem_filter.1 hv').2 hv) y
      (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2)
    (fun _ => Classical.arbitrary J) (fun _ => Classical.arbitrary I₀)
    fun χ s => Φ χ s * ∏ t, cellWeight T gp gn t χ s
  rw [Finset.filter_union_filter_not_eq, Finset.filter_union_filter_not_eq] at key
  rw [systemSumWith, key, ← Finset.card_filter_add_card_filter_not (· ∈ inner), pow_add, mul_assoc,
    mul_assignSum]
  refine congrArg (_ * ·) (assignSum_congr fun χ _ _ => ?_)
  rw [mul_left_comm, mul_assignSum]
  rfl

end General

/-- A triangle with the side of the given number. -/
def ringSideAt : Fin 8 → Fin 4 × Fin 3 :=
  ![(0, 0), (0, 1), (0, 2), (3, 0), (1, 2), (2, 0), (3, 2), (3, 1)]

theorem ringSide_ringSideAt (i : Fin 8) : ringSide (ringSideAt i).1 (ringSideAt i).2 = i := by
  fin_cases i <;> rfl

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [Nonempty R.Label]

/-- **The factor of a colouring of an annulus.** -/
theorem norm_eq_of_isRing {Y : Type} [TopologicalSpace Y] {tri : Fin 4 → C(stdSimplex ℝ (Fin 3), Y)}
    (h : IsRing tri) {d : Fin 4 → Fin 3 → G} (c : Colouring tri d R) :
    c.norm = PivotalCategoryB.categoryDim k (R.S 1) ^ 4 *
      (∏ i, R.weight (c.label (ringSideAt i).1 (ringSideAt i).2))⁻¹ := by
  have hside : ∀ p q : Fin 4 × Fin 3, Colouring.side tri p = Colouring.side tri q ↔
      ringSide p.1 p.2 = ringSide q.1 q.2 := fun p q =>
    (h _ _ _ _).trans ring_sideMiddlePoint_eq_iff
  have hvertex : ∀ p q : Fin 4 × Fin 3, tri p.1 (stdSimplex.vertex p.2) =
      tri q.1 (stdSimplex.vertex q.2) ↔ cellCorner p.1 p.2 = cellCorner q.1 q.2 := fun p q =>
    (h _ _ _ _).trans ring_vertex_eq_iff
  rw [Colouring.norm, ← Finset.prod_const]
  refine congrArg₂ (· * ·) ((prod_image_congr hvertex
      (w' := fun _ => PivotalCategoryB.categoryDim k (R.S 1)) fun _ => rfl).trans ?_)
    (congrArg (·⁻¹) ((prod_image_congr hside
      (w' := fun i => R.weight (c.label (ringSideAt i).1 (ringSideAt i).2)) fun p => ?_).trans ?_))
  · rw [Finset.prod_const]
    rfl
  · rw [(show (uncurry c.label).FactorsThrough (Colouring.side tri) from
      fun p q h => c.label_eq _ _ _ _ h).extend_apply]
    exact congrArg R.weight (c.label_eq _ _ _ _ ((hside p (ringSideAt _)).2
      (ringSide_ringSideAt _).symm))
  · refine Finset.prod_congr (Finset.eq_univ_of_forall fun i => ?_) fun _ _ => rfl
    exact Finset.mem_image.2 ⟨ringSideAt i, Finset.mem_univ _, ringSide_ringSideAt i⟩

section Slot

/-- The triangles on the inner end of the collar of a slot. -/
abbrev slotTri (p : Bool × Fin 4) : C(stdSimplex ℝ (Fin 3), slotPattern.Space) :=
  slotFace false p.1 p.2

variable (ρ : PathDegree slotPattern.Space G)

/-- The degrees of their sides. -/
def slotDegree (p : Bool × Fin 4) (l : Fin 3) : G :=
  colourDeg ρ (slotPattern.collarSystem id) (slotTri p (sideMiddlePoint l))

namespace Colouring

variable {ρ} (c : Colouring slotTri (slotDegree ρ) R)

/-- The labels of a colouring of the triangles on the inner end. -/
def labelAt : slotPattern.Space → R.Label :=
  extend (side slotTri) (uncurry c.label) fun _ => Classical.arbitrary R.Label

/-- The states of a colouring of the triangles on the inner end. -/
def stateAt : slotPattern.Space → ℕ :=
  extend (fun p => slotTri p stdSimplex.barycenter) c.state fun _ => Classical.arbitrary ℕ

theorem labelAt_slotFace (e : Bool) (m : Fin 4) (l : Fin 3) :
    c.labelAt (slotFace false e m (sideMiddlePoint l)) = c.label (e, m) l :=
  (show (uncurry c.label).FactorsThrough (side slotTri) from
    fun _ _ h => c.label_eq _ _ _ _ h).extend_apply _ ((e, m), l)

theorem injective_slotTri_barycenter :
    Injective fun p : Bool × Fin 4 => slotTri p stdSimplex.barycenter := fun p q h => by
  obtain ⟨h₁, h₂, -⟩ := slotFace_eq_iff.1 h
  exact Prod.ext (h₂.resolve_right (ringHeight_ne barycenter_ne_zero).2)
    (eq_of_ring_eq barycenter_ne_zero h₁)

omit [Nonempty R.Label] in
theorem stateAt_slotFace (e : Bool) (m : Fin 4) :
    c.stateAt (slotFace false e m stdSimplex.barycenter) = c.state (e, m) :=
  injective_slotTri_barycenter.extend_apply _ _ (e, m)

end Colouring

theorem card_vertexPoints_slot : ((slotPattern.collarSystem id).vertexPoints.filter
    (· ∈ {z | z.1.2 = 0})).card = 6 := by
  let f' : (Bool × Fin 4) × Fin 3 → Bool × Fin 4 := fun p =>
    let i := cellCorner p.1.2 p.2
    (if i = 0 ∨ i = 3 then false else p.1.1, i)
  have h : ∀ p q : (Bool × Fin 4) × Fin 3, slotTri p.1 (stdSimplex.vertex p.2) =
      slotTri q.1 (stdSimplex.vertex q.2) ↔ f' p = f' q := fun p q => by
    rw [slotVertex_eq_iff]
    revert p q
    decide
  have key := prod_image_congr h (w := fun _ => (2 : ℕ)) (w' := fun _ => 2) fun _ => rfl
  rw [Finset.prod_const, Finset.prod_const,
    show (Finset.univ.image f').card = 6 by decide] at key
  refine (congrArg Finset.card (Finset.ext fun v => ?_)).trans (Nat.pow_right_injective le_rfl key)
  rw [mem_vertexPoints_slot, Finset.mem_image]
  simp

/-- The product over the sides on the inner end: those of one annulus and six of the other. -/
theorem prod_edgeCentres_slot (c : Colouring slotTri (slotDegree ρ) R) (e : Bool) :
    ∏ v ∈ (slotPattern.collarSystem id).edgeCentres.filter (· ∈ {z | z.1.2 = 0}),
        R.weight (c.labelAt v) =
      (∏ i, R.weight (c.label (e, (ringSideAt i).1) (ringSideAt i).2)) *
        ∏ i ∈ {0, 2, 3, 4, 5, 6}, R.weight (c.label (!e, (ringSideAt i).1) (ringSideAt i).2) := by
  let f' : (Bool × Fin 4) × Fin 3 → Bool × Fin 8 := fun p =>
    let i := ringSide p.1.2 p.2
    (if i = 1 ∨ i = 7 then e else p.1.1, i)
  have himage : Finset.univ.image f' = Finset.univ.image (Prod.mk e) ∪
      ({0, 2, 3, 4, 5, 6} : Finset (Fin 8)).image (Prod.mk !e) := by
    revert e
    decide
  have hdisj : Disjoint ((Finset.univ : Finset (Fin 8)).image (Prod.mk e))
      (({0, 2, 3, 4, 5, 6} : Finset (Fin 8)).image (Prod.mk !e)) := by
    clear himage
    revert e
    decide
  have h : ∀ p q, Colouring.side slotTri p = Colouring.side slotTri q ↔ f' p = f' q := fun p q =>
    slotSide_eq_iff.trans (by
      clear himage hdisj
      revert p q e
      decide)
  have hE : (slotPattern.collarSystem id).edgeCentres.filter (· ∈ {z | z.1.2 = 0}) =
      Finset.univ.image (Colouring.side slotTri) := Finset.ext fun v => by
    rw [mem_edgeCentres_slot, Finset.mem_image]
    simp [Colouring.side]
  rw [hE, prod_image_congr h (w' := fun i => R.weight
    (c.label (i.1, (ringSideAt i.2).1) (ringSideAt i.2).2)) fun p => ?_]
  · rw [himage, Finset.prod_union hdisj, Finset.prod_image, Finset.prod_image]
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
  · refine congrArg R.weight ((c.labelAt_slotFace _ _ _).trans (c.label_eq _ _ _ _ ?_))
    refine slotSide_eq_iff.2 ?_
    dsimp only [f']
    rw [ringSide_ringSideAt]
    split_ifs with h₁
    exacts [⟨rfl, .inr h₁⟩, ⟨rfl, .inl rfl⟩]

/-- **The collar of a slot with one annulus frozen**: a sum over the colourings of both. -/
theorem norm_mul_systemSumWith_frozen (hq : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hw : ∀ j, R.weight j ≠ 0) {Y : Type} [TopologicalSpace Y]
    {tri : Fin 4 → C(stdSimplex ℝ (Fin 3), Y)} (h : IsRing tri) {d : Fin 4 → Fin 3 → G}
    (c₀ : Colouring tri d R) (e : Bool)
    (F : (slotPattern.Space → R.Label) → (slotPattern.Space → ℕ) → k) :
    c₀.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b c => Finset.range (R.rank a b c)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) (fun μ u =>
          (if (∀ m l, μ (slotFace false e m (sideMiddlePoint l)) = c₀.label m l) ∧
            ∀ m, u (slotFace false e m stdSimplex.barycenter) = c₀.state m then 1 else 0) * F μ u) =
      (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ 2 * ∑ c : Colouring slotTri (slotDegree ρ) R,
        if (∀ m l, c.label (e, m) l = c₀.label m l) ∧ ∀ m, c.state (e, m) = c₀.state m then
          (∏ i ∈ {0, 2, 3, 4, 5, 6}, R.weight (c.label (!e, (ringSideAt i).1) (ringSideAt i).2)) *
            collarKernel (slotPattern.collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn
              R.labelsOfDegree (fun a b c => Finset.range (R.rank a b c)) R.weight
              (PivotalCategoryB.categoryDim k (R.S 1)) F c.labelAt c.stateAt
        else 0 := by
  have hst : ∀ χ χ' : slotPattern.Space → R.Label,
      (∀ v ∈ (slotPattern.collarSystem id).edgeCentres, v ∈ {z | z.1.2 = 0} → χ v = χ' v) →
      ∀ v ∈ (slotPattern.collarSystem id).faceCentres, v ∈ {z | z.1.2 = 0} →
        stateSet (slotPattern.collarSystem id) (fun a b c => Finset.range (R.rank a b c)) χ v =
          stateSet (slotPattern.collarSystem id) (fun a b c => Finset.range (R.rank a b c)) χ' v :=
    fun χ χ' hχ v hv hv' => by
    obtain ⟨⟨e, m⟩, rfl⟩ := mem_faceCentres_slot.1 (Finset.mem_filter.2 ⟨hv, hv'⟩)
    have hs : ∀ l, χ (slotFace false e m (sideMiddlePoint l)) =
        χ' (slotFace false e m (sideMiddlePoint l)) := fun l => by
      have := Finset.mem_filter.1 (mem_edgeCentres_slot.2 ⟨((e, m), l), rfl⟩)
      exact hχ _ this.1 this.2
    simp only [stateSet_slotFace, hs]
  rw [systemSumWith_eq_collarKernel _ {z | z.1.2 = 0} ρ _ _ _ _ _ _ hst, card_vertexPoints_slot,
    norm_eq_of_isRing h]
  simp only [mul_assignSum]
  rw [Finset.mul_sum]
  refine Eq.trans (sum_colouring (tri := slotTri) (d := slotDegree ρ)
    (side := Colouring.side slotTri) (mid := fun p => slotTri p stdSimplex.barycenter)
    (fun _ => mem_edgeCentres_slot) (fun _ => mem_faceCentres_slot) (fun _ _ => Iff.rfl)
    Colouring.injective_slotTri_barycenter (fun _ => rfl)
    (fun χ p => stateSet_slotFace _ χ false p.1 p.2) _ _ _) (Finset.sum_congr rfl fun c _ => ?_)
  have hkernel := collarKernel_eq_mul (slotPattern.collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn
    R.labelsOfDegree (fun a b c => Finset.range (R.rank a b c)) R.weight
    (PivotalCategoryB.categoryDim k (R.S 1))
    (if (∀ m l, c.label (e, m) l = c₀.label m l) ∧ ∀ m, c.state (e, m) = c₀.state m then 1 else 0)
    (f := fun μ u => (if (∀ m l, μ (slotFace false e m (sideMiddlePoint l)) = c₀.label m l) ∧
      ∀ m, u (slotFace false e m stdSimplex.barycenter) = c₀.state m then 1 else 0) * F μ u)
    (f' := F) c.labelAt c.stateAt fun μ u _ hμ hu => by
      have h₁ : ∀ m l, μ (slotFace false e m (sideMiddlePoint l)) = c.label (e, m) l := fun m l =>
        (hμ _ rfl).trans (c.labelAt_slotFace e m l)
      have h₂ : ∀ m, u (slotFace false e m stdSimplex.barycenter) = c.state (e, m) := fun m =>
        (hu _ rfl).trans (c.stateAt_slotFace e m)
      simp only [h₁, h₂]
  refine (congrArg (fun x => _ * (_ * (_ * x))) hkernel).trans ?_
  refine (congrArg (fun x => _ * (_ * (x * _))) (prod_edgeCentres_slot ρ c e)).trans ?_
  split_ifs with hc
  · have hp : ∏ i, R.weight (c₀.label (ringSideAt i).1 (ringSideAt i).2) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun _ _ => hw _
    simp only [hc.1]
    field_simp
  · ring

end Slot

end FurtherTheorems.GraphHQFT

end
