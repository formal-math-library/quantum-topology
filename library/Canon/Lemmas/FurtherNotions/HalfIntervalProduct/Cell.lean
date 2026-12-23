import Canon.Lemmas.HigherFusion.GappedBoundary.HalfSpaceChart
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.Framing

/-!
# The half of a product with a line as a bordism with free boundary

The part `x_0 ≥ 0` of the product of a framed bordism `σ` with a line in the direction `k`, raised
over the height `c`, is the product of `σ` with a half-interval.  It is a bordism with free boundary
when `c` lies between the two intervals of the direction `k`, `σ` lies over no interval of a
direction before `k`, and there is one interval in the directions from `k` on.  Two such products,
for different heights and intervals of the direction `k`, are joined by a path.

## Main definitions

* `FurtherNotions.HalfInterval.IsHalfBox k I J c`: the conditions on the intervals and the height.
* `FurtherNotions.HalfInterval.IsClosedBefore k σ`: the conditions on `σ`.
* `FurtherNotions.HalfInterval.cell`: the product over intervals and heights that move.

## Main results

* `FurtherNotions.HalfInterval.cell_spatial`: it pulls back to products of this kind.
-/

open CategoryTheory Bundle
open scoped ContDiff

namespace FurtherNotions.HalfInterval

open HigherBord HigherFusion CobordismProgram.Fold

noncomputable section

variable {r n l l' : ℕ} {K : Fin n → ℕ} {K' : Fin (n + 1) → ℕ} {k : Fin (n + 1)}

/-- The intervals `J` are those of `I` in the directions other than `k`, and there are two intervals
in the direction `k`, with the height `c` between them. -/
structure IsHalfBox (k : Fin (n + 1)) (I : ∀ i, IntSimplex (K i) 0) (J : ∀ i, IntSimplex (K' i) 0)
    (c : ℝ) : Prop where
  len : ∀ i, K' (k.succAbove i) = K i
  len_self : K' k = 1
  ends : ∀ i (j : Fin (K' (k.succAbove i) + 1)) (j' : Fin (K i + 1)), (j : ℕ) = j' →
    (J (k.succAbove i)).a j (ExtSimplex.vertex 0) = (I i).a j' (ExtSimplex.vertex 0) ∧
      (J (k.succAbove i)).b j (ExtSimplex.vertex 0) = (I i).b j' (ExtSimplex.vertex 0)
  b_lt : (J k).b 0 (ExtSimplex.vertex 0) < c
  lt_a : c < (J k).a (Fin.last _) (ExtSimplex.vertex 0)

/-- The framed bordism `σ` lies over no interval of a direction before `k`, and the directions from
`k` on have one interval each. -/
structure IsClosedBefore (k : Fin (n + 1)) (σ : PBordSimplex r n n K l) : Prop where
  len : ∀ i : Fin n, k ≤ i.castSucc → K i = 0
  lt : ∀ x ∈ σ.M, ∀ i : Fin n, i.castSucc < k → ∀ j, (σ.I i).a j x.2.2 ≤ x.2.1 i →
    (σ.I i).b j x.2.2 < x.2.1 i

/-- A bordism with one interval in each of the directions from `k` on submerses onto them. -/
theorem isSubmersiveOnAt_tailProj (σ : PBordSimplex r n n K l)
    (hK : ∀ i : Fin n, k ≤ i.castSucc → K i = 0) {x : Total r n l} (hx : x ∈ σ.M) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (tailProj k r l)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  by_cases hk : (k : ℕ) < n
  · let i₀ : Fin n := ⟨k, hk⟩
    have h0 : Fin.last (K i₀) = 0 := Fin.ext (hK i₀ le_rfl)
    obtain ⟨ha, hb⟩ := σ.subset_box x hx i₀
    let q : ({j : Fin n // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ) →ₗ[ℝ]
        ({i : Fin n // k ≤ i.castSucc} → ℝ) × (Fin (l + 1) → ℝ) :=
      { toFun := fun w => (fun i => w.1 ⟨i.1, i.2⟩, w.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (σ.cut_submersive i₀ 0 x hx ha.le (h0 ▸ hb.le)).mono q
      (fun w hw => ⟨(fun j => w.1 ⟨j.1, j.2⟩, w.2), ⟨trivial, hw.2⟩, rfl⟩)
      fun w hw => ⟨trivial, hw.2⟩
  · have hlast : ∀ i : Fin n, ¬ k ≤ i.castSucc := fun i hi => hk ((Fin.le_def.1 hi).trans_lt i.isLt)
    have h := (σ.submersion x hx).mono
      (LinearMap.inr ℝ ({i : Fin n // k ≤ i.castSucc} → ℝ) (Fin (l + 1) → ℝ))
      (T' := Submodule.prod ⊤ (simplexDirection l))
      (fun w hw => ⟨w.2, hw.2, Prod.ext (funext fun i => absurd i.2 (hlast i.1)) rfl⟩)
      fun w hw => ⟨trivial, hw⟩
    rwa [show (LinearMap.inr ℝ ({i : Fin n // k ≤ i.castSucc} → ℝ) (Fin (l + 1) → ℝ)).comp
      (simplexProj r n l) = tailProj k r l from LinearMap.ext fun e =>
        Prod.ext (funext fun i => absurd i.2 (hlast i.1)) rfl] at h

/-- The height moving from `c` to `c'` with the time `w`. -/
def height (w : Fin (l + 1) → ℝ) (c c' : ℝ) (s : ExtSimplex l) : ℝ :=
  (1 - ExtSimplex.stepTime w s) * c + ExtSimplex.stepTime w s * c'

variable {I : ∀ i, IntSimplex (K i) 0} {J J' : ∀ i, IntSimplex (K' i) 0} {c c' : ℝ}

/-- The moving height lies between the two moving intervals of the direction `k`. -/
theorem height_mem (h : IsHalfBox k I J c) (h' : IsHalfBox k I J' c') (w : Fin (l + 1) → ℝ)
    (s : ExtSimplex l) : (BdryChart.moving J J' w k).b 0 s < height w c c' s ∧
      height w c c' s < (BdryChart.moving J J' w k).a (Fin.last _) s := by
  obtain ⟨h0, h1⟩ := BdryChart.stepTime_mem_Icc (w := w) s
  rw [BdryChart.moving_a, BdryChart.moving_b]
  simp only [BdryChart.intA, BdryChart.intB, height]
  have h₁ := h.b_lt
  have h₂ := h.lt_a
  have h₃ := h'.b_lt
  have h₄ := h'.lt_a
  generalize ExtSimplex.stepTime w s = τ at *
  constructor <;> rcases h0.eq_or_lt with rfl | h0 <;> nlinarith

/-- Moving intervals and heights of products with a half-interval are those of a product with a
line. -/
theorem isProductBox_moving (h : IsHalfBox k I J c) (h' : IsHalfBox k I J' c')
    (w : Fin (l + 1) → ℝ) :
    IsProductBox k (fun i => (I i).spatial fun _ => 0) (BdryChart.moving J J' w)
      (height w c c') where
  len := h.len
  ends i j j' hj s := by
    have hs : ExtSimplex.map (fun _ : Fin (l + 1) => (0 : Fin 1)) s = ExtSimplex.vertex 0 :=
      Subsingleton.elim _ _
    obtain ⟨ha, hb⟩ := h.ends i j j' hj
    obtain ⟨ha', hb'⟩ := h'.ends i j j' hj
    rw [BdryChart.moving_a, BdryChart.moving_b]
    simp only [BdryChart.intA, BdryChart.intB, IntSimplex.spatial, ha, ha', hb, hb', hs]
    constructor <;> ring
  smooth := ⟨fun v => (1 - BdryChart.ambientTime w v) * c + BdryChart.ambientTime w v * c',
    ((contDiff_const.sub (BdryChart.contDiff_ambientTime w)).mul contDiff_const).add
      ((BdryChart.contDiff_ambientTime w).mul contDiff_const), fun s => by
        simp only [BdryChart.ambientTime_val, height]⟩
  bounded := by
    let v : ExtSimplex 0 := ExtSimplex.vertex 0
    refine ⟨|(J k).a 0 v| + |(J' k).a 0 v| +
      (|(J k).b (Fin.last _) v| + |(J' k).b (Fin.last _) v|) + (|c| + |c'|), fun s t ha hb => ?_⟩
    obtain ⟨h0, h1⟩ := BdryChart.stepTime_mem_Icc (w := w) s
    rw [BdryChart.moving_a] at ha
    rw [BdryChart.moving_b] at hb
    have key : ∀ x y : ℝ, |(1 - ExtSimplex.stepTime w s) * x + ExtSimplex.stepTime w s * y| ≤
        |x| + |y| := fun x y => (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
      nlinarith [abs_nonneg x, abs_nonneg y])
    have h₁ := abs_le.1 (key ((J k).a 0 v) ((J' k).a 0 v))
    have h₂ := abs_le.1 (key ((J k).b (Fin.last _) v) ((J' k).b (Fin.last _) v))
    have h₃ := abs_le.1 (key c c')
    simp only [BdryChart.intA, BdryChart.intB] at ha hb
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [height] <;>
      linarith [abs_nonneg ((J k).a 0 v), abs_nonneg ((J' k).a 0 v),
        abs_nonneg ((J k).b (Fin.last _) v), abs_nonneg ((J' k).b (Fin.last _) v)]

variable {σ : StrSimplex (EuclideanSpace ℝ (Fin n))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K 0}

/-- The graph of the product with a line over moving intervals and heights. -/
def graph (hσ : IsClosedBefore k σ.toPBordSimplex) (h : IsHalfBox k σ.I J c)
    (h' : IsHalfBox k σ.I J' c') (w : Fin (l + 1) → ℝ) : Set (FrGraph n (n + 1) l) :=
  (framedProduct (σ.spatial fun _ => 0) (isProductBox_moving h h' w)
    fun _ hx => isSubmersiveOnAt_tailProj _ hσ.len hx).graphInf

/-- The conditions for a point of the graph: on its box coordinates, on its first coordinate, on its
vectors along the line, and on its part in the graph of `σ`. -/
theorem mem_graph (hσ : IsClosedBefore k σ.toPBordSimplex) (h : IsHalfBox k σ.I J c)
    (h' : IsHalfBox k σ.I J' c') (w : Fin (l + 1) → ℝ) (z : FrGraph n (n + 1) l) :
    z ∈ graph hσ h h' w ↔ z.1.1.2 ∈ boxFamily (BdryChart.moving J J' w) ∧
      z.1.1.1 0 = z.1.1.2.1 k - height w c c' z.1.1.2.2 ∧ z.1.2.1 0 = z.1.2.2 k ∧
        GraphInf.lastCoord z = z.1.2.2 k ∧
          GraphInf.map (fun _ => 0) (dropGraph k z) ∈ σ.graphInf := by
  refine (mem_graphInf_framedProduct (σ := σ.spatial fun _ => 0) (isProductBox_moving h h' w)
    _ z).trans ?_
  rw [StrSimplex.graphInf_spatial]
  rfl

/-- Over a point of the product there is the vector of the line. -/
theorem line_mem_graph (hσ : IsClosedBefore k σ.toPBordSimplex) (h : IsHalfBox k σ.I J c)
    (h' : IsHalfBox k σ.I J' c') (w : Fin (l + 1) → ℝ) {z : FrGraph n (n + 1) l}
    (hz : z ∈ graph hσ h h' w) :
    ((z.1.1, (Pi.single 0 1, Pi.single k 1)), ⟨PUnit.unit, EuclideanSpace.single (Fin.last n) 1⟩) ∈
      graph hσ h h' w := by
  rw [mem_graph] at hz ⊢
  obtain ⟨hb, hx, -, -, q, hq⟩ := hz
  refine ⟨hb, hx, by simp, by simp [GraphInf.lastCoord],
    ⟨⟨(q.1.1, 0), q.2.1, Submodule.zero_mem _⟩, ?_⟩⟩
  refine Prod.ext (Prod.ext (congrArg (fun y => y.1.1) hq :) (Prod.ext (funext fun i => ?_)
    (funext fun i => ?_))) (TotalSpace.ext rfl (heq_of_eq ?_))
  · show extendZero r 0 i = (Pi.single 0 1 : ℕ → ℝ) (i + 1)
    simp [extendZero]
  · show (0 : ℝ) = (Pi.single k 1 : Fin (n + 1) → ℝ) (k.succAbove i)
    simp
  · refine (σ.triv _).map_zero.trans ?_
    ext i
    simp [dropGraph, GraphInf.map]

/-- The product meets the hyperplane transversally, also inside the cuts, and is framed inward. -/
theorem isTransverse_graph (hσ : IsClosedBefore k σ.toPBordSimplex) (h : IsHalfBox k σ.I J c)
    (h' : IsHalfBox k σ.I J' c') (w : Fin (l + 1) → ℝ) :
    GraphInf.IsTransverse (BdryChart.moving J J' w) (graph hσ h h' w) ∧
      GraphInf.IsInwardFramed (graph hσ h h' w) := by
  refine ⟨⟨fun z hz _ => ⟨_, line_mem_graph hσ h h' w hz, rfl, by simp⟩,
    fun i j z hz h0 h₁ h₂ => ?_⟩, fun z hz _ => ?_⟩
  · obtain ⟨-, hx, -, -, q, hq⟩ := (mem_graph hσ h h' w z).1 hz
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove k i
    · obtain ⟨hm₁, hm₂⟩ := height_mem h h' w z.1.1.2.2
      have hj : j = 0 ∨ j = Fin.last _ := by
        have := h.len_self
        have := j.isLt
        rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
        · exact Or.inl (Fin.ext hj)
        · exact Or.inr (Fin.ext (by rw [Fin.val_last]; omega))
      rcases hj with rfl | rfl <;> exact absurd hx (by linarith)
    · by_cases hik : i.castSucc < k
      · have hq' : q.1.1.2 = (k.removeNth z.1.1.2.1, ExtSimplex.map (fun _ => 0) z.1.1.2.2) :=
          congrArg (fun y => y.1.1.2) hq
        obtain ⟨ha, hb⟩ := (isProductBox_moving h h' w).ends i j (j.cast (by rw [h.len])) rfl
          z.1.1.2.2
        have := hσ.lt _ q.2.1 i hik (j.cast (by rw [h.len]))
        rw [hq'] at this
        exact absurd (this (ha ▸ h₁)) (hb ▸ h₂).not_gt
      · refine ⟨_, line_mem_graph hσ h h' w hz, rfl, by simp, fun m hm => ?_⟩
        exact Pi.single_eq_of_ne (((Fin.lt_succAbove_iff_le_castSucc _ _).2
          (not_lt.1 hik)).trans_le hm).ne' 1
  · obtain ⟨-, -, hv, hl, -⟩ := (mem_graph hσ h h' w z).1 hz
    rw [hl, hv]

/-- The product with a half-interval over moving intervals and heights, a bordism with free
boundary. -/
def cell (hσ : IsClosedBefore k σ.toPBordSimplex) (h : IsHalfBox k σ.I J c)
    (h' : IsHalfBox k σ.I J' c') (w : Fin (l + 1) → ℝ) : StableFrBdryTuple n (n + 1) 1 K' l :=
  ⟨⟨(BdryChart.moving J J' w, fun _ => graph hσ h h' w ∩ GraphInf.halfSpace _ _ (n + 1) l),
    ⟨⟨(BdryChart.moving J J' w, fun _ => graph hσ h h' w),
      ⟨r + 1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩, rfl,
      fun _ => (isTransverse_graph hσ h h' w).1, fun _ => rfl⟩⟩,
    fun _ z hz h0 => (isTransverse_graph hσ h h' w).2 z hz.1 h0⟩

/-- Products pull back to products along maps of vertex sets. -/
theorem cell_spatial (hσ : IsClosedBefore k σ.toPBordSimplex) (h : IsHalfBox k σ.I J c)
    (h' : IsHalfBox k σ.I J' c') (w : Fin (l + 1) → ℝ) (f : Fin (l' + 1) → Fin (l + 1)) :
    (cell hσ h h' w).spatial f = cell hσ h h' (w ∘ f) := by
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_)
    (funext fun _ => Set.ext fun z => ?_)))
  · refine (IntSimplex.conv_spatial f w _ _).trans ?_
    exact congrArg₂ (IntSimplex.conv (w ∘ f)) (IntSimplex.spatial_comp f _ (J i)).symm
      (IntSimplex.spatial_comp f _ (J' i)).symm
  · have hs : GraphInf.map (fun _ => (0 : Fin (0 + 1))) (dropGraph k (GraphInf.map f z)) =
        GraphInf.map (fun _ => 0) (dropGraph k z) :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl
    have hτ : ExtSimplex.stepTime w (GraphInf.map f z).1.1.2.2 =
        ExtSimplex.stepTime (w ∘ f) z.1.1.2.2 := ExtSimplex.stepTime_map f w _
    refine and_congr ((mem_graph hσ h h' w (GraphInf.map f z)).trans
      (Iff.trans (and_congr ?_ (and_congr ?_ ?_)) (mem_graph hσ h h' (w ∘ f) z).symm)) Iff.rfl
    · rw [BdryChart.mem_boxFamily_moving, BdryChart.mem_boxFamily_moving, hτ]
      rfl
    · rw [height, height, hτ]
      rfl
    · rw [hs]
      rfl

end

end FurtherNotions.HalfInterval
