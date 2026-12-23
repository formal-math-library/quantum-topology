/-
Parallel frames of a flat connection over a ring of boxes.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame
import Canon.Lemmas.GaugeAnalysis.SharpBridge.Charts

/-!
# Matched parallel frames

Two parallel frames of a flat connection over boxes differ by a constant on the overlap, which is
convex.  Over a row of boxes, each meeting the next and all meeting an upper and a lower box in
common with it, constants can therefore be chosen so that the frames of the upper and of the
lower box agree with those of every box of the row.

## Main results

* `GaugeAnalysis.SharpBridge.change_const`: frames over boxes differ by constants.
* `GaugeAnalysis.SharpBridge.exists_matched`: the matched frames.
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas FarTopology.Excision

noncomputable section

namespace GaugeAnalysis.SharpBridge

attribute [local instance] fact_four

variable {S : Set ThreeSphere} {A : BifoldAtlas 3 (𝓡 3) ThreeSphere S} {J : Type}

/-- The charts `e` are the coordinates of space on the boxes. -/
structure IsBoxCharts (e : J → A.Index) (lo hi : J → Fin 3 → ℝ) : Prop where
  /-- The boxes are not empty. -/
  lt : ∀ j k, lo j k < hi j k
  /-- The charts have no axes. -/
  axes_eq : ∀ j, A.axes (e j) = ∅
  /-- The charts fill space. -/
  domain_eq : ∀ j, A.domain (e j) = univ
  /-- The charts are the coordinates on the boxes. -/
  chart_eq : ∀ j x, A.chart (e j) x = toSphere (boxMap (lo j) (hi j) x)

variable {e : J → A.Index} {lo hi : J → Fin 3 → ℝ}

/-- Every point of a chart on a box is regular. -/
theorem IsBoxCharts.isRegularPoint (h : IsBoxCharts e lo hi) (j : J) (x : E3) :
    A.IsRegularPoint (e j) x :=
  ⟨h.domain_eq j ▸ mem_univ x, h.axes_eq j ▸ isFree_empty x⟩

/-- The point of the chart over a point of the box. -/
theorem IsBoxCharts.chart_inv (h : IsBoxCharts e lo hi) {j : J} {p : E3}
    (hp : p ∈ box (lo j) (hi j)) :
    A.chart (e j) (boxInv (lo j) (hi j) p) = toSphere p := by
  rw [h.chart_eq, boxMap_boxInv (h.lt j) hp]

variable (P : BifoldBundle A)

/-- The change from the frame `τ j` to the frame `τ k` at the point `p` of both boxes. -/
def change (e : J → A.Index) (lo hi : J → Fin 3 → ℝ) (τ : J → E3 → End3) (j k : J) (p : E3) :
    End3 :=
  star (τ k (boxInv (lo k) (hi k) p)) *
    P.transition (e j) (e k) (boxInv (lo j) (hi j) p) (boxInv (lo k) (hi k) p) *
      τ j (boxInv (lo j) (hi j) p)

/-- A rotation is unitary. -/
theorem mem_unitary_of_isRotation {T : End3} (h : IsRotation T) : T ∈ unitary End3 := by
  obtain ⟨q, hq⟩ := ParallelFrame.exists_lifts h
  exact Unitary.mem_iff.2 ⟨h.1, (ParallelFrame.lifts_star hq).2⟩

variable {P} {τ : J → E3 → End3}

/-- The changes are unitary. -/
theorem change_mem_unitary (h : IsBoxCharts e lo hi) (hτ : ∀ j x, τ j x ∈ unitary End3) {j k : J}
    {p : E3} (hj : p ∈ box (lo j) (hi j)) (hk : p ∈ box (lo k) (hi k)) :
    change P e lo hi τ j k p ∈ unitary End3 :=
  mul_mem (mul_mem (Unitary.star_mem (hτ _ _)) (mem_unitary_of_isRotation
    (P.isRotation _ _ _ _ (h.isRegularPoint _ _) (h.isRegularPoint _ _)
      ((h.chart_inv hj).trans (h.chart_inv hk).symm)))) (hτ _ _)

/-- The changes compose. -/
theorem change_comp (h : IsBoxCharts e lo hi) (hτ : ∀ j x, τ j x ∈ unitary End3) {j k l : J}
    {p : E3} (hj : p ∈ box (lo j) (hi j)) (hk : p ∈ box (lo k) (hi k))
    (hl : p ∈ box (lo l) (hi l)) :
    change P e lo hi τ k l p * change P e lo hi τ j k p = change P e lo hi τ j l p := by
  have hu := (Unitary.mem_iff.1 (hτ k (boxInv (lo k) (hi k) p))).2
  rw [change, change, change, ← P.transition_comp (e j) (e k) (e l) _ _ _ (h.isRegularPoint _ _)
    (h.isRegularPoint _ _) (h.isRegularPoint _ _) ((h.chart_inv hj).trans (h.chart_inv hk).symm)
    ((h.chart_inv hk).trans (h.chart_inv hl).symm)]
  simp only [mul_assoc]
  rw [← mul_assoc (τ k _) (star (τ k _)), hu, one_mul]

/-- A frame does not change against itself. -/
theorem change_self (h : IsBoxCharts e lo hi) (hτ : ∀ j x, τ j x ∈ unitary End3) (j : J) (p : E3) :
    change P e lo hi τ j j p = 1 := by
  rw [change, P.transition_self _ _ (h.isRegularPoint _ _), mul_one,
    (Unitary.mem_iff.1 (hτ _ _)).1]

/-- Parallel frames differ by constants on the overlap of two boxes. -/
theorem change_const (h : IsBoxCharts e lo hi) {B : FrameOneForm A} (hB : P.IsConnection B)
    (hdiff : ∀ j, Differentiable ℝ (τ j))
    (hpar : ∀ j x μ, pderiv μ (τ j) x = -(B (e j) x μ * τ j x)) {j k : J} {p q : E3}
    (hp : p ∈ box (lo j) (hi j) ∩ box (lo k) (hi k))
    (hq : q ∈ box (lo j) (hi j) ∩ box (lo k) (hi k)) :
    change P e lo hi τ j k p = change P e lo hi τ j k q := by
  set I₀ := box (lo j) (hi j) ∩ box (lo k) (hi k)
  set g := boxMap (lo j) (hi j)
  set g' := boxInv (lo k) (hi k)
  set f := boxInv (lo j) (hi j)
  have hfV : ∀ a ∈ I₀, f a ∈ g ⁻¹' I₀ := fun a ha => by
    show g (f a) ∈ I₀
    rwa [show g (f a) = a from boxMap_boxInv (h.lt j) ha.1]
  have hV : IsPreconnected (g ⁻¹' I₀) := by
    have eV : g ⁻¹' I₀ = f '' I₀ := by
      refine Subset.antisymm (fun x hx => ⟨g x, hx, boxInv_boxMap (h.lt j) x⟩) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact hfV a ha
    rw [eV]
    exact ((convex_box _ _).inter (convex_box _ _)).isPreconnected.image _
      ((contDiffOn_boxInv (h.lt j)).continuousOn.mono inter_subset_left)
  have hl : A.IsLift (e j) (e k) (g ⁻¹' I₀) (fun x => g' (g x)) := by
    refine ⟨((isOpen_box _ _).inter (isOpen_box _ _)).preimage (contDiff_boxMap _ _).continuous,
      h.domain_eq j ▸ subset_univ _, fun _ _ => h.domain_eq k ▸ mem_univ _,
      (contDiffOn_boxInv (h.lt k)).comp (contDiff_boxMap _ _).contDiffOn fun x hx => hx.2,
      fun x hx => ?_⟩
    rw [h.chart_inv hx.2, h.chart_eq]
  have key := ParallelFrame.change_eq (P := P) hB
    (fun x => h.axes_eq j ▸ isFree_empty x) (hdiff j) (hdiff k) (hpar j) (hpar k) hl hV
    (hfV p hp) (hfV q hq)
  have hgp : g (f p) = p := boxMap_boxInv (h.lt j) hp.1
  have hgq : g (f q) = q := boxMap_boxInv (h.lt j) hq.1
  simp only [hgp, hgq] at key
  exact key

/-- The partial derivatives of a product with a constant on the right. -/
theorem pderiv_mul_const {f : E3 → End3} (hf : Differentiable ℝ f) (d : End3) (μ : Fin 3)
    (x : E3) : pderiv μ (fun y => f y * d) x = pderiv μ f x * d := by
  rw [pderiv, pderiv, ((hf x).hasFDerivAt.mul_const' d).fderiv]
  rfl

/-- **Matched frames.**  Over an upper box, a lower box and a row of boxes of which consecutive
ones have a point in common with the upper and with the lower box, a flat connection has parallel
frames such that those of the upper and of the lower box agree with those of the row. -/
theorem exists_matched {n : ℕ} {e : Bool ⊕ Fin (n + 1) → A.Index}
    {lo hi : Bool ⊕ Fin (n + 1) → Fin 3 → ℝ} (h : IsBoxCharts e lo hi)
    (hmeet : ∀ b (m : Fin n), ∃ p, p ∈ box (lo (Sum.inl b)) (hi (Sum.inl b)) ∧
      p ∈ box (lo (Sum.inr m.castSucc)) (hi (Sum.inr m.castSucc)) ∧
        p ∈ box (lo (Sum.inr m.succ)) (hi (Sum.inr m.succ)))
    (hmeet' : ∀ b m, ∃ p, p ∈ box (lo (Sum.inl b)) (hi (Sum.inl b)) ∧
      p ∈ box (lo (Sum.inr m)) (hi (Sum.inr m)))
    {B : FrameOneForm A} (hB : P.IsConnection B)
    (hflat : ∀ j x μ ν, curvature B (e j) x μ ν = 0) :
    ∃ σ : Bool ⊕ Fin (n + 1) → E3 → End3, (∀ j, Differentiable ℝ (σ j)) ∧
      (∀ j x, σ j x ∈ unitary End3) ∧
      (∀ j x μ, pderiv μ (σ j) x = -(B (e j) x μ * σ j x)) ∧
      ∀ b m, ∀ p ∈ box (lo (Sum.inl b)) (hi (Sum.inl b)) ∩ box (lo (Sum.inr m)) (hi (Sum.inr m)),
        P.transition (e (Sum.inl b)) (e (Sum.inr m))
            (boxInv (lo (Sum.inl b)) (hi (Sum.inl b)) p)
            (boxInv (lo (Sum.inr m)) (hi (Sum.inr m)) p) *
          σ (Sum.inl b) (boxInv (lo (Sum.inl b)) (hi (Sum.inl b)) p) =
            σ (Sum.inr m) (boxInv (lo (Sum.inr m)) (hi (Sum.inr m)) p) := by
  choose u τ _ hdiff hlift hpar using fun j =>
    ParallelFrame.exists_frame hB (h.domain_eq j) (hflat j)
  have hτ : ∀ j x, τ j x ∈ unitary End3 := fun j x => Unitary.mem_iff.2
    ⟨ParallelFrame.star_mul_self_of_lifts (hlift j x),
      (ParallelFrame.lifts_star (hlift j x)).2⟩
  choose a hap ham using hmeet' true
  choose d hdp hdm using hmeet' false
  set c : Fin (n + 1) → End3 := fun m => change P e lo hi τ (Sum.inr m) (Sum.inl true) (a m)
  set c₁ : End3 := c 0 * change P e lo hi τ (Sum.inl false) (Sum.inr 0) (d 0)
  -- the constants of the upper box
  have hcu : ∀ m, c m ∈ unitary End3 := fun m => change_mem_unitary h hτ (ham m) (hap m)
  have htop : ∀ m, ∀ p ∈ box (lo (Sum.inl true)) (hi (Sum.inl true)) ∩
      box (lo (Sum.inr m)) (hi (Sum.inr m)),
        c m * change P e lo hi τ (Sum.inl true) (Sum.inr m) p = 1 := by
    intro m p hp
    show change P e lo hi τ (Sum.inr m) (Sum.inl true) (a m) *
      change P e lo hi τ (Sum.inl true) (Sum.inr m) p = 1
    rw [change_const h hB hdiff hpar (j := Sum.inl true) hp ⟨hap m, ham m⟩,
      change_comp h hτ (hap m) (ham m) (hap m), change_self h hτ]
  -- consecutive boxes of the row agree, and so does the lower box
  have hrow : ∀ (m : Fin n) (p : E3), p ∈ box (lo (Sum.inr m.castSucc)) (hi (Sum.inr m.castSucc)) →
      p ∈ box (lo (Sum.inr m.succ)) (hi (Sum.inr m.succ)) →
        c m.succ * change P e lo hi τ (Sum.inr m.castSucc) (Sum.inr m.succ) p = c m.castSucc := by
    intro m p hp hp'
    obtain ⟨q, hq0, hq, hq'⟩ := hmeet true m
    show change P e lo hi τ _ _ _ * _ = change P e lo hi τ _ _ _
    rw [change_const h hB hdiff hpar ⟨ham m.succ, hap m.succ⟩ ⟨hq', hq0⟩,
      change_const h hB hdiff hpar (k := Sum.inr m.succ) ⟨hp, hp'⟩ ⟨hq, hq'⟩,
      change_comp h hτ hq hq' hq0,
      change_const h hB hdiff hpar ⟨ham m.castSucc, hap m.castSucc⟩ ⟨hq, hq0⟩]
  have hbot : ∀ m, ∀ p ∈ box (lo (Sum.inl false)) (hi (Sum.inl false)) ∩
      box (lo (Sum.inr m)) (hi (Sum.inr m)),
        c m * change P e lo hi τ (Sum.inl false) (Sum.inr m) p = c₁ := by
    intro m
    induction m using Fin.induction with
    | zero =>
      intro p hp
      show c 0 * _ = c 0 * _
      rw [change_const h hB hdiff hpar hp ⟨hdp 0, hdm 0⟩]
    | succ m ih =>
      intro p hp
      obtain ⟨q, hq0, hq, hq'⟩ := hmeet false m
      rw [change_const h hB hdiff hpar hp ⟨hq0, hq'⟩, ← change_comp h hτ hq0 hq hq', ← mul_assoc,
        hrow m q hq hq', ih q ⟨hq0, hq⟩]
  have hc₁ : c₁ ∈ unitary End3 :=
    mul_mem (hcu 0) (change_mem_unitary h hτ (hdp 0) (hdm 0))
  let d' : Bool ⊕ Fin (n + 1) → End3 :=
    Sum.elim (fun b => if b then 1 else star c₁) fun m => star (c m)
  have hd' : ∀ j, d' j ∈ unitary End3 := fun j => by
    rcases j with b | m
    · cases b
      · exact Unitary.star_mem hc₁
      · exact one_mem _
    · exact Unitary.star_mem (hcu m)
  refine ⟨fun j x => τ j x * d' j, fun j => (hdiff j).mul_const (d' j),
    fun j x => mul_mem (hτ j x) (hd' j), fun j x μ => ?_, fun b m p hp => ?_⟩
  · rw [pderiv_mul_const (hdiff j), hpar]
    exact (neg_mul (B (e j) x μ * τ j x) (d' j)).trans (congrArg Neg.neg (mul_assoc _ _ _))
  have hTτ : P.transition (e (Sum.inl b)) (e (Sum.inr m))
        (boxInv (lo (Sum.inl b)) (hi (Sum.inl b)) p)
        (boxInv (lo (Sum.inr m)) (hi (Sum.inr m)) p) *
      τ (Sum.inl b) (boxInv (lo (Sum.inl b)) (hi (Sum.inl b)) p) =
      τ (Sum.inr m) (boxInv (lo (Sum.inr m)) (hi (Sum.inr m)) p) *
        change P e lo hi τ (Sum.inl b) (Sum.inr m) p := by
    simp only [SharpBridge.change, mul_assoc]
    rw [← mul_assoc (τ (Sum.inr m) _) (star _), (Unitary.mem_iff.1 (hτ _ _)).2, one_mul]
  have hG : change P e lo hi τ (Sum.inl b) (Sum.inr m) p * d' (Sum.inl b) = star (c m) := by
    cases b
    · have e := congrArg (star (c m) * ·) (hbot m p hp)
      simp only [← mul_assoc, (Unitary.mem_iff.1 (hcu m)).1, one_mul] at e
      show _ * star c₁ = _
      rw [e, mul_assoc, (Unitary.mem_iff.1 hc₁).2, mul_one]
    · have e := congrArg (star (c m) * ·) (htop m p hp)
      simp only [← mul_assoc, (Unitary.mem_iff.1 (hcu m)).1, one_mul, mul_one] at e
      show _ * 1 = _
      rw [mul_one, e]
  show _ * (_ * _) = _ * star (c m)
  rw [← mul_assoc, hTτ, mul_assoc, hG]

end GaugeAnalysis.SharpBridge

end
