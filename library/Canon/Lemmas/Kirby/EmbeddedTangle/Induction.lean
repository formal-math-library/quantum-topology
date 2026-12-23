/-
Kirby tangles in the cube are put together from simple ones.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.IsotopicDrawn
import Canon.Lemmas.Kirby.EmbeddedTangle.Stack
import Canon.Lemmas.Kirby.EmbeddedTangle.StackLaws

/-!
# An induction over Kirby tangles in the cube

Up to isotopy, every Kirby tangle in the cube is a stack of Kirby tangles without dotted unknots and
of vertical strands with a flat round disk.

## Main results

* `Kirby.CubeTangle.induction`.
-/

open Function Metric Set TangleB Manifold StatementNotions
open RibbonGraphB (discCoords)
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {a c m : ℕ} {X Y Z : Finset ℝ} {L : KirbyTangle a c m}

/-- The Kirby tangle `K` in the cube is `L` after a rescaling of the heights. -/
def IsSqueezed (L : KirbyTangle a c m) (K : CubeTangle X Y) : Prop :=
  K.undotted = (fun q => (q.1, q.2.1, q.2.2 / L.height)) '' L.carrier ∧
    K.disks = ((fun q => (q.1, q.2.1, q.2.2 / L.height)) '' ·) ''
      range fun i => L.disk i '' closedBall 0 1

theorem IsSqueezed.mem_undotted_iff {K : CubeTangle X Y} (h : IsSqueezed L K) {x y z : ℝ} :
    (x, y, z) ∈ K.undotted ↔ (x, y, L.height * z) ∈ L.carrier := by
  have p := L.height_pos.ne'
  rw [h.1]
  refine ⟨?_, fun h => ⟨_, h, by simp [p]⟩⟩
  rintro ⟨⟨x', y', z'⟩, hq, e⟩
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rwa [mul_div_cancel₀ _ p]

theorem isSqueezed_reparam {K : CubeTangle X Y} {S : FramedTangleB a c}
    (h : L.toFramedTangleB.IsReparam S) : IsSqueezed (L.reparam h) K ↔ IsSqueezed L K := by
  have e₁ : (L.reparam h).height = L.height := h.toTangleB.height_eq.symm
  have e₂ : (L.reparam h).carrier = L.carrier := h.toTangleB.carrier_eq.symm
  rw [IsSqueezed, IsSqueezed, e₁, e₂]
  rfl

/-- A Kirby tangle in a box of width `1` is rescaled to the cube. -/
theorem exists_isSqueezed (hw : L.width = 1) (hv : L.toTangleB.HasVerticalEnds) :
    ∃ (X Y : Finset ℝ) (K : CubeTangle X Y), IsSqueezed L K := by
  have hg := FramedTangleB.isIncrDiffeo_const_mul (div_pos one_pos L.height_pos)
  refine ⟨_, _, ⟨L.rescale isIncrDiffeo_id hg rfl (mul_zero _), hw,
    div_mul_cancel₀ _ L.height_pos.ne', rfl, rfl, hv.rescale isIncrDiffeo_id hg rfl (mul_zero _)⟩,
    (L.toTangleB.image_carrier_rescale isIncrDiffeo_id hg rfl (mul_zero _)).trans ?_,
    (L.range_image_disk_rescale isIncrDiffeo_id hg rfl (mul_zero _)).trans ?_⟩ <;>
    simp only [one_div_mul_eq_div]

/-- The ends of a Kirby tangle that is cut at the height `s`. -/
theorem ends_eq_of_cut {X₁ Y₁ X₂ Y₂ : Finset ℝ} {K : CubeTangle X Y} {K₁ : CubeTangle X₁ Y₁}
    {K₂ : CubeTangle X₂ Y₂} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hu : K.undotted = (fun q => (q.1, q.2.1, s * q.2.2)) '' K₁.undotted ∪
      (fun q => (q.1, q.2.1, 1 - (1 - s) * (1 - q.2.2))) '' K₂.undotted) : X = X₁ ∧ Y = Y₂ := by
  constructor <;> ext x
  · rw [K.mem_source_iff, K₁.mem_source_iff, hu]
    constructor
    · rintro (⟨⟨x', y', z'⟩, hq, e⟩ | ⟨⟨x', y', z'⟩, hq, e⟩)
      · obtain ⟨rfl, rfl, h⟩ : x' = x ∧ y' = 0 ∧ s * z' = 0 := by simpa using e
        rwa [(mul_eq_zero.1 h).resolve_left hs.1.ne'] at hq
      · have h : 1 - (1 - s) * (1 - z') = 0 := congrArg (fun q => q.2.2) e
        nlinarith [(mem_Icc_of_mem_undotted hq).1, hs.1, hs.2]
    · exact fun h => Or.inl ⟨_, h, by simp⟩
  · rw [K.mem_target_iff, K₂.mem_target_iff, hu]
    constructor
    · rintro (⟨⟨x', y', z'⟩, hq, e⟩ | ⟨⟨x', y', z'⟩, hq, e⟩)
      · have h : s * z' = 1 := congrArg (fun q => q.2.2) e
        nlinarith [(mem_Icc_of_mem_undotted hq).2, hs.1, hs.2]
      · obtain ⟨rfl, rfl, h⟩ : x' = x ∧ y' = 0 ∧ (1 - s) * (1 - z') = 0 := by simpa using e
        rwa [← sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 hs.2).ne')] at hq
    · exact fun h => Or.inr ⟨_, h, by simp⟩

/-- **The parts of a rescaled product** form a stack. -/
theorem IsSqueezed.exists_isStack {a₁ c₁ m₁ a₂ c₂ m₂ : ℕ} {L₁ : KirbyTangle a₁ c₁ m₁}
    {L₂ : KirbyTangle a₂ c₂ m₂} {S : FramedTangleB a c}
    (hP : L₂.toFramedTangleB.IsProduct L₁.toFramedTangleB S)
    (h₁ : ∃ (X Y : Finset ℝ) (K : CubeTangle X Y), IsSqueezed L₁ K)
    (h₂ : ∃ (X Y : Finset ℝ) (K : CubeTangle X Y), IsSqueezed L₂ K) {K : CubeTangle X Z}
    (h : IsSqueezed (KirbyTangle.stack hP) K) :
    ∃ (Y : Finset ℝ) (K₁ : CubeTangle X Y) (K₂ : CubeTangle Y Z) (K₀ : CubeTangle X Z),
      IsSqueezed L₁ K₁ ∧ IsSqueezed L₂ K₂ ∧ K₁.IsStack K₂ K₀ ∧ K₀.IsIsotopic K := by
  obtain ⟨X₁, Y₁, K₁, h₁⟩ := h₁
  obtain ⟨X₂, Y₂, K₂, h₂⟩ := h₂
  have p₁ := L₁.height_pos
  have p₂ := L₂.height_pos
  have hh : (KirbyTangle.stack hP).height = L₂.height + L₁.height := hP.1.2.2.1
  have hc : (KirbyTangle.stack hP).carrier = _ := hP.1.carrier_eq
  have hs : L₁.height / (L₂.height + L₁.height) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  -- the two parts of the cube
  have e₁ : ∀ z, L₁.height / (L₂.height + L₁.height) * (z / L₁.height) =
      z / (L₂.height + L₁.height) := fun z => by
    field_simp
  have e₂ : ∀ z, 1 - (1 - L₁.height / (L₂.height + L₁.height)) * (1 - z / L₂.height) =
      (z + L₁.height) / (L₂.height + L₁.height) := fun z => by
    field_simp
    ring
  have hu : K.undotted =
      (fun q => (q.1, q.2.1, L₁.height / (L₂.height + L₁.height) * q.2.2)) '' K₁.undotted ∪
        (fun q => (q.1, q.2.1, 1 - (1 - L₁.height / (L₂.height + L₁.height)) * (1 - q.2.2))) ''
          K₂.undotted := by
    rw [h.1, h₁.1, h₂.1, hc, hh, image_union, image_image, image_image, image_image]
    simp [e₁, e₂]
  obtain ⟨rfl, rfl⟩ := ends_eq_of_cut hs hu
  obtain rfl : Y₁ = X₂ := by
    ext x
    rw [K₁.mem_target_iff, K₂.mem_source_iff, h₁.mem_undotted_iff, h₂.mem_undotted_iff, mul_one,
      mul_zero, ← image_fst_orientedCarrier, ← image_fst_orientedCarrier]
    constructor <;> rintro ⟨⟨_, v⟩, hv, rfl⟩
    exacts [⟨_, (hP.1.2.2.2.1 x v).2 hv, rfl⟩, ⟨_, (hP.1.2.2.2.1 x v).1 hv, rfl⟩]
  obtain ⟨K₀, h₀⟩ := K₁.exists_isStack K₂
  refine ⟨Y₁, K₁, K₂, K₀, h₁, h₂, h₀, h₀.isIsotopic_of_cut hs hu ?_⟩
  rw [h.2, h₁.2, h₂.2, KirbyTangle.range_image_disk_stack, hh]
  simp only [image_union, image_image, e₁, e₂]
  simp

theorem image_discCoords_closedBall (x z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (fun u => discCoords (z, u)) '' closedBall (x : ℂ) r = flatDisk x r z := by
  have key : ∀ u : ℂ, u ∈ closedBall (x : ℂ) r ↔ (u.re - x) ^ 2 + u.im ^ 2 ≤ r ^ 2 := fun u => by
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp [sq]
  ext ⟨u, v, w⟩
  constructor
  · rintro ⟨c, hc, e⟩
    simp only [RibbonGraphB.discCoords_apply, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨(key c).1 hc, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨u, v⟩, (key _).2 h, RibbonGraphB.discCoords_apply _⟩

/-- **A flat disk in a row of vertical strands** is a Kirby tangle, and so it is after a rescaling
of the heights. -/
theorem exists_forall_isSqueezed {T : FramedTangleB a 0}
    (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) (hb : T.IsBlackboard) {x r : ℝ}
    (hr : r ∈ Ioo 0 1) (hx : r < x ∧ x + r < T.width) (hTx : ∀ p ∈ T.carrier, |p.1 - x| ≠ r) :
    ∃ L : KirbyTangle a 0 1, L.toFramedTangleB = T ∧
      (range fun i => L.disk i '' closedBall 0 1) =
        {(fun u => discCoords (T.height / 2, u)) '' closedBall (x : ℂ) r} ∧
      ∀ {X Y : Finset ℝ} {K : CubeTangle X Y}, IsSqueezed L K → Y = X ∧
        K.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} ∧
          K.disks = {flatDisk x r (1 / 2)} ∧ ∀ e ∈ X, |e - x| ≠ r := by
  have hh := T.height_pos
  obtain ⟨L₀, -, -, hL₀⟩ := exists_orientedCarrier_eq_strandRays hT
  have hc : ∀ {p : ℝ × ℝ × ℝ}, p ∈ T.carrier ↔
      (∃ q ∈ L₀, p.1 = q.1) ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 T.height := fun {p} => by
    rw [← mem_image_fst_strandRays, ← hL₀, image_fst_orientedCarrier]
  have hL : ∀ p ∈ L₀, |p.1 - x| ≠ r := fun p hp =>
    hTx (p.1, 0, 0) (hc.2 ⟨⟨p, hp, rfl⟩, rfl, le_rfl, hh.le⟩)
  have hφ : ∀ t, deriv (fun t => x + r * t) t = r := by simp
  let L : KirbyTangle a 0 1 := .ofDisks T _ hb (areSpanningDisks_tiltedDisk
    (φ := fun t => x + r * t) (b := r) (c := T.height / 2) (k := 0) hL₀
    (contDiff_const.add (contDiff_const.mul contDiff_id)) (fun t _ => by rw [hφ]; exact hr.1)
    (by linarith [hx.1]) (by linarith [hx.2]) (fun p hp => ⟨fun h => hL p hp ?_,
      fun h => hL p hp ?_⟩) hr le_rfl (by positivity) (by linarith))
  · have hd : (range fun i => L.disk i '' closedBall 0 1) =
        {(fun u => discCoords (T.height / 2, u)) '' closedBall (x : ℂ) r} := by
      rw [range_unique, ← affinity_unitClosedBall hr.1.le, ← image_vadd, ← image_smul, image_image,
        image_image]
      simp [RibbonGraphB.discCoords_apply, L, KirbyTangle.ofDisks, tiltedDisk]
    refine ⟨L, rfl, hd, fun {X Y K} hK => ?_⟩
    have hu : ∀ {p : ℝ × ℝ × ℝ}, p ∈ K.undotted ↔
        (∃ q ∈ L₀, p.1 = q.1) ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1 := fun {p} => by
      have h : T.height * p.2.2 ∈ Icc 0 T.height ↔ p.2.2 ∈ Icc 0 1 := by
        rw [mem_Icc, mem_Icc, mul_nonneg_iff_of_pos_left hh, mul_le_iff_le_one_right hh]
      exact hK.mem_undotted_iff.trans (hc.trans
        (and_congr_right fun _ => and_congr_right fun _ => h))
    have hX : ∀ e, e ∈ X ↔ ∃ q ∈ L₀, e = q.1 := fun e => by
      rw [K.mem_source_iff, hu]
      simp
    have hY : ∀ e, e ∈ Y ↔ ∃ q ∈ L₀, e = q.1 := fun e => by
      rw [K.mem_target_iff, hu]
      simp
    refine ⟨Finset.ext fun e => by rw [hX, hY], Set.ext fun p => by rw [hu, ← hX]; rfl, ?_,
      fun e he => ?_⟩
    · rw [hK.2, hd, image_discCoords_closedBall _ _ hr.1.le, image_singleton]
      have hz : T.height / 2 / T.height = 1 / 2 := by field_simp
      refine congrArg _ (Subset.antisymm ?_ fun p hp => ⟨(p.1, p.2.1, T.height / 2),
        ⟨hp.1, rfl⟩, Prod.ext rfl (Prod.ext rfl (hz.trans hp.2.symm))⟩)
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hp.1, (congrArg (· / T.height) hp.2).trans hz⟩
    · obtain ⟨q, hq, rfl⟩ := (hX e).1 he
      exact hL q hq
  · simp [h, abs_of_pos hr.1]
  · simp [h, abs_of_pos hr.1]

/-- **An induction over the Kirby tangles in the cube.**  A property that does not change under
isotopies and that passes to stacks holds for all Kirby tangles in the cube if it holds for those
without dotted unknots and for vertical strands with a flat round disk. -/
theorem induction {P : ∀ {X Y : Finset ℝ}, CubeTangle X Y → Prop}
    (isotopic : ∀ {X Y : Finset ℝ} {K K' : CubeTangle X Y}, K.IsIsotopic K' → (P K ↔ P K'))
    (plain : ∀ {X Y : Finset ℝ} {K : CubeTangle X Y}, K.disks = ∅ → P K)
    (row : ∀ {X : Finset ℝ} {K : CubeTangle X X} {x r z : ℝ}, K.IsRow x r z →
      (∀ e ∈ X, |e - x| ≠ r) → P K)
    (stack : ∀ {X Y Z : Finset ℝ} {K₁ : CubeTangle X Y} {K₂ : CubeTangle Y Z} {K : CubeTangle X Z},
      P K₁ → P K₂ → K₁.IsStack K₂ K → P K) (K : CubeTangle X Y) : P K := by
  let Q {a c : ℕ} (T : FramedTangleB a c) (𝒟 : Set (Set (ℝ × ℝ × ℝ))) : Prop :=
    T.width = 1 → ∃ (b d m : ℕ) (L : KirbyTangle b d m), L.toTangleB.HasVerticalEnds ∧
      IsMoved T 𝒟 L.toFramedTangleB (range fun i => L.disk i '' closedBall 0 1) ∧
        ∀ {X Y : Finset ℝ} {K : CubeTangle X Y}, IsSqueezed L K → P K
  have hQ : IsInductive Q := by
    refine ⟨fun {a c T} hv hb hw => ?_, fun {a T} hT hb x r hr hx hTx hw => ?_,
      fun {a₁ c₁ a₂ c₂ a c T₁ T₂ T 𝒟₁ 𝒟₂} h₁ h₂ h hw => ?_⟩
    · obtain ⟨-, -, -, b, d, m, L, -, hL, hm⟩ := isDrawable_of_hasVerticalEnds hv hb
      refine ⟨b, d, m, L, hL, hm, fun {X Y K} hK => plain ?_⟩
      obtain ⟨-, -, Θ, -, -, -, hd⟩ := hm
      rw [hK.2, ← hd, image_empty, image_empty]
    · obtain ⟨L, rfl, hd, h⟩ := exists_forall_isSqueezed hT hb hr hx hTx
      refine ⟨a, 0, 1, L, fun i => ⟨1, one_pos, fun t ht => ?_⟩, ?_, fun {X Y K} hK => ?_⟩
      · exact (hT _ (Or.inl ⟨i, t, by simpa using ht, rfl⟩)).2
      · rw [hd]
        exact .refl _ _
      · obtain ⟨rfl, h1, h2, h3⟩ := h hK
        exact row ⟨h1, h2⟩ h3
    · have hw₁ := h.1.2.1.symm.trans hw
      have hw₂ := h.1.1.trans hw₁
      obtain ⟨b₁, d₁, m₁, L₁, hL₁, hm₁, hP₁⟩ := h₁ hw₁
      obtain ⟨b₂, d₂, m₂, L₂, hL₂, hm₂, hP₂⟩ := h₂ hw₂
      obtain ⟨S₁, S₂, hS₁, hS₂, b, d, S, hP, hv, hm⟩ := exists_isMoved_stack hL₁ hL₂ hm₁ hm₂ h
      refine ⟨b, d, _, KirbyTangle.stack hP, hv, hm, fun {X Y K} hK => ?_⟩
      obtain ⟨Z, K₁, K₂, K₀, h₁, h₂, h₀, hi⟩ := hK.exists_isStack hP
        (by simpa only [isSqueezed_reparam] using exists_isSqueezed (hm₁.1.trans hw₁) hL₁)
        (by simpa only [isSqueezed_reparam] using exists_isSqueezed (hm₂.1.trans hw₂) hL₂)
      exact (isotopic hi).1 (stack (hP₁ ((isSqueezed_reparam hS₁).1 h₁))
        (hP₂ ((isSqueezed_reparam hS₂).1 h₂)) h₀)
  obtain ⟨a, c, T, 𝒟, hm, h⟩ := K.exists_isMoved_of_isInductive hQ
  obtain ⟨b, d, m, L, hL, hmL, hPL⟩ := h (hm.1.trans K.width_eq)
  obtain ⟨h₁, h₂, h₃, h₄, hK⟩ := exists_isIsotopic_of_isMoved hL (hm.trans hmL)
  refine (isotopic hK).2 (hPL ⟨?_, ?_⟩)
  · simp [h₂, undotted]
  · simp [h₂, disks]

end Kirby.CubeTangle

end
