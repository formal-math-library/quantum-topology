/-
Pieces of pictures on top of each other.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.TurningBlocks

/-!
# Pieces on top of each other

Two pictures made of pieces compose to a third one if it looks below the level `1 / 2` like the
first and above like the second.  Pieces side by side may be moved past each other.

## Main definitions

* `FurtherNotions.AnnularCobordism.Block.SameSlice`: two lists of pieces look the same at two levels.
* `FurtherNotions.AnnularCobordism.Block.layer`: a piece among vertical strands.

## Main results

* `FurtherNotions.AnnularCobordism.Block.comp_picture`: pictures on top of each other.
* `FurtherNotions.AnnularCobordism.Block.comp_layer_comm`: the interchange law.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

namespace Block

/-- A regular function stays regular in other coordinates. -/
theorem fderiv_comp_ne_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} {φ : E → F} {ψ : F → E} {p : E}
    (hf : Differentiable ℝ f) (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (h1 : ∀ q, φ (ψ q) = q) (h2 : ψ (φ p) = p) (h : fderiv ℝ f (φ p) ≠ 0) :
    fderiv ℝ (fun p => f (φ p)) p ≠ 0 := by
  intro h0
  refine h ?_
  have e3 : f = (fun p => f (φ p)) ∘ ψ := funext fun q => by simp [h1]
  have hd : DifferentiableAt ℝ (fun p => f (φ p)) (ψ (φ p)) := (hf.comp hφ) _
  rw [e3, fderiv_comp _ hd (hψ _), h2, h0, ContinuousLinearMap.zero_comp]

/-- The piece at the parameter `0`, run through at double speed and delayed by `c s`. -/
def sweep (B : Block) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (h : ∀ s, c s ∈ Icc (0 : ℝ) 1) : Block where
  dom := B.dom
  cod := B.cod
  width s t := B.width 0 (2 * t - c s)
  fn s t x := B.fn 0 (2 * t - c s) x
  contDiff_width := B.contDiff_width.comp (contDiff_const.prodMk
    ((contDiff_const.mul contDiff_snd).sub (hc.comp contDiff_fst)))
  contDiff_fn := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact B.contDiff_fn.comp (contDiff_const.prodMk
      (((contDiff_const.mul h1).sub (hc.comp contDiff_fst)).prodMk h2))
  width_nonneg s t := B.width_nonneg 0 _
  mem_Ioo s t x := B.mem_Ioo 0 _ x
  regular s t x hx := by
    have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B.fn 0 q.1 q.2 :=
      B.contDiff_fn.comp (contDiff_const.prodMk contDiff_id)
    refine fderiv_comp_ne_zero (f := fun q : ℝ × ℝ => B.fn 0 q.1 q.2)
      (φ := fun q : ℝ × ℝ => (2 * q.1 - c s, q.2)) (ψ := fun q : ℝ × ℝ => ((q.1 + c s) / 2, q.2))
      (hB.differentiable (by simp)) (by fun_prop) (by fun_prop) (fun q => ?_) ?_
      (B.regular 0 _ x hx)
    · exact Prod.ext (by ring) rfl
    · exact Prod.ext (by ring) rfl
  exists_collar := by
    obtain ⟨ε, hε, hB⟩ := B.exists_collar
    exact ⟨ε / 2, half_pos hε, fun s t =>
      ⟨fun ht => (hB 0 _).1 (by linarith [(h s).1]), fun ht => (hB 0 _).2 (by linarith [(h s).2])⟩⟩

/-! ### Slices of lists -/

/-- Two lists of pieces look the same, the first at the parameter `s` and the level `t`, the second
at the parameter `s'` and the level `t'`. -/
def SameSlice (L L' : List Block) (s t s' t' : ℝ) : Prop :=
  totalWidth L s t = totalWidth L' s' t' ∧ slice L s t = slice L' s' t'

/-- The total width of two rows of pieces side by side is the sum of their total widths. -/
theorem totalWidth_append (L L' : List Block) (s t : ℝ) :
    totalWidth (L ++ L') s t = totalWidth L s t + totalWidth L' s t := by
  simp [totalWidth]

/-- A point lies on two rows of pieces side by side exactly if it lies on the first or, moved by the
total width of the first, on the second. -/
theorem mem_slice_append {L L' : List Block} {s t x : ℝ} :
    x ∈ slice (L ++ L') s t ↔ x ∈ slice L s t ∨ x - totalWidth L s t ∈ slice L' s t := by
  induction L generalizing x with
  | nil => simp [slice, totalWidth]
  | cons B L ih =>
    have e : totalWidth (B :: L) s t = B.width s t + totalWidth L s t := by simp [totalWidth]
    rw [List.cons_append, slice, slice, mem_ofPred_eq, mem_ofPred_eq, ih, e, or_assoc, sub_sub]

/-- If two pairs of rows of pieces look the same, then so do the rows side by side. -/
theorem SameSlice.append {L₁ L₂ L₁' L₂' : List Block} {s t s' t' : ℝ}
    (h₁ : SameSlice L₁ L₁' s t s' t') (h₂ : SameSlice L₂ L₂' s t s' t') :
    SameSlice (L₁ ++ L₂) (L₁' ++ L₂') s t s' t' := by
  refine ⟨by rw [totalWidth_append, totalWidth_append, h₁.1, h₂.1], ?_⟩
  ext x
  rw [mem_slice_append, mem_slice_append, h₁.1, h₁.2, h₂.2]

/-- Vertical strands in standard places. -/
theorem mem_slice_replicate_strand {a : ℕ} {s t x : ℝ} :
    x ∈ slice (List.replicate a strand) s t ↔ ∃ i < a, x = i + 1 / 2 := by
  induction a generalizing x with
  | zero => simp [slice]
  | succ a ih =>
    rw [List.replicate_succ, slice, mem_ofPred_eq, ih]
    show x - 1 / 2 = 0 ∨ (∃ i < a, x - 1 = i + 1 / 2) ↔ _
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, a.succ_pos, by push_cast; linarith⟩
      · exact ⟨i + 1, by omega, by push_cast; linarith⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · left; norm_num
      · exact Or.inr ⟨i, by omega, by push_cast; ring⟩

/-- A row of `a` vertical strands has the total width `a`. -/
theorem totalWidth_replicate_strand (a : ℕ) (s t : ℝ) :
    totalWidth (List.replicate a strand) s t = a := by
  simp [totalWidth, strand]

/-- A piece whose points are in standard places looks like vertical strands. -/
theorem sameSlice_strands {B : Block} {a : ℕ} {s t : ℝ} (h : B.width s t = a)
    (h' : ∀ x, B.fn s t x = 0 ↔ ∃ i < a, x = i + 1 / 2) (s' t' : ℝ) :
    SameSlice [B] (List.replicate a strand) s t s' t' := by
  refine ⟨by rw [totalWidth_replicate_strand]; simp [totalWidth, h], ?_⟩
  ext x
  rw [mem_slice_replicate_strand, ← h']
  simp [slice]

/-- A row of vertical strands looks the same at all levels. -/
theorem sameSlice_replicate (a : ℕ) (s t s' t' : ℝ) :
    SameSlice (List.replicate a strand) (List.replicate a strand) s t s' t' :=
  ⟨by rw [totalWidth_replicate_strand, totalWidth_replicate_strand],
    ext fun x => by rw [mem_slice_replicate_strand, mem_slice_replicate_strand]⟩

/-- Looking the same is transitive. -/
theorem SameSlice.trans {L₁ L₂ L₃ : List Block} {s t s' t' s'' t'' : ℝ}
    (h : SameSlice L₁ L₂ s t s' t') (h' : SameSlice L₂ L₃ s' t' s'' t'') :
    SameSlice L₁ L₃ s t s'' t'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Below the level `0` a piece is a number of vertical strands. -/
theorem sameSlice_dom (B : Block) {s t : ℝ} (ht : t ≤ 0) (s' t' : ℝ) :
    SameSlice [B] (List.replicate B.dom strand) s t s' t' := by
  obtain ⟨ε, hε, h⟩ := B.exists_collar
  have := (h s t).1 (by linarith)
  exact sameSlice_strands this.1 this.2 s' t'

/-- Above the level `1` a piece is a number of vertical strands. -/
theorem sameSlice_cod (B : Block) {s t : ℝ} (ht : 1 ≤ t) (s' t' : ℝ) :
    SameSlice [B] (List.replicate B.cod strand) s t s' t' := by
  obtain ⟨ε, hε, h⟩ := B.exists_collar
  have := (h s t).2 (by linarith)
  exact sameSlice_strands this.1 this.2 s' t'

/-- A swept piece looks like the piece. -/
theorem sameSlice_sweep (B : Block) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (h : ∀ s, c s ∈ Icc (0 : ℝ) 1) (s t : ℝ) :
    SameSlice [B.sweep c hc h] [B] s t 0 (2 * t - c s) := by
  constructor
  · simp [totalWidth, sweep]
  · simp [slice, sweep]

/-- Vertical strands on both sides of vertical strands. -/
theorem SameSlice.middle {X : List Block} {d : ℕ} {s t s' t' : ℝ}
    (h : SameSlice X (List.replicate d strand) s t s' t') (p q : ℕ) :
    SameSlice (List.replicate p strand ++ (X ++ List.replicate q strand))
      (List.replicate (p + d + q) strand) s t s' t' := by
  rw [add_assoc, List.replicate_add, List.replicate_add]
  exact (sameSlice_replicate p s t s' t').append (h.append (sameSlice_replicate q s t s' t'))

variable {k : Type*} [CommRing k]

/-- Two pictures on top of each other. -/
theorem comp_picture {L L₁ L₂ : List Block} {s : ℝ} {n m l : ℕ} {hn : (L.map dom).sum = n}
    {hl : (L.map cod).sum = l} {hn' : (L₁.map dom).sum = n} {hm : (L₁.map cod).sum = m}
    {hm' : (L₂.map dom).sum = m} {hl' : (L₂.map cod).sum = l}
    (h₁ : ∀ t ≤ 1 / 2, SameSlice L L₁ s t 0 (2 * t))
    (h₂ : ∀ t, 1 / 2 ≤ t → SameSlice L L₂ s t 0 (2 * t - 1)) :
    comp _ _ _ (cls k (picture L₁ 0 hn' hm).surface) (cls k (picture L₂ 0 hm' hl').surface) =
      cls k (picture L s hn hl).surface := by
  rw [comp_cls]
  congr 1
  refine DottedSurface.ext ?_ (by simp [DottedSurface.stack, Picture.surface])
  ext ⟨z, t⟩
  rcases le_total t (1 / 2) with ht | ht
  · rw [mem_stack_of_le _ _ ht]
    show ‖z‖ - 1 / 2 ∈ slice L₁ 0 (2 * t) ↔ ‖z‖ - 1 / 2 ∈ slice L s t
    rw [(h₁ t ht).2]
  · rw [mem_stack_of_ge _ _ ht]
    show ‖z‖ - 1 / 2 ∈ slice L₂ 0 (2 * t - 1) ↔ ‖z‖ - 1 / 2 ∈ slice L s t
    rw [(h₂ t ht).2]

/-- A piece with `a` vertical strands on its left and `b` on its right. -/
def layer (a : ℕ) (B : Block) (b : ℕ) : List Block :=
  List.replicate a strand ++ ([B] ++ List.replicate b strand)

/-- The number of lower ends of a piece among vertical strands. -/
theorem dom_layer (a : ℕ) (B : Block) (b : ℕ) : ((layer a B b).map dom).sum = a + B.dom + b := by
  simp [layer, strand, add_assoc]

/-- The number of upper ends of a piece among vertical strands. -/
theorem cod_layer (a : ℕ) (B : Block) (b : ℕ) : ((layer a B b).map cod).sum = a + B.cod + b := by
  simp [layer, strand, add_assoc]

/-- **Interchange.**  Two pieces side by side may be moved past each other. -/
theorem comp_layer_comm (B B' : Block) (p q r : ℕ) {n m m' l : ℕ}
    (h₁ : p + B.dom + (q + B'.dom + r) = n) (h₂ : p + B.cod + (q + B'.dom + r) = m)
    (h₃ : p + B.cod + q + B'.dom + r = m) (h₄ : p + B.cod + q + B'.cod + r = l)
    (h₅ : p + B.dom + q + B'.dom + r = n) (h₆ : p + B.dom + q + B'.cod + r = m')
    (h₇ : p + B.dom + (q + B'.cod + r) = m') (h₈ : p + B.cod + (q + B'.cod + r) = l) :
    comp _ _ _
        (cls k (picture (layer p B (q + B'.dom + r)) 0 ((dom_layer _ _ _).trans h₁)
          ((cod_layer _ _ _).trans h₂)).surface)
        (cls k (picture (layer (p + B.cod + q) B' r) 0 ((dom_layer _ _ _).trans h₃)
          ((cod_layer _ _ _).trans h₄)).surface) =
      comp _ _ _
        (cls k (picture (layer (p + B.dom + q) B' r) 0 ((dom_layer _ _ _).trans h₅)
          ((cod_layer _ _ _).trans h₆)).surface)
        (cls k (picture (layer p B (q + B'.cod + r)) 0 ((dom_layer _ _ _).trans h₇)
          ((cod_layer _ _ _).trans h₈)).surface) := by
  have hσ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσ' : ∀ s, 1 - Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨sub_nonneg.2 (hσ s).2, sub_le_self _ (hσ s).1⟩
  let B₁ := B.sweep _ Real.smoothTransition.contDiff hσ
  let B₂ := B'.sweep _ (contDiff_const.sub Real.smoothTransition.contDiff) hσ'
  let L : List Block := List.replicate p strand ++ ([B₁] ++ (List.replicate q strand ++
    ([B₂] ++ List.replicate r strand)))
  have hn : (L.map dom).sum = n := by
    simp only [L, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, strand, B₁, B₂, sweep]
    simp only [smul_eq_mul]
    omega
  have hl : (L.map cod).sum = l := by
    simp only [L, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, strand, B₁, B₂, sweep]
    simp only [smul_eq_mul]
    omega
  have s₁ : ∀ s t, SameSlice [B₁] [B] s t 0 (2 * t - Real.smoothTransition s) := fun s t =>
    sameSlice_sweep B _ _ s t
  have s₂ : ∀ s t, SameSlice [B₂] [B'] s t 0 (2 * t - (1 - Real.smoothTransition s)) := fun s t =>
    sameSlice_sweep B' _ _ s t
  have e : L = (List.replicate p strand ++ ([B₁] ++ List.replicate q strand)) ++
      ([B₂] ++ List.replicate r strand) := by simp [L]
  have hσ0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have hσ1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
  rw [comp_picture (L := L) (s := 0) (hn := hn) (hl := hl) (fun t ht => ?_) fun t ht => ?_,
    comp_picture (L := L) (s := 1) (hn := hn) (hl := hl) (fun t ht => ?_) fun t ht => ?_]
  · exact cls_picture_eq L hn hl
  · have h₁ := s₁ 1 t
    have h₂ := s₂ 1 t
    rw [hσ1] at h₁ h₂
    rw [sub_self, sub_zero] at h₂
    rw [e]
    exact ((h₁.trans (sameSlice_dom B (by linarith) 0 (2 * t))).middle p q).append
      (h₂.append (sameSlice_replicate r _ _ _ _))
  · have h₁ := s₁ 1 t
    have h₂ := s₂ 1 t
    rw [hσ1] at h₁ h₂
    rw [sub_self, sub_zero] at h₂
    exact (sameSlice_replicate p _ _ _ _).append (h₁.append
      ((h₂.trans (sameSlice_cod B' (by linarith) 0 (2 * t - 1))).middle q r))
  · have h₁ := s₁ 0 t
    have h₂ := s₂ 0 t
    rw [hσ0, sub_zero] at h₁ h₂
    exact (sameSlice_replicate p _ _ _ _).append (h₁.append
      ((h₂.trans (sameSlice_dom B' (by linarith) 0 (2 * t))).middle q r))
  · have h₁ := s₁ 0 t
    have h₂ := s₂ 0 t
    rw [hσ0, sub_zero] at h₁ h₂
    rw [e]
    exact ((h₁.trans (sameSlice_cod B (by linarith) 0 (2 * t - 1))).middle p q).append
      (h₂.append (sameSlice_replicate r _ _ _ _))

end Block

end FurtherNotions.AnnularCobordism
