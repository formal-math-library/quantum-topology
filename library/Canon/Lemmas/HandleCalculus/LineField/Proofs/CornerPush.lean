/-
Straight pushes at a vertex of the polyhedron.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.EdgePush
import Canon.Lemmas.HandleCalculus.LineField.SideGerm
import Canon.Lemmas.HandleCalculus.LineField.SideModel

/-!
# Straight pushes

In coordinates in which the sheet is the quadrant `0 ≤ q 0`, `0 ≤ q 1` of a vertex model, a point
of the sheet is pushed straight towards the corners beside it.  Along the quadrant's first axis
these pushes are those along the straight arcs.

## Main results

* `HandleCalculus.LineField.pushOff_of_corner`: straight pushes at a vertex.
* `HandleCalculus.LineField.arcPush_straight`: straight pushes along straight arcs.
* `HandleCalculus.LineField.areDistinctArcs_straight`: straight arcs on the two sides differ.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

/-- The straight push of `q` for the time `s` to the positive side. -/
def straightPush (q : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ![q 0 - s / 2, q 1 - s / 2, s, 0]

/-- The straight arc from the first sheet to a side. -/
def straightArc (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1 - 3 / 2 * p.2, p.2, 0]

/-- The shift of the straight pushes along the axis. -/
def straightShift (p : ℝ × ℝ) : ℝ :=
  -p.2 / 2

/-- The straight arc is a side arc with a straight start. -/
theorem isSideArc_straightArc (t : ℝ) : IsSideArc fun σ => straightArc (t, σ) := by
  have hden : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < stereoDen (straightArc (t, σ)) := fun σ hσ => by
    rcases hσ.1.eq_or_lt with rfl | h
    · exact stereoDen_pos (.inl (by simp [straightArc]))
    · exact stereoDen_pos (.inr (.inr (by simpa [straightArc] using h)))
  refine ⟨?_, by simp [straightArc], ⟨1, one_pos, ?_⟩, hden, fun σ hσ σ' hσ' h => ?_⟩
  · exact continuousOn_pi.2 fun i => by fin_cases i <;> simp [straightArc] <;> fun_prop
  · ext i; fin_cases i <;> simp [straightArc]
    norm_num
  · obtain ⟨r, e⟩ : ∃ r : ℝ, straightArc (t, σ) = r • straightArc (t, σ') :=
      ⟨_, eq_smul_of_stereo_eq (hden σ hσ) (hden σ' hσ') h⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp [straightArc] at e0 e1
    have hr : r = 1 := by linarith
    rw [hr, one_mul] at e1
    exact e1

/-- The straight arcs form a family. -/
theorem isArcFamily_straight : IsArcFamily straightShift straightArc where
  continuousOn_shift := by unfold straightShift; fun_prop
  continuousOn_arc := continuousOn_pi.2 fun i => by
    fin_cases i <;> simp [straightArc] <;> fun_prop
  shift_zero t := by simp [straightShift]
  isSideArc := isSideArc_straightArc

/-- Straight pushes are pushes along the straight arcs. -/
theorem arcPush_straight {q : Fin 4 → ℝ} {s : ℝ} (hq : 0 ≤ q 0) (hs : 0 ≤ s) :
    arcPush straightShift straightArc q s = straightPush q s := by
  rcases (add_nonneg hq hs).eq_or_lt with h | h
  · have h0 : q 0 = 0 := by linarith
    have h1 : s = 0 := by linarith
    ext i; fin_cases i <;> simp [arcPush, straightPush, h0, h1]
  · ext i; fin_cases i <;> simp [arcPush, straightPush, straightShift, straightArc] <;>
      field_simp <;> ring

/-- The straight arcs on the two sides differ. -/
theorem areDistinctArcs_straight :
    AreDistinctArcs straightShift straightArc straightShift straightArc := fun t σ hσ =>
  .inr fun e => by
    have := congrFun e 1
    simp [straightArc] at this
    linarith [hσ.1]

/-- The polyhedron at a vertex, seen from the quadrant. -/
def cornerModel : Set (Fin 4 → ℝ) :=
  {q | q 3 = 0 ∧ ![q 0, q 1, q 2] ∈ sideModel 2}

/-- The model of a vertex is symmetric. -/
theorem sideFlip_mem_cornerModel {q : Fin 4 → ℝ} : sideFlip q ∈ cornerModel ↔ q ∈ cornerModel := by
  have h := mem_sideModel_symm (κ := 2) (x := ![q 0, q 1, q 2])
  simp only [cornerModel, mem_ofPred_eq, sideFlip]
  simp at h ⊢
  exact fun _ => h

/-- The model of a vertex by its coordinates. -/
theorem mem_cornerModel {q : Fin 4 → ℝ} : q ∈ cornerModel ↔ q 3 = 0 ∧
    (|q 2| = -(2 * min 0 (min (q 0) (q 1))) ∨ q 0 = q 1 ∧ |q 2| ≤ -2 * q 0) := by
  simp [cornerModel, sideModel, sideFun, planePart]

/-- A straight push lies in the model exactly from the axes. -/
theorem straightPush_mem_cornerModel {q : Fin 4 → ℝ} (h0 : 0 ≤ q 0) {s : ℝ}
    (hs : 0 < s) : straightPush q s ∈ cornerModel ↔ min (q 0) (q 1) = 0 := by
  rw [mem_cornerModel]
  simp only [straightPush, Matrix.cons_val, true_and, abs_of_pos hs, min_sub_sub_right]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · rcases le_total 0 (min (q 0) (q 1) - s / 2) with hh | hh
      · rw [min_eq_left hh] at h; linarith
      · rw [min_eq_right hh] at h; linarith
    · rw [show q 1 = q 0 by linarith, min_self]
      linarith
  · intro h
    left
    rw [h, min_eq_right (by linarith)]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {W X : Set E}
  {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {P : (Fin k → ℝ) → ℝ → Sym2 E} {y : Fin k → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A chart of the vertex model has one connected union of sheets on either side. -/
theorem isTwoSided_of_cornerModel {G : (Fin 4 → ℝ) → E}
    (h : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, G p ∈ X ↔ p ∈ cornerModel) : IsTwoSided X G := by
  have key : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      IsPreconnected {q | ‖q‖ ≤ δ ∧ G q ∈ X ∧ 0 < σ * q 2} := by
    intro δ hδ σ hσ
    let base : Set (Fin 4 → ℝ) := {q | ‖q‖ ≤ δ ∧ q 3 = 0 ∧ 0 < σ * q 2}
    have hbase : Convex ℝ base := by
      intro x hx y hy a b ha hb hab
      refine ⟨(norm_add_le _ _).trans ?_, by simp [hx.2.1, hy.2.1], ?_⟩
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        calc a * ‖x‖ + b * ‖y‖ ≤ a * δ + b * δ := by gcongr <;> [exact hx.1; exact hy.1]
          _ = δ := by rw [← add_mul, hab, one_mul]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases ha.eq_or_lt with rfl | ha'
        · rw [zero_add] at hab; subst hab; simpa using hy.2.2
        · nlinarith [mul_pos ha' hx.2.2, mul_nonneg hb hy.2.2.le]
    let p₁ : Set (Fin 4 → ℝ) := base ∩ {q | σ * q 2 = -2 * q 0 ∧ q 0 ≤ q 1}
    let p₂ : Set (Fin 4 → ℝ) := base ∩ {q | σ * q 2 = -2 * q 1 ∧ q 1 ≤ q 0}
    let p₃ : Set (Fin 4 → ℝ) := base ∩ {q | q 0 = q 1 ∧ σ * q 2 ≤ -2 * q 0}
    have hset : {q | ‖q‖ ≤ δ ∧ G q ∈ X ∧ 0 < σ * q 2} = p₁ ∪ p₂ ∪ p₃ := by
      ext q
      simp only [p₁, p₂, p₃, base, mem_ofPred_eq, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨hn, hX, hpos⟩
        rw [h q (mem_cube_of_norm_le (hn.trans hδ.2.le)), mem_cornerModel] at hX
        have habs : |q 2| = σ * q 2 := by
          rcases hσ with rfl | rfl
          · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
          · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (by linarith)
        rw [habs] at hX
        rcases hX.2 with h' | h'
        · rcases le_total 0 (min (q 0) (q 1)) with hh | hh
          · rw [min_eq_left hh] at h'; linarith
          · rw [min_eq_right hh] at h'
            rcases le_total (q 0) (q 1) with hle | hle
            · rw [min_eq_left hle] at h'
              exact .inl (.inl ⟨⟨hn, hX.1, hpos⟩, by linarith, hle⟩)
            · rw [min_eq_right hle] at h'
              exact .inl (.inr ⟨⟨hn, hX.1, hpos⟩, by linarith, hle⟩)
        · exact .inr ⟨⟨hn, hX.1, hpos⟩, h'⟩
      · intro hq
        obtain ⟨hn, h3, hpos⟩ : ‖q‖ ≤ δ ∧ q 3 = 0 ∧ 0 < σ * q 2 := by
          rcases hq with (hq | hq) | hq <;> exact hq.1
        refine ⟨hn, ?_, hpos⟩
        rw [h q (mem_cube_of_norm_le (hn.trans hδ.2.le)), mem_cornerModel]
        have habs : |q 2| = σ * q 2 := by
          rcases hσ with rfl | rfl
          · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
          · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (by linarith)
        rw [habs]
        refine ⟨h3, ?_⟩
        rcases hq with (⟨-, e, hle⟩ | ⟨-, e, hle⟩) | ⟨-, e, hle⟩
        · left; rw [min_eq_left hle, min_eq_right (by linarith)]; linarith
        · left; rw [min_eq_right hle, min_eq_right (by linarith)]; linarith
        · exact .inr ⟨e, hle⟩
    rw [hset]
    set c : Fin 4 → ℝ := ![-(δ / 4), -(δ / 4), σ * (δ / 2), 0]
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hc2 : σ * c 2 = δ / 2 := by simp [c, ← mul_assoc, hσσ]
    have hcb : c ∈ base := by
      refine ⟨(pi_norm_le_iff_of_nonneg hδ.1.le).2 fun i => ?_, rfl, by linarith [hδ.1]⟩
      have : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      fin_cases i <;> simp [c, this, abs_of_pos hδ.1] <;> linarith [hδ.1]
    have hc1 : c ∈ p₁ := ⟨hcb, by rw [hc2]; simp [c]; ring, le_rfl⟩
    have hc2' : c ∈ p₂ := ⟨hcb, by rw [hc2]; simp [c]; ring, le_rfl⟩
    have hc3 : c ∈ p₃ := ⟨hcb, rfl, by rw [hc2]; simp [c]; linarith⟩
    have hp : ∀ (i j : Fin 4), Convex ℝ {q : Fin 4 → ℝ | σ * q 2 = -2 * q i ∧ q i ≤ q j} :=
      fun i j x hx y hy a b ha hb _ => by
        refine ⟨?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · linear_combination a * hx.1 + b * hy.1
        · exact add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    have hp3 : Convex ℝ {q : Fin 4 → ℝ | q 0 = q 1 ∧ σ * q 2 ≤ -2 * q 0} :=
      fun x hx y hy a b ha hb _ => by
        refine ⟨?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · linear_combination a * hx.1 + b * hy.1
        · nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]
    exact ((hbase.inter (hp 0 1)).isPreconnected.union c hc1 hc2'
      (hbase.inter (hp 1 0)).isPreconnected).union c (.inl hc1) hc3
        (hbase.inter hp3).isPreconnected
  refine mem_of_superset (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦ ⟨?_, ?_⟩
  · simpa using key δ hδ 1 (.inl rfl)
  · simpa using key δ hδ (-1) (.inr rfl)

/-- Straight pushes at a vertex are pushes off the sheet. -/
theorem pushOff_of_corner (hXW : X ⊆ W) (hy : y ∈ C) (hB : IsClosed B)
    (hfc : ContinuousOn f C) (hfX : MapsTo f C X)
    {g : (Fin 4 → ℝ) → E} (hg : IsPLEmbeddingOn (Icc (-1) 1) g) (hgW : g '' Icc (-1) 1 ⊆ W)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hmod : ∀ q, ‖q‖ ≤ ρ → (g q ∈ X ↔ q ∈ cornerModel))
    (hg0 : g 0 = f y) (hgn : g '' Icc (-1) 1 ∈ 𝓝[W] f y) {N : Set (Fin k → ℝ)}
    (hNC : N ⊆ C) (hN : N ∈ 𝓝[C] y) (hinj : InjOn f N)
    (hsheet : ∀ z ∈ N, ∃ r t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ ![r, t, 0, 0] ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
      g ![r, t, 0, 0] = f z ∧ (z ∈ B ↔ min r t = 0))
    {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ z ∈ N, ∀ s ∈ Ioc 0 ε, P z s =
      s(g (straightPush (invFunOn g (Icc (-1) 1) (f z)) s),
        g (sideFlip (straightPush (invFunOn g (Icc (-1) 1) (f z)) s)))) :
    IsPushOffAt W X C B f P y ∧ ∀ᶠ z in 𝓝[C] y, z ∉ B → HasPairs W X f C P z := by
  set k' := invFunOn g (Icc (-1 : Fin 4 → ℝ) 1) with hk
  have hyN : y ∈ N := mem_of_mem_nhdsWithin hy hN
  let A : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ := (ρ • LinearMap.id (R := ℝ) (M := Fin 4 → ℝ)).toAffineMap
  have hA : ∀ p, A p = ρ • p := fun p => rfl
  have hAn : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ‖A p‖ ≤ ρ := fun p hp => by
    rw [hA, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      abs_le.2 ⟨hp.1 i, hp.2 i⟩)
  have hAc : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, A p ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun p hp =>
    mem_cube_of_norm_le ((hAn p hp).trans hρ1)
  have hGPL : IsPLEmbeddingOn (Icc (-1) 1) (g ∘ A) :=
    hg.comp (isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) A fun a _ b _ e => by
      simpa [hA, hρ.ne'] using e) hAc
  have hscale : ∀ p : Fin 4 → ℝ, ρ • p ∈ cornerModel ↔ p ∈ cornerModel := fun p => by
    have hmin : min 0 (min (ρ * p 0) (ρ * p 1)) = ρ * min 0 (min (p 0) (p 1)) := by
      rw [mul_min_of_nonneg _ _ hρ.le, mul_min_of_nonneg _ _ hρ.le, mul_zero]
    simp only [mem_cornerModel, Pi.smul_apply, smul_eq_mul, hmin, abs_mul, abs_of_pos hρ,
      mul_eq_zero, hρ.ne', false_or]
    refine and_congr_right fun _ => or_congr ⟨fun h => mul_left_cancel₀ hρ.ne' (by linarith),
      fun h => by rw [h]; ring⟩ (and_congr ⟨fun h => mul_left_cancel₀ hρ.ne' h, fun h => by rw [h]⟩
        ⟨fun h => le_of_mul_le_mul_left (by linarith) hρ, fun h => ?_⟩)
    nlinarith
  have hmemX : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, (g ∘ A) p ∈ X ↔ p ∈ cornerModel := fun p hp => by
    rw [← hscale, ← hA]
    exact hmod _ (hAn p hp)
  have hinvc : ContinuousOn k' (g '' Icc (-1) 1) := hg.continuousOn_invFunOn isCompact_Icc
  have hcoord : ∀ z ∈ N, k' (f z) 2 = 0 ∧ k' (f z) 3 = 0 ∧ 0 ≤ k' (f z) 0 ∧ 0 ≤ k' (f z) 1 ∧
      (z ∈ B ↔ min (k' (f z) 0) (k' (f z) 1) = 0) ∧ g (k' (f z)) = f z ∧
        f z ∈ g '' Icc (-1) 1 := fun z hz => by
    obtain ⟨r, t, hr, ht, hmem, e, hBz⟩ := hsheet z hz
    rw [show k' (f z) = ![r, t, 0, 0] from e ▸ hg.1.leftInvOn_invFunOn hmem]
    exact ⟨rfl, rfl, by simpa using hr, by simpa using ht, by simpa using hBz, e, _, hmem, e⟩
  have h0c : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := mem_cube_of_norm_le (by simp)
  have hk0 : k' (f y) = 0 := by rw [← hg0]; exact hg.1.leftInvOn_invFunOn h0c
  have hGn : (g ∘ A) '' Icc (-1) 1 ∈ 𝓝[W] f y := by
    have hint : A '' Icc (-1) 1 ∈ 𝓝 (0 : Fin 4 → ℝ) := by
      refine mem_of_superset (Metric.closedBall_mem_nhds 0 hρ) fun q hq =>
        ⟨ρ⁻¹ • q, mem_cube_of_norm_le ?_, by rw [hA, smul_inv_smul₀ hρ.ne']⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_zero_iff.1 hq) hρ.le
    have hpre : k' ⁻¹' (A '' Icc (-1) 1) ∈ 𝓝[g '' Icc (-1) 1] (f y) :=
      hinvc (f y) ⟨0, h0c, hg0⟩ (by rwa [hk0])
    refine mem_of_superset (inter_mem hgn (nhdsWithin_le_of_mem hgn hpre)) ?_
    rintro e ⟨he, p, hp, hpe⟩
    exact ⟨p, hp, by rw [comp_apply, hpe]; exact invFunOn_eq he⟩
  set ε' := min ε (ρ / 2)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  set N' := N ∩ {z | ‖k' (f z)‖ ≤ ρ / 2}
  have hkc : ContinuousOn (fun z => k' (f z)) N :=
    hinvc.comp (hfc.mono hNC) fun z hz => (hcoord z hz).2.2.2.2.2.2
  have hN' : N' ∈ 𝓝[C] y := inter_mem hN <| by
    have h := nhdsWithin_le_of_mem hN ((hkc y hyN).eventually_mem
      (s := Metric.closedBall 0 (ρ / 2))
      (by simp only [hk0]; exact Metric.closedBall_mem_nhds _ (by linarith)))
    filter_upwards [h] with z hz using mem_closedBall_zero_iff.1 hz
  have hbox : ∀ z ∈ N', ∀ s ∈ Icc 0 ε', ‖straightPush (k' (f z)) s‖ ≤ ρ ∧
      ‖sideFlip (straightPush (k' (f z)) s)‖ ≤ ρ := fun z hz s hs => by
    have hq : ∀ i, |k' (f z) i| ≤ ρ / 2 := fun i => (norm_le_pi_norm _ i).trans hz.2
    have hs2 : s ≤ ρ / 2 := hs.2.trans (min_le_right _ _)
    have := abs_le.1 (hq 0)
    have := abs_le.1 (hq 1)
    constructor <;> refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun i => ?_ <;>
      fin_cases i <;> simp [straightPush, sideFlip] <;>
      first
        | exact hρ.le
        | (refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [hs.1])
  have hcube : ∀ p : Fin 4 → ℝ, ‖p‖ ≤ ρ → p ∈ Icc (-1 : Fin 4 → ℝ) 1 := fun p hp =>
    mem_cube_of_norm_le (hp.trans hρ1)
  have hpush : ∀ (φ : (Fin 4 → ℝ) → Fin 4 → ℝ), Continuous φ →
      (∀ z ∈ N', ∀ s ∈ Icc 0 ε', ‖φ (straightPush (k' (f z)) s)‖ ≤ ρ) →
      ContinuousOn (fun p : (Fin k → ℝ) × ℝ => g (φ (straightPush (k' (f p.1)) p.2)))
        (N' ×ˢ Icc 0 ε') := by
    intro φ hφ hb
    refine hg.continuousOn.comp (hφ.comp_continuousOn ?_) fun p hp => hcube _ (hb _ hp.1 _ hp.2)
    have hK : ∀ i, ContinuousOn (fun p : (Fin k → ℝ) × ℝ => k' (f p.1) i) (N' ×ˢ Icc 0 ε') :=
      fun i => (continuous_apply i).comp_continuousOn
        (hkc.comp continuous_fst.continuousOn fun p hp => hp.1.1)
    have hS : ContinuousOn (fun p : (Fin k → ℝ) × ℝ => p.2) (N' ×ˢ Icc 0 ε') :=
      continuous_snd.continuousOn
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    exacts [(hK 0).sub (hS.div_const 2), (hK 1).sub (hS.div_const 2), hS, continuousOn_const]
  refine pushOff_of_chart hXW hy hB (g := g ∘ A) (N := N') ⟨hGPL, ?_, hGn, ?_,
    inter_subset_left.trans hNC, hN', hinj.mono inter_subset_left, fun z hz => ?_,
    fun p hp hpX => ((hmemX p hp).1 hpX).1⟩ (fun _ => isTwoSided_of_cornerModel hmemX)
    (fun z hz => hfX (hNC hz.1)) hε'
    (U := fun p => g (straightPush (k' (f p.1)) p.2))
    (V := fun p => g (sideFlip (straightPush (k' (f p.1)) p.2))) ?_ ?_ (fun z hz => ?_)
    (fun z hz s hs => ?_) (fun z hz hzB s hs => ?_) (fun z hz s hs p hp hpe => ?_)
    fun z hz hzB s hs => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact hgW (mem_image_of_mem g (hAc p hp))
  · simp [hA, hg0]
  · obtain ⟨c2, c3, -, -, -, ce, -⟩ := hcoord z hz.1
    refine ⟨ρ⁻¹ • k' (f z), mem_cube_of_norm_le ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
      exact inv_mul_le_one_of_le₀ (hz.2.trans (by linarith)) hρ.le
    · simp [normalCoord, c2, c3]; rfl
    · rw [comp_apply, hA, smul_inv_smul₀ hρ.ne', ce]
  · exact hpush id continuous_id fun z hz s hs => (hbox z hz s hs).1
  · exact hpush sideFlip continuous_sideFlip fun z hz s hs => (hbox z hz s hs).2
  · obtain ⟨c2, c3, -, -, -, ce, -⟩ := hcoord z hz.1
    have hq : straightPush (k' (f z)) 0 = k' (f z) := by
      ext i; fin_cases i <;> simp [straightPush, c2, c3]
    simp only [hq, sideFlip_eq_self c2, ce, and_self]
  · obtain ⟨b1, b2⟩ := hbox z hz s (Ioc_subset_Icc_self hs)
    exact ⟨hgW (mem_image_of_mem g (hcube _ b1)), hgW (mem_image_of_mem g (hcube _ b2)),
      hP z hz.1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  · obtain ⟨-, -, c0, c1, cB, -⟩ := hcoord z hz.1
    obtain ⟨b1, b2⟩ := hbox z hz s (Ioc_subset_Icc_self hs)
    have hiff := straightPush_mem_cornerModel c0 hs.1
    refine ⟨fun h => hzB (cB.2 (hiff.1 ((hmod _ b1).1 h))), fun h =>
      hzB (cB.2 (hiff.1 (sideFlip_mem_cornerModel.1 ((hmod _ b2).1 h)))), fun e => ?_⟩
    have e2 := congrFun (hg.1 (hcube _ b1) (hcube _ b2) e) 2
    simp [straightPush, sideFlip] at e2
    linarith [hs.1]
  · obtain ⟨b1, b2⟩ := hbox z hz s (Ioc_subset_Icc_self hs)
    intro hzero
    have hp2 : p 2 = 0 := by simpa [normalCoord] using congrArg Complex.re hzero
    rcases hpe with hpe | hpe
    · have := congrFun (hg.1 (hAc p hp) (hcube _ b1) hpe) 2
      simp [hA, straightPush, hp2] at this
      linarith [hs.1]
    · have := congrFun (hg.1 (hAc p hp) (hcube _ b2) hpe) 2
      simp [hA, straightPush, sideFlip, hp2] at this
      linarith [hs.1]
  · obtain ⟨-, -, c0, c1, cB, -⟩ := hcoord z hz.1
    obtain ⟨b1, b2⟩ := hbox z hz s (Ioc_subset_Icc_self hs)
    have hm := (straightPush_mem_cornerModel c0 hs.1).2 (cB.1 hzB)
    refine ⟨(hmod _ b1).2 hm, (hmod _ b2).2 (sideFlip_mem_cornerModel.2 hm),
      fun p hp q hq hpe hqe => ?_⟩
    have e1 := congrFun (hg.1 (hAc p hp) (hcube _ b1) hpe) 2
    have e2 := congrFun (hg.1 (hAc q hq) (hcube _ b2) hqe) 2
    simp [hA, straightPush, sideFlip] at e1 e2
    refine neg_of_mul_neg_right ?_ (mul_pos hρ hρ).le
    rw [show ρ * ρ * (p 2 * q 2) = (ρ * p 2) * (ρ * q 2) by ring, e1, e2]
    nlinarith [mul_pos hs.1 hs.1]

end HandleCalculus.LineField

end
