/-
The signs that charts of decorated spheres give to their points and edges.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.DrawnComplex
import Canon.Lemmas.DefectTQFT.Gray.Engine.Glue
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.EdgePath

/-!
# Signs in the charts of decorated spheres

A chart of a complex on any picture, after an isomorphism from another complex, carries small frames
of a stratum to frames with the sign of the picture. So every picture of the pair of points around a
surface has the source at a negative and the target at a positive point, and every picture of the
circle around a line has each region on the side of its walls that the orientations prescribe.

## Main results

* `DefectTQFT.StratifiedComplex.PictureIso.exists_frame_comp`
* `DefectTQFT.StratifiedComplex.PictureIso.exists_side`
* `DefectTQFT.StratifiedComplex.PictureIso.exists_source_target`
* `DefectTQFT.StratifiedComplex.PictureIso.exists_wall`
* `DefectTQFT.StratifiedComplex.PictureIso.exists_wall_side`
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex.PictureIso

variable {L : Fin 4 → Type u} {c : ℕ} {K S : StratifiedComplex L c} {P : Set (Fin 3 → ℝ)}
  {μ : (Fin 3 → ℝ) → Mark L} {ν : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- Inside every frame of a stratum there is one that an isomorphism and a chart carry affinely to
a frame with the sign of the picture at its barycentre. -/
theorem exists_frame_comp (φ : S.PictureIso P μ ν) (e : Iso K S) {s : Finset ℕ} {k : ℕ}
    (hs : s.card = k + 1) (hsT : K.IsTop s) (p : Fin (k + 1) → K.Space)
    (hps : ∀ a, K.support (p a).1 = s) (h0 : frameDet s hs (fun a => (p a).1) ≠ 0) :
    ∃ (W : Fin (k + 1) → stdSimplex ℝ (Fin (k + 1))) (q : Fin (k + 1) → K.Space) (x : K.Space),
      (∀ i a, 0 < (W i).1 a) ∧ (∀ i, (q i).1 = ∑ a, (W i).1 a • (p a).1) ∧
      x.1 = ∑ i, ((k : ℝ) + 1)⁻¹ • (q i).1 ∧
      0 < ((K.orient s : ℤ) : ℝ) *
        ((Matrix.of fun i j => (W i).1 j).det * frameDet s hs fun a => (p a).1) *
        (μ (φ.toHomeomorph (e.toHomeomorph x)).1).orientValue
          ((List.ofFn fun a : Fin k => (φ.toHomeomorph (e.toHomeomorph (q a.succ))).1 -
            (φ.toHomeomorph (e.toHomeomorph (q 0))).1) ++
            ν (φ.toHomeomorph (e.toHomeomorph x)).1) := by
  obtain ⟨W, q, hW, -, hq, hmean⟩ := (φ.comp e).exists_frame hs hsT p (fun a => (hps a).le) h0
  obtain ⟨x, hx, -, h⟩ := hmean (fun _ => ((k : ℝ) + 1)⁻¹)
    ⟨fun _ => by positivity, by simp; field_simp⟩
  refine ⟨W, q, x, hW, hq, hx, ?_⟩
  simp only [hq] at h
  rwa [frameDet_sum_smul s hs (fun a => (p a).1) fun i => (W i).1] at h

/-- A vertex with an orientation has the sign of the picture at its image. -/
theorem orientValue_pos (φ : S.PictureIso P μ ν) (e : Iso K S) {v : ℕ} (hv : K.IsTop {v})
    (x : K.Space) (hx : K.support x.1 = {v}) :
    0 < ((K.orient {v} : ℤ) : ℝ) * (μ (φ.toHomeomorph (e.toHomeomorph x)).1).orientValue
      (ν (φ.toHomeomorph (e.toHomeomorph x)).1) := by
  have hxv := eq_single_of_support_subset_singleton x hx.le
  have hd : frameDet {v} (Finset.card_singleton v) (fun _ : Fin 1 => x.1) = 1 := by
    simp [frameDet, hxv]
  obtain ⟨W, q, y, -, hq, hy, h⟩ := φ.exists_frame_comp e (k := 0) (Finset.card_singleton v) hv
    (fun _ => x) (fun _ => hx) (by rw [hd]; exact one_ne_zero)
  have h1 : ∀ i, (W i).1 0 = 1 := fun i => by simpa using (W i).2.2
  obtain rfl : y = x := Subtype.ext (by simp [hy, hq, h1])
  simpa [hd, h1] using h

/-- A marked point of index three is a bulk point. -/
theorem _root_.DefectTQFT.Mark.eq_bulk {m : Mark L} {r : L 3} (h : m.stratum = ⟨3, r⟩) :
    m = .bulk r := by
  cases m <;> simp [Mark.stratum] at h
  rw [h]

/-- Where the picture is a line along the first axis, the region of an oriented edge lies on the
side to which the edge leads from its first vertex. -/
theorem exists_side (φ : S.PictureIso P μ ν) (e : Iso K S) {v w : ℕ} (hvw : v ≠ w)
    (hT : K.IsTop {v, w}) {r : L 3} (hl : K.label {v, w} = some ⟨3, r⟩) (x : K.Space)
    (hx : x.1 = Pi.single v 1) {U : Set (Fin 3 → ℝ)}
    (hU : U ∈ 𝓝 (φ.toHomeomorph (e.toHomeomorph x)).1) {n₁ n₂ : Fin 3 → ℝ}
    (hP : ∀ p ∈ U ∩ P, p 1 = (φ.toHomeomorph (e.toHomeomorph x)).1 1 ∧
      p 2 = (φ.toHomeomorph (e.toHomeomorph x)).1 2 ∧ ν p = [n₁, n₂]) :
    ∃ p ∈ U ∩ P, μ p = .bulk r ∧
      0 < ((K.orient {v, w} : ℤ) : ℝ) * (if v < w then 1 else -1) *
        ((p 0 - (φ.toHomeomorph (e.toHomeomorph x)).1 0) *
          (Matrix.of ![Pi.single 0 1, n₁, n₂]).det) := by
  have hf := hT.mem_faces
  set γ : ℝ → K.Space := edgePoint hvw hf
  set g : ℝ → Fin 3 → ℝ := fun t => (φ.toHomeomorph (e.toHomeomorph (γ t))).1 with hg
  have hgc : Continuous g := continuous_subtype_val.comp
    (φ.toHomeomorph.continuous.comp (e.toHomeomorph.continuous.comp continuous_edgePoint))
  have hx0 : γ 0 = x := Subtype.ext (edgePoint_zero.trans hx.symm)
  have hg0 : g 0 = (φ.toHomeomorph (e.toHomeomorph x)).1 := by rw [hg, ← hx0]
  rw [← hg0] at hU hP ⊢
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) (2 * δ), g t ∈ U ∧ t < 1 := by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hgc.continuousAt.preimage_mem_nhds hU)
    refine ⟨min (ε / 4) (1 / 4), by positivity, fun t ht => ⟨hb ?_, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left (ε / 4) (1 / 4)]
    · linarith [ht.2, min_le_right (ε / 4) (1 / 4)]
  have hgP : ∀ t, g t ∈ P := fun t => (φ.toHomeomorph _).2
  have hline : ∀ t ∈ Icc (0 : ℝ) (2 * δ), g t 1 = g 0 1 ∧ g t 2 = g 0 2 ∧ ν (g t) = [n₁, n₂] :=
    fun t ht => hP _ ⟨(hδ t ht).1, hgP t⟩
  have hinj : InjOn (fun t => g t 0) (Icc 0 (2 * δ)) := fun t ht t' ht' h => by
    refine injOn_edgePoint (hab := hvw) (h := hf) ⟨ht.1, (hδ t ht).2.le⟩ ⟨ht'.1, (hδ t' ht').2.le⟩
      (e.toHomeomorph.injective (φ.toHomeomorph.injective (Subtype.ext (funext fun i => ?_))))
    fin_cases i
    · exact h
    · exact (hline t ht).1.trans (hline t' ht').1.symm
    · exact (hline t ht).2.1.trans (hline t' ht').2.1.symm
  have hmono := ((continuous_apply 0).comp hgc).continuousOn.strictMonoOn_of_injOn_Icc'
    (by positivity) hinj
  have hγ : ∀ t ∈ Icc (0 : ℝ) (2 * δ), (γ t).1 = Pi.single v (1 - t) + Pi.single w t :=
    fun t ht => edgePoint_val (hab := hvw) (h := hf) ht.1 (hδ t ht).2.le
  have hgt : ∀ t ∈ Ioc (0 : ℝ) (2 * δ), μ (g t) = .bulk r := fun t ht => Mark.eq_bulk <| by
    rw [← Option.some_inj, ← φ.labelAt_eq, e.labelAt_eq, labelAt,
      support_edgePoint ht.1 (hδ t ⟨ht.1.le, ht.2⟩).2, hl]
  -- a frame of the edge between two of its points
  set p : Fin 2 → K.Space := ![γ δ, γ (2 * δ)]
  have hp0 : (p 0).1 = Pi.single v (1 - δ) + Pi.single w δ := hγ δ ⟨hδ0.le, by linarith⟩
  have hp1 : (p 1).1 = Pi.single v (1 - 2 * δ) + Pi.single w (2 * δ) :=
    hγ (2 * δ) ⟨by positivity, le_rfl⟩
  have hd : frameDet {v, w} (Finset.card_pair hvw) (fun a => (p a).1) =
      (if v < w then 1 else -1) * δ := by
    rw [frameDet_pair hvw, hp0, hp1]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hvw, Pi.single_eq_of_ne hvw.symm]
    ring
  have hps : ∀ a, K.support (p a).1 = {v, w} := fun a => by
    fin_cases a
    · exact support_edgePoint (hab := hvw) (h := hf) hδ0 (hδ δ ⟨hδ0.le, by linarith⟩).2
    · exact support_edgePoint (hab := hvw) (h := hf) (by positivity)
        (hδ (2 * δ) ⟨by positivity, le_rfl⟩).2
  obtain ⟨W, q, y, hW, hq, hy, h⟩ := φ.exists_frame_comp e (k := 1) (Finset.card_pair hvw) hT p hps
    (by rw [hd]; split_ifs <;> simp [hδ0.ne'])
  have hW0 : ∀ i, (W i).1 0 = 1 - (W i).1 1 := fun i => by
    have := (W i).2.2
    rw [Fin.sum_univ_two] at this
    linarith
  have hW1 : ∀ i, (W i).1 1 ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨hW i 1, by linarith [hW i 0, hW0 i]⟩
  have hmem : ∀ w ∈ Ioo (0 : ℝ) 1, δ * (1 + w) ∈ Icc (0 : ℝ) (2 * δ) := fun w hw =>
    ⟨by have := hw.1; positivity, by nlinarith [hw.2]⟩
  have hqγ : ∀ i, q i = γ (δ * (1 + (W i).1 1)) := fun i => Subtype.ext (by
    rw [hq, hγ _ (hmem _ (hW1 i)), Fin.sum_univ_two, hp0, hp1, hW0]
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring)
  set a := (W 0).1 1
  set b := (W 1).1 1
  have hyγ : y = γ (δ * (1 + (a + b) / 2)) := Subtype.ext (by
    rw [hy, hγ _ (hmem _ ⟨by linarith [(hW1 0).1, (hW1 1).1], by linarith [(hW1 0).2, (hW1 1).2]⟩),
      Fin.sum_univ_two, hqγ, hqγ, hγ _ (hmem _ (hW1 0)), hγ _ (hmem _ (hW1 1))]
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring)
  have hy0 : δ * (1 + (a + b) / 2) ∈ Ioc (0 : ℝ) (2 * δ) := by
    have h0 := hW1 0
    have h1 := hW1 1
    exact ⟨mul_pos hδ0 (by linarith [h0.1, h1.1]), by nlinarith [h0.2, h1.2]⟩
  have hdet : (Matrix.of fun i j => (W i).1 j).det = b - a := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, hW0]
    ring
  have hlin : ∀ i, g (δ * (1 + (W i).1 1)) 1 = g 0 1 ∧ g (δ * (1 + (W i).1 1)) 2 = g 0 2 :=
    fun i => ⟨(hline _ (hmem _ (hW1 i))).1, (hline _ (hmem _ (hW1 i))).2.1⟩
  have hdiff : g (δ * (1 + b)) - g (δ * (1 + a)) =
      (g (δ * (1 + b)) 0 - g (δ * (1 + a)) 0) • Pi.single 0 1 := by
    funext i
    fin_cases i
    · simp
    · simp [(hlin 0).1, (hlin 1).1, a, b]
    · simp [(hlin 0).2, (hlin 1).2, a, b]
  have hν := (hline _ ⟨hy0.1.le, hy0.2⟩).2.2
  have hμ := hgt _ hy0
  rw [hd, hdet] at h
  have hval : (μ (φ.toHomeomorph (e.toHomeomorph y)).1).orientValue
      ((List.ofFn fun a : Fin 1 => (φ.toHomeomorph (e.toHomeomorph (q a.succ))).1 -
        (φ.toHomeomorph (e.toHomeomorph (q 0))).1) ++ ν (φ.toHomeomorph (e.toHomeomorph y)).1) =
      (g (δ * (1 + b)) 0 - g (δ * (1 + a)) 0) * (Matrix.of ![Pi.single 0 1, n₁, n₂]).det := by
    have hofn : (List.ofFn fun a : Fin 1 => (φ.toHomeomorph (e.toHomeomorph (q a.succ))).1 -
        (φ.toHomeomorph (e.toHomeomorph (q 0))).1) = [g (δ * (1 + b)) - g (δ * (1 + a))] := by
      simp [List.ofFn_succ, hqγ, hg, a, b]
    rw [hofn, hyγ]
    change (μ (g _)).orientValue ([_] ++ ν (g _)) = _
    rw [hμ, hν, hdiff]
    simp [Mark.orientValue, Matrix.det_fin_three]
    ring
  rw [hval] at h
  refine ⟨g (2 * δ), ⟨(hδ _ ⟨by positivity, le_rfl⟩).1, hgP _⟩, hgt _ ⟨by positivity, le_rfl⟩, ?_⟩
  set o : ℝ := ((K.orient {v, w} : ℤ) : ℝ) * if v < w then 1 else -1
  set D := (Matrix.of ![Pi.single 0 1, n₁, n₂]).det
  have ha := hmem _ (hW1 0)
  have hb := hmem _ (hW1 1)
  have h' : 0 < o * D * (δ * ((b - a) * (g (δ * (1 + b)) 0 - g (δ * (1 + a)) 0))) := by
    refine lt_of_lt_of_eq h ?_
    simp only [o]
    ring
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * δ) := ⟨le_rfl, by positivity⟩
  have h2 : 2 * δ ∈ Icc 0 (2 * δ) := ⟨by positivity, le_rfl⟩
  rcases hmono with hm | hm
  · have hm0 : 0 ≤ (b - a) * (g (δ * (1 + b)) 0 - g (δ * (1 + a)) 0) := by
      rcases le_total a b with hab | hab
      · exact mul_nonneg (sub_nonneg.2 hab)
          (sub_nonneg.2 (hm.monotoneOn ha hb (by gcongr)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hab)
          (sub_nonpos.2 (hm.monotoneOn hb ha (by gcongr)))
    have := mul_pos (pos_of_mul_pos_left h' (mul_nonneg hδ0.le hm0))
      (sub_pos.2 (hm h0 h2 (by positivity)))
    refine lt_of_lt_of_eq this ?_
    simp only [Function.comp_apply]
    ring
  · have hm0 : 0 ≤ (b - a) * (g (δ * (1 + a)) 0 - g (δ * (1 + b)) 0) := by
      rcases le_total a b with hab | hab
      · exact mul_nonneg (sub_nonneg.2 hab)
          (sub_nonneg.2 (hm.antitoneOn ha hb (by gcongr)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hab)
          (sub_nonpos.2 (hm.antitoneOn hb ha (by gcongr)))
    have h'' : 0 < -(o * D) * (δ * ((b - a) * (g (δ * (1 + a)) 0 - g (δ * (1 + b)) 0))) := by
      refine lt_of_lt_of_eq h' ?_
      ring
    have := mul_pos (pos_of_mul_pos_left h'' (mul_nonneg hδ0.le hm0))
      (sub_pos.2 (hm h0 h2 (by positivity)))
    refine lt_of_lt_of_eq this ?_
    simp only [Function.comp_apply]
    ring

/-- Every picture of the sphere around a surface has a negative point in its source and a positive
one in its target. -/
theorem exists_source_target {S : StratifiedComplex L 3} {a b : L 3}
    (hS : Class.mk S = Class.mk (twoPointSphere a b)) (φ : S.PictureIso P μ ν) :
    (∃ q ∈ P, μ q = .bulk a ∧ (μ q).orientValue (ν q) < 0) ∧
      ∃ q ∈ P, μ q = .bulk b ∧ 0 < (μ q).orientValue (ν q) := by
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 hS.symm
  have key : ∀ (v : ℕ) (r : L 3), (twoPointSphere a b).label {v} = some ⟨3, r⟩ →
      ∃ q ∈ P, μ q = .bulk r ∧
        0 < (((twoPointSphere a b).orient {v} : ℤ) : ℝ) * (μ q).orientValue (ν q) := by
    intro v r hv
    have hface : {v} ∈ (twoPointSphere a b).faces := mem_faces.2 (by rw [hv]; rfl)
    obtain ⟨x, hx⟩ := exists_support_eq hface
    refine ⟨_, (φ.toHomeomorph (e.toHomeomorph x)).2, Mark.eq_bulk ?_,
      φ.orientValue_pos e ⟨_, hv, by simp⟩ x hx⟩
    rw [← Option.some_inj, ← φ.labelAt_eq, e.labelAt_eq, labelAt, hx, hv]
  obtain ⟨q, hq, hqa, h⟩ := key 0 a (by simp [twoPointSphere])
  obtain ⟨q', hq', hqb, h'⟩ := key 1 b (by simp [twoPointSphere])
  exact ⟨⟨q, hq, hqa, by simpa [twoPointSphere] using h⟩,
    ⟨q', hq', hqb, by simpa [twoPointSphere] using h'⟩⟩

/-- Every picture of the sphere around a line has all its walls, each with its sign, and next to
it the region that follows it along the orientation. -/
theorem exists_wall {S : StratifiedComplex L 2} {n : ℕ} {wall : Fin n → L 2 × ℤˣ}
    {region : ℕ → L 3} (hS : Class.mk S = Class.mk (circleSphere wall region))
    (φ : S.PictureIso P μ ν) (i : Fin n) :
    ∃ q ∈ P, (μ q).stratum = ⟨2, (wall i).1⟩ ∧
      0 < (((wall i).2 : ℤ) : ℝ) * (μ q).orientValue (ν q) ∧
      ∀ U ∈ 𝓝 q, ∀ n₁ n₂, (∀ p ∈ U ∩ P, p 1 = q 1 ∧ p 2 = q 2 ∧ ν p = [n₁, n₂]) →
        ∃ p ∈ U ∩ P, μ p = .bulk (region i) ∧
          0 < (p 0 - q 0) * (Matrix.of ![Pi.single 0 1, n₁, n₂]).det := by
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 hS.symm
  have hi := i.isLt
  have hsize : circleSize n = 3 * n := circleSize_eq i.pos
  have hlt : 3 * (i : ℕ) < circleSize n := by omega
  have hdiv : 3 * (i : ℕ) / 3 < n ∧ 3 * (i : ℕ) % 3 = 0 := ⟨by omega, by omega⟩
  have hi' : (⟨3 * (i : ℕ) / 3, hdiv.1⟩ : Fin n) = i := Fin.ext (by simp)
  have hl : (circleSphere wall region).label {3 * (i : ℕ)} = some ⟨2, (wall i).1⟩ := by
    refine (circleLabel_singleton wall region hlt).trans ?_
    rw [circleVertexLabel, dif_pos hdiv, hi']
  have ho : (circleSphere wall region).orient {3 * (i : ℕ)} = (wall i).2 := by
    rw [isTop_circleSphere_wall wall region hlt hdiv, hi']
  have hmod : (3 * (i : ℕ) + 1) % circleSize n = 3 * i + 1 := Nat.mod_eq_of_lt (by omega)
  have hel := circleLabel_edge wall region hlt
  have heo := orient_circleSphere_edge wall region hlt
  rw [hmod] at hel heo
  rw [Nat.mul_div_cancel_left _ (by norm_num)] at hel
  rw [if_pos (Nat.lt_succ_self _)] at heo
  have hne : 3 * (i : ℕ) ≠ 3 * i + 1 := by omega
  obtain ⟨x, hx⟩ := exists_support_eq
    (mem_faces.2 (show ((circleSphere wall region).label {3 * (i : ℕ)}).isSome by rw [hl]; rfl))
  refine ⟨_, (φ.toHomeomorph (e.toHomeomorph x)).2, ?_, ?_, fun U hU n₁ n₂ hP => ?_⟩
  · rw [← Option.some_inj, ← φ.labelAt_eq, e.labelAt_eq, labelAt, hx, hl]
  · have := φ.orientValue_pos e ⟨_, hl, by simp⟩ x hx
    rwa [ho] at this
  · obtain ⟨p, hp, hμ, h⟩ := φ.exists_side e hne ⟨_, hel, by rw [Finset.card_pair hne]; rfl⟩ hel x
      (eq_single_of_support_subset_singleton x hx.le) hU hP
    refine ⟨p, hp, hμ, ?_⟩
    rw [heo] at h
    simpa using h

/-- On the boundary of the middle square, with its outward normal followed by the last unit vector,
the region after a wall on the side `1` of the middle coordinate lies at larger first coordinate. -/
theorem exists_wall_side {S : StratifiedComplex L 2} {n : ℕ} {wall : Fin n → L 2 × ℤˣ}
    {region : ℕ → L 3} (hS : Class.mk S = Class.mk (circleSphere wall region))
    (φ : S.PictureIso {q | q 2 = 1 / 2 ∧ (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧
      (q 0 = 0 ∨ q 0 = 1 ∨ q 1 = 0 ∨ q 1 = 1)} μ fun q => [cubeOutward q, Pi.single 2 1])
    (i : Fin n) :
    ∃ q : Fin 3 → ℝ, q 0 ∈ Icc (0 : ℝ) 1 ∧ (μ q).stratum = ⟨2, (wall i).1⟩ ∧
      (q 1 = 1 → q 0 ∈ Ioo (0 : ℝ) 1 → ∀ b > q 0, ∃ p : Fin 3 → ℝ,
        p 0 ∈ Ioo (q 0) b ∧ p 1 = 1 ∧ μ p = .bulk (region i)) := by
  obtain ⟨q, ⟨h2, hq, -⟩, hqs, -, h⟩ := exists_wall hS φ i
  refine ⟨q, hq 0, hqs, fun h1 h0 b hb => ?_⟩
  have hU : {p : Fin 3 → ℝ | p 0 ∈ Ioo 0 (min b 1) ∧ 0 < p 1} ∈ 𝓝 q :=
    ((isOpen_Ioo.preimage (continuous_apply 0)).inter
      (isOpen_Ioi.preimage (continuous_apply 1))).mem_nhds
      ⟨⟨h0.1, lt_min hb h0.2⟩, by simp [h1]⟩
  have hline : ∀ p ∈ {p : Fin 3 → ℝ | p 0 ∈ Ioo 0 (min b 1) ∧ 0 < p 1} ∩
      {q | q 2 = 1 / 2 ∧ (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ (q 0 = 0 ∨ q 0 = 1 ∨ q 1 = 0 ∨ q 1 = 1)},
      p 1 = 1 ∧ p 2 = 1 / 2 := by
    rintro p ⟨⟨hp0, hp1⟩, hp2, -, h | h | h | h⟩
    · exact absurd h hp0.1.ne'
    · exact absurd h (hp0.2.trans_le (min_le_right _ _)).ne
    · exact absurd h hp1.ne'
    · exact ⟨h, hp2⟩
  obtain ⟨p, hp, hμ, hs⟩ := h _ hU (Pi.single 1 1) (Pi.single 2 1) fun p hp => by
    obtain ⟨hp1, hp2⟩ := hline p hp
    refine ⟨hp1.trans h1.symm, hp2.trans h2.symm, ?_⟩
    norm_num [cubeOutward, hp1, hp2]
  have hdet : (Matrix.of ![Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1, Pi.single 2 1]).det = 1 := by
    simp [Matrix.det_fin_three]
  rw [hdet, mul_one, sub_pos] at hs
  exact ⟨p, ⟨hs, hp.1.1.2.trans_le (min_le_left _ _)⟩, (hline p hp).1, hμ⟩

end DefectTQFT.StratifiedComplex.PictureIso

end
