/-
The sign of a line at the outgoing end of a bordism.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.FurtherTheory.DefectData.ChartSigns

/-!
# Lines that leave a bordism

In the outgoing end of a bordism a line ends in a point whose sign is that of the direction in which
the line leaves. A line that is vertical near its end leaves with its sign as a rising line if it
ends at the top, and with the opposite sign if it ends at the bottom.

## Main results

* `FurtherTheory.orient_leaving`: the sign of an edge that falls or rises from its first vertex.
* `FurtherTheory.orient_outgoing`: the sign of the end of a line that is vertical there.
-/

noncomputable section

open Set DefectTQFT DefectTQFT.StratifiedComplex Topology

namespace FurtherTheory

universe u

/-- Where lines are vertical near a point, an edge that starts at this point and falls from it for
`τ = 1`, or rises for `τ = -1`, is positive in the direction away from the point exactly if `τ` and
the sign of the line are opposite. -/
theorem orient_leaving {L : Fin 4 → Type u} {S : StratifiedComplex L 0} {P : Set (Fin 3 → ℝ)}
    {μ : (Fin 3 → ℝ) → Mark L} (φ : S.PictureIso P μ fun _ => []) {v w : ℕ} (hvw : v ≠ w) {l : L 1}
    (hl : S.label {v, w} = some ⟨1, l⟩) {x : S.Space} (hx : x.1 = Pi.single v 1) {σ τ : ℤˣ}
    {U : Set (Fin 3 → ℝ)} (hU : U ∈ 𝓝 (φ.toHomeomorph x).1)
    (hP : ∀ p ∈ U ∩ P, (μ p).stratum = ⟨1, l⟩ → p 0 = (φ.toHomeomorph x).1 0 ∧
      p 1 = (φ.toHomeomorph x).1 1 ∧ μ p = .line l σ)
    (htop : ∀ p ∈ U ∩ P, ((τ : ℤ) : ℝ) * p 2 ≤ ((τ : ℤ) : ℝ) * (φ.toHomeomorph x).1 2) :
    S.orient {v, w} * (if v < w then 1 else -1) = -(τ * σ) := by
  have hT : S.IsTop {v, w} := ⟨_, hl, by rw [Finset.card_pair hvw]; rfl⟩
  have hf := hT.mem_faces
  set γ : ℝ → S.Space := edgePoint hvw hf
  set g : ℝ → Fin 3 → ℝ := fun t => (φ.toHomeomorph (γ t)).1 with hg
  have hgc : Continuous g := continuous_subtype_val.comp
    (φ.toHomeomorph.continuous.comp continuous_edgePoint)
  have hx0 : γ 0 = x := Subtype.ext (edgePoint_zero.trans hx.symm)
  have hg0 : g 0 = (φ.toHomeomorph x).1 := by rw [hg, ← hx0]
  rw [← hg0] at hP htop hU
  have hgP : ∀ t, g t ∈ P := fun t => (φ.toHomeomorph _).2
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) (2 * δ), g t ∈ U ∧ t < 1 := by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hgc.continuousAt.preimage_mem_nhds hU)
    refine ⟨min (ε / 4) (1 / 4), by positivity, fun t ht => ⟨hb ?_, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left (ε / 4) (1 / 4)]
    · linarith [ht.2, min_le_right (ε / 4) (1 / 4)]
  have hgt : ∀ t ∈ Ioc (0 : ℝ) (2 * δ), g t 0 = g 0 0 ∧ g t 1 = g 0 1 ∧ μ (g t) = .line l σ :=
    fun t ht => hP _ ⟨(hδ t ⟨ht.1.le, ht.2⟩).1, hgP t⟩ <| by
      rw [← Option.some_inj, ← φ.labelAt_eq, labelAt,
        support_edgePoint ht.1 (hδ t ⟨ht.1.le, ht.2⟩).2, hl]
  have hline : ∀ t ∈ Icc (0 : ℝ) (2 * δ), g t 0 = g 0 0 ∧ g t 1 = g 0 1 := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · exact ⟨rfl, rfl⟩
    · exact ⟨(hgt t ⟨h, ht.2⟩).1, (hgt t ⟨h, ht.2⟩).2.1⟩
  have hinj : InjOn (fun t => ((τ : ℤ) : ℝ) * g t 2) (Icc 0 (2 * δ)) := fun t ht t' ht' h => by
    refine injOn_edgePoint (hab := hvw) (h := hf) ⟨ht.1, (hδ t ht).2.le⟩ ⟨ht'.1, (hδ t' ht').2.le⟩
      (φ.toHomeomorph.injective (Subtype.ext (funext fun i => ?_)))
    fin_cases i
    · exact (hline t ht).1.trans (hline t' ht').1.symm
    · exact (hline t ht).2.trans (hline t' ht').2.symm
    · exact mul_left_cancel₀ (by rcases Int.units_eq_one_or τ with e | e <;> simp [e]) h
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * δ) := ⟨le_rfl, by positivity⟩
  have h2 : 2 * δ ∈ Icc (0 : ℝ) (2 * δ) := ⟨by positivity, le_rfl⟩
  have hanti : StrictAntiOn (fun t => ((τ : ℤ) : ℝ) * g t 2) (Icc 0 (2 * δ)) :=
    ((continuous_const.mul ((continuous_apply 2).comp hgc)).continuousOn.strictMonoOn_of_injOn_Icc'
      (by positivity) hinj).resolve_left fun h => absurd (h h0 h2 (by positivity))
        (not_lt.2 (htop _ ⟨(hδ _ h2).1, hgP _⟩))
  have hmem : ∀ b ∈ Ioo (0 : ℝ) 1, δ * (1 + b) ∈ Ioc (0 : ℝ) (2 * δ) := fun b hb =>
    ⟨by have := hb.1; positivity, by nlinarith [hb.2]⟩
  have hγ : ∀ t ∈ Icc (0 : ℝ) (2 * δ), (γ t).1 = Pi.single v (1 - t) + Pi.single w t :=
    fun t ht => edgePoint_val (hab := hvw) (h := hf) ht.1 (hδ t ht).2.le
  -- a frame of the edge between two of its points
  set p : Fin 2 → S.Space := ![γ δ, γ (2 * δ)]
  have hp0 : (p 0).1 = Pi.single v (1 - δ) + Pi.single w δ := hγ δ ⟨hδ0.le, by linarith⟩
  have hp1 : (p 1).1 = Pi.single v (1 - 2 * δ) + Pi.single w (2 * δ) := hγ (2 * δ) h2
  have hd : frameDet {v, w} (Finset.card_pair hvw) (fun a => (p a).1) =
      (if v < w then 1 else -1) * δ := by
    rw [frameDet_pair hvw, hp0, hp1]
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hvw, Pi.single_eq_of_ne hvw.symm]
    ring
  have hps : ∀ a, S.support (p a).1 = {v, w} := fun a => by
    fin_cases a
    · exact support_edgePoint (hab := hvw) (h := hf) hδ0 (hδ δ ⟨hδ0.le, by linarith⟩).2
    · exact support_edgePoint (hab := hvw) (h := hf) (by positivity) (hδ (2 * δ) h2).2
  obtain ⟨W, q, y, hW, hq, hy, h⟩ := φ.exists_frame_comp (.refl S) (k := 1) (Finset.card_pair hvw) hT p
    hps (by rw [hd]; split_ifs <;> simp [hδ0.ne'])
  have hW0 : ∀ i, (W i).1 0 = 1 - (W i).1 1 := fun i => by
    have := (W i).2.2
    rw [Fin.sum_univ_two] at this
    linarith
  have hW1 : ∀ i, (W i).1 1 ∈ Ioo (0 : ℝ) 1 := fun i => ⟨hW i 1, by linarith [hW i 0, hW0 i]⟩
  have hqγ : ∀ i, q i = γ (δ * (1 + (W i).1 1)) := fun i => Subtype.ext (by
    rw [hq, hγ _ (Ioc_subset_Icc_self (hmem _ (hW1 i))), Fin.sum_univ_two, hp0, hp1, hW0]
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring)
  set a := (W 0).1 1
  set b := (W 1).1 1
  have hab : (a + b) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(hW1 0).1, (hW1 1).1], by linarith [(hW1 0).2, (hW1 1).2]⟩
  have hyγ : y = γ (δ * (1 + (a + b) / 2)) := Subtype.ext (by
    rw [hy, hγ _ (Ioc_subset_Icc_self (hmem _ hab)), Fin.sum_univ_two, hqγ, hqγ,
      hγ _ (Ioc_subset_Icc_self (hmem _ (hW1 0))), hγ _ (Ioc_subset_Icc_self (hmem _ (hW1 1)))]
    funext u
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring)
  have hdet : (Matrix.of fun i j => (W i).1 j).det = b - a := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, hW0]
    ring
  have hμ : μ (g (δ * (1 + (a + b) / 2))) = .line l σ := (hgt _ (hmem _ hab)).2.2
  rw [hd, hdet, hyγ] at h
  have hval : (μ (g (δ * (1 + (a + b) / 2)))).orientValue
      ((List.ofFn fun i : Fin 1 =>
        (φ.toHomeomorph (q i.succ)).1 - (φ.toHomeomorph (q 0)).1) ++ []) =
      ((σ : ℤ) : ℝ) * (g (δ * (1 + b)) 2 - g (δ * (1 + a)) 2) := by
    rw [hμ]
    simp [List.ofFn_succ, hqγ, hg, a, b, Mark.orientValue]
  have h' : 0 < ((S.orient {v, w} : ℤ) : ℝ) * ((b - a) * ((if v < w then 1 else -1) * δ)) *
      (((σ : ℤ) : ℝ) * (g (δ * (1 + b)) 2 - g (δ * (1 + a)) 2)) := hval ▸ h
  have hle : (b - a) * (((τ : ℤ) : ℝ) * (g (δ * (1 + b)) 2 - g (δ * (1 + a)) 2)) ≤ 0 := by
    have ha := Ioc_subset_Icc_self (hmem _ (hW1 0))
    have hb := Ioc_subset_Icc_self (hmem _ (hW1 1))
    rw [mul_sub]
    rcases le_total a b with h0 | h0
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h0)
        (sub_nonpos.2 (hanti.antitoneOn ha hb (by gcongr)))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h0)
        (sub_nonneg.2 (hanti.antitoneOn hb ha (by gcongr)))
  set d := (b - a) * (g (δ * (1 + b)) 2 - g (δ * (1 + a)) 2)
  have hle' : ((τ : ℤ) : ℝ) * d ≤ 0 := by
    refine le_of_eq_of_le ?_ hle
    simp only [d]; ring
  have h'' : 0 < ((S.orient {v, w} : ℤ) : ℝ) * (if v < w then 1 else -1) * ((σ : ℤ) : ℝ) * (δ * d) := by
    refine lt_of_lt_of_eq h' ?_
    simp only [d]; ring
  rcases Int.units_eq_one_or (S.orient {v, w}) with e1 | e1 <;>
    rcases Int.units_eq_one_or σ with e2 | e2 <;> rcases Int.units_eq_one_or τ with e4 | e4 <;>
    split_ifs at h'' ⊢ with e3 <;> simp only [e1, e2, e4] at h'' hle' ⊢ <;>
    first | rfl | (push_cast at h'' hle'; nlinarith)

/-- A line that is vertical near the place where it leaves a bordism ends in a point with its sign
if this is a highest place, and with the opposite sign if it is a lowest one. -/
theorem orient_outgoing {D : DefectTQFT.DefectData.{u} 3} {M N : DefectObj D}
    (W : DefectBordism M N) {P : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label}
    (φ : W.complex.PictureIso P μ fun _ => []) {v : ℕ} {l : D.Label 1}
    (hl : N.complex.label {v} = some ⟨1, l⟩) {x : N.complex.Space} (hx : x.1 = Pi.single v 1)
    {y : W.complex.Space} (hy : y.1 = markPoint W.outMap (N.complex.support x.1) x.1) {σ τ : ℤˣ}
    {U : Set (Fin 3 → ℝ)} (hU : U ∈ 𝓝 (φ.toHomeomorph y).1)
    (hP : ∀ p ∈ U ∩ P, (μ p).stratum = ⟨1, l⟩ → p 0 = (φ.toHomeomorph y).1 0 ∧
      p 1 = (φ.toHomeomorph y).1 1 ∧ μ p = .line l σ)
    (htop : ∀ p ∈ U ∩ P, ((τ : ℤ) : ℝ) * p 2 ≤ ((τ : ℤ) : ℝ) * (φ.toHomeomorph y).1 2) :
    N.complex.orient {v} = τ * σ := by
  have hv : {v} ∈ N.complex.faces := mem_faces.2 (by rw [hl]; rfl)
  have hs : N.complex.support x.1 = {v} := by
    ext w
    rw [← ne_zero_iff_mem_support, hx, Finset.mem_singleton, Pi.single_apply]
    simp
  have hy' : y.1 = Pi.single (W.outMap v) 1 := by
    funext w
    rw [hy, hs, markPoint, Finset.filter_singleton, hx]
    split_ifs with h
    · simp [← h]
    · rw [Finset.sum_empty, Pi.single_eq_of_ne (Ne.symm h)]
  obtain ⟨e, -⟩ := W.cone_out v hv
  obtain ⟨ψ, -, -, hsurj, ho⟩ := e.exists_point_map (x := ⟨1, l⟩) rfl
  obtain ⟨a, ha, ha0⟩ := hsurj 0 (by simpa [endCone] using hl)
  have haf : {a} ∈ (W.complex.link (W.outMap v)).faces := mem_faces.2 (by rw [ha]; rfl)
  have hva : W.outMap v ≠ a := fun h => (mem_faces_link.1 haf).1 (by simp [h])
  have h := orient_leaving φ hva ((label_link_of_mem haf).symm.trans ha) hy' hU hP htop
  have h' := ho a ha
  rw [ha0, orient_link ⟨_, ha, rfl⟩] at h'
  have h0 : (N.complex.endCone v 1).orient {0} = N.complex.orient {v} := by
    simp [endCone, topOrient, hl, shuffleSign]
  rw [← h0, h', shuffleSign_singleton_right, ← neg_neg (τ * σ), ← h]
  split_ifs with h1 <;> simp [Finset.filter_singleton, h1]

end FurtherTheory

end
