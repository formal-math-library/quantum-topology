/-
The moving tubes of a family of fields with one cut and fixed germs at the zeros.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.FieldBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Guard
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldChain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.FamilyFlow

/-!
# A family of fields without slides

A smooth family of pseudo-gradients with common cuts and fixed germs at the zeros of index two,
none of which has an orbit from a zero of index at least two to another of index two, has common
boxes, and narrow sides of these cross the cut in moving tubes.  So the ends have nodes with one
cut which differ by an isotopy of the tubes, and the family is one step between generic fields.

## Main results

* `HandleCalculus.Cerf.exists_common_boxes`: boxes common to all members;
* `HandleCalculus.Cerf.exists_movingTubes`: uniformly narrow tubes;
* `HandleCalculus.Cerf.exists_isFieldFamily`: the family is one step and the nodes are isotopic.
-/

noncomputable section

open Set Filter Metric Function Real Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M}
  {h k : M → ℝ} {m : ℕ} {c : Fin m → ℂ × ℂ → M}

/-- Smoothness of a family of sections in both variables gives a smooth family of fields. -/
theorem isSmoothFieldFamily_of_contMDiff
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
      fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 4) M)) :
    IsSmoothFieldFamily W :=
  (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 4) (M := ℝ) (M' := M)
    (n := ∞)).comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp
      contMDiff_fst).prodMk hW)

variable [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
/-- Fields which agree near the zeros of index two of the first have common boxes there. -/
theorem exists_common_boxes {J : Set ℝ}
    (hW : ∀ u, ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, W u x⟩ : TangentBundle (𝓡 4) M))
    (hψ : ∀ u, IsFlowOf (ψ u) (W u)) (hfin : {p | IsLinearZero (W 0) p 2}.Finite)
    (hnear : ∀ p, IsLinearZero (W 0) p 2 → ∀ᶠ x in 𝓝 p, ∀ u ∈ J, W u x = W 0 x) :
    ∃ (m : ℕ) (c : Fin m → ℂ × ℂ → M), (∀ u ∈ J, ∀ i, IsFlowBox (ψ u) (c i)) ∧
      (∀ i, IsFlowBox (ψ 0) (c i)) ∧
      (Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)) ∧
      ∀ p, IsLinearZero (W 0) p 2 ↔ ∃ i, c i 0 = p := by
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  obtain ⟨m, e⟩ := Finite.exists_equiv_fin {p | IsLinearZero (W 0) p 2} (h := hfin.to_subtype)
  obtain ⟨e⟩ := e
  choose c hc hc0 hcU using fun i => exists_isFlowBox (hW 0) (hψ 0) (e.symm i).2
    (inter_mem ((hU _).2.mem_nhds (hU (e.symm i).1).1) (hnear _ (e.symm i).2))
  refine ⟨m, c, fun u hu i => ⟨(hc i).isLocalDiffeomorphAt, (hc i).injOn, fun q hq t ht => ?_⟩,
    hc, fun i j hij => (hdis (e.symm i).2 (e.symm j).2
      fun h => hij (e.symm.injective (Subtype.ext h))).mono
      ((hcU i).trans inter_subset_left) ((hcU j).trans inter_subset_left), fun p => ?_⟩
  · refine (flow_eq_of_segment (hψ 0) (hψ u) (hW u) fun s hs => ?_).trans
      ((hc i).flow_eq q hq t ht)
    have hmem : boxFlow s q ∈ (boxDomain : Set (ℂ × ℂ)) := by
      obtain ⟨h1, h2⟩ := hq
      obtain ⟨h3, h4⟩ := ht
      simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp] at h3 h4
      refine ⟨?_, ?_⟩ <;> simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      · rcases min_choice 0 t with h | h <;> have hle := h ▸ hs.1
        · exact (mul_le_of_le_one_left (norm_nonneg _)
            (exp_le_one_iff.2 (by linarith))).trans_lt h1
        · exact (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith))
            (norm_nonneg _)).trans_lt h3
      · rcases max_choice 0 t with h | h <;> have hle := h ▸ hs.2
        · exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 hle)).trans_lt h2
        · exact (mul_le_mul_of_nonneg_right (exp_le_exp.2 hle) (norm_nonneg _)).trans_lt h4
    rw [(hc i).flow_eq q hq s hmem]
    exact (hcU i (mem_image_of_mem _ hmem)).2 u hu
  · refine ⟨fun hp => ⟨e ⟨p, hp⟩, by rw [hc0, e.symm_apply_apply]⟩, ?_⟩
    rintro ⟨i, rfl⟩
    rw [hc0]
    exact (e.symm i).2

omit [CompactSpace M] in
/-- Common boxes with crossed circles are, uniformly narrowed, boxes of nodes with the one cut
whose tubes hold the points of the level running to index two. -/
theorem exists_movingTubes
    (hψs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 4))) (𝓡 4) ∞
      fun q : ℝ × ℝ × M => ψ q.1 q.2.1 q.2.2)
    (hWs : ∀ u, ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, W u x⟩ : TangentBundle (𝓡 4) M))
    (hψ : ∀ u, IsFlowOf (ψ u) (W u)) (hh : ∀ u, IsFlowCut (W u) h) {J : Set ℝ} (hJ : IsCompact J)
    (hlin : ∀ u ∈ J, ∀ p, W u p = 0 → ∃ i, IsLinearZero (W u) p i)
    (hneg : ∀ u ∈ J, ∀ p i, IsLinearZero (W u) p i → (h p < 0 ↔ i ≤ 1))
    (hc : ∀ u i, IsFlowBox (ψ u) (c i))
    (hdis : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain))
    (hcen : ∀ u ∈ J, ∀ p, IsLinearZero (W u) p 2 ↔ ∃ i, c i 0 = p)
    (hcore : ∀ u ∈ J, ∀ i (a : ℂ), ‖a‖ = 1 → c i (a, 0) ∈ IsFlowCut.crossed (ψ u) h) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u ∈ J,
      IsFieldNode (W u) (ψ u) ⟨h, m, fun i => sideTube (ψ u) h fun p => c i (p.1, δ • p.2)⟩ ∧
      (∀ i, IsCrossedSide (ψ u) h fun p => c i (p.1, δ • p.2)) ∧
      twoSet (W u) (ψ u) h ⊆ ⋃ i,
        sideTube (ψ u) h (fun p => c i (p.1, δ • p.2)) '' (univ ×ˢ ball (0 : ℂ) 1) := by
  obtain ⟨δ, hδ, hδ1, hcr, honce⟩ := exists_good_scale_family hψs hh hψ hJ hc hdis hcore
  refine ⟨δ, hδ, hδ1, fun u hu => ?_⟩
  set c' : Fin m → ℂ × ℂ → M := fun i p => c i (p.1, δ • p.2)
  have hlt : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖δ • q.2‖ < δ := fun q hq => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ hq
  have hc' : ∀ i, IsFlowBox (ψ u) (c' i) := fun i => isFlowBox_scale (hc u i) hδ hδ1
  have hs : ∀ i, IsCrossedSide (ψ u) h (c' i) := fun i q h1 h2 =>
    hcr u hu i (q.1, δ • q.2) h1 (hlt q h2)
  have hT := isTubeSystem_sideTube (hh u) (hψ u) hc' hs fun i j q q' h1 h2 h1' h2' t ht => by
    obtain ⟨hij, e⟩ := honce u hu i j (q.1, δ • q.2) (q'.1, δ • q'.2) h1 (hlt q h2) h1'
      (hlt q' h2') t ht
    simp only [Prod.mk.injEq] at e
    exact ⟨hij, Prod.ext e.1 (smul_right_injective ℂ hδ.ne' e.2)⟩
  have hcen' : ∀ p, IsLinearZero (W u) p 2 ↔ ∃ i, c' i 0 = p := fun p => by
    simpa [c', Prod.mk_zero_zero] using hcen u hu p
  refine ⟨isFieldNode_of_boxes (hWs u) (hψ u) (hlin u hu) (hh u) (hneg u hu) hT hc'
    (fun i j hij => (hdis hij).mono ?_ ?_) hcen' (fun i s w => ⟨_, rfl⟩), hs, ?_⟩
  iterate 2
    rintro _ ⟨q, hq, rfl⟩
    refine mem_image_of_mem (c _) ⟨hq.1, ?_⟩
    show ‖δ • q.2‖ < 2
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ1).trans_lt hq.2
  rintro x ⟨hx, q, hq, htop⟩
  obtain ⟨i, rfl⟩ := (hcen' q).1 hq
  obtain ⟨t, a, ha, ht⟩ := (hc' i).exists_flow_eq_fst (hψ u) htop
  have hne : a ≠ 0 := by
    rintro rfl
    refine (hh u).ne_zero_of_field_eq_zero hq.field_eq_zero ?_
    rw [Prod.mk_zero_zero] at ht
    rw [← hx, ← (hψ u).neg_apply t x, ht,
      (hψ u).eq_self_of_field_eq_zero (hWs u) hq.field_eq_zero]
  set r := Real.log ‖a‖
  set σ : ℂ := Real.exp (-r) • a
  have hσ : ‖σ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, exp_neg, exp_log (norm_pos_iff.2 hne),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  have hflow : ψ u r (c' i (a, 0)) = c' i (σ, 0) := by
    rw [(hc' i).flow_eq (a, 0) ⟨ha, by simp⟩ r ⟨hσ.trans_lt one_lt_two, by simp⟩]
    simp [σ]
  obtain ⟨s, hs'⟩ := Complex.norm_eq_one_iff _ |>.1 hσ
  refine mem_iUnion.2 ⟨i, (s, 0), ⟨trivial, mem_ball_self one_pos⟩, ?_⟩
  show crossPoint (ψ u) h (c' i (boxSide (s, 0))) = x
  have e : c' i (boxSide (s, 0)) = ψ u (r + t) x := by
    rw [(hψ u).map_add, ht, hflow, boxSide, squash_zero, Circle.coe_exp, hs']
  rw [e, crossPoint_flow (hh u) (hψ u) ⟨0, by rwa [(hψ u).map_zero]⟩]
  exact (crossPoint_eq_of_flow_eq (hh u) (hψ u) ((hψ u).map_zero x) hx).2

/-- A smooth family of pseudo-gradients with common cuts and fixed germs at the zeros of index
two, without orbits from zeros of index at least two to zeros of index two, is after a change of
parameter a family with moving tubes; its ends have nodes with the one cut and isotopic tubes. -/
theorem exists_isFieldFamily
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
      fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 4) M))
    (hψ : ∀ u, IsFlowOf (ψ u) (W u))
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, (∃ f, IsMorseFunction (𝓡 4) f ∧ IsPseudoGradient f (W u)) ∧
      IsFlowCut (W u) h ∧ IsFlowCut (W u) k ∧
      (∀ p, W u p = 0 → ∃ i, IsLinearZero (W u) p i) ∧
      ∀ p i, (IsLinearZero (W u) p i ↔ IsLinearZero (W 0) p i) ∧
        (IsLinearZero (W u) p i → (h p < 0 ↔ i ≤ 1) ∧ (k p < 0 ↔ i ≤ 2)))
    (hnear : ∀ p, IsLinearZero (W 0) p 2 → ∀ᶠ x in 𝓝 p, ∀ u ∈ Icc (0 : ℝ) 1, W u x = W 0 x)
    (hno : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x p q i, IsLinearZero (W u) p i → 2 ≤ i →
      IsLinearZero (W u) q 2 → Tendsto (fun t => ψ u t x) atBot (𝓝 p) →
      Tendsto (fun t => ψ u t x) atTop (𝓝 q) → x = q) :
    IsFieldStep (W 0) (W 1) ∧ ∃ N N' : Node M, IsFieldNode (W 0) (ψ 0) N ∧
      IsFieldNode (W 1) (ψ 1) N' ∧ N.cut = h ∧ N'.cut = h ∧ Node.IsMove N N' := by
  set σ := Real.smoothTransition
  have hσ : ∀ u : ℝ, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hσ0 : σ 0 = 0 := smoothTransition.zero
  have hσ1 : σ 1 = 1 := smoothTransition.one
  have hW' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
      fun q : ℝ × M => (⟨q.2, W (σ q.1) q.2⟩ : TangentBundle (𝓡 4) M) :=
    hW.comp ((smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hψs := (isSmoothFieldFamily_of_contMDiff hW').contMDiff_flow fun u => hψ (σ u)
  have hWu : ∀ u, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun x => (⟨x, W u x⟩ : TangentBundle (𝓡 4) M) := fun u =>
    hW.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨⟨f, hf, hX⟩, hh0, -⟩ := hfam 0 (left_mem_Icc.2 zero_le_one)
  have hfin : {p | IsLinearZero (W 0) p 2}.Finite :=
    (hX.isLyapunovFlow hf (hψ 0)).finite.subset fun p hp => IsLinearZero.field_eq_zero hp
  obtain ⟨m, c, hc, -, hdis, hcen⟩ := exists_common_boxes hWu hψ hfin hnear
  have hcen' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, IsLinearZero (W u) p 2 ↔ ∃ i, c i 0 = p := fun u hu p =>
    ((hfam u hu).2.2.2.2 p 2).1.trans (hcen p)
  have hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i (a : ℂ), ‖a‖ = 1 →
      c i (a, 0) ∈ IsFlowCut.crossed (ψ u) h := fun u hu i a ha => by
    obtain ⟨⟨g, hg, hgX⟩, hhu, -, hl, hiff⟩ := hfam u hu
    exact box_core_crossed hgX hg (hψ u) hl hhu (fun p j hj => ((hiff p j).2 hj).1) (hno u hu)
      (hc u hu i) ((hcen' u hu _).2 ⟨i, rfl⟩) ha
  obtain ⟨δ, hδ, hδ1, htubes⟩ := exists_movingTubes (W := fun u => W (σ u))
    (ψ := fun u => ψ (σ u)) (h := h) hψs (fun u => hWu _) (fun u => hψ _)
    (fun u => (hfam _ (hσ u)).2.1) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun u _ => (hfam _ (hσ u)).2.2.2.1)
    (fun u _ p i hp => (((hfam _ (hσ u)).2.2.2.2 p i).2 hp).1) (fun u i => hc _ (hσ u) i) hdis
    (fun u _ => hcen' _ (hσ u)) fun u _ => hcore _ (hσ u)
  set H : ℝ → Fin m → ℝ × ℂ → M := fun u i =>
    sideTube (ψ (σ (σ u))) h fun p => c i (p.1, δ • p.2)
  have hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2 := fun i q => by
    have hs := (htubes (σ q.1) (hσ _)).2.1 i
    have hbox := isFlowBox_scale (hc _ (hσ (σ q.1)) i) hδ hδ1
    have hp : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ boxSide :=
      contDiff_boxSide.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
    exact (contMDiffAt_familyCrossing (W := fun u => W (σ u)) (Φ := fun u => ψ (σ u))
      (fun u => (hfam _ (hσ u)).2.1) (fun u => hψ _) hψs (hs.boxSide_mem q.2)).comp q
      ((smoothTransition.contDiff.contMDiff.contMDiffAt.comp q contMDiffAt_fst).prodMk
        (((hbox.isLocalDiffeomorphAt _ (boxSide_mem_boxDomain q.2)).contMDiffAt.comp q.2
          hp.contMDiffAt).comp q contMDiffAt_snd))
  obtain ⟨hN₀, -, -⟩ := htubes 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨hN₁, -, -⟩ := htubes 1 (right_mem_Icc.2 zero_le_one)
  simp only [hσ0] at hN₀
  simp only [hσ1] at hN₁
  set N₀ : Node M := ⟨h, m, fun i => sideTube (ψ 0) h fun p => c i (p.1, δ • p.2)⟩
  set N₁ : Node M := ⟨h, m, fun i => sideTube (ψ 1) h fun p => c i (p.1, δ • p.2)⟩
  have hHT : ∀ u, IsTubeSystem {x | h x = 0} (H u) := fun u => (htubes _ (hσ u)).1.isTubeSystem
  have hH0 : H 0 = N₀.tube := by simp only [H, hσ0]; rfl
  have hH1 : ∀ i, H 1 i = N₁.tube (Equiv.refl _ i) := fun i => by simp only [H, hσ1]; rfl
  have hgen : ∀ u ∈ Icc (0 : ℝ) 1, ∀ N, IsFieldNode (W u) (ψ u) N → IsGenericField (W u) :=
    fun u hu N hN => ⟨(hfam u hu).1, _, N, hN⟩
  have hmove : Node.IsMove N₀ N₁ := ⟨hN₀.isRegular, hN₁.isRegular,
    .inr (.inl ⟨rfl, rfl, Equiv.refl _, H, hH, hHT, hH0, hH1⟩)⟩
  refine ⟨⟨hgen 0 (left_mem_Icc.2 zero_le_one) _ hN₀, hgen 1 (right_mem_Icc.2 zero_le_one) _ hN₁,
    .inr (.inl ⟨fun u => W (σ (σ u)), ?_, by simp only [hσ0], by simp only [hσ1]⟩)⟩,
    N₀, N₁, hN₀, hN₁, rfl, rfl, hmove⟩
  refine ⟨fun u => ψ (σ (σ u)), h, k, ?_, fun u => hψ _, fun u _ => ?_,
    N₀, N₁, Equiv.refl _, by simpa only [hσ0] using hN₀, by simpa only [hσ1] using hN₁, rfl, rfl,
    .inl ⟨H, hH, hHT, hH0, hH1, fun u _ => (htubes _ (hσ u)).2.2⟩⟩
  · exact hW'.comp ((smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  · obtain ⟨hp, hhu, hku, hl, hiff⟩ := hfam _ (hσ (σ u))
    refine ⟨hp, hhu, hku, hl, fun p i => ⟨?_, (hiff p i).2⟩⟩
    simp only [hσ0]
    exact (hiff p i).1

end HandleCalculus.Cerf

end
