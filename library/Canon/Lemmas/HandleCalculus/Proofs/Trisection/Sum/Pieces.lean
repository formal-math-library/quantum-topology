/-
The pieces of a sum of trisections.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Adapted
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Smooth

/-!
# The pieces of a sum

Along adapted charts the maps of two pieces are capped pieces, so their sum is a map of the model of
the added parameters onto the piece of the sum.  It is an immersion off the surface and closes a
straight angle along it: above and below the equator as the summands do, on the equator as the
chart of the sum does.

## Main results

* `HandleCalculus.IsSumData.exists_isPieceMap`: the piece clause for the sum.
-/

open Set Function Filter Metric Manifold Module Topology Trisection
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HandleCalculus

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A property near the origin holds after some radial shrinking everywhere. -/
theorem exists_forall_softShrink {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E → Prop} (h : ∀ᶠ x in 𝓝 (0 : E), p x) : ∃ r > 0, ∀ w, p (softShrink r w) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨r, hr, fun w => hball _ (mem_ball_zero_iff.2 (norm_softShrink_lt hr w))⟩

/-- The shrinking keeps the sign of each coordinate. -/
theorem softShrink_apply_nonneg_iff {n : ℕ} {r : ℝ} (hr : 0 < r) (w : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : 0 ≤ softShrink r w i ↔ 0 ≤ w i := by
  rw [softShrink, PiLp.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left (softFactor_pos hr w)]

/-- The closing fixes the plane of the surface and commutes with its translations. -/
theorem cornerMap_add {v : EuclideanSpace ℝ (Fin 4)} (h2 : v 2 = 0) (h3 : v 3 = 0) (c : Fin 3)
    (w : EuclideanSpace ℝ (Fin 4)) : cornerMap c (v + w) = v + cornerMap c w := by
  ext i
  fin_cases i <;> simp [cornerMap, h2, h3]

/-- The point closed onto the plane of the surface is in it. -/
theorem apply_eq_zero_of_cornerMap {v : EuclideanSpace ℝ (Fin 4)} {c : Fin 3}
    (h : ∀ d, cornerMap c v ∈ sectorBlock d) : v 2 = 0 ∧ v 3 = 0 := by
  have h0 := forall_mem_sectorBlock_iff.1 h
  have e2 : cornerMap c v 2 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h0
  have e3 : cornerMap c v 3 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h0
  set α := 2 * Real.pi * (c : ℝ) / 3 + 2 * Complex.arg ⟨v 2, v 3⟩ / 3
  simp [cornerMap] at e2 e3
  have hz : (⟨v 2, v 3⟩ : ℂ) = 0 := by
    rcases e2 with h | h
    · exact h
    · exact e3.resolve_right fun h' => by nlinarith [Real.sin_sq_add_cos_sq α]
  exact ⟨congrArg Complex.re hz, congrArg Complex.im hz⟩

/-- A chart whose centre is moved along the plane of the surface is a chart. -/
theorem IsTrisectionChart.comp_add {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {T : Fin 3 → Set M}
    {φ : EuclideanSpace ℝ (Fin 4) → M} (hφ : IsTrisectionChart T φ)
    {v : EuclideanSpace ℝ (Fin 4)} (h2 : v 2 = 0) (h3 : v 3 = 0) :
    IsTrisectionChart T fun w => φ (v + w) := by
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ fun w : E4 => v + w := by
    let sh : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
      { toEquiv := Equiv.addLeft v
        contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
        contMDiff_invFun := by simpa using (contDiff_const.add contDiff_id).contMDiff }
    exact sh.isLocalDiffeomorph
  refine ⟨hφ.1.comp (Homeomorph.addLeft v).isOpenEmbedding,
    fun w => IsLocalDiffeomorphAt.comp (𝓡 4) M (hl w) (hφ.2.1 _), fun c => Set.ext fun w => ?_⟩
  refine (Set.ext_iff.1 (hφ.2.2 c) (v + w)).trans ?_
  simp [sectorBlock, h2, h3]

/-- A chart off the centre of a gluing goes to a chart. -/
theorem IsTrisectionChart.comp_punctured {M L : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] {T : Fin 3 → Set M} {T' : Fin 3 → Set L}
    {χ : EuclideanSpace ℝ (Fin 4) → M} (hχ : IsTrisectionChart T χ) {j : M → L} {p : M}
    (hl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j {p}ᶜ) (hi : InjOn j {p}ᶜ)
    (hm : ∀ {x}, x ≠ p → ∀ c, j x ∈ T' c ↔ x ∈ T c) (hp : ∀ w, χ w ≠ p) :
    IsTrisectionChart T' (j ∘ χ) := by
  have hjl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (j ∘ χ) := fun w =>
    IsLocalDiffeomorphAt.comp (𝓡 4) L (hχ.2.1 w) (hl ⟨χ w, hp w⟩)
  exact ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hjl.isLocalHomeomorph.continuous
    (fun w w' e => hχ.1.injective (hi (hp w) (hp w') e)) hjl.isLocalHomeomorph.isOpenMap, hjl,
    fun c => Set.ext fun w => ((hm (hp w) c).trans (Set.ext_iff.1 (hχ.2.2 c) w))⟩

variable {M N : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- A local diffeomorphism is an immersion. -/
theorem isImmersedAt_of_isLocalDiffeomorphAt {f : EuclideanSpace ℝ (Fin 4) → M}
    {u : EuclideanSpace ℝ (Fin 4)} (h : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f u) :
    IsImmersedAt f u := by
  refine ⟨?_, (h.mfderivToContinuousLinearEquiv (by simp)).injective⟩
  obtain ⟨Θ, hu, hΘ⟩ := h
  filter_upwards [Θ.open_source.mem_nhds hu] with z hz
  exact (Θ.contMDiffOn_toFun.congr hΘ).contMDiffAt (Θ.open_source.mem_nhds hz)

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The piece of an adapted chart is a capped piece. -/
theorem exists_isCappedPiece_piece {T : Fin 3 → Set M} {φ : EuclideanSpace ℝ (Fin 4) → M}
    (hφ : IsTrisectionChart T φ) {c : Fin 3} {k : ℕ} {f : EuclideanSpace ℝ (Fin 4) → M}
    {a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hf : IsPieceMap T c k f)
    (ha : IsHalfChart (innerSL ℝ (EuclideanSpace.single 3 1)) (model k) a)
    (hfa : ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x)) {R : Set (EuclideanSpace ℝ (Fin 4))}
    (hR : IsStandardCap (EuclideanSpace.single 3 1) (model k) R) :
    ∃ G, IsCappedPiece (EuclideanSpace.single 3 1) (cornerMap c) φ f (model k) R a G := by
  set e : E4 := EuclideanSpace.single 3 1
  have hin : ∀ x : E4, ⟪e, x⟫ = x 3 := inner_single_one 3
  obtain ⟨G, hG, hGa⟩ := hR.exists_capped (by simp [e]) ha
  refine ⟨G, ha, hR.isCapDomain, hG, hGa, hf.continuousOn, hf.injOn,
    fun x hx => hfa x (hin x ▸ hx), fun v hv => ?_, hφ.1.injective, ?_, cornerMap_zero c,
    fun x _ _ => ?_⟩
  · rw [hf.image_eq] at hv
    obtain ⟨x, hx, hxv⟩ := exists_cornerMap_eq ((Set.ext_iff.1 (hφ.2.2 c) v).1 hv)
    exact ⟨x, (hin x).symm ▸ hx, hxv⟩
  · simp only [hin]
    exact cornerMap_injOn c
  · rw [inversion_zero_one_eq, inversion_zero_one_eq, norm_cornerMap,
      cornerMap_smul (inv_nonneg.2 (sq_nonneg _))]

/-- **The piece of a sum.**  Along adapted charts the piece of a sum is a model with the parameters
added. -/
theorem IsSumData.exists_isPieceMap {o : Manifold.Orientation (𝓡 4) M}
    {oN : Manifold.Orientation (𝓡 4) N} {g g₀ : ℕ} {k k₀ : Fin 3 → ℕ} {T T' : Fin 3 → Set M}
    {T₀ : Fin 3 → Set N} {φ : EuclideanSpace ℝ (Fin 4) → M}
    {ψ : EuclideanSpace ℝ (Fin 4) → N} {j : M → M} {j₀ : N → M}
    (hd : IsSumData o oN T T₀ T' φ ψ j j₀) (hφ : IsSumChart g k T φ)
    (hψ : IsSumChart g₀ k₀ T₀ ψ) (c : Fin 3) :
    ∃ f, IsPieceMap T' c (k c + k₀ c) f := by
  set e : E4 := EuclideanSpace.single 3 1
  have he : ‖e‖ = 1 := by simp [e]
  have hin : ∀ x : E4, ⟪e, x⟫ = x 3 := inner_single_one 3
  obtain ⟨f, a, hf, ha, hfa⟩ := hφ.exists_piece c
  obtain ⟨f₀, a₀, hf₀, ha₀, hfa₀⟩ := hψ.exists_piece c
  obtain ⟨R, R₀, hR, hR₀, Ψ, hΨ⟩ := exists_capSum_model (k c) (k₀ c)
  obtain ⟨G, hP⟩ := exists_isCappedPiece_piece hd.left hf ha hfa hR
  obtain ⟨G₀, hP₀⟩ := exists_isCappedPiece_piece hd.right hf₀ ha₀ hfa₀ hR₀
  have hj := hd.isGluing
  set s := sumMap e j j₀ f f₀ G G₀ with hs
  obtain ⟨hsc, hsi, hsimg⟩ := hP.sumMap_spec hP₀ hj he hR.isClosed hR₀.isClosed
  rw [hf.image_eq, hf₀.image_eq, ← hd.pieces c] at hsimg
  have hne : ∀ {y : E4}, -(1 / 4) ≤ ⟪e, y⟫ → y ≠ -e := fun {y} hy h => by
    rw [h, inner_neg_right, real_inner_self_eq_norm_sq, he] at hy
    norm_num at hy
  have hupper : ∀ {y}, y ∈ capSum e R R₀ → 0 < ⟪e, y⟫ → y ∈ R :=
    fun hy h => hy.elim And.left fun h' => absurd h'.2 (not_le.2 h)
  have hlower : ∀ {y}, y ∈ capSum e R R₀ → ⟪e, y⟫ < 0 → equatorReflection e y ∈ R₀ :=
    fun hy h => hy.elim (fun h' => absurd h'.2 (not_le.2 h)) And.left
  have hband : ∀ {y}, |⟪e, y⟫| ≤ 1 / 4 →
      (y ∈ R ↔ equatorReflection e y ∈ R₀) ∧ (y ∈ capSum e R R₀ ↔ y ∈ R) := fun {y} hy => by
    have h1 := hR.isCapDomain.mem_iff y ((abs_le.1 hy).2.trans (by norm_num))
    have h2 := hR₀.isCapDomain.mem_iff (equatorReflection e y)
      (by rw [inner_equatorReflection he]; linarith [(abs_le.1 hy).1])
    rw [LinearIsometryEquiv.norm_map, ← h1] at h2
    refine ⟨h2.symm, fun h => h.elim And.left fun h => h2.1 h.1, fun h => ?_⟩
    rcases le_total 0 ⟪e, y⟫ with h0 | h0
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h2.2 h, h0⟩
  have hsU : ∀ {y}, y ∈ R → -(1 / 4) ≤ ⟪e, y⟫ → s y = j (f (G.symm y)) := fun {y} hy h => by
    rcases le_or_gt 0 ⟪e, y⟫ with h0 | h0
    · exact if_pos h0
    · rw [hs, sumMap, if_neg (not_le.2 h0)]
      exact (hP.apply_eq_of_abs_inner_le hP₀ hj he hy
        (abs_le.2 ⟨h, by linarith⟩)).symm
  have hsD : ∀ {y}, equatorReflection e y ∈ R₀ → ⟪e, y⟫ ≤ 1 / 4 →
      s y = j₀ (f₀ (G₀.symm (equatorReflection e y))) := fun {y} hy h => by
    rcases le_or_gt ⟪e, y⟫ 0 with h0 | h0
    · exact hP.sumMap_of_nonpos hP₀ hj he hy h0
    · have habs : |⟪e, y⟫| ≤ 1 / 4 := abs_le.2 ⟨by linarith, h⟩
      rw [hs, sumMap, if_pos h0.le]
      exact hP.apply_eq_of_abs_inner_le hP₀ hj he ((hband habs).1.2 hy) habs
  -- over the surface
  have hupS : ∀ {y}, y ∈ R → -(1 / 4) ≤ ⟪e, y⟫ →
      (s y ∈ ⋂ d, T' d ↔ f (G.symm y) ∈ ⋂ d, T d) := fun {y} hy h => by
    rw [hsU hy h, mem_iInter, mem_iInter]
    exact forall_congr' fun d => hd.apply_mem_iff (hP.apply_symm_ne he hy (hne h)) d
  have hdownS : ∀ {y}, equatorReflection e y ∈ R₀ → ⟪e, y⟫ ≤ 1 / 4 →
      (s y ∈ ⋂ d, T' d ↔ f₀ (G₀.symm (equatorReflection e y)) ∈ ⋂ d, T₀ d) := fun {y} hy h => by
    rw [hsD hy h, mem_iInter, mem_iInter]
    exact forall_congr' fun d => hd.apply₀_mem_iff (hP₀.apply_symm_ne he hy (hne (by
      rw [inner_equatorReflection he]; linarith))) d
  obtain ⟨F, hFs, hFi⟩ := hP.exists_smooth_sumMap hP₀ hj he hd.left.1 hd.left.2.1 hd.right.1
    hd.right.2.1 hd.smooth hd.smooth₀ (Z := s ⁻¹' ⋂ d, T' d)
    (fun y hy h hZ => isImmersedAt_of_isLocalDiffeomorphAt (hf.isLocalDiffeomorphOn
      ⟨_, hP.symm_mem hy, fun h' => hZ ((hupS hy h).2 h')⟩))
    (fun y hy h hZ => isImmersedAt_of_isLocalDiffeomorphAt (hf₀.isLocalDiffeomorphOn
      ⟨_, hP₀.symm_mem hy, fun h' => hZ ((hdownS hy h).2 h')⟩))
  have hmem : ∀ q, q ∈ model (k c + k₀ c) ↔ Ψ q ∈ capSum e R R₀ := fun q => by
    rw [← hΨ]
    exact Ψ.injective.mem_set_image.symm
  have hFq : ∀ {q}, q ∈ model (k c + k₀ c) → F (Ψ q) = s (Ψ q) := fun {q} hq =>
    hFs ((hmem q).1 hq)
  refine ⟨F ∘ Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsc.comp Ψ.continuous.continuousOn fun q hq => (hmem q).1 hq).congr fun q hq => hFq hq
  · intro q hq q' hq' h
    rw [comp_apply, comp_apply, hFq hq, hFq hq'] at h
    exact Ψ.injective (hsi ((hmem q).1 hq) ((hmem q').1 hq') h)
  · rw [image_comp, hΨ, hFs.image_eq, hsimg]
  · rintro ⟨q, hq, hqS⟩
    obtain ⟨h1, h2⟩ := IsImmersedAt.comp_diffeomorph (G := Ψ) (hFi _ ((hmem q).1 hq) fun h => hqS
      (show F (Ψ q) ∈ ⋂ d, T' d from (hFq hq).symm ▸ h))
    have hsurj : ∀ L : E4 →L[ℝ] E4, Injective L → Surjective L := fun L hL =>
      L.toLinearMap.injective_iff_surjective.1 hL
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint h1 ⟨h2,
        hsurj _ h2⟩
  intro q hq hqS
  have hyC := (hmem q).1 hq
  set y := Ψ q with hy
  replace hqS : s y ∈ ⋂ d, T' d := (hFq hq) ▸ hqS
  suffices h : ∃ b χ, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ b ∧ Injective b ∧ b 0 = y ∧
      (∀ w : E4, b w ∈ capSum e R R₀ ↔ 0 ≤ w 3) ∧ IsTrisectionChart T' χ ∧
        ∀ w, 0 ≤ w 3 → s (b w) = χ (cornerMap c w) by
    obtain ⟨b, χ, hbl, hbi, hb0, hbm, hχ, hbχ⟩ := h
    have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (Ψ.symm ∘ b) := fun w =>
      IsLocalDiffeomorphAt.comp (𝓡 4) E4 (hbl w) (Ψ.symm.isLocalDiffeomorph _)
    refine ⟨Ψ.symm ∘ b, χ, IsOpenEmbedding.of_continuous_injective_isOpenMap
      hl.isLocalHomeomorph.continuous (Ψ.symm.injective.comp hbi) hl.isLocalHomeomorph.isOpenMap,
      hl, by rw [comp_apply, hb0, hy, Ψ.symm_apply_apply], Set.ext fun w => ?_, hχ,
      fun w hw => ?_⟩
    · rw [mem_preimage, hmem, comp_apply, Ψ.apply_symm_apply, mem_ofPred_eq, hbm]
    · rw [comp_apply, comp_apply, Ψ.apply_symm_apply, hFs ((hbm w).2 hw)]
      exact hbχ w hw
  have hcs : ∀ {r : ℝ}, 0 < r → ∀ w : E4,
      cornerMap c (softShrink r w) = softShrink r (cornerMap c w) := fun hr w =>
    softShrink_map (norm_cornerMap c) (fun t z ht => cornerMap_smul ht z) hr w
  have hi : Continuous fun z : E4 => ⟪e, z⟫ := continuous_const.inner continuous_id
  rcases lt_trichotomy 0 ⟪e, y⟫ with hpos | hzero | hneg
  · -- above the equator
    have hyR := hupper hyC hpos
    obtain ⟨b, χ, hbe, hbl, hb0, hbk, hχ, hbχ⟩ :=
      hf.corner _ (hP.symm_mem hyR) ((hupS hyR (by linarith)).1 hqS)
    have hcont : Continuous fun w => G (b w) := G.continuous.comp hbe.continuous
    have hχ0 : χ 0 ≠ φ 0 := by
      rw [← cornerMap_zero c, ← hbχ 0 (by simp), hb0, cornerMap_zero]
      exact hP.apply_symm_ne he hyR (hne (by linarith))
    obtain ⟨r, hr, hrp⟩ := exists_forall_softShrink
      (((hi.comp hcont).continuousAt.eventually_mem (Ioi_mem_nhds (show (0 : ℝ) < ⟪e, G (b 0)⟫ by
        rwa [hb0, G.apply_symm_apply]))).and
        (hχ.1.continuous.continuousAt.eventually_ne hχ0))
    have hbs : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (fun w => G (b (softShrink r w))) := fun w =>
      IsLocalDiffeomorphAt.comp (f := fun w => b (softShrink r w)) (g := G) (𝓡 4) E4
        (IsLocalDiffeomorphAt.comp (f := softShrink r) (g := b) (𝓡 4) E4
          (isLocalDiffeomorph_softShrink hr w) (hbl _)) (G.isLocalDiffeomorph _)
    have hbm : ∀ w, G (b (softShrink r w)) ∈ capSum e R R₀ ↔ 0 ≤ w 3 := fun w => by
      have hp : 0 < ⟪e, G (b (softShrink r w))⟫ := (hrp w).1
      rw [← softShrink_apply_nonneg_iff hr w 3, ← mem_ofPred_eq (x := softShrink r w)
        (p := fun x : E4 => 0 ≤ x 3), ← hbk, mem_preimage]
      refine ⟨fun h => ?_, fun h => Or.inl ⟨hP.apply_mem h, hp.le⟩⟩
      simpa using hP.symm_mem (hupper h hp)
    refine ⟨_, _, hbs, G.injective.comp (hbe.injective.comp (softShrink_injective hr)),
      by simp [softShrink, hb0], hbm,
      (hχ.comp_softShrink hr).comp_punctured hd.smooth hd.injOn
        (fun hx d => hd.apply_mem_iff hx d) fun w => (hrp w).2, fun w hw => ?_⟩
    rw [hsU (hupper ((hbm w).2 hw) (hrp w).1) (le_trans (by norm_num) (hrp w).1.out.le),
      G.symm_apply_apply, hbχ _ ((softShrink_apply_nonneg_iff hr w 3).2 hw), hcs hr]
    rfl
  · -- on the equator
    have habs : |⟪e, y⟫| ≤ 1 / 4 := by simp [← hzero]
    have hyR := (hband habs).2.1 hyC
    obtain ⟨x, hx, -, hxy, hGx, hfx⟩ := hP.exists_of_abs_inner_le he hyR habs
    have hx1 : ‖x‖ = 1 := norm_eq_one_of_inner_cap_eq_zero he (ne_neg_of_inner_nonneg he hx)
      (by rw [hxy, hzero])
    obtain ⟨h2, h3⟩ : x 2 = 0 ∧ x 3 = 0 := by
      refine apply_eq_zero_of_cornerMap (c := c) fun d => ?_
      have := mem_iInter.1 ((hupS hyR (abs_le.1 habs).1).1 hqS) d
      rw [hfx] at this
      exact (Set.ext_iff.1 (hd.left.2.2 d) _).1 this
    have hGax : G (a x) = y := by rw [← hGx, G.apply_symm_apply]
    have hcont : Continuous fun w => G (a (x + w)) :=
      G.continuous.comp (ha.contDiff.continuous.comp (continuous_const.add continuous_id))
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx1
    obtain ⟨r, hr, hrp⟩ := exists_forall_softShrink
      ((((hi.comp hcont).abs).continuousAt.eventually_mem
        (Iio_mem_nhds (show |⟪e, G (a (x + 0))⟫| < 1 / 4 by
          rw [add_zero, hGax, ← hzero]; norm_num))).and
        ((continuous_const.add continuous_id).continuousAt.eventually_ne
          (show x + (0 : E4) ≠ 0 by rwa [add_zero])))
    have hbl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (fun w => G (a (x + softShrink r w))) := by
      intro w
      let sh : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
        { toEquiv := Equiv.addLeft x
          contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
          contMDiff_invFun := by simpa using (contDiff_const.add contDiff_id).contMDiff }
      exact IsLocalDiffeomorphAt.comp (f := fun w => a (x + softShrink r w)) (g := G) (𝓡 4) E4
        (IsLocalDiffeomorphAt.comp (f := fun w => x + softShrink r w) (g := a) (𝓡 4) E4
          (IsLocalDiffeomorphAt.comp (f := softShrink r) (g := sh) (𝓡 4) E4
            (isLocalDiffeomorph_softShrink hr w) (sh.isLocalDiffeomorph _))
          (ha.isLocalDiffeomorph _)) (G.isLocalDiffeomorph _)
    have hhalf : ∀ w : E4, a (x + softShrink r w) ∈ model (k c) ↔ 0 ≤ w 3 := fun w => by
      rw [ha.mem_iff, innerSL_apply_apply, hin, PiLp.add_apply, h3, zero_add,
        softShrink_apply_nonneg_iff hr]
    have hbm : ∀ w, G (a (x + softShrink r w)) ∈ capSum e R R₀ ↔ 0 ≤ w 3 := fun w => by
      have hp : |⟪e, G (a (x + softShrink r w))⟫| < 1 / 4 := (hrp w).1
      rw [(hband hp.le).2, ← hhalf, ← hP.image_eq]
      exact G.injective.mem_set_image
    refine ⟨_, _, hbl, fun w w' h => softShrink_injective hr
        (add_left_cancel (ha.injective (G.injective h))),
      by simp [softShrink, hGax], hbm,
      ((hd.left.comp_add h2 h3).comp_softShrink hr).comp_punctured hd.smooth hd.injOn
        (fun hx d => hd.apply_mem_iff hx d) fun w h => (hrp w).2 (hP.injective h),
      fun w hw => ?_⟩
    have hp : |⟪e, G (a (x + softShrink r w))⟫| < 1 / 4 := (hrp w).1
    rw [hsU ((hband hp.le).2.1 ((hbm w).2 hw)) (abs_le.1 hp.le).1, G.symm_apply_apply,
      hfa _ (by rw [PiLp.add_apply, h3, zero_add]; exact (softShrink_apply_nonneg_iff hr w 3).2 hw),
      cornerMap_add h2 h3, hcs hr]
    rfl
  · -- below the equator
    have hyR := hlower hyC hneg
    obtain ⟨b, χ, hbe, hbl, hb0, hbk, hχ, hbχ⟩ :=
      hf₀.corner _ (hP₀.symm_mem hyR) ((hdownS hyR (by linarith)).1 hqS)
    have hrr : ∀ z, equatorReflection e (equatorReflection e z) = z := fun z => by
      rw [equatorReflection, Submodule.reflection_reflection]
    have hcont : Continuous fun w => equatorReflection e (G₀ (b w)) :=
      (equatorReflection e).continuous.comp (G₀.continuous.comp hbe.continuous)
    have hχ0 : χ 0 ≠ ψ 0 := by
      rw [← cornerMap_zero c, ← hbχ 0 (by simp), hb0, cornerMap_zero]
      exact hP₀.apply_symm_ne he hyR (hne (by rw [inner_equatorReflection he]; linarith))
    obtain ⟨r, hr, hrp⟩ := exists_forall_softShrink
      (((hi.comp hcont).continuousAt.eventually_mem
        (Iio_mem_nhds (show ⟪e, equatorReflection e (G₀ (b 0))⟫ < 0 by
          rwa [hb0, G₀.apply_symm_apply, hrr]))).and
        (hχ.1.continuous.continuousAt.eventually_ne hχ0))
    have hbs : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞
        (fun w => equatorReflection e (G₀ (b (softShrink r w)))) := fun w =>
      IsLocalDiffeomorphAt.comp (f := fun w => G₀ (b (softShrink r w)))
        (g := equatorReflection e) (𝓡 4) E4
        (IsLocalDiffeomorphAt.comp (f := fun w => b (softShrink r w)) (g := G₀) (𝓡 4) E4
          (IsLocalDiffeomorphAt.comp (f := softShrink r) (g := b) (𝓡 4) E4
            (isLocalDiffeomorph_softShrink hr w) (hbl _)) (G₀.isLocalDiffeomorph _))
        ((equatorReflection e).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
    have hbm : ∀ w, equatorReflection e (G₀ (b (softShrink r w))) ∈ capSum e R R₀ ↔ 0 ≤ w 3 := by
      intro w
      have hp : ⟪e, equatorReflection e (G₀ (b (softShrink r w)))⟫ < 0 := (hrp w).1
      rw [← softShrink_apply_nonneg_iff hr w 3, ← mem_ofPred_eq (x := softShrink r w)
        (p := fun x : E4 => 0 ≤ x 3), ← hbk, mem_preimage]
      refine ⟨fun h => ?_, fun h => Or.inr ⟨(hrr _).symm ▸ hP₀.apply_mem h, hp.le⟩⟩
      simpa [hrr] using hP₀.symm_mem (hlower h hp)
    refine ⟨_, _, hbs,
      (equatorReflection e).injective.comp
        (G₀.injective.comp (hbe.injective.comp (softShrink_injective hr))),
      by simp [softShrink, hb0, hrr], hbm,
      (hχ.comp_softShrink hr).comp_punctured hd.smooth₀ hd.injOn₀
        (fun hx d => hd.apply₀_mem_iff hx d) fun w => (hrp w).2, fun w hw => ?_⟩
    rw [hsD (hlower ((hbm w).2 hw) (hrp w).1) (le_trans (hrp w).1.out.le (by norm_num)), hrr,
      G₀.symm_apply_apply, hbχ _ ((softShrink_apply_nonneg_iff hr w 3).2 hw), hcs hr]
    rfl

end HandleCalculus

end
