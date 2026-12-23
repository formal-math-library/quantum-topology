/-
Standard ends carried by diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Stability

/-!
# Transport of standard ends

A diffeomorphism carries standard ends to standard ends, tame functions to tame functions and
nodes and moves to nodes and moves.  All these notions only see the sign of the height and the
field outside compact sets, so they agree for two ends which agree there.

## Main definitions

* `HandleCalculus.Ends.map E ψ`: the image of standard ends;
* `HandleCalculus.Ends.Agree E E'`: sign of the height and field agree outside a compact
  set.

## Main results

* `HandleCalculus.Cerf.Node.IsKeptMove.map`: the image of a move;
* `HandleCalculus.Ends.AreNodesJoined.map`: joined nodes have joined images;
* `HandleCalculus.Ends.Agree.areNodesJoined_iff`: ends which agree have the same joined nodes.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Cerf.Node

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {N N' : Node M} {ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M'}

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The image under the inverse of the image is the node itself. -/
theorem map_map_symm : (N.map ψ).map ψ.symm = N := by
  obtain ⟨h, c, T⟩ := N
  simp [Node.map, comp_def]

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The image of the image under the inverse is the node itself. -/
theorem map_symm_map {N : Node M'} : (N.map ψ.symm).map ψ = N := by
  obtain ⟨h, c, T⟩ := N
  simp [Node.map, comp_def]

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The closed tubes of the image are the images of the closed tubes. -/
theorem closedTube_map (i : Fin N.count) : (N.map ψ).closedTube i = ψ '' N.closedTube i := by
  simp only [Node.closedTube, Node.map, image_image]

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- The image of a regular node is regular. -/
theorem IsRegular.map (h : N.IsRegular) (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') : (N.map ψ).IsRegular where
  contMDiff_cut := h.contMDiff_cut.comp ψ.symm.contMDiff
  mfderiv_ne_zero y hy h0 := h.mfderiv_ne_zero (ψ.symm y) hy <| by
    have hc : IsCriticalPoint (𝓡 4) (N.cut ∘ ψ.symm) y :=
      ⟨(h.contMDiff_cut.comp ψ.symm.contMDiff).mdifferentiable (by simp) y, h0⟩
    exact ((isCriticalPoint_comp_diffeomorph_iff ψ.symm).1 hc).2
  isTubeSystem := by
    rw [level_map]
    exact h.isTubeSystem.image ψ

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- A flow map is carried to one. -/
theorem _root_.HandleCalculus.Cerf.IsFlowMap.map {g : M → M} (h : IsFlowMap g)
    (ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M') : IsFlowMap fun y => ψ (g (ψ.symm y)) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, -, hΦK⟩ := h
  refine ⟨fun t => ψ.symm.trans ((Φ t).trans ψ),
    ψ.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (ψ.symm.contMDiff.comp contMDiff_snd))),
    ψ.contMDiff.comp (hΦ'.comp (contMDiff_fst.prodMk (ψ.symm.contMDiff.comp contMDiff_snd))),
    fun y => ?_, rfl, ψ '' K, hK.image ψ.continuous, subset_univ _, fun t y hy => ?_⟩
  · change ψ (Φ 0 (ψ.symm y)) = y
    rw [hΦ0, ψ.apply_symm_apply]
  · change ψ (Φ t (ψ.symm y)) = y
    rw [hΦK t _ fun hK => hy ⟨_, hK, ψ.apply_symm_apply y⟩, ψ.apply_symm_apply]

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- An ambient move is carried to one. -/
theorem IsAmbient.map (h : N.IsAmbient N') : (N.map ψ).IsAmbient (N'.map ψ) := by
  obtain ⟨g, e, hg, hlow, hlevel, htube⟩ := h
  refine ⟨_, e, hg.map ψ, ?_, ?_, fun i p => ?_⟩
  · simp only [low_map, ← hlow, image_image, ψ.symm_apply_apply]
  · simp only [level_map, ← hlevel, image_image, ψ.symm_apply_apply]
  · exact (congrArg ψ (htube i p)).trans (congrArg (ψ ∘ g) (ψ.symm_apply_apply _).symm)

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- An isotopy of tubes is carried to one. -/
theorem IsTubeIsotopy.map (h : N.IsTubeIsotopy N') : (N.map ψ).IsTubeIsotopy (N'.map ψ) := by
  obtain ⟨hlow, hlevel, e, H, hH, hsys, h0, h1⟩ := h
  refine ⟨by rw [low_map, low_map, hlow], by rw [level_map, level_map, hlevel], e,
    fun u i p => ψ (H u i p), fun i => ψ.contMDiff.comp (hH i), fun u => ?_, ?_, fun i => ?_⟩
  · rw [level_map]
    exact (hsys u).image ψ
  · exact funext fun i => funext fun p => congrArg ψ (congrFun (congrFun h0 i) p)
  · exact funext fun p => congrArg ψ (congrFun (h1 i) p)

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- A reparametrisation is carried to one. -/
theorem IsReparam.map (h : N.IsReparam N') : (N.map ψ).IsReparam (N'.map ψ) := by
  obtain ⟨hlow, hlevel, e, he⟩ := h
  refine ⟨by rw [low_map, low_map, hlow], by rw [level_map, level_map, hlevel], e, fun i => ?_⟩
  obtain ⟨a, ε, σ, hε, hσ, heq⟩ := he i
  exact ⟨a, ε, σ, hε, hσ, fun s w => congrArg ψ (heq s w)⟩

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- A slide is carried to one. -/
theorem IsSlide.map (h : N.IsSlide N') : (N.map ψ).IsSlide (N'.map ψ) := by
  obtain ⟨hlow, hlevel, e, i, j, Φ, hij, hΦ, hinj, hd, hmaps, hdis, hkeep, hj, honly, hx, hout⟩ :=
    h
  have hopen : IsOpen slideDomain :=
    (isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
        ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)))
  refine ⟨by rw [low_map, low_map, hlow], by rw [level_map, level_map, hlevel], e, i, j, ψ ∘ Φ,
    hij, ψ.contMDiff.comp_contMDiffOn hΦ, ψ.injective.comp_injOn hinj, fun p hp => ?_,
    fun p hp => ?_, fun k hki hkj => ?_, fun k hk => funext fun p => congrArg ψ
      (congrFun (hkeep k hk) p), fun s w hw => congrArg ψ (hj s w hw), fun s w hw hmem => ?_,
    fun x w hx' hw => ?_, fun s w hw hs => congrArg ψ (hout s w hw hs)⟩
  · rw [mfderiv_comp p (ψ.mdifferentiable (by simp) _)
      ((hΦ.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp))]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) (Φ p)).injective.comp (hd p hp)
  · rw [level_map]
    exact mem_image_of_mem ψ (hmaps hp)
  · rw [image_comp]
    exact ((disjoint_image_iff ψ.injective).2 (hdis k hki hkj)).mono_right
      (closedTube_map (N := N) (ψ := ψ) k).le
  · rw [image_comp] at hmem
    exact honly s w hw (ψ.injective.mem_set_image.1 hmem)
  · exact (hx x w hx' hw).imp (congrArg ψ) (congrArg ψ)

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- A birth of indices two and three is carried to one. -/
theorem IsBirthTwoThree.map (h : N.IsBirthTwoThree N') :
    (N.map ψ).IsBirthTwoThree (N'.map ψ) := by
  obtain ⟨hlow, hlevel, e, Φ, hΦ, hinj, hd, hmaps, hdis, hkeep, hnew⟩ := h
  have hopen : IsOpen unknotDomain :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  refine ⟨by rw [low_map, low_map, hlow], by rw [level_map, level_map, hlevel], e, ψ ∘ Φ,
    ψ.contMDiff.comp_contMDiffOn hΦ, ψ.injective.comp_injOn hinj, fun p hp => ?_,
    fun p hp => ?_, fun k => ?_, fun k => funext fun p => congrArg ψ (congrFun (hkeep k) p),
    fun s w hw => congrArg ψ (hnew s w hw)⟩
  · rw [mfderiv_comp p (ψ.mdifferentiable (by simp) _)
      ((hΦ.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp))]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) (Φ p)).injective.comp (hd p hp)
  · rw [level_map]
    exact mem_image_of_mem ψ (hmaps hp)
  · rw [image_comp]
    exact ((disjoint_image_iff ψ.injective).2 (hdis k)).mono_right
      (closedTube_map (N := N) (ψ := ψ) k).le

omit [IsManifold (𝓡 4) ∞ M] in
/-- A birth of indices one and two is carried to one. -/
theorem IsBirthOneTwo.map (h : N.IsBirthOneTwo N') : (N.map ψ).IsBirthOneTwo (N'.map ψ) := by
  obtain ⟨e, χ, a, ha, hχ, hball, hval, hout, hdis, hkeep, hnew⟩ := h
  set χ' := ψ.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ χ
  have hsrc : χ'.source = ψ '' χ.source := by
    ext y
    exact ⟨fun hy => ⟨ψ.symm y, hy.2, ψ.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ => hxy ▸ ⟨mem_univ _, show ψ.symm (ψ x) ∈ χ.source by
        rwa [ψ.symm_apply_apply]⟩⟩
  have hmem : ∀ y, y ∈ χ'.source ↔ ψ.symm y ∈ χ.source := fun y =>
    ⟨fun hy => hy.2, fun hy => ⟨mem_univ _, hy⟩⟩
  refine ⟨e, χ', a, ha, χ'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hχ).comp ψ.symm.contMDiff.contMDiffOn fun y hy => hy.2)
      (ψ.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono fun y hy => hy.1)),
    fun z hz => ⟨hball hz, mem_univ _⟩, fun y hy => hval _ ((hmem y).1 hy),
    fun y hy => hout _ fun h => hy ((hmem y).2 h), fun k => ?_,
    fun k => funext fun p => congrArg ψ (congrFun (hkeep k) p), fun s w hw => ?_⟩
  · rw [hsrc]
    exact ((disjoint_image_iff ψ.injective).2 (hdis k)).mono_right
      (closedTube_map (N := N) (ψ := ψ) k).le
  · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hnew s w hw
    have hap : χ' (ψ (N'.tube (e (.inr ())) (s, w))) = χ (N'.tube (e (.inr ())) (s, w)) :=
      congrArg χ (ψ.symm_apply_apply _)
    refine ⟨(hmem _).2 ?_, ?_⟩
    · exact (congrArg (· ∈ χ.source) (ψ.symm_apply_apply _)).mpr h₀
    · show ‖χ' (ψ (N'.tube (e (.inr ())) (s, w)))‖ < 4 ∧
        χ' (ψ (N'.tube (e (.inr ())) (s, w))) 0 < 1 / 2 ∧
        χ' (ψ (N'.tube (e (.inr ())) (s, w))) 2 = w.re / 8 ∧
        χ' (ψ (N'.tube (e (.inr ())) (s, w))) 3 = w.im / 8
      rw [hap]
      exact ⟨h₁, h₂, h₃, h₄⟩

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- A move which is no birth is carried to one. -/
theorem IsKeptMove.map (h : N.IsKeptMove N') : (N.map ψ).IsKeptMove (N'.map ψ) :=
  ⟨h.1.map ψ, h.2.1.map ψ,
    h.2.2.imp IsAmbient.map fun h => h.imp IsTubeIsotopy.map fun h =>
      h.imp IsReparam.map IsSlide.map⟩

end Cerf.Node

namespace Ends

section General

variable {n : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] (E : Ends n M) (ψ : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M')

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M'] in
/-- A diffeomorphism carries the neighbourhoods of infinity to those of infinity. -/
theorem tendsto_symm_cocompact : Tendsto ψ.symm (cocompact M') (cocompact M) :=
  (hasBasis_cocompact.tendsto_iff hasBasis_cocompact).2 fun K hK =>
    ⟨ψ '' K, hK.image ψ.continuous, fun y hy h => hy ⟨_, h, ψ.apply_symm_apply y⟩⟩

/-- The image of standard ends under a diffeomorphism. -/
def map : Ends n M' where
  height := E.height ∘ ψ.symm
  field := fieldImage ψ E.field
  flow t y := ψ (E.flow t (ψ.symm y))
  contMDiff_height := E.contMDiff_height.comp ψ.symm.contMDiff
  contMDiff_field := contMDiff_fieldImage ψ E.contMDiff_field
  isFlow := E.isFlow.map ψ
  tendsto_abs := E.tendsto_abs.comp (tendsto_symm_cocompact ψ)
  pos := by
    filter_upwards [(tendsto_symm_cocompact ψ).eventually E.pos] with y hy
    rw [differential_fieldImage ψ (E.contMDiff_height.comp ψ.symm.contMDiff), comp_assoc]
    simpa [comp_def] using hy

/-- The sign of the height and the field agree outside a compact set. -/
structure Agree (E E' : Ends n M) : Prop where
  /-- The upper parts agree. -/
  height_pos : ∀ᶠ x in cocompact M, 0 < E'.height x ↔ 0 < E.height x
  /-- The fields agree. -/
  field : ∀ᶠ x in cocompact M, E'.field x = E.field x

variable {E ψ} {f : M → ℝ} {h : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

/-- The inverse carries the upper end of the image into the upper end. -/
theorem tendsto_symm_top : Tendsto ψ.symm (E.map ψ).top E.top :=
  tendsto_inf.2 ⟨(tendsto_symm_cocompact ψ).mono_left inf_le_left,
    tendsto_principal.2 (mem_inf_of_right (mem_principal_self _))⟩

/-- The inverse carries the lower end of the image into the lower end. -/
theorem tendsto_symm_bot : Tendsto ψ.symm (E.map ψ).bot E.bot :=
  tendsto_inf.2 ⟨(tendsto_symm_cocompact ψ).mono_left inf_le_left,
    tendsto_principal.2 (mem_inf_of_right (mem_principal_self _))⟩

/-- The image of a standard cut is standard. -/
theorem IsStdCut.image (hh : E.IsStdCut h) : (E.map ψ).IsStdCut (h ∘ ψ.symm) :=
  ⟨tendsto_symm_top.eventually hh.pos, tendsto_symm_bot.eventually hh.neg⟩

/-- The image of a standard field is standard. -/
theorem IsStdField.map (hX : E.IsStdField X) : (E.map ψ).IsStdField (fieldImage ψ X) := by
  filter_upwards [(tendsto_symm_cocompact ψ).eventually hX] with y hy
  simp [Ends.map, fieldImage, hy]

/-- The image of a tame function is tame. -/
theorem IsTame.map (hf : E.IsTame f) (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    (E.map ψ).IsTame (f ∘ ψ.symm) where
  tendsto_top := hf.tendsto_top.comp tendsto_symm_top
  tendsto_bot := hf.tendsto_bot.comp tendsto_symm_bot
  pos := by
    filter_upwards [(tendsto_symm_cocompact ψ).eventually hf.pos] with y hy
    show 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ ψ.symm) y (fieldImage ψ E.field y)
    rw [differential_fieldImage ψ (hs.comp ψ.symm.contMDiff), comp_assoc]
    simpa [comp_def] using hy

/-- The image of a tame Morse function is one. -/
theorem IsMorse.map (hf : E.IsMorse f) : (E.map ψ).IsMorse (f ∘ ψ.symm) :=
  ⟨⟨hf.isMorse.1.comp ψ.symm.contMDiff, fun y hy =>
    (hf.isMorse.2 _ ((isCriticalPoint_comp_diffeomorph_iff ψ.symm).1 hy)
      ).comp_isLocalDiffeomorphAt (ψ.symm.isLocalDiffeomorph y)⟩, hf.isTame.map hf.isMorse.1⟩

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ M'] in
/-- A function pulled back and carried forward is itself. -/
theorem comp_symm_comp : (f ∘ ψ.symm) ∘ ψ = f := funext fun x => by simp

variable {E' : Ends n M}

/-- The inverse carries the image back. -/
theorem agree_map_symm : Agree E ((E.map ψ).map ψ.symm) where
  height_pos := Eventually.of_forall fun x => by simp [Ends.map]
  field := Eventually.of_forall fun x => by
    show differential (𝓡 n) (𝓡 n) ψ.symm (ψ x)
      (differential (𝓡 n) (𝓡 n) ψ (ψ.symm (ψ x)) (E.field (ψ.symm (ψ x)))) = E.field x
    rw [ψ.symm_apply_apply]
    have hc := differential_comp (I := 𝓡 n) (J := 𝓡 n) (K := 𝓡 n) (f := ⇑ψ) (g := ⇑ψ.symm)
      (x := x) (ψ.symm.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _)
    have hid : (ψ.symm ∘ ψ : M → M) = id := funext ψ.symm_apply_apply
    rw [hid] at hc
    refine (DFunLike.congr_fun hc (E.field x)).symm.trans ?_
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 n) (x := x)) (E.field x)

/-- Ends with the same field outside a compact set and a common tame function agree. -/
theorem Agree.of_isTame (h₁ : E.IsTame f) (h₂ : E'.IsTame f)
    (hX : ∀ᶠ x in cocompact M, E'.field x = E.field x) : Agree E E' where
  height_pos := by
    filter_upwards [eventually_inf_principal.1 (h₁.tendsto_top.eventually_gt_atTop 0),
      eventually_inf_principal.1 (h₂.tendsto_top.eventually_gt_atTop 0),
      eventually_inf_principal.1 (h₁.tendsto_bot.eventually_lt_atBot 0),
      eventually_inf_principal.1 (h₂.tendsto_bot.eventually_lt_atBot 0),
      E.tendsto_abs.eventually_gt_atTop 0, E'.tendsto_abs.eventually_gt_atTop 0]
      with x ht ht' hb hb' hne hne'
    constructor <;> intro h
    · exact (abs_pos.1 hne).lt_or_gt.resolve_left fun hn => (hb hn).not_gt (ht' h)
    · exact (abs_pos.1 hne').lt_or_gt.resolve_left fun hn => (hb' hn).not_gt (ht h)
  field := hX

namespace Agree

variable (hEE : Agree E E')
include hEE

/-- Agreeing is symmetric. -/
theorem symm : Agree E' E :=
  ⟨hEE.height_pos.mono fun _ h => h.symm, hEE.field.mono fun _ h => h.symm⟩

/-- The upper ends agree. -/
theorem top_le : E'.top ≤ E.top :=
  le_inf inf_le_left <| le_principal_iff.2 <| by
    filter_upwards [hEE.height_pos.filter_mono inf_le_left,
      mem_inf_of_right (mem_principal_self _)] with x h₁ (h₂ : 0 < E'.height x)
    exact h₁.1 h₂

/-- The lower ends agree. -/
theorem bot_le : E'.bot ≤ E.bot :=
  le_inf inf_le_left <| le_principal_iff.2 <| by
    filter_upwards [hEE.height_pos.filter_mono inf_le_left,
      (E.tendsto_abs.eventually_gt_atTop 0).filter_mono inf_le_left,
      mem_inf_of_right (mem_principal_self _)] with x h₁ h₂ (h₃ : E'.height x < 0)
    exact lt_of_le_of_ne (not_lt.1 fun h => (h₁.2 h).not_gt h₃) (abs_pos.1 h₂)

/-- A standard cut is standard for ends which agree. -/
theorem isStdCut (hh : E.IsStdCut h) : E'.IsStdCut h :=
  ⟨hh.pos.filter_mono hEE.top_le, hh.neg.filter_mono hEE.bot_le⟩

/-- A standard field is standard for ends which agree. -/
theorem isStdField (hX : E.IsStdField X) : E'.IsStdField X := by
  filter_upwards [hX, hEE.field] with x h₁ h₂
  rw [h₁, h₂]

/-- A tame function is tame for ends which agree. -/
theorem isTame (hf : E.IsTame f) : E'.IsTame f where
  tendsto_top := hf.tendsto_top.mono_left hEE.top_le
  tendsto_bot := hf.tendsto_bot.mono_left hEE.bot_le
  pos := by
    filter_upwards [hf.pos, hEE.field] with x h₁ h₂
    rwa [h₂]

/-- A tame Morse function is one for ends which agree. -/
theorem isMorse (hf : E.IsMorse f) : E'.IsMorse f := ⟨hf.isMorse, hEE.isTame hf.isTame⟩

/-- A standard pseudo-gradient is one for ends which agree. -/
theorem isGradient (hX : E.IsGradient f X) : E'.IsGradient f X :=
  ⟨hX.pseudo, hEE.isStdField hX.std⟩

end Agree

end General

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {E E' : Ends 4 M} {ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M'} {f g : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {N N' : Node M}

/-- The image of a standard pseudo-gradient is one of the image function. -/
theorem IsGradient.map (hX : E.IsGradient f X) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) :
    (E.map ψ).IsGradient (f ∘ ψ.symm) (Canon.fieldImage ψ X) :=
  ⟨isPseudoGradient_fieldImage ψ (hf.comp ψ.symm.contMDiff)
      ((comp_symm_comp (f := f) (ψ := ψ)).symm ▸ hX.pseudo),
    hX.std.map⟩

/-- The image of a node of a function is a node of the image function. -/
theorem IsNodeOf.map (h : E.IsNodeOf f N) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) :
    (E.map ψ).IsNodeOf (f ∘ ψ.symm) (N.map ψ) :=
  let ⟨_, _, hX, hN, hs⟩ := h
  ⟨_, _, hX.map hf, hN.map ψ, hs.image⟩

/-- A low part of a tame Morse function is carried to one. -/
theorem HasMorseLow.map (h : E.HasMorseLow N) : (E.map ψ).HasMorseLow (N.map ψ) := by
  obtain ⟨f, N₀, hf, hN₀, hlow, hlevel⟩ := h
  exact ⟨_, N₀.map ψ, hf.map, hN₀.map hf.isMorse.1, by rw [Node.low_map, Node.low_map, hlow],
    by rw [Node.level_map, Node.level_map, hlevel]⟩

/-- A move is carried to one. -/
theorem IsMove.map (h : E.IsMove N N') : (E.map ψ).IsMove (N.map ψ) (N'.map ψ) :=
  h.imp (fun h => h.map) fun ⟨h₁, h₂, h₃⟩ => ⟨h₁.map ψ, h₂.map ψ,
    h₃.imp (fun h => ⟨h.1.map, h.2.map⟩) fun h => h.map⟩

namespace Agree

variable (hEE : Agree E E')
include hEE

/-- A node of a function is one for ends which agree. -/
theorem isNodeOf (h : E.IsNodeOf f N) : E'.IsNodeOf f N :=
  let ⟨X, φ, hX, hN, hs⟩ := h
  ⟨X, φ, hEE.isGradient hX, hN, hEE.isStdCut hs⟩

/-- A low part of a tame Morse function is one for ends which agree. -/
theorem hasMorseLow (h : E.HasMorseLow N) : E'.HasMorseLow N :=
  let ⟨f, N₀, hf, hN₀, h'⟩ := h
  ⟨f, N₀, hEE.isMorse hf, hEE.isNodeOf hN₀, h'⟩

/-- A move is a move for ends which agree. -/
theorem isMove (h : E.IsMove N N') : E'.IsMove N N' :=
  h.imp_right fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃.imp_left fun h => ⟨hEE.hasMorseLow h.1, h.2⟩⟩

/-- Ends which agree have the same joined nodes. -/
theorem areNodesJoined_iff : E.AreNodesJoined f g ↔ E'.AreNodesJoined f g :=
  ⟨fun h a b ha hb =>
      (h a b (hEE.symm.isNodeOf ha) (hEE.symm.isNodeOf hb)).mono fun _ _ => hEE.isMove,
    fun h a b ha hb => (h a b (hEE.isNodeOf ha) (hEE.isNodeOf hb)).mono fun _ _ => hEE.symm.isMove⟩

end Agree

/-- **Transport.**  If the nodes of two functions are joined, so are those of their images. -/
theorem AreNodesJoined.map (h : E.AreNodesJoined f g) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) :
    (E.map ψ).AreNodesJoined (f ∘ ψ.symm) (g ∘ ψ.symm) := by
  intro a b ha hb
  have back : ∀ {u : M → ℝ} {a : Node M'}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u →
      (E.map ψ).IsNodeOf (u ∘ ψ.symm) a → E.IsNodeOf u (a.map ψ.symm) := fun hu ha => by
    have := agree_map_symm.symm.isNodeOf
      (ha.map (ψ := ψ.symm) (hu.comp ψ.symm.contMDiff))
    rwa [show (_ ∘ ψ.symm) ∘ ψ.symm.symm = _ from comp_symm_comp] at this
  have key : ∀ N N' : Node M, Relation.EqvGen E.IsMove N N' →
      Relation.EqvGen (E.map ψ).IsMove (N.map ψ) (N'.map ψ) := fun N N' h => by
    induction h with
    | rel _ _ h => exact .rel _ _ h.map
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have := key _ _ (h _ _ (back hf ha) (back hg hb))
  rwa [Cerf.Node.map_symm_map, Cerf.Node.map_symm_map] at this

end Ends

end HandleCalculus

end
