/-
The genus of the boundary of the part below the surface of the diagram.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.LowerBody
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.SurfaceType
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.BetaBody
import Canon.Lemmas.Surface.ClosedType

/-!
# The boundary of the body below the surface

Pushing the finger up carries the surface of the diagram onto the middle level less an open disc,
so it has the genus `n` of that level and one circle; the boundary outside the marked disc is a
copy of the complement of that disc, of genus `k`.  They meet in the circle, so together they are
a closed surface of genus `n + k`, and so is the face of the straightened part.

These are lemmas of `Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.LowerFace`, over fewer
files.

## Main results

* `BorderedFloer.IsMiddleFlow.isOfType_middle`, `BorderedFloer.IsMiddleFlow.isOfType_lowerFace`,
  `BorderedFloer.IsMiddleFlow.isOfType_straightFace`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Topology
open FurtherProofs.ImmersedCurves BorderedFloer BorderedFloer.IsMiddleFlow

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace BorderedFloer

open _root_.Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ low high c : ℝ} {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}
  {ψ : Z.Surface ≃ₜ M.carrier} {n : ℕ} {e : Fin n → Sutured.SlabPoint → W.carrier}
  {b : Fin n → Circle → W.carrier}

/-- A parametrisation of the open disc of radius three quarters, the unit disc going onto the
disc of radius one half. -/
theorem exists_discScale : ∃ σ : E2 → ℂ, IsOpenEmbedding σ ∧
    (∀ v, ‖σ v‖ < 3 / 4 ∧ (‖σ v‖ < 1 / 2 ↔ ‖v‖ < 1) ∧ (‖σ v‖ = 1 / 2 ↔ ‖v‖ = 1)) ∧
      ∀ z : ℂ, ‖z‖ < 3 / 4 → ∃ v, σ v = z := by
  let L : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  set σ : E2 → ℂ := fun v => (3 / 4 / (‖v‖ + 1 / 2)) • L v
  set τ : ℂ → E2 := fun z => L.symm ((1 / 2 / (3 / 4 - ‖z‖)) • z)
  have hpos : ∀ v : E2, 0 < ‖v‖ + 1 / 2 := fun v => by positivity
  have hn : ∀ v, ‖σ v‖ = 3 / 4 * ‖v‖ / (‖v‖ + 1 / 2) := fun v => by
    have := hpos v
    rw [norm_smul, L.norm_map, Real.norm_of_nonneg (by positivity)]
    ring
  have hlt : ∀ v, ‖σ v‖ < 3 / 4 := fun v => by
    rw [hn, div_lt_iff₀ (hpos v)]
    linarith
  have hτσ : ∀ v, τ (σ v) = v := fun v => by
    have := hpos v
    have h1 : (1 / 2 / (3 / 4 - ‖σ v‖)) * (3 / 4 / (‖v‖ + 1 / 2)) = 1 := by
      rw [hn]
      field_simp
      ring
    simp only [τ, σ] at h1 ⊢
    rw [smul_smul, h1, one_smul, L.symm_apply_apply]
  have hστ : ∀ z : ℂ, ‖z‖ < 3 / 4 → σ (τ z) = z := fun z hz => by
    have hd : 0 < 3 / 4 - ‖z‖ := by linarith
    have h2 : ‖τ z‖ = 1 / 2 / (3 / 4 - ‖z‖) * ‖z‖ := by
      rw [L.symm.norm_map, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : 3 / 4 / (‖τ z‖ + 1 / 2) * (1 / 2 / (3 / 4 - ‖z‖)) = 1 := by
      have h3 : ‖τ z‖ + 1 / 2 = 3 / 4 * (1 / 2 / (3 / 4 - ‖z‖)) := by
        rw [h2]
        linear_combination -(div_mul_cancel₀ (1 / 2 : ℝ) hd.ne')
      rw [h3, div_mul_eq_mul_div, div_self (by positivity)]
    simp only [σ, τ] at h1 ⊢
    rw [L.apply_symm_apply, smul_smul, h1, one_smul]
  have hc : Continuous σ :=
    (continuous_const.div (by fun_prop) fun v => (hpos v).ne').smul L.continuous
  refine ⟨σ, .of_continuous_injective_isOpenMap hc
    (fun v w h => by rw [← hτσ v, h, hτσ]) fun V hV => ?_, fun v => ⟨hlt v, ?_, ?_⟩,
    fun z hz => ⟨_, hστ z hz⟩⟩
  · have he : σ '' V = ball 0 (3 / 4) ∩ τ ⁻¹' V := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨mem_ball_zero_iff.2 (hlt v), show τ (σ v) ∈ V by rwa [hτσ]⟩
      · rintro ⟨hz, hzV⟩
        exact ⟨τ z, hzV, hστ z (mem_ball_zero_iff.1 hz)⟩
    rw [he]
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ball hV
    exact L.symm.continuous.comp_continuousOn ((continuousOn_const.div (by fun_prop) fun z hz =>
      (sub_pos.2 (mem_ball_zero_iff.1 hz)).ne').smul continuousOn_id)
  · rw [hn, div_lt_iff₀ (hpos v)]
    constructor <;> intro h <;> linarith
  · rw [hn, div_eq_iff (hpos v).ne']
    constructor <;> intro h <;> linarith

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (hs : IsUpperSlabs W f high c Θ e b) (hψ : IsLanded W f v δ low high c Θ ψ)

include F hs

/-- The middle level has as many handles as there are slabs above it. -/
theorem isOfType_middle : Surface.IsOfType {q | f q = c} n 0 0 := by
  have hconn : IsConnected ({q | f q = c} \ ⋃ i, middleRim e i) := by
    simpa only [← hs.range_circle] using hs.isConnected
  obtain ⟨g, hg⟩ := F.exists_isOfType_middle hs
  rwa [hs.slabsInBody.genus_eq hs.component_ball hconn hg]

include hψ

/-- **The boundary of the part below the surface** is a closed surface of genus `n + k`. -/
theorem isOfType_lowerFace :
    Surface.IsOfType (lowerFace W f δ c Θ ψ) (n + k) 0 0 := by
  have hc := F.middle_pos
  have hlid := F.lidHeight_mem
  have hd0 : ∀ x, ((0 : ℝ), x) ∈ columnDomain W f δ low high Θ := fun x =>
    .inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩
  obtain ⟨P, hP, -⟩ := F.exists_homeomorph_push hψ
  obtain ⟨σ, hσ, hσn, hσs⟩ := exists_discScale
  set g := polygonColumn W f δ c Θ ψ
  set T := tubeDomain high c
  set L : Set W.carrier := {q | f q = c}
  have hT : ∀ z : ℂ, ‖z‖ < 3 / 4 → ((floorHeight c ‖z‖, z) : ℝ × ℂ) ∈ T := fun z hz =>
    ⟨⟨(floorHeight_mem hc _).1, (floorHeight_mem hc _).2.trans hlid.1.le⟩,
      mem_closedBall_zero_iff.2 hz.le⟩
  have hface : ∀ z : ℂ, ‖z‖ < 3 / 4 → g (floorHeight c ‖z‖, z) ∈ fingerSurface W f δ c Θ ψ ∪
      column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) := fun z hz => by
    rcases le_or_gt ‖z‖ (1 / 2) with h | h
    · refine .inr ⟨_, ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩, ?_⟩
      show column W f δ c Θ 0 _ = column W f δ c Θ (floorHeight c ‖z‖) _
      rw [floorHeight_of_le_half hc h]
    · refine .inl ((F.lowerGap_eq_zero_iff hψ ?_).1 ?_)
      · rw [F.f_polygonColumn hψ ⟨(hT z hz).1.1, (hT z hz).1.2.trans_lt hlid.2⟩ hz.le]
        exact (floorHeight_mem hc _).2.trans_lt hlid.1
      · rw [F.lowerGap_polygonColumn hψ (hT z hz), capExtend_of_le h.le, sub_self]
  have hupper : ∀ z : ℂ, ‖z‖ < 3 / 4 → g (floorHeight c ‖z‖, z) ∈ upperPart W f δ c Θ ψ :=
    fun z hz => by
      rcases le_or_gt ‖z‖ (5 / 8) with h | h
      · refine .inr ⟨(floorHeight c ‖z‖, _), ⟨⟨z, mem_closedBall_zero_iff.2 h, rfl⟩, ?_⟩, rfl⟩
        show floorHeight c ‖z‖ ∈ Icc (fingerTop c ψ (ψ (Z.planePoint z))) c
        rw [fingerTop_planePoint c ψ (hz.le.trans (by norm_num))]
        exact ⟨le_rfl, (floorHeight_mem hc _).2⟩
      · refine .inl (show c ≤ f (g (floorHeight c ‖z‖, z)) from ge_of_eq ?_)
        rw [F.f_polygonColumn hψ ⟨(hT z hz).1.1, (hT z hz).1.2.trans_lt hlid.2⟩ hz.le,
          floorHeight_of_le hc.le h.le]
  let d : E2 → L := fun v => ⟨P ⟨_, hupper _ (hσn v).1⟩, (hP _).1 (hface _ (hσn v).1)⟩
  have hdinv : ∀ v hm, P.symm ⟨(d v : W.carrier), hm⟩ = ⟨_, hupper _ (hσn v).1⟩ :=
    fun v hm => P.symm_apply_apply _
  have hdc : Continuous d := by
    refine (continuous_subtype_val.comp
      (P.continuous.comp (Continuous.subtype_mk ?_ _))).subtype_mk _
    exact (F.continuousOn_tubeDomain hψ).comp_continuous
      (((continuous_floorHeight c).comp hσ.continuous.norm).prodMk hσ.continuous)
      fun v => hT _ (hσn v).1
  have hdi : Injective d := fun v w h => by
    have h1 := congrArg Subtype.val
      (P.injective (Subtype.ext (congrArg (fun x : L => (x : W.carrier)) h)))
    exact hσ.injective (congrArg Prod.snd
      (F.injOn_tubeDomain hψ (hT _ (hσn v).1) (hT _ (hσn w).1) h1) :)
  let j : L → upperPart W f δ c Θ ψ := fun y => P.symm ⟨y, ge_of_eq y.2⟩
  have hjc : Continuous j := P.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hjd : ∀ v, j (d v) = ⟨_, hupper _ (hσn v).1⟩ := fun v => hdinv v _
  have hjface : ∀ y : L, (j y : W.carrier) ∈ fingerSurface W f δ c Θ ψ ∪
      column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) := fun y => by
    rw [hP, P.apply_symm_apply]
    exact y.2
  have hdo : IsOpenMap d := fun V hV => by
    set O := g '' (Ico 0 high ×ˢ ball 0 (3 / 4)) ∩ {q | f q < lidHeight high c}
    have hO : IsOpen O := (F.isOpen_image_polygonColumn hψ le_rfl).inter
      (isOpen_lt F.height.contMDiff.continuous continuous_const)
    have hOT : O ⊆ g '' T := by
      rintro q ⟨⟨a, ⟨ha, hz⟩, rfl⟩, hq⟩
      refine ⟨a, ⟨⟨ha.1, ?_⟩, ball_subset_closedBall hz⟩, rfl⟩
      rw [← F.f_polygonColumn hψ ha (mem_ball_zero_iff.1 hz).le]
      exact le_of_lt hq
    have hproj : ContinuousOn (fun q => (invFunOn g T q).2) O :=
      (continuous_snd.comp_continuousOn (Jordan.continuousOn_invFunOn
        (isCompact_Icc.prod (isCompact_closedBall _ _)) (F.continuousOn_tubeDomain hψ)
        (F.injOn_tubeDomain hψ))).mono hOT
    set V' := O ∩ (fun q => (invFunOn g T q).2) ⁻¹' (σ '' V)
    have hV' : IsOpen V' := hproj.isOpen_inter_preimage hO (hσ.isOpenMap V hV)
    convert (hV'.preimage (continuous_subtype_val.comp hjc)) using 1
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      show (j (d v) : W.carrier) ∈ V'
      rw [hjd]
      have hm := hT _ (hσn v).1
      refine ⟨⟨⟨_, ⟨⟨hm.1.1, hm.1.2.trans_lt hlid.2⟩, mem_ball_zero_iff.2 (hσn v).1⟩, rfl⟩, ?_⟩,
        v, hv, ?_⟩
      · show f (g _) < lidHeight high c
        rw [F.f_polygonColumn hψ ⟨hm.1.1, hm.1.2.trans_lt hlid.2⟩ (hσn v).1.le]
        exact (floorHeight_mem hc _).2.trans_lt hlid.1
      · show σ v = (invFunOn g T (g _)).2
        rw [(F.injOn_tubeDomain hψ).leftInvOn_invFunOn hm]
    · rintro ⟨⟨⟨⟨a, z⟩, ⟨ha, hz⟩, he⟩, hlt⟩, v, hv, hvq⟩
      rw [mem_ball_zero_iff] at hz
      replace he : g (a, z) = (j y : W.carrier) := he
      replace hlt : f (j y : W.carrier) < lidHeight high c := hlt
      have haT : ((a, z) : ℝ × ℂ) ∈ T := by
        refine ⟨⟨ha.1, ?_⟩, mem_closedBall_zero_iff.2 hz.le⟩
        rw [← he, F.f_polygonColumn hψ ha hz.le] at hlt
        exact hlt.le
      replace hvq : σ v = (invFunOn g T (j y : W.carrier)).2 := hvq
      rw [← he, (F.injOn_tubeDomain hψ).leftInvOn_invFunOn haT] at hvq
      have hfloor : a = floorHeight c ‖z‖ := by
        rcases hjface y with hfs | ⟨_, ⟨w, hw, rfl⟩, hwe⟩
        · have h0 := (F.lowerGap_eq_zero_iff hψ hlt).2 hfs
          rw [← he, F.lowerGap_polygonColumn hψ haT, sub_eq_zero] at h0
          have hhalf : 1 / 2 ≤ ‖z‖ := not_lt.1 fun hl => by
            linarith [capExtend_neg hc hl, ha.1, show capExtend c ‖z‖ = a from h0]
          rw [capExtend_of_le hhalf] at h0
          exact h0.symm
        · rw [mem_closedBall_zero_iff] at hw
          obtain ⟨rfl, rfl⟩ : (0 : ℝ) = a ∧ w = z := Prod.ext_iff.1
            ((F.polygonColumn_eq_iff hψ (a := (0, w)) ⟨le_rfl, hc.trans F.mem.2⟩
              (hw.trans (by norm_num)) ha hz.le).1 (hwe.trans he.symm))
          rw [floorHeight_of_le_half hc hw]
      refine ⟨v, hv, Subtype.ext ?_⟩
      have hjy : j y = j (d v) := by
        rw [hjd]
        refine Subtype.ext (he.symm.trans ?_)
        simp only [show σ v = z from hvq, hfloor]
      exact (congrArg (fun x : {q | c ≤ f q} => (x : W.carrier)) (P.symm.injective hjy)).symm
  have hd : IsOpenEmbedding d := .of_continuous_injective_isOpenMap hdc hdi hdo
  have hL := F.isOfType_middle hs
  -- the surface is the level less the disc
  set A := fingerSurface W f δ c Θ ψ
  set B := column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ
  have hdisj : ∀ {z : ℂ}, ‖z‖ < 1 / 2 → g (0, z) ∉ A := fun {z} hz hA => by
    have hm : ((0 : ℝ), z) ∈ T :=
      ⟨⟨le_rfl, (hc.trans hlid.1).le⟩, mem_closedBall_zero_iff.2 (hz.le.trans (by norm_num))⟩
    have h0 := (F.lowerGap_eq_zero_iff hψ (by
      rw [F.f_polygonColumn hψ ⟨le_rfl, hc.trans F.mem.2⟩ (hz.le.trans (by norm_num))]
      exact hc.trans hlid.1)).2 hA
    rw [F.lowerGap_polygonColumn hψ hm, sub_zero] at h0
    exact (capExtend_neg hc hz).ne h0
  have hmem : ∀ y : L, (j y : W.carrier) ∈ A ↔ y ∈ (d '' ball 0 1)ᶜ := fun y => by
    constructor
    · rintro hA ⟨v, hv, rfl⟩
      have h12 := (hσn v).2.1.2 (mem_ball_zero_iff.1 hv)
      rw [hjd, show ((⟨_, hupper _ (hσn v).1⟩ : upperPart W f δ c Θ ψ) : W.carrier) =
        g (floorHeight c ‖σ v‖, σ v) from rfl, floorHeight_of_le_half hc h12.le] at hA
      exact hdisj h12 hA
    · intro hy
      rcases hjface y with hA | ⟨_, ⟨w, hw, rfl⟩, hwe⟩
      · exact hA
      rw [mem_closedBall_zero_iff] at hw
      rcases hw.lt_or_eq with hw | hw
      swap
      · refine .inr ⟨_, ⟨w, ⟨mem_closedBall_zero_iff.2 (by rw [hw]; norm_num),
          fun hb => (mem_ball_zero_iff.1 hb).ne hw⟩, rfl⟩, ?_⟩
        show column W f δ c Θ (fingerTop c ψ _) _ = _
        rw [fingerTop_planePoint c ψ (by rw [hw]; norm_num), floorHeight_of_le_half hc hw.le]
        exact hwe
      exfalso
      obtain ⟨v, hv⟩ := hσs w (hw.trans (by norm_num))
      refine hy ⟨v, mem_ball_zero_iff.2 ((hσn v).2.1.1 (hv ▸ hw)), Subtype.ext ?_⟩
      have hjy : j (d v) = j y := by
        rw [hjd]
        refine Subtype.ext (Eq.trans ?_ hwe)
        show g (floorHeight c ‖σ v‖, σ v) = g (0, w)
        rw [hv, floorHeight_of_le_half hc hw.le]
      exact congrArg (fun x : {q | c ≤ f q} => (x : W.carrier)) (P.symm.injective hjy)
  let eA : ↥((d '' ball 0 1)ᶜ) ≃ₜ A :=
    { toFun := fun y => ⟨j y.1, (hmem _).2 y.2⟩
      invFun := fun q => ⟨⟨P ⟨q, (upperPart_inter_lowerPart (F := F) hψ).ge q.2 |>.1⟩,
        (hP _).1 (.inl q.2)⟩, (hmem _).1 (by
          simp only [j, P.symm_apply_apply]
          exact q.2)⟩
      left_inv := fun y => by simp [j]
      right_inv := fun q => by simp [j]
      continuous_toFun :=
        (continuous_subtype_val.comp (hjc.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (P.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _).subtype_mk _ }
  have hA : Surface.IsOfType A n (0 + 1) 0 :=
    (hL.compl_image_ball hd fun v => hL.isPlanarAt_of_closed _).of_homeomorph eA
  -- the outside is a copy of the complement of the marked disc
  have hcol : Continuous (column W f δ c Θ 0) := F.continuousOn_column.comp_continuous
    (f := fun x => ((0 : ℝ), x)) (by fun_prop) hd0
  have hcoli : Injective (column W f δ c Θ 0) := fun x y h =>
    (Prod.ext_iff.1 (F.injOn_column (hd0 x) (hd0 y) h)).2
  have : CompactSpace M.carrier := inferInstance
  let emb : Z.Surface → W.carrier := column W f δ c Θ 0 ∘ ψ
  have hemb : IsEmbedding emb :=
    ((hcol.isClosedEmbedding hcoli).isEmbedding).comp ψ.isEmbedding
  have hBeq : emb '' PointedMatchedCircle.Surface.markedComplement Z = B := by
    rw [Z.markedComplement_eq, image_comp, image_compl_eq ψ.bijective, ← image_comp]
    rfl
  let eB : PointedMatchedCircle.Surface.markedComplement Z ≃ₜ B :=
    (hemb.homeomorphImage _).trans (Homeomorph.setCongr hBeq)
  have hB : Surface.IsOfType B k (0 + 1) 0 := Z.isOfType_markedComplement.of_homeomorph eB
  let γ : Circle → W.carrier := fun u => g (0, (1 / 2 : ℝ) • (u : ℂ))
  have hnu : ∀ u : Circle, ‖(1 / 2 : ℝ) • (u : ℂ)‖ = 1 / 2 := fun u => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hγT : ∀ u : Circle, (((0 : ℝ), (1 / 2 : ℝ) • (u : ℂ)) : ℝ × ℂ) ∈ T := fun u =>
    ⟨⟨le_rfl, (hc.trans hlid.1).le⟩, mem_closedBall_zero_iff.2 (by rw [hnu]; norm_num)⟩
  have hγ : Continuous γ := (F.continuousOn_tubeDomain hψ).comp_continuous (by fun_prop) hγT
  have hγi : Injective γ := fun u u' h => Circle.ext (smul_right_injective ℂ (by norm_num)
    (congrArg Prod.snd (F.injOn_tubeDomain hψ (hγT u) (hγT u') h) :))
  have hrange : range γ = (fun z => g (0, z)) '' sphere 0 (1 / 2) := by
    ext q
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (hnu u), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      refine ⟨⟨(2 : ℝ) • z, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [norm_smul, hz, Real.norm_two]
        norm_num
      · simp [γ]
  have hAB : A ∩ B = range γ := by
    rw [hrange]
    ext q
    constructor
    · rintro ⟨hqA, x, hx, rfl⟩
      have hf0 : f (column W f δ c Θ 0 x) = 0 := F.f_column (hd0 x)
      rcases hqA with ⟨hq, -⟩ | ⟨_, ⟨z, ⟨hz, hzn⟩, rfl⟩, he⟩
      · exact absurd (hf0.symm.trans hq) hc.ne
      rw [mem_closedBall_zero_iff] at hz
      have hm := fingerTop_mem hc ψ (ψ (Z.planePoint z))
      have he' := F.injOn_column (hψ.fingerSet_mem_domain
        ⟨z, mem_closedBall_zero_iff.2 (hz.trans (by norm_num)), rfl⟩
        ⟨hm.1, hm.2.trans_lt F.mem.2⟩) (hd0 x) he
      simp only [Prod.mk.injEq, fingerTop_planePoint c ψ (hz.trans (by norm_num))] at he'
      obtain ⟨h0, rfl⟩ := he'
      refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (not_lt.1 fun h => ?_)
        (not_lt.1 fun h => hzn (mem_ball_zero_iff.2 h))), rfl⟩
      rw [floorHeight_of_half_lt hc h] at h0
      exact (capHeight_mem hc h).1.ne' h0
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      refine ⟨.inr ⟨_, ⟨z, ⟨mem_closedBall_zero_iff.2 (by rw [hz]; norm_num),
        fun hb => (mem_ball_zero_iff.1 hb).ne hz⟩, rfl⟩, ?_⟩, ψ (Z.planePoint z), ?_, rfl⟩
      · show column W f δ c Θ (fingerTop c ψ _) _ = column W f δ c Θ 0 _
        rw [fingerTop_planePoint c ψ (by rw [hz]; norm_num), floorHeight_of_le_half hc hz.le]
      · exact fun hmem => (mem_ball_zero_iff.1 ((mem_fingerSet_iff ψ (by rw [hz]; norm_num)
          (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (by norm_num)))).1 hmem)).ne hz
  have hγA : ∀ x : A, (x : W.carrier) ∈ range γ → ¬Surface.IsPlanarAt x := fun x hx => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := eA.surjective x
    rw [Surface.isPlanarAt_homeomorph_iff eA]
    have he : ((d '' ball 0 1)ᶜ : Set L) = (⋃ _j : Fin 1, d '' ball 0 1)ᶜ := by rw [iUnion_const]
    rw [← Surface.isPlanarAt_homeomorph_iff (Homeomorph.setCongr he),
      Surface.not_isPlanarAt_compl_iUnion_iff (fun y => hL.isPlanarAt_of_closed y)
        fun _ => hd.continuous, iUnion_const]
    rw [hrange] at hx
    obtain ⟨z, hz, hzy⟩ := hx
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨v, hv⟩ := hσs z (by rw [hz]; norm_num)
    refine ⟨v, mem_sphere_zero_iff_norm.2 ((hσn v).2.2.1 (hv ▸ hz)), ?_⟩
    have hjy : j (d v) = j y := by
      rw [hjd]
      refine Subtype.ext (Eq.trans ?_ (hzy : g (0, z) = (j y : W.carrier)))
      show g (floorHeight c ‖σ v‖, σ v) = g (0, z)
      rw [hv, floorHeight_of_le_half hc hz.le]
    exact Subtype.ext
      (congrArg (fun x : {q | c ≤ f q} => (x : W.carrier)) (P.symm.injective hjy))
  have hγB : ∀ x : B, (x : W.carrier) ∈ range γ → ¬Surface.IsPlanarAt x := fun x hx => by
    obtain ⟨y, rfl⟩ := eB.surjective x
    rw [Surface.isPlanarAt_homeomorph_iff eB, Z.not_isPlanarAt_markedComplement_iff]
    rw [hrange] at hx
    obtain ⟨z, hz, hzy⟩ := hx
    exact ⟨z, hz, hemb.injective hzy⟩
  show Surface.IsOfType ↥(A ∪ B) (n + k) 0 0
  exact hA.union_of_inter_eq_range hB hγ hγi hAB hγA hγB

/-- **The face of the straightened part** is a closed surface of genus `n + k`. -/
theorem isOfType_straightFace :
    Surface.IsOfType (straightFace W f δ c Θ ψ) (n + k) 0 0 := by
  obtain ⟨Q, hQ, -, -⟩ := F.exists_homeomorph_straightPart hψ
  have hsub := F.straightFace_subset hψ
  have hsub' : lowerFace W f δ c Θ ψ ⊆ lowerPart W f δ c Θ ψ := by
    rw [← (F.isManifold_lowerPart hψ).2]
    exact Subtype.coe_image_subset _ _
  refine (F.isOfType_lowerFace hs hψ).of_homeomorph
    { toFun := fun q => ⟨Q.symm ⟨q, hsub' q.2⟩, (hQ _).2 (by simp [q.2])⟩
      invFun := fun q => ⟨Q ⟨q, hsub q.2⟩, (hQ _).1 q.2⟩
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := (continuous_subtype_val.comp (Q.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (Q.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }

end IsMiddleFlow

end BorderedFloer

end FurtherProofs.ImmersedCurves
