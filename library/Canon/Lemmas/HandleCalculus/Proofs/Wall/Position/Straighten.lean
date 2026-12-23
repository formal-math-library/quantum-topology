/-
A transverse crossing of two spheres straightened to a fibre.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Position.Transverse
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Straightening a crossing

A sphere which crosses the core of a sphere tube transversally is, in a small box about the
crossing, a graph over the fibre.  Pushing the graph along the core onto the fibre is a family of
embeddings, so an ambient isotopy makes the sphere a fibre there, without new crossings.

## Main definitions

* `HandleCalculus.Wall.fibreBox`: a box of a sphere tube about a point of its core.

## Main results

* `HandleCalculus.Wall.exists_isotopy_fibre`: a transverse crossing becomes a fibre.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- A map has injective differential where a composite with it has. -/
private theorem injective_mfderiv_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {c : S2 → M.carrier} {h : M.carrier → N} {g : S2 → N} {x : S2}
    (hc : MDifferentiableAt (𝓡 2) (𝓡∂ 4) c x) (hh : MDifferentiableAt (𝓡∂ 4) I h (c x))
    (hev : h ∘ c =ᶠ[𝓝 x] g) (hg : Injective (mfderiv (𝓡 2) I g x)) :
    Injective (mfderiv (𝓡 2) (𝓡∂ 4) c x) := by
  rw [← hev.mfderiv_eq, mfderiv_comp x hh hc] at hg
  exact Injective.of_comp (f := mfderiv (𝓡∂ 4) I h (c x)) hg

/-- The parametrised core of a sphere tube is an immersion. -/
theorem IsSphereTube.injective_mfderiv_core (hF : IsSphereTube M F) (x : S2) :
    Injective (mfderiv (𝓡 2) (𝓡∂ 4) (fun y : S2 => F (y, 0)) x) := by
  refine injective_mfderiv_of_comp (g := id) (h := fun y => (sphereCoords F y).1)
    (hF.contMDiff_core.mdifferentiableAt (by simp))
    ((contMDiffAt_fst.comp _ (hF.contMDiffAt_sphereCoords (mem_range_self _))).mdifferentiableAt
      (by simp))
    (Eventually.of_forall fun y => by simp [hF.sphereCoords_apply]) ?_
  rw [mfderiv_id]
  exact fun u v huv => huv

/-- The parametrised core of a sphere tube is injective. -/
theorem IsSphereTube.injective_core (hF : IsSphereTube M F) :
    Injective fun y : S2 => F (y, 0) :=
  fun _ _ h => (Prod.ext_iff.1 (hF.injective h)).1

/-- The box of a sphere tube about the point of the core over `p`: a set `A` of the chart at `p`
times a set `B` of the fibre. -/
def fibreBox (F : SphereModel → M.carrier) (p : S2) (A B : Set R2) : Set M.carrier :=
  F '' (((chartAt R2 p).symm '' A) ×ˢ B)

/-- A point lies in a box when its coordinates do. -/
theorem IsSphereTube.mem_fibreBox_iff (hF : IsSphereTube M F) {p : S2} {A B : Set R2}
    (hA : A ⊆ (chartAt R2 p).target) {y : M.carrier} :
    y ∈ fibreBox F p A B ↔ y ∈ range F ∧ (sphereCoords F y).1 ∈ (chartAt R2 p).source ∧
      chartAt R2 p (sphereCoords F y).1 ∈ A ∧ (sphereCoords F y).2 ∈ B := by
  constructor
  · rintro ⟨⟨_, w⟩, ⟨⟨u, hu, rfl⟩, hw⟩, rfl⟩
    rw [hF.sphereCoords_apply]
    exact ⟨mem_range_self _, (chartAt R2 p).map_target (hA hu),
      by rwa [(chartAt R2 p).right_inv (hA hu)], hw⟩
  · rintro ⟨⟨⟨u, w⟩, rfl⟩, hs, h1, h2⟩
    rw [hF.sphereCoords_apply] at hs h1 h2
    exact ⟨(u, w), ⟨⟨_, h1, (chartAt R2 p).left_inv hs⟩, h2⟩, rfl⟩

/-- An open box is open. -/
theorem IsSphereTube.isOpen_fibreBox (hF : IsSphereTube M F) {p : S2} {A B : Set R2}
    (hA : IsOpen A) (hA' : A ⊆ (chartAt R2 p).target) (hB : IsOpen B) :
    IsOpen (fibreBox F p A B) :=
  hF.isOpenEmbedding.isOpenMap _
    (((chartAt R2 p).symm.isOpen_image_of_subset_source hA hA').prod hB)

/-- A compact box is closed. -/
theorem IsSphereTube.isClosed_fibreBox (hF : IsSphereTube M F) {p : S2} {A B : Set R2}
    (hA : IsCompact A) (hA' : A ⊆ (chartAt R2 p).target) (hB : IsCompact B) :
    IsClosed (fibreBox F p A B) :=
  (((hA.image_of_continuousOn ((chartAt R2 p).continuousOn_symm.mono hA')).prod hB).image
    hF.isOpenEmbedding.continuous).isClosed

/-- Over its crossing a transverse sphere has a box in which it is a graph over a disc of the
fibre. -/
private theorem exists_graphBox (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {p q : S2}
    (hpq : F (p, 0) = F' (q, 0)) (htr : IsTransverseAt F F' q) {O : Set M.carrier}
    (hO : IsOpen O) (hpO : F (p, 0) ∈ O) :
    ∃ δ ε : ℝ, 0 < ε ∧ ε < δ ∧ closedBall (chartAt R2 p p) δ ⊆ (chartAt R2 p).target ∧
      fibreBox F p (closedBall (chartAt R2 p p) δ) (closedBall 0 δ) ⊆ O ∧
      (∀ x : S2, F' (x, 0) ∈ fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ) →
        IsTransverseAt F F' x) ∧
      InjOn (fun x : S2 => (sphereCoords F (F' (x, 0))).2)
        ((fun x => F' (x, 0)) ⁻¹' fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ)) ∧
      closedBall 0 ε ⊆ (fun x : S2 => (sphereCoords F (F' (x, 0))).2) ''
        ((fun x => F' (x, 0)) ⁻¹' fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ)) ∧
      ∀ x : S2, F' (x, 0) ∈ fibreBox F p (closedBall (chartAt R2 p p) δ) (closedBall 0 ε) →
        F' (x, 0) ∈ fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ) := by
  have hbox₀ : ∀ A B, fibreBox F p A B = F '' (((chartAt R2 p).symm '' A) ×ˢ B) := fun _ _ => rfl
  have hps := mem_chart_source R2 p
  have hpt := mem_chart_target R2 p
  have hiff : ∀ {A B : Set R2}, A ⊆ (chartAt R2 p).target → ∀ y, y ∈ fibreBox F p A B →
      (sphereCoords F y).2 ∈ B := fun hA y hy => ((hF.mem_fibreBox_iff hA).1 hy).2.2.2
  have hBo : ∀ {A B : Set R2}, IsOpen A → A ⊆ (chartAt R2 p).target → IsOpen B →
      IsOpen (fibreBox F p A B) := hF.isOpen_fibreBox
  simp only [hbox₀] at hiff hBo ⊢
  generalize chartAt R2 p = χ at hps hpt hiff hBo ⊢
  let c : S2 → M.carrier := fun x => F' (x, 0)
  let b : S2 → R2 := fun x => (sphereCoords F (c x)).2
  have hc : Continuous c := hF'.contMDiff_core.continuous
  have hD : IsOpen (c ⁻¹' range F) := hF.isOpenEmbedding.isOpen_range.preimage hc
  have hqD : q ∈ c ⁻¹' range F := ⟨_, hpq⟩
  have hd : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b q :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hD.mem_nhds hqD) fun x hx =>
        hF.contMDiffAt_normalAlong hF'.contMDiff_core.contMDiffAt hx) htr
  obtain ⟨e, heq, he⟩ := hd
  have hbq : b q = 0 := by simp only [b, c, ← hpq, hF.sphereCoords_apply]
  set U := e.source ∩ c ⁻¹' range F
  have hU : IsOpen U := e.open_source.inter hD
  have hmem : F (p, 0) ∈ (c '' Uᶜ)ᶜ ∩ O := by
    refine ⟨?_, hpO⟩
    rintro ⟨x, hx, hxe⟩
    exact hx (hF'.injective_core (hxe.trans hpq) ▸ ⟨heq, hqD⟩)
  have hsym : ContinuousAt (fun z : R2 × R2 => χ.symm z.1) (χ p, 0) :=
    (χ.continuousAt_symm hpt).comp (x := (χ p, (0 : R2))) continuousAt_fst
  have hbase : F (χ.symm (χ p), 0) = F (p, 0) := by rw [χ.left_inv hps]
  have hpair : ContinuousAt (fun z : R2 × R2 => F (χ.symm z.1, z.2)) (χ p, 0) :=
    ContinuousAt.comp (g := F) (f := fun z : R2 × R2 => (χ.symm z.1, z.2))
      hF.isOpenEmbedding.continuous.continuousAt (hsym.prodMk continuousAt_snd)
  have hnhd : (c '' Uᶜ)ᶜ ∩ O ∈ 𝓝 (F (χ.symm (χ p), 0)) := by
    rw [hbase]
    exact ((hU.isClosed_compl.isCompact.image hc).isClosed.isOpen_compl.inter hO).mem_nhds hmem
  have h1 : ∀ᶠ z : R2 × R2 in 𝓝 (χ p, 0), z.1 ∈ χ.target ∧
      F (χ.symm z.1, z.2) ∈ (c '' Uᶜ)ᶜ ∩ O :=
    (continuousAt_fst.eventually_mem (χ.open_target.mem_nhds hpt)).and
      (hpair.eventually_mem hnhd)
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 h1
  have hmk : ∀ u ∈ closedBall (χ p) δ, ∀ w ∈ closedBall (0 : R2) δ,
      u ∈ χ.target ∧ F (χ.symm u, w) ∈ (c '' Uᶜ)ᶜ ∩ O := fun u hu w hw =>
    hball (show (u, w) ∈ closedBall (χ p, (0 : R2)) δ by
      rw [← closedBall_prod_same]; exact ⟨hu, hw⟩)
  have ht : closedBall (χ p) δ ⊆ χ.target := fun u hu => (hmk u hu 0 (mem_closedBall_self hδ.le)).1
  have hbox : ∀ {A B : Set R2}, A ⊆ closedBall (χ p) δ → B ⊆ closedBall 0 δ →
      ∀ x, c x ∈ F '' ((χ.symm '' A) ×ˢ B) → x ∈ U := by
    rintro A B hA hB x ⟨⟨_, w⟩, ⟨⟨u, hu, rfl⟩, hw⟩, hx⟩
    by_contra hxU
    exact (hmk u (hA hu) w (hB hw)).2.1 ⟨x, hxU, hx.symm⟩
  have hW : IsOpen (c ⁻¹' (F '' ((χ.symm '' ball (χ p) δ) ×ˢ ball 0 δ))) :=
    (hBo isOpen_ball (ball_subset_closedBall.trans ht) isOpen_ball).preimage hc
  have hqW : q ∈ c ⁻¹' (F '' ((χ.symm '' ball (χ p) δ) ×ˢ ball 0 δ)) :=
    ⟨(p, 0), ⟨⟨χ p, mem_ball_self hδ, χ.left_inv hps⟩, mem_ball_self hδ⟩, hpq⟩
  have hnh : b '' (c ⁻¹' (F '' ((χ.symm '' ball (χ p) δ) ×ˢ ball 0 δ))) ∈ 𝓝 (0 : R2) := by
    have h : b '' (c ⁻¹' (F '' ((χ.symm '' ball (χ p) δ) ×ˢ ball 0 δ))) ∈ 𝓝 (b q) := by
      rw [he heq]
      show _ ∈ 𝓝 (e.toOpenPartialHomeomorph q)
      rw [← e.toOpenPartialHomeomorph.map_nhds_eq heq]
      exact mem_map.2 (mem_of_superset (inter_mem (hW.mem_nhds hqW) (e.open_source.mem_nhds heq))
        fun x hx => ⟨x, hx.1, he hx.2⟩)
    rwa [hbq] at h
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hnh
  have hinj : InjOn b U := fun x hx y hy h =>
    e.toPartialEquiv.injOn hx.1 hy.1 (by rwa [← he hx.1, ← he hy.1])
  refine ⟨δ, min r (δ / 2), lt_min hr (half_pos hδ),
    (min_le_right _ _).trans_lt (half_lt_self hδ), ht, ?_, fun x hx => ?_, ?_,
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub, fun x hx => ?_⟩
  · rintro _ ⟨⟨_, w⟩, ⟨⟨u, hu, rfl⟩, hw⟩, rfl⟩
    exact (hmk u hu w hw).2.2
  · have hxU := hbox ball_subset_closedBall ball_subset_closedBall x hx
    have hdx : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b x := ⟨e, hxU.1, he⟩
    exact (hdx.mfderivToContinuousLinearEquiv (by simp)).bijective
  · exact hinj.mono fun x hx => hbox ball_subset_closedBall ball_subset_closedBall x hx
  · have hxU := hbox Subset.rfl
      (closedBall_subset_closedBall ((min_le_right _ _).trans (half_le_self hδ.le))) x hx
    have hbx : b x ∈ closedBall (0 : R2) r := closedBall_subset_closedBall (min_le_left _ _)
      (hiff ht _ hx)
    obtain ⟨x', hx', hxe⟩ := hsub hbx
    exact hinj (hbox ball_subset_closedBall ball_subset_closedBall x' hx') hxU hxe ▸ hx'

/-- The push of a graph over the fibre onto the fibre, cut off outside a disc of the fibre. -/
private def pushGraph (F F' : SphereModel → M.carrier) (p : S2) (ρ : R2 → ℝ) (z : ℝ × S2) :
    M.carrier :=
  F ((chartAt R2 p).symm (chartAt R2 p p + (1 - z.1 * ρ (sphereCoords F (F' (z.2, 0))).2) •
      (chartAt R2 p (sphereCoords F (F' (z.2, 0))).1 - chartAt R2 p p)),
    (sphereCoords F (F' (z.2, 0))).2)

/-- The push keeps the normal coordinate and stays in the box. -/
private theorem pushGraph_mem (hF : IsSphereTube M F) {p : S2} {ρ : R2 → ℝ}
    (hρ : ∀ w, ρ w ∈ Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : closedBall (chartAt R2 p p) δ ⊆ (chartAt R2 p).target) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : S2} (hx : F' (x, 0) ∈ fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ)) :
    pushGraph F F' p ρ (t, x) ∈ fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ) ∧
      (sphereCoords F (pushGraph F F' p ρ (t, x))).2 = (sphereCoords F (F' (x, 0))).2 ∧
      chartAt R2 p p + (1 - t * ρ (sphereCoords F (F' (x, 0))).2) •
        (chartAt R2 p (sphereCoords F (F' (x, 0))).1 - chartAt R2 p p) ∈
          (chartAt R2 p).target := by
  obtain ⟨-, -, h1, h2⟩ := (hF.mem_fibreBox_iff (ball_subset_closedBall.trans hδ)).1 hx
  set v := chartAt R2 p p + (1 - t * ρ (sphereCoords F (F' (x, 0))).2) •
    (chartAt R2 p (sphereCoords F (F' (x, 0))).1 - chartAt R2 p p) with hv
  have hm : v ∈ ball (chartAt R2 p p) δ := by
    have h0 : 0 ≤ 1 - t * ρ (sphereCoords F (F' (x, 0))).2 :=
      sub_nonneg.2 (mul_le_one₀ ht.2 (hρ _).1 (hρ _).2)
    rw [hv, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (mul_nonneg ht.1 (hρ _).1))).trans_lt (mem_ball_iff_norm.1 h1)
  refine ⟨⟨((chartAt R2 p).symm v, (sphereCoords F (F' (x, 0))).2), ⟨⟨v, hm, rfl⟩, h2⟩, rfl⟩, ?_,
    hδ (ball_subset_closedBall hm)⟩
  rw [pushGraph, hF.sphereCoords_apply]

/-- The push is smooth. -/
private theorem contMDiffAt_pushGraph (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {p : S2}
    {ρ : R2 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρI : ∀ w, ρ w ∈ Icc (0 : ℝ) 1) {δ : ℝ}
    (hδ : closedBall (chartAt R2 p p) δ ⊆ (chartAt R2 p).target) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : S2} (hx : F' (x, 0) ∈ fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ)) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ (pushGraph F F' p ρ) (t, x) := by
  obtain ⟨hr, hs, -, -⟩ := (hF.mem_fibreBox_iff (ball_subset_closedBall.trans hδ)).1 hx
  have hcc : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : ℝ × S2 => sphereCoords F (F' (z.2, 0))) (t, x) :=
    ContMDiffAt.comp (t, x) (g := fun y : S2 => sphereCoords F (F' (y, 0))) (f := Prod.snd)
      ((hF.contMDiffAt_sphereCoords hr).comp x (hF'.contMDiff_core.contMDiffAt (x := x)))
      (contMDiffAt_snd (I := 𝓘(ℝ)) (J := 𝓡 2))
  have hb := contMDiffAt_snd.comp (t, x) hcc
  have ha : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : ℝ × S2 => chartAt R2 p (sphereCoords F (F' (z.2, 0))).1) (t, x) :=
    ContMDiffAt.comp (t, x) (g := chartAt R2 p)
      (f := fun z : ℝ × S2 => (sphereCoords F (F' (z.2, 0))).1)
      ((contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := p)).contMDiffAt
        ((chartAt R2 p).open_source.mem_nhds hs))
      (contMDiffAt_fst.comp (t, x) hcc)
  refine hF.isLocalDiffeomorph.contMDiff.contMDiffAt.comp _ (ContMDiffAt.prodMk ?_ hb)
  have hsymm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt R2 p).symm (chartAt R2 p).target :=
    contMDiffOn_chart_symm
  refine ContMDiffAt.comp (t, x) (hsymm.contMDiffAt ((chartAt R2 p).open_target.mem_nhds
    (pushGraph_mem hF hρI hδ ht hx).2.2)) ?_
  exact contMDiffAt_const.add ((contMDiffAt_const.sub
    (contMDiffAt_fst.mul (hρ.contMDiff.contMDiffAt.comp _ hb))).smul (ha.sub contMDiffAt_const))

/-- An isotopy that follows a family moving the points of `V` only. -/
private theorem exists_isotopy_push (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {p : S2}
    {ρ : R2 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρI : ∀ w, ρ w ∈ Icc (0 : ℝ) 1) {δ ε : ℝ}
    (hδ : closedBall (chartAt R2 p p) δ ⊆ (chartAt R2 p).target)
    (hρ0 : ∀ w : R2, ε ≤ ‖w‖ → ρ w = 0)
    (htr : ∀ x : S2, F' (x, 0) ∈ fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ) →
      IsTransverseAt F F' x)
    (hinj : InjOn (fun x : S2 => (sphereCoords F (F' (x, 0))).2)
      ((fun x => F' (x, 0)) ⁻¹' fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ)))
    (hin : ∀ x : S2, F' (x, 0) ∈ fibreBox F p (closedBall (chartAt R2 p p) δ) (closedBall 0 ε) →
      F' (x, 0) ∈ fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ))
    {U : Set M.carrier} (hU : IsOpen U) (hF'U : sphereCore F' ⊆ U)
    (hBU : fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ) ⊆ U) :
    ∃ Φ, IsAmbientIsotopy M U Φ ∧
      (∀ x : S2, F' (x, 0) ∈ fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ) →
        Φ 1 (F' (x, 0)) = pushGraph F F' p ρ (1, x)) ∧
      ∀ x : S2, F' (x, 0) ∉ fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ) →
        Φ 1 (F' (x, 0)) = F' (x, 0) := by
  classical
  set B := fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ)
  set K := fibreBox F p (closedBall (chartAt R2 p p) δ) (closedBall 0 ε)
  let W : Set S2 := (fun x => F' (x, 0)) ⁻¹' B
  let P := pushGraph F F' p ρ
  let G : ℝ × S2 → M.carrier := fun z => if z.2 ∈ W then P z else F' (z.2, 0)
  have hBt : ball (chartAt R2 p p) δ ⊆ (chartAt R2 p).target := ball_subset_closedBall.trans hδ
  have hWo : IsOpen W :=
    (hF.isOpen_fibreBox isOpen_ball hBt isOpen_ball).preimage hF'.contMDiff_core.continuous
  have hKo : IsOpen ((fun x => F' (x, 0)) ⁻¹' Kᶜ) :=
    ((hF.isClosed_fibreBox (isCompact_closedBall _ _) hδ
      (isCompact_closedBall _ _)).isOpen_compl).preimage hF'.contMDiff_core.continuous
  have hGc : ∀ t x, F' (x, 0) ∉ K → G (t, x) = F' (x, 0) := by
    intro t x hx
    by_cases hxW : x ∈ W
    · obtain ⟨hr, hs, h1, -⟩ := (hF.mem_fibreBox_iff hBt).1 hxW
      have h0 : ρ (sphereCoords F (F' (x, 0))).2 = 0 := hρ0 _ <| le_of_not_gt fun hlt =>
        hx ((hF.mem_fibreBox_iff hδ).2
          ⟨hr, hs, ball_subset_closedBall h1, mem_closedBall_zero_iff.2 hlt.le⟩)
      simp only [G, P, if_pos hxW, pushGraph, h0, mul_zero, sub_zero, one_smul, add_sub_cancel,
        (chartAt R2 p).left_inv hs]
      exact hF.apply_sphereCoords hr
    · simp only [G, if_neg hxW]
  have hGW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ W, G (t, x) = P (t, x) ∧ G (t, x) ∈ B ∧
      (sphereCoords F (G (t, x))).2 = (sphereCoords F (F' (x, 0))).2 := by
    intro t ht x hx
    have h := pushGraph_mem hF hρI hδ ht hx
    simp only [G, P, if_pos hx]
    exact ⟨trivial, h.1, h.2.1⟩
  have hsplit : ∀ x : S2, x ∈ W ∨ F' (x, 0) ∉ K := fun x =>
    or_iff_not_imp_left.2 fun h hx => h (hin x hx)
  have hGs : ContMDiffOn (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ G (Icc (0 : ℝ) 1 ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hsplit x with hx | hx
    · refine (contMDiffAt_pushGraph hF hF' hρ hρI hδ ht hx).congr_of_eventuallyEq ?_
      exact eventually_of_mem ((isOpen_univ.prod hWo).mem_nhds ⟨mem_univ t, hx⟩)
        fun z hz => if_pos hz.2
    · refine (ContMDiffAt.comp (t, x) (g := fun y : S2 => F' (y, 0)) (f := Prod.snd)
        hF'.contMDiff_core.contMDiffAt contMDiffAt_snd).congr_of_eventuallyEq ?_
      exact eventually_of_mem ((isOpen_univ.prod hKo).mem_nhds ⟨mem_univ t, hx⟩)
        fun z hz => hGc z.1 z.2 hz.2
  have hGinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun x => G (t, x)) univ := by
    intro t ht
    have key : ∀ x y, x ∈ W → G (t, x) = G (t, y) → x = y := by
      intro x y hx he
      have hy : y ∈ W := by
        by_contra hy
        have hyc : G (t, y) = F' (y, 0) := if_neg hy
        apply hy
        show F' (y, 0) ∈ B
        rw [← hyc, ← he]
        exact (hGW t ht x hx).2.1
      exact hinj hx hy (((hGW t ht x hx).2.2.symm.trans
        (congrArg (fun z => (sphereCoords F z).2) he)).trans (hGW t ht y hy).2.2)
    intro x _ y _ hxy
    simp only at hxy
    by_cases hx : x ∈ W
    · exact key x y hx hxy
    · by_cases hy : y ∈ W
      · exact (key y x hy hxy.symm).symm
      · simp only [G, if_neg hx, if_neg hy] at hxy
        exact hF'.injective_core hxy
  have himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (univ : Set S2),
      Injective (mfderiv (𝓡 2) (𝓡∂ 4) (fun y => G (t, y)) x) := by
    intro t ht x _
    have hd : MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun y => G (t, y)) x :=
      ((hGs.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun y _ => ⟨ht, mem_univ y⟩).contMDiffAt univ_mem).mdifferentiableAt (by simp)
    rcases hsplit x with hx | hx
    · refine injective_mfderiv_of_comp (h := fun y => (sphereCoords F y).2)
        (g := fun y : S2 => (sphereCoords F (F' (y, 0))).2) hd
        ((contMDiffAt_snd.comp _ (hF.contMDiffAt_sphereCoords
          (((hF.mem_fibreBox_iff hBt).1 (hGW t ht x hx).2.1).1))).mdifferentiableAt (by simp))
        (eventually_of_mem (hWo.mem_nhds hx) fun y hy => (hGW t ht y hy).2.2) (htr x hx).injective
    · have hev : (fun y => G (t, y)) =ᶠ[𝓝 x] fun y => F' (y, 0) :=
        eventually_of_mem (hKo.mem_nhds hx) fun y hy => hGc t y hy
      rw [hev.mfderiv_eq]
      exact hF'.injective_mfderiv_core x
  obtain ⟨Φ, σ, hΦ, -, -, hσ1, -, hfol⟩ := exists_ambientIsotopy_of_family isOpen_univ hGs
    isCompact_univ (subset_univ _) hGinj himm hU fun t ht x _ => by
      by_cases hx : x ∈ W
      · exact hBU (hGW t ht x hx).2.1
      · simp only [G, if_neg hx]
        exact hF'U ⟨(x, 0), rfl, rfl⟩
  have hG0 : ∀ x, G (0, x) = F' (x, 0) := by
    intro x
    by_cases hx : x ∈ W
    · obtain ⟨hr, hs, -, -⟩ := (hF.mem_fibreBox_iff hBt).1 hx
      simp only [G, P, if_pos hx, pushGraph, zero_mul, sub_zero, one_smul, add_sub_cancel,
        (chartAt R2 p).left_inv hs]
      exact hF.apply_sphereCoords hr
    · simp only [G, if_neg hx]
  have h1 : ∀ x, Φ 1 (F' (x, 0)) = G (1, x) := fun x => by
    have := hfol 1 x (mem_univ x)
    rwa [hG0, hσ1] at this
  exact ⟨Φ, hΦ, fun x hx => (h1 x).trans (if_pos hx), fun x hx => (h1 x).trans (if_neg hx)⟩

/-- **A transverse crossing becomes a fibre**: an isotopy moves the second sphere only inside a
given neighbourhood of the crossing, without changing the crossings, and everything only inside
the union of that neighbourhood and a given neighbourhood of the second sphere. -/
theorem exists_isotopy_fibre (hF : IsSphereTube M F) (hF' : IsSphereTube M F') {p q : S2}
    (hpq : F (p, 0) = F' (q, 0)) (htr : IsTransverseAt F F' q) {O : Set M.carrier}
    (hO : IsOpen O) (hpO : F (p, 0) ∈ O) {V : Set M.carrier} (hV : IsOpen V)
    (hF'V : sphereCore F' ⊆ V) :
    ∃ Φ C, IsAmbientIsotopy M (V ∪ O) Φ ∧ IsClosed C ∧ C ⊆ O ∧
      (∀ x : S2, F' (x, 0) ∉ C → Φ 1 (F' (x, 0)) = F' (x, 0)) ∧
      (∀ x : S2, F' (x, 0) ∈ C → Φ 1 (F' (x, 0)) ∈ C) ∧ Φ 1 (F' (q, 0)) = F' (q, 0) ∧
      sphereCore (Φ 1 ∘ F') ∩ sphereCore F = sphereCore F' ∩ sphereCore F ∧
      ∃ U, IsOpen U ∧ F (p, 0) ∈ U ∧
        sphereCore (Φ 1 ∘ F') ∩ U = F '' ({p} ×ˢ univ) ∩ U := by
  obtain ⟨δ, ε, hε, hεδ, ht, hO', htrB, hinj, hsurj, hin⟩ := exists_graphBox hF hF' hpq htr hO hpO
  let ρ : ContDiffBump (0 : R2) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hρI : ∀ w, ρ w ∈ Icc (0 : ℝ) 1 := fun w => ⟨ρ.nonneg, ρ.le_one⟩
  obtain ⟨Φ, hΦ, hB, hfix⟩ := exists_isotopy_push (ε := ε) hF hF' ρ.contDiff hρI ht
    (fun w hw => ρ.zero_of_le_dist (by simpa [ρ] using hw)) htrB hinj hin (hV.union hO)
    (hF'V.trans subset_union_left) ((image_mono (Set.prod_mono (image_mono ball_subset_closedBall)
      ball_subset_closedBall)).trans (hO'.trans subset_union_right))
  set B := fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 δ) with hBdef
  set C := fibreBox F p (closedBall (chartAt R2 p p) δ) (closedBall 0 δ)
  have hBC : B ⊆ C :=
    image_mono (prod_mono (image_mono ball_subset_closedBall) ball_subset_closedBall)
  have hp : ∀ x : S2, F' (x, 0) ∈ B →
      Φ 1 (F' (x, 0)) ∈ B ∧ (sphereCoords F (Φ 1 (F' (x, 0)))).2 =
        (sphereCoords F (F' (x, 0))).2 := fun x hx => by
    rw [hB x hx]
    exact ⟨(pushGraph_mem hF hρI ht (right_mem_Icc.2 zero_le_one) hx).1,
      (pushGraph_mem hF hρI ht (right_mem_Icc.2 zero_le_one) hx).2.1⟩
  have hq : F' (q, 0) ∈ B := hpq ▸ ⟨(p, 0), ⟨⟨_, mem_ball_self (hε.trans hεδ),
    (chartAt R2 p).left_inv (mem_chart_source R2 p)⟩, mem_ball_self (hε.trans hεδ)⟩, rfl⟩
  have hbq : (sphereCoords F (F' (q, 0))).2 = 0 := by rw [← hpq, hF.sphereCoords_apply]
  -- inside the box only the crossing lies on the core
  have honly : ∀ x : S2, F' (x, 0) ∈ B → (sphereCoords F (F' (x, 0))).2 = 0 → x = q :=
    fun x hx h => hinj hx hq (h.trans hbq.symm)
  have hfib : ∀ x : S2, F' (x, 0) ∈ B → (sphereCoords F (F' (x, 0))).2 ∈ ball (0 : R2) (ε / 2) →
      Φ 1 (F' (x, 0)) = F (p, (sphereCoords F (F' (x, 0))).2) := by
    intro x hx hbx
    rw [hB x hx, pushGraph, ρ.one_of_mem_closedBall (ball_subset_closedBall hbx), one_mul,
      sub_self, zero_smul, add_zero, (chartAt R2 p).left_inv (mem_chart_source R2 p)]
  have hqfix : Φ 1 (F' (q, 0)) = F' (q, 0) := by
    rw [hfib q hq (by rw [hbq]; exact mem_ball_self (half_pos hε)), hbq, hpq]
  refine ⟨Φ, C, hΦ, hF.isClosed_fibreBox (isCompact_closedBall _ _) ht (isCompact_closedBall _ _),
    hO', fun x hx => hfix x fun h => hx (hBC h), fun x hx => ?_, hqfix, ?_,
    fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 (ε / 2)),
    hF.isOpen_fibreBox isOpen_ball (ball_subset_closedBall.trans ht) isOpen_ball,
    ⟨(p, 0), ⟨⟨_, mem_ball_self (hε.trans hεδ), (chartAt R2 p).left_inv (mem_chart_source R2 p)⟩,
      mem_ball_self (half_pos hε)⟩, rfl⟩, ?_⟩
  · by_cases h : F' (x, 0) ∈ B
    · exact hBC (hp x h).1
    · rwa [hfix x h]
  · ext y
    constructor
    · rintro ⟨⟨⟨x, w⟩, hw, rfl⟩, hy⟩
      obtain rfl : w = 0 := hw
      refine ⟨?_, hy⟩
      by_cases h : F' (x, 0) ∈ B
      · obtain rfl : x = q := honly x h
          ((hp x h).2.symm.trans (hF.mem_core_iff_coords.1 hy).2)
        exact ⟨(x, 0), rfl, hqfix.symm⟩
      · exact ⟨(x, 0), rfl, (hfix x h).symm⟩
    · rintro ⟨⟨⟨x, w⟩, hw, rfl⟩, hy⟩
      obtain rfl : w = 0 := hw
      refine ⟨⟨(x, 0), rfl, ?_⟩, hy⟩
      by_cases h : F' (x, 0) ∈ B
      · obtain rfl : x = q := honly x h (hF.mem_core_iff_coords.1 hy).2
        exact hqfix
      · exact hfix x h
  · have hsub : fibreBox F p (ball (chartAt R2 p p) δ) (ball 0 (ε / 2)) ⊆ B :=
      image_mono (prod_mono Subset.rfl (ball_subset_ball (by linarith)))
    ext y
    constructor
    · rintro ⟨⟨⟨x, w⟩, hw, rfl⟩, hy⟩
      obtain rfl : w = 0 := hw
      have hx : F' (x, 0) ∈ B := by
        by_contra h
        exact h (hfix x h ▸ hsub hy)
      refine ⟨⟨(p, (sphereCoords F (F' (x, 0))).2), ⟨rfl, mem_univ _⟩, (hfib x hx ?_).symm⟩, hy⟩
      rw [← (hp x hx).2]
      exact ((hF.mem_fibreBox_iff (ball_subset_closedBall.trans ht)).1 hy).2.2.2
    · rintro ⟨⟨⟨p', w⟩, ⟨rfl, -⟩, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      have hw := ((hF.mem_fibreBox_iff (ball_subset_closedBall.trans ht)).1 hy).2.2.2
      rw [hF.sphereCoords_apply] at hw
      obtain ⟨x, hx, rfl⟩ := hsurj (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
      exact ⟨(x, 0), rfl, hfib x hx hw⟩

end HandleCalculus.Wall
