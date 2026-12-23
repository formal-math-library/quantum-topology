/-
An isolated fold of a filling put into the coordinates of the model.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Chart
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Field
import Canon.Lemmas.Lasagna.TwoHandle.Fold.NearFold
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Positive

/-!
# The box of a fold

An isolated fold of a filling over a generic segment of cocores has, after an isotopy that fixes
the surface pointwise and the balls, a box: positive coordinates with the values of the model in
which the surface is the paraboloid, oriented by `x₁, x₂`, its framing is `e₃`, the cocores over
the segment near the fold are
the planes `x₀ = c`, `x₁ = 0`, and the filling is transverse to all of them but the one at the
tip.

## Main definitions and results

* `Lasagna.HandleChart.IsFoldBox`: the box.
* `Lasagna.HandleChart.exists_foldBox`: its existence.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- A diffeomorphism that fixes a surface pointwise fixes the vectors of its bases. -/
theorem Surface.tangentMap_eq_of_mem_frames {φ : W → W} (hφ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ φ)
    (S : Surface (𝓡∂ 4) W) (hfix : ∀ x ∈ S.carrier, φ x = x)
    {Q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W} (hQ : Q ∈ S.frames) :
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) Q = Q := by
  obtain ⟨X, _, _, _, _, _, oX, j, ν, hj, -, -, -, -, -, hc, -, hf, -⟩ :=
    S.exists_parametrization'
  rw [hf] at hQ
  obtain ⟨s, b, -, rfl⟩ := hQ
  have he : φ ∘ j = j := funext fun s => hfix _ (hc ▸ mem_range_self s)
  have hd : ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) φ (j s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) j s v) =
      mfderiv (𝓡∂ 2) (𝓡∂ 4) j s v := fun v => by
    have := mfderiv_comp_apply s (hφ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)) v
    rw [he] at this
    exact this.symm
  exact Prod.ext (Bundle.TotalSpace.ext (hfix _ (hc ▸ mem_range_self s)) (heq_of_eq (hd _)))
    (Bundle.TotalSpace.ext (hfix _ (hc ▸ mem_range_self s)) (heq_of_eq (hd _)))

namespace HandleChart

/-- A box of a fold of the filling `F` in the `i`-th handle: positive coordinates `K` on the ball
of radius `R` in which the surface is the paraboloid of the model, oriented by `x₁, x₂` and with
framing `e₃` up to radius `r`, and the discs over the positions `w c` are the planes `x₀ = c`, `x₁ = 0`; the balls miss the
box and these discs, which lie over an affine line, and the surface is transverse to all of them
but at the tip. -/
structure IsFoldBox (H : HandleChart o g η T) {ι : Type} [Finite ι] {Ls : ι → SphereLink}
    (i : Fin m) (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (w : ℝ → ℂ) (r R : ℝ)
    (K : FoldModel.Space → ℂ × ℂ) : Prop where
  /-- The coordinates are smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ K (ball 0 R)
  /-- They are injective. -/
  injOn : InjOn K (ball 0 R)
  /-- Their differentials are bijective. -/
  bijective_fderiv : ∀ x ∈ ball (0 : FoldModel.Space) R, Bijective (fderiv ℝ K x)
  /-- The box lies in the domain of the chart. -/
  mapsTo : MapsTo K (ball 0 R) handleDomain
  /-- They are positive. -/
  preservesAt : ∀ x ∈ ball (0 : FoldModel.Space) R,
    (Manifold.Orientation.euclidean 4).PreservesAt o (H i ∘ K) x
  /-- The balls miss the box. -/
  notMem_image : ∀ x ∈ ball (0 : FoldModel.Space) R, ∀ j, H i (K x) ∉ (F.ball j).image
  /-- The discs are the planes of the model. -/
  fst_eq_iff : ∀ x ∈ ball (0 : FoldModel.Space) R, ∀ c, (K x).1 = w c ↔ x 0 = c ∧ x 1 = 0
  /-- The surface is the paraboloid. -/
  carrier_iff : ∀ x ∈ ball (0 : FoldModel.Space) R,
    H i (K x) ∈ F.surface.carrier ↔ x ∈ FoldModel.paraboloid
  /-- The paraboloid is oriented by the coordinates `x₁, x₂`. -/
  mem_frames : ∀ w u v : ℂ, Fold.unflatten (w, 0) ∈ ball 0 R →
    0 < u.re * v.im - u.im * v.re →
      (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ K ∘ Fold.unflatten) ⟨(w, 0), (u, 0)⟩,
        tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ K ∘ Fold.unflatten) ⟨(w, 0), (v, 0)⟩) ∈
          F.surface.frames
  /-- The framing is `e₃`. -/
  mem_normal : ∀ x ∈ FoldModel.paraboloid, ‖x‖ ≤ r →
    H.push i (K x) (fderiv ℝ K x (EuclideanSpace.single 3 1)) ∈ F.surface.normal
  /-- The discs lie over the open unit disc. -/
  norm_lt : ∀ c, |c| ≤ R → ‖w c‖ < 1
  /-- The balls miss the discs. -/
  notMem_disc : ∀ c, |c| ≤ R → ∀ z : ℂ, ‖z‖ < 1 → ∀ j, H i (w c, z) ∉ (F.ball j).image
  /-- The surface is transverse to all discs but that at the tip. -/
  transverseAt : ∀ c, |c| ≤ R → c ≠ 13 / 5 → H.TransverseAt i (w c) F.surface.frames
  /-- It is transverse to the disc at the tip off the tip. -/
  transversePoint : ∀ z : ℂ, ‖z‖ < 1 → (w (13 / 5), z) ≠ K (EuclideanSpace.single 0 (13 / 5)) →
    H.TransversePoint i (w (13 / 5), z) F.surface.frames
  /-- The positions of the discs are affine in the height. -/
  affine : ∀ c, w c = w 0 + (c : ℂ) * (w 1 - w 0)

variable {H : HandleChart o g η T} {ι : Type} [Finite ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m} {a b : ℂ}

/-- A box may be made smaller. -/
theorem IsFoldBox.mono {w : ℝ → ℂ} {r R r' R' : ℝ} {K : FoldModel.Space → ℂ × ℂ}
    (h : H.IsFoldBox i F w r R K) (hr : r' ≤ r) (hR : R' ≤ R) : H.IsFoldBox i F w r' R' K := by
  have hs : ball (0 : FoldModel.Space) R' ⊆ ball 0 R := ball_subset_ball hR
  exact ⟨h.contDiffOn.mono hs, h.injOn.mono hs, fun x hx => h.bijective_fderiv x (hs hx),
    h.mapsTo.mono_left hs, fun x hx => h.preservesAt x (hs hx),
    fun x hx => h.notMem_image x (hs hx), fun x hx => h.fst_eq_iff x (hs hx),
    fun x hx => h.carrier_iff x (hs hx), fun w u v hw => h.mem_frames w u v (hs hw),
    fun x hx hxr => h.mem_normal x hx (hxr.trans hr), fun c hc => h.norm_lt c (hc.trans hR),
    fun c hc => h.notMem_disc c (hc.trans hR), fun c hc => h.transverseAt c (hc.trans hR),
    h.transversePoint, h.affine⟩

/-- **An isolated fold has a box.**  The isotopy fixes the balls and the surface pointwise and is
transverse in every chart in which `F` is. -/
theorem exists_foldBox (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hab : a ≠ b)
    (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1)
    (hball : ∀ j, ∀ x ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i x ∉ (F.ball j).image)
    (hgen : H.IsGenericOver i a b F.surface) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {z₀ : ℂ}
    (hz₀ : ‖z₀‖ < 1)
    (hbad : ¬H.TransversePoint i (a + (t₀ : ℂ) * (b - a), z₀) F.surface.frames)
    (honly : ∀ z : ℂ, ‖z‖ < 1 → z ≠ z₀ →
      H.TransversePoint i (a + (t₀ : ℂ) * (b - a), z) F.surface.frames)
    {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F₁ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (K : FoldModel.Space → ℂ × ℂ)
      (α R : ℝ), r < R ∧ α ≠ 0 ∧
      (∀ j, EqOn (F₁.ball j).toFun (F.ball j).toFun (closedBall 0 1)) ∧
      F₁.surface.carrier = F.surface.carrier ∧ F₁.surface.frames = F.surface.frames ∧
      (∀ (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hA : ∀ j w, 1 ≤ ‖w‖ → A j w = w),
        (H.shift A hA).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
        (H.shift A hA).TransverseIsotopic F F₁) ∧
      (∀ c, |c| ≤ R → |α * (c - 13 / 5)| ≤ δ ∧ t₀ + α * (c - 13 / 5) ∈ Icc (0 : ℝ) 1) ∧
      H.IsFoldBox i F₁ (fun c => a + ((t₀ + α * (c - 13 / 5) : ℝ) : ℂ) * (b - a)) r R K := by
  classical
  set q₀ : ℂ := a + (t₀ : ℂ) * (b - a) with hq₀
  set d : ℂ := b - a with hd'
  have hd : d ≠ 0 := sub_ne_zero.2 hab.symm
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + (t : ℂ) * d ∈ segment ℝ a b := fun t ht => by
    rw [segment_eq_image']
    exact ⟨t, ht, by simp [hd', Complex.real_smul]⟩
  have hq₀seg : q₀ ∈ segment ℝ a b := hseg t₀ (Ioo_subset_Icc_self ht₀)
  have hx₀S : ((q₀, z₀) : ℂ × ℂ) ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1 :=
    ⟨hq₀seg, mem_ball_zero_iff.2 hz₀⟩
  obtain ⟨Q₀, hQ₀, hQ₀p, -⟩ : ∃ Q ∈ F.surface.frames, Q.1.proj = H i (q₀, z₀) ∧ True := by
    by_contra hne
    exact hbad fun Q hQ hQp => absurd ⟨Q, hQ, hQp, trivial⟩ hne
  obtain ⟨O, f, p, hf, hp, hfp, hnd⟩ := hgen (q₀, z₀) hx₀S
    (hQ₀p ▸ (F.surface.proj_mem_carrier_of_mem_frames hQ₀).1)
  have hcrit : ¬Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1 := fun hs => by
    have h' := (hf.transversePoint_iff hp).2 hs
    rw [hfp] at h'
    exact hbad h'
  obtain ⟨hfold, hnd'⟩ := hnd.fold_data hab hf.isOpen hf.contDiffOn hp hq₀seg hcrit
  obtain ⟨ε, hε, hnear⟩ := exists_transverseAt_near_fold hg hab ha1 hb1 hgen honly
  -- the box misses the balls
  set B : Set W := ⋃ j, (F.ball j).image with hBdef
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => (F.ball j).isCompact_image.isClosed
  set N : Set (ℂ × ℂ) := handleDomain ∩ H i ⁻¹' Bᶜ with hN
  have hNo : IsOpen N := (H.contMDiffOn_apply i).continuousOn.isOpen_inter_preimage
    isOpen_domain hB.isOpen_compl
  have hfN : f p ∈ N := ⟨hf.mapsTo hp, by
    rw [hfp, mem_preimage, mem_compl_iff, hBdef, mem_iUnion]
    exact fun ⟨j, hj⟩ => hball j _ hx₀S hj⟩
  set R : ℝ := 3 + (r + 2) + 5 * (r + 2) ^ 2 with hRdef
  have hR : r < R ∧ 0 < R := by constructor <;> nlinarith
  set δ' : ℝ := min (min δ (ε / ‖d‖)) (min t₀ (1 - t₀)) / (R + 3) with hδ'def
  have hδ' : 0 < δ' := div_pos (lt_min (lt_min hδ (div_pos hε (norm_pos_iff.2 hd)))
    (lt_min ht₀.1 (by linarith [ht₀.2]))) (by linarith [hR.2])
  obtain ⟨K₀, α, β, ψ, hα, hαδ, hβ, -, hψ0, hK₀, hK₀i, hK₀d, hK₀m, hK₀1, hK₀t, hK₀s⟩ :=
    hf.exists_paraboloid_chart hp hd (congrArg Prod.fst hfp) hfold hnd' (hNo.mem_nhds hfN) R hδ'
  obtain ⟨K, hK, hKi, hKd, hKK, hKo, hKf⟩ := exists_positive_coordinates (H := H) (F := F)
    (i := i) (show 13 / 5 < R by nlinarith) hK₀ hK₀i hK₀d (fun x hx => (hK₀m hx).2)
    (fun x hx j hj => (hK₀m hx).1.2 (mem_iUnion.2 ⟨j, hj⟩))
    (fun x hx => ⟨fun h => (hK₀s x hx).1 ⟨(hK₀m hx).2, h⟩, fun h => ((hK₀s x hx).2 h).2⟩)
  have hKm : MapsTo K (ball 0 R) (N ∩ handleDomain) := fun x hx => by
    obtain ⟨y, hy, e, -⟩ := hKK x hx
    rw [e]
    exact hK₀m hy
  have hKs : ∀ x ∈ ball (0 : FoldModel.Space) R,
      H i (K x) ∈ F.surface.carrier ↔ x ∈ FoldModel.paraboloid := fun x hx => by
    obtain ⟨y, hy, e, -, -, hxy⟩ := hKK x hx
    rw [e, ← hxy, ← hK₀s y hy]
    exact ⟨fun h => ⟨(hK₀m hy).2, h⟩, fun h => h.2⟩
  have htip : K (EuclideanSpace.single 0 (13 / 5)) = (q₀, z₀) := by
    obtain ⟨y, -, e, hy0, hy1, hyp⟩ := hKK (EuclideanSpace.single 0 (13 / 5))
      (mem_ball_zero_iff.2 (by simp; nlinarith))
    rw [e, ← hfp, ← hK₀t]
    have e0 : y 0 = 13 / 5 := by simpa using hy0
    obtain ⟨e3, e12⟩ := hyp.2 (by simp [FoldModel.paraboloid])
    rw [e0, hy1.2 (by simp)] at e12
    refine congrArg K₀ ?_
    ext j
    fin_cases j <;> simp [e0, e3, hy1.2 (by simp)]
    nlinarith [sq_nonneg (y 2)]
  have hsmall : ∀ c, |c| ≤ R → |α * (c - 13 / 5)| ≤
      min (min δ (ε / ‖d‖)) (min t₀ (1 - t₀)) := fun c hc => by
    rw [abs_mul]
    have h1 : |c - 13 / 5| ≤ R + 3 := by
      obtain ⟨l1, l2⟩ := abs_le.1 hc
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |α| * |c - 13 / 5| ≤ δ' * (R + 3) :=
          mul_le_mul hαδ h1 (abs_nonneg _) hδ'.le
      _ = _ := by rw [hδ'def, div_mul_cancel₀ _ (by linarith [hR.2] : R + 3 ≠ 0)]
  have hI : ∀ c, |c| ≤ R → t₀ + α * (c - 13 / 5) ∈ Icc (0 : ℝ) 1 := fun c hc => by
    obtain ⟨l1, l2⟩ := abs_le.1 ((hsmall c hc).trans (min_le_right _ _))
    exact ⟨by linarith [min_le_left t₀ (1 - t₀)], by linarith [min_le_right t₀ (1 - t₀)]⟩
  -- flat coordinates
  set U : Set (ℂ × ℂ) := Fold.unflatten ⁻¹' ball 0 R with hUdef
  obtain ⟨hUo, hfl, hqi, hplane, hoff⟩ := flat_chart (H := H) (F := F) (i := i) hK hKi hKd
    (fun x hx => (hKm hx).2) (fun x hx j hj => (hKm hx).1.2 (mem_iUnion.2 ⟨j, hj⟩)) hKs
  set P : ℂ × ℂ → ℂ × ℂ := K ∘ Fold.unflatten with hP
  set q : ℂ × ℂ → W := H i ∘ P with hq
  have hqd : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ q x := fun x hx => (hfl x hx).1
  have hPd := fun x hx => (hfl x hx).2
  have hqB : ∀ x ∈ U, q x ∉ B := fun x hx => (hKm hx).1.2
  obtain ⟨μ, hμ, hμ'⟩ := F.surface.exists_field_of_plane hUo hqd hqi hplane hoff
  have hdisc : ∀ w : ℂ, ‖w‖ ≤ r + 2 → (w, (0 : ℂ)) ∈ U := fun w hw =>
    mem_ball_zero_iff.2 (Fold.norm_unflatten_lt hw)
  obtain ⟨Θ, hΘ, hΘ0, hΘ1⟩ := Fold.exists_family_field hr hUo
    (fun w hw => hdisc w (by linarith))
    (hμ.mono fun w hw => hdisc w (mem_ball_zero_iff.1 hw).le)
    (fun w hw => (hμ' w (hdisc w (mem_ball_zero_iff.1 hw).le)).1)
  obtain ⟨φ, hφ, hφ0, hφb, ⟨C, hC, hCU, -, hφout⟩, hφq, hφd⟩ :=
    exists_isotopy_implant hUo hqd hqi subset_rfl hΘ
  obtain ⟨F₁, hF₁, hF₁b, -⟩ := F.exists_isIsotopyTo hφ hφ0 hφb
  have hfixB : ∀ s, ∀ x ∈ B, φ s x = x := fun s x hx => hφout s x fun ⟨y, hy, e⟩ =>
    hqB y (hCU hy) (e ▸ hx)
  have hfixS : ∀ s, ∀ x ∈ F.surface.carrier, φ s x = x := fun s x hx => by
    by_cases h : x ∈ q '' C
    · obtain ⟨y, hy, rfl⟩ := h
      have : y = (y.1, 0) := Prod.ext rfl ((hplane y (hCU hy)).1 hx)
      rw [hφq s y (hCU hy), this, hΘ0]
    · exact hφout s x h
  have hfr : ∀ s, Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ s)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ s)) ''
      F.surface.frames = F.surface.frames := fun s =>
    (image_congr fun Q hQ => F.surface.tangentMap_eq_of_mem_frames (φ s).contMDiff (hfixS s)
      hQ).trans (image_id' _)
  have hF₁c : F₁.surface.carrier = F.surface.carrier := by
    rw [← hF₁.2.2.2.2.1, image_congr (hfixS 1), image_id']
  have hF₁f : F₁.surface.frames = F.surface.frames := hF₁.2.2.2.2.2.1.symm.trans (hfr 1)
  have hF₁i : ∀ j, (F₁.ball j).image = (F.ball j).image := fun j => by
    rw [← image_image_ball hF₁ j, image_congr fun x hx => hfixB 1 x (mem_iUnion.2 ⟨j, hx⟩),
      image_id']
  refine ⟨F₁, K, α, R, hR.1, hα, fun j y hy => ?_, hF₁c, hF₁f, fun A hA htr => ?_,
    fun c hc => ⟨(hsmall c hc).trans ((min_le_left _ _).trans (min_le_left _ _)), hI c hc⟩, ?_⟩
  · rw [hF₁b, hfixB 1 _ (mem_iUnion.2 ⟨j, mem_image_of_mem _ hy⟩)]
  · refine ⟨φ, hF₁, fun s _ => ?_⟩
    rw [hfr s, show (fun j => φ s '' (F.ball j).image) = fun j => (F.ball j).image from
      funext fun j => (image_congr fun x hx => hfixB s x (mem_iUnion.2 ⟨j, hx⟩)).trans (image_id' _)]
    exact htr
  refine ⟨hK, hKi, hKd, fun x hx => (hKm hx).2, hKo, fun x hx j hj => ?_, fun x hx c => ?_,
    fun x hx => ?_, hF₁f ▸ hKf, fun x hx hxr => ?_, fun c hc => ?_, fun c hc z hz j hj => ?_,
    fun c hc hc' => ?_, fun z hz hzt => ?_, fun c => by push_cast; ring⟩
  · exact (hKm hx).1.2 (mem_iUnion.2 ⟨j, hF₁i j ▸ hj⟩)
  · obtain ⟨y, hy, e, hy0, hy1, -⟩ := hKK x hx
    rw [e, hK₀1 y hy, show a + ((t₀ + α * (c - 13 / 5) : ℝ) : ℂ) * d =
      q₀ + d * ((α * (c - 13 / 5) : ℝ) : ℂ) by rw [hq₀]; push_cast; ring, ← hy1, ← hy0]
    exact Fold.eq_disc_iff hd hα hβ hψ0 y c
  · rw [hF₁c]
    exact hKs x hx
  · set w : ℂ := (Fold.flatten x).1 with hw
    have hxw : x = Fold.unflatten (w, 0) := by
      rw [hw, ← Fold.mem_paraboloid_iff.1 hx, Prod.mk.eta, Fold.unflatten_flatten]
    have hwr : ‖w‖ ≤ r := by
      refine le_trans ?_ hxr
      rw [← abs_of_nonneg (norm_nonneg w), ← abs_of_nonneg (norm_nonneg x)]
      refine sq_le_sq.1 ?_
      rw [FoldModel.norm_sq, Complex.sq_norm, Complex.normSq_apply]
      simp only [hw, Fold.flatten]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 3)]
    have hwU := hdisc w (by linarith)
    rw [← hF₁.2.2.2.2.2.2]
    refine ⟨_, (hμ' w hwU).2, ?_⟩
    rw [hφd 1 (w, 0) hwU (μ w), hΘ1 w (mem_closedBall_zero_iff.2 hwr), hΘ0]
    refine Bundle.TotalSpace.ext (by rw [hxw]; rfl) (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ P) (w, 0) (0, Complex.I) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (K x) (fderiv ℝ K x (EuclideanSpace.single 3 1))
    rw [((H.isLocalDiffeomorphAt' i _ ((hKm hwU).2)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp ((w, 0) : ℂ × ℂ) (hPd _ hwU).hasMFDerivAt |>.mfderiv]
    show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (K (Fold.unflatten (w, 0)))
      (fderiv ℝ K (Fold.unflatten (w, 0))
        (fderiv ℝ Fold.unflatten (w, 0) (0, Complex.I))) = _
    rw [Fold.fderiv_unflatten_normal, hxw]
  · exact mem_ball_zero_iff.1 (segment_prod_subset ha1 hb1
      (Set.mk_mem_prod (hseg _ (hI c hc)) (mem_ball_self (x := (0 : ℂ)) one_pos))).1
  · exact hball j _ ⟨hseg _ (hI c hc), mem_ball_zero_iff.2 hz⟩ (hF₁i j ▸ hj)
  · rw [hF₁f]
    have he : a + ((t₀ + α * (c - 13 / 5) : ℝ) : ℂ) * d - q₀ =
        ((α * (c - 13 / 5) : ℝ) : ℂ) * d := by rw [hq₀]; push_cast; ring
    refine hnear _ (hseg _ (hI c hc)) ?_ fun e => ?_
    · rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ← le_div_iff₀ (norm_pos_iff.2 hd)]
      exact (hsmall c hc).trans ((min_le_left _ _).trans (min_le_right _ _))
    · rw [e, sub_self, eq_comm, mul_eq_zero] at he
      have := Complex.ofReal_eq_zero.1 (he.resolve_right hd)
      exact hc' (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hα))
  · rw [hF₁f]
    have e : a + ((t₀ + α * (13 / 5 - 13 / 5) : ℝ) : ℂ) * d = q₀ := by simp [hq₀]
    rw [e] at hzt ⊢
    exact honly z hz fun ez => hzt (by rw [htip, ez])

end HandleChart

end Lasagna

end
