/-
The layered links of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.SignedBand
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published2.LayeredLink

/-!
# Layered links

The proofs place the cores of a word of signed open bands at the levels of a collar, an embedding of
the product of a surface with the line in `ℝ³`, and frame them by one turn relative to the surface.
Officially the surface is thickened by a smooth embedding and the bands are closed. Both notions
give the same framed links.

## Main results

* `Published2.Links.LayeredLink.exists_layerCollar_iff`: the collars of the proofs are the smooth
  embeddings.
* `Published2.Links.LayeredLink.framedLinkEquiv_layeredLink`: the layered link of a word of the
  proofs is the official one of the closed parts `ℝ / ℤ × [-1/2, 1/2]` of its bands.
* `Published2.Links.LayeredLink.exists_layeredLink_iff`: the same framed links are layered links.
* `Published2.Links.LayeredLink.isotopicB_layeredLink`: the layered link of a word of the proofs is
  isotopic to the official one of the official bands with the same twists.
-/

open Set Function Filter Topology Published2.DehnTwist Published2.Links.DehnTwist
open Published2.Links.SpatialFramedLink (framedLinkEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.LayeredLink

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A local diffeomorphism from the product of a surface with the line to space is an immersion. -/
private theorem isImmersion_of_isLocalDiffeomorph {c : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c) :
    Manifold.IsImmersion ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ) (F × ℝ) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 2)) F ℝ ℝ
  have h1 := hc.contMDiff
  have h2 : ∀ x, Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c x) := fun x =>
    (Canon.bijective_differential (hc x) (by simp)).1
  have h3 : IsManifold ((𝓡 2).prod 𝓘(ℝ)) ∞ (F × ℝ) := inferInstance
  rw [← modelWithCornersSelf_prod] at h1 h2 h3 ⊢
  exact Manifold.isImmersion_of_injective_mfderiv (by simp) h1 h2

/-- A collar of the proofs is a smooth embedding. -/
theorem isSmoothEmbedding (c : Canon.LayerCollar F) :
    Manifold.IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c.toFun :=
  ⟨isImmersion_of_isLocalDiffeomorph c.isLocalDiffeomorph,
    (c.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective c.injective).isEmbedding⟩

/-- **The collars of the proofs are the smooth embeddings** in `ℝ³` of the product of the surface
with the line. -/
theorem exists_layerCollar_iff {c : F × ℝ → EuclideanSpace ℝ (Fin 3)} :
    (∃ C : Canon.LayerCollar F, C.toFun = c) ↔
      Manifold.IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c := by
  refine ⟨fun ⟨C, hC⟩ => hC ▸ isSmoothEmbedding C, fun hc => ⟨⟨c, ?_, hc.isEmbedding.injective⟩,
    rfl⟩⟩
  refine Canon.isLocalDiffeomorph_of_bijective_mfderiv hc.contMDiff fun x => ?_
  have h1 : Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c x) :=
    (hc.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c x
  have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D : _ →ₗ[ℝ] _))
    h2).1 h1⟩

variable [T2Space F] {c : Canon.LayerCollar F}

/-- The official band `b` is, near its core, the open band `e` of the proofs with the heights
multiplied by `m`. -/
private def Fits (e : Canon.SignedBand F) (b : AnnularBand (𝓡 2) F) (m : ℝ) : Prop :=
  ∀ᶠ v : ℝ in 𝓝 0, ∀ x : ℝ,
    b (Circle.exp (2 * Real.pi * x), projIcc 0 1 zero_le_one (1 / 2 + v)) = e.band (x, m * v)

private theorem circleExp_eq (t : ℝ) :
    Circle.exp t = Circle.exp (2 * Real.pi * ((2 * Real.pi)⁻¹ * t)) := by
  rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']

variable {e : Canon.SignedBand F} {b : AnnularBand (𝓡 2) F} {m : ℝ}

private theorem Fits.core (h : Fits e b m) (t : ℝ) :
    b.core (Circle.exp t) = e.band ((2 * Real.pi)⁻¹ * t, 0) := by
  have h1 := h.self_of_nhds ((2 * Real.pi)⁻¹ * t)
  rw [← circleExp_eq, mul_zero, add_zero, projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
    at h1
  exact h1

private theorem Fits.framing (h : Fits e b m) (s : ℝ) (k : ℤ) (t : ℝ) :
    Published2.LayeredLink.framing c.toFun b s k t =
      fderiv ℝ (c.thickBand e s) (((2 * Real.pi)⁻¹ * t, 0), 0)
        ((0, m * Real.cos (k * t)), Real.sin (k * t)) := by
  set x := (2 * Real.pi)⁻¹ * t
  have h0 : DifferentiableAt ℝ (c.thickBand e s) ((x, 0), 0) :=
    (c.contDiff_thickBand e s).differentiable (by simp) _
  have h1 : deriv (fun v : ℝ => c.toFun
      (b (Circle.exp t, projIcc 0 1 zero_le_one (1 / 2 + v)), s)) 0 =
        fderiv ℝ (c.thickBand e s) ((x, 0), 0) ((0, m), 0) := by
    have h2 : HasDerivAt (fun v : ℝ => ((x, m * v), (0 : ℝ))) ((0, m), 0) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id (0 : ℝ)).const_mul m)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h3 : HasFDerivAt (c.thickBand e s) (fderiv ℝ (c.thickBand e s) ((x, 0), 0))
        ((x, m * 0), 0) := by
      rw [mul_zero]
      exact h0.hasFDerivAt
    refine ((h3.comp_hasDerivAt (f := fun v : ℝ => ((x, m * v), (0 : ℝ))) 0
      h2).congr_of_eventuallyEq ?_).deriv
    filter_upwards [h] with v hv
    rw [circleExp_eq, hv]
    exact congrArg (fun z => c.toFun (_, z)) (add_zero s).symm
  have h2 : deriv (fun y : ℝ => c.toFun (b.core (Circle.exp t), y)) s =
      fderiv ℝ (c.thickBand e s) ((x, 0), 0) ((0, 0), 1) := by
    have h3 : HasDerivAt (fun y : ℝ => ((x, (0 : ℝ)), y - s)) ((0, 0), 1) s :=
      ((hasDerivAt_const s x).prodMk (hasDerivAt_const s (0 : ℝ))).prodMk
        ((hasDerivAt_id s).sub_const s)
    have h4 : HasFDerivAt (c.thickBand e s) (fderiv ℝ (c.thickBand e s) ((x, 0), 0))
        ((x, 0), s - s) := by
      rw [sub_self]
      exact h0.hasFDerivAt
    refine ((h4.comp_hasDerivAt s h3).congr_of_eventuallyEq (.of_forall fun y => ?_)).deriv
    exact congrArg₂ (fun p z => c.toFun (p, z)) (h.core t) (by ring)
  have h3 : (((0, m * Real.cos (k * t)), Real.sin (k * t)) : (ℝ × ℝ) × ℝ) =
      Real.cos (k * t) • ((0, m), 0) + Real.sin (k * t) • ((0, 0), 1) := by
    simp [mul_comm]
  rw [h3, map_add, map_smul, map_smul, ← h1, ← h2]
  rfl

/-- The closed part `ℝ / ℤ × [-1/2, 1/2]` of a signed open band. -/
def narrowSigned (e : Canon.SignedBand F) : SignedBand (𝓡 2) F where
  toAnnularBand := closedBand e.isAnnularBand (a := -(1 / 2)) (b := 1 / 2) (by norm_num)
  sign := e.sign

private theorem fits_closedBand (e : Canon.SignedBand F) {a : ℝ} (ha : -a < a) :
    Fits e (closedBand e.isAnnularBand ha) (2 * a) := by
  filter_upwards [Ioo_mem_nhds (a := -(1 / 2 : ℝ)) (b := 1 / 2) (by norm_num) (by norm_num)]
    with v hv x
  rw [projIcc_of_mem zero_le_one ⟨by linarith [hv.1], by linarith [hv.2]⟩, closedBand_apply]
  exact congrArg e.band (Prod.ext rfl (by ring))

private theorem fits_narrowSigned (e : Canon.SignedBand F) :
    Fits e (narrowSigned e).toAnnularBand 1 := by
  have h := fits_closedBand e (a := 1 / 2) (by norm_num)
  rwa [mul_div_cancel₀ _ two_ne_zero] at h

private theorem fits_closedSigned (e : Canon.SignedBand F) :
    Fits e (closedSigned e).toAnnularBand 3 := by
  have h := fits_closedBand e (a := 3 / 2) (by norm_num)
  rwa [mul_div_cancel₀ _ two_ne_zero] at h

/-- The turns of the framings of the proofs and of the official ones. -/
private theorem turn_eq (ε : ℤˣ) (t : ℝ) :
    Canon.LayerCollar.turn ε ((2 * Real.pi)⁻¹ * t) =
      ((0, 1 * Real.cos ((-ε : ℤ) * t)), Real.sin ((-ε : ℤ) * t)) := by
  rw [Canon.LayerCollar.turn, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

private theorem framedLinkEquiv_eq {w : List (Canon.SignedBand F)}
    {w' : Fin w.length → SignedBand (𝓡 2) F} (h : ∀ i, Fits w[i] (w' i).toAnnularBand 1)
    (h' : ∀ i, (w' i).sign = (w[i]).sign) : framedLinkEquiv (c.layeredLink w) =
      ⟨w.length, layeredLink c.toFun (isSmoothEmbedding c) w'⟩ := by
  refine Sigma.ext rfl (heq_of_eq (Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_))
  · exact congrArg₂ (fun p z => c.toFun (p, z)) ((h i).core t).symm (add_zero _)
  · refine Eq.trans ?_ ((h i).framing i _ t).symm
    rw [h' i, ← turn_eq]
    rfl

/-- **The layered link of a word of the proofs is an official layered link**: the one of the closed
parts `ℝ / ℤ × [-1/2, 1/2]` of its bands, after the change of parameter to the period `2π`. -/
theorem framedLinkEquiv_layeredLink (c : Canon.LayerCollar F) (w : List (Canon.SignedBand F)) :
    framedLinkEquiv (c.layeredLink w) =
      ⟨w.length, layeredLink c.toFun (isSmoothEmbedding c) fun i => narrowSigned w[i]⟩ :=
  framedLinkEquiv_eq (fun i => fits_narrowSigned w[i]) fun _ => rfl

/-- The open band inside an official signed band that has the velocity of the band across its
core. -/
private theorem exists_fits (b : SignedBand (𝓡 2) F) :
    ∃ e : Canon.SignedBand F, Fits e b.toAnnularBand 1 ∧ b.sign = e.sign := by
  have h1 (q : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => (q.1, 3 * q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul 3)
  refine ⟨⟨fun q => openBand b.toAnnularBand (q.1, 3 * q.2),
    (isAnnularBand_openBand b.toAnnularBand).comp_planeMap
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)) (fun q => by ext <;> simp)
      (fun p q h => by simpa [Prod.ext_iff] using h) fun q => ?_, b.sign⟩, ?_, rfl⟩
  · rw [(h1 q).fderiv]
    exact ⟨fun u v h => by simpa [Prod.ext_iff] using h, fun w => ⟨(w.1, w.2 / 3), by
      ext <;> simp [mul_div_cancel₀]⟩⟩
  · filter_upwards [Icc_mem_nhds (a := -(1 / 6 : ℝ)) (b := 1 / 6) (by norm_num) (by norm_num)]
      with v hv x
    rw [one_mul, openBand_apply _ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      mul_div_cancel_left₀ _ three_ne_zero]

/-- **The same framed links are layered links.** For a map `c` to `ℝ³` from the product of a surface
with the line, a framed link is the layered link of a word of the proofs along `c` exactly when it
is the official layered link of a word of signed bands along `c`. -/
theorem exists_layeredLink_iff {c : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    (K : Σ n, Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    (∃ (C : Canon.LayerCollar F) (w : List (Canon.SignedBand F)), C.toFun = c ∧
      framedLinkEquiv (C.layeredLink w) = K) ↔
    ∃ (hc : Manifold.IsSmoothEmbedding ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
      (w : Fin K.1 → SignedBand (𝓡 2) F), layeredLink c hc w = K.2 := by
  constructor
  · rintro ⟨C, w, rfl, rfl⟩
    rw [framedLinkEquiv_layeredLink]
    exact ⟨isSmoothEmbedding C, _, rfl⟩
  · obtain ⟨n, K⟩ := K
    change (∃ hc, ∃ w : Fin n → SignedBand (𝓡 2) F, layeredLink c hc w = K) → _
    rintro ⟨hc, w', rfl⟩
    obtain ⟨C, rfl⟩ := exists_layerCollar_iff.2 hc
    choose e he he' using fun i => exists_fits (w' i)
    obtain ⟨w, rfl, hw⟩ : ∃ (w : List (Canon.SignedBand F)) (h : w.length = n),
        ∀ i : Fin w.length, w[i] = e (Fin.cast h i) :=
      ⟨List.ofFn e, List.length_ofFn, fun i => List.getElem_ofFn _⟩
    exact ⟨C, w, rfl, framedLinkEquiv_eq (fun i => hw i ▸ he i) fun i => hw i ▸ he' i⟩

/-- **The layered links of the same words of twists are isotopic.** The layered link of a word of
the proofs is isotopic, as a framed link, to the official one of the closed bands whose official
twists are the twists of the word. -/
theorem isotopicB_layeredLink (c : Canon.LayerCollar F) (w : List (Canon.SignedBand F)) :
    Knot.FramedLink.IsotopicB (n := w.length) (framedLinkEquiv (c.layeredLink w)).2
      (layeredLink c.toFun (isSmoothEmbedding c) fun i => closedSigned w[i]) := by
  have h0 := eq_of_heq (Sigma.ext_iff.1 (framedLinkEquiv_layeredLink c w)).2
  refine h0 ▸ Knot.FramedLink.isotopic_of_framing_segment _ _ (fun i t => ?_) fun u hu i t r h => ?_
  · exact congrArg (fun p => c.toFun (p, _))
      (((fits_narrowSigned w[i]).core t).trans ((fits_closedSigned w[i]).core t).symm)
  · have h1 : (layeredLink c.toFun (isSmoothEmbedding c) fun i : Fin w.length =>
        narrowSigned w[i]).toFun i = fun t => c.thickBand w[i] i (((2 * Real.pi)⁻¹ * t, 0), 0) :=
      funext fun t => congrArg₂ (fun p z => c.toFun (p, z)) ((fits_narrowSigned w[i]).core t)
        (add_zero _).symm
    rw [h1, deriv_comp_mul_left (2 * Real.pi)⁻¹ fun t => c.thickBand w[i] i ((t, 0), 0),
      (c.hasDerivAt_thickBand w[i] i _).deriv] at h
    have h2 := (congrArg₂ (fun x y => (1 - u) • x + u • y)
      ((fits_narrowSigned w[i]).framing (c := c) i (-(w[i]).sign) t)
      ((fits_closedSigned w[i]).framing (c := c) i (-(w[i]).sign) t)).symm.trans h
    simp only [← map_smul, ← map_add] at h2
    have h3 := c.injective_fderiv_thickBand _ _ _ h2
    set θ := ((-(w[i]).sign : ℤ) : ℝ) * t
    have h4 : (1 - u) * (1 * Real.cos θ) + u * (3 * Real.cos θ) = r * ((2 * Real.pi)⁻¹ * 0) :=
      congrArg (fun p => p.1.2) h3
    have h5 : (1 - u) * Real.sin θ + u * Real.sin θ = r * ((2 * Real.pi)⁻¹ * 0) :=
      congrArg Prod.snd h3
    have h6 : (1 + 2 * u) * Real.cos θ = 0 := by linear_combination h4
    have h7 : Real.sin θ = 0 := by linear_combination h5
    have h8 := Real.sin_sq_add_cos_sq θ
    rw [h7, (mul_eq_zero.1 h6).resolve_left (by linarith [hu.1])] at h8
    norm_num at h8

end Published2.Links.LayeredLink
