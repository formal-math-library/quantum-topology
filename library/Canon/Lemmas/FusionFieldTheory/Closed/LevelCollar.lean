/-
A bordism in space whose collar follows a flow across a regular level.
-/
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.FusionFieldTheory.Closed.CollarStretch

/-!
# Collars along a flow

Let a bordism without incoming end lie in a Euclidean space, its end in the zero level of a
function and the points just below that level inside it.  A flow which raises the function at unit
speed near the level gives a second collar of the end, and collars are unique up to a
diffeomorphism: after one of these the collar of the bordism up to the distance one is the flow,
run downwards at a small speed.

## Main results

* `FusionFieldTheory.exists_levelCollar`: the collar along the flow.
* `FusionFieldTheory.exists_adapted_immersion`: **the image with the collar along the flow.**
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace FusionFieldTheory

variable {m : ℕ} {L : ClosedOrientedManifold m}
  {W : BordismB (ClosedOrientedManifold.empty m) L}
  {φ : W.carrier → EuclideanSpace ℝ (Fin (m + 1))} {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {δ : ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}

/-- **The collar along the flow.** -/
theorem exists_levelCollar (hφ : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ φ) (hinj : Injective φ)
    (hbij : ∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) φ w)) (hf : ContDiff ℝ ∞ f)
    (hδ : 0 < δ)
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hfΘ : ∀ s x, |f x| < δ → |f x + s| < δ → f (Θ s x) = f x + s)
    (hend : ∀ y, f (φ (W.outEnd y)) = 0) (hsub : f ⁻¹' Ioc (-δ) 0 ⊆ range φ) :
    ∃ (c : EuclideanHalfSpace 1 × L.carrier → W.carrier) (ε : ℝ), 0 < ε ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Injective c ∧
      (∀ y, c (Manifold.halfLineMk 0, y) = W.outEnd y) ∧
      ∀ p : EuclideanHalfSpace 1 × L.carrier, Manifold.halfLineCoord p.1 < ε →
        φ (c p) = Θ (-Manifold.halfLineCoord p.1) (φ (W.outEnd p.2)) := by
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := Manifold.exists_contDiff_squeeze hδ
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  let a : EuclideanHalfSpace 1 → ℝ := fun t => -κ (Manifold.halfLineCoord t)
  let b : L.carrier → EuclideanSpace ℝ (Fin (m + 1)) := fun y => φ (W.outEnd y)
  have ha : ∀ t, a t ∈ Ioc (-δ) 0 := fun t => ⟨neg_lt_neg (hκlt _), neg_nonpos.2 (hκ0 ▸
    hκm.monotone (Manifold.halfLineCoord_nonneg t))⟩
  have hval : ∀ t y, f (Θ (a t) (b y)) = a t := fun t y => by
    have h := hfΘ (a t) (b y) (by rw [hend]; simpa using hδ) (by
      rw [hend, zero_add, abs_lt]
      exact ⟨(ha t).1, (ha t).2.trans_lt hδ⟩)
    rwa [hend, zero_add] at h
  let G : EuclideanHalfSpace 1 × L.carrier → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p => Θ (a p.1) (b p.2)
  have hmem : ∀ p, G p ∈ range φ := fun p => hsub (by
    change f (G p) ∈ Ioc (-δ) 0
    rw [hval]
    exact ha p.1)
  choose c hc using hmem
  have hb : ContMDiff (𝓡 m) (𝓡 (m + 1)) ∞ b :=
    hφ.comp (W.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id))
  have has : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ a :=
    (hκ.neg).comp_contMDiff Manifold.contMDiff_halfLineCoord
  have hG : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡 (m + 1)) ∞ G :=
    hΘ.comp_contMDiff ((has.comp contMDiff_fst).prodMk_space (hb.comp contMDiff_snd))
  have hcs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hφ hinj (fun w => (hbij w).1) hG hc
  have hc0 : ∀ y, c (Manifold.halfLineMk 0, y) = W.outEnd y := fun y => hinj <| by
    rw [hc]
    change Θ (-κ (Manifold.halfLineCoord (Manifold.halfLineMk 0))) (b y) = b y
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, hκ0, neg_zero, h0]
  -- the height and the foot of a point determine it
  let R : EuclideanSpace ℝ (Fin (m + 1)) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x => (f x, Θ (-f x) x)
  have hRG : R ∘ G = Prod.map a b := funext fun p => Prod.ext (hval _ _) (by
    change Θ (-f (Θ (a p.1) (b p.2))) (Θ (a p.1) (b p.2)) = b p.2
    rw [hval, ← hadd, neg_add_cancel, h0])
  have hcinj : Injective c := fun p q h => by
    have e : Prod.map a b p = Prod.map a b q := by
      rw [← hRG]
      exact congrArg R (by rw [← hc, ← hc, h] : G p = G q)
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (Manifold.halfLine_ext (hκm.injective (neg_inj.1 e₁)))
      (Prod.ext_iff.1 (W.injective_outCollar (hinj e₂) :
        (Manifold.halfLineMk 0, p.2) = (Manifold.halfLineMk 0, q.2))).2
  have hbij' : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c p) := fun p => by
    have hcomp : φ ∘ c = G := funext hc
    have hR : ContMDiff (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 (m + 1))) ∞ R :=
      hf.contMDiff.prodMk (hΘ.comp (hf.neg.prodMk contDiff_id)).contMDiff
    have hbd : Injective (mfderiv (𝓡 m) (𝓡 (m + 1)) b p.2) := by
      have hi := ((hasMFDerivAt_const (I := 𝓡 m) (I' := 𝓡∂ 1) (Manifold.halfLineMk 0) p.2).prodMk
        (hasMFDerivAt_id (I := 𝓡 m) p.2))
      have hd := (hφ.mdifferentiableAt (by simp) (x := W.outEnd p.2)).hasMFDerivAt.comp p.2
        (((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.2 hi)
      change Injective (mfderiv (𝓡 m) (𝓡 (m + 1)) (φ ∘ W.outEnd) p.2)
      rw [hd.mfderiv]
      exact (hbij _).1.comp (((W.isLocalDiffeomorph_outCollar _).mfderivToContinuousLinearEquiv
        (by simp)).injective.comp fun u v h => congrArg Prod.snd h)
    have had : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) a p.1) := by
      have hd := ((hκ.differentiable (by simp) _).hasDerivAt.neg.hasFDerivAt.hasMFDerivAt).comp p.1
        (Manifold.hasMFDerivAt_halfLineCoord p.1)
      change Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ)
        ((-κ) ∘ Manifold.halfLineCoord) p.1)
      rw [hd.mfderiv]
      refine fun (u v : EuclideanSpace ℝ (Fin 1)) h => PiLp.ext fun i => ?_
      have h' : u 0 * -deriv κ (Manifold.halfLineCoord p.1) =
          v 0 * -deriv κ (Manifold.halfLineCoord p.1) := h
      fin_cases i
      exact mul_right_cancel₀ (neg_ne_zero.2 (hκd _).ne') h'
    have hinjG : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡 (m + 1)) G p) := by
      refine Injective.of_comp
        (f := mfderiv (𝓡 (m + 1)) (𝓘(ℝ).prod (𝓡 (m + 1))) R (G p)) ?_
      have h := mfderiv_comp p (hR.mdifferentiableAt (by simp))
        (hG.mdifferentiableAt (by simp) (x := p))
      rw [hRG, mfderiv_prodMap (has.mdifferentiableAt (by simp))
        (hb.mdifferentiableAt (by simp))] at h
      exact (congrArg (fun L => Injective (DFunLike.coe L)) h).mp (had.prodMap hbd)
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
      simp [add_comm]
    have hGb : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡 (m + 1)) G p) := ⟨hinjG,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡 (m + 1)) G p).toLinearMap) hrank).1 hinjG⟩
    have h := mfderiv_comp p (hφ.mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp) (x := p))
    rw [hcomp] at h
    exact (Bijective.of_comp_iff' (hbij (c p)) _).1
      ((congrArg (fun L => Bijective (DFunLike.coe L)) h).mp hGb)
  refine ⟨c, δ / 4, by positivity, fun p => ?_, hcinj, hc0, fun p hp => ?_⟩
  · by_cases hp : Manifold.halfLineCoord p.1 = 0
    · obtain ⟨t, y⟩ := p
      obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
        (hp.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
      exact Manifold.isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hcs y
        (hbij' _) (Eventually.of_forall fun y' => by
          rw [hc0, W.boundary_eq]
          exact Or.inr ⟨(Manifold.halfLineMk 0, y'),
            Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
    · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
        (Eventually.of_forall hcs) (hbij' p)
      change p ∈ ((𝓡∂ 1).prod (𝓡 m)).interior (EuclideanHalfSpace 1 × L.carrier)
      rw [ModelWithCorners.interior_prod]
      refine ⟨?_, BoundarylessManifold.isInteriorPoint' p.2⟩
      exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint p.1).2 fun h =>
        hp ((Manifold.mem_boundary_euclideanHalfSpace_iff _).1 h)
  · rw [hc]
    change Θ (-κ (Manifold.halfLineCoord p.1)) (b p.2) = _
    rw [hκid _ hp.le]

/-- **The image with the collar along the flow.** -/
theorem exists_adapted_immersion
    {o : Manifold.Orientation (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1)))}
    (hφ : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ φ) (hinj : Injective φ)
    (hbij : ∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) φ w))
    (hor : ∀ w, W.orientation.PreservesAt o φ w) (hf : ContDiff ℝ ∞ f) (hδ : 0 < δ)
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hfΘ : ∀ s x, |f x| < δ → |f x + s| < δ → f (Θ s x) = f x + s)
    (hend : ∀ y, f (φ (W.outEnd y)) = 0) (hsub : f ⁻¹' Ioc (-δ) 0 ⊆ range φ) :
    ∃ (ψ : W.carrier → EuclideanSpace ℝ (Fin (m + 1))) (a : ℝ), 0 < a ∧ a < δ ∧
      ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ ψ ∧ Injective ψ ∧ range ψ = range φ ∧
      (∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) ψ w)) ∧
      (∀ w, W.orientation.PreservesAt o ψ w) ∧
      ∀ p : EuclideanHalfSpace 1 × L.carrier, Manifold.halfLineCoord p.1 ≤ 1 →
        ψ (W.outCollar p) = Θ (-(a * Manifold.halfLineCoord p.1)) (φ (W.outEnd p.2)) := by
  obtain ⟨c, ε, hε, hc, hcinj, hc0, hcφ⟩ :=
    exists_levelCollar hφ hinj hbij hf hδ hΘ h0 hadd hfΘ hend hsub
  obtain ⟨Φ, ε', hε', hΦc, -, hΦo⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    W.isLocalDiffeomorph_outCollar W.injective_outCollar hc hcinj fun y => (hc0 y).symm
  obtain ⟨a, S, ha, haε, hS, hS2⟩ := exists_halfLine_squeeze (lt_min (lt_min hε hε') hδ)
  let Γ : (EuclideanHalfSpace 1 × L.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
      (EuclideanHalfSpace 1 × L.carrier) := S.prodCongr (Diffeomorph.refl (𝓡 m) L.carrier ∞)
  have hΓ : ∀ q : EuclideanHalfSpace 1 × L.carrier, 2 ≤ Manifold.halfLineCoord q.1 → Γ q = q :=
    fun q hq => Prod.ext (hS2 _ hq) rfl
  let K : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier :=
    Manifold.collarMapDiffeomorph W.isLocalDiffeomorph_outCollar W.injective_outCollar Γ hΓ
  have hK : W.orientation.Preserves W.orientation K :=
    Manifold.Orientation.preserves_collarMapDiffeomorph W.isLocalDiffeomorph_outCollar
      W.injective_outCollar
      (Manifold.Orientation.neg_preserves_iff.2 W.reverses_outCollar) Γ hΓ
  obtain ⟨oP, hoP, -⟩ := Manifold.Orientation.existsUnique_preserves W.orientation
    (hc.contMDiff.of_le (by simp)) fun p =>
      ((hc p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hΨ : W.orientation.Preserves W.orientation (K.trans Φ) :=
    hK.diffeomorph_trans (hΦo W.orientation oP hoP)
  have hd : ∀ w, MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (K.trans Φ) w :=
    (K.trans Φ).contMDiff.mdifferentiable (by simp)
  refine ⟨φ ∘ (K.trans Φ), a, ha, haε.trans_le (min_le_right _ _),
    hφ.comp (K.trans Φ).contMDiff, hinj.comp (K.trans Φ).injective,
    (K.trans Φ).surjective.range_comp φ, fun w => ?_, fun w => ?_, fun p hp => ?_⟩
  · rw [mfderiv_comp w (hφ.mdifferentiableAt (by simp)) (hd w)]
    exact (hbij _).comp (((K.trans Φ).isLocalDiffeomorph w).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  · exact (hor _).comp (hΨ w) (hφ.mdifferentiableAt (by simp)) (hd w)
  · have hlt : Manifold.halfLineCoord (Γ p).1 < min (min ε ε') δ :=
      (hS _ hp).trans_lt ((mul_le_of_le_one_right ha.le hp).trans_lt haε)
    change φ (Φ (K (W.outCollar p))) = _
    rw [show K (W.outCollar p) = W.outCollar (Γ p) from
      Manifold.collarMap_apply W.injective_outCollar _ p,
      hΦc _ (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
      hcφ _ (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
    exact congrArg (fun s => Θ (-s) (φ (W.outEnd p.2))) (hS _ hp)

end FusionFieldTheory
