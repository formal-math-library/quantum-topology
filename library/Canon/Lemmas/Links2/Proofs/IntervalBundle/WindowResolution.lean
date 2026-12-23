/-
Resolutions of crossings in windows of an interval bundle are skein triples.
-/
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.FramingHalfTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.LiftIsotopy
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RegularRest
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ResolutionWindow

/-!
# Resolutions in windows and skein triples

Let `p : M → F` be an oriented interval bundle over a surface, `M` without boundary.  The
proof's version of a smoothed crossing is `Canon.FibreWindow.IsResolution W w L LA LB`: over the
window `W` the link `L` is one crossing, the links `LA` and `LB` are its two smoothings there, and
the framing of `L` may differ from that of the crossing as long as it has the same number of half
turns.  The official version is the skein triple `Skein.IsSkeinTriple o P P₀ P₁` of links given by
bands.  A framed curve is compared with the bands along it by `Skein.OtherBridge.linkClass`.

* Every skein triple is, link by link, isotopic to a resolution in a window
  (`exists_isResolution_of_isSkeinTriple`).
* Every resolution is a skein triple after a change of the framing of `L` which keeps the number of
  half turns (`exists_isSkeinTriple_of_isResolution`), and for a knot `L` with regular shadow no
  change is needed (`exists_isSkeinTriple_of_isResolution_of_knot`).  For a link the change may move
  turns of the framing from one component to another.
* This does not matter in the official skein module: every resolution of a link with regular shadow
  satisfies the skein relation there (`skeinModule_mk_of_isResolution`).
-/

noncomputable section

open Set Function Bundle Module
open Canon Canon.Skein
open Skein.OtherBridge (linkClass)
open scoped Manifold ContDiff Real

namespace Published2.Links.IntervalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

section Framings

variable {o : ManifoldOrientation J M} {p : M → F} {w : TurnForms o}

/-- In a link with immersed shadow a new framing of one component which keeps the half turns gives
an isotopic link. -/
theorem isIsotopic_update_of_halfTurns_eq (hp : IsLineFibred I J p) {L : Canon.FramedLink J M}
    {i : Fin L.numComponents} (him : ∀ j t, L.shadowVelocity I p j t ≠ 0)
    {g : ℝ → TangentBundle J M} (h : IsFramedLinkBand (update L.band i g))
    (hproj : ∀ t, (g t).proj = (L.band i t).proj)
    (hturn : halfTurns I w p (⟨_, _, h⟩ : Canon.FramedLink J M) = halfTurns I w p L) :
    Canon.FramedLink.IsIsotopic ⟨_, _, h⟩ L := by
  classical
  have hE : finrank ℝ E' = 3 := w.finrank_eq
  obtain ⟨u, hus, hup, huproj, hpos⟩ := exists_positive_normal hE o
    (L.isFramedLinkBand.smooth i) (L.isFramedLinkBand.periodic i)
    (L.isFramedLinkBand.independent i)
  have hu : IsNormalField L i u := ⟨hus, hup, huproj, fun t => by
    obtain ⟨f, -, -, hf⟩ := hpos t
    refine (linearIndependent_triple_iff hE).1 (Decidable.by_contra fun hdep => hf.ne' ?_)
    exact f.map_linearDependent _ hdep⟩
  obtain ⟨n, θ, hθ, G, hG, hGp, hGproj, hGi, h0, h1⟩ := exists_rotated_family hE hu h hproj
  have hiso : Canon.FramedLink.IsIsotopic (⟨_, _, h⟩ : Canon.FramedLink J M) (rotatedLink hu hθ) :=
    isIsotopic_update hG hGp hGproj hGi h _ h0 h1
  -- the shadows stay immersed
  have hcurve : ∀ {b : ℝ → TangentBundle J M} (hb : IsFramedLinkBand (update L.band i b)),
      (∀ t, (b t).proj = (L.band i t).proj) →
      ∀ j t, (⟨_, _, hb⟩ : Canon.FramedLink J M).shadowVelocity I p j t ≠ 0 := by
    intro b hb he j t
    have hc : (⟨_, _, hb⟩ : Canon.FramedLink J M).curve j = L.curve j := funext fun t => by
      show (update L.band i b j t).proj = (L.band j t).proj
      rcases eq_or_ne j i with hj | hj
      · rw [hj, update_self]; exact he t
      · rw [update_of_ne hj]
    rw [Canon.FramedLink.shadowVelocity, hc]
    exact him j t
  have hGb : ∀ s, IsFramedLinkBand (update L.band i fun t => G (s, t)) := fun s =>
    isFramedLinkBand_update (hG.comp (f := fun t => (s, t))
      (contDiff_const.prodMk contDiff_id).contMDiff) (hGp s) (hGproj s) (hGi s)
  have hgr : halfTurns I w p (⟨_, _, h⟩ : Canon.FramedLink J M) =
      halfTurns I w p (rotatedLink hu hθ) := by
    refine halfTurns_eq_of_family hp (Equiv.refl _) (fun _ => false)
      (Φ := fun j q => update L.band i (fun t => G (q.1, t)) j q.2) (fun j => ?_) hGb
      (fun s _ => hcurve (hGb s) (hGproj s)) (fun j t => ?_) fun j t => ?_
    · rcases eq_or_ne j i with hj | hj
      · rw [hj]; simp only [update_self]; exact hG
      · simp only [update_of_ne hj]
        exact (L.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff
    · rcases eq_or_ne j i with hj | hj
      · simp [hj, h0]
      · simp [update_of_ne hj]
    · rcases eq_or_ne j i with hj | hj
      · show update L.band i _ j t = update L.band i _ j t
        simp [hj, h1]
      · show update L.band i _ j t = update L.band i _ j t
        simp [update_of_ne hj]
  -- the turned framing has `2 n` half turns more
  have hrot : framingTurn I w p (fun t => rotatedPoint (L.band i t) (u t) (θ t)) 0 1 =
      framingTurn I w p (L.band i) 0 1 + ((2 * n : ℤ) : ℝ) := by
    have hvol : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < w.vol (L.band i t).proj
        ![modelVec (I := J) (curveVelocity J (fun s => (L.band i s).proj) t),
          modelVec (I := J) (L.band i t).2, modelVec (I := J) (u t).2] := fun t _ => by
      refine lt_of_lt_of_eq (w.vol_pos _ _ (hpos t)) (congrArg (w.vol _) (funext fun k => ?_))
      fin_cases k <;> rfl
    have hθ1 : θ 1 = θ 0 + n * (2 * π) := by simpa using hθ.2 0
    have hvel := curveVelocity_add_intCast (I := J) (L.contMDiff_curve i) (L.periodic_curve i) 0 1
    rw [Int.cast_one, zero_add] at hvel
    rw [framingTurn_rotatedPoint hp (fun t _ => isShadowBandAt_band hp.contMDiff (him i t))
      hθ.1.continuous.continuousOn (fun t _ => hus.continuous.continuousAt) huproj hvol
      (.inr ⟨by rw [hθ1, Real.cos_add_int_mul_two_pi], by rw [hθ1, Real.sin_add_int_mul_two_pi],
        by simpa using L.isFramedLinkBand.periodic i 0, by simpa using hup 0, hvel⟩), hθ1]
    push_cast
    field_simp
    ring
  have hn : n = 0 := by
    have key : halfTurns I w p (rotatedLink hu hθ) - halfTurns I w p L = 2 * n := by
      rw [halfTurns, halfTurns]
      refine (Finset.sum_sub_distrib _ _).symm.trans
        ((Finset.sum_eq_single i (fun j _ hj => ?_)
          (fun h => absurd (Finset.mem_univ i) h)).trans ?_)
      · show round (framingTurn I w p (update L.band i _ j) 0 1) - _ = 0
        rw [update_of_ne hj, sub_self]
      · show round (framingTurn I w p (update L.band i _ i) 0 1) - _ = 2 * n
        rw [update_self, hrot, round_add_intCast]
        ring
    rw [← hgr, hturn, sub_self] at key
    omega
  subst hn
  -- an angle without a full turn is unwound
  let χ : ℝ → ℝ := Real.smoothTransition
  let ψ : ℝ × ℝ → ℝ := fun q => (1 - χ q.1) * θ q.2
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hθ.1.comp contDiff_snd)
  have hL : IsFramedLinkBand (update L.band i (L.band i)) := by
    rw [update_eq_self]; exact L.isFramedLinkBand
  refine .trans _ _ _ hiso (.trans _ _ _ (isIsotopic_update
    (G := fun q => rotatedPoint (L.band i q.2) (u q.2) (ψ q)) (g₁ := L.band i)
    (hu.contMDiff_rotated hψ contDiff_snd)
    (fun s => hu.periodic_rotated (θ := fun t => ψ (s, t)) (n := 0) fun t => ?_)
    (fun _ _ => rfl) (fun s t => hu.linearIndependent_rotated _ t) _ hL (fun t => ?_) fun t => ?_)
    (Canon.FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => ?_))
  · simp only [ψ, hθ.2 t]
    simp
  · simp [ψ, χ, Real.smoothTransition.zero]
  · simp [ψ, χ, Real.smoothTransition.one, rotatedPoint]
  · exact (congrFun (update_eq_self i L.band) j).symm

/-- Two framings of one knot with regular shadow are isotopic when they have the same half
turns. -/
theorem isIsotopic_of_image_eq_of_halfTurns_eq [T2Space M] (hp : IsLineFibred I J p)
    (w : TurnForms o) {L L' : Canon.FramedLink J M} (hL : L.numComponents = 1)
    (hr : L.IsRegularShadow I p) (himg : L'.image = L.image)
    (hturn : halfTurns I w p L' = halfTurns I w p L) : L'.IsIsotopic L := by
  classical
  obtain ⟨K, e, hK, he⟩ := Canon.FramedLink.exists_support_eq_curve_eq himg.symm
  let i : Fin L.numComponents := ⟨0, hL ▸ one_pos⟩
  have hi : ∀ j, j = i := fun j => Fin.ext (by have := j.2; omega)
  have hband : update L.band i (K.band (e i)) = fun j => K.band (e j) := funext fun j => by
    rw [hi j, update_self]
  have h : IsFramedLinkBand (update L.band i (K.band (e i))) := by
    rw [hband]
    simpa using K.isFramedLinkBand.reindex e.injective fun _ => false
  let U : Canon.FramedLink J M := ⟨_, _, h⟩
  have hU : U.support = K.support := by
    refine (iUnion_congr fun j => ?_ : U.support = ⋃ j, range (K.band (e j))).trans
      (e.surjective.iUnion_comp fun j => range (K.band j))
    exact congrArg range (congrFun hband j)
  refine .trans _ _ _ (Canon.FramedLink.isIsotopic_of_support_eq (hU.trans hK).symm)
    (isIsotopic_update_of_halfTurns_eq (w := w) hp hr.immersed h (he i) ?_)
  rw [← hturn]
  exact halfTurns_eq_of_support_eq hp (hU.trans hK) (hr.of_image_eq hp.contMDiff himg).immersed

end Framings

variable [T2Space M] [SecondCountableTopology M] [BoundarylessManifold J M]
  {o : Manifold.Orientation J M} {p : M → F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- **Resolutions in windows are skein triples.**  If `LA` and `LB` resolve a crossing of `L` in a
window, then some link with the points and the half turns of `L` forms with them a skein triple. -/
theorem exists_isSkeinTriple_of_isResolution {w : TurnForms o.toOther}
    {W : FibreWindow I o.toOther p} {L LA LB : Canon.FramedLink J M}
    (h : W.IsResolution w L LA LB) :
    ∃ (L₁ : Canon.FramedLink J M) (P P₀ P₁ : _root_.Skein.FramedLink J M),
      L₁.image = L.image ∧ halfTurns I w p L₁ = halfTurns I w p L ∧
      linkClass L₁ = Quotient.mk _ P ∧ linkClass LA = Quotient.mk _ P₀ ∧
      linkClass LB = Quotient.mk _ P₁ ∧ _root_.Skein.IsSkeinTriple o P P₀ P₁ := by
  obtain ⟨K, L₁, himg, hturn, h₁, hA, hB⟩ := h.agrees
  have hint : ∀ L : Canon.FramedLink J M, _root_.Skein.OtherBridge.IsInterior L :=
    fun _ _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨P, P₀, P₁, e, e₀, e₁, hP⟩ :=
    _root_.Skein.OtherBridge.exists_isSkeinTriple_of_isKauffmanTriple o (hint L₁) (hint LA)
      (hint LB) ⟨W.space, K, W.isPositiveEmbedding, h₁, hA, hB⟩
  exact ⟨L₁, P, P₀, P₁, himg, hturn, e, e₀, e₁, hP⟩

/-- **Resolutions of a crossing of a knot are skein triples**, with the framings that the knot and
its smoothings have. -/
theorem exists_isSkeinTriple_of_isResolution_of_knot (hp : IsLineFibred I J p)
    {w : TurnForms o.toOther} {W : FibreWindow I o.toOther p} {L LA LB : Canon.FramedLink J M}
    (h : W.IsResolution w L LA LB) (hL : L.numComponents = 1) (hr : L.IsRegularShadow I p) :
    ∃ P P₀ P₁ : _root_.Skein.FramedLink J M, linkClass L = Quotient.mk _ P ∧
      linkClass LA = Quotient.mk _ P₀ ∧ linkClass LB = Quotient.mk _ P₁ ∧
      _root_.Skein.IsSkeinTriple o P P₀ P₁ := by
  obtain ⟨L₁, P, P₀, P₁, himg, hturn, e, e₀, e₁, hP⟩ := exists_isSkeinTriple_of_isResolution h
  exact ⟨P, P₀, P₁, (_root_.Skein.OtherBridge.linkClass_eq_of_isIsotopic
    (isIsotopic_of_image_eq_of_halfTurns_eq hp w hL hr himg hturn)).symm.trans e, e₀, e₁, hP⟩

/-- **Resolutions satisfy the skein relation**: if `LA` and `LB` resolve a crossing of the link `L`
with regular shadow, then `[L] = A [LA] + A⁻¹ [LB]` in the official skein module. -/
theorem skeinModule_mk_of_isResolution (hp : IsLineFibred I J p) {w : TurnForms o.toOther}
    {W : FibreWindow I o.toOther p} {L LA LB : Canon.FramedLink J M}
    (h : W.IsResolution w L LA LB) (hr : L.IsRegularShadow I p) (R : Type*) [CommRing R] (A : Rˣ)
    {P P₀ P₁ : _root_.Skein.FramedLink J M} (e : linkClass L = Quotient.mk _ P)
    (e₀ : linkClass LA = Quotient.mk _ P₀) (e₁ : linkClass LB = Quotient.mk _ P₁) :
    _root_.Skein.SkeinModule.mk o R A P = (A : R) • _root_.Skein.SkeinModule.mk o R A P₀ +
      (↑A⁻¹ : R) • _root_.Skein.SkeinModule.mk o R A P₁ := by
  obtain ⟨L₁, Q, Q₀, Q₁, himg, hturn, f, f₀, f₁, hQ⟩ := exists_isSkeinTriple_of_isResolution h
  obtain ⟨K, d, hK, hd⟩ := Canon.FramedLink.exists_support_eq_curve_eq himg.symm
  obtain ⟨n, hn, hmk⟩ := exists_halfTurns_of_curve_eq (w := w) hp R A L K d hd hr.immersed
    fun _ => BoundarylessManifold.isInteriorPoint
  have hn0 : n = 0 := by
    rw [halfTurns_eq_of_support_eq hp hK (hr.of_image_eq hp.contMDiff himg).immersed, hturn] at hn
    omega
  rw [hn0, zpow_zero, Units.val_one, one_smul] at hmk
  have hE : finrank ℝ E' = 3 := w.finrank_eq
  rw [← _root_.Skein.OtherBridge.skeinModuleEquiv_mk o hE R A L P e, ← hmk,
    Canon.SkeinModule.mk_eq_mk_of_isIsotopic (Canon.FramedLink.isIsotopic_of_support_eq hK),
    _root_.Skein.OtherBridge.skeinModuleEquiv_mk o hE R A L₁ Q f,
    _root_.Skein.SkeinModule.mk_skeinTriple o R A hQ,
    _root_.Skein.SkeinModule.mk_eq_of_isotopic o R A (Quotient.exact (f₀.symm.trans e₀)),
    _root_.Skein.SkeinModule.mk_eq_of_isotopic o R A (Quotient.exact (f₁.symm.trans e₁))]

omit [SecondCountableTopology M] in
/-- **Skein triples are resolutions in windows**: every skein triple in an interval bundle is, link
by link, isotopic to the resolution of a crossing of a link with regular shadow. -/
theorem exists_isResolution_of_isSkeinTriple [T2Space F] (hF : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) (w : TurnForms o.toOther)
    {P P₀ P₁ : _root_.Skein.FramedLink J M} (h : _root_.Skein.IsSkeinTriple o P P₀ P₁) :
    ∃ (W : FibreWindow I o.toOther p) (L LA LB : Canon.FramedLink J M),
      W.IsResolution w L LA LB ∧ L.IsRegularShadow I p ∧ linkClass L = Quotient.mk _ P ∧
      linkClass LA = Quotient.mk _ P₀ ∧ linkClass LB = Quotient.mk _ P₁ := by
  obtain ⟨N, NA, NB, hN, e, e₀, e₁⟩ :=
    _root_.Skein.OtherBridge.exists_isKauffmanTriple_of_isSkeinTriple o h
  obtain ⟨W, K, L, LA, LB, hK, i, i₀, i₁, hL, hA, hB, hr, -, -⟩ :=
    FibreWindow.exists_regular_kauffmanTriple hF hps hN
  refine ⟨W, L, LA, LB, ⟨⟨K, L, rfl, rfl, hL, hA, hB⟩, fun y hy hy' => ?_⟩, hr,
    (_root_.Skein.OtherBridge.linkClass_eq_of_isIsotopic i).symm.trans e,
    (_root_.Skein.OtherBridge.linkClass_eq_of_isIsotopic i₀).symm.trans e₀,
    (_root_.Skein.OtherBridge.linkClass_eq_of_isIsotopic i₁).symm.trans e₁⟩
  obtain ⟨q, hq, rfl⟩ := W.exists_space_eq_mem isArmedModel_crossingModel hL hK hy hy'
  exact ⟨q, hq, rfl⟩

end Published2.Links.IntervalBundle
