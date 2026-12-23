/-
Sweeps with one movie map give twists with one class map.
-/
import Canon.FoamCategories.Ball.Proofs.MovieMaps
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.SameLink.Joined
import Canon.Lemmas.FoamCategories.Lasagna.RadialShells
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Canon.Lemmas.Lasagna.CableBraid.Slide.Exists
import Canon.Lemmas.Lasagna.CableBraid.Slide.Opposite

/-!
# The shell of a twist

The diagram of a twist of two neighbours in a model tube is the cobordism swept by the moving
parallels put in the shell, with its orientation.  So an algebra of foam homology sends it to the
map of the movies of that cobordism.  The first exchange may be replaced by a sweep: if a sweep
and the opposite sweep have one movie map, the twists that begin with the two exchanges have one
class map.

## Main definitions

* `FurtherProofs.LasagnaBraid.IsSweptBy`: an isotopy through the windings of a sweep.

## Main results

* `FurtherProofs.LasagnaBraid.exists_isOrientedShellOver_twist`: the oriented shell.
* `FurtherProofs.LasagnaBraid.isotopicB_twist`: a twist is a sweep and the exchange back.
* `FurtherProofs.LasagnaBraid.classMap_twistPath_eq_of_sweeps`: one class map.
-/

open GlFoam FoamCat Knot Set FloerLinks
open Lasagna Lasagna.CableBraid Lasagna.CableBraid.Winding
open scoped Manifold ContDiff

noncomputable section
set_option maxSynthPendingDepth 3

namespace FurtherProofs.LasagnaBraid

variable {m n : ℕ} {W : Winding m} {η σ γ : ℝ}

/-- The isotopy runs through the windings of the sweep. -/
def IsSweptBy {X : Exchange W n} (S : X.Sweep)
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (f : Link.Isotopy L L') : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ a θ, f.toFun t a θ = (S.winding t).curve a θ

/-- Parallels with smoothly varying offsets have smoothly varying curves. -/
theorem contDiff_parallels_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Fin n → Fin m} {d : Fin n → ℤˣ} (P : E → Parallels W n) (hc : ∀ p, (P p).comp = c)
    (hd : ∀ p, (P p).dir = d) (ho : ∀ a, ContDiff ℝ ∞ fun p : E × ℝ => (P p.1).offset a p.2)
    (a : Fin n) : ContDiff ℝ ∞ fun p : E × ℝ => (P p.1).winding.curve a p.2 := by
  convert mirrorMap.contDiff.comp (Parallels.contDiff_mirror_curve P hc hd ho a) using 1
  funext p
  ext i
  fin_cases i <;> simp [mirrorMap_apply]

/-- The links of close states of an exchange are embedded. -/
theorem isEmbedded_state {X : Exchange W n} (hW : W.IsWindows η σ γ)
    (hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2) (Y : X.State) :
    Y.parallels.winding.IsEmbedded :=
  Parallels.isEmbedded (Exchange.State.isClose Y hX) hW fun _ _ _ hc hne =>
    Exchange.State.offset_ne Y hc hne

section Orientation

/-- The map into the shell is smooth. -/
theorem differentiable_radialPoint : Differentiable ℝ Lasagna.radialPoint :=
  ((((contDiff_const.add contDiff_snd).div_const 2).smul
    (contDiff_coe_stereoInv.comp contDiff_fst) : ContDiff ℝ ∞ Lasagna.radialPoint)).differentiable
      (by simp)

/-- Of positive heights points with one place in the shell are equal. -/
theorem eq_of_radialPoint_eq {p q : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : 0 ≤ p.2) (hq : 0 ≤ q.2)
    (h : Lasagna.radialPoint p = Lasagna.radialPoint q) : p = q := by
  have hn := congrArg norm h
  simp only [Lasagna.radialPoint, norm_smul, mem_sphere_zero_iff_norm.1 (stereoInv _).2, mul_one,
    Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hn
  have ht : p.2 = q.2 := by linarith
  simp only [Lasagna.radialPoint, ht] at h
  exact Prod.ext (stereoInv_injective (Subtype.ext
    (smul_right_injective _ (show (1 + q.2) / 2 ≠ 0 by positivity) h))) ht

/-- The differential into the shell is injective at positive heights. -/
theorem injective_fderiv_radialPoint {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : 0 ≤ q.2) :
    Function.Injective (fderiv ℝ Lasagna.radialPoint q) := fun u v h => by
  obtain ⟨x, t⟩ := q
  have e : fderiv ℝ Lasagna.radialPoint (x, t) ((u - v).1, (u - v).2) =
      (0 : ℝ) • (stereoInv x : EuclideanSpace ℝ (Fin 4)) + (0 : ℝ) •
        fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x 0 := by
    rw [Prod.mk.eta, map_sub, h, sub_self, zero_smul, zero_smul, add_zero]
  obtain ⟨h2, h1⟩ := RadialShells.eq_of_fderiv_radialPoint e
  rw [mul_zero] at h2
  rw [zero_smul] at h1
  have : (0 : ℝ) ≤ t := hq
  exact sub_eq_zero.1 (Prod.ext ((smul_eq_zero.1 h1).resolve_left (by positivity)) h2)

end Orientation

/-- A cable of a model tube is the vertical link of every link with the points of its
parallels. -/
theorem isVerticalLink_cable {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Tube L} {ε : ℝ} (hT : W.IsModelTube ε T) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ)
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Fintype.card (Strand k))}
    (hM : ∀ a θ, M a θ = (W.cableParallels k hpos).winding.curve a θ) :
    IsVerticalLink (cable T k) M := by
  have hmm : M.mirror.mirror = M := Link.ext fun a θ => by
    show mirrorMap (mirrorMap (M a θ)) = _
    ext i
    fin_cases i <;> simp [mirrorMap_apply]
  have h := hT.isVerticalMirror_cable k hpos (Equiv.refl _) M.mirror fun a θ => by
    rw [hmm, hM]
    rfl
  rw [IsVerticalMirror, hmm] at h
  exact h

section Twist

variable {ε : ℝ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {b₁ b₂ : Strand k} {hb : Neighbours b₁ b₂}
  {hε : 0 < ε} {hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ} {l l' : ℤˣ}
  {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Tube L}

/-- **The diagram of a twist is the oriented shell** over the cobordism swept by the moving
parallels. -/
theorem exists_isOrientedShellOver_twist (hT : W.IsModelTube ε T) (hW : W.IsWindows η σ γ)
    (hclose : ∀ b : Strand k, |ε * Real.arctan b.point.re| < γ / 2 ∧
      |ε * Real.arctan b.point.re| < σ / 2)
    {E : Lasagna.Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE : IsBraidDiagram T (W.twistPath hε hpos hb l l') E)
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Fintype.card (Strand k))}
    (hM : ∀ a θ, M a θ = (W.cableParallels k hpos).winding.curve a θ) :
    ∃ S : LinkCobordism M M, (∀ x t, (x, t) ∈ S.carrier ↔
      ∃ a θ, ((W.cableExchange hε hpos hb l).twistParallels l' t).winding.curve a θ = x) ∧
      IsOrientedShellOver E S := by
  set X := W.cableExchange hε hpos hb l
  set P := X.twistParallels l'
  have hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2 := fun a => hclose _
  have hemb : ∀ t, (P t).winding.IsEmbedded := fun t =>
    Parallels.isEmbedded (X.isClose_twistParallels l' t hX) hW fun a b τ hc hne => by
      rw [X.offset_twistParallels, X.offset_twistParallels]
      exact X.twistOffset_ne l' t (by rwa [(X.comp_twistParallels l' t).1] at hc) hne
  let Φ := fun t => (P t).winding.link (hemb t)
  have hΦ : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 a p.2 := fun a =>
    contDiff_parallels_curve P (fun t => (X.comp_twistParallels l' t).1)
      (fun t => (X.comp_twistParallels l' t).2) (fun c => by
        simp only [P, X.offset_twistParallels]
        exact (X.contDiff_twistOffset l' c).comp contDiff_fst) a
  have hends : ∀ t, t ≤ 1 / 6 ∨ 5 / 6 ≤ t → ∀ a θ, Φ t a θ = M a θ := fun t ht a θ => by
    rw [hM]
    show (P t).winding.curve a θ = _
    rw [Parallels.curve_congr (P := P t) (Q := W.cableParallels k hpos)
      (X.comp_twistParallels l' t).1 (X.comp_twistParallels l' t).2
      (funext fun c => funext fun τ => by
        rw [X.offset_twistParallels, X.twistOffset_end l' ht, level_cableExchange]
        rfl)]
  let S := LinkCobordism.ofFamilyBetween Φ hΦ (ε := 1 / 6) (by norm_num)
    (fun t ht => Link.ext fun a θ => by
      rw [hends t (.inl ht.le), hends 0 (.inl (by norm_num))])
    (fun t ht => Link.ext fun a θ => by
      rw [hends t (.inr (by linarith)), hends 1 (.inr (by norm_num))])
    (Equiv.refl _) (Equiv.refl _) (hends 0 (.inl (by norm_num))) (hends 1 (.inr (by norm_num)))
  have hS : ∀ x t, (x, t) ∈ S.carrier ↔ ∃ a θ, (P t).winding.curve a θ = x := fun x t =>
    Link.mem_carrier
  -- a sheet in the radius and the angle is the trace in the shell
  let e := Fintype.equivFin (Strand k)
  let ψ : Strand k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun b q =>
    (Φ (2 * q.1 - 1) (e b) q.2, 2 * q.1 - 1)
  have hψ : ∀ b,
      strandSheet T (W.twistPath hε hpos hb l l') b = Lasagna.radialPoint ∘ ψ b := fun b => by
    funext q
    have hsign : (P (2 * q.1 - 1)).sign (e b) = b.direction := by
      show (((P (2 * q.1 - 1)).dir (e b) : ℤ) : ℝ) = _
      rw [(X.comp_twistParallels l' _).2]
      exact (W.sign_cableParallels k hpos (e b)).trans (by rw [Equiv.symm_apply_apply])
    have hcomp : (P (2 * q.1 - 1)).comp (e b) = b.1 := by
      rw [(X.comp_twistParallels l' _).1]
      show ((Fintype.equivFin (Strand k)).symm (e b)).1 = _
      rw [Equiv.symm_apply_apply]
    have hoff : (P (2 * q.1 - 1)).offset (e b) ((P (2 * q.1 - 1)).sign (e b) * q.2) =
        tubeOffset ε (W.twistPath hε hpos hb l l' b q.1) := by
      rw [X.offset_twistParallels, tubeOffset_twistPath]
    show q.1 • (T b.1 _ : EuclideanSpace ℝ (Fin 4)) =
      ((1 + (2 * q.1 - 1)) / 2) • (stereoInv ((P _).winding.curve (e b) q.2) : EuclideanSpace ℝ _)
    rw [(P _).curve_eq_tubePoint hcomp hoff, hsign, hT.2]
    congr 1
    ring
  refine ⟨S, hS, ⟨hE.1, hE.2.1.trans (Set.ext fun x => ?_)⟩, fun q hq u v huv => ?_⟩
  · rw [mem_strandCylinders_iff]
    constructor
    · rintro ⟨b, r, θ, hr, rfl⟩
      exact ⟨ψ b (r, θ), ⟨(hS _ _).2 ⟨e b, θ, rfl⟩,
        show (0 : ℝ) ≤ 2 * r - 1 by linarith [hr.1],
        show 2 * r - 1 ≤ 1 by linarith [hr.2]⟩, (congrFun (hψ b) _).symm⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht0, ht1⟩, rfl⟩
      simp only at ht0 ht1
      obtain ⟨a, θ, rfl⟩ := (hS y t).1 hy
      refine ⟨e.symm a, (1 + t) / 2, θ, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hψ]
      show _ = Lasagna.radialPoint (_, _)
      rw [Equiv.apply_symm_apply, show 2 * ((1 + t) / 2) - 1 = t by ring]
      rfl
  · rw [hE.2.2.1] at huv
    obtain ⟨b, r, θ, u', v', hr, hdet, e'⟩ := huv
    have hq0 : 0 ≤ q.2 := hq.2.1
    obtain rfl : q = ψ b (r, θ) := eq_of_radialPoint_eq hq0
      (show (0 : ℝ) ≤ 2 * r - 1 by linarith [hr.1])
      ((congrArg (fun z => z.1.proj) e').trans (congrFun (hψ b) _))
    -- the differential of the sheet
    have haff : HasFDerivAt (fun p : ℝ × ℝ => (p.2, 2 * p.1 - 1))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))
        (r, θ) := hasFDerivAt_snd.prodMk ((hasFDerivAt_fst.const_mul (2 : ℝ)).sub_const 1)
    have htr := (Link.hasFDerivAt_traceMap Φ (hΦ (e b)) (θ, 2 * r - 1)).differentiableAt
    set A := fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 (e b) p.2) (2 * r - 1, θ) (1, 0)
    set V := deriv (Φ (2 * r - 1) (e b)) θ
    have hd : ∀ w : ℝ × ℝ, fderiv ℝ (strandSheet T (W.twistPath hε hpos hb l l') b) (r, θ) w =
        fderiv ℝ Lasagna.radialPoint (ψ b (r, θ)) (w.2 • V + (2 * w.1) • A, 2 * w.1) := fun w => by
      have h := ((differentiable_radialPoint _).hasFDerivAt.comp (r, θ)
        ((htr.hasFDerivAt).comp (r, θ) haff)).fderiv
      rw [hψ]
      refine (DFunLike.congr_fun h w).trans (congrArg (fderiv ℝ Lasagna.radialPoint _) ?_)
      show fderiv ℝ (fun q : ℝ × ℝ => (Φ q.2 (e b) q.1, q.2)) (θ, 2 * r - 1) (w.2, 2 * w.1) = _
      rw [show ((w.2, 2 * w.1) : ℝ × ℝ) = w.2 • ((1 : ℝ), (0 : ℝ)) + (2 * w.1) • ((0 : ℝ), (1 : ℝ))
        by simp, map_add, map_smul, map_smul, Link.fderiv_traceMap_fst Φ (hΦ _),
        Link.fderiv_traceMap_snd Φ (hΦ _)]
      simp [V, A]
    have hinj := injective_fderiv_radialPoint (q := ψ b (r, θ))
      (show (0 : ℝ) ≤ 2 * r - 1 by linarith [hr.1])
    obtain rfl := hinj ((congrArg (fun z => z.1.2) e').trans (hd u'))
    obtain rfl := hinj ((congrArg (fun z => z.2.2) e').trans (hd v'))
    show 0 < Knot.wedge (collarCoframe ((Φ (2 * r - 1)).velocityAt (Φ (2 * r - 1) (e b) θ))) _ _
    rw [Link.velocityAt_apply]
    have hV : (0 : ℝ) < ‖V‖ ^ 2 := by
      have := (Φ (2 * r - 1)).deriv_ne_zero (e b) θ
      positivity
    simp only [Knot.wedge, collarCoframe]
    simp [inner_add_right, inner_smul_right, V]
    nlinarith [mul_pos hV hdet]

end Twist

/-- The exchange back ends at the levels. -/
theorem offset_back_step {X : Exchange W n} (l : ℤˣ) {u : ℝ} (hu : 2 / 3 ≤ u) :
    ((X.back l).step u).offset = (X.step 0).offset := by
  funext c τ
  rw [((X.back l).step u).offset_of_turn_eq_one (fun _ => rfl) (fun _ => flatTurn_of_ge hu),
    (X.step 0).offset_of_turn_eq_neg_one (fun _ => rfl) (fun _ => flatTurn_of_le (by norm_num))]
  show ((X.level (Equiv.swap X.fst X.snd (Equiv.swap X.snd X.fst c)) : ℝ) : ℂ) = _
  rw [Equiv.swap_comm X.snd X.fst, Equiv.swap_apply_self]

/-- An isotopy through a sweep of the full width begins at the levels and ends where the exchange
back begins. -/
theorem apply_of_isSweptBy {X : Exchange W n} (l : ℤˣ) {R : X.Sweep} (hw : R.width = X.half)
    {L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {f : Link.Isotopy L₀ L₁}
    (hf : IsSweptBy R f) (c : Fin n) (θ : ℝ) :
    L₀ c θ = (X.step 0).parallels.winding.curve c θ ∧
      f.toFun 1 c θ = ((X.back l).step 0).parallels.winding.curve c θ := by
  obtain ⟨δ, hδ, hlo, hhi⟩ := R.profile.exists_still
  obtain ⟨δ', hδ', h0⟩ := f.start'
  constructor
  · rw [← h0 0 hδ', hf 0 ⟨le_rfl, zero_le_one⟩]
    show (R.state 0).parallels.winding.curve c θ = _
    refine congrFun (congrFun (Parallels.curve_congr (P := (R.state 0).parallels)
      (Q := (X.step 0).parallels) rfl rfl (funext fun e => funext fun τ => ?_)) c) θ
    exact ((R.state 0).offset_of_turn_eq_neg_one (fun _ => hw) (fun τ' => hlo 0 hδ τ') e τ).trans
      ((X.step 0).offset_of_turn_eq_neg_one (fun _ => rfl)
        (fun _ => flatTurn_of_le (by norm_num)) e τ).symm
  · rw [hf 1 ⟨zero_le_one, le_rfl⟩]
    show (R.state 1).parallels.winding.curve c θ = _
    refine congrFun (congrFun (Parallels.curve_congr (P := (R.state 1).parallels)
      (Q := ((X.back l).step 0).parallels) rfl rfl ?_) c) θ
    exact Exchange.offset_back (fun _ => hw) (fun τ' => hhi 1 (by linarith) τ') (fun _ => rfl)
      fun _ => flatTurn_of_le (by norm_num)

/-- The exchange back sweeps out a cobordism from the end of a sweep to its beginning. -/
theorem exists_backCobordism {X : Exchange W n} (hW : W.IsWindows η σ γ)
    (hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2) (l : ℤˣ) {R : X.Sweep}
    (hw : R.width = X.half) {L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {f : Link.Isotopy L₀ L₁} (hf : IsSweptBy R f) :
    ∃ B : LinkCobordism L₁ L₀, ∀ x t, (x, t) ∈ B.carrier ↔
      ∃ a θ, ((X.back l).step t).parallels.winding.curve a θ = x := by
  have hemb : ∀ u, ((X.back l).step u).parallels.winding.IsEmbedded := fun u =>
    isEmbedded_state (X := X.back l) hW (fun c => hX _) _
  -- read backwards it is an isotopy
  let r : Link.Isotopy L₀ L₁ :=
    { toFun := fun t => ((X.back l).step (1 - t)).parallels.winding.link (hemb _)
      contMDiff' := fun c => Link.contMDiff_prod_iff_contDiff.2
        ((contDiff_parallels_curve (fun u => ((X.back l).step u).parallels) (fun _ => rfl)
          (fun _ => rfl) (fun e => Exchange.State.contDiff_offset_family (X.back l).step
            (X.back l).contDiff_step.1 (X.back l).contDiff_step.2 e) c).comp
          (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
          ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
      start' := ⟨1 / 3, by norm_num, fun t ht => Link.ext fun c θ => by
        rw [(apply_of_isSweptBy l hw hf c θ).1]
        exact congrFun (congrFun (Parallels.curve_congr
          (P := ((X.back l).step (1 - t)).parallels) (Q := (X.step 0).parallels) rfl rfl
          (offset_back_step l (by linarith))) c) θ⟩
      finish' := ⟨1 / 3, by norm_num, fun t ht => Link.ext fun c θ => by
        show ((X.back l).step (1 - t)).parallels.winding.curve c θ =
          ((X.back l).step (1 - 1)).parallels.winding.curve c θ
        rw [Exchange.step_eq_zero (show 1 - t ≤ 1 / 3 by linarith), sub_self]⟩
      isReparametrization' := by
        convert f.isReparametrization' using 1
        refine Link.ext fun c θ => ?_
        show ((X.back l).step (1 - 1)).parallels.winding.curve c θ = _
        rw [sub_self, (apply_of_isSweptBy l hw hf c θ).2] }
  refine ⟨(r.track (Equiv.refl _) fun _ _ => rfl).reverse, fun x t => ?_⟩
  show x ∈ (r.toFun (1 - t)).carrier ↔ _
  rw [Link.mem_carrier]
  show (∃ c θ, ((X.back l).step (1 - (1 - t))).parallels.winding.curve c θ = x) ↔ _
  rw [sub_sub_cancel]

/-- **A twist is a track of a sweep followed by the exchange back**, up to isotopy. -/
theorem isotopicB_twist {X : Exchange W n} (hW : W.IsWindows η σ γ)
    (hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2) (l : ℤˣ) (R : X.Sweep)
    (hw : R.width = X.half) {L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (f : Link.Isotopy L₀ L₁) (hf : IsSweptBy R f) (B : LinkCobordism L₁ L₀)
    (hB : ∀ x t, (x, t) ∈ B.carrier ↔
      ∃ a θ, ((X.back l).step t).parallels.winding.curve a θ = x) (S : LinkCobordism L₀ L₀)
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔ ∃ c θ, (X.twistParallels l t).winding.curve c θ = x) :
    S.IsotopicB ((f.track (Equiv.refl _) fun _ _ => rfl).stack B) := by
  obtain ⟨δ₀, hδ₀, hlo, hhi⟩ := R.profile.exists_still
  set δ := min δ₀ (1 / 3)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ3 : δ ≤ 1 / 3 := min_le_right _ _
  have hr0 : ∀ t < δ, R.state t = X.step 0 := fun t ht => by
    have e1 : R.profile.turn t = fun _ => flatTurn 0 := funext fun τ => by
      rw [hlo t (by linarith [min_le_left δ₀ (1 / 3)]) τ, flatTurn_of_le (by norm_num)]
    simp only [Exchange.Sweep.state, Exchange.step, hw, e1]
  have hr1 : ∀ t > 1 - δ, R.state t = X.step 1 := fun t ht => by
    have e1 : R.profile.turn t = fun _ => flatTurn 1 := funext fun τ => by
      rw [hhi t (by linarith [min_le_left δ₀ (1 / 3)]) τ, flatTurn_of_ge (by norm_num)]
    simp only [Exchange.Sweep.state, Exchange.step, hw, e1]
  -- the levels of the sweep are those of the isotopy at all times
  have hft : ∀ t c θ, f.toFun t c θ = (R.winding t).curve c θ := by
    intro t c θ
    rcases lt_or_ge t 0 with h | h
    · obtain ⟨δ', hδ', h0⟩ := f.start'
      rw [h0 t (h.trans hδ'), ← h0 0 hδ', hf 0 ⟨le_rfl, zero_le_one⟩]
      show (R.state 0).parallels.winding.curve c θ = (R.state t).parallels.winding.curve c θ
      rw [hr0 t (h.trans hδ), hr0 0 hδ]
    rcases le_or_gt t 1 with h' | h'
    · exact hf t ⟨h, h'⟩ c θ
    · obtain ⟨δ', hδ', h1⟩ := f.finish'
      rw [h1 t (by linarith), hf 1 ⟨zero_le_one, le_rfl⟩]
      show (R.state 1).parallels.winding.curve c θ = (R.state t).parallels.winding.curve c θ
      rw [hr1 t (by linarith), hr1 1 (by linarith)]
  -- the homotopy of the first half
  let F : ℝ → ℝ → X.State := fun r u => Exchange.State.mix r (X.step u) (R.state u)
  let G : ℝ → (X.back l).State := (X.back l).step
  let P : ℝ × ℝ → Parallels W n := fun p =>
    pathJoin (fun u => (F p.1 u).parallels) (fun u => (G u).parallels) p.2
  have hF0 : ∀ r t, t < δ → (F r t).offset = (X.step 0).offset := fun r t ht => by
    simp only [F, hr0 t ht, Exchange.step_eq_zero (show t ≤ 1 / 3 by linarith)]
    exact Exchange.State.offset_mix_self r rfl rfl
  have hF1 : ∀ r t, 1 - δ < t → (F r t).offset = (X.step 1).offset := fun r t ht => by
    simp only [F, hr1 t ht, Exchange.step_eq_one (show 2 / 3 ≤ t by linarith)]
    exact Exchange.State.offset_mix_self r rfl rfl
  have hjoin : (X.step 1).offset = (G 0).offset :=
    Exchange.offset_back (fun _ => rfl) (fun _ => flatTurn_of_ge (by norm_num)) (fun _ => rfl)
      fun _ => flatTurn_of_le (by norm_num)
  have hoff : ∀ p c τ, (P p).offset c τ =
      pathJoin (fun u => (F p.1 u).offset c τ) (fun u => (G u).offset c τ) p.2 := by
    intro p c τ
    simp only [P, pathJoin]
    split_ifs <;> rfl
  have hd : ∀ p, (P p).comp = X.comp ∧ (P p).dir = X.dir := fun p => by
    simp only [P, pathJoin]
    split_ifs <;> exact ⟨rfl, rfl⟩
  have hsmooth : ∀ c, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (P p.1).offset c p.2 := by
    intro c
    have hRw : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R.state p.1).width p.2 := contDiff_const
    have hRt : ContDiff ℝ ∞ fun p : ℝ × ℝ => (R.state p.1).turn p.2 := R.profile.contDiff_turn
    obtain ⟨hmw, hmt⟩ := Exchange.State.contDiff_mix (Y := X.step) (Y' := R.state)
      X.contDiff_step.1 X.contDiff_step.2 hRw hRt
    have hFz : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (F q.1.1 q.1.2).offset c q.2 :=
      Exchange.State.contDiff_offset_family (fun z : ℝ × ℝ => F z.1 z.2) hmw hmt c
    have hF : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (F q.1.1 q.2).offset c q.1.2 :=
      hFz.comp (f := fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.2), q.1.2))
        (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
          (contDiff_snd.comp contDiff_fst))
    have hG : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (G q.2).offset c q.1.2 :=
      (Exchange.State.contDiff_offset_family G (X.back l).contDiff_step.1
        (X.back l).contDiff_step.2 c).comp (f := fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2))
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    simp only [hoff]
    exact (contDiff_pathJoin (f := fun z : ℝ × ℝ => fun u => (F z.1 u).offset c z.2)
      (g := fun z : ℝ × ℝ => fun u => (G u).offset c z.2) hF hG hδ fun z s hs t ht => by
        rw [hF1 _ s hs, hjoin, show G t = G 0 from
          Exchange.step_eq_zero (show t ≤ 1 / 3 by linarith)]).comp
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_fst) :
        ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.2), p.1.2))
  have hemb : ∀ p, (P p).winding.IsEmbedded := fun p => by
    simp only [P, pathJoin]
    split_ifs
    exacts [isEmbedded_state hW hX _, isEmbedded_state (X := X.back l) hW (fun c => hX _) _]
  let Φ : ℝ → ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun r t =>
    (P (r, t)).winding.link (hemb _)
  have hcurve : ∀ r t (Q : Parallels W n), Q.comp = X.comp → Q.dir = X.dir →
      (P (r, t)).offset = Q.offset → ∀ c θ, Φ r t c θ = Q.winding.curve c θ :=
    fun r t Q hc hd' h c θ => congrFun (congrFun (Parallels.curve_congr
      ((hd _).1.trans hc.symm) ((hd _).2.trans hd'.symm) h) c) θ
  have hlt : ∀ r t, t < δ / 2 → ∀ c θ, Φ r t c θ = L₀ c θ := fun r t ht c θ => by
    rw [hcurve r t (X.step 0).parallels rfl rfl (funext fun d => funext fun τ => by
      rw [hoff, pathJoin_of_le (show t ≤ 1 / 2 by linarith), hF0 r _ (by linarith)]; rfl)]
    exact (apply_of_isSweptBy l hw hf c θ).1.symm
  have hgt : ∀ r t, 1 - δ / 2 < t → ∀ c θ, Φ r t c θ = L₀ c θ := fun r t ht c θ => by
    rw [hcurve r t (X.step 0).parallels rfl rfl (funext fun d => funext fun τ => by
      rw [hoff, pathJoin_of_lt (show 1 / 2 < t by linarith)]
      exact congrFun (congrFun (offset_back_step l (by linarith)) d) τ)]
    exact (apply_of_isSweptBy l hw hf c θ).1.symm
  have hδ2 : 0 < δ / 2 := by linarith
  refine LinkCobordism.isotopicB_of_linkHomotopy Φ
    (fun c => contDiff_parallels_curve P (fun p => (hd p).1) (fun p => (hd p).2) hsmooth c) hδ2
    (fun r t ht => Link.ext fun c θ => by rw [hlt r t ht, hlt 0 0 hδ2])
    (fun r t ht => Link.ext fun c θ => by rw [hgt r t ht, hgt 0 1 (by linarith)])
    (Equiv.refl _) (Equiv.refl _) (hlt 0 0 hδ2) (hgt 0 1 (by linarith)) S _ ?_ ?_
  · intro x t
    refine (hS x t).trans (Iff.trans ?_ Link.mem_carrier.symm)
    have h : (P (0, t)).winding.curve = (X.twistParallels l t).winding.curve := by
      simp only [P, Exchange.twistParallels, pathJoin]
      split_ifs
      exacts [Parallels.curve_congr rfl rfl (Exchange.State.offset_mix_zero _ _), rfl]
    simp only [show ∀ c θ, Φ 0 t c θ = (P (0, t)).winding.curve c θ from fun _ _ => rfl, h]
  · intro x t
    show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ (f.track (Equiv.refl _) _).carrier) ∨
      (1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ B.carrier) ↔ _
    rw [hB, show (x, 2 * t) ∈ (f.track (Equiv.refl _) fun _ _ => rfl).carrier ↔
      x ∈ (f.toFun (2 * t)).carrier from Iff.rfl]
    simp only [Link.mem_carrier, hft]
    show _ ↔ ∃ c θ, (P (1, t)).winding.curve c θ = x
    have h1 : ∀ u, (F 1 u).parallels.winding.curve = (R.state u).parallels.winding.curve :=
      fun u => Parallels.curve_congr rfl rfl (Exchange.State.offset_mix_one _ _)
    simp only [P, pathJoin]
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · rw [if_pos ht.le, h1]
      exact ⟨fun h => h.elim And.right fun h => absurd h.1 (not_le.2 ht), fun h => .inl ⟨ht.le, h⟩⟩
    · subst ht
      have hj : (R.state (2 * (1 / 2))).parallels.winding.curve =
          ((X.back l).step (2 * (1 / 2) - 1)).parallels.winding.curve := by
        norm_num
        rw [hr1 1 (by linarith)]
        exact Parallels.curve_congr rfl rfl hjoin
      rw [if_pos le_rfl, h1, ← hj]
      exact ⟨fun h => h.elim And.right And.right, fun h => .inl ⟨le_rfl, h⟩⟩
    · rw [if_neg (not_le.2 ht)]
      exact ⟨fun h => h.elim (fun h => absurd h.1 (not_le.2 ht)) And.right,
        fun h => .inr ⟨ht.le, h⟩⟩

set_option maxHeartbeats 800000 in
-- the homology of the diagrams is compared through the instances of the coefficients
/-- **The map of a twist**: that of a track of a sweep followed by that of the exchange back. -/
theorem isMovieMap_twist {N : ℕ} {L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {a : SameLink.Drawing L₀} {b : SameLink.Drawing L₁}
    {φ : KhR N ℂ a.diagram →ₗ[ℂ] KhR N ℂ b.diagram}
    {ψ : KhR N ℂ b.diagram →ₗ[ℂ] KhR N ℂ a.diagram} {C : LinkCobordism L₀ L₁}
    {B : LinkCobordism L₁ L₀} (hφ : IsMovieMap N ℂ a.toDrawnLink b.toDrawnLink C φ)
    (hψ : IsMovieMap N ℂ b.toDrawnLink a.toDrawnLink B ψ) {S : LinkCobordism L₀ L₀}
    (hS : S.IsotopicB (C.stack B)) : IsMovieMap N ℂ a.toDrawnLink a.toDrawnLink S (ψ.comp φ) :=
  Ball.isMovieMap_of_isotopicB
    (Ball.isMovieMap_stack (X := a.toDrawnLink) (Y := b.toDrawnLink) (Z := a.toDrawnLink) hφ hψ) hS

/-- Braids whose diagrams are oriented shells over cobordisms with one movie map have one class
map. -/
theorem classMap_eq_of_shells {N : ℕ} {A : Theory.{0} ℂ N} (hA : IsFoamKhRAlgebra A)
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Tube L}
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {δ δ' : Strand k → ℝ → ℂ}
    (h : IsBraidPath (1 : CablePerm k) δ) (h' : IsBraidPath (1 : CablePerm k) δ')
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (a : SameLink.Drawing M)
    (hK : IsVerticalLink (cable T k) M)
    {E E' : Lasagna.Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE : IsBraidDiagram T δ E) (hE' : IsBraidDiagram T δ' E') {S S' : LinkCobordism M M}
    (ho : IsOrientedShellOver E S) (ho' : IsOrientedShellOver E' S')
    {φ : KhR N ℂ a.diagram →ₗ[ℂ] KhR N ℂ a.diagram}
    (hm : IsMovieMap N ℂ a.toDrawnLink a.toDrawnLink S φ)
    (hm' : IsMovieMap N ℂ a.toDrawnLink a.toDrawnLink S' φ) (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk h.toPath) d =
      A.classMap T (Path.Homotopic.Quotient.mk h'.toPath) d := by
  obtain ⟨e, -, -, he⟩ := hA
  refine LinearMap.ext fun v =>
    DirectSum.of_injective (β := fun p => A.space (cable T k) p) d ?_
  rw [← Theory.diagramValue_eq_classMap h rfl hE, ← Theory.diagramValue_eq_classMap h' rfl hE']
  have key : ∀ {p p'} (_ : p = p') (x : A.space (cable T k) p) (x' : A.space (cable T k) p'),
      (e a.toDrawnLink _ hK p x).1 = (e a.toDrawnLink _ hK p' x').1 →
      DirectSum.of (fun p => A.space (cable T k) p) p x =
        DirectSum.of (fun p => A.space (cable T k) p) p' x' := by
    rintro p _ rfl x x' hx
    rw [(e a.toDrawnLink _ hK p).injective (Subtype.ext hx)]
  exact key ((hE.degree_eq h N d).trans (hE'.degree_eq h' N d).symm) _ _
    ((he a.toDrawnLink a.toDrawnLink _ _ hK hK S φ E ho hm d v).trans
      (he a.toDrawnLink a.toDrawnLink _ _ hK hK S' φ E' ho' hm' d v).symm)

/-- **The shell adaptor**: if a sweep and the opposite sweep have one movie map, the twists that
begin with the two exchanges have one class map. -/
theorem classMap_twistPath_eq_of_sweeps {N : ℕ} {A : Theory.{0} ℂ N} (hA : IsFoamKhRAlgebra A)
    (hN : 2 ≤ N) {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Tube L} {ε : ℝ} (hT : W.IsModelTube ε T) {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {b₁ b₂ : Strand k} {hb : Neighbours b₁ b₂} {hε : 0 < ε}
    {hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ}
    (hsmall : ∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1)
    (hclose : ∀ b : Strand k, |ε * Real.arctan b.point.re| < γ / 2 ∧
      |ε * Real.arctan b.point.re| < σ / 2)
    (S : (W.cableExchange hε hpos hb (-1)).Sweep)
    (hw : S.width = (W.cableExchange hε hpos hb (-1)).half) (hS : S.IsFine η σ γ (η / 4))
    (h : ∃ (L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Fintype.card (Strand k)))
        (f g : Link.Isotopy L₀ L₁) (a : SameLink.Drawing L₀) (b : SameLink.Drawing L₁)
        (φ : KhR N ℂ a.diagram →ₗ[ℂ] KhR N ℂ b.diagram),
        IsSweptBy S f ∧ IsSweptBy S.opposite g ∧
        ∀ C : LinkCobordism L₀ L₁, C.IsTrackOf f ∨ C.IsTrackOf g →
          IsMovieMap N ℂ a.toDrawnLink b.toDrawnLink C φ)
    (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk (Winding.isBraidPath_twistPath (W := W)
        (hε := hε) (hpos := hpos) (hb := hb) (l := -1) (l' := -1) hsmall).toPath) d =
      A.classMap T (Path.Homotopic.Quotient.mk (Winding.isBraidPath_twistPath (W := W)
        (hε := hε) (hpos := hpos) (hb := hb) (l := 1) (l' := -1) hsmall).toPath) d := by
  obtain ⟨L₀, L₁, f, g, a, b, φ, hf, hg, hφ⟩ := h
  let X := W.cableExchange hε hpos hb (-1)
  have hW := hS.windows
  have hX : ∀ c, |X.level c| < γ / 2 ∧ |X.level c| < σ / 2 := fun c => hclose _
  have hstart : ∀ c θ, L₀ c θ = (W.cableParallels k hpos).winding.curve c θ := fun c θ => by
    refine (apply_of_isSweptBy (-1) hw hf c θ).1.trans (congrFun (congrFun (Parallels.curve_congr
      (P := (X.step 0).parallels) (Q := W.cableParallels k hpos) rfl rfl
      (funext fun e => funext fun τ => ?_)) c) θ)
    refine ((X.step 0).offset_of_turn_eq_neg_one (fun _ => rfl)
      (fun _ => flatTurn_of_le (by norm_num)) e τ).trans ?_
    rw [level_cableExchange]
    rfl
  obtain ⟨B, hB⟩ := exists_backCobordism hW hX (-1) hw hf
  obtain ⟨ψ, hψ, -⟩ := TwoColours.hasOneMovieMap (k := ℂ) hN b.toDrawnLink a.toDrawnLink B
  -- the two diagrams
  have hb₁ := Winding.isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos) (hb := hb)
    (l := -1) (l' := -1) hsmall
  have hb₂ := Winding.isBraidPath_twistPath (W := W) (hε := hε) (hpos := hpos) (hb := hb)
    (l := 1) (l' := -1) hsmall
  obtain ⟨E₁, hE₁⟩ := hb₁.exists_isBraidDiagram T
  obtain ⟨E₂, hE₂⟩ := hb₂.exists_isBraidDiagram T
  obtain ⟨S₁, hS₁, ho₁⟩ := exists_isOrientedShellOver_twist hT hW hclose hE₁ hstart
  obtain ⟨S₂, hS₂, ho₂⟩ := exists_isOrientedShellOver_twist hT hW hclose hE₂ hstart
  have hopp : W.cableExchange hε hpos hb 1 = X.opposite := rfl
  rw [hopp] at hS₂
  have hm₁ := isMovieMap_twist (hφ _ (Or.inl (f.isTrackOf_track (Equiv.refl _) fun _ _ => rfl)))
    hψ (isotopicB_twist hW hX (-1) S hw f hf B hB S₁ hS₁)
  have hm₂ := isMovieMap_twist (hφ _ (Or.inr (g.isTrackOf_track (Equiv.refl _) fun _ _ => rfl)))
    hψ (isotopicB_twist (X := X.opposite) hW hX (-1) S.opposite hw g hg B hB S₂ hS₂)
  have hK := isVerticalLink_cable hT k hpos hstart
  exact classMap_eq_of_shells hA hb₁ hb₂ a hK hE₁ hE₂ ho₁ ho₂ hm₁ hm₂ d

end FurtherProofs.LasagnaBraid

end
