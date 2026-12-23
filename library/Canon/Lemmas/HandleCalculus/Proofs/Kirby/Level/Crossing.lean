/-
A crossing over a new core is a slide over a dotted circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Circle
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.GraphRun
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.RoundPlane
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Site

/-!
# Crossing a new core

When one tube crosses the core of a new solid torus in a strip, the diagrams read before and
after differ by a detour round a parallel of the dotted circle, so they are related by moves.

## Main results

* `HandleCalculus.areReadRelated_of_crossing`
-/

noncomputable section

open Set Function Real Filter
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)
open Canon.SpatialFramedLink (FitsAt replace)

namespace HandleCalculus

open Cerf Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier} {m : ℕ} {T T' : Fin m → ℝ × ℂ → Y.carrier}

/-- Components of the second part of a sum are none of the first. -/
theorem natAdd_ne_castAdd {n k : ℕ} (l : Fin k) (b : Fin n) : Fin.natAdd n l ≠ Fin.castAdd k b :=
  fun e => by
    have := congrArg Fin.val e
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega

/-- Away from the window a tube changed by a crossing is the old one near its core. -/
theorem eventuallyEq_of_far {T T' : Fin m → ℝ × ℂ → Y.carrier} {i : Fin m}
    (hfar : ∀ x w, ‖w‖ ≤ 1 → (∀ n : ℤ, 4 / 16 ≤ |x - n * (2 * π)|) → T' i (x, w) = T i (x, w))
    {t : ℝ} (ht : 4 < |windowX t|) : T' i =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] T i := by
  have hc : ContinuousAt (fun x : ℝ × ℂ => x.1 / (2 * π)) (2 * π * t, 0) := by fun_prop
  have ht' : ∀ᶠ s in 𝓝 ((2 * π * t) / (2 * π)), 4 < |windowX s| :=
    eventually_lt_abs_windowX (by rwa [mul_div_cancel_left₀ _ two_pi_pos.ne'])
  filter_upwards [hc.eventually ht', (continuous_norm.comp
    continuous_snd).continuousAt.eventually_lt continuousAt_const
      (show ‖(0 : ℂ)‖ < 1 by simp)] with x hx hw
  refine hfar x.1 x.2 hw.le fun k => ?_
  have h2 := round_le (x.1 / (2 * π)) k
  rw [windowX, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32 * π)] at hx
  have e1 : x.1 - k * (2 * π) = 2 * π * (x.1 / (2 * π) - k) := by field_simp
  rw [e1, abs_mul, abs_of_pos two_pi_pos]
  nlinarith [pi_pos]

/-- **A crossing over a new core relates the diagrams** by moves. -/
theorem areReadRelated_of_crossing (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) {r : ℝ} (hr : 0 < r) {i : Fin m}
    {a : Fin F.numComponents} {θ₀ ε : ℝ} {c : ℂ} {j₀ : ℂ → ℂ} (hε : ε ≠ 0) (hε1 : |ε| ≤ 1)
    (hc : c ≠ 0) (hj₀ : j₀ = id ∨ j₀ = starRingEnd ℂ) (hkeep : ∀ l, l ≠ i → T' l = T l)
    (hdis : ∀ l, l ≠ i →
      Disjoint (stripMap (solidTube r σ a) θ₀ ε c j₀ '' stripBox) (tubeSet T l))
    (hin : ∀ x w, ‖w‖ ≤ 1 → T i (x, w) ∈ stripMap (solidTube r σ a) θ₀ ε c j₀ '' stripBox →
      ∃ (X : ℝ) (n : ℤ), |X| < 8 ∧ x = X / 16 + n * (2 * π))
    (hline : ∀ (X : ℝ) (w : ℂ), |X| < 8 → ‖w‖ ≤ 1 →
      T i (X / 16, w) = stripMap (solidTube r σ a) θ₀ ε c j₀ (⟨X, -3 + w.re / 8⟩, w.im / 8) ∧
      T' i (X / 16, w) =
        stripMap (solidTube r σ a) θ₀ ε c j₀ (⟨X, slideGraph X + w.re / 8⟩, w.im / 8))
    (hfar : ∀ x w, ‖w‖ ≤ 1 → (∀ n : ℤ, 4 / 16 ≤ |x - n * (2 * π)|) → T' i (x, w) = T i (x, w)) :
    AreReadRelated g T T' := by
  classical
  intro hT hT'
  have hτY := isTubes_solidTube g hr
  obtain ⟨hR, hR'⟩ := isGraphRun_of_crossing hτY hc hε hε1 hj₀ hT.cores.periodic hT'.cores.periodic
    hkeep hdis hin hline hfar
  obtain ⟨e, u₀, ρ, he, hρ, hρ0, hcirc⟩ := exists_circle_coordinates g hr a θ₀ ε hc hj₀
  set S : Model → Y.carrier := stripModel (solidTube r σ a) θ₀ ε c j₀
  set q₀ : Model → E3 := spaceLift F ψ ∘ S
  set O : Set Model := stripCube ∩ {p | p.1 ≠ 0}
  have hS : ContMDiff 𝓘(ℝ, Model) (𝓡 3) ∞ S := contMDiff_stripModel hτY hc hε hj₀ a
  have hO : IsOpen O := isOpen_stripCube.inter (isOpen_ne_fun continuous_fst continuous_const)
  have hSm : ∀ p ∈ O, S p ∈ exteriorImage F ψ := fun p hp => by
    show stripMap (solidTube r σ a) θ₀ ε c j₀ (planeModel p) ∈ _
    rw [planeModel_apply, stripMap, solidTube_apply]
    refine solid_mem_exteriorImage g _ _ (smul_ne_zero ?_ (mul_ne_zero hc fun h0 => hp.2 ?_))
    · rw [zero_add]
      exact (mul_pos hr (squeezeFactor_pos _)).ne'
    · have hz : (⟨p.1.1, p.1.2⟩ : ℂ) = 0 := by
        rcases hj₀ with rfl | rfl
        exacts [h0, (map_eq_zero (starRingEnd ℂ)).1 h0]
      exact Prod.ext (congrArg Complex.re hz :) (congrArg Complex.im hz :)
  have hq : ContDiffOn ℝ ∞ q₀ O := fun p hp =>
    (contDiffAt_spaceLift_comp g (hS p) (hSm p hp)).contDiffWithinAt
  have hqi : InjOn q₀ O := fun p hp q hq' e' =>
    injOn_stripModel (θ₀ := θ₀) hτY hc hε hε1 hj₀ a hp.1 hq'.1
      ((spaceLift_mem (hSm p hp)).2.symm.trans
        ((congrArg (fun x => ψ (toSphereThree x)) e').trans (spaceLift_mem (hSm q hq')).2))
  have hqd : ∀ p ∈ O, Injective (fderiv ℝ q₀ p) := fun p hp => by
    have hev : (ψ ∘ toSphereThree) ∘ q₀ =ᶠ[𝓝 p] S := by
      filter_upwards [hO.mem_nhds hp] with x hx
      exact (spaceLift_mem (hSm x hx)).2
    have hd : MDifferentiableAt 𝓘(ℝ, Model) (𝓡 3) q₀ p :=
      ((hq.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).mdifferentiableAt
    have h1 := mfderiv_comp p ((isLocalDiffeomorphAt_gluing g
      (spaceLift_mem (hSm p hp)).1).mdifferentiableAt (by simp)) hd
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv (f := q₀)] at h1
    intro x y e'
    refine injective_mfderiv_stripModel (θ₀ := θ₀) hτY hc hε hj₀ a p ?_
    rw [h1]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) _) e'
  -- the circles
  have hsq : ∀ s t : ℝ, (s * cos (2 * π * t)) ^ 2 + (s * sin (2 * π * t)) ^ 2 = s ^ 2 := fun s t => by
    linear_combination s ^ 2 * sin_sq_add_cos_sq (2 * π * t)
  have hcO : ∀ s t : ℝ, 0 < s → s < 8 →
      (((s * cos (2 * π * t), s * sin (2 * π * t)), 0) : Model) ∈ O := fun s t hs hs8 => by
    refine ⟨⟨?_, ?_, by simp⟩, fun h0 => ?_⟩
    · rw [abs_mul, abs_of_pos hs]
      nlinarith [abs_cos_le_one (2 * π * t)]
    · rw [abs_mul, abs_of_pos hs]
      nlinarith [abs_sin_le_one (2 * π * t)]
    · have := hsq s t
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2] at this
      nlinarith
  have hqc : ∀ s t : ℝ, 0 < s →
      q₀ ((s * cos (2 * π * t), s * sin (2 * π * t)), 0) = τ a (u₀ + e * t, ρ s) := fun s t hs => by
    obtain ⟨h1, h2⟩ := hcirc s hs t
    show spaceLift F ψ (S _) = _
    rw [← h2]
    exact spaceLift_apply g h1
  set z : ℂ := (1 / 8 : ℝ) • deriv ρ 1
  have hfield : ∀ t, fderiv ℝ q₀ ((cos (2 * π * t), sin (2 * π * t)), 0)
      ((cos (2 * π * t) / 8, sin (2 * π * t) / 8), 0) = parallelField (τ a) e u₀ (ρ 1) z t := fun t => by
    set C := cos (2 * π * t)
    set D := sin (2 * π * t)
    have hP : HasDerivAt (fun s : ℝ => (((s * C, s * D), 0) : Model)) ((C, D), 0) 1 := by
      simpa using (((hasDerivAt_id' (1 : ℝ)).mul_const C).prodMk
        ((hasDerivAt_id' (1 : ℝ)).mul_const D)).prodMk (hasDerivAt_const (1 : ℝ) (0 : ℝ))
    have h1 := ((hq.contDiffAt (hO.mem_nhds (hcO 1 t one_pos (by norm_num)))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hP
    have h2 := ((g.tubes.smooth a).differentiable (by simp) (u₀ + e * t, ρ 1)).hasFDerivAt.comp_hasDerivAt
      (1 : ℝ) ((hasDerivAt_const (1 : ℝ) (u₀ + e * t)).prodMk
        (hρ.differentiable (by simp) 1).hasDerivAt)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.2 (one_pos : (0 : ℝ) < 1))] with s hs
      exact hqc s t hs))
    simp only [one_mul] at h3
    show _ = fderiv ℝ (τ a) (u₀ + e * t, ρ 1) ((0 : ℝ), z)
    rw [show ((C / 8, D / 8), (0 : ℝ)) = (1 / 8 : ℝ) • (((C, D), 0) : Model) by
      simp [div_eq_inv_mul], map_smul, h3, ← map_smul]
    simp [z]
  have hz : z ≠ 0 := fun h0 => by
    have h1 := hfield 0
    simp only [parallelField, h0] at h1
    have h2 := hqd _ (by simpa using hcO 1 0 one_pos (by norm_num))
      (h1.trans ((map_zero _).trans (map_zero _).symm))
    simp at h2
  have hfree : ∀ (V : Fin m → ℝ × ℂ → Y.carrier) (hV : IsReadable F ψ V) (f : ℝ → ℝ),
      Profile f → IsGraphRun V i f S → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t l x,
        τ a (s * u₀ + e * t, ρ s) ≠ (readLink g hV).curve l x := by
    intro V hV f hf hVR s hs t l x e'
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, hρ0, g.tubes.core] at e'
      exact isApart_readLink g hV a l _ x e'
    · have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
      rw [show s * u₀ + e * t = u₀ + e * (t + e * (s - 1) * u₀) by
        linear_combination -((s - 1) * u₀) * ee, ← hqc s _ h0] at e'
      have h1 := congrArg (fun y => ψ (toSphereThree y)) e'
      simp only [q₀, comp_apply, (spaceLift_mem (hSm _ (hcO s _ h0 (hs.2.trans_lt (by norm_num))))).2] at h1
      rw [show ψ (toSphereThree ((readLink g hV).curve l x)) = V l (2 * π * x, 0) from
        (spaceLift_mem (hV.mem l _)).2] at h1
      obtain ⟨-, X, n, -, -, hp⟩ := hVR.meet l _ _ (hcO s _ h0 (hs.2.trans_lt (by norm_num))).1 h1.symm
      simp only [Prod.mk.injEq, and_true] at hp
      have h2 := hsq s (t + e * (s - 1) * u₀)
      rw [hp.1, hp.2] at h2
      nlinarith [hf.one_lt X, hs.2]
  obtain ⟨hfitT, relT⟩ := exists_areMoveRelated_parallel g hτ hT a he u₀ hρ hρ0 hz
    (hfree T hT _ profile_line hR)
  obtain ⟨hfitT', relT'⟩ := exists_areMoveRelated_parallel g hτ hT' a he u₀ hρ hρ0 hz
    (hfree T' hT' _ profile_slideGraph hR')
  -- the parallels in the two links
  have hright : ∀ (V : Fin m → ℝ × ℂ → Y.carrier) (hV : IsReadable F ψ V)
      (hfit : FitsAt (readPair g hV) (Fin.castAdd m a) (parallelCurve (τ a) e u₀ (ρ 1))
        (parallelField (τ a) e u₀ (ρ 1) z)) (l : Fin m) (x : ℝ),
      (replace hfit).curve (Fin.natAdd F.numComponents l) x = (readLink g hV).curve l x ∧
      (replace hfit).framing (Fin.natAdd F.numComponents l) x = (readLink g hV).framing l x :=
    fun V hV hfit l x => by
      have hl : (Fin.natAdd F.numComponents l : Fin (F.numComponents + m)) ≠ Fin.castAdd m a :=
        fun e' => natAdd_ne_castAdd l a e'
      exact ⟨(congrFun (SpatialFramedLink.replace_curve_of_ne hfit hl) x).trans
        (congrFun (SpatialFramedLink.join_curve_right (isApart_readLink g hV) l) x),
        (congrFun (SpatialFramedLink.replace_framing_of_ne hfit hl) x).trans
          (congrFun (SpatialFramedLink.join_framing_right (isApart_readLink g hV) l) x)⟩
  have hleft : ∀ (V : Fin m → ℝ × ℂ → Y.carrier) (hV : IsReadable F ψ V)
      (hfit : FitsAt (readPair g hV) (Fin.castAdd m a) (parallelCurve (τ a) e u₀ (ρ 1))
        (parallelField (τ a) e u₀ (ρ 1) z)) (b : Fin F.numComponents), b ≠ a →
      (replace hfit).curve (Fin.castAdd m b) = F.curve b ∧
      (replace hfit).framing (Fin.castAdd m b) = F.framing b := fun V hV hfit b hb => by
    have hl : (Fin.castAdd m b : Fin (F.numComponents + m)) ≠ Fin.castAdd m a := fun e' =>
      hb (Fin.castAdd_injective _ _ e')
    exact ⟨(SpatialFramedLink.replace_curve_of_ne hfit hl).trans
      (SpatialFramedLink.join_curve_left (isApart_readLink g hV) b),
      (SpatialFramedLink.replace_framing_of_ne hfit hl).trans
        (SpatialFramedLink.join_framing_left (isApart_readLink g hV) b)⟩
  have hplate : ∀ P ∈ plate (1 / 2), ((P, 0) : Model) ∈ O := fun P hP =>
    ⟨⟨hP.2.1.trans_lt (by norm_num), hP.2.2.trans_lt (by norm_num), by simp⟩,
      fun h0 => by simp only at h0; have := hP.1; rw [h0] at this; norm_num at this⟩
  have hi : (Fin.natAdd F.numComponents i : Fin (F.numComponents + m)) ∉
      pairDots (isApart_readLink g hT) := fun h => by
    have h' : F.numComponents + i.val < F.numComponents := h
    omega
  refine (relT.trans (areMoveRelated_of_coordinates (U := replace hfitT) (U' := replace hfitT')
    (i := Fin.natAdd F.numComponents i) (j := Fin.castAdd m a) (natAdd_ne_castAdd i a) hO hq hqi
    hqd (show (0 : ℝ) < 1 / 2 by norm_num) hplate (fun t ht _ => ?_) (fun t => ?_) ?_
    (Equiv.refl _) (fun l hl => ?_) (fun t ht => ?_) (fun t ht => ?_) hi fun _ => Iff.rfl)).trans
      relT'.symm
  · exact ⟨(hright T hT hfitT i t).1.trans (hR.readLink_window g hT profile_line hS ht).1,
      (hright T hT hfitT i t).2.trans (hR.readLink_window g hT profile_line hS ht).2⟩
  · refine ⟨(congrFun (SpatialFramedLink.replace_curve_self hfitT) t).trans ?_,
      (congrFun (SpatialFramedLink.replace_framing_self hfitT) t).trans (hfield t).symm⟩
    simpa [parallelCurve] using (hqc 1 t one_pos).symm
  · intro P hP l x e'
    change Fin (F.numComponents + m) at l
    induction l using Fin.addCases with
    | left b =>
      refine Or.inl (congrArg (Fin.castAdd m) ?_)
      by_contra hb
      refine (spaceLift_mem (hSm _ (hplate P hP))).1 (mem_iUnion.2 ⟨b, x, ?_⟩)
      exact (congrFun (hleft T hT hfitT b hb).1 x).symm.trans e'
    | right l =>
      have h1 := congrArg (fun y => ψ (toSphereThree y)) ((hright T hT hfitT l x).1.symm.trans e')
      simp only [q₀, comp_apply, (spaceLift_mem (hSm _ (hplate P hP))).2] at h1
      obtain ⟨hl, X, n, hX, hx, hp⟩ :=
        hR.meet l (2 * π * x) _ (hplate P hP).1 ((spaceLift_mem (hT.mem l _)).2.symm.trans h1)
      refine Or.inr ⟨congrArg (Fin.natAdd F.numComponents) hl, ?_⟩
      have hx' : x = X / (32 * π) + n := by
        field_simp at hx ⊢
        linarith
      rw [hx', windowX_eq hX n, show X = P.1 from (congrArg (fun p : Model => p.1.1) hp).symm]
      exact hP.2.1
  · change Fin (F.numComponents + m) at l
    induction l using Fin.addCases with
    | left b =>
      by_cases hb : b = a
      · subst hb
        exact ⟨(SpatialFramedLink.replace_curve_self hfitT').trans
          (SpatialFramedLink.replace_curve_self hfitT).symm,
          (SpatialFramedLink.replace_framing_self hfitT').trans
            (SpatialFramedLink.replace_framing_self hfitT).symm⟩
      · exact ⟨(hleft T' hT' hfitT' b hb).1.trans (hleft T hT hfitT b hb).1.symm,
          (hleft T' hT' hfitT' b hb).2.trans (hleft T hT hfitT b hb).2.symm⟩
    | right l =>
      have hl' : l ≠ i := fun e' => hl (congrArg (Fin.natAdd F.numComponents) e')
      refine ⟨funext fun x => ((hright T' hT' hfitT' l x).1.trans ?_).trans
        (hright T hT hfitT l x).1.symm, funext fun x => ((hright T' hT' hfitT' l x).2.trans ?_).trans
          (hright T hT hfitT l x).2.symm⟩
      · show spaceLift F ψ (T' l _) = spaceLift F ψ (T l _)
        rw [hkeep l hl']
      · show fderiv ℝ (spaceLift F ψ ∘ T' l) _ _ = fderiv ℝ (spaceLift F ψ ∘ T l) _ _
        rw [hkeep l hl']
  · exact ⟨(hright T' hT' hfitT' i t).1.trans
      (hR'.readLink_window g hT' profile_slideGraph hS (by linarith)).1,
      (hright T' hT' hfitT' i t).2.trans
        (hR'.readLink_window g hT' profile_slideGraph hS (by linarith)).2⟩
  · have hev := eventuallyEq_of_far hfar (show (4 : ℝ) < |windowX t| by linarith)
    exact ⟨((hright T' hT' hfitT' i t).1.trans (congrArg (spaceLift F ψ) hev.self_of_nhds)).trans
      (hright T hT hfitT i t).1.symm, ((hright T' hT' hfitT' i t).2.trans
        (DFunLike.congr_fun (hev.fun_comp (spaceLift F ψ)).fderiv_eq _)).trans
          (hright T hT hfitT i t).2.symm⟩

end HandleCalculus

end
