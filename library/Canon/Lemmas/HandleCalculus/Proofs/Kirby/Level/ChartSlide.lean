/-
Sliding a tube keeps the diagram read up to moves.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.MapFamily
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.SlideChart
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.SqueezeFamily

/-!
# A slide keeps the diagram read up to moves

With the surgery map fixed, the slid tubes are moved by an isotopy which fixes the old cores until
the plane of the slide less a disc lies over space less the link.  There the diagrams read differ
by a band slide.

## Main results

* `HandleCalculus.IsChartSlide.areReadRelated`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

open Cerf Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier} {m : ℕ}
  {T T' : Fin m → ℝ × ℂ → Y.carrier} {i j : Fin m} {Ψ : Model → Y.carrier}

/-- An isotopy fixed near the old cores makes the plane of the slide lie over space less the
link. -/
theorem IsChartSlide.exists_cleared (h : IsChartSlide T T' i j Ψ)
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) (hT : IsTubes T)
    (hr : IsReadable F ψ T) :
    ∃ (G : ℝ → Y.carrier → Y.carrier) (η : ℝ), 0 < η ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × Y.carrier => G q.1 q.2) ∧
      (∀ u, Injective (G u) ∧ ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) (G u) y)) ∧
      (∀ y, G 0 y = y) ∧ (∀ l x, G 1 =ᶠ[𝓝 (T l (x, 0))] id) ∧
      ∀ P ∈ plate η, ((P, 0) : Model) ∈ slideRegion ∧ G 1 (Ψ (P, 0)) ∈ exteriorImage F ψ := by
  set B : Set Y.carrier := ⋃ l, range fun t : ℝ => T l (t, 0)
  have hB : IsCompact B := isCompact_coreSet hT.isCores
  have hBext : B ⊆ exteriorImage F ψ := fun y hy => by
    obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hy
    exact hr.mem l t
  have hseg : ∀ y ∈ Icc (-5 : ℝ) (-1), (((0, y), 0) : Model) ∈ slideRegion := fun y hy =>
    ⟨by nlinarith [hy.2], by norm_num, abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by norm_num⟩
  obtain ⟨f, hf, ⟨W, hW, hBW, hfW⟩, hfseg⟩ := exists_clear_segment g
    (γ := fun y : ℝ => Ψ ((0, y), 0)) (fun y hy => ((h.localDiffeomorph _ (hseg y hy)).contMDiffAt.comp
      y (ContDiff.contMDiff (f := fun t : ℝ => (((0, t), 0) : Model)) (by fun_prop) y))
        |>.contMDiffWithinAt) hB hBext
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hf
  set Ψ₁ : Model → Y.carrier := fun p => f (Ψ p)
  have hΨ₁ : ∀ p ∈ slideRegion, IsLocalDiffeomorphAt 𝓘(ℝ, Model) (𝓡 3) ∞ Ψ₁ p := fun p hp => by
    have := (h.localDiffeomorph p hp).comp (K := 𝓡 3) (P := Y.carrier) ((Φ 1).isLocalDiffeomorph (Ψ p))
    rwa [hΦ1] at this
  have hfi : Injective f := hΦ1 ▸ (Φ 1).injective
  have hΨ₁i : InjOn Ψ₁ slideRegion := fun p hp q hq e => h.injOn hp hq (hfi e)
  set O : Set Model := slideRegion ∩ Ψ₁ ⁻¹' exteriorImage F ψ
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
    (fun p hp => (hΨ₁ p hp).contMDiffAt.continuousAt.continuousWithinAt) isOpen_slideRegion
    (isOpen_exteriorImage g)
  have hcore : ∀ l x p, T l (x, 0) = Ψ p → Ψ₁ p ∈ exteriorImage F ψ := fun l x p e => by
    show f (Ψ p) ∈ _
    rw [← e, hfW _ (hBW (mem_iUnion.2 ⟨l, x, rfl⟩))]
    exact hr.mem l x
  have hgraph : squeezeGraph ⊆ O := fun p ⟨hz, hp⟩ => by
    rcases hp with hp | ⟨hp, hp'⟩ | ⟨hp, hp'⟩
    · obtain ⟨z, hz'⟩ : ∃ z : Circle, (z : ℂ) = ⟨p.1.1, p.1.2⟩ :=
        ⟨⟨_, mem_sphere_zero_iff_norm.2 (by
          rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, hp, sqrt_one])⟩, rfl⟩
      obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
      rw [Circle.coe_exp] at hz'
      have he : p = ((cos θ, sin θ), 0) := Prod.ext (Prod.ext
        (by simpa [Complex.exp_ofReal_mul_I_re] using (congrArg Complex.re hz').symm)
        (by simpa [Complex.exp_ofReal_mul_I_im] using (congrArg Complex.im hz').symm)) hz
      refine ⟨he ▸ circlePoint_mem_slideRegion θ, hcore j θ p ?_⟩
      rw [h.circle θ 0 (by simp), planeModel_symm_planarTube_zero, he]
    · have he : p = ((p.1.1, -3), 0) := Prod.ext (Prod.ext rfl hp) hz
      have hX : |p.1.1| < 8 := by linarith
      refine ⟨he ▸ graphPoint_mem_slideRegion profile_line hX, hcore i (p.1.1 / 16) p ?_⟩
      rw [(h.line _ 0 hX (by simp)).1]
      conv_rhs => rw [he]
      simp
    · have he : p = ((0, p.1.2), 0) := Prod.ext (Prod.ext hp rfl) hz
      rw [he]
      exact ⟨hseg _ hp', hfseg _ hp'⟩
  obtain ⟨E, η, hη, hη4, hE, hE0, hEe, hEout, hEfix, hEO⟩ := exists_squeeze_family hO hgraph
  obtain ⟨φ, hφ, hφe, hφΨ, hφK⟩ := exists_transplant_family isOpen_slideRegion hΨ₁ hΨ₁i
    isCompact_squeezeRegion squeezeRegion_subset hE (fun u => (hEe u).1) (fun u => (hEe u).2) hEout
  refine ⟨fun u y => φ u (Φ u y), η, hη, hφ.comp (contMDiff_fst.prodMk hΦ), fun u => ⟨fun y y' e =>
    (Φ u).injective ((hφe u).1 e), fun y => ?_⟩, fun y => ?_, fun l x => ?_, fun P hP => ?_⟩
  · have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (φ u) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
    show Bijective (mfderiv (𝓡 3) (𝓡 3) (φ u ∘ Φ u) y)
    rw [mfderiv_comp y (hs.mdifferentiableAt (by simp)) ((Φ u).contMDiff.mdifferentiableAt (by simp))]
    exact ((hφe u).2 _).comp ((Φ u).mfderivToContinuousLinearEquiv (by simp) y).bijective
  · show φ 0 (Φ 0 y) = y
    rw [hΦ0]
    by_cases hy : y ∈ Ψ₁ '' squeezeRegion
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hφΨ 0 p (squeezeRegion_subset hp), hE0]
    · exact hφK 0 y hy
  · set b := T l (x, 0)
    have hbW : b ∈ W := hBW (mem_iUnion.2 ⟨l, x, rfl⟩)
    have hfb : ∀ᶠ y in 𝓝 b, f y = y := eventually_of_mem (hW.mem_nhds hbW) hfW
    have hφb : ∀ᶠ y in 𝓝 b, φ 1 y = y := by
      by_cases hb : b ∈ Ψ₁ '' squeezeRegion
      · obtain ⟨p, hp, hpb⟩ := hb
        have hp' := squeezeRegion_subset hp
        have hTp : T l (x, 0) = Ψ p := hfi ((hfW b hbW).trans hpb.symm)
        have hnear : ∀ᶠ q in 𝓝 p, E 1 q = q := by
          rcases h.core_of_mem hT hp' hTp with ⟨-, rfl⟩ | ⟨-, X, n, -, -, rfl⟩
          · filter_upwards [(isOpen_lt (f := fun q : Model => q.1.1 ^ 2 + q.1.2 ^ 2)
              (g := fun _ => 1 + η) (by fun_prop) continuous_const).mem_nhds
                (show cos x ^ 2 + sin x ^ 2 < 1 + η by rw [cos_sq_add_sin_sq]; linarith)] with q hq
            exact hEfix 1 q (Or.inr (le_of_lt hq))
          · filter_upwards [(isOpen_lt (f := fun q : Model => |q.1.2 + 3|) (g := fun _ => η)
              (by fun_prop) continuous_const).mem_nhds
                (show |(-3 : ℝ) + 3| < η by simpa using hη)] with q hq
            exact hEfix 1 q (Or.inl (le_of_lt hq))
        rw [← hpb]
        filter_upwards [(Manifold.isOpen_image_of_isLocalDiffeomorphAt
          (isOpen_interior.inter isOpen_slideRegion) fun q hq => hΨ₁ q hq.2).mem_nhds
          (mem_image_of_mem Ψ₁ ⟨mem_interior_iff_mem_nhds.2 hnear, hp'⟩)] with y hy
        obtain ⟨q, ⟨hq, hqR⟩, rfl⟩ := hy
        rw [hφΨ 1 q hqR, show E 1 q = q from (interior_subset hq : q ∈ {x | E 1 x = x})]
      · filter_upwards [((isCompact_squeezeRegion.image_of_continuousOn fun p hp =>
          (hΨ₁ p (squeezeRegion_subset hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
            |>.isOpen_compl).mem_nhds hb] with y hy
        exact hφK 1 y hy
    filter_upwards [hfb, hφb] with y hy hy'
    show φ 1 (Φ 1 y) = y
    rw [hΦ1, hy, hy']
  · have hR : ((P, 0) : Model) ∈ slideRegion :=
      ⟨by show 1 / 4 < P.1 ^ 2 + P.2 ^ 2; linarith [hP.1], hP.2.1.trans_lt (by norm_num),
        hP.2.2.trans_lt (by norm_num), by norm_num⟩
    refine ⟨hR, ?_⟩
    show φ 1 (Φ 1 (Ψ (P, 0))) ∈ _
    rw [hΦ1]
    show φ 1 (Ψ₁ (P, 0)) ∈ _
    rw [hφΨ 1 _ hR]
    exact (hEO P hP).2

/-- **A slide keeps the diagram read up to moves.** -/
theorem IsChartSlide.areReadRelated (h : IsChartSlide T T' i j Ψ)
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (hT : IsTubes T) (hT' : IsTubes T') :
    AreReadRelated g T T' := by
  classical
  intro hr hr'
  obtain ⟨G, η, hη, hGs, hGe, hG0, hGfix, hplate⟩ := h.exists_cleared g hT hr
  have hG1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (G 1) := hGs.comp (contMDiff_const.prodMk contMDiff_id)
  set T'' : Fin m → ℝ × ℂ → Y.carrier := fun l => G 1 ∘ T' l
  have hT'' : IsTubes T'' := isTubes_map hT' hG1 (hGe 1).1 (hGe 1).2
  -- where nothing was slid the new tubes are the old ones near their cores
  have hfarev : ∀ t, 4 < |windowX t| → T'' i =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] T i := fun t ht => by
    filter_upwards [eventuallyEq_of_far h.far ht,
      (hT.contMDiff i).continuous.continuousAt.eventually (hGfix i (2 * π * t))] with x hx hx'
    show G 1 (T' i x) = _
    rw [hx]
    exact hx'
  have hkeepev : ∀ l, l ≠ i → ∀ t, T'' l =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] T l := fun l hl t => by
    filter_upwards [(hT.contMDiff l).continuous.continuousAt.eventually (hGfix l (2 * π * t))]
      with x hx
    show G 1 (T' l x) = _
    rw [h.keep l hl]
    exact hx
  set Ψ₂ : Model → Y.carrier := fun p => G 1 (Ψ p)
  have hΨ₂ : ∀ p ∈ slideRegion, ContMDiffAt 𝓘(ℝ, Model) (𝓡 3) ∞ Ψ₂ p := fun p hp =>
    hG1.contMDiffAt.comp p (h.localDiffeomorph p hp).contMDiffAt
  have hgr : ∀ X, |X| < 5 → ((X, slideGraph X) : ℝ × ℝ) ∈ plate η := fun X hX =>
    ⟨by show 1 - η ≤ X ^ 2 + slideGraph X ^ 2; linarith [profile_slideGraph.one_lt X], hX.le,
      (profile_slideGraph.abs_lt X).le⟩
  have hr'' : IsReadable F ψ T'' := ⟨hT''.isCores, fun l x => by
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * π * t :=
      ⟨x / (2 * π), (mul_div_cancel₀ x two_pi_pos.ne').symm⟩
    rcases eq_or_ne l i with rfl | hl
    swap
    · rw [(hkeepev l hl t).self_of_nhds]
      exact hr.mem l _
    rcases lt_or_ge 4 |windowX t| with ht | ht
    · rw [(hfarev t ht).self_of_nhds]
      exact hr.mem _ _
    obtain ⟨P, -, hP0, hev, -⟩ := exists_graph_piece Ψ (hT'.periodic _) profile_slideGraph
      (fun X w hX hw => (h.line X w hX hw).2) (show |windowX t| < 8 by linarith)
    show G 1 (T' _ _) ∈ _
    rw [hev.self_of_nhds, comp_apply, hP0]
    exact (hplate _ (hgr _ (by linarith))).2⟩
  -- the isotopy from the slid tubes
  have hiso : AreReadRelated g T' T'' := by
    have := areReadRelated_of_isotopy g hτ (H := fun u l => G u ∘ T' l)
      (fun l => hGs.comp (contMDiff_fst.prodMk ((hT'.contMDiff l).comp contMDiff_snd)))
      fun u => isTubes_map hT' (hGs.comp (contMDiff_const.prodMk contMDiff_id)) (hGe u).1 (hGe u).2
    have e0 : (fun l => G 0 ∘ T' l) = T' := by
      funext l q
      exact hG0 _
    simp only [e0] at this
    exact this
  -- the coordinates
  set O : Set Model := slideRegion ∩ Ψ₂ ⁻¹' exteriorImage F ψ
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
    (fun p hp => (hΨ₂ p hp).continuousAt.continuousWithinAt) isOpen_slideRegion
    (isOpen_exteriorImage g)
  set q₀ : Model → E3 := spaceLift F ψ ∘ Ψ₂
  have hq : ContDiffOn ℝ ∞ q₀ O := fun p hp =>
    (contDiffAt_spaceLift_comp g (hΨ₂ p hp.1) hp.2).contDiffWithinAt
  have hqi : InjOn q₀ O := fun p hp q hq' e => h.injOn hp.1 hq'.1 ((hGe 1).1
    ((spaceLift_mem hp.2).2.symm.trans
      ((congrArg (fun x => ψ (toSphereThree x)) e).trans (spaceLift_mem hq'.2).2)))
  have hqd : ∀ p ∈ O, Injective (fderiv ℝ q₀ p) := fun p hp => by
    have hev : (ψ ∘ toSphereThree) ∘ q₀ =ᶠ[𝓝 p] Ψ₂ := by
      filter_upwards [hO.mem_nhds hp] with x hx
      exact (spaceLift_mem hx.2).2
    have hd : MDifferentiableAt 𝓘(ℝ, Model) (𝓡 3) q₀ p :=
      ((hq.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).mdifferentiableAt
    have h1 := mfderiv_comp p ((isLocalDiffeomorphAt_gluing g
      (spaceLift_mem hp.2).1).mdifferentiableAt (by simp)) hd
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv (f := q₀)] at h1
    have hl := h.localDiffeomorph p hp.1
    have h2 : mfderiv 𝓘(ℝ, Model) (𝓡 3) Ψ₂ p =
        (mfderiv (𝓡 3) (𝓡 3) (G 1) (Ψ p)).comp (mfderiv 𝓘(ℝ, Model) (𝓡 3) Ψ p) :=
      mfderiv_comp p (hG1.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))
    have hinj : Injective (mfderiv 𝓘(ℝ, Model) (𝓡 3) Ψ₂ p) := by
      rw [h2]
      exact ((hGe 1).2 _).1.comp (hl.mfderivToContinuousLinearEquiv (by simp)).injective
    intro x y e
    refine hinj ?_
    rw [h1]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) _) e
  have hplateO : ∀ P ∈ plate η, ((P, 0) : Model) ∈ O := fun P hP => hplate P hP
  -- the pieces of the links read
  have hfixev : ∀ l t (P : ℝ × ℂ → Model), T l =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] Ψ ∘ P →
      T l =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] Ψ₂ ∘ P := fun l t P hev => by
    filter_upwards [hev, (hT.contMDiff l).continuous.continuousAt.eventually (hGfix l (2 * π * t))]
      with x hx hx'
    show T l x = G 1 (Ψ (P x))
    rw [← show T l x = Ψ (P x) from hx]
    exact hx'.symm
  have hR : ∀ (V : Fin m → ℝ × ℂ → Y.carrier) (hV : IsReadable F ψ V) (l : Fin m) (x : ℝ),
      (readPair g hV).curve (Fin.natAdd F.numComponents l) x = (readLink g hV).curve l x ∧
      (readPair g hV).framing (Fin.natAdd F.numComponents l) x = (readLink g hV).framing l x :=
    fun V hV l x => ⟨congrFun (SpatialFramedLink.join_curve_right (isApart_readLink g hV) l) x,
      congrFun (SpatialFramedLink.join_framing_right (isApart_readLink g hV) l) x⟩
  have hL : ∀ (V : Fin m → ℝ × ℂ → Y.carrier) (hV : IsReadable F ψ V) (b : Fin F.numComponents),
      (readPair g hV).curve (Fin.castAdd m b) = F.curve b ∧
      (readPair g hV).framing (Fin.castAdd m b) = F.framing b := fun V hV b =>
    ⟨SpatialFramedLink.join_curve_left (isApart_readLink g hV) b,
      SpatialFramedLink.join_framing_left (isApart_readLink g hV) b⟩
  have hi : (Fin.natAdd F.numComponents i : Fin (F.numComponents + m)) ∉
      pairDots (isApart_readLink g hr) := fun hm => by
    have h' : F.numComponents + i.val < F.numComponents := hm
    omega
  have hij : (Fin.natAdd F.numComponents i : Fin (F.numComponents + m)) ≠
      Fin.natAdd F.numComponents j := fun e => h.ne (Fin.natAdd_injective _ _ e)
  refine (areMoveRelated_of_coordinates (U := readPair g hr) (U' := readPair g hr'')
    (i := Fin.natAdd F.numComponents i) (j := Fin.natAdd F.numComponents j) hij hO hq hqi hqd hη
    hplateO (fun t ht hp => ?_) (fun t => ?_) ?_ (Equiv.refl _) (fun l hl => ?_) (fun t ht => ?_)
    (fun t ht => ?_) hi fun _ => Iff.rfl).trans (hiso hr' hr'').symm
  · obtain ⟨P, hPd, hP0, hev, hv⟩ := exists_graph_piece Ψ (hT.periodic i) profile_line
      (fun X w hX hw => (h.line X w hX hw).1) ht
    have := readLink_of_piece g hr hPd (hP0 ▸ hΨ₂ _ hp.1) (hfixev i t P hev) hv
    rw [hP0] at this
    exact ⟨(hR T hr i t).1.trans this.1, (hR T hr i t).2.trans this.2⟩
  · obtain ⟨P, hPd, hP0, hev, hv⟩ := exists_circle_piece Ψ h.circle t
    have := readLink_of_piece g hr hPd (hP0 ▸ hΨ₂ _ (circlePoint_mem_slideRegion _))
      (hfixev j t P hev) hv
    rw [hP0] at this
    exact ⟨(hR T hr j t).1.trans this.1, (hR T hr j t).2.trans this.2⟩
  · intro P hP l t e
    change Fin (F.numComponents + m) at l
    induction l using Fin.addCases with
    | left b =>
      have hmem : q₀ (P, 0) ∈ F.toLink.image :=
        mem_iUnion.2 ⟨b, t, (congrFun (hL T hr b).1 t).symm.trans e⟩
      exact absurd hmem (spaceLift_mem (hplateO P hP).2).1
    | right l =>
      have h1 := congrArg (fun y => ψ (toSphereThree y)) ((hR T hr l t).1.symm.trans e)
      simp only [q₀, comp_apply, (spaceLift_mem (hplateO P hP).2).2] at h1
      have h2 : T l (2 * π * t, 0) = G 1 (Ψ (P, 0)) :=
        (spaceLift_mem (hr.mem l _)).2.symm.trans h1
      have h3 : T l (2 * π * t, 0) = Ψ (P, 0) := (hGe 1).1
        ((hGfix l (2 * π * t)).self_of_nhds.trans h2)
      rcases h.core_of_mem hT (hplate P hP).1 h3 with ⟨hl, -⟩ | ⟨hl, X, n, hX, hx, hp⟩
      · exact Or.inl (congrArg (Fin.natAdd F.numComponents) hl)
      · refine Or.inr ⟨congrArg (Fin.natAdd F.numComponents) hl, ?_⟩
        have hx' : t = X / (32 * π) + n := by
          field_simp at hx ⊢
          linarith
        rw [hx', windowX_eq hX n, show X = P.1 from (congrArg (fun p : Model => p.1.1) hp).symm]
        exact hP.2.1
  · change Fin (F.numComponents + m) at l
    induction l using Fin.addCases with
    | left b => exact ⟨(hL T'' hr'' b).1.trans (hL T hr b).1.symm,
        (hL T'' hr'' b).2.trans (hL T hr b).2.symm⟩
    | right l =>
      have hl' : l ≠ i := fun e => hl (congrArg (Fin.natAdd F.numComponents) e)
      exact ⟨funext fun x => ((hR T'' hr'' l x).1.trans
          (congrArg (spaceLift F ψ) (hkeepev l hl' x).self_of_nhds)).trans (hR T hr l x).1.symm,
        funext fun x => ((hR T'' hr'' l x).2.trans (DFunLike.congr_fun
          ((hkeepev l hl' x).fun_comp (spaceLift F ψ)).fderiv_eq _)).trans (hR T hr l x).2.symm⟩
  · obtain ⟨P, hPd, hP0, hev, hv⟩ := exists_graph_piece Ψ (hT'.periodic i) profile_slideGraph
      (fun X w hX hw => (h.line X w hX hw).2) (show |windowX t| < 8 by linarith)
    have hev' : T'' i =ᶠ[𝓝 (2 * π * t, (0 : ℂ))] Ψ₂ ∘ P := hev.fun_comp (G 1)
    have := readLink_of_piece g hr'' hPd (hP0 ▸ hΨ₂ _ (hplate _ (hgr _ ht)).1) hev' hv
    rw [hP0] at this
    exact ⟨(hR T'' hr'' i t).1.trans this.1, (hR T'' hr'' i t).2.trans this.2⟩
  · have hev := hfarev t (show (4 : ℝ) < |windowX t| by linarith)
    exact ⟨((hR T'' hr'' i t).1.trans (congrArg (spaceLift F ψ) hev.self_of_nhds)).trans
      (hR T hr i t).1.symm, ((hR T'' hr'' i t).2.trans
        (DFunLike.congr_fun (hev.fun_comp (spaceLift F ψ)).fderiv_eq _)).trans (hR T hr i t).2.symm⟩

end HandleCalculus

end
