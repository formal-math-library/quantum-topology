/-
The exchange and separated twins on a closed surface.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Exchange
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Sutured.Slides.CappingExists
import Canon.Lemmas.Sutured.Slides.SeparatedTwin

/-!
# Exchanges on closed surfaces

On a closed surface a system of circles is a complete system of the surface with any point off
the circles removed.  A capping gives one of the punctured surface once its bands are made thin
enough to miss the point, so the exchange and the separation of twins on open surfaces give
those on closed ones, the exchange with killing off every point outside the disc.

## Main results

* `FloerTheory.BorderedSides.exists_notMem_disc`
* `FloerTheory.BorderedSides.exists_exchange_closed`
* `FloerTheory.BorderedSides.exists_separated_twin_closed`
-/

open Set Filter Function Topology Metric TopologicalSpace Canon FloerAnalysis Sutured.Slides
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedSides

section Punctured

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] {n : ℕ}
  {γ : Fin n → Circle → X} {w : X} {W : Opens X}

/-- The derivative of the squash of a space to a ball is injective. -/
private theorem injective_fderiv_univBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (z : E) :
    Injective (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : E) ε) z) := by
  set u := OpenPartialHomeomorph.univBall (0 : E) ε
  have hmem : u z ∈ ball (0 : E) ε :=
    OpenPartialHomeomorph.univBall_target (0 : E) hε ▸ u.map_source (by simp [u])
  have h : fderiv ℝ (u.symm ∘ u) z = ContinuousLinearMap.id ℝ E := by
    rw [show u.symm ∘ u = id from funext fun y => u.left_inv (by simp [u]), fderiv_id]
  rw [fderiv_comp z (((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contDiffAt
      (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp))
    ((OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).differentiable (by simp) z)] at h
  intro a b hab
  exact (DFunLike.congr_fun h a).symm.trans ((congrArg (fderiv ℝ u.symm (u z)) hab).trans
    (DFunLike.congr_fun h b))

/-- A capping gives one of the surface without a point off the circles, its capped surface being
the capped one without the image of the point. -/
theorem exists_puncturedCapping (C : Capping γ) (hw : w ∉ ⋃ i, range (γ i))
    (hW : (W : Set X) = {w}ᶜ) {γ' : Fin n → Circle → W} (hγ' : ∀ i z, (γ' i z : X) = γ i z) :
    ∃ (C' : Capping γ') (j : C'.Surface → C.Surface),
      IsOpenEmbedding j ∧ range j = {C.incl w}ᶜ ∧
      (∀ x ∉ ⋃ i, range (γ' i), j (C'.incl x) = C.incl x) ∧
      ∀ p, j (C'.centre p) = C.centre p := by
  classical
  set K := ⋃ i, range (γ i)
  have hWmem : ∀ {x : X}, x ∈ W ↔ x ≠ w := fun {x} => by
    rw [← SetLike.mem_coe, hW]
    rfl
  have hcirc : ∀ {x : W}, x ∈ ⋃ i, range (γ' i) ↔ (x : X) ∈ K := fun {x} => by
    simp only [K, mem_iUnion, mem_range, Subtype.ext_iff, hγ']
  -- the width
  obtain ⟨ε, hε, hband⟩ : ∃ ε > 0, ∀ i t r, |r| < ε → C.band i (t, r) ≠ w := by
    have h : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, C.band i (t, r) ≠ w := by
      refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
        fun t _ => ?_
      refine ((C.contMDiff_band i).continuous.comp continuous_swap).continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds fun h => hw (mem_iUnion.2 ⟨i, ?_⟩))
      exact h ▸ (C.band_mem_circle_iff i (q := (t, 0))).2 rfl
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨ε, hε, fun i t r hr => ?_⟩
    have h' := h (by rwa [Real.dist_eq, sub_zero]) i (Int.fract t)
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rwa [← C.band_add_int i (Int.fract t) r ⌊t⌋, Int.fract_add_floor] at h'
  set uR := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  set uC := OpenPartialHomeomorph.univBall (0 : ℂ) ε
  have huR : ∀ r : ℝ, uR r = ε * (√(1 + r ^ 2))⁻¹ * r := fun r => by
    simp only [uR, OpenPartialHomeomorph.univBall, dif_pos hε]
    change ε • ((√(1 + ‖r‖ ^ 2))⁻¹ • r) + 0 = _
    simp [mul_assoc]
  have huC : ∀ z : ℂ, uC z = (ε * (√(1 + ‖z‖ ^ 2))⁻¹) • z := fun z => by
    simp only [uC, OpenPartialHomeomorph.univBall, dif_pos hε]
    change ε • ((√(1 + ‖z‖ ^ 2))⁻¹ • z) + 0 = _
    rw [add_zero, smul_smul]
  have huRε : ∀ r : ℝ, |uR r| < ε := fun r => by
    rw [← Real.norm_eq_abs, ← mem_ball_zero_iff,
      ← OpenPartialHomeomorph.univBall_target (0 : ℝ) hε]
    exact uR.map_source (by simp [uR])
  have huRinj : Injective uR := fun a b h => uR.injOn (by simp [uR]) (by simp [uR]) h
  have huCinj : Injective uC := fun a b h => uC.injOn (by simp [uC]) (by simp [uC]) h
  have huRpos : ∀ r : ℝ, 0 < r → 0 < uR r := fun r hr => by rw [huR]; positivity
  have hpolar : ∀ t r, uC (capPolar (t, r)) = capPolar (t, uR r) := fun t r => by
    rw [huC, norm_capPolar, sq_abs, huR]
    simp only [capPolar, Complex.real_smul]
    push_cast
    ring
  let V : Opens C.Surface := ⟨{C.incl w}ᶜ, isOpen_compl_singleton⟩
  let band' : Fin n → ℝ × ℝ → W := fun i q =>
    ⟨C.band i (q.1, uR q.2), hWmem.2 (hband i _ _ (huRε _))⟩
  have hinclne : ∀ x ∉ K, x ≠ w → C.incl x ≠ C.incl w := fun x hx hne h =>
    hne (C.injOn_incl hx hw h)
  have hcentre : ∀ p, C.centre p ≠ C.incl w := fun p h =>
    C.image_incl.subset ⟨w, hw, h.symm⟩ ⟨p, rfl⟩
  have hcapne : ∀ p z, C.cap p (uC z) ≠ C.incl w := fun p z h => by
    by_cases h0 : z = 0
    · refine hcentre p ?_
      rwa [h0, OpenPartialHomeomorph.univBall_apply_zero] at h
    · have hr : 0 < ‖z‖ := norm_pos_iff.2 h0
      set t := Complex.arg z / (2 * Real.pi)
      rw [← capPolar_arg (z := z), hpolar, ← C.incl_band p.1 p.2 _ _ (huRpos _ hr)] at h
      refine hinclne _ (C.band_notMem _ ?_) (hband _ _ _ ?_) h
      · cases p.2 <;> simp [(huRpos _ hr).ne']
      · cases p.2 <;> simp [huRε]
  let cap' : Fin n × Bool → ℂ → V := fun p z => ⟨C.cap p (uC z), hcapne p z⟩
  let incl' : W → V := fun x =>
    if h : C.incl (x : X) = C.incl w then
      ⟨C.centre ((mem_iUnion.1 (by_contra fun hx => hinclne _ hx (hWmem.1 x.2) h :
        (x : X) ∈ K)).choose, true), hcentre _⟩
    else ⟨C.incl x, h⟩
  have hincl : ∀ x : W, (x : X) ∉ K → (incl' x : C.Surface) = C.incl x := fun x hx => by
    simp only [incl']
    rw [dif_neg (hinclne _ hx (hWmem.1 x.2))]
  have hKc : IsClosed K := C.isClosed_circles
  have hq : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1, uR q.2) :=
    (contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contMDiff
  have huCm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ uC :=
    OpenPartialHomeomorph.contDiff_univBall.contMDiff
  -- smoothness
  have hbs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (band' i) := fun i q =>
    (ContMDiffAt.subtypeVal_comp_iff W (band' i) q).1 (((C.contMDiff_band i).comp hq) q)
  have hcs : ∀ p, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (cap' p) := fun p z =>
    (ContMDiffAt.subtypeVal_comp_iff V (cap' p) z).1 (((C.contMDiff_cap p).comp huCm) z)
  have hopen : ∀ x : W, (x : X) ∉ K → ∀ᶠ y : W in 𝓝 x, (y : X) ∉ K := fun x hx =>
    continuous_subtype_val.continuousAt.eventually (hKc.isOpen_compl.mem_nhds hx)
  have his : ∀ x : W, (x : X) ∉ K → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ incl' x := fun x hx =>
    (ContMDiffAt.subtypeVal_comp_iff V incl' x).1 <|
      (((C.contMDiffOn_incl.contMDiffAt (hKc.isOpen_compl.mem_nhds hx)).comp x
        (contMDiff_subtype_val x))).congr_of_eventuallyEq
          ((hopen x hx).mono fun y hy => hincl y hy)
  refine ⟨{
    Surface := V
    band := band'
    contMDiff_band := hbs
    injective_mfderiv_band := fun i q => ?_
    periodic_band := fun i t s => Subtype.ext (C.periodic_band i t _)
    injective_mod_band := fun i p q h => ?_
    disjoint_band := fun i l hil => disjoint_left.2 ?_
    range_core := fun i => ?_
    incl := incl'
    cap := cap'
    contMDiffOn_incl := fun x hx => (his x fun h => hx (hcirc.2 h)).contMDiffWithinAt
    injective_mfderiv_incl := fun x hx => ?_
    injOn_incl := fun x hx y hy h => ?_
    contMDiff_cap := hcs
    injective_mfderiv_cap := fun p z => ?_
    injective_cap := fun p z z' h => huCinj (C.injective_cap p (congrArg Subtype.val h))
    disjoint_cap := fun p p' hne => disjoint_left.2 ?_
    image_incl := ?_
    incl_band := fun i b t r hr => ?_ }, Subtype.val, V.2.isOpenEmbedding_subtypeVal,
    Subtype.range_coe, fun x hx => hincl x fun h => hx (hcirc.2 h),
    fun p => congrArg (C.cap p) (OpenPartialHomeomorph.univBall_apply_zero _ _)⟩
  · have hval : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : W → X) (band' i q) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have h := mfderiv_comp q hval ((hbs i).mdifferentiableAt (by simp))
    rw [show Subtype.val ∘ band' i = C.band i ∘ fun q : ℝ × ℝ => (q.1, uR q.2) from rfl,
      mfderiv_comp q ((C.contMDiff_band i).mdifferentiableAt (by simp))
        (hq.mdifferentiableAt (by simp))] at h
    refine fun a b hab => ?_
    have h1 := (DFunLike.congr_fun h a).trans
      ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Subtype.val (band' i q)) hab).trans
        (DFunLike.congr_fun h b).symm)
    have h2 := C.injective_mfderiv_band i _ h1
    rw [mfderiv_eq_fderiv] at h2
    have hd : fderiv ℝ (fun q : ℝ × ℝ => (q.1, uR q.2)) q =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((fderiv ℝ uR q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      (hasFDerivAt_fst.prodMk (((OpenPartialHomeomorph.contDiff_univBall
        (n := (⊤ : ℕ∞))).differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd)).fderiv
    rw [hd] at h2
    have h3 : (show ℝ × ℝ from a).1 = (show ℝ × ℝ from b).1 ∧
        fderiv ℝ uR q.2 (show ℝ × ℝ from a).2 = fderiv ℝ uR q.2 (show ℝ × ℝ from b).2 :=
      Prod.ext_iff.1 h2
    exact Prod.ext_iff.2 ⟨h3.1, injective_fderiv_univBall hε q.2 h3.2⟩
  · obtain ⟨h1, m, hm⟩ := C.injective_mod_band i _ _ (congrArg Subtype.val h)
    exact ⟨huRinj h1, m, hm⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, hq'⟩
    exact disjoint_left.1 (C.disjoint_band hil) (mem_range_self (p.1, uR p.2))
      ⟨(q.1, uR q.2), congrArg Subtype.val hq'⟩
  · ext x
    have h := Set.ext_iff.1 (C.range_core i) (x : X)
    simp only [mem_range] at h ⊢
    simp only [Subtype.ext_iff, hγ', band', uR, OpenPartialHomeomorph.univBall_apply_zero]
    exact h
  · have hxK : (x : X) ∉ K := fun h => hx (hcirc.2 h)
    have hval : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : V → C.Surface) (incl' x) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have h := mfderiv_comp x hval ((his x hxK).mdifferentiableAt (by simp))
    rw [(show Subtype.val ∘ incl' =ᶠ[𝓝 x] C.incl ∘ Subtype.val from
        (hopen x hxK).mono fun y hy => hincl y hy).mfderiv_eq,
      mfderiv_comp x ((C.contMDiffOn_incl.contMDiffAt
        (hKc.isOpen_compl.mem_nhds hxK)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))] at h
    refine fun a b hab => ?_
    have h1 := (DFunLike.congr_fun h a).trans
      ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Subtype.val (incl' x)) hab).trans
        (DFunLike.congr_fun h b).symm)
    exact ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) W x).mfderivToContinuousLinearEquiv
      (by simp)).injective (C.injective_mfderiv_incl _ hxK h1)
  · have hxK : (x : X) ∉ K := fun h => hx (hcirc.2 h)
    have hyK : (y : X) ∉ K := fun h => hy (hcirc.2 h)
    have h1 := congrArg Subtype.val h
    rw [hincl x hxK, hincl y hyK] at h1
    exact Subtype.ext (C.injOn_incl hxK hyK h1)
  · have hval : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : V → C.Surface) (cap' p z) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have h := mfderiv_comp z hval ((hcs p).mdifferentiableAt (by simp))
    rw [show Subtype.val ∘ cap' p = C.cap p ∘ uC from rfl,
      mfderiv_comp z ((C.contMDiff_cap p).mdifferentiableAt (by simp))
        (huCm.mdifferentiableAt (by simp))] at h
    refine fun a b hab => ?_
    have h1 := (DFunLike.congr_fun h a).trans
      ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Subtype.val (cap' p z)) hab).trans
        (DFunLike.congr_fun h b).symm)
    have h2 := C.injective_mfderiv_cap p _ h1
    rw [mfderiv_eq_fderiv] at h2
    exact injective_fderiv_univBall hε z h2
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact disjoint_left.1 (C.disjoint_cap hne) (mem_range_self (uC z))
      ⟨uC z', congrArg Subtype.val hz'⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨p, hp⟩
      have hxK : (x : X) ∉ K := fun h => hx (hcirc.2 h)
      have hp1 := congrArg Subtype.val hp
      simp only [cap', uC, OpenPartialHomeomorph.univBall_apply_zero, hincl x hxK] at hp1
      exact C.image_incl.subset ⟨x, hxK, rfl⟩ ⟨p, hp1⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ : (y : C.Surface) ∈ C.incl '' Kᶜ := by
        rw [C.image_incl]
        rintro ⟨p, hp⟩
        refine hy ⟨p, Subtype.ext ?_⟩
        simpa only [cap', uC, OpenPartialHomeomorph.univBall_apply_zero] using hp
      have hxw : x ≠ w := fun h => y.2 (by rw [← hxy, h]; rfl)
      exact ⟨⟨x, hWmem.2 hxw⟩, fun h => hx (hcirc.1 h),
        Subtype.ext ((hincl ⟨x, hWmem.2 hxw⟩ hx).trans hxy)⟩
  · have hodd : uR (bif b then r else -r) = bif b then uR r else -uR r := by
      cases b <;> simp [huR]
    refine Subtype.ext ?_
    rw [hincl _ (C.band_notMem i (q := (t, uR (bif b then r else -r))) (by
      rw [hodd]; cases b <;> simp [(huRpos r hr).ne']))]
    show C.incl (C.band i (t, uR (bif b then r else -r))) = C.cap (i, b) (uC (capPolar (t, r)))
    rw [hodd, C.incl_band i b t _ (huRpos r hr), hpolar]

/-- A smoothly embedded circle that misses the point is one of the surface without it. -/
theorem isSmoothEmbedding_lift [IsManifold 𝓘(ℝ, ℂ) ∞ X] {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {c' : Circle → W}
    (hc' : ∀ z, (c' z : X) = c z) : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c' := by
  have he : Subtype.val ∘ c' = c := funext hc'
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c' := fun z =>
    (ContMDiffAt.subtypeVal_comp_iff W c' z).1 (he ▸ hc.contMDiff z)
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hs
    (fun a b h => hc.isEmbedding.injective (by rw [← hc' a, ← hc' b, h])) fun z => ?_
  have h := mfderiv_comp z
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : W → X) (c' z))
    (hs.mdifferentiableAt (by simp))
  rw [he] at h
  intro a b hab
  exact hc.isImmersion.injective_mfderiv (by simp) z ((DFunLike.congr_fun h a).trans
    ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Subtype.val (c' z)) hab).trans
      (DFunLike.congr_fun h b).symm))

omit [T2Space X] in
/-- A point of an open set of a surface is in the closure of the rest of the set. -/
private theorem mem_closure_sdiff_singleton {V : Set X} (hV : IsOpen V) (hw : w ∈ V) :
    w ∈ closure (V \ {w}) := by
  rw [_root_.mem_closure_iff]
  intro O hO hwO
  by_contra hne
  have hsub : O ∩ V ∩ (chartAt ℂ w).source = {w} := by
    refine Subset.antisymm (fun x hx => by_contra fun h => hne ⟨x, hx.1.1, hx.1.2, h⟩)
      (singleton_subset_iff.2 ⟨⟨hwO, hw⟩, mem_chart_source ℂ w⟩)
  have h := (chartAt ℂ w).isOpen_image_of_subset_source
    ((hO.inter hV).inter (chartAt ℂ w).open_source) inter_subset_right
  rw [hsub, image_singleton] at h
  exact not_isOpen_singleton _ h

/-- A system of a closed surface is complete in the surface without a point off it. -/
theorem isCompleteSystem_punctured [IsManifold 𝓘(ℝ, ℂ) ∞ X] (hγ : MOV.IsSystem ∅ γ)
    (hw : w ∉ ⋃ i, range (γ i)) (hW : (W : Set X) = {w}ᶜ) {γ' : Fin n → Circle → W}
    (hγ' : ∀ i z, (γ' i z : X) = γ i z) : IsCompleteSystem γ' := by
  refine ⟨fun i => isSmoothEmbedding_lift (hγ.isSmoothEmbedding i) (hγ' i), fun i l hil =>
    disjoint_left.2 ?_, fun p hp hcomp => ?_⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact disjoint_left.1 (hγ.disjoint hil) (mem_range_self a)
      ⟨b, by rw [← hγ' l b, hb, hγ' i a]⟩
  set U := (⋃ i, range (γ i))ᶜ
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hγ.isSmoothEmbedding i).contMDiff.continuous).isClosed).isOpen_compl
  set U' := (⋃ i, range (γ' i))ᶜ
  have himg : Subtype.val '' U' = U \ {w} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun h => hy ?_, hW.subset y.2⟩
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, z, Subtype.ext ((hγ' i z).trans hz)⟩
    · rintro ⟨h, hne⟩
      refine ⟨⟨x, hW.symm.subset hne⟩, fun h' => h ?_, rfl⟩
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 h'
      exact mem_iUnion.2 ⟨i, z, by rw [← hγ' i z, hz]⟩
  have hconn : IsPreconnected U' := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    refine (congrArg IsPreconnected himg).mpr ?_
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
        Complex.finrank_real_complex.symm)) hUo hγ.isPreconnected_compl
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton w)
  rw [hconn.connectedComponentIn hp] at hcomp
  have hsub : closure (U \ {w}) ⊆ Subtype.val '' closure U' :=
    closure_minimal (himg ▸ image_mono subset_closure)
      (hcomp.image continuous_subtype_val).isClosed
  obtain ⟨x, -, hx⟩ := hsub (mem_closure_sdiff_singleton hUo hw)
  exact (hW.subset x.2) hx

omit [T2Space X] in
/-- The converse: a complete system of the punctured surface does not cut the surface. -/
theorem isPreconnected_compl_of_punctured (hW : (W : Set X) = {w}ᶜ)
    (hw : w ∉ ⋃ i, range (γ i)) {γ' : Fin n → Circle → W}
    (hγ' : ∀ i z, (γ' i z : X) = γ i z) (h : IsCompleteSystem γ') [CompactSpace X] :
    IsPreconnected (⋃ i, range (γ i))ᶜ := by
  refine isPreconnected_of_forall w fun x hx => ?_
  by_cases hxw : x = w
  · exact ⟨{w}, singleton_subset_iff.2 hw, rfl, hxw, isPreconnected_singleton⟩
  set U' := (⋃ i, range (γ' i))ᶜ
  set x' : W := ⟨x, by rw [← SetLike.mem_coe, hW]; exact hxw⟩
  have hx' : x' ∈ U' := fun h' => hx (by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h'
    exact mem_iUnion.2 ⟨i, z, by rw [← hγ' i z, hz]⟩)
  set P := Subtype.val '' connectedComponentIn U' x'
  have hwP : w ∈ closure P := by
    by_contra hwP
    refine h.reaches x' hx' ?_
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    refine IsEmbedding.subtypeVal.isCompact_preimage' (K := closure P)
      isClosed_closure.isCompact fun y hy => ?_
    exact ⟨⟨y, by rw [← SetLike.mem_coe, hW]; exact fun he => hwP (he ▸ hy)⟩, rfl⟩
  have hPU : P ⊆ (⋃ i, range (γ i))ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hyK
    refine connectedComponentIn_subset _ _ hy ?_
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hyK
    exact mem_iUnion.2 ⟨i, z, Subtype.ext ((hγ' i z).trans hz)⟩
  exact ⟨insert w P, insert_subset hw hPU, mem_insert _ _,
    mem_insert_of_mem _ ⟨x', mem_connectedComponentIn hx', rfl⟩,
    (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset hwP subset_closure)⟩

end Punctured

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] {n m : ℕ} {γ : Fin n → Circle → X} {δ : Fin m → Circle → X}

omit [RiemannSurface X] [CompactSpace X] in
/-- A disc of a capped surface is not everything. -/
theorem exists_notMem_disc (C : Capping γ) {g : ℂ → C.Surface} (hg : IsDiscMap g) :
    ∃ w ∉ ⋃ l, range (γ l), C.incl w ∉ g '' closedBall 0 1 := by
  have hp : HasPlaneCharts C.Surface := fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩
  have ho : IsOpen (g '' closedBall 0 1)ᶜ := hg.isCompact_image.isClosed.isOpen_compl
  obtain ⟨y, hy⟩ : (g '' closedBall 0 1)ᶜ.Nonempty := by
    refine nonempty_compl.2 fun h => hg.notMem_interior hp (z := 1) norm_one ?_
    rw [h, interior_univ]
    trivial
  obtain ⟨e, he⟩ := hp y
  obtain ⟨y', hy', hyC⟩ : ∃ y' ∈ (g '' closedBall 0 1)ᶜ ∩ e.source, y' ∉ range C.centre := by
    by_contra! hall
    have h := e.isOpen_image_of_subset_source (ho.inter e.open_source) inter_subset_right
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h (e y) (mem_image_of_mem e ⟨hy, he⟩)
    have hinf : (ball (e y) ε).Infinite := by
      refine infinite_of_mem_nhds _ (ball_mem_nhds _ hε)
    exact hinf ((((finite_range C.centre).subset hall).image e).subset hball)
  obtain ⟨w, hw, rfl⟩ : y' ∈ C.incl '' (⋃ l, range (γ l))ᶜ := by
    rw [C.image_incl]
    exact hyC
  exact ⟨w, hw, hy'.1⟩

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] in
/-- Circles that miss a point are circles of the surface without it. -/
private theorem exists_lift {N : ℕ} {c : Fin N → Circle → X} {w : X}
    (hw : w ∉ ⋃ i, range (c i)) {W : Opens X} (hW : (W : Set X) = {w}ᶜ) :
    ∃ c' : Fin N → Circle → W, ∀ i z, (c' i z : X) = c i z :=
  ⟨fun i z => ⟨c i z, by
    rw [← SetLike.mem_coe, hW]
    exact fun h => hw (mem_iUnion.2 ⟨i, z, h⟩)⟩, fun _ _ => rfl⟩

omit [RiemannSurface X] [CompactSpace X] in
/-- A disc off the image of the removed point is a disc of the punctured capped surface. -/
private theorem exists_discLift {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [Nonempty Z] {j : Z → Y} (hj : IsEmbedding j) {g : ℂ → Y} (hg : IsDiscMap g)
    (hr : g '' closedBall 0 1 ⊆ range j) :
    ∃ g' : ℂ → Z, IsDiscMap g' ∧ ∀ z ∈ closedBall (0 : ℂ) 1, j (g' z) = g z := by
  have h : ∀ z ∈ closedBall (0 : ℂ) 1, j (invFun j (g z)) = g z := fun z hz =>
    invFun_eq (hr (mem_image_of_mem g hz))
  exact ⟨fun z => invFun j (g z), ⟨hj.isInducing.continuousOn_iff.2 (hg.continuousOn.congr h),
    fun a ha b hb hab => hg.injOn ha hb (by rw [← h a ha, ← h b hb]; exact congrArg j hab)⟩, h⟩

/-- **Exchange in a closed surface.** The new circle gives a system, and the two killings hold
off every point outside the disc. -/
theorem exists_exchange_closed (hγ : MOV.IsSystem ∅ γ) (C : Capping γ) {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hd : range c ⊆ (⋃ l, range (γ l))ᶜ)
    {g : ℂ → C.Surface} (hg : IsDiscMap g) (hbd : g '' sphere 0 1 = range (C.incl ∘ c))
    {i : Fin n} {s : Bool} (hin : C.centre (i, s) ∈ g '' ball 0 1)
    (hout : C.centre (i, !s) ∉ g '' ball 0 1) :
    MOV.IsSystem ∅ (update γ i c) ∧
      ∀ w ∉ ⋃ l, range (γ l), C.incl w ∉ g '' closedBall 0 1 →
        IsKilledBy (fun l => (Subtype.val ⁻¹' range (γ l) : Set ({w}ᶜ : Set X)))
            (Subtype.val ⁻¹' range c) ∧
          IsKilledBy (fun l => (Subtype.val ⁻¹' range (update γ i c l) : Set ({w}ᶜ : Set X)))
            (Subtype.val ⁻¹' range (γ i)) := by
  classical
  have key : ∀ w ∉ ⋃ l, range (γ l), C.incl w ∉ g '' closedBall 0 1 →
      IsPreconnected (⋃ l, range (update γ i c l))ᶜ ∧
        IsKilledBy (fun l => (Subtype.val ⁻¹' range (γ l) : Set ({w}ᶜ : Set X)))
            (Subtype.val ⁻¹' range c) ∧
          IsKilledBy (fun l => (Subtype.val ⁻¹' range (update γ i c l) : Set ({w}ᶜ : Set X)))
            (Subtype.val ⁻¹' range (γ i)) := by
    intro w hw hwg
    let W : Opens X := ⟨{w}ᶜ, isOpen_compl_singleton⟩
    have hwc : w ∉ range c := fun ⟨u, hu⟩ =>
      hwg (image_mono sphere_subset_closedBall (hbd ▸ ⟨u, congrArg C.incl hu⟩))
    obtain ⟨γ', hγ'⟩ := exists_lift hw (W := W) rfl
    let c' : Circle → W := fun u => ⟨c u, fun h => hwc ⟨u, h⟩⟩
    obtain ⟨C', j, hj, hjr, hjincl, hjc⟩ := exists_puncturedCapping C hw (W := W) rfl hγ'
    have hsub : g '' closedBall 0 1 ⊆ range j := fun y hy => by
      rw [hjr]
      exact fun h => hwg (h ▸ hy)
    have : Nonempty C'.Surface := ⟨C'.centre (i, s)⟩
    obtain ⟨g', hg', hjg⟩ := exists_discLift hj.isEmbedding hg hsub
    have hd' : range c' ⊆ (⋃ l, range (γ' l))ᶜ := by
      rintro _ ⟨u, rfl⟩ h
      obtain ⟨l, z, hz⟩ := mem_iUnion.1 h
      exact hd (mem_range_self u) (mem_iUnion.2 ⟨l, z, by rw [← hγ' l z, hz]⟩)
    have hcomp : ∀ u, j (C'.incl (c' u)) = C.incl (c u) := fun u =>
      hjincl _ (hd' (mem_range_self u))
    have hbd' : g' '' sphere 0 1 = range (C'.incl ∘ c') := by
      refine hj.injective.image_injective ?_
      rw [image_image, ← range_comp,
        image_congr (fun z hz => hjg z (sphere_subset_closedBall hz)), hbd]
      exact congrArg range (funext fun u => (hcomp u).symm)
    have hball : ∀ p, C'.centre p ∈ g' '' ball 0 1 ↔ C.centre p ∈ g '' ball 0 1 := fun p => by
      rw [← hjc p, ← hj.injective.mem_set_image, image_image,
        image_congr (fun z hz => hjg z (ball_subset_closedBall hz))]
    obtain ⟨hnew, -, hk₁, hk₂⟩ := exists_exchange (isCompleteSystem_punctured hγ hw rfl hγ') C'
      (isSmoothEmbedding_lift hc fun _ => rfl) hd' hg' hbd' ((hball _).2 hin)
      fun h => hout ((hball _).1 h)
    have hup : ∀ l z, (update γ' i c' l z : X) = update γ i c l z := fun l z => by
      rcases eq_or_ne l i with rfl | h
      · simp [c']
      · simp [update_of_ne h, hγ']
    have hwu : w ∉ ⋃ l, range (update γ i c l) := fun h => by
      obtain ⟨l, z, hz⟩ := mem_iUnion.1 h
      rcases eq_or_ne l i with rfl | h'
      · exact hwc ⟨z, by simpa using hz⟩
      · exact hw (mem_iUnion.2 ⟨l, z, by simpa [update_of_ne h'] using hz⟩)
    have hpre : ∀ {N : ℕ} {f : Fin N → Circle → X} {f' : Fin N → Circle → W},
        (∀ l z, (f' l z : X) = f l z) →
          (fun l => range (f' l)) = fun l => Subtype.val ⁻¹' range (f l) :=
      fun {N f f'} hf => funext fun l => Set.ext fun x => by
        simp only [mem_range, mem_preimage, Subtype.ext_iff, hf]
    have hcr : range c' = Subtype.val ⁻¹' range c := Set.ext fun x => by
      simp only [mem_range, mem_preimage, Subtype.ext_iff, c']
    refine ⟨isPreconnected_compl_of_punctured (W := W) rfl hwu hup hnew, ?_, ?_⟩
    · rw [hpre hγ', hcr] at hk₁
      exact hk₁
    · rw [hpre hup, congrFun (hpre hγ') i] at hk₂
      exact hk₂
  obtain ⟨w, hw, hwg⟩ := exists_notMem_disc C hg
  refine ⟨⟨fun l => ?_, fun l l' h => ?_, fun l => disjoint_empty _, (key w hw hwg).1⟩,
    fun w hw hwg => (key w hw hwg).2⟩
  · rcases eq_or_ne l i with rfl | h
    · rw [update_self]; exact hc
    · rw [update_of_ne h]; exact hγ.isSmoothEmbedding l
  · have hcl : ∀ a, Disjoint (range c) (range (γ a)) := fun a =>
      disjoint_left.2 fun x hx hxa => hd hx (mem_iUnion.2 ⟨a, hxa⟩)
    rcases eq_or_ne l i with rfl | hl
    · simp only [update_self, update_of_ne h.symm]
      exact hcl l'
    · rcases eq_or_ne l' i with rfl | hl'
      · simp only [update_self, update_of_ne hl]
        exact (hcl l).symm
      · simp only [update_of_ne hl, update_of_ne hl']
        exact hγ.disjoint h

/-- A disc of the capped surface whose rim comes from a second system separates the centres of
a circle that is not in the second system. -/
theorem exists_separated_twin_closed (hδ : MOV.IsSystem ∅ δ)
    (C : Capping γ) {g : ℂ → C.Surface} (hg : IsDiscMap g)
    (hfr : g '' sphere 0 1 ⊆ C.incl '' ((⋃ i, range (γ i))ᶜ ∩ ⋃ j, range (δ j))) :
    ∃ i s, ¬range (γ i) ⊆ ⋃ j, range (δ j) ∧ C.centre (i, s) ∈ g '' ball 0 1 ∧
      C.centre (i, !s) ∉ g '' ball 0 1 := by
  classical
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  obtain ⟨Cδ⟩ := nonempty_capping hδ.isSmoothEmbedding hδ.disjoint
  -- a point outside the disc and off both systems
  obtain ⟨w₀, hw₀, hwg₀⟩ := exists_notMem_disc C hg
  obtain ⟨w, ⟨hw, hwg⟩, hwδ⟩ : (((⋃ i, range (γ i))ᶜ ∩ C.incl ⁻¹' (g '' closedBall 0 1)ᶜ) ∩
      (⋃ j, range (δ j))ᶜ).Nonempty :=
    Cδ.dense_compl_circles.inter_open_nonempty _
      (C.contMDiffOn_incl.continuousOn.isOpen_inter_preimage C.isClosed_circles.isOpen_compl
        hg.isCompact_image.isClosed.isOpen_compl) ⟨w₀, hw₀, hwg₀⟩
  let W : Opens X := ⟨{w}ᶜ, isOpen_compl_singleton⟩
  obtain ⟨γ', hγ'⟩ := exists_lift hw (W := W) rfl
  obtain ⟨δ', hδ'⟩ := exists_lift hwδ (W := W) rfl
  obtain ⟨C', j, hj, hjr, hjincl, hjc⟩ := exists_puncturedCapping C hw (W := W) rfl hγ'
  obtain ⟨D', -, -, -, -, -⟩ := exists_puncturedCapping Cδ hwδ (W := W) rfl hδ'
  have hsub : g '' closedBall 0 1 ⊆ range j := fun y hy => by
    rw [hjr]
    exact fun h => hwg (h ▸ hy)
  have h0 : g 0 ∈ range j := hsub (mem_image_of_mem g (by simp))
  obtain ⟨i, s, hni, hin, hout⟩ := C'.exists_separated_twin D'
    (isCompleteSystem_punctured hδ hwδ rfl hδ') (K := j ⁻¹' (g '' closedBall 0 1))
    (O := j ⁻¹' (g '' ball 0 1))
    (hj.isEmbedding.isCompact_preimage' hg.isCompact_image hsub)
    ((hg.isOpen_image_ball fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩).preimage hj.continuous)
    (by
      obtain ⟨z, hz⟩ := h0
      refine ⟨z, ?_⟩
      rw [mem_preimage, hz]
      exact mem_image_of_mem g (mem_ball_self one_pos))
    (preimage_mono (image_mono ball_subset_closedBall))
    (fun y ⟨hy, hy'⟩ => by
      obtain ⟨z, hz, hzy⟩ := hy
      have hzs : z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        refine le_antisymm (mem_closedBall_zero_iff.1 hz) (not_lt.1 fun h => hy' ?_)
        exact ⟨z, mem_ball_zero_iff.2 h, hzy⟩
      obtain ⟨x, ⟨hxγ, hxδ⟩, hxy⟩ := hfr (mem_image_of_mem g hzs)
      obtain ⟨l, u, rfl⟩ := mem_iUnion.1 hxδ
      have hnot : δ' l u ∉ ⋃ i, range (γ' i) := fun h => by
        obtain ⟨a, b, hab⟩ := mem_iUnion.1 h
        exact hxγ (mem_iUnion.2 ⟨a, b, by rw [← hγ' a b, hab, hδ']⟩)
      refine ⟨δ' l u, ⟨hnot, mem_iUnion.2 ⟨l, u, rfl⟩⟩, hj.injective ?_⟩
      rw [hjincl _ hnot, hδ', hxy, hzy])
  rw [mem_preimage, hjc] at hin hout
  refine ⟨i, s, fun h => hni ?_, hin, hout⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨l, u, hu⟩ := mem_iUnion.1 (h (mem_range_self z))
  exact mem_iUnion.2 ⟨l, u, Subtype.ext (by rw [hδ', hu, hγ'])⟩

end FloerTheory.BorderedSides
