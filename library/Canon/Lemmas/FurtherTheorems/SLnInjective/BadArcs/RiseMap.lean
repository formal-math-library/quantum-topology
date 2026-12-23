/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Push
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.ArcLifts
import Canon.Lemmas.Skein.SLnTriangle.MovePush

/-!
# Webs carried along an embedding at raised heights

A surface `B` is embedded in a surface `S`, and several walls of `B` may go to one wall of `S`.  The
heights over `B` are raised by a function that is different on these walls, so that webs go to webs.
This gives a linear map of the stated `SLₙ` skein algebras.

## Main definitions

* `FurtherTheorems.SLnInjective.riseMap`: the map of the thickened surfaces.
* `FurtherTheorems.SLnInjective.IsRise`: an embedding with numbers that keep the walls apart.

## Main results

* `FurtherTheorems.SLnInjective.IsRise.isPushMap`: the map carries webs to webs.
* `FurtherTheorems.SLnInjective.IsRise.pushWeb_riseWeb`: the image of upward arcs.
* `FurtherTheorems.SLnInjective.IsRise.exists_linearMap`: the linear map of the skein algebras.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein SLnTriangle RiseArcs QuantumTraceNaturality

variable {B S : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {e : B → S} {G : B → ℝ}

/-- The map of thickened surfaces over `e` which raises the heights by the function `G`. -/
def riseMap (e : B → S) (G : B → ℝ) : B × ℝ → S × ℝ :=
  Prod.map e id ∘ IsBandModel.lift G

/-- The differential of the map. -/
theorem mfderiv_riseMap (hG : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G) (he : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e)
    (p : B × ℝ) (v : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (riseMap e G) p (v, r))
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p.1 v, 1 / (1 + p.2 ^ 2) * r +
        IsBandModel.slope (I := 𝓡∂ 2) G p.1 v) := by
  have hd := ((he (IsBandModel.lift G p).1).mdifferentiableAt
    (by simp)).hasMFDerivAt.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (IsBandModel.lift G p).2)
  rw [riseMap, (hd.comp p (IsBandModel.hasMFDerivAt_lift hG p)).mfderiv]
  refine Prod.ext rfl ?_
  rw [mfderiv_id]
  rfl

/-- The surface `B` is embedded in `S`, and different walls of `B` that go to one wall of `S` are
raised by numbers that differ by at least `π`. -/
structure IsRise (e : B → S) (G : B → ℝ) : Prop where
  /-- The map is regular. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e
  /-- It is injective. -/
  injective : Injective e
  /-- Exactly the walls go to the walls. -/
  mem_boundary_iff : ∀ z, e z ∈ (𝓡∂ 2).boundary S ↔ z ∈ (𝓡∂ 2).boundary B
  /-- The numbers are smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G
  /-- They keep the walls apart. -/
  separated : ∀ x ∈ (𝓡∂ 2).boundary B, ∀ y ∈ (𝓡∂ 2).boundary B,
    connectedComponentIn ((𝓡∂ 2).boundary S) (e x) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (e y) → |G x - G y| < Real.pi →
    connectedComponentIn ((𝓡∂ 2).boundary B) x = connectedComponentIn ((𝓡∂ 2).boundary B) y ∧
      G x = G y

namespace IsRise

/-- Only the numbers on the walls matter. -/
theorem congr (h : IsRise e G) {G' : B → ℝ} (hG' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G')
    (hb : ∀ x ∈ (𝓡∂ 2).boundary B, G' x = G x) : IsRise e G' :=
  ⟨h.isLocalDiffeomorph, h.injective, h.mem_boundary_iff, hG', fun x hx y hy => by
    rw [hb x hx, hb y hy]
    exact h.separated x hx y hy⟩

/-- The differentials of the embedding are bijective. -/
theorem bijective_mfderiv (h : IsRise e G) (x : B) : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x) :=
  IsLocalDiffeomorphAt.bijective_mfderiv (h.isLocalDiffeomorph x) (by simp)

/-- **Webs go to webs.** -/
theorem isPushMap (h : IsRise e G) : IsPushMap (𝓡∂ 2) (𝓡∂ 2) (riseMap e G) := by
  have hm := fun p v r => mfderiv_riseMap h.contMDiff h.isLocalDiffeomorph.contMDiff p v r
  refine ⟨(h.isLocalDiffeomorph.contMDiff.comp contMDiff_fst).prodMk
    ((Real.contDiff_arctan.contMDiff.comp contMDiff_snd).add (h.contMDiff.comp contMDiff_fst)),
    fun p q hpq => ?_, fun p => ?_, fun p => h.mem_boundary_iff p.1, fun p hp r hr => ?_,
    fun p q hp hq hw hpq => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
    have h3 : p.1 = q.1 := h.injective h1
    refine Prod.ext h3 (Real.arctan_injective ?_)
    have h4 : Real.arctan p.2 + G p.1 = Real.arctan q.2 + G q.1 := h2
    rwa [h3, add_left_inj] at h4
  · rintro ⟨v, r⟩ ⟨v', r'⟩ hv
    have h1 := ((hm p v r).symm.trans hv).trans (hm p v' r')
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    have h4 : v = v' := (h.bijective_mfderiv p.1).1 h2
    subst h4
    have h5 : (1 : ℝ) / (1 + p.2 ^ 2) ≠ 0 := by positivity
    exact Prod.ext rfl (mul_left_cancel₀ h5 (add_right_cancel h3))
  · refine ⟨1 / (1 + p.2 ^ 2) * r, by positivity, (hm p 0 r).trans (Prod.ext (map_zero _) ?_)⟩
    simp
  · have h1 : Real.arctan p.2 + G p.1 = Real.arctan q.2 + G q.1 := hpq
    have a1 := Real.arctan_lt_pi_div_two p.2
    have a2 := Real.neg_pi_div_two_lt_arctan p.2
    have a3 := Real.arctan_lt_pi_div_two q.2
    have a4 := Real.neg_pi_div_two_lt_arctan q.2
    obtain ⟨h2, h3⟩ := h.separated _ hp _ hq hw (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [h3, add_left_inj] at h1
    exact ⟨h2, Real.arctan_injective h1⟩

variable [IsManifold (𝓡∂ 2) ∞ B] [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ B] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The images of arcs are arcs. -/
theorem isArcs (h : IsRise e G) {m : ℕ} {b : Fin m → ℝ → B} (hb : IsArcs (𝓡∂ 2) b) :
    IsArcs (𝓡∂ 2) fun j t => e (b j t) where
  contMDiffOn j := h.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (hb.contMDiffOn j)
  velocity_ne_zero j t ht h0 := by
    rw [show (fun t => e (b j t)) = e ∘ b j from rfl,
      mfderiv_comp_mfderivWithin t (h.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        ((hb.contMDiffOn j t ht).mdifferentiableWithinAt (by simp))
        (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt] at h0
    refine hb.velocity_ne_zero j t ht (ContinuousLinearMap.ext fun x => ?_)
    exact (h.bijective_mfderiv _).1
      ((congrArg (fun L => L x) h0).trans (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) e (b j t))).symm)
  injOn j := h.injective.injOn.comp (hb.injOn j) fun _ _ => mem_univ _
  mem_boundary_iff j t ht := (h.mem_boundary_iff _).trans (hb.mem_boundary_iff j t ht)

/-- **The image of upward arcs.** -/
theorem pushWeb_riseWeb (h : IsRise e G) {m : ℕ} {b : Fin m → ℝ → B} {c : Fin m → ℝ → S}
    {η : Fin m → ℝ → ℝ} (hb : IsArcs (𝓡∂ 2) b) (hc : IsArcs (𝓡∂ 2) c)
    (hbc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, e (b j t) = c j t) {above above' : Fin m → Fin m → Prop}
    (hs : IsSeparated (𝓡∂ 2) b η above)
    (hs' : IsSeparated (𝓡∂ 2) c (fun j t => Real.arctan (η j t) + G (b j t)) above')
    (s : Fin m → Bool → Fin n) : h.isPushMap.pushWeb (riseWeb hb hs s) = riseWeb hc hs' s := by
  have hproj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, riseMap e G (b j t, η j t) =
      (c j t, Real.arctan (η j t) + G (b j t)) := fun j t ht => Prod.ext (hbc j t ht) rfl
  have hend : ∀ x : Fin m × Bool, (endFrame (fun j => IsPushMap.pushCurve (I' := 𝓡∂ 2)
      (riseMap e G) (verticalCurve (𝓡∂ 2) (b j) (η j))) x).proj =
      (endFrame (fun j => verticalCurve (𝓡∂ 2) (c j)
        fun t => Real.arctan (η j t) + G (b j t)) x).proj :=
    fun x => hproj _ _ (endTime_mem_Icc x.2)
  have key : ∀ (r : ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ),
      r • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) + (0 : ℝ) • w = (0, r) := fun r w => by simp
  refine FramedWeb.ext ((h.isPushMap.webFrames_push (isWebParam (n := n) hb hs.isApart)).symm.trans
    ?_) ((h.isPushMap.webVertices_push _).symm.trans ?_)
    ((h.isPushMap.webStates_push _ s).symm.trans ?_)
  · show webFrames _ _ = webFrames _ _
    simp only [webFrames, iUnion_of_empty, empty_union]
    refine iUnion_congr fun j => framedPoints_eq_of_framing (a := 0)
      (b := fun t => 1 / (1 + η j t ^ 2)) (fun _ _ => by positivity) (hproj j)
      fun t ht => (mfderiv_riseMap h.contMDiff h.isLocalDiffeomorph.contMDiff _ _ _).trans
        ((Prod.ext (map_zero _) ?_).trans (key _ _).symm)
    show 1 / (1 + η j t ^ 2) * 1 + IsBandModel.slope (I := 𝓡∂ 2) _ (b j t) 0 = _
    simp
  · show webVertices _ = webVertices _
    simp only [webVertices, hend]
  · refine funext fun k => ?_
    show webStates _ _ k = webStates _ _ k
    simp only [webStates, hend]

variable {o₀ : Manifold.Orientation (𝓡∂ 2) B} {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The map of the thickened surfaces preserves the orientation. -/
theorem preserves (h : IsRise e G) (ho : o₀.Preserves o e) :
    (thickenedOrientation o₀).Preserves (thickenedOrientation o) (riseMap e G) := fun p =>
  Manifold.Orientation.PreservesAt.comp (f := IsBandModel.lift G) (g := Prod.map e id)
    (preserves_prodMap_id_of_contMDiff h.isLocalDiffeomorph.contMDiff ho (IsBandModel.lift G p))
    (IsBandModel.preserves_lift h.contMDiff p)
    (((h.isLocalDiffeomorph.contMDiff _).mdifferentiableAt (by simp)).prodMap'
      mdifferentiableAt_id) (IsBandModel.hasMFDerivAt_lift h.contMDiff p).mdifferentiableAt

/-- A move in a ball goes to a move in a ball. -/
theorem isBallMove (h : IsRise e G) (ho : o₀.Preserves o e) {κ : Type*}
    {W : κ → FramedWeb (𝓡∂ 2) B n} {A : κ → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : κ → Set (EuclideanSpace ℝ (Fin 3))} (hW : FramedWeb.IsBallMove o₀ W A V) :
    FramedWeb.IsBallMove o (fun i => h.isPushMap.pushWeb (W i)) A V := by
  obtain ⟨φ, ⟨hφ, hpres, hφi⟩, hpic, hag⟩ := hW
  refine ⟨riseMap e G ∘ φ, ⟨h.isPushMap.contMDiff.comp hφ, fun q => ?_,
    h.isPushMap.injective.comp_injOn hφi⟩, fun i => h.isPushMap.hasPicture
      (hφ.mdifferentiable (by simp)) (fun _ _ => .refl _ _) (hpic i), fun i j => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := φ) (g := riseMap e G) (h.preserves ho (φ q))
      (hpres q) (h.isPushMap.mdifferentiableAt _) ((hφ q).mdifferentiableAt (by simp))
  · rw [image_comp]
    exact h.isPushMap.agreeOutside (hag i j)

/-- A move at a wall goes to a move at a wall if the numbers are constant near the half-disc. -/
theorem isWallMove (h : IsRise e G) (ho : o₀.Preserves o e) {κ : Type*}
    {W : κ → FramedWeb (𝓡∂ 2) B n} {ψ : EuclideanHalfSpace 2 → B} {f : ℝ → ℝ}
    {A : κ → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : κ → Set (EuclideanHalfSpace 2 × ℝ)} {T : κ → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (hψ : IsOrientedHalfDisc o₀ ψ) (hf : IsHeightChange f)
    (hpic : ∀ i, (W i).HasPicture (Prod.map ψ f) standardHalfBall (A i) (V i) (T i))
    (hag : ∀ i j, FramedWeb.AgreeOutside (Prod.map ψ f '' standardHalfBall) (W i) (W j))
    (hno : ∀ i, NoEndBetween (𝓡∂ 2) ((W i).carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      {(ψ 0, f (-1))} {(ψ 0, f 1)}) {c : ℝ}
    (hc : ∀ z ∈ standardHalfDisc, ∀ᶠ y in 𝓝 (ψ z), G y = c) :
    FramedWeb.IsWallMove o (fun i => h.isPushMap.pushWeb (W i)) A V T := by
  obtain ⟨hψ, hpres, hinj, hbd⟩ := hψ
  obtain ⟨hf, hf'⟩ := hf
  have hΓ := h.isPushMap
  let f' : ℝ → ℝ := fun s => Real.arctan (f s) + c
  have heq : ∀ q ∈ standardHalfBall, Prod.map (e ∘ ψ) f' =ᶠ[𝓝 q] riseMap e G ∘ Prod.map ψ f := by
    intro q hq
    filter_upwards [((hψ.continuous.comp continuous_fst).continuousAt (x := q)).eventually
      (hc q.1 hq.1)] with z hz
    exact Prod.ext rfl (congrArg (Real.arctan (f z.2) + ·) hz.symm)
  have himg : Prod.map (e ∘ ψ) f' '' standardHalfBall =
      riseMap e G '' (Prod.map ψ f '' standardHalfBall) := by
    rw [image_image]
    exact image_congr fun q hq => (heq q hq).self_of_nhds
  refine ⟨e ∘ ψ, f', ⟨h.isLocalDiffeomorph.contMDiff.comp hψ, fun z => ?_,
    h.injective.comp_injOn hinj, fun z => (h.mem_boundary_iff _).trans (hbd z)⟩,
    ⟨(Real.contDiff_arctan.comp hf).add contDiff_const, fun s => ?_⟩,
    fun i => hΓ.hasPicture (((hψ.comp contMDiff_fst).prodMk
      (hf.contMDiff.comp contMDiff_snd)).mdifferentiable (by simp)) heq (hpic i),
    fun i j => ?_, fun i => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := ψ) (g := e) (ho (ψ z)) (hpres z)
      ((h.isLocalDiffeomorph.contMDiff _).mdifferentiableAt (by simp))
      ((hψ z).mdifferentiableAt (by simp))
  · have hd : HasDerivAt f' (1 / (1 + f s ^ 2) * deriv f s) s :=
      ((Real.hasDerivAt_arctan (f s)).comp s
        (hf.differentiable (by simp) s).hasDerivAt).add_const c
    rw [hd.deriv]
    exact mul_pos (by positivity) (hf' s)
  · rw [himg]
    exact hΓ.agreeOutside (hag i j)
  · rintro _ ⟨hp, hpB⟩ hpb hpw q hq q' hq'
    rw [IsPushMap.pushWeb_carrier] at hp
    obtain ⟨p, hpW, rfl⟩ := hp
    have hpB' : p ∉ Prod.map ψ f '' standardHalfBall :=
      fun h => hpB (himg ▸ mem_image_of_mem _ h)
    have hpbd : p.1 ∈ (𝓡∂ 2).boundary B := (hΓ.boundary_iff p).1 hpb
    rw [mem_singleton_iff] at hq hq'
    subst hq hq'
    rintro ⟨h1, h2⟩
    change Real.arctan (f (-1)) + c ≤ Real.arctan p.2 + G p.1 at h1
    change Real.arctan p.2 + G p.1 ≤ Real.arctan (f 1) + c at h2
    have h0 : G (ψ 0) = c := (hc 0 fun k => by show |(0 : ℝ)| ≤ 3; norm_num).self_of_nhds
    have ha := Real.neg_pi_div_two_lt_arctan p.2
    have ha' := Real.arctan_lt_pi_div_two p.2
    have hb := Real.neg_pi_div_two_lt_arctan (f (-1))
    have hb' := Real.arctan_lt_pi_div_two (f 1)
    obtain ⟨h3, h4⟩ := h.separated _ hpbd _ ((hbd 0).2 rfl) hpw
      (abs_lt.2 ⟨by rw [h0]; linarith, by rw [h0]; linarith⟩)
    rw [h4, h0] at h1 h2
    exact hno i p ⟨hpW, hpB'⟩ hpbd h3 _ rfl _ rfl
      ⟨Real.arctan_strictMono.le_iff_le.1 (by linarith),
        Real.arctan_strictMono.le_iff_le.1 (by linarith)⟩

/-- The image of a web depends only on the numbers on the walls. -/
theorem isotopic_pushWeb (h : IsRise e G) {G' : B → ℝ} (h' : IsRise e G')
    (hb : ∀ x ∈ (𝓡∂ 2).boundary B, G' x = G x) (W : FramedWeb (𝓡∂ 2) B n) :
    (h.isPushMap.pushWeb W).Isotopic (h'.isPushMap.pushWeb W) := by
  have h1 := isotopic_pushWeb_of_family (Ψ := fun u => riseMap e fun x => (1 - u) * G x + u * G' x)
    ((h.isLocalDiffeomorph.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      ((Real.contDiff_arctan.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)).add
        (((contMDiff_const.sub contMDiff_fst).mul (h.contMDiff.comp
          (contMDiff_fst.comp contMDiff_snd))).add
            (contMDiff_fst.mul (h'.contMDiff.comp (contMDiff_fst.comp contMDiff_snd))))))
    (fun u _ => (h.congr ((contMDiff_const.mul h.contMDiff).add (contMDiff_const.mul h'.contMDiff))
      fun x hx => by
        show (1 - u) * G x + u * G' x = G x
        rw [hb x hx]
        ring).isPushMap) W
  convert h1 using 2 <;> simp

/-- **The linear map of the skein algebras.**  It exists if for every half-disc at a wall there are
numbers with the same values on the walls that are constant near it. -/
theorem exists_linearMap {R : Type*} [CommRing R] {v : Rˣ} (h : IsRise e G)
    (ho : o₀.Preserves o e) (hloc : ∀ ψ, IsOrientedHalfDisc o₀ ψ → ∃ (G' : B → ℝ) (c : ℝ),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G' ∧ (∀ x ∈ (𝓡∂ 2).boundary B, G' x = G x) ∧
        ∀ z ∈ standardHalfDisc, ∀ᶠ y in 𝓝 (ψ z), G' y = c) :
    ∃ L : StatedSLnSkein n o₀ R v →ₗ[R] StatedSLnSkein n o R v,
      ∀ W, L (StatedSLnSkein.mk o₀ R v W) =
        StatedSLnSkein.mk o R v (h.isPushMap.pushWeb W) := by
  refine StatedSLnSkein.exists_linearMap_of_invariant _ (fun W W' hW =>
    StatedSLnSkein.mk_eq_of_isotopic (h.isPushMap.pushWeb_isotopic hW)) fun c hc => ?_
  obtain ⟨κ, -, W, -, ⟨A, V, hW, hΦ⟩ | ⟨A, V, U, ⟨ψ, f, hψ, hf, hpic, hag, hno⟩, hΦ⟩⟩ :=
    FurtherTheory.CornerGeneration.exists_isMove_of_mem_relators (𝓡∂ 2) hc
  · exact FurtherTheory.CornerGeneration.sum_smul_eq_zero h.isPushMap.pushWeb LinearMap.id
      (hΦ _ (h.isBallMove ho hW)) fun _ _ => rfl
  · obtain ⟨G', c', hG', hb, hc'⟩ := hloc ψ hψ
    have h' := h.congr hG' hb
    exact FurtherTheory.CornerGeneration.sum_smul_eq_zero h'.isPushMap.pushWeb LinearMap.id
      (hΦ _ (h'.isWallMove ho hψ hf hpic hag hno hc')) fun W _ =>
        StatedSLnSkein.mk_eq_of_isotopic (h.isotopic_pushWeb h' hb W)

end IsRise

end FurtherTheorems.SLnInjective
