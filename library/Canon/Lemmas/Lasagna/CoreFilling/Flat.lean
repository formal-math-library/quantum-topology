/-
Surfaces with the points of flat cores.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Cores
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Lasagna.UnitBall.Straight
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Surfaces with the points of flat cores

A surface whose points are those of the flat discs of a handle chart is parametrised by the plane
coordinate of the discs.  If it is that of a filling whose ball is `g (r B)`, its positive bases
are those of the discs: they are at the crossed sphere and the discs are connected.

## Main results

* `Lasagna.HandleChart.exists_flat_parametrization`: the plane coordinate of such a surface.
* `Lasagna.HandleChart.IsCores.frames_eq`: its positive bases.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable (H : HandleChart o g η T) {r : ℝ}

/-- The coordinates of a disc with the orientation of its strand are linear coordinates. -/
theorem exists_coreLift_inverse (hr : r < 2) (a : Strand k) :
    ∃ Li : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ y, Li (coreLift r a y) = y) ∧ ∀ w, coreLift r a (Li w) = w := by
  have hb : Bijective (coreLift r a) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, exists_coreLift_eq hr a⟩
    have h := congrArg norm hy
    rw [norm_coreLift hr, norm_zero, mul_eq_zero, norm_eq_zero] at h
    exact h.resolve_left (by linarith)
  let e := (LinearEquiv.ofBijective (coreLift r a).toLinearMap hb).toContinuousLinearEquiv
  exact ⟨e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

/-- **The plane coordinate** of a surface with the points of the flat discs. -/
theorem exists_flat_parametrization (hr : r ∈ Ioo (0 : ℝ) 1) {S : Surface (𝓡∂ 4) W}
    (hS : S.carrier = H.coreCarrier k r) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 2) X) (_ : IsManifold (𝓡∂ 2) ∞ X)
      (oX : Manifold.Orientation (𝓡∂ 2) X) (ι : X → W) (ν : X → TangentBundle (𝓡∂ 4) W)
      (idx : X → Strand k) (φ : X → EuclideanSpace ℝ (Fin 2)),
      (Injective ι ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 4).tangent ∞ ν ∧ (∀ s, (ν s).proj = ι s) ∧
        (∀ s (v : TangentSpace (𝓡∂ 2) s), ν s ≠ ⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s v⟩) ∧
        S.frames = {p | ∃ (s : X) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
          b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s) ∧
          p = (⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 1)⟩)} ∧
        S.normal = range ν) ∧
      IsLocallyConstant idx ∧ ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ ∧
      (∀ s, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) φ s)) ∧
      (∀ s, ‖φ s‖ ≤ 1 ∧ ι s = H (idx s).1 (coreLift r (idx s) (φ s), (idx s).point)) ∧
      (∀ s v, (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s v : EuclideanSpace ℝ (Fin 4)) =
        (H.push (idx s).1 (coreLift r (idx s) (φ s), (idx s).point)
          (coreLift r (idx s) (mvfderiv (𝓡∂ 2) φ s v), 0)).snd) ∧
      ∀ a : Strand k, (∀ y, ‖y‖ ≤ 1 → ∃ s, idx s = a ∧ φ s = y) ∧
        InjOn φ {s | idx s = a} ∧ IsPreconnected {s | idx s = a} := by
  classical
  obtain ⟨X, _, _, _, _, _, oX, ι, ν, hι, hιi, hιd, hν, hνp, hνn, hSc, -, hSf, hSn⟩ :=
    S.exists_parametrization'
  have hr2 : r < 2 := by linarith [hr.2]
  have hR : (0 : ℝ) < 2 - r := by linarith
  -- the disc of every point
  have hex : ∀ s, ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r ∧ ι s = H a.1 (w, a.point) := fun s => by
    have : ι s ∈ H.coreCarrier k r := hS ▸ hSc ▸ mem_range_self s
    exact this
  choose idx w hw hιw using hex
  have hdom : ∀ (a : Strand k) (u : ℂ), ‖u‖ ≤ 2 - r → (u, a.point) ∈ handleDomain := fun a u hu =>
    mem_handleDomain (by linarith [hr.1]) a.norm_point_lt
  have huniq : ∀ s (a : Strand k) (u : ℂ), ‖u‖ ≤ 2 - r → ι s = H a.1 (u, a.point) →
      idx s = a ∧ w s = u := fun s a u hu e => by
    obtain ⟨h1, h2⟩ := H.injective' _ _ _ (hdom _ _ (hw s)) _ (hdom _ _ hu)
      ((hιw s).symm.trans e)
    exact ⟨Strand.point_injective h1 (congrArg Prod.snd h2), congrArg Prod.fst h2⟩
  let sheet : Strand k → Set W := fun a =>
    (fun u => H a.1 (u, a.point)) '' closedBall (0 : ℂ) (2 - r)
  have hsheet : ∀ a, IsClosed (sheet a) := fun a => by
    refine ((isCompact_closedBall _ _).image_of_continuousOn ?_).isClosed
    exact (H.contMDiffOn a.1).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun u hu => hdom a u (mem_closedBall_zero_iff.1 hu)
  have hidx : ∀ a s, idx s = a ↔ ι s ∈ sheet a := fun a s =>
    ⟨fun e => e ▸ ⟨w s, mem_closedBall_zero_iff.2 (hw s), (hιw s).symm⟩,
      fun ⟨u, hu, e⟩ => (huniq s a u (mem_closedBall_zero_iff.1 hu) e.symm).1⟩
  have hlc : IsLocallyConstant idx := by
    refine (IsLocallyConstant.iff_isOpen_fiber (f := idx)).2 fun a => ?_
    have : idx ⁻¹' {a} = (⋃ b ∈ {b | b ≠ a}, ι ⁻¹' sheet b)ᶜ := by
      ext s
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, exists_prop]
      refine ⟨fun e ⟨b, hb, hbs⟩ => hb (((hidx b s).2 hbs).symm.trans e), fun h => ?_⟩
      by_contra hne
      exact h ⟨idx s, hne, (hidx _ s).1 rfl⟩
    rw [this]
    exact ((Set.toFinite _).isClosed_biUnion fun b _ =>
      (hsheet b).preimage hι.continuous).isOpen_compl
  choose Li hLi hLi' using fun a : Strand k => exists_coreLift_inverse (r := r) hr2 a
  set φ : X → EuclideanSpace ℝ (Fin 2) := fun s => Li (idx s) (w s) with hφ
  have hφw : ∀ s, coreLift r (idx s) (φ s) = w s := fun s => hLi' _ _
  have : Nonempty W := ⟨g 0⟩
  -- the coordinate is smooth
  have hφs : ∀ s, ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ φ s ∧ ι =ᶠ[𝓝 s]
      (fun y => H (idx s).1 (coreLift r (idx s) y, (idx s).point)) ∘ φ := fun s => by
    set a := idx s
    have hev : ∀ᶠ s' in 𝓝 s, idx s' = a := (hlc.isOpen_fiber a).mem_nhds rfl
    refine ⟨?_, hev.mono fun s' hs' => ?_⟩
    · have hHi : InjOn (H a.1) handleDomain := fun x hx y hy e =>
        (H.injective' a.1 a.1 x hx y hy e).2
      have hd := Manifold.isLocalDiffeomorphAt_invFunOn isOpen_handleDomain hHi
        (hdom a _ (hw s)) (H.isLocalDiffeomorphAt' a.1 _ (hdom a _ (hw s)))
      have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) ∞ (invFunOn (H a.1) handleDomain ∘ ι) s :=
        hd.contMDiffAt.comp_of_eq (hι s) (hιw s)
      refine (((Li a).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).contMDiff.contMDiffAt.comp s
        h1).congr_of_eventuallyEq (hev.mono fun s' hs' => ?_)
      show Li (idx s') (w s') = Li a (invFunOn (H a.1) handleDomain (ι s')).1
      rw [hιw s', hs', hHi.leftInvOn_invFunOn (hdom a _ (hw s'))]
    · show ι s' = H a.1 (coreLift r a (φ s'), a.point)
      rw [← hs', hφw]
      exact hιw s'
  have hdι : ∀ s v, (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s v : EuclideanSpace ℝ (Fin 4)) =
      (H.push (idx s).1 (coreLift r (idx s) (φ s), (idx s).point)
        (coreLift r (idx s) (mvfderiv (𝓡∂ 2) φ s v), 0)).snd := fun s v => by
    set a := idx s
    have hq : ((coreLift r a (φ s), a.point) : ℂ × ℂ) ∈ handleDomain := by
      rw [hφw]
      exact hdom a _ (hw s)
    have hG : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ × ℂ)
        (fun y => (coreLift r a y, a.point)) (φ s) ((coreLift r a).prod 0) :=
      ((coreLift r a).hasFDerivAt.prodMk (hasFDerivAt_const a.point (φ s))).hasMFDerivAt
    rw [((((H.mdifferentiableAt a.1 hq).hasMFDerivAt.comp (φ s) hG).comp s
      ((hφs s).1.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
        (hφs s).2).mfderiv]
    rfl
  have hφd : ∀ s, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) φ s) := fun s => by
    have hi : Injective (mfderiv (𝓡∂ 2) (𝓡 2) φ s) := fun u v e => hιd s (by
      rw [hdι, hdι]
      have : (mvfderiv (𝓡∂ 2) φ s u) = mvfderiv (𝓡∂ 2) φ s v := e
      rw [this])
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡 2) φ s
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi⟩
  refine ⟨X, _, inferInstance, inferInstance, _, inferInstance, oX, ι, ν, idx, φ,
    ⟨hιi, hν, hνp, hνn, hSf, hSn⟩, hlc, fun s => (hφs s).1, hφd, fun s => ⟨?_, ?_⟩, hdι,
    fun a => ?_⟩
  · have h := norm_coreLift hr2 (idx s) (φ s)
    rw [hφw] at h
    nlinarith [hw s]
  · rw [hφw]
    exact hιw s
  have hinj : InjOn φ {s | idx s = a} := fun s hs s' hs' e => hιi (by
    rw [hιw, hιw, ← hφw s, ← hφw s', show idx s = a from hs, show idx s' = a from hs', e])
  have hsurj : ∀ y, ‖y‖ ≤ 1 → ∃ s, idx s = a ∧ φ s = y := fun y hy => by
    have hu : ‖coreLift r a y‖ ≤ 2 - r := by
      rw [norm_coreLift hr2]
      exact mul_le_of_le_one_right hR.le hy
    obtain ⟨s, hs⟩ : H a.1 (coreLift r a y, a.point) ∈ range ι := hSc ▸ hS ▸ ⟨a, _, hu, rfl⟩
    obtain ⟨h1, h2⟩ := huniq s a _ hu hs
    exact ⟨s, h1, by show Li (idx s) (w s) = y; rw [h1, h2, hLi]⟩
  refine ⟨hsurj, hinj, ?_⟩
  have hc : IsCompact {s | idx s = a} := (hlc.isClosed_fiber a).isCompact
  have : CompactSpace {s | idx s = a} := isCompact_iff_compactSpace.1 hc
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφs s).1.continuousAt
  let f : {s | idx s = a} → EuclideanSpace ℝ (Fin 2) := fun s => φ s
  have hf : Topology.IsEmbedding f := ((hφc.comp continuous_subtype_val).isClosedEmbedding
    fun s s' e => Subtype.ext (hinj s.2 s'.2 e)).isEmbedding
  have hrange : f '' univ = closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨s, -, rfl⟩
      have h := norm_coreLift hr2 (idx (s : X)) (φ s)
      rw [hφw] at h
      exact mem_closedBall_zero_iff.2 (by nlinarith [hw (s : X)])
    · intro hy
      obtain ⟨s, hs, e⟩ := hsurj y (mem_closedBall_zero_iff.1 hy)
      exact ⟨⟨s, hs⟩, trivial, e⟩
  have := hf.isInducing.isPreconnected_image.1
    (hrange ▸ (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected)
  simpa using this.image Subtype.val continuous_subtype_val.continuousOn

variable {H}

/-- **The positive bases.**  If the surface of a filling with the ball of a filling by flat cores
has their points, it has their positive bases. -/
theorem IsCores.frames_eq
    {C F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C)
    (hF : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p))
    (hS : F.surface.carrier = H.coreCarrier k r) :
    F.surface.frames = H.coreFrames k r := by
  have hr := hC.1
  obtain ⟨X, _, _, _, _, _, oX, ι, ν, idx, φ, ⟨hιi, -, -, -, hSf, -⟩, hlc, hφ, hφd, hφι, hdι,
    hfib⟩ := H.exists_flat_parametrization hr hS
  have hφ1 : ContMDiff (𝓡∂ 2) (𝓡 2) 1 φ := hφ.of_le (by simp)
  have hr2 : r < 2 := by linarith [hr.2]
  have h2 : (0 : ℝ) < (2 - r) ^ 2 := by nlinarith [hr.2]
  have hdom : ∀ s, ((coreLift r (idx s) (φ s), (idx s).point) : ℂ × ℂ) ∈ handleDomain := fun s =>
    mem_handleDomain (by
      rw [norm_coreLift hr2]
      nlinarith [(hφι s).1, hr.1, hr.2]) (idx s).norm_point_lt
  set oE : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) := Manifold.Orientation.euclidean 2
  set oC := oE.comap φ hφ1 hφd
  set P : Set X := {s | oX.PreservesAt oE φ s}
  have hPo : IsOpen P := isOpen_iff_mem_nhds.2 fun s hs => hs.eventually (hφ1 s)
  have hPc : IsOpen Pᶜ := isOpen_iff_mem_nhds.2 fun s hs => by
    filter_upwards [((oX.preservesAt_or_neg oE (hφd s)).resolve_left hs).eventually (hφ1 s)]
      with x hx hxP using hxP.not_neg hx
  -- every disc is rightly oriented at the sphere of the ball
  have hmeet : ∀ a : Strand k, ∃ s, idx s = a ∧ s ∈ P := by
    intro a
    obtain ⟨v, hv, hvp⟩ : ∃ v ∈ (cable T k).tangents, (v.proj : EuclideanSpace ℝ (Fin 4)) =
        (strandCurve T a 0 : EuclideanSpace ℝ (Fin 4)) :=
      ⟨_, ⟨a, 0, 1, one_pos, rfl⟩, rfl⟩
    obtain ⟨a₁, ha₁, hf₁⟩ := (F.crosses' 0).2.1 v hv
    obtain ⟨a₂, ha₂, hf₂⟩ := (C.crosses' 0).2.1 v hv
    set p : EuclideanSpace ℝ (Fin 4) := (v.proj : EuclideanSpace ℝ (Fin 4))
    have hpB : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := sphere_subset_closedBall v.proj.2
    have hbd : ∀ b : Ball o, MDifferentiableAt (𝓡 4) (𝓡∂ 4) b.toFun p := fun b => by
      obtain ⟨U, hU, hcU, hsm, -⟩ := b.exists_open'
      exact (hsm.contMDiffAt (hU.mem_nhds (hcU hpB))).mdifferentiableAt (by simp)
    -- the two balls have the same differential
    have hbeq : ∀ x : EuclideanSpace ℝ (Fin 4),
        tangentMap (𝓡 4) (𝓡∂ 4) (F.ball 0).toFun ⟨p, x⟩ =
          tangentMap (𝓡 4) (𝓡∂ 4) (C.ball 0).toFun ⟨p, x⟩ := fun x =>
      tangentMap_eq_of_eqOn_closedBall (fun q hq => (hF q hq).trans (hC.2.1 q hq).symm) hpB
        (hbd _) (hbd _)
    have hτ : ∀ b : Ball o, tangentMap (𝓡 3) (𝓡∂ 4) b.sphereMap v =
        tangentMap (𝓡 4) (𝓡∂ 4) b.toFun ⟨p, sphereVec v⟩ := fun b => by
      have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
      rw [show b.sphereMap = b.toFun ∘ Subtype.val from rfl,
        tangentMap_comp_at v (hbd b) ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _)]
      rfl
    rw [hτ] at hf₁ hf₂
    rw [hSf] at hf₁
    obtain ⟨s, b, hb, he₁⟩ := hf₁
    rw [hC.2.2.2.1] at hf₂
    obtain ⟨a', w, u₂, v₂, hw, hdet, he₂⟩ := hf₂
    have hy₁ := congrArg (fun q => q.2) he₁
    have hy₂ := congrArg (fun q => q.2) he₂
    have hsc : ι s = H a'.1 (w, a'.point) := by
      have := congrArg Bundle.TotalSpace.proj hy₁
      have h' := congrArg Bundle.TotalSpace.proj hy₂
      rw [← hbeq] at h'
      exact this.symm.trans h'
    obtain ⟨-, e'⟩ := H.injective' _ _ _ (hdom s) _
      (mem_handleDomain (by linarith [hr.1]) a'.norm_point_lt) ((hφι s).2.symm.trans hsc)
    have hi : idx s = a' := Strand.point_injective (H.injective' _ _ _ (hdom s) _
      (mem_handleDomain (by linarith [hr.1]) a'.norm_point_lt) ((hφι s).2.symm.trans hsc)).1
        (congrArg Prod.snd e')
    have ha' : a' = a := by
      have h' : (C.ball 0).toFun p = H a'.1 (w, a'.point) := congrArg Bundle.TotalSpace.proj hy₂
      rw [hC.2.1 p hpB, hvp] at h'
      have hap := H.apply_polar a.1 (ρ := 2 - r) (a.direction * 0) (by linarith [hr.2])
        (by linarith [hr.1]) a.norm_point_lt
      rw [sub_sub_cancel] at hap
      obtain ⟨h1, h3⟩ := H.injective' _ _ _ (mem_handleDomain (by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          linarith [hr.1]) a.norm_point_lt) _
        (mem_handleDomain (by linarith [hr.1]) a'.norm_point_lt) (hap.trans h')
      exact (Strand.point_injective h1 (congrArg Prod.snd h3)).symm
    refine ⟨s, hi.trans ha', ?_⟩
    subst hi
    obtain rfl : coreLift r (idx s) (φ s) = w := congrArg Prod.fst e'
    -- the vectors in the coordinates of the disc
    set D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡 4) (𝓡∂ 4) (C.ball 0).toFun p
    set Dh : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H (idx s).1) (coreLift r (idx s) (φ s), (idx s).point)
    have hDh : Injective Dh := H.mfderiv_injective _ (hdom s)
    have hDi : Injective D := fun x y e => by
      have := (C.ball 0).injOn_tangentMap (x₁ := ⟨p, x⟩) hpB (x₂ := ⟨p, y⟩) hpB
        (congrArg (Bundle.TotalSpace.mk ((C.ball 0).toFun p)) e)
      exact eq_of_heq (Bundle.TotalSpace.ext_iff.1 this).2
    set x₁ := mvfderiv (𝓡∂ 2) φ s (b 0)
    set y₁ := mvfderiv (𝓡∂ 2) φ s (b 1)
    have e11 : D a₁ = Dh (coreLift r (idx s) x₁, 0) := by
      refine Eq.trans ?_ (hdι s (b 0))
      refine ((congrArg (fun q : TangentBundle (𝓡∂ 4) W => (q.snd : EuclideanSpace ℝ (Fin 4)))
        (hbeq a₁)).symm.trans ?_ : _)
      exact congrArg (fun q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W =>
        (q.1.snd : EuclideanSpace ℝ (Fin 4))) he₁
    have e12 : D (sphereVec v) = Dh (coreLift r (idx s) y₁, 0) := by
      refine Eq.trans ?_ (hdι s (b 1))
      refine ((congrArg (fun q : TangentBundle (𝓡∂ 4) W => (q.snd : EuclideanSpace ℝ (Fin 4)))
        (hbeq (sphereVec v))).symm.trans ?_ : _)
      exact congrArg (fun q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W =>
        (q.2.snd : EuclideanSpace ℝ (Fin 4))) he₁
    have e21 : D a₂ = Dh (u₂, 0) := congrArg
      (fun q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W =>
        (q.1.snd : EuclideanSpace ℝ (Fin 4))) he₂
    have e22 : D (sphereVec v) = Dh (v₂, 0) := congrArg
      (fun q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W =>
        (q.2.snd : EuclideanSpace ℝ (Fin 4))) he₂
    obtain rfl : coreLift r (idx s) y₁ = v₂ :=
      congrArg Prod.fst (hDh (e12.symm.trans e22))
    obtain ⟨x₂, rfl⟩ := exists_coreLift_eq hr2 (idx s) u₂
    rw [det_coreLift, neg_lt_zero, mul_pos_iff_of_pos_left h2] at hdet
    have hinner : inner ℝ p (sphereVec v) = (0 : ℝ) := by
      have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
        (range_mvfderiv_subtypeVal (n := 3) v.proj ▸ ⟨_, rfl⟩)
    -- `x₁` in terms of `x₂` and `y₁`
    set d := x₂ 0 * y₁ 1 - x₂ 1 * y₁ 0
    set c := (x₁ 0 * y₁ 1 - x₁ 1 * y₁ 0) / d
    set e := (x₂ 0 * x₁ 1 - x₂ 1 * x₁ 0) / d
    have hx₁ : x₁ = c • x₂ + e • y₁ := by
      have hd0 : d ≠ 0 := hdet.ne'
      ext i
      fin_cases i <;> simp [c, e] <;> field_simp <;> simp only [d] <;> ring
    have hrel : a₁ = c • a₂ + e • sphereVec v := hDi (by
      rw [map_add, map_smul, map_smul, e11, e21, e22, ← map_smul, ← map_smul, ← map_add, hx₁]
      simp)
    have hc : 0 < c := by
      have h := congrArg (fun x => inner ℝ p x) hrel
      simp only [inner_add_right, inner_smul_right, hinner, mul_zero, add_zero] at h
      have h1 : 0 < inner ℝ p a₁ := by rwa [real_inner_comm]
      have h2 : 0 < inner ℝ p a₂ := by rwa [real_inner_comm]
      rw [h] at h1
      exact (mul_pos_iff_of_pos_right h2).1 h1
    have hdet₁ : 0 < x₁ 0 * y₁ 1 - x₁ 1 * y₁ 0 := by
      have := mul_pos hc hdet
      rwa [div_mul_cancel₀ _ hdet.ne'] at this
    have hpos := (Manifold.Orientation.comap_plane_basis_iff hφ1 hφd s b).2 hdet₁
    rw [hb] at hpos
    have hes : oX.toFun s = oC.toFun s := (_root_.Orientation.reindex ℝ _ _).injective hpos
    obtain ⟨A, hA, hA'⟩ := Manifold.Orientation.preserves_comap oE φ hφ1 hφd s
    exact ⟨A, hA, by rw [hes]; exact hA'⟩
  -- so everywhere
  have hall : oX = oC := by
    refine Manifold.Orientation.eq_comap_of_preserves hφ1 hφd fun s => ?_
    obtain ⟨-, -, hpc⟩ := hfib (idx s)
    obtain ⟨s₀, hs₀, hs₀P⟩ := hmeet (idx s)
    exact (⟨isOpen_compl_iff.1 hPc, hPo⟩ : IsClopen P) |> fun hP =>
      hpc.subset_isClopen hP ⟨s₀, hs₀, hs₀P⟩ rfl
  subst hall
  rw [hSf]
  ext p
  constructor
  · rintro ⟨s, b, hb, rfl⟩
    refine ⟨idx s, coreLift r (idx s) (φ s), coreLift r (idx s) (mvfderiv (𝓡∂ 2) φ s (b 0)),
      coreLift r (idx s) (mvfderiv (𝓡∂ 2) φ s (b 1)), ?_, ?_, ?_⟩
    · rw [norm_coreLift hr2]
      exact mul_le_of_le_one_right (by linarith) (hφι s).1
    · rw [det_coreLift, neg_lt_zero, mul_pos_iff_of_pos_left h2]
      exact (Manifold.Orientation.comap_plane_basis_iff hφ1 hφd s b).1 hb
    · exact Prod.ext (Bundle.TotalSpace.ext (hφι s).2 (heq_of_eq (hdι s (b 0))))
        (Bundle.TotalSpace.ext (hφι s).2 (heq_of_eq (hdι s (b 1))))
  · rintro ⟨a, w, u, v, hw, hneg, rfl⟩
    obtain ⟨y, rfl⟩ := exists_coreLift_eq hr2 a w
    obtain ⟨u', rfl⟩ := exists_coreLift_eq hr2 a u
    obtain ⟨v', rfl⟩ := exists_coreLift_eq hr2 a v
    have hy : ‖y‖ ≤ 1 := by
      rw [norm_coreLift hr2] at hw
      nlinarith [norm_nonneg y, hr.2]
    rw [det_coreLift, neg_lt_zero, mul_pos_iff_of_pos_left h2] at hneg
    obtain ⟨s, rfl, rfl⟩ := (hfib a).1 y hy
    obtain ⟨b, hb, hb0, hb1⟩ := Manifold.Orientation.exists_comap_plane_basis hφ1 hφd s hneg
    refine ⟨s, b, hb, ?_⟩
    refine Prod.ext (Bundle.TotalSpace.ext (hφι s).2.symm (heq_of_eq ?_))
      (Bundle.TotalSpace.ext (hφι s).2.symm (heq_of_eq ?_))
    · rw [← hb0]; exact (hdι s (b 0)).symm
    · rw [← hb1]; exact (hdι s (b 1)).symm

end HandleChart

end Lasagna

end
