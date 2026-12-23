import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Degenerations
import Canon.Published.KnottedSurface.CriticalOverCritical
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Two critical points one over the other, by equations and by jets

A surface in 4-space degenerates when two critical points of the time occur at the same time and
over the same point of the frame. `Canon.SurfaceDegeneration.criticalOverCritical` is a system of
seven equations on parametrisations of the surface, and
`Published.KnottedSurface.criticalOverCritical` is a set of pairs of jets of maps from a surface.
Here the 4-space is `ℝ³ × ℝ`, the time is its last coordinate, and a frame is seen along the third
coordinate of `ℝ³`.

## Main results

* `Published.Links.CriticalOverCritical.eqs_eq_zero_iff`: the seven equations.
* `Published.Links.CriticalOverCritical.occursIn_iff`: an immersed surface without
  self-intersections has a solution of the system exactly when it has a pair of jets in the set.
* `Published.Links.CriticalOverCritical.exists_immersion`: every set that is covered by
  parametrisations is such a surface.
-/

noncomputable section

open Canon Function Manifold Set
open scoped ContDiff Manifold Topology

namespace Published.Links.CriticalOverCritical

/-- The projection of `ℝ³ × ℝ` to the plane of the frames: the first two coordinates of `ℝ³`. -/
def plane : SpaceTime →L[ℝ] ℝ × ℝ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)

/-- The time coordinate of `ℝ³ × ℝ`. -/
def time : SpaceTime →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ

/-- The seven equations of `Canon.SurfaceDegeneration.criticalOverCritical` on the values and the
derivatives of two parametrisations: both times are critical and equal, and the two points have the
same projection to the plane of the frames. -/
theorem eqs_eq_zero_iff (z : Fin 0 → ℝ) (J : Fin 2 → Fin 7 → SpaceTime) :
    (∀ r, SurfaceDegeneration.criticalOverCritical.eqs z r J = 0) ↔
      (∀ l, time (J l 1) = 0 ∧ time (J l 2) = 0) ∧ time (J 0 0) = time (J 1 0) ∧
        plane (J 0 0) = plane (J 1 0) := by
  simp [SurfaceDegeneration.criticalOverCritical, Fin.forall_fin_succ, time, plane, sub_eq_zero]
  tauto

/-- The first entries of the jet of a parametrisation at the parameter `u`: its value and its two
partial derivatives. -/
theorem surfaceJet_bendPlane_straightShape (f : ℝ × ℝ → SpaceTime) (u : ℝ × ℝ) :
    surfaceJet (fun y => f (bendPlane u straightShape y)) 0 = f u ∧
      surfaceJet (fun y => f (bendPlane u straightShape y)) 1 = fderiv ℝ f u (0, 1) ∧
        surfaceJet (fun y => f (bendPlane u straightShape y)) 2 = fderiv ℝ f u (1, 0) := by
  have h : bendPlane u straightShape = fun y => u + y := by
    funext y
    simp [bendPlane, straightShape, Prod.ext_iff]
  have h' : fderiv ℝ (fun y => f (u + y)) 0 = fderiv ℝ f u := by
    rw [fderiv_comp_add_left, add_zero]
  rw [h]
  exact ⟨by simp [surfaceJet], by simp [surfaceJet, partialParam, h'],
    by simp [surfaceJet, partialTime, h']⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Let `F` be an immersion of a surface whose values near `x` lie in `A`, and `θ` a parametrisation
of `A` near `F x`. The time is critical for `F` at `x` exactly when it is critical for `θ` at the
parameter of `F x`. -/
theorem time_comp_mfderiv_eq_zero_iff (hE : Module.finrank ℝ E = 2) {A : Set SpaceTime}
    (θ : SurfaceChart A) {F : M → SpaceTime} {x : M} (hF : MDifferentiableAt I 𝓘(ℝ, SpaceTime) F x)
    (hinj : Injective (mfderiv I 𝓘(ℝ, SpaceTime) F x)) (hA : ∀ᶠ y in 𝓝 x, F y ∈ A)
    (hx : F x ∈ θ.source) :
    time ∘L (mfderiv I 𝓘(ℝ, SpaceTime) F x : E →L[ℝ] SpaceTime) = 0 ↔
      time ∘L fderiv ℝ θ.toFun (θ.inv (F x)) = 0 := by
  have hdom := (θ.right_inv _ hx hA.self_of_nhds).1
  have hinv : MDifferentiableAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, ℝ × ℝ) θ.inv (F x) :=
    ((θ.contDiffAt_inv hx).differentiableAt (by simp)).mdifferentiableAt
  have hfun : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, SpaceTime) θ.toFun ((θ.inv ∘ F) x) :=
    ((θ.contDiffAt_toFun hdom).differentiableAt (by simp)).mdifferentiableAt
  have he : F =ᶠ[𝓝 x] θ.toFun ∘ (θ.inv ∘ F) := by
    filter_upwards [hA, hF.continuousAt.eventually (θ.isOpen_source.mem_nhds hx)] with y hy hy'
    exact (θ.right_inv _ hy' hy).2.symm
  set D : E →L[ℝ] ℝ × ℝ := mfderiv I 𝓘(ℝ, ℝ × ℝ) (θ.inv ∘ F) x with hD
  have hd : (mfderiv I 𝓘(ℝ, SpaceTime) F x : E →L[ℝ] SpaceTime) =
      fderiv ℝ θ.toFun (θ.inv (F x)) ∘L D := by
    have h := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, SpaceTime))
    rw [mfderiv_comp x hfun (hinv.comp x hF), mfderiv_eq_fderiv] at h
    exact h
  have hDinj : Injective D := by
    have h : Injective (fderiv ℝ θ.toFun (θ.inv (F x)) ∘ D) := by
      rw [← ContinuousLinearMap.coe_comp, ← hd]
      exact hinj
    exact h.of_comp
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hDsurj : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [hE])).1 hDinj
  rw [hd]
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h =>
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun h (D v)⟩
  obtain ⟨w, rfl⟩ := hDsurj v
  exact DFunLike.congr_fun h w

/-- A linear form on the plane is zero when it is zero on the two axes. -/
theorem comp_eq_zero_iff (L : ℝ × ℝ →L[ℝ] SpaceTime) :
    time ∘L L = 0 ↔ time (L (0, 1)) = 0 ∧ time (L (1, 0)) = 0 := by
  refine ⟨fun h => ⟨DFunLike.congr_fun h _, DFunLike.congr_fun h _⟩, fun h => ?_⟩
  ext
  · simpa using h.2
  · simpa using h.1

/-- **Two critical points one over the other.** Let `F` be an immersion without self-intersections
of a surface `M` in `ℝ³ × ℝ`, whose image consists of the points of a set `A` with times between `0`
and `1`, and let the parametrisations `θ` cover these points. The system
`Canon.SurfaceDegeneration.criticalOverCritical` has a solution on them exactly when the pair of
jets of `F` at some two points of `M` belongs to `Published.KnottedSurface.criticalOverCritical`. -/
theorem occursIn_iff (hE : Module.finrank ℝ E = 2) {A : Set SpaceTime} {ι : Type*}
    (θ : ι → SurfaceChart A) (hθ : ∀ p ∈ A, p.2 ∈ Ioo (0 : ℝ) 1 → ∃ i, p ∈ (θ i).source)
    (F : C^∞⟮I, M; 𝓘(ℝ, SpaceTime), SpaceTime⟯) (hF : Injective F)
    (hF' : ∀ x, Injective (mfderiv I 𝓘(ℝ, SpaceTime) F x))
    (hA : range F = {p ∈ A | p.2 ∈ Ioo (0 : ℝ) 1}) :
    SurfaceDegeneration.criticalOverCritical.OccursIn θ ↔
      ∃ x : Fin 2 ↪ M, multijet I 𝓘(ℝ, SpaceTime) (fun _ : Fin 2 => 1) F x ∈
        Published.KnottedSurface.criticalOverCritical I M plane time := by
  have hmem (x : M) : F x ∈ A ∧ (F x).2 ∈ Ioo (0 : ℝ) 1 := hA.subset (mem_range_self x)
  have key (x : M) (i : ι) (hx : F x ∈ (θ i).source) :
      time ∘L (mfderiv I 𝓘(ℝ, SpaceTime) F x : E →L[ℝ] SpaceTime) = 0 ↔
        time (fderiv ℝ (θ i).toFun ((θ i).inv (F x)) (0, 1)) = 0 ∧
          time (fderiv ℝ (θ i).toFun ((θ i).inv (F x)) (1, 0)) = 0 := by
    rw [time_comp_mfderiv_eq_zero_iff hE (θ i) (F.contMDiff.mdifferentiableAt (by simp)) (hF' x)
      (Filter.Eventually.of_forall fun y => (hmem y).1) hx, comp_eq_zero_iff]
  have hjet (x : Fin 2 ↪ M) : multijet I 𝓘(ℝ, SpaceTime) (fun _ : Fin 2 => 1) F x ∈
      Published.KnottedSurface.criticalOverCritical I M plane time ↔
        (∀ l, time ∘L (mfderiv I 𝓘(ℝ, SpaceTime) F (x l) : E →L[ℝ] SpaceTime) = 0) ∧
          time (F (x 0)) = time (F (x 1)) ∧ plane (F (x 0)) = plane (F (x 1)) := Iff.rfl
  have heqs (i : Fin 2 → ι) (u : Fin 2 → ℝ × ℝ) (z : Fin 0 → ℝ) :
      (∀ r, SurfaceDegeneration.criticalOverCritical.eqs z r (fun l => surfaceJet fun y =>
        (θ (i l)).toFun (bendPlane (u l)
          (SurfaceDegeneration.criticalOverCritical.shape z l) y)) = 0) ↔
        (∀ l, time (fderiv ℝ (θ (i l)).toFun (u l) (0, 1)) = 0 ∧
          time (fderiv ℝ (θ (i l)).toFun (u l) (1, 0)) = 0) ∧
          time ((θ (i 0)).toFun (u 0)) = time ((θ (i 1)).toFun (u 1)) ∧
            plane ((θ (i 0)).toFun (u 0)) = plane ((θ (i 1)).toFun (u 1)) := by
    have h (l : Fin 2) := surfaceJet_bendPlane_straightShape (θ (i l)).toFun (u l)
    rw [eqs_eq_zero_iff]
    change (∀ l, time (surfaceJet (fun y => (θ (i l)).toFun (bendPlane (u l) straightShape y)) 1) =
      0 ∧ time (surfaceJet (fun y => (θ (i l)).toFun (bendPlane (u l) straightShape y)) 2) = 0) ∧
        time (surfaceJet (fun y => (θ (i 0)).toFun (bendPlane (u 0) straightShape y)) 0) =
          time (surfaceJet (fun y => (θ (i 1)).toFun (bendPlane (u 1) straightShape y)) 0) ∧
        plane (surfaceJet (fun y => (θ (i 0)).toFun (bendPlane (u 0) straightShape y)) 0) =
          plane (surfaceJet (fun y => (θ (i 1)).toFun (bendPlane (u 1) straightShape y)) 0) ↔ _
    simp only [(h _).1, (h _).2.1, (h _).2.2]
  constructor
  · rintro ⟨i, u, z, hu, hne, hz⟩
    have hp (l : Fin 2) : ∃ x, F x = (θ (i l)).toFun (u l) :=
      hA.superset ((θ (i l)).mapsTo _ (hu l)).2
    choose x hx using hp
    refine ⟨⟨x, fun l l' h => hne (by simp only [← hx, h])⟩, (hjet _).2 ?_⟩
    obtain ⟨h1, h2, h3⟩ := (heqs i u z).1 hz
    refine ⟨fun l => (key (x l) (i l) ?_).2 ?_, ?_, ?_⟩
    · rw [hx]
      exact ((θ (i l)).mapsTo _ (hu l)).1
    · rw [hx, (θ (i l)).left_inv _ (hu l)]
      exact h1 l
    · exact (congrArg time (hx 0)).trans (h2.trans (congrArg time (hx 1)).symm)
    · exact (congrArg plane (hx 0)).trans (h3.trans (congrArg plane (hx 1)).symm)
  · rintro ⟨x, h⟩
    obtain ⟨h1, h2, h3⟩ := (hjet x).1 h
    choose i hi using fun l => hθ _ (hmem (x l)).1 (hmem (x l)).2
    have hr (l : Fin 2) := (θ (i l)).right_inv _ (hi l) (hmem (x l)).1
    refine ⟨i, fun l => (θ (i l)).inv (F (x l)), ![], fun l => (hr l).1, fun l l' h => ?_,
      (heqs i _ _).2 ⟨fun l => (key (x l) (i l) (hi l)).1 (h1 l), ?_, ?_⟩⟩
    · exact x.injective (hF (by simpa only [(hr _).2] using h))
    · rw [(hr 0).2, (hr 1).2, h2]
    · rw [(hr 0).2, (hr 1).2, h3]

section Immersion

variable {A : Set SpaceTime}

/-- The chart of the inner points of `A` that a parametrisation gives.  The point `p` is the value
at the other parameters. -/
def innerChart (θ : SurfaceChart A) (p : {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1}) :
    OpenPartialHomeomorph {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1} (ℝ × ℝ) where
  toFun q := θ.inv q
  invFun u := open Classical in if h : u ∈ θ.dom then ⟨θ.toFun u, (θ.mapsTo u h).2⟩ else p
  source := {q | q.1 ∈ θ.source}
  target := θ.dom
  map_source' q hq := (θ.right_inv q hq q.2.1).1
  map_target' u hu := by
    rw [dif_pos hu]
    exact (θ.mapsTo u hu).1
  left_inv' q hq := by
    have h := θ.right_inv q hq q.2.1
    rw [dif_pos h.1]
    exact Subtype.ext h.2
  right_inv' u hu := by
    rw [dif_pos hu]
    exact θ.left_inv u hu
  open_source := θ.isOpen_source.preimage continuous_subtype_val
  open_target := θ.isOpen_dom
  continuousOn_toFun := θ.contDiffOn_inv.continuousOn.comp continuous_subtype_val.continuousOn
    fun _ h => h
  continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (θ.contDiffOn_toFun.continuousOn.congr fun u hu => by simp [dif_pos hu])

/-- On its parameters the inverse of the chart is the parametrisation. -/
theorem coe_innerChart_symm (θ : SurfaceChart A) (p : {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1})
    {u : ℝ × ℝ} (hu : u ∈ θ.dom) : ((innerChart θ p).symm u : SpaceTime) = θ.toFun u :=
  congrArg Subtype.val (dif_pos hu)

/-- The inner points of a set that is covered by parametrisations are the image of an immersion of a
surface without self-intersections. -/
theorem exists_immersion {ι : Type*} (θ : ι → SurfaceChart A)
    (hθ : ∀ p ∈ A, p.2 ∈ Ioo (0 : ℝ) 1 → ∃ i, p ∈ (θ i).source) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (ℝ × ℝ) M)
      (_ : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M)
      (F : C^∞⟮𝓘(ℝ, ℝ × ℝ), M; 𝓘(ℝ, SpaceTime), SpaceTime⟯), Injective F ∧
        (∀ x, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, SpaceTime) F x)) ∧
          range F = {p ∈ A | p.2 ∈ Ioo (0 : ℝ) 1} := by
  choose i hi using fun p : {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1} => hθ p p.2.1 p.2.2
  let c : ChartedSpace (ℝ × ℝ) {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
    { atlas := range fun q : ι × {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1} => innerChart (θ q.1) q.2
      chartAt := fun p => innerChart (θ (i p)) p
      mem_chart_source := hi
      chart_mem_atlas := fun p => ⟨(i p, p), rfl⟩ }
  have hm : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1} := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨⟨j, p⟩, rfl⟩ ⟨⟨k, q⟩, rfl⟩
    have h : ContDiffOn ℝ ∞ ((θ k).inv ∘ (θ j).toFun)
        ((θ j).dom ∩ (θ j).toFun ⁻¹' (θ k).source) :=
      (θ k).contDiffOn_inv.comp ((θ j).contDiffOn_toFun.mono inter_subset_left) fun _ h => h.2
    refine h.congr_mono (fun u hu => ?_) fun u hu => ?_
    · exact congrArg (θ k).inv (coe_innerChart_symm (θ j) p hu.1.1)
    · exact ⟨hu.1.1, (coe_innerChart_symm (θ j) p hu.1.1).subst (motive := (· ∈ (θ k).source))
        hu.1.2⟩
  have hnear (p : {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1}) :
      (fun u => ((innerChart (θ (i p)) p).symm u : SpaceTime)) =ᶠ[𝓝 ((θ (i p)).inv p)]
        (θ (i p)).toFun :=
    Filter.eventually_of_mem ((θ (i p)).isOpen_dom.mem_nhds ((θ (i p)).right_inv p (hi p) p.2.1).1)
      fun u hu => coe_innerChart_symm _ _ hu
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, SpaceTime) ∞
      (Subtype.val : {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1} → SpaceTime) := fun p => by
    refine contMDiffAt_iff.2 ⟨continuous_subtype_val.continuousAt, ?_⟩
    exact (((θ (i p)).contDiffAt_toFun ((θ (i p)).right_inv p (hi p) p.2.1).1).congr_of_eventuallyEq
      (hnear p)).contDiffWithinAt
  refine ⟨_, _, c, hm, ⟨Subtype.val, hF⟩, Subtype.val_injective, fun p => ?_, Subtype.range_val⟩
  have h : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, SpaceTime)
      (Subtype.val : {p // p ∈ A ∧ p.2 ∈ Ioo (0 : ℝ) 1} → SpaceTime) p : ℝ × ℝ →L[ℝ] SpaceTime) =
        fderiv ℝ (θ (i p)).toFun ((θ (i p)).inv p) := by
    rw [((hF p).mdifferentiableAt (by simp)).mfderiv]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact (hnear p).fderiv_eq
  intro v w hvw
  refine (θ (i p)).injective_fderiv ((θ (i p)).right_inv p (hi p) p.2.1).1 ?_
  rw [← h]
  exact hvw

end Immersion

end Published.Links.CriticalOverCritical

end
