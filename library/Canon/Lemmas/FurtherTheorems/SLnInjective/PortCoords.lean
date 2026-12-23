/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.StripFace

/-!
# Coordinates over a face near a port

At a port of a face a part of the thickened surface is read in the coordinates of the face.  The
places may depend on the distance from the edge, and the heights may be changed by a vertical shear.

## Main definitions

* `FurtherTheorems.SLnInjective.IsUpCoords`: coordinates in space which keep the upward direction.
* `FurtherTheorems.SLnInjective.portCoords`: the coordinates at a port.

## Main results

* `FurtherTheorems.SLnInjective.IsRefilled.mem_frames_heightShear_iff`: the picture of a sheared web.
* `FurtherTheorems.SLnInjective.HasWallLegs.mem_frames_iff_of_near`: the picture of the ends at a
  strip.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.FramedWeb Skein.WebPicture Surface Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Coordinates `G` of the thickened half-plane in space which keep the upward direction and are
injective on framed points. -/
structure IsUpCoords (G : ModelVec → Space) : Prop where
  /-- They are smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- The upward direction stays. -/
  up : ∀ q, ∃ b : ℝ, 0 < b ∧ fderiv ℝ G q (0, 1) = b • upVector
  /-- Different framed points go to different ones. -/
  injective : Injective (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := 𝓡 3)
    fun p : EuclideanHalfSpace 2 × ℝ => G (p.1.1, p.2))

/-- **The framed points of a curve** in such coordinates. -/
theorem IsUpCoords.mem_upRay_iff {G : ModelVec → Space} (hG : IsUpCoords G) {γ : ℝ → ModelVec}
    {γ' : ModelVec} {v : Space} {t : ℝ} (hγ : HasDerivAt γ γ' t) (h0 : 0 ≤ (γ t).1 0)
    (hv : HasDerivAt (G ∘ γ) v t) (d : ℝ)
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} :
    tangentPairMap (J' := 𝓡 3) (fun p : EuclideanHalfSpace 2 × ℝ => G (p.1.1, p.2)) z ∈
      upRay (G (γ t)) (d • v) ↔ z ∈ upPairs (γ t) (d • γ') := by
  obtain ⟨b, hb, hb'⟩ := hG.up (γ t)
  have h1 := image_upPairs_comp_coe hG.contDiff (v := d • γ') h0 hb hb'
  rw [map_smul, ((hG.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hγ).unique
    hv] at h1
  rw [← h1, hG.injective.mem_set_image]

/-- The coordinates over a face at a port: the distance from the edge is scaled by `r`, the places
`g` depend on the distance, and points at the height `H` of the face have the height zero. -/
def portCoords (r : ℝ) (g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (p : ModelVec) : Space :=
  !₂[r * p.1 0, g (p.1 0) (p.1 1), φ p.2 - H (r * p.1 0) (g (p.1 0) (p.1 1))]

section Coordinates

variable {r : ℝ} {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}

/-- The coordinates are smooth. -/
theorem contDiff_portCoords (hg : ContDiff ℝ ∞ (uncurry g)) (hφ : ContDiff ℝ ∞ φ)
    (hH : ContDiff ℝ ∞ (uncurry H)) : ContDiff ℝ ∞ (portCoords r g φ H) := by
  have h0 : ∀ i : Fin 2, ContDiff ℝ ∞ fun p : ModelVec => p.1 i := fun i =>
    (contDiff_euclidean.1 contDiff_id i).comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ModelVec => g (p.1 0) (p.1 1) := hg.comp ((h0 0).prodMk (h0 1))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (h0 0)
  · exact h1
  · exact (hφ.comp contDiff_snd).sub (hH.comp ((contDiff_const.mul (h0 0)).prodMk h1))

/-- **Places and heights at a port are coordinates.** -/
theorem isUpCoords_portCoords (hr : 0 < r) (hg : ContDiff ℝ ∞ (uncurry g))
    (hg' : ∀ t y, 0 < deriv (g t) y) (hφ : IsHeightChange φ) (hH : ContDiff ℝ ∞ (uncurry H)) :
    IsUpCoords (portCoords r g φ H) := by
  have hs := contDiff_portCoords (r := r) hg hφ.1 hH
  -- the derivative in the direction of a vector
  have hd : ∀ q a : ModelVec, HasDerivAt (fun s : ℝ => portCoords r g φ H (q + s • a))
      (fderiv ℝ (portCoords r g φ H) q a) 0 := fun q a => by
    have h1 : HasDerivAt (fun s : ℝ => q + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
    have h2 : HasFDerivAt (portCoords r g φ H) (fderiv ℝ (portCoords r g φ H) q)
        (q + (0 : ℝ) • a) := by
      simpa using (hs.differentiable (by simp) q).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hi : ∀ (q a : ModelVec) (i : Fin 3), HasDerivAt
      (fun s : ℝ => portCoords r g φ H (q + s • a) i) (fderiv ℝ (portCoords r g φ H) q a i) 0 :=
    fun q a i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd q a)
  have hup : ∀ q, fderiv ℝ (portCoords r g φ H) q (0, 1) = deriv φ q.2 • upVector := fun q => by
    have h3 : HasDerivAt (fun s : ℝ => φ (q.2 + s)) (deriv φ q.2) 0 :=
      HasDerivAt.comp_const_add q.2 0
        (by simpa using (hφ.1.differentiable (by simp) q.2).hasDerivAt)
    refine (hd q (0, 1)).unique ?_
    have h4 := EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) (r * q.1 0))
      (hasDerivAt_const (0 : ℝ) (g (q.1 0) (q.1 1)))
      (h3.sub_const (H (r * q.1 0) (g (q.1 0) (q.1 1))))
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · ext i
      fin_cases i <;> simp
    · simp [portCoords]
  refine ⟨hs, fun q => ⟨_, hφ.2 q.2, hup q⟩, ?_⟩
  rintro ⟨p, u, v⟩ ⟨q, u', v'⟩ h
  obtain rfl : p = q := by
    have h3 : ∀ i, portCoords r g φ H (p.1.1, p.2) i = portCoords r g φ H (q.1.1, q.2) i :=
      fun i => congrArg (fun x : TangentPair (𝓡 3) Space => x.1 i) h
    have h4 : p.1.1 0 = q.1.1 0 := mul_left_cancel₀ hr.ne' (h3 0)
    have h5 : g (p.1.1 0) (p.1.1 1) = g (q.1.1 0) (q.1.1 1) := h3 1
    have h6 : φ p.2 - H (r * p.1.1 0) (g (p.1.1 0) (p.1.1 1)) =
      φ q.2 - H (r * q.1.1 0) (g (q.1.1 0) (q.1.1 1)) := h3 2
    rw [h5, h4] at h6
    rw [h4] at h5
    refine Prod.ext (Subtype.ext ?_) ((strictMono_of_deriv_pos hφ.2).injective (sub_left_inj.1 h6))
    ext i
    fin_cases i
    exacts [h4, (strictMono_of_deriv_pos (hg' _)).injective h5]
  refine tangentPairMap_injective ?_ h
  rw [(hasMFDerivAt_comp_coe hs p).mfderiv]
  refine (injective_iff_map_eq_zero (fderiv ℝ (portCoords r g φ H) (p.1.1, p.2))).2 fun a ha => ?_
  have hi' := hi (p.1.1, p.2) a
  rw [ha] at hi'
  have e0 : a.1 0 = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => r * (p.1.1 0 + s * a.1 0)) (r * a.1 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (a.1 0)).const_add (p.1.1 0)).const_mul r
    exact (mul_eq_zero.1 (h1.unique (hi' 0))).resolve_left hr.ne'
  have e1 : a.1 1 = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => g (p.1.1 0) (p.1.1 1 + s * a.1 1))
        (deriv (g (p.1.1 0)) (p.1.1 1) * a.1 1) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => p.1.1 1 + s * a.1 1) (a.1 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a.1 1)).const_add (p.1.1 1)
      have h3 : DifferentiableAt ℝ (g (p.1.1 0)) (p.1.1 1 + 0 * a.1 1) :=
        differentiableAt_of_deriv_ne_zero (hg' _ _).ne'
      have h4 := h3.hasDerivAt.comp (0 : ℝ) h2
      rw [zero_mul, add_zero] at h4
      exact h4
    have h5 := hi' 1
    simp only [portCoords, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, e0,
      smul_eq_mul, mul_zero, add_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at h5
    exact (mul_eq_zero.1 (h1.unique h5)).resolve_left (hg' _ _).ne'
  have e3 : a = a.2 • ((0, 1) : ModelVec) := by
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i
    · simpa using e0
    · simpa using e1
  rw [e3, map_smul, hup, smul_smul] at ha
  have e4 : a.2 * deriv φ p.2 = 0 := by simpa using congrArg (fun v : Space => v 2) ha
  rw [e3, (mul_eq_zero.1 e4).resolve_right (hφ.2 _).ne', zero_smul]

end Coordinates

section Reading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → ℝ}

/-- A shear is injective on framed points. -/
theorem injective_tangentPairMap_heightShear (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) :
    Injective (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (heightShear hu)) := by
  refine LeftInverse.injective (g := tangentPairMap (heightShear hu).symm) fun z => ?_
  rw [← tangentPairMap_comp_apply ((heightShear hu).symm.mdifferentiable (by simp) _)
    ((heightShear hu).mdifferentiable (by simp) _)]
  have h1 : (heightShear hu).symm ∘ heightShear hu = id :=
    funext fun p => (heightShear hu).symm_apply_apply p
  rw [h1, tangentPairMap, mfderiv_id]
  rfl

variable [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {W W' : FramedWeb (𝓡∂ 2) S n} {f : F} [DecidableEq F]
  {x : ∀ f, FaceTangle n (portWord (w f))} {P : List (ℝ × Bool)} {a c : ℕ} {A : FramedTangleB a c}
  {ψ : EuclideanHalfSpace 2 → S} {r : ℝ} {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] [DecidableEq F] in
/-- The coordinates of the surface, from those over the face. -/
theorem prodMap_eq_heightShear (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) {d : ℝ} (hd : 0 ≤ d)
    (hr : 0 < r) (hψ : ∀ x, 0 < x.1 0 → ψ x = κ f !₂[r * x.1 0, g (x.1 0) (x.1 1)])
    (hH : ∀ s y, d < s → H s y = heightTilt (ε f) y + u (κ f !₂[s, y]))
    {p : EuclideanHalfSpace 2 × ℝ} (hp : d < r * p.1.1 0) :
    Prod.map ψ φ p = heightShear hu (thickChart (κ f) (ε f) (portCoords r g φ H (p.1.1, p.2))) := by
  have h0 : 0 < p.1.1 0 := (mul_pos_iff_of_pos_left hr).1 (hd.trans_lt hp)
  refine Prod.ext (hψ p.1 h0) ?_
  show φ p.2 = φ p.2 - H _ _ + heightTilt (ε f) _ + u (κ f _)
  rw [hH _ _ hp]
  simp only [portCoords, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The picture of a sheared web at a port** is that of the face, read in the coordinates at the
port. -/
theorem IsRefilled.mem_frames_heightShear_iff (hk : IsFaceCharts o lam κ)
    (h : IsRefilled lam κ ε w x f P A W) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hW : W'.frames = tangentPairMap (heightShear hu) '' W.frames) {d : ℝ} (hd : 0 ≤ d)
    (hr : 0 < r) (hψ : ∀ x, 0 < x.1 0 → ψ x = κ f !₂[r * x.1 0, g (x.1 0) (x.1 1)])
    (hG : ContDiff ℝ ∞ (portCoords r g φ H))
    (hH : ∀ s y, d < s → H s y = heightTilt (ε f) y + u (κ f !₂[s, y]))
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} (hz : d < r * z.1.1.1 0) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z ∈ W'.frames ↔
      tangentPairMap (J' := 𝓡 3)
        (fun p : EuclideanHalfSpace 2 × ℝ => portCoords r g φ H (p.1.1, p.2)) z ∈
          facePicture n (w f) P A := by
  set G := fun p : EuclideanHalfSpace 2 × ℝ => portCoords r g φ H (p.1.1, p.2) with hGdef
  have hz0 : 0 < (G z.1) 0 := hd.trans_lt hz
  have hdG : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) G z.1 :=
    (hasMFDerivAt_comp_coe hG z.1).mdifferentiableAt
  have hdK : MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) (ε f)) (G z.1) :=
    (contMDiffAt_thickChart (p := G z.1) (hk.contMDiffAt f _ hz0)).mdifferentiableAt (by simp)
  have h1 : Prod.map ψ φ =ᶠ[𝓝 z.1] heightShear hu ∘ thickChart (κ f) (ε f) ∘ G := by
    have h2 : Continuous fun p : EuclideanHalfSpace 2 × ℝ => r * p.1.1 0 :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_fst))
    filter_upwards [h2.continuousAt.eventually_const_lt hz] with p hp
    exact prodMap_eq_heightShear hu hd hr hψ hH hp
  rw [tangentPairMap_congr h1, tangentPairMap_comp_apply
    ((heightShear hu).mdifferentiable (by simp) _) (hdK.comp z.1 hdG), hW,
    (injective_tangentPairMap_heightShear hu).mem_set_image, tangentPairMap_comp_apply hdK hdG]
  have hpic := (h.hasPicture hk).1
  constructor
  · intro hzW
    obtain ⟨y, ⟨hy, hy0⟩, he⟩ := hpic.subset ⟨hzW, G z.1, hz0, rfl⟩
    rw [← hk.eq_of_tangentPairMap_eq hy0 hz0 he]
    exact hy
  · exact fun hy => (hpic.superset ⟨_, ⟨hy, hz0⟩, rfl⟩).1


end Reading

section Strip

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {W : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3}
  {N j m : ℕ} {T : Strip N j m} {e r : ℝ} {b : Fin m → Bool} {st : Fin m → Fin n}
  {H : ℝ → ℝ → ℝ}

/-- **The ends at a strip**, in the coordinates of the face. -/
theorem HasWallLegs.mem_frames_iff (h : HasWallLegs o (T.disc k r (κ f)) (T.height e)
      (strandPos m) (strandPos m) b st W) (hr : 0 < r)
    (hG : IsUpCoords (portCoords r (fun _ => T.place k) (T.height e) H))
    (hH : ∀ i, ∀ t < 5, H (r * t) (T.place k (strandPos m i)) =
      T.height e (strandPos m i * smoothTransition (5 / 2 - t)))
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} (hz : z.1.1.1 0 < 5) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map (T.disc k r (κ f)) (T.height e)) z ∈
        W.frames ↔
      ∃ i, tangentPairMap (J' := 𝓡 3) (fun p : EuclideanHalfSpace 2 × ℝ =>
          portCoords r (fun _ => T.place k) (T.height e) H (p.1.1, p.2)) z ∈
        upRay !₂[r * z.1.1.1 0, T.place k (strandPos m i), 0] (dirSign (b i) • !₂[1, 0, 0]) := by
  have hinj : Injective (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (T.disc k r (κ f)) (T.height e))) := by
    rintro ⟨p, u, v⟩ ⟨q, u', v'⟩ he
    obtain rfl : p = q := (h.injective.prodMap (strictMono_of_deriv_pos h.height.2).injective)
      (congrArg Sigma.fst he)
    exact tangentPairMap_injective (injective_mfderiv_wallChart h.halfDisc h.height p) he
  have h1 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (T.disc k r (κ f)) (T.height e)) z ∈ W.frames ↔
      z ∈ ⋃ i, oriented (b i) (wallStrand (strandPos m i) (strandPos m i) (strandPos m i)) := by
    constructor
    · intro hzW
      obtain ⟨y, ⟨hy, -⟩, he⟩ := h.picture.1.subset ⟨hzW, z.1, hz, rfl⟩
      exact hinj he ▸ hy
    · exact fun hy => (h.picture.1.superset ⟨_, ⟨hy, hz⟩, rfl⟩).1
  rw [h1, mem_iUnion]
  refine exists_congr fun i => ?_
  rw [oriented_wallStrand]
  -- the strand in the coordinates of the face
  set c := wallStrandPoint (strandPos m i) (strandPos m i) (strandPos m i) with hc
  have hc' : ∀ t, HasDerivAt c (deriv c t) t := fun t =>
    ((contDiff_wallStrandPoint _ _ _).differentiable (by simp) t).hasDerivAt
  have h2 : ∀ t < 5, portCoords r (fun _ => T.place k) (T.height e) H (c t) =
      !₂[r * t, T.place k (strandPos m i), 0] := fun t ht => by
    simp only [portCoords, hc, wallStrandPoint, sub_self, zero_mul, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, hH i t ht]
  have h3 : ∀ t < 5, HasDerivAt (portCoords r (fun _ => T.place k) (T.height e) H ∘ c)
      (r • !₂[1, 0, 0]) t := fun t ht => by
    refine ((EuclideanSurface.hasDerivAt_vec3 ((hasDerivAt_id' t).const_mul r)
      (hasDerivAt_const t (T.place k (strandPos m i))) (hasDerivAt_const t (0 : ℝ))).congr_deriv
        ?_).congr_of_eventuallyEq ?_
    · ext l
      fin_cases l <;> simp
    · filter_upwards [Iio_mem_nhds ht] with t ht using h2 t ht
  constructor
  · intro hzi
    obtain ⟨t, ht, hzi⟩ := mem_iUnion₂.1 hzi
    have h6 : z.1.1.1 0 = t := by
      rw [fst_of_mem_upPairs hzi]
      exact congrArg (fun q : ModelVec => q.1 0) (coe_modelPoint (x := c t) ht)
    rw [h6] at hz ⊢
    have h5 := (hG.mem_upRay_iff (hc' t) ht (h3 t hz) (dirSign (b i))).2 hzi
    rwa [smul_comm, upRay_smul _ _ hr, h2 t hz] at h5
  · intro hzi
    refine mem_iUnion₂.2 ⟨z.1.1.1 0, z.1.1.2, ?_⟩
    refine (hG.mem_upRay_iff (hc' _) z.1.1.2 (h3 _ hz) (dirSign (b i))).1 ?_
    rwa [smul_comm, upRay_smul _ _ hr, h2 _ hz]

/-- An affine map of the half-plane is smooth. -/
theorem contMDiff_halfPoint_affine {α : ℝ} (hα : 0 ≤ α) (β β₀ : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : EuclideanHalfSpace 2 =>
      halfPoint (α * x.1 0) (β * x.1 1 + β₀) := by
  have hg : ContDiff ℝ ∞ (gridMap (fun x => α * x) fun y => β * y + β₀) :=
    contDiff_gridMap (contDiff_const.mul contDiff_id) ((contDiff_const.mul contDiff_id).add
      contDiff_const)
  refine (𝓡∂ 2).contMDiffOn_symm.comp_contMDiff
    (hg.contMDiff.comp (HalfPlanes.contMDiff_incl 2)) fun x => ?_
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact mul_nonneg hα x.2

/-- **The ends at a strip**, in coordinates which are those of the strip near the edge. -/
theorem HasWallLegs.mem_frames_iff_of_near (h : HasWallLegs o (T.disc k r (κ f)) (T.height e)
      (strandPos m) (strandPos m) b st W) (hr : 0 < r)
    (hG : IsUpCoords (portCoords r (fun _ => T.place k) (T.height e) H))
    (hH : ∀ i, ∀ t < 5, H (r * t) (T.place k (strandPos m i)) =
      T.height e (strandPos m i * smoothTransition (5 / 2 - t)))
    {ψ : EuclideanHalfSpace 2 → S} {φ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {α β β₀ γ γ₀ d r' : ℝ} (hα : 0 < α)
    (hr' : r * α = r') (hψ : ∀ x, ψ x = κ f !₂[r' * x.1 0, g (x.1 0) (x.1 1)])
    (hg : ∀ t < d, ∀ y, g t y = T.place k (β * y + β₀))
    (hφ : ∀ h, φ h = T.height e (γ * h + γ₀)) (hd : α * d ≤ 5)
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} (hz : z.1.1.1 0 < d) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z ∈ W.frames ↔
      ∃ i, tangentPairMap (J' := 𝓡 3) (fun p : EuclideanHalfSpace 2 × ℝ =>
          portCoords r' g φ H (p.1.1, p.2)) z ∈
        upRay !₂[r' * z.1.1.1 0, T.place k (strandPos m i), 0] (dirSign (b i) • !₂[1, 0, 0]) := by
  subst hr'
  set L : EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ :=
    Prod.map (fun x => halfPoint (α * x.1 0) (β * x.1 1 + β₀)) fun h => γ * h + γ₀ with hL
  have hLs : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ L :=
    (contMDiff_halfPoint_affine hα.le β β₀).prodMap
      ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  have hLc : ∀ p, (L p).1.1 = !₂[α * p.1.1 0, β * p.1.1 1 + β₀] := fun p =>
    coe_halfPoint (mul_nonneg hα.le p.1.2) _
  have hnear : ∀ᶠ p : EuclideanHalfSpace 2 × ℝ in 𝓝 z.1, p.1.1 0 < d :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).continuousAt.eventually_lt_const hz
  have h1 : Prod.map ψ φ =ᶠ[𝓝 z.1] Prod.map (T.disc k r (κ f)) (T.height e) ∘ L := by
    filter_upwards [hnear] with p hp
    refine Prod.ext ?_ (hφ _)
    show ψ p.1 = κ f !₂[r * (L p).1.1 0, T.place k ((L p).1.1 1)]
    rw [hψ, hLc, hg _ hp, mul_assoc]
    rfl
  have h2 : (fun p : EuclideanHalfSpace 2 × ℝ => portCoords (r * α) g φ H (p.1.1, p.2)) =ᶠ[𝓝 z.1]
      (fun p : EuclideanHalfSpace 2 × ℝ =>
        portCoords r (fun _ => T.place k) (T.height e) H (p.1.1, p.2)) ∘ L := by
    filter_upwards [hnear] with p hp
    simp only [portCoords, comp_apply, hLc, Matrix.cons_val_zero, Matrix.cons_val_one, hg _ hp, hφ,
      mul_assoc]
    rfl
  have h3 := h.mem_frames_iff hr hG hH
    (z := tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L z) (by
      show (L z.1).1.1 0 < 5
      rw [hLc]
      exact (mul_lt_mul_of_pos_left hz hα).trans_le hd)
  have h4 : r * (L z.1).1.1 0 = r * α * z.1.1.1 0 := by
    rw [hLc, mul_assoc]
    rfl
  rw [tangentPairMap_congr h1, tangentPairMap_congr h2, tangentPairMap_comp_apply
    ((h.halfDisc.1.prodMap h.height.1.contMDiff).mdifferentiable (by simp) _)
    (hLs.mdifferentiable (by simp) _), tangentPairMap_comp_apply
    (hasMFDerivAt_comp_coe hG.contDiff _).mdifferentiableAt (hLs.mdifferentiable (by simp) _), h3,
    ← h4]
  rfl

end Strip

end FurtherTheorems.SLnInjective
