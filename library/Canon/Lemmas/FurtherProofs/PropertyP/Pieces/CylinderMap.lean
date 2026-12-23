/-
The frame of a four-manifold on a part which is the product of an interval with a three-manifold.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame

/-!
# Product coordinates

Let a part of a framed four-manifold be the product of an interval of times with a framed
three-manifold `N`, which need not be connected.  The frame of the four-manifold may be changed on
this part so that it turns against that of the product by rotations which do not depend on the time.

## Main definitions

* `FurtherProofs.PropertyP.IsCylinderMap I J G S Φ`: coordinates on the product of the set `S` of
  times with the three-manifold.

## Main results

* `FurtherProofs.PropertyP.IsCylinderMap.exists_chart`: the coordinates as a chart.
* `FurtherProofs.PropertyP.IsCylinderMap.exists_frame`: the change of the frame.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Manifold.ClosedBall Function
open InstantonFloer (cylinderFrame contMDiff_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  (G : Type*) [Group G] [MulAction G N] [MulAction G M]

/-- The map `Φ` gives coordinates on an open part of the manifold `M` which is the product of the
set `S` of times with the manifold `N`, on which the group acts by its action on the slices. -/
structure IsCylinderMap (S : Set ℝ) (Φ : ℝ × N → M) : Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ Φ {p | p.1 ∈ S}
  bijective_mfderiv (p : ℝ × N) : p.1 ∈ S → Bijective (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p)
  injOn : InjOn Φ {p | p.1 ∈ S}
  smul (g : G) (t : ℝ) (y : N) : t ∈ S → Φ (t, g • y) = g • Φ (t, y)

variable {I J G} {S : Set ℝ} {Φ : ℝ × N → M}

namespace IsCylinderMap

theorem mono (h : IsCylinderMap I J G S Φ) {S' : Set ℝ} (hS' : S' ⊆ S) :
    IsCylinderMap I J G S' Φ where
  contMDiffOn := h.contMDiffOn.mono fun _ hp => hS' hp
  bijective_mfderiv p hp := h.bijective_mfderiv p (hS' hp)
  injOn := h.injOn.mono fun _ hp => hS' hp
  smul g t y ht := h.smul g t y (hS' ht)

variable (h : IsCylinderMap I J G S Φ) (hS : IsOpen S)
include h hS

theorem contMDiffAt {p : ℝ × N} (hp : p.1 ∈ S) : ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ Φ p :=
  h.contMDiffOn.contMDiffAt ((hS.preimage continuous_fst).mem_nhds hp)

/-- The differential of the coordinates with a new origin of the time. -/
theorem hasMFDerivAt_comp_add (a : ℝ) {p : ℝ × N} (hp : p.1 + a ∈ S) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod J) I (fun p : ℝ × N => Φ (p.1 + a, p.2)) p
      (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (p.1 + a, p.2)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + a) p.1
      (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id p.1).add_const a).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J)
      (Prod.map (fun t : ℝ => t + a) (id : N → N)) p (ContinuousLinearMap.id ℝ (ℝ × E')) := by
    have h3 := h1.prodMap (hasMFDerivAt_id (I := J) p.2)
    rw [h1.mfderiv, mfderiv_id] at h3
    exact h3
  exact ((h.contMDiffAt hS (p := (p.1 + a, p.2)) hp).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p h2

/-- The coordinates with a new origin of the time. -/
theorem comp_add (a : ℝ) :
    IsCylinderMap I J G {t | t + a ∈ S} fun p => Φ (p.1 + a, p.2) where
  contMDiffOn := h.contMDiffOn.comp
    ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd).contMDiffOn fun _ hp => hp
  bijective_mfderiv p hp := by
    rw [(h.hasMFDerivAt_comp_add hS a hp).mfderiv]
    exact h.bijective_mfderiv (p.1 + a, p.2) hp
  injOn p hp p' hp' hpp' := by
    have h1 := h.injOn hp hp' hpp'
    exact Prod.ext (add_right_cancel (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  smul g t y ht := h.smul g (t + a) y ht

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

theorem isLocalDiffeomorphAt (p : ℝ × N) (hp : p ∈ {p : ℝ × N | p.1 ∈ S}) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ Φ p :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (by
      filter_upwards [(hS.preimage continuous_fst).mem_nhds hp] with q hq
      exact h.contMDiffAt hS hq) (h.bijective_mfderiv p hp)

/-- The coordinates as a chart. -/
theorem exists_chart [Nonempty N] :
    ∃ j : OpenPartialHomeomorph (ℝ × N) M, j.source = S ×ˢ univ ∧
      j.target = Φ '' {p | p.1 ∈ S} ∧ (∀ p, j p = Φ p) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ j j.source ∧
      ContMDiffOn I (𝓘(ℝ, ℝ).prod J) ∞ j.symm j.target := by
  have h1 : (S ×ˢ univ : Set (ℝ × N)) = {p | p.1 ∈ S} := by
    ext p
    simp
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := exists_openPartialHomeomorph_of_injOn
    (I := 𝓘(ℝ, ℝ).prod J) (J := I) (n := ∞) (hS.preimage continuous_fst) h.injOn
    (h.isLocalDiffeomorphAt hS)
  exact ⟨j, hj1.trans h1.symm, hj2, congrFun hj3, hj4, hj5⟩

variable {e : Fin 4 → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {q' : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [BoundarylessManifold J N] in
/-- The group moves the frame of the product. -/
theorem mfderiv_smul_mfderiv (ht : IsTwist e q) (ht' : IsTwist f q') (g : G) {p : ℝ × N}
    (hp : p.1 ∈ S) (i : Fin 4) :
    mfderiv I I (fun x : M => g • x) (Φ p) (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p (cylinderFrame f i p)) =
      (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ (p.1, g • p.2) (cylinderFrame f i (p.1, g • p.2)) : E) := by
  let K := 𝓘(ℝ, ℝ).prod J
  have h1 : HasMFDerivAt K K (Prod.map id fun y : N => g • y) p _ :=
    (hasMFDerivAt_id p.1).prodMap
      ((ht'.contMDiff_smul g p.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (((h.contMDiffAt hS (p := Prod.map id (fun y : N => g • y) p) hp).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p h1)
  have h3 := ((ht.contMDiff_smul g (Φ p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((h.contMDiffAt hS hp).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : (fun x : M => g • x) ∘ Φ =ᶠ[𝓝 p] Φ ∘ Prod.map id fun y : N => g • y := by
    filter_upwards [(hS.preimage continuous_fst).mem_nhds hp] with r hr
    exact (h.smul g r.1 r.2 hr).symm
  have h5 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq h4.symm) h2
  refine (congrArg (fun L : ℝ × E' →L[ℝ] E => L (cylinderFrame f i p)) h5).trans
    (congrArg (mfderiv K I Φ (p.1, g • p.2)) ?_)
  have h6 : ∀ c : ℝ, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id p.1 : ℝ →L[ℝ] ℝ) c = c := fun c => by
    rw [mfderiv_id]
    rfl
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Prod.ext (h6 1) (map_zero (mfderiv J J (fun y : N => g • y) p.2))
  · exact Prod.ext (h6 0) (ht'.mfderiv_smul g i p.2)

/-- **A product frame.**  If the coordinates are positively oriented, the frame may be changed at
the times in `C` so that, where the function `l` of the time is one, it turns against that of the
product by rotations which do not depend on the time. -/
theorem exists_frame (hS' : Convex ℝ S) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht' : IsTwist f q')
    (hpos : ∀ p : ℝ × N, p.1 ∈ S → 0 < (Matrix.of fun i k =>
      he.coeff k (Φ p) (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p (cylinderFrame f i p))).det)
    {C : Set ℝ} (hC : C ⊆ S) (hC' : IsClosed (Φ '' {p | p.1 ∈ C})) {l : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ l) (hl1 : ∀ t, l t ∈ Icc (0 : ℝ) 1) (hl0 : ∀ t ∈ S, t ∉ C → l t = 0)
    {c : ℝ} (hc : c ∈ S) :
    ∃ (e' : Fin 4 → (x : M) → TangentSpace I x) (R : N → Matrix (Fin 4) (Fin 4) ℝ),
      IsLocalFrameOn I E ∞ e' univ ∧ IsTwist e' q ∧ (∀ x, frameVectors he e' x ∈ PositiveFrames 4) ∧
      (∀ x, x ∉ Φ '' {p | p.1 ∈ C} → ∀ i, e' i x = e i x) ∧
      (∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => R y i k) ∧
      (∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
      ∀ p : ℝ × N, p.1 ∈ S → l p.1 = 1 → ∀ i,
        mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p (cylinderFrame f i p) = ∑ k, R p.2 i k • e' k (Φ p) := by
  let K := 𝓘(ℝ, ℝ).prod J
  let U : Set (ℝ × N) := {p | p.1 ∈ S}
  have hU : IsOpen U := hS.preimage continuous_fst
  have hΦ := h.isLocalDiffeomorphAt hS
  -- the coordinate fields
  have h1 : ∀ i, ∃ F : (x : M) → TangentSpace I x,
      (∀ p ∈ U, F (Φ p) = mfderiv K I Φ p (cylinderFrame f i p)) ∧
      ∀ p ∈ U, ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, F x⟩ : TangentBundle I M)) (Φ p) :=
    fun i => exists_descend_field hU hΦ (contMDiff_cylinderFrame hf i)
      fun p hp p' hp' hpp' => by rw [h.injOn hp hp' hpp']
  choose F hF hFs using h1
  -- the motion to the slice at the time `c`
  let χ : ℝ → ℝ := fun t => (1 - l t) * t + l t * c
  have hχ : ContDiff ℝ ∞ χ := ((contDiff_const.sub hl).mul contDiff_id).add (hl.mul contDiff_const)
  have hχS : ∀ t ∈ S, χ t ∈ S := fun t ht =>
    hS' ht hc (sub_nonneg.2 (hl1 t).2) (hl1 t).1 (sub_add_cancel _ _)
  obtain ⟨m, hm, hm0, hms⟩ := exists_descend (K := 𝓘(ℝ)) (Q := ℝ) hU hΦ
    (F := fun p => l p.1) (hl.contMDiff.comp contMDiff_fst).contMDiffOn
    (fun p hp p' hp' hpp' => by rw [h.injOn hp hp' hpp']) fun _ => 0
  obtain ⟨r, hr, -, hrs⟩ := exists_descend (K := I) (Q := M) hU hΦ
    (F := fun p => Φ (χ p.1, p.2))
    (h.contMDiffOn.comp ((hχ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun p hp => hχS p.1 hp) (fun p hp p' hp' hpp' => by rw [h.injOn hp hp' hpp']) id
  have hmC : ∀ x, x ∉ Φ '' {p | p.1 ∈ C} → m x = 0 := fun x hx => by
    by_cases hxU : x ∈ Φ '' U
    · obtain ⟨p, hp, rfl⟩ := hxU
      rw [hm p hp]
      exact hl0 p.1 hp fun h2 => hx ⟨p, h2, rfl⟩
    · exact hm0 x hxU
  have hCU : Φ '' {p | p.1 ∈ C} ⊆ Φ '' U := image_mono fun p hp => hC hp
  have hmt : tsupport m ⊆ Φ '' {p | p.1 ∈ C} :=
    closure_minimal (fun x hx => by_contra fun h2 => hx (hmC x h2)) hC'
  have hmsm : ContMDiff I 𝓘(ℝ) ∞ m := fun x => by
    by_cases hx : x ∈ Φ '' {p | p.1 ∈ C}
    · obtain ⟨p, hp, rfl⟩ := hCU hx
      exact hms p hp
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC'.isOpen_compl.mem_nhds hx] with y hy
      exact hmC y hy
  have hm1 : ∀ x, m x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ Φ '' U
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hm p hp]
      exact hl1 p.1
    · rw [hm0 x hx]
      exact ⟨le_rfl, zero_le_one⟩
  have hV : IsOpen (Φ '' U) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact image_mem_nhds hU hΦ hp
  have hFpos : ∀ x ∈ Φ '' U, frameVectors he F x ∈ PositiveFrames 4 := by
    rintro _ ⟨p, hp, rfl⟩
    refine mem_positiveFrames_iff.2 (lt_of_lt_of_eq (hpos p hp) (congrArg Matrix.det ?_))
    ext i k
    exact congrArg (he.coeff k (Φ p)) (hF i p hp).symm
  obtain ⟨e', he', hpos', heq, hturn, hinv⟩ := exists_normalForm he hV
    (fun i => by
      rintro _ ⟨p, hp, rfl⟩
      exact hFs i p hp) hFpos hmsm hm1 (hmt.trans hCU)
    (r := r) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      exact (hrs p hp).contMDiffWithinAt) (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hx
      rw [hr p hp]
      exact ⟨_, hχS _ hp, rfl⟩) fun x hx hxl => by
      obtain ⟨p, hp, rfl⟩ := hx
      have h2 : l p.1 = 0 := (hm p hp).symm.trans (image_eq_zero_of_notMem_tsupport hxl)
      rw [hr p hp]
      simp [χ, h2]
  have hgU : ∀ (g : G) (x : M), g • x ∈ Φ '' U ↔ x ∈ Φ '' U := by
    have h2 : ∀ (g : G) (x : M), x ∈ Φ '' U → g • x ∈ Φ '' U := by
      rintro g _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, g • p.2), hp, h.smul g p.1 p.2 hp⟩
    exact fun g x => ⟨fun hx => by simpa using h2 g⁻¹ _ hx, h2 g x⟩
  have hsm : ∀ g : G, ∀ i x, mfderiv I I (fun x : M => g • x) x (e' i x) = e' i (g • x) := by
    intro g
    refine hinv (fun x => g • x) (ht.mfderiv_smul g) (hgU g) ?_ (fun x => ?_) ?_
    · rintro i _ ⟨p, hp, rfl⟩
      have h2 := h.mfderiv_smul_mfderiv hS ht ht' g hp i
      rw [hF i p hp, ← h.smul g p.1 p.2 hp, hF i (p.1, g • p.2) hp]
      exact h2
    · by_cases hx : x ∈ Φ '' U
      · obtain ⟨p, hp, rfl⟩ := hx
        rw [← h.smul g p.1 p.2 hp, hm p hp, hm (p.1, g • p.2) hp]
      · rw [hm0 x hx, hm0 _ fun h2 => hx ((hgU g x).1 h2)]
    · rintro _ ⟨p, hp, rfl⟩
      rw [← h.smul g p.1 p.2 hp, hr p hp, hr (p.1, g • p.2) hp, h.smul g _ _ (hχS _ hp)]
  have hcU : ∀ y : N, (c, y) ∈ U := fun y => hc
  refine ⟨e', fun y => frameRotation he F (Φ (c, y)), he',
    ⟨ht.contMDiff_smul, ht.eq_one_of_smul_eq, hsm, ht.norm_eq_one, ht.mul⟩, hpos',
    fun x hx => heq x fun h2 => hx (hmt h2), fun i k y => ?_,
    fun y => frameRotation_mem he (hFpos _ ⟨_, hcU y, rfl⟩), fun p hp hp1 i => ?_⟩
  · exact ((contMDiffAt_frameRotation he (fun i => hFs i _ (hcU y))
      (hFpos _ ⟨_, hcU y, rfl⟩)).2 i k).comp y
        ((h.contMDiffAt hS (hcU y)).comp y (contMDiff_const.prodMk contMDiff_id y))
  · have h4 := hturn _ ⟨p, hp, rfl⟩ ((hm p hp).trans hp1) i
    rw [hr p hp, show χ p.1 = c by simp [χ, hp1]] at h4
    rw [← h4, hF i p hp]

end IsCylinderMap

end FurtherProofs.PropertyP
