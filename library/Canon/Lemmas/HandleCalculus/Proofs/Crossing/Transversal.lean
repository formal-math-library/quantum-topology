/-
Maps crossing the orbits through a section.
-/
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Maps crossing the orbits through a section

A section of a flow whose orbit map `ℝ × N → M` is an injective local diffeomorphism gives each
point on these orbits its crossing.  A map into these orbits whose images are moved off themselves
by the flow is carried by the crossing to a map with bijective differential, of the same sign as
its orbit map.

## Main definitions

* `HandleCalculus.crossing Φ x`: the crossing of the orbit of `x` with the section.

## Main results

* `Manifold.Orientation.preservesAt_of_hasMFDerivAt_id_add`: a unipotent differential keeps the
  orientation.
* `HandleCalculus.bijective_mfderiv_crossing_comp`, `HandleCalculus.preservesAt_crossing_comp`.
-/

open Set Function Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A map whose differential is the identity plus a map of square zero, between points with one
orientation of the model space, preserves orientation. -/
theorem preservesAt_of_hasMFDerivAt_id_add (o : Orientation I M) {f : M → M} {x : M}
    (L : E →L[ℝ] E) (hL : L.comp L = 0)
    (hf : HasMFDerivAt I I f x (ContinuousLinearMap.id ℝ E + L))
    (ho : (o.toFun (f x) : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o.toFun x) :
    o.PreservesAt o f x := by
  have hLL : ∀ v, L (L v) = 0 := fun v => by
    simpa using DFunLike.congr_fun hL v
  let A : E ≃ₗ[ℝ] E :=
    { toLinearMap := LinearMap.id + L.toLinearMap
      invFun := fun v => v - L v
      left_inv := fun v => by simp [hLL]
      right_inv := fun v => by simp [hLL] }
  -- the map is the square of one of its kind
  let B : E →ₗ[ℝ] E := LinearMap.id + (1 / 2 : ℝ) • L.toLinearMap
  have hB : B ∘ₗ B = A.toLinearMap := LinearMap.ext fun v => by
    simp only [B, A, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_coe, id_eq,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, map_add, map_smul, hLL, smul_zero,
      add_zero, add_assoc, ← add_smul]
    norm_num
  have hdet : 0 < LinearMap.det (A : E →ₗ[ℝ] E) := by
    refine lt_of_le_of_ne ?_ A.isUnit_det'.ne_zero.symm
    rw [show (A : E →ₗ[ℝ] E) = A.toLinearMap from rfl, ← hB, LinearMap.det_comp]
    exact mul_self_nonneg _
  refine preservesAt_iff_carriesOrientation.2 ⟨A, fun v => ?_, ?_⟩
  · rw [hf.mfderiv]
    rfl
  · rw [Manifold.Orientation.reindex_finCongr_self, ho]
    exact (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 hdet

end Manifold.Orientation

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G' P]
  {φ : ℝ → M → M} {Φ : ℝ × N → M}

variable [Nonempty N]

/-- The crossing of the orbit of `x` with the section with orbit map `Φ`. -/
def crossing (Φ : ℝ × N → M) (x : M) : N := (invFun Φ x).2

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- A point on the orbits is reached from its crossing. -/
theorem exists_eq_crossing {x : M} (hx : x ∈ range Φ) : ∃ t, Φ (t, crossing Φ x) = x :=
  ⟨(invFun Φ x).1, invFun_eq hx⟩

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- The crossing of a point reached from the section. -/
theorem crossing_apply (hi : Injective Φ) (t : ℝ) (y : N) : crossing Φ (Φ (t, y)) = y := by
  rw [crossing, leftInverse_invFun hi]

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- The points of one orbit have one crossing. -/
theorem crossing_flow (hi : Injective Φ) (he : ∀ t s y, φ t (Φ (s, y)) = Φ (t + s, y)) {x : M}
    (hx : x ∈ range Φ) (t : ℝ) : crossing Φ (φ t x) = crossing Φ x := by
  obtain ⟨⟨s, y⟩, rfl⟩ := hx
  rw [he, crossing_apply hi, crossing_apply hi]

omit [TopologicalSpace M] [TopologicalSpace N] [Nonempty N] in
/-- The orbits of the section are invariant. -/
theorem flow_mem_range_iff (he : ∀ t s y, φ t (Φ (s, y)) = Φ (t + s, y))
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) (h0 : ∀ x, φ 0 x = x) {x : M} (t : ℝ) :
    φ t x ∈ range Φ ↔ x ∈ range Φ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨s, y⟩, h⟩
    exact ⟨(-t + s, y), by rw [← he, h, ← hadd, neg_add_cancel, h0]⟩
  · rintro ⟨⟨s, y⟩, rfl⟩
    exact ⟨(t + s, y), (he t s y).symm⟩

variable (hΦ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ Φ) (hi : Injective Φ)
include hΦ hi

/-- The inverse of the orbit map is a local diffeomorphism at the points of the orbits. -/
theorem isLocalDiffeomorphAt_invFun_orbits {x : M} (hx : x ∈ range Φ) :
    IsLocalDiffeomorphAt I (𝓘(ℝ, ℝ).prod J) ∞ (invFun Φ) x := by
  obtain ⟨p, rfl⟩ := hx
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (hΦ p).localInverse_isLocalDiffeomorphAt ?_
  filter_upwards [(hΦ p).localInverse_eventuallyEq_right] with w hw
  have hw' : Φ ((hΦ p).localInverse w) = w := hw
  conv_rhs => rw [← hw']
  exact (leftInverse_invFun hi _).symm

/-- The crossing of a smooth map into the orbits is smooth. -/
theorem contMDiffAt_crossing_comp {Q : P → M} {p : P} (hQ : ContMDiffAt J' I ∞ Q p)
    (hp : Q p ∈ range Φ) : ContMDiffAt J' J ∞ (fun q => crossing Φ (Q q)) p :=
  (((isLocalDiffeomorphAt_invFun_orbits hΦ hi hp).contMDiffAt).comp p hQ).snd

/-- The orbit map of a map into the orbits, read in the section. -/
theorem invFun_orbitMap (he : ∀ t s y, φ t (Φ (s, y)) = Φ (t + s, y)) {Q : P → M} {p : P}
    (hQ : ContinuousAt Q p) (hp : Q p ∈ range Φ) (t : ℝ) :
    (fun q : ℝ × P => invFun Φ (φ q.1 (Q q.2))) =ᶠ[𝓝 (t, p)]
      Prod.map id (fun q => crossing Φ (Q q)) ∘
        fun q : ℝ × P => (q.1 + (invFun Φ (Q q.2)).1, q.2) := by
  have ho : IsOpen (range Φ) := hΦ.isOpenMap.isOpen_range
  filter_upwards [(hQ.comp (x := (t, p)) continuousAt_snd).preimage_mem_nhds (ho.mem_nhds hp)]
    with q hq
  obtain ⟨⟨s, y⟩, hy⟩ := hq
  simp only [comp_apply, Prod.map_apply, id_eq] at hy ⊢
  rw [← hy, he, crossing_apply hi, leftInverse_invFun hi, leftInverse_invFun hi]

omit hΦ hi [Nonempty N] in
/-- The differential of a shift of time by a function of the point. -/
theorem hasMFDerivAt_timeShift {τ : P → ℝ} {p : P} (hτ : MDifferentiableAt J' 𝓘(ℝ, ℝ) τ p)
    (t : ℝ) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod J') (𝓘(ℝ, ℝ).prod J') (fun q : ℝ × P => (q.1 + τ q.2, q.2)) (t, p)
      (ContinuousLinearMap.id ℝ (ℝ × F') +
        (((show F' →L[ℝ] ℝ from mfderiv J' 𝓘(ℝ, ℝ) τ p).comp
          (ContinuousLinearMap.snd ℝ ℝ F')).prod (0 : ℝ × F' →L[ℝ] F'))) := by
  have h := ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := J') (t, p)).add
    (hτ.hasMFDerivAt.comp (t, p) (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := J') (t, p)))).prodMk
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := J') (t, p))
  refine h.congr_mfderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  exact Prod.ext rfl (add_zero (v : ℝ × F').2).symm

variable (he : ∀ t s y, φ t (Φ (s, y)) = Φ (t + s, y)) {Q : P → M} {p : P}
  (hQ : ContMDiffAt J' I ∞ Q p) (hp : Q p ∈ range Φ)
  (hΨd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J') I (fun q : ℝ × P => φ q.1 (Q q.2)) (0, p))
  (hΨ : Bijective (mfderiv (𝓘(ℝ, ℝ).prod J') I (fun q : ℝ × P => φ q.1 (Q q.2)) (0, p)))
include he hQ hp hΨd hΨ

/-- The crossing of a map moved off itself by the flow has bijective differential. -/
theorem bijective_mfderiv_crossing_comp :
    Bijective (mfderiv J' J (fun q => crossing Φ (Q q)) p) := by
  set τ : P → ℝ := fun q => (invFun Φ (Q q)).1
  have hτ : MDifferentiableAt J' 𝓘(ℝ, ℝ) τ p :=
    ((((isLocalDiffeomorphAt_invFun_orbits hΦ hi hp).contMDiffAt).comp p hQ).fst).mdifferentiableAt
      (by simp)
  have hG := (contMDiffAt_crossing_comp hΦ hi hQ hp).mdifferentiableAt (by simp)
  have hT := hasMFDerivAt_timeShift hτ 0
  have hΨ0 : φ 0 (Q p) ∈ range Φ := by
    obtain ⟨⟨s, y⟩, hy⟩ := hp
    exact ⟨(0 + s, y), by rw [← he, hy]⟩
  have hinv := isLocalDiffeomorphAt_invFun_orbits hΦ hi hΨ0
  have hPd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J') (𝓘(ℝ, ℝ).prod J)
      (Prod.map (id : ℝ → ℝ) fun q => crossing Φ (Q q)) ((0 : ℝ) + τ p, p) :=
    mdifferentiableAt_id.prodMap hG
  have hbij : Bijective (mfderiv (𝓘(ℝ, ℝ).prod J') (𝓘(ℝ, ℝ).prod J)
      (invFun Φ ∘ fun q : ℝ × P => φ q.1 (Q q.2)) (0, p)) := by
    rw [mfderiv_comp (0, p) (hinv.mdifferentiableAt (by simp)) hΨd]
    exact (hinv.mfderivToContinuousLinearEquiv (by simp)).bijective.comp hΨ
  rw [show (invFun Φ ∘ fun q : ℝ × P => φ q.1 (Q q.2)) =
      fun q : ℝ × P => invFun Φ (φ q.1 (Q q.2)) from rfl,
    (invFun_orbitMap hΦ hi he hQ.continuousAt hp 0).mfderiv_eq,
    mfderiv_comp (0, p) hPd hT.mdifferentiableAt, hT.mfderiv,
    mfderiv_prodMap mdifferentiableAt_id hG, mfderiv_id] at hbij
  set L : ℝ × F' →L[ℝ] ℝ × F' := ((show F' →L[ℝ] ℝ from mfderiv J' 𝓘(ℝ, ℝ) τ p).comp
    (ContinuousLinearMap.snd ℝ ℝ F')).prod (0 : ℝ × F' →L[ℝ] F')
  have hTb : Bijective (ContinuousLinearMap.id ℝ (ℝ × F') + L) := by
    have hLL : ∀ v, L (L v) = 0 := fun v =>
      Prod.ext ((show F' →L[ℝ] ℝ from mfderiv J' 𝓘(ℝ, ℝ) τ p).map_zero) rfl
    refine bijective_iff_has_inverse.2 ⟨fun v => v - L v, fun v => ?_, fun v => ?_⟩ <;> simp [hLL]
  have hbij' : Bijective (Prod.map (id : ℝ → ℝ)
      (show F' →L[ℝ] F from mfderiv J' J (fun q => crossing Φ (Q q)) p) ∘
        (ContinuousLinearMap.id ℝ (ℝ × F') + L)) := hbij
  exact (Prod.map_bijective.1 ((Bijective.of_comp_iff _ hTb).1 hbij')).2

/-- The crossing of a map moved off itself by the flow has the sign of its orbit map. -/
theorem preservesAt_crossing_comp [IsManifold I 1 M] [IsManifold J 1 N] [IsManifold J' 1 P]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ F']
    {oM : Manifold.Orientation I M} {o : Manifold.Orientation J N}
    {oP : Manifold.Orientation J' P}
    (hor : (lineOrientation.prod o).Preserves oM Φ)
    (hΨo : (lineOrientation.prod oP).PreservesAt oM (fun q : ℝ × P => φ q.1 (Q q.2)) (0, p)) :
    oP.PreservesAt o (fun q => crossing Φ (Q q)) p := by
  have hbij := bijective_mfderiv_crossing_comp hΦ hi he hQ hp hΨd hΨ
  set τ : P → ℝ := fun q => (invFun Φ (Q q)).1
  have hτ : MDifferentiableAt J' 𝓘(ℝ, ℝ) τ p :=
    ((((isLocalDiffeomorphAt_invFun_orbits hΦ hi hp).contMDiffAt).comp p hQ).fst).mdifferentiableAt
      (by simp)
  have hG := (contMDiffAt_crossing_comp hΦ hi hQ hp).mdifferentiableAt (by simp)
  have hT := hasMFDerivAt_timeShift hτ 0
  have hΨ0 : φ 0 (Q p) ∈ range Φ := by
    obtain ⟨⟨s, y⟩, hy⟩ := hp
    exact ⟨(0 + s, y), by rw [← he, hy]⟩
  obtain ⟨z, hz⟩ := hΨ0
  have hΨ0' : φ 0 (Q p) ∈ range Φ := ⟨z, hz⟩
  -- the inverse of the orbit map preserves orientation
  have hinv : oM.PreservesAt (lineOrientation.prod o) (invFun Φ) (φ 0 (Q p)) := by
    have hd : MDifferentiableAt I (𝓘(ℝ, ℝ).prod J) (invFun Φ) (φ 0 (Q p)) :=
      (isLocalDiffeomorphAt_invFun_orbits hΦ hi hΨ0').mdifferentiableAt (by simp)
    rw [← hz] at hd ⊢
    refine (hor z).of_comp_right ?_ hd ((hΦ z).mdifferentiableAt (by simp))
    rw [show invFun Φ ∘ Φ = id from funext (leftInverse_invFun hi)]
    exact Manifold.Orientation.preservesAt_id _ z
  have h := (Manifold.Orientation.PreservesAt.comp (f := fun q : ℝ × P => φ q.1 (Q q.2))
    (x := ((0 : ℝ), p)) hinv hΨo
    ((isLocalDiffeomorphAt_invFun_orbits hΦ hi hΨ0').mdifferentiableAt
    (by simp)) hΨd).congr_of_eventuallyEq (invFun_orbitMap hΦ hi he hQ.continuousAt hp 0)
  have hTo : (lineOrientation.prod oP).PreservesAt (lineOrientation.prod oP)
      (fun q : ℝ × P => (q.1 + τ q.2, q.2)) (0, p) := by
    refine Manifold.Orientation.preservesAt_of_hasMFDerivAt_id_add _ _ ?_ hT
      (by rw [Manifold.Orientation.prod_toFun, Manifold.Orientation.prod_toFun]; rfl)
    exact ContinuousLinearMap.ext fun v =>
      Prod.ext ((show F' →L[ℝ] ℝ from mfderiv J' 𝓘(ℝ, ℝ) τ p).map_zero) rfl
  have hPd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J') (𝓘(ℝ, ℝ).prod J)
      (Prod.map (id : ℝ → ℝ) fun q => crossing Φ (Q q)) ((0 : ℝ) + τ p, p) :=
    mdifferentiableAt_id.prodMap hG
  exact Manifold.Orientation.PreservesAt.snd_of_prodMap
    (hTo.of_comp_right h hPd hT.mdifferentiableAt) (Manifold.Orientation.preservesAt_id _ _) hbij
    mdifferentiableAt_id hG

end HandleCalculus

end
