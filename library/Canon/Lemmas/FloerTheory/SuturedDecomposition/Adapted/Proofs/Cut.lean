/-
The cut of the surface of a diagram by a slab.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabCurves
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabZeros
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.EndFunctionEdges

/-!
# The cut of a surface by a slab

Let the field of a balanced diagram be that of a slab on it.  On the two sides of the slab the
fibre coordinate is regular on the level zero, also along the sutures: it is constant along the
field, and the height is not.  So the surface has points on both sides near each of its points on
a side, and the points over the slab form a region with its edges on the sides, which is not the
whole surface as a suture leaves every slab.

## Main results

* `FarFloer.Sutured.exists_side_vector`: a vector on the level across a side.
* `FarFloer.Sutured.deriv_fibre_suture_ne_zero`: the sutures cross the slices transversally.
* `FarFloer.Sutured.exists_slabCut`: the region and its edges.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}
  {D : BalancedDiagram γ}

/-- A curve through the product neighbourhood along a fibre over the boundary of the surface has
no component normal to the boundary. -/
theorem mfderiv_tube_fibre_apply_zero (S : DecomposingSurface γ) {x : S.Surface}
    (hx : x ∈ (𝓡∂ 2).boundary S.Surface) (s : ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, s)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)) 0 = 0 := by
  have hF : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (x, t)) s
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const x s).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s)
  have hd := ((S.isDecomposingTube.1 (x, s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s hF
  have h0 := Manifold.mfderiv_apply_zero_eq_zero (x := s) hd.mdifferentiableAt
    BoundarylessManifold.isInteriorPoint ((S.isDecomposingTube.2.2.2.1 (x, s)).2 hx) (1 : ℝ)
  rw [hd.mfderiv] at h0
  exact h0

/-- On the sides of a slab the field of a diagram keeps the fibre coordinate. -/
theorem mfderiv_fibre_field_side (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {p : S.Surface × ℝ}
    (hp : |p.2| ≤ c) (h0 : a p.1 * Slab.speed c p.2 = 0) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (extend S.tube Prod.snd (0 : M → ℝ)) (S.tube p)
      (D.field (S.tube p))) = 0 := by
  have hp2 : |p.2| ≤ 2 * c := hp.trans (by linarith [hs.pos])
  rw [heq _ ⟨p, abs_le.1 hp, rfl⟩, ← hs.field_eq p hp2]
  exact ((S.mfderiv_fibre_apply p _).trans (hs.field_snd p hp2)).trans h0

/-- The fibre speed vanishes on the sides. -/
theorem speed_eq_zero {c s : ℝ} (h : |s| = c) : Slab.speed c s = 0 := by
  rw [Slab.speed, ← h, sq_abs]
  simp

/-- **A vector across a side.**  At a point of level zero on a side of the slab some vector keeps
the height, is tangent to the boundary there and raises the fibre coordinate at rate one. -/
theorem exists_side_vector (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {p : S.Surface × ℝ}
    (hp : |p.2| = c) (h0 : D.height (S.tube p) = 0) :
    ∃ v : TangentSpace (𝓡∂ 3) (S.tube p),
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (S.tube p) v) = 0 ∧
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (extend S.tube Prod.snd (0 : M → ℝ)) (S.tube p) v) = 1 ∧
      (S.tube p ∈ (𝓡∂ 3).boundary M → (show EuclideanSpace ℝ (Fin 3) from v) 0 = 0) := by
  set q := S.tube p
  let F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q
  let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (extend S.tube Prod.snd (0 : M → ℝ)) q
  let u : EuclideanSpace ℝ (Fin 3) := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p
    ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  let W : EuclideanSpace ℝ (Fin 3) := D.field q
  have hW : 0 < F W := D.mfderiv_height_field_pos_of_eq_zero h0
  have hGW : G W = 0 :=
    mfderiv_fibre_field_side hs heq hp.le (by rw [speed_eq_zero hp, mul_zero])
  have hGu : G u = 1 :=
    S.mfderiv_fibre_apply p ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  refine ⟨(show TangentSpace (𝓡∂ 3) q from u - (F u / F W) • W), ?_, ?_, fun hq => ?_⟩
  · show F (u - (F u / F W) • W) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hW.ne', sub_self]
  · show G (u - (F u / F W) • W) = 1
    rw [map_sub, map_smul, hGW, hGu, smul_zero, sub_zero]
  · have hx := (S.isDecomposingTube.2.2.2.1 p).1 hq
    have hu : u 0 = 0 := mfderiv_tube_fibre_apply_zero S hx p.2
    have hWz : W 0 = 0 := by
      have hq' := hq
      obtain ⟨-, -, -, -, -, -, ⟨-, hm, hR, -⟩, -, hbd⟩ := D.isGradientLike
      rw [γ.boundary_eq, D.tori_eq_empty, union_empty] at hq'
      obtain ⟨i, ⟨z, t⟩, ht, hqe⟩ := mem_iUnion.1 (hq'.resolve_left fun h => h.elim
        (fun h => by simp [hR _ h] at h0) fun h => by simp [hm _ h] at h0)
      obtain ⟨κ, -, hκ⟩ := (hbd _).2.2 i z t (Ioo_subset_Icc_self ht) hqe
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => γ.collar i (z, r)) t :=
        (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
          (by simp)
      have h1 : (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r : ℝ => γ.collar i (z, r)) t (1 : ℝ)) 0 = 0 :=
        Manifold.mfderiv_apply_zero_eq_zero (x := t) hc BoundarylessManifold.isInteriorPoint
          (γ.collar_subset i ⟨_, rfl⟩) (1 : ℝ)
      rw [show W = _ from hκ, PiLp.smul_apply, h1, smul_zero]
    show (u - (F u / F W) • W) 0 = 0
    rw [PiLp.sub_apply, PiLp.smul_apply, hu, hWz, smul_zero, sub_zero]

/-- The fibre coordinate is smooth on the product neighbourhood. -/
theorem contMDiffAt_fibre (S : DecomposingSurface γ) (p : S.Surface × ℝ) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (extend S.tube Prod.snd (0 : M → ℝ)) (S.tube p) :=
  (contMDiffAt_snd.comp _ (S.isLocalDiffeomorph_tube p).localInverse_contMDiffAt
    ).congr_of_eventuallyEq (Manifold.extend_eventuallyEq_comp_localInverse
      S.isDecomposingTube.2.1.injective _ _ (S.isLocalDiffeomorph_tube p))

/-- A point of the product neighbourhood with its fibre coordinate in a set. -/
theorem mem_tube_image_iff (S : DecomposingSurface γ) {q : M} {P : Set ℝ} :
    q ∈ S.tube '' {p | p.2 ∈ P} ↔
      q ∈ range S.tube ∧ extend S.tube Prod.snd (0 : M → ℝ) q ∈ P := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_range_self p, by rwa [S.fibre_apply]⟩
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨p, by rwa [S.fibre_apply] at hp, rfl⟩

/-- The fibre coordinate on the surface is regular at a point on a side. -/
theorem mfderiv_fibre_inclusion_ne_zero (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {r : S.Surface × ℝ}
    (hr : |r.2| = c) {p : D.Surface} (hp : S.tube r = D.inclusion p) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (extend S.tube Prod.snd (0 : M → ℝ) ∘ D.inclusion) p ≠ 0 := by
  intro h1
  obtain ⟨v, hv0, hv1, -⟩ :=
    exists_side_vector hs heq hr (hp ▸ (D.range_inclusion.subset ⟨p, rfl⟩).2)
  have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (extend S.tube Prod.snd (0 : M → ℝ))
      (D.inclusion p) := hp ▸ S.mdifferentiableAt_fibre r
  obtain ⟨e, he⟩ := D.exists_mfderiv_inclusion_eq (p := p)
    (v := (show TangentSpace (𝓡∂ 3) (D.inclusion p) from (show EuclideanSpace ℝ (Fin 3) from v)))
    (by rw [← hp]; exact hv0)
  have h2 := mfderiv_comp_apply p hd ((D.contMDiff p).mdifferentiableAt (by simp)) e
  rw [h1, he] at h2
  exact one_ne_zero (α := ℝ) ((hv1.symm.trans (by rw [hp])).trans h2.symm)

/-- Near a point of the surface on a side there are points of it on both sides of that side. -/
theorem exists_fibre_lt_and_gt (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {r : S.Surface × ℝ}
    (hr : |r.2| = c) {p : D.Surface} (hp : S.tube r = D.inclusion p) {N : Set D.Surface}
    (hN : N ∈ 𝓝 p) :
    (∃ p' ∈ N, D.inclusion p' ∈ S.tube '' {u | u.2 ∈ Iio r.2}) ∧
      ∃ p' ∈ N, D.inclusion p' ∈ S.tube '' {u | u.2 ∈ Ioi r.2} := by
  set φ : D.Surface → ℝ := extend S.tube Prod.snd (0 : M → ℝ) ∘ D.inclusion with hφ
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ p :=
    (hp ▸ S.mdifferentiableAt_fibre r : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) _ (D.inclusion p)).comp p
      ((D.contMDiff p).mdifferentiableAt (by simp))
  have hφp : φ p = r.2 := by rw [hφ, comp_apply, ← hp, S.fibre_apply]
  have hrange : ∀ᶠ p' in 𝓝 p, p' ∈ N ∧ D.inclusion p' ∈ range S.tube := inter_mem hN
    ((D.contMDiff.continuous.tendsto p).eventually
      (S.isDecomposingTube.2.1.isOpen_range.mem_nhds ⟨r, hp⟩))
  have hne := mfderiv_fibre_inclusion_ne_zero hs heq hr hp
  refine ⟨?_, ?_⟩ <;> by_contra hcon <;> push Not at hcon <;>
    refine hne (ContinuousLinearMap.ext fun u =>
      mfderiv_apply_eq_zero_of_isLocalExtr (g := φ) ?_ hd fun t => by simp)
  · refine Or.inr (hrange.mono fun p' hp' => not_lt.1 fun hlt => hcon p' hp'.1 ?_)
    exact (mem_tube_image_iff S).2 ⟨hp'.2, hφp ▸ hlt⟩
  · refine Or.inl (hrange.mono fun p' hp' => not_lt.1 fun hlt => hcon p' hp'.1 ?_)
    exact (mem_tube_image_iff S).2 ⟨hp'.2, hφp ▸ hlt⟩

/-- **The sutures cross the slices transversally**: along a suture the fibre coordinate has no
critical point in the closed slab. -/
theorem deriv_fibre_suture_ne_zero (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {i : Fin γ.numAnnuli}
    {z : Circle} (hz : γ.suture i z ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}) :
    deriv (fun θ : ℝ => extend S.tube Prod.snd (0 : M → ℝ) (γ.suture i (z * Circle.exp θ))) 0
      ≠ 0 := by
  obtain ⟨p, hp, hpq⟩ := hz
  intro hder
  set q := γ.collar i (z, 0)
  have hpq' : S.tube p = q := hpq
  have hqb : q ∈ (𝓡∂ 3).boundary M := γ.collar_subset i ⟨_, rfl⟩
  have hx : p.1 ∈ (𝓡∂ 2).boundary S.Surface := (S.isDecomposingTube.2.2.2.1 p).1 (hpq' ▸ hqb)
  let φ : M → ℝ := extend S.tube Prod.snd (0 : M → ℝ)
  let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q
  have hφd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q := hpq' ▸ S.mdifferentiableAt_fibre p
  set k₁ : ℝ → M := fun θ => γ.collar i (z * Circle.exp θ, 0)
  set k₂ : ℝ → M := fun r => γ.collar i (z, r)
  have hk₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) k₁ 0 :=
    (((γ.collar i).contMDiff.comp (((contMDiff_mul_left (I := 𝓡 1) (n := ∞) (a := z)).comp
      contMDiff_circleExp).prodMk contMDiff_const)) 0).mdifferentiableAt (by simp)
  have hk₂ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) k₂ 0 :=
    (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) 0).mdifferentiableAt
      (by simp)
  have hk₁0 : k₁ 0 = q := by simp [k₁, q]
  let eθ : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) k₁ 0 (1 : ℝ)
  let et : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) k₂ 0 (1 : ℝ)
  let ν : EuclideanSpace ℝ (Fin 3) := -EuclideanSpace.single 0 (1 : ℝ)
  have hθ0 : eθ 0 = 0 := Manifold.mfderiv_apply_zero_eq_zero (x := (0 : ℝ)) hk₁
    BoundarylessManifold.isInteriorPoint (γ.collar_subset i ⟨_, rfl⟩) (1 : ℝ)
  have ht0 : et 0 = 0 := Manifold.mfderiv_apply_zero_eq_zero (x := (0 : ℝ)) hk₂
    BoundarylessManifold.isInteriorPoint (γ.collar_subset i ⟨_, rfl⟩) (1 : ℝ)
  obtain ⟨b, hb, -⟩ := γ.positive i z 0 (show TangentSpace (𝓡∂ 3) q from ν)
    ((Manifold.isOutwardPointing_iff_apply_zero_neg q ν).2 ⟨hqb, by simp [ν]⟩)
  -- the differential of the fibre coordinate kills the two velocities
  have hGt : G et = 0 := by
    obtain ⟨κ, hκ, hκv⟩ :=
      (D.isGradientLike.2.2.2.2.2.2.2.2 q).2.2 i z 0 (by norm_num) rfl
    have h1 := mfderiv_fibre_field_side hs heq (abs_le.2 hp)
      (by rw [hs.factor_boundary _ hx, zero_mul])
    rw [hpq'] at h1
    have h2 : G (κ • et) = 0 := Eq.trans
      (congrArg G (show (κ • et : EuclideanSpace ℝ (Fin 3)) = D.field q from hκv.symm)) h1
    rw [map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hκ.ne'
  have hGθ : G eθ = 0 := by
    have hd := Manifold.hasDerivAt_comp_of_hasMFDerivAt (γ := k₁) (hk₁0 ▸ hφd)
      (v := (show TangentSpace (𝓡∂ 3) (k₁ 0) from eθ)) (hk₁.hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm))
    rw [show (fun θ : ℝ => φ (k₁ θ)) = fun θ => φ (γ.suture i (z * Circle.exp θ)) from rfl] at hd
    have h2 := hd.deriv.symm.trans hder
    rw [hk₁0] at h2
    exact h2
  let u : EuclideanSpace ℝ (Fin 3) := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p
    ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  have hu0 : u 0 = 0 := mfderiv_tube_fibre_apply_zero S hx p.2
  have hG : G = -(G ν) • EuclideanSpace.proj (0 : Fin 3) := by
    refine ContinuousLinearMap.coe_injective (b.ext fun k => ?_)
    rw [hb k]
    show G _ = (-(G ν) • EuclideanSpace.proj (0 : Fin 3)) _
    generalize Fin.cast finrank_euclideanSpace_fin k = l
    fin_cases l
    · show G ν = -(G ν) * ν 0
      simp [ν]
    · show G eθ = -(G ν) * eθ 0
      rw [hGθ, hθ0, mul_zero]
    · show G et = -(G ν) * et 0
      rw [hGt, ht0, mul_zero]
  have h3 : G u = 1 := by
    have := S.mfderiv_fibre_apply p ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
    rw [hpq'] at this
    exact this
  rw [hG] at h3
  exact zero_ne_one ((show (-(G ν) • EuclideanSpace.proj (0 : Fin 3)) u = -(G ν) * u 0 from rfl
    ).trans (by rw [hu0, mul_zero]) |>.symm.trans h3)

/-- A balanced manifold that is not empty has a suture. -/
theorem exists_suture (hγ : γ.IsBalanced) [Nonempty M] : Nonempty (Fin γ.numAnnuli) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨x, -, hx⟩ := hγ.1 x₀
  obtain ⟨y, -, hy⟩ := hγ.2.2 x hx
  obtain ⟨i, -⟩ := mem_iUnion.1 hy
  exact ⟨i⟩

/-- **The cut by a slab.**  The points of the surface over the closed slab form a region; its
edges are the points on the two sides, and they make up its frontier. -/
theorem exists_slabCut (hs : S.IsSlab c g w V a h X U Z) (hγ : γ.IsBalanced) [Nonempty M]
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) :
    ∃ C : SurfaceCut D.Surface,
      (∀ p, p ∈ C.region ↔ D.inclusion p ∈ S.tube '' {r | r.2 ∈ Icc (-c) c}) ∧
      (∀ p, p ∈ C.edgeA ↔ ∃ x, S.tube (x, -c) = D.inclusion p) ∧
      (∀ p, p ∈ C.edgeB ↔ ∃ x, S.tube (x, c) = D.inclusion p) ∧
      (∀ p, p ∈ interior C.region ↔ D.inclusion p ∈ S.tube '' {r | r.2 ∈ Ioo (-c) c}) ∧
      frontier C.region = C.edgeA ∪ C.edgeB ∧ closure (interior C.region) = C.region := by
  have hc := hs.pos
  set φ := extend S.tube Prod.snd (0 : M → ℝ)
  set R : Set D.Surface := D.inclusion ⁻¹' (S.tube '' {r | r.2 ∈ Icc (-c) c})
  have hR : IsClosed R :=
    (DecomposingSurface.isClosed_tube_image isClosed_Icc subset_rfl).preimage
      D.contMDiff.continuous
  have hside : ∀ d : ℝ, |d| = c → IsClosed {p : D.Surface | ∃ x, S.tube (x, d) = D.inclusion p} :=
    fun d hd => by
      rw [show {p : D.Surface | ∃ x, S.tube (x, d) = D.inclusion p} =
        D.inclusion ⁻¹' (S.tube '' {r | r.2 ∈ ({d} : Set ℝ)}) from Set.ext fun p =>
          ⟨fun ⟨x, hx⟩ => ⟨(x, d), rfl, hx⟩, fun ⟨r, hr, hrp⟩ =>
            ⟨r.1, (congrArg S.tube (show (r.1, d) = r from
              Prod.ext rfl (mem_singleton_iff.1 hr).symm)).trans hrp⟩⟩]
      exact (DecomposingSurface.isClosed_tube_image isClosed_singleton
        (singleton_subset_iff.2 (abs_le.1 hd.le))).preimage D.contMDiff.continuous
  have hca : |-c| = c := by rw [abs_neg, abs_of_pos hc]
  have hint : ∀ p, p ∈ interior R ↔ D.inclusion p ∈ S.tube '' {r | r.2 ∈ Ioo (-c) c} := by
    refine fun p => ⟨fun hp => ?_, fun hp => mem_interior_iff_mem_nhds.2 (mem_of_superset
      (((S.isDecomposingTube.2.1.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).preimage
        D.contMDiff.continuous).mem_nhds hp)
      (preimage_mono (image_mono fun r hr => Ioo_subset_Icc_self hr)))⟩
    obtain ⟨r, hr, hrp⟩ := interior_subset hp
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun he => ?_, lt_of_le_of_ne hr.2 fun he => ?_⟩, hrp⟩
    · obtain ⟨⟨p', hp', hlt⟩, -⟩ := exists_fibre_lt_and_gt hs heq (by rw [← he, hca]) hrp
        (mem_interior_iff_mem_nhds.1 hp)
      have h1 := ((mem_tube_image_iff S).1 hp').2.1
      have h2 : φ (D.inclusion p') < r.2 := ((mem_tube_image_iff S).1 hlt).2
      exact absurd h2 (not_lt.2 (he ▸ h1))
    · obtain ⟨-, p', hp', hgt⟩ := exists_fibre_lt_and_gt hs heq (by rw [he, abs_of_pos hc]) hrp
        (mem_interior_iff_mem_nhds.1 hp)
      have h1 := ((mem_tube_image_iff S).1 hp').2.2
      have h2 : r.2 < φ (D.inclusion p') := ((mem_tube_image_iff S).1 hgt).2
      exact absurd h2 (not_lt.2 (he.symm ▸ h1))
  have hfr : frontier R = {p | ∃ x, S.tube (x, -c) = D.inclusion p} ∪
      {p | ∃ x, S.tube (x, c) = D.inclusion p} := by
    rw [hR.frontier_eq]
    ext p
    refine ⟨fun ⟨⟨r, hr, hrp⟩, hn⟩ => ?_, fun hp => ?_⟩
    · rw [hint] at hn
      rcases hr.1.eq_or_lt with he | he
      · exact Or.inl ⟨r.1, by rw [he, ← hrp]⟩
      rcases hr.2.eq_or_lt with he' | he'
      · exact Or.inr ⟨r.1, by rw [← he', ← hrp]⟩
      exact absurd ⟨r, ⟨he, he'⟩, hrp⟩ hn
    · obtain ⟨d, hd, x, hx⟩ : ∃ d, (d = -c ∨ d = c) ∧ ∃ x, S.tube (x, d) = D.inclusion p :=
        hp.elim (fun h => ⟨_, Or.inl rfl, h⟩) fun h => ⟨_, Or.inr rfl, h⟩
      refine ⟨⟨(x, d), by rcases hd with rfl | rfl <;> constructor <;> linarith, hx⟩, fun h => ?_⟩
      obtain ⟨r, hr, hrp⟩ := (hint p).1 h
      rw [S.isDecomposingTube.2.1.injective (hrp.trans hx.symm)] at hr
      rcases hd with rfl | rfl <;> simp at hr
  have hne : Rᶜ.Nonempty := by
    by_contra hcon
    rw [nonempty_compl, ne_eq, not_not] at hcon
    obtain ⟨i⟩ := exists_suture hγ
    have hsub : ∀ z, γ.suture i z ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} := fun z => by
      by_contra hz
      obtain ⟨O, -, -, hON, -, K', -, hKO, -, -, -, y, hy, -⟩ :=
        D.exists_slit_surface (γ.collar_subset i ⟨(z, 0), rfl⟩)
          (D.isGradientLike.2.2.2.2.2.2.1.2.2.2 i z)
          ((DecomposingSurface.isClosed_tube_image (S := S) (c := c) isClosed_Icc
            subset_rfl).isOpen_compl.mem_nhds hz)
      obtain ⟨p, rfl⟩ := hy.2
      exact (hON (hKO hy) : D.inclusion p ∉ S.tube '' {r | r.2 ∈ Icc (-c) c})
        (hcon.ge (mem_univ p))
    have hcont : Continuous fun z => φ (γ.suture i z) := continuous_iff_continuousAt.2 fun z => by
      obtain ⟨r, -, hr⟩ := hsub z
      exact ContinuousAt.comp (g := φ) (hr ▸ (S.mdifferentiableAt_fibre r).continuousAt)
        ((γ.collar i).contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
    refine deriv_fibre_suture_ne_zero hs heq (hsub z₀) ((show IsLocalMax
      (fun θ : ℝ => φ (γ.suture i (z₀ * Circle.exp θ))) 0 from
        Eventually.of_forall fun θ => ?_).deriv_eq_zero)
    simpa using hz₀ (mem_univ (z₀ * Circle.exp θ))
  refine ⟨⟨R, _, _, hR, hside (-c) hca, hside c (abs_of_pos hc), ?_, ?_, ?_, hfr.le, hne⟩,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, hint, hfr, ?_⟩
  · exact fun p ⟨x, hx⟩ => ⟨(x, -c), ⟨le_rfl, by linarith⟩, hx⟩
  · exact fun p ⟨x, hx⟩ => ⟨(x, c), ⟨by linarith, le_rfl⟩, hx⟩
  · refine disjoint_left.2 fun p ⟨x, hx⟩ ⟨y, hy⟩ => ?_
    have := congrArg Prod.snd (S.isDecomposingTube.2.1.injective (hx.trans hy.symm))
    simp only at this
    linarith
  refine (closure_minimal interior_subset hR).antisymm fun p hp => ?_
  obtain ⟨r, hr, hrp⟩ := hp
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  by_cases h1 : r.2 ∈ Ioo (-c) c
  · exact ⟨p, mem_of_mem_nhds hN, (hint p).2 ⟨r, h1, hrp⟩⟩
  have hrc : |r.2| = c := le_antisymm (abs_le.2 hr) (not_lt.1 fun h2 => h1 (abs_lt.1 h2))
  have hnear : D.inclusion ⁻¹' (S.tube '' {u : S.Surface × ℝ | |u.2 - r.2| < 2 * c}) ∈ 𝓝 p :=
    ((S.isDecomposingTube.2.1.isOpenMap _
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)).preimage
        D.contMDiff.continuous).mem_nhds ⟨r, by simpa using hc, hrp⟩
  obtain ⟨⟨p₁, ⟨hp₁N, u₁, hu₁, hu₁p⟩, v₁, hv₁, hv₁p⟩, p₂, ⟨hp₂N, u₂, hu₂, hu₂p⟩, v₂, hv₂, hv₂p⟩ :=
    exists_fibre_lt_and_gt hs heq hrc hrp (inter_mem hN hnear)
  rw [S.isDecomposingTube.2.1.injective (hv₁p.trans hu₁p.symm)] at hv₁
  rw [S.isDecomposingTube.2.1.injective (hv₂p.trans hu₂p.symm)] at hv₂
  simp only [mem_ofPred_eq, abs_lt, mem_Iio, mem_Ioi] at hu₁ hu₂ hv₁ hv₂
  rcases (abs_eq hc.le).1 hrc with he | he
  · exact ⟨p₁, hp₁N, (hint p₁).2 ⟨u₁, ⟨by linarith, by linarith⟩, hu₁p⟩⟩
  · exact ⟨p₂, hp₂N, (hint p₂).2 ⟨u₂, ⟨by linarith, by linarith⟩, hu₂p⟩⟩

end FarFloer.Sutured
