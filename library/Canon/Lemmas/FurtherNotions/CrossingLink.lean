/-
The link in which a surface crosses the sphere of a ball.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward

/-!
# A surface crosses the sphere of a ball in one link

The link in which a framed oriented surface crosses the boundary sphere of a parametrised ball is
determined by the surface and the ball, with its orientation and its framing.

## Main results

* `FurtherNotions.CrossingLink.eq_of_crosses`: the surface and the ball determine the link.
-/

open scoped Manifold ContDiff Topology
open Metric Module Lasagna

noncomputable section

namespace FurtherNotions.CrossingLink

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The inclusion of the unit sphere. -/
abbrev incl (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4) := p

omit [T2Space W] in
/-- The parametrisation of a ball is injective on the closed unit ball, and so is its
differential. -/
theorem injective_ball (φ : Ball o) : Set.InjOn φ.toFun (closedBall 0 1) ∧
    ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Function.Injective (mfderiv (𝓡 4) I φ.toFun p) := by
  obtain ⟨U, -, hcU, -, hinj, hpos, -⟩ := φ.exists_open'
  refine ⟨hinj.mono hcU, fun p hp => ?_⟩
  obtain ⟨e, he, -⟩ := hpos p (hcU hp)
  exact fun v w h => e.injective (by rw [he, he]; exact h)

omit [T2Space W] in
/-- The differential of the parametrised sphere goes through the space around it. -/
theorem mfderiv_sphereMap (φ : Ball o) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : TangentSpace (𝓡 3) p) :
    mfderiv (𝓡 3) I φ.sphereMap p v =
      mfderiv (𝓡 4) I φ.toFun p (mfderiv (𝓡 3) (𝓡 4) incl p v) :=
  DFunLike.congr_fun (mfderiv_comp p (φ.mdifferentiableAt_toFun (sphere_subset_closedBall p.2))
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))) v

/-- The vectors of the sphere are orthogonal to its points. -/
theorem inner_eq_zero (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) p)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : mfderiv (𝓡 3) (𝓡 4) incl p v = u) :
    inner ℝ u (p : EuclideanSpace ℝ (Fin 4)) = 0 := by
  have h := range_mvfderiv_subtypeVal (n := 3) p
  have hmem : u ∈ (ℝ ∙ (p : EuclideanSpace ℝ (Fin 4)))ᗮ := h ▸ ⟨v, hu⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 hmem

/-- Positive multiples of directions of a link are directions of it. -/
theorem smul_mem_tangents (K : SphereLink) {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {v : TangentSpace (𝓡 3) p}
    (hv : (⟨p, v⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ K.tangents)
    {c : ℝ} (hc : 0 < c) :
    (⟨p, c • v⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ K.tangents := by
  obtain ⟨n, L, ν, -, -, -, -, hT, -⟩ := K.exists_parametrization'
  rw [hT] at hv ⊢
  obtain ⟨i, t, a, ha, e⟩ := hv
  obtain rfl : p = L i t := congrArg Bundle.TotalSpace.proj e
  obtain rfl : v = a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) :=
    eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e).2
  exact ⟨i, t, c * a, mul_pos hc ha, by rw [mul_smul]⟩

/-- A link has a framing vector exactly at its points. -/
theorem mem_carrier_iff (K : SphereLink) {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    p ∈ K.carrier ↔ ∃ v ∈ K.framing, v.proj = p := by
  obtain ⟨n, L, ν, -, -, hν, -, hT, hF⟩ := K.exists_parametrization'
  rw [OrientedFramedLink.carrier, hT, hF]
  constructor
  · rintro ⟨_, ⟨i, t, -, -, rfl⟩, rfl⟩
    exact ⟨ν i t, ⟨i, t, rfl⟩, hν i t⟩
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, (hν i t).symm⟩

/-- The points of a link are determined by those in which the surface crosses the sphere. -/
theorem carrier_subset {S S' : Surface I W} {φ : Ball o} {K K' : SphereLink}
    (hS : S.carrier = S'.carrier) (h : S.Crosses φ K) (h' : S'.Crosses φ K') :
    K.carrier ⊆ K'.carrier := fun p hp => by
  have h1 := h'.1
  rw [← hS, h.1] at h1
  obtain ⟨q, hq, e⟩ := h1.subset ⟨p, hp, rfl⟩
  rwa [← Subtype.ext ((injective_ball φ).1 (sphere_subset_closedBall q.2)
    (sphere_subset_closedBall p.2) e)]

/-- Two links in which an oriented surface, with any framings, crosses a sphere have the same
directions. -/
theorem tangents_subset {S S' : Surface I W} {φ : Ball o} {K K' : SphereLink}
    (hS : S.carrier = S'.carrier) (hf : S'.frames ⊆ S.frames) (h : S.Crosses φ K)
    (h' : S'.Crosses φ K') : K.tangents ⊆ K'.tangents := by
  rintro ⟨p', x⟩ hx
  obtain ⟨⟨p, y⟩, hy, hpp⟩ := carrier_subset hS h h' ⟨_, hx, rfl⟩
  obtain rfl : p = p' := hpp
  obtain ⟨a, ha, hfa⟩ := h.2.1 _ hx
  obtain ⟨b, hb, hfb⟩ := h'.2.1 _ hy
  replace hfb := hf hfb
  obtain ⟨S', _, _, _, _, _, oS, ι, ν, -, hinj, hd, -, -, -, -, -, hF, -⟩ :=
    S.exists_parametrization'
  rw [hF] at hfa hfb
  obtain ⟨s, e, he, e1⟩ := hfa
  obtain ⟨t, f, hf, e2⟩ := hfb
  simp only [Prod.mk.injEq] at e1 e2
  obtain rfl : s = t := hinj ((congrArg Bundle.TotalSpace.proj e1.1).symm.trans
    (congrArg Bundle.TotalSpace.proj e2.1))
  -- everything happens in the tangent space of the ball
  let A : EuclideanSpace ℝ (Fin 4) →L[ℝ] E := mfderiv (𝓡 4) I φ.toFun p
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 3) (𝓡 4) incl p
  let J : TangentSpace (𝓡∂ 2) s →L[ℝ] E := mfderiv (𝓡∂ 2) I ι s
  have hA : Function.Injective A := (injective_ball φ).2 p (sphere_subset_closedBall p.2)
  have ea : A a = J (e 0) := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e1.1).2
  have ex : A (B x) = J (e 1) := (mfderiv_sphereMap φ p x).symm.trans
    (eq_of_heq (Bundle.TotalSpace.ext_iff.1 e1.2).2)
  have eb : A b = J (f 0) := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e2.1).2
  have ey : A (B y) = J (f 1) := (mfderiv_sphereMap φ p y).symm.trans
    (eq_of_heq (Bundle.TotalSpace.ext_iff.1 e2.2).2)
  have hpos : 0 < e.det f := (e.orientation_eq_iff_det_pos f).1 (he.trans hf.symm)
  rw [Basis.det_apply, Matrix.det_fin_two] at hpos
  simp only [Basis.toMatrix_apply] at hpos
  have hJ (i : Fin 2) : J (f i) = e.repr (f i) 0 • J (e 0) + e.repr (f i) 1 • J (e 1) := by
    have := congrArg J (e.sum_repr (f i))
    rwa [Fin.sum_univ_two, map_add, map_smul, map_smul, eq_comm] at this
  have hb' : b = e.repr (f 0) 0 • a + e.repr (f 0) 1 • B x := hA <| by
    rw [eb, hJ, ← ea, ← ex, map_add, map_smul, map_smul]
  have hy' : B y = e.repr (f 1) 0 • a + e.repr (f 1) 1 • B x := hA <| by
    rw [ey, hJ, ← ea, ← ex, map_add, map_smul, map_smul]
  generalize e.repr (f 0) = c at hpos hb'
  generalize e.repr (f 1) = d at hpos hy'
  have hx0 : inner ℝ (B x) (p : EuclideanSpace ℝ (Fin 4)) = 0 := inner_eq_zero p x rfl
  have ha' : 0 < inner ℝ a (p : EuclideanSpace ℝ (Fin 4)) := ha
  have hb0 : 0 < inner ℝ b (p : EuclideanSpace ℝ (Fin 4)) := hb
  have hd0 : d 0 = 0 := by
    have := inner_eq_zero p y (hy' : _ = _)
    rw [inner_add_left, inner_smul_left, inner_smul_left, hx0, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right ha'.ne'
  have hc0 : 0 < c 0 := by
    rw [hb', inner_add_left, inner_smul_left, inner_smul_left, hx0, mul_zero, add_zero] at hb0
    exact pos_of_mul_pos_left hb0 ha'.le
  rw [hd0, zero_mul, sub_zero] at hpos
  have hd1 : 0 < d 1 := pos_of_mul_pos_right hpos hc0.le
  obtain rfl : (d 1)⁻¹ • y = x := by
    refine injective_mvfderiv_subtypeVal_sphere (n := 3) p ((B.map_smul (d 1)⁻¹ y).trans ?_)
    rw [hy', hd0, zero_smul, zero_add, inv_smul_smul₀ hd1.ne']
    rfl
  exact smul_mem_tangents K' hy (inv_pos.2 hd1)

/-- Two links in which a surface crosses a sphere have the same framing. -/
theorem framing_subset {S : Surface I W} {φ : Ball o} {K K' : SphereLink} (h : S.Crosses φ K)
    (h' : S.Crosses φ K') : K.framing ⊆ K'.framing := by
  intro v hv
  obtain ⟨w, hw, hwv⟩ :=
    (mem_carrier_iff K').1 (carrier_subset rfl h h' ((mem_carrier_iff K).2 ⟨v, hv, rfl⟩))
  have hvS := h.2.2 ⟨v, hv, rfl⟩
  have hwS := h'.2.2 ⟨w, hw, rfl⟩
  obtain ⟨S', _, _, _, _, _, -, ι, ν, -, hinj, -, -, hν, -, -, -, -, hN⟩ :=
    S.exists_parametrization'
  rw [hN] at hvS hwS
  obtain ⟨s, hs⟩ := hvS
  obtain ⟨t, ht⟩ := hwS
  obtain ⟨p, x⟩ := v
  obtain ⟨q, y⟩ := w
  obtain rfl : q = p := hwv
  obtain rfl : s = t := hinj (by rw [← hν, ← hν, hs, ht]; rfl)
  have e := eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hs.symm.trans ht)).2
  obtain rfl : x = y := injective_mvfderiv_subtypeVal_sphere (n := 3) q <|
    (injective_ball φ).2 q (sphere_subset_closedBall q.2)
      ((mfderiv_sphereMap φ q x).symm.trans (e.trans (mfderiv_sphereMap φ q y)))
  exact hw

/-- **The surface and the ball determine the link** in which the surface crosses the sphere of the
ball, with its orientation and its framing. -/
theorem eq_of_crosses {S : Surface I W} {φ : Ball o} {K K' : SphereLink} (h : S.Crosses φ K)
    (h' : S.Crosses φ K') : K = K' :=
  OrientedFramedLink.ext
    ((tangents_subset rfl subset_rfl h h').antisymm (tangents_subset rfl subset_rfl h' h))
    ((framing_subset h h').antisymm (framing_subset h' h))

end FurtherNotions.CrossingLink
