/-
Legendrian parametrisations of unit conormal tori.
-/
import Canon.Lemmas.KnotContact.TorusCoordinates
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.FurtherProofs.ConormalTorus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The unit conormal torus is the image of a Legendrian embedding

A smooth field of unit normals along a knot gives coordinates on its unit conormal torus, the
parameter of the knot and an angle. They make the torus the image of a Legendrian embedding.

## Main definitions

* `FurtherProofs.ConormalTorus.torusParametrisation K N`: the embedding for the normal field `N`.

## Main results

* `FurtherProofs.ConormalTorus.isLegendrianEmbedding_torusParametrisation`: it is Legendrian.
* `FurtherProofs.ConormalTorus.range_torusParametrisation`: its image is the conormal torus.
-/

open Set KnotContact
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.ConormalTorus

/-- The plane covers the two-torus. -/
abbrev torusCover : ℝ × ℝ → Circle × Circle := Prod.map Circle.exp Circle.exp

/-- The covering of the torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_torusCover :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ torusCover :=
  Manifold.isLocalDiffeomorph_circleExp.prodMap Manifold.isLocalDiffeomorph_circleExp

/-- The covering of the torus is surjective. -/
theorem surjective_torusCover : Function.Surjective torusCover := fun x =>
  ⟨(Complex.arg x.1, Complex.arg x.2), Prod.ext (Circle.exp_arg x.1) (Circle.exp_arg x.2)⟩

/-- A map of the torus is a Legendrian embedding if its lift to the plane is an immersion by unit
covectors on which `p dq` vanishes, injective up to periods. -/
theorem isLegendrianEmbedding_of_cover {φ : Circle × Circle → Phase} {G : ℝ × ℝ → Phase}
    (hG : ContDiff ℝ ∞ G) (h : φ ∘ torusCover = G) (hn : ∀ x, ‖(G x).2‖ = 1)
    (hinj : ∀ x y, G x = G y → torusCover x = torusCover y)
    (hd : ∀ x v, fderiv ℝ G x v = 0 → v = 0)
    (hL : ∀ x v, ⟪(G x).2, (fderiv ℝ G x v).1⟫ = 0) : IsLegendrianEmbedding φ := by
  have hG' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Phase) ∞ (φ ∘ torusCover) := by
    rw [h, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hG.contMDiff
  have hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ φ :=
    isLocalDiffeomorph_torusCover.contMDiff_of_comp surjective_torusCover hG'
  have key : ∀ x v, ∃ w : ℝ × ℝ,
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) torusCover x w = v ∧
        (show Phase from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ (torusCover x) v) =
          fderiv ℝ G x w := by
    intro x v
    obtain ⟨w, hw⟩ := ((isLocalDiffeomorph_torusCover x).mfderivToContinuousLinearEquiv
      (by simp)).surjective v
    have hw' : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) torusCover x w = v := hw
    refine ⟨w, hw', ?_⟩
    have hc := mfderiv_comp x (hφ.mdifferentiable (by simp) (torusCover x))
      (isLocalDiffeomorph_torusCover.mdifferentiable (by simp) x)
    have hf : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Phase) G x = fderiv ℝ G x := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    rw [h, hf] at hc
    rw [← hw']
    exact (DFunLike.congr_fun hc w).symm
  have hval : ∀ x, φ (torusCover x) = G x := fun x => congrFun h x
  refine ⟨hφ, fun y => ?_, fun y z hyz => ?_, fun y v w hvw => ?_, fun y v => ?_⟩
  · obtain ⟨x, rfl⟩ := surjective_torusCover y
    rw [hval, hn]
  · obtain ⟨a, rfl⟩ := surjective_torusCover y
    obtain ⟨b, rfl⟩ := surjective_torusCover z
    exact hinj a b (by rwa [← hval, ← hval])
  · obtain ⟨x, rfl⟩ := surjective_torusCover y
    obtain ⟨a, ha, ha'⟩ := key x v
    obtain ⟨b, hb, hb'⟩ := key x w
    have := hd x (a - b) (by rw [map_sub, ← ha', ← hb', sub_eq_zero]; exact hvw)
    rw [← ha, ← hb, sub_eq_zero.1 this]
  · obtain ⟨x, rfl⟩ := surjective_torusCover y
    obtain ⟨a, -, ha'⟩ := key x v
    rw [ha', hval]
    exact hL x a


section Curve

variable {K : SpaceKnot} {N : ℝ → Space}

/-- The unit tangent of a knot is smooth. -/
theorem contDiff_unitTangent (K : SpaceKnot) : ContDiff ℝ ∞ (unitTangent K) := by
  have h : ContDiff ℝ ∞ (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2
  exact (h.norm ℝ (K.deriv_ne_zero 0)).inv (fun s => norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s))
    |>.smul h

/-- The cross product is smooth in its two factors. -/
theorem contDiff_cross : ContDiff ℝ ∞ fun q : Space × Space => cross q.1 q.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [cross, crossProduct] <;> fun_prop

/-- The points of the conormal torus depend smoothly on their coordinates. -/
theorem contDiff_torusPoint (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => torusPoint K N x.1 x.2 :=
  ((K.contDiff 0).comp contDiff_fst).prodMk
    (((Real.contDiff_cos.comp contDiff_snd).smul (hN.comp contDiff_fst)).add
      ((Real.contDiff_sin.comp contDiff_snd).smul
        (contDiff_cross.comp (((contDiff_unitTangent K).comp contDiff_fst).prodMk
          (hN.comp contDiff_fst)))))

/-- The inner products of the second normal with the first and with itself. -/
theorem inner_cross_normal {T e : Space} (h : IsUnitPair T e) :
    ⟪cross T e, cross T e⟫ = 1 ∧ ⟪e, cross T e⟫ = 0 ∧ ⟪cross T e, e⟫ = 0 := by
  obtain ⟨pp, ee, pe⟩ := h.inner_self
  refine ⟨by rw [inner_cross_cross, pp, ee, pe]; ring, (inner_self_cross _ _).2, ?_⟩
  rw [real_inner_comm]
  exact (inner_self_cross _ _).2

/-- A combination of the two normals by the cosine and the sine of an angle is a unit normal. -/
theorem inner_rotate {T e : Space} (h : IsUnitPair T e) (θ : ℝ) :
    ‖Real.cos θ • e + Real.sin θ • cross T e‖ = 1 ∧
      ⟪Real.cos θ • e + Real.sin θ • cross T e, T⟫ = 0 := by
  obtain ⟨pp, ee, pe⟩ := h.inner_self
  obtain ⟨hc, h1, h1'⟩ := inner_cross_normal h
  have h2 : ⟪T, cross T e⟫ = 0 := (inner_self_cross _ _).1
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ee, hc,
      h1, h1']
    linear_combination Real.sin_sq_add_cos_sq θ
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, pe,
      real_inner_comm, h2]
    ring

variable (hN : ContDiff ℝ ∞ N) (hp : Function.Periodic N (2 * Real.pi))
  (h : ∀ s, IsUnitPair (unitTangent K s) (N s))

include h in
/-- The points over the plane are those of the conormal torus. -/
theorem range_torusPoint : range (fun x : ℝ × ℝ => torusPoint K N x.1 x.2) = unitConormal K := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨⟨s, θ⟩, rfl⟩
    obtain ⟨h1, h2⟩ := inner_rotate (h s) θ
    refine ⟨s, rfl, h1, ?_⟩
    rw [unitTangent, real_inner_smul_right] at h2
    exact (mul_eq_zero.1 h2).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)))
  · obtain ⟨s, hs, hn, ho⟩ := hx
    have hv : ⟪x.2, unitTangent K s⟫ = 0 := by
      rw [unitTangent, real_inner_smul_right, ho, mul_zero]
    have e := eq_smul_add_smul_of_inner_eq_zero (h s) hv
    obtain ⟨pp, ee, pe⟩ := (h s).inner_self
    have key := inner_cross_sq (unitTangent K s) x.2 (N s)
    rw [pp, ee, pe, hv, real_inner_self_eq_norm_sq x.2, hn] at key
    set z : ℂ := ⟨⟪x.2, N s⟫, ⟪x.2, cross (unitTangent K s) (N s)⟫⟩ with hz
    have hnz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, hz, Real.sqrt_eq_one]
      linarith [key]
    refine ⟨(s, Complex.arg z), Prod.ext hs ?_⟩
    simp only [torusPoint]
    rw [Complex.sin_arg, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hnz]; exact one_ne_zero)), hnz,
      div_one, div_one]
    exact e.symm

include hp h in
/-- Points over the plane with the same image lie over the same point of the torus. -/
theorem torusCover_eq_of_torusPoint_eq {x y : ℝ × ℝ}
    (hxy : torusPoint K N x.1 x.2 = torusPoint K N y.1 y.2) : torusCover x = torusCover y := by
  obtain ⟨s, θ⟩ := x
  obtain ⟨s', θ'⟩ := y
  simp only [torusPoint, Prod.mk.injEq] at hxy
  obtain ⟨-, k, hk⟩ := K.injective hxy.1
  have hper : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const, show (fun y => K 0 (y + 2 * Real.pi)) = K 0 from
      funext (K.periodic 0)]
  have e : s' + k * (2 * Real.pi) = s := by linarith
  have hT : unitTangent K s = unitTangent K s' := by
    simp only [unitTangent, ← e, hper.int_mul k s']
  have hN' : N s = N s' := by rw [← e, hp.int_mul k s']
  have heq := hxy.2
  rw [← hT, ← hN'] at heq
  obtain ⟨-, ee, -⟩ := (h s).inner_self
  obtain ⟨cc, ec, ce⟩ := inner_cross_normal (h s)
  have hc := congrArg (fun v => ⟪v, N s⟫) heq
  have hd := congrArg (fun v => ⟪v, cross (unitTangent K s) (N s)⟫) heq
  simp only [inner_add_left, real_inner_smul_left, ee, cc, ec, ce, mul_zero, mul_one, add_zero,
    zero_add] at hc hd
  obtain ⟨n, hn⟩ := exists_int_of_cos_sin hc hd
  exact Prod.ext (Circle.exp_eq_exp.2 ⟨k, by linarith⟩) (Circle.exp_eq_exp.2 ⟨n, by linarith⟩)

include hN h in
/-- The differential of the lift. -/
theorem fderiv_torusPoint (x v : ℝ × ℝ) :
    (fderiv ℝ (fun x : ℝ × ℝ => torusPoint K N x.1 x.2) x v).1 = v.1 • deriv (K 0) x.1 ∧
      (fderiv ℝ (fun x : ℝ × ℝ => torusPoint K N x.1 x.2) x v = 0 → v = 0) := by
  have hG := ((contDiff_torusPoint (K := K) hN).differentiable (by simp) x).hasFDerivAt
  have ha : HasFDerivAt (fun x : ℝ × ℝ => K 0 x.1)
      ((ContinuousLinearMap.fst ℝ Space Space).comp
        (fderiv ℝ (fun x : ℝ × ℝ => torusPoint K N x.1 x.2) x)) x :=
    hG.fst
  have hb : HasFDerivAt (fun x : ℝ × ℝ => K 0 x.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (K 0) x.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
    ((K.contDiff 0).differentiable (by simp) x.1).hasDerivAt.hasFDerivAt.comp x hasFDerivAt_fst
  have h1 : (fderiv ℝ (fun x : ℝ × ℝ => torusPoint K N x.1 x.2) x v).1 =
      v.1 • deriv (K 0) x.1 := DFunLike.congr_fun (ha.unique hb) v
  refine ⟨h1, fun h0 => ?_⟩
  have hv : v.1 = 0 := by
    rw [h0] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_right (K.deriv_ne_zero 0 x.1)
  have hc : HasDerivAt (fun r : ℝ => torusPoint K N x.1 r)
      (fderiv ℝ (fun x : ℝ × ℝ => torusPoint K N x.1 x.2) x (0, 1)) x.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (x.1, r)) x.2 hG
      (HasDerivAt.prodMk (hasDerivAt_const x.2 x.1) (hasDerivAt_id x.2))
  have hd : HasDerivAt (fun r : ℝ => torusPoint K N x.1 r)
      (0, (-Real.sin x.2) • N x.1 + Real.cos x.2 • cross (unitTangent K x.1) (N x.1)) x.2 :=
    (hasDerivAt_const x.2 (K 0 x.1)).prodMk (((Real.hasDerivAt_cos x.2).smul_const _).add
      ((Real.hasDerivAt_sin x.2).smul_const _))
  have he := hc.unique hd
  have hv' : v = v.2 • (0, 1) := Prod.ext (by simp [hv]) (by simp)
  rw [hv', map_smul, he] at h0
  obtain ⟨-, ee, -⟩ := (h x.1).inner_self
  obtain ⟨cc, ec, ce⟩ := inner_cross_normal (h x.1)
  have h2 := congrArg Prod.snd h0
  have h3 := congrArg (fun w => ⟪w, N x.1⟫) h2
  have h4 := congrArg (fun w => ⟪w, cross (unitTangent K x.1) (N x.1)⟫) h2
  simp only [Prod.smul_snd, Prod.snd_zero, inner_zero_left, real_inner_smul_left, inner_add_left,
    ee, cc, ec, ce] at h3 h4
  have h5 : v.2 = 0 := by
    have := Real.sin_sq_add_cos_sq x.2
    linear_combination (-v.2) * this + (-Real.sin x.2) * h3 + Real.cos x.2 * h4
  exact Prod.ext hv h5

/-- The parametrisation of the conormal torus of a knot by the two-torus for a normal field. -/
def torusParametrisation (K : SpaceKnot) (N : ℝ → Space) (z : Circle × Circle) : Phase :=
  torusPoint K N (Complex.arg z.1) (Complex.arg z.2)

include hp in
/-- The parametrisation over the plane. -/
theorem torusParametrisation_comp : torusParametrisation K N ∘ torusCover =
    fun x : ℝ × ℝ => torusPoint K N x.1 x.2 := by
  funext ⟨s, θ⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s))
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  have hper : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const, show (fun y => K 0 (y + 2 * Real.pi)) = K 0 from
      funext (K.periodic 0)]
  simp only [Function.comp_apply, torusParametrisation, torusCover, Prod.map_apply]
  rw [hm, hn]
  simp only [torusPoint, unitTangent]
  rw [(K.periodic 0).int_mul m s, hp.int_mul m s, hper.int_mul m s,
    Real.cos_periodic.int_mul n θ, Real.sin_periodic.int_mul n θ]

include hN hp h in
/-- The parametrisation is a Legendrian embedding. -/
theorem isLegendrianEmbedding_torusParametrisation :
    IsLegendrianEmbedding (torusParametrisation K N) := by
  have hc (x : ℝ × ℝ) : torusPoint K N x.1 x.2 ∈ unitConormal K :=
    (range_torusPoint h).subset (mem_range_self x)
  refine isLegendrianEmbedding_of_cover (contDiff_torusPoint hN) (torusParametrisation_comp hp)
    (fun x => ?_) (fun x y => torusCover_eq_of_torusPoint_eq hp h)
    (fun x v => (fderiv_torusPoint hN h x v).2) fun x v => ?_
  · exact (inner_rotate (h x.1) x.2).1
  · rw [(fderiv_torusPoint hN h x v).1, real_inner_smul_right]
    have h2 := (inner_rotate (h x.1) x.2).2
    rw [unitTangent, real_inner_smul_right] at h2
    exact mul_eq_zero_of_right _ ((mul_eq_zero.1 h2).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 x.1))))

include hp h in
/-- The image of the parametrisation. -/
theorem range_torusParametrisation : range (torusParametrisation K N) = unitConormal K := by
  rw [← range_torusPoint h, ← torusParametrisation_comp hp, surjective_torusCover.range_comp]

end Curve

end FurtherProofs.ConormalTorus
