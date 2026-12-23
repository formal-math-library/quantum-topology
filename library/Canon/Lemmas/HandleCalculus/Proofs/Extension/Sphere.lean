/-
Collared two-spheres in three-manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Transplant
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Collared spheres

A collared sphere of a 3-manifold is an injective local diffeomorphism of `S² × ℝ`; the sphere is
its middle level. It is non-separating when the complement of the sphere is connected.

## Main definitions

* `HandleCalculus.IsSphereChart c`: `c` is a collared sphere.
* `HandleCalculus.core c`: the middle sphere of `c`.
* `HandleCalculus.lineReparam a b`: the change of the parameter `(v, t) ↦ (v, a * t + b)`.

## Main results

* `HandleCalculus.IsSphereChart.exists_squeeze`: thinner collars of parallel levels.
* `HandleCalculus.IsSphereChart.exists_sides`: a separating sphere has two sides.
* `HandleCalculus.IsSphereChart.isPreconnected_compl_core`: a sphere whose two sides are joined
  off it does not separate.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The affine change of the parameter of a collared sphere. -/
def lineReparam (a b : ℝ) (ha : a ≠ 0) :
    (S2 × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S2 × ℝ) :=
  (Diffeomorph.refl (𝓡 2) S2 ∞).prodCongr
    { toFun := fun t => a * t + b
      invFun := fun t => (t - b) / a
      left_inv := fun t => by field_simp; ring
      right_inv := fun t => by field_simp; ring
      contMDiff_toFun := ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
      contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const a).contMDiff }

/-- The values of the affine change of the parameter. -/
@[simp]
theorem lineReparam_apply (a b : ℝ) (ha : a ≠ 0) (p : S2 × ℝ) :
    lineReparam a b ha p = (p.1, a * p.2 + b) := rfl

/-- The middle level of a map of `S² × ℝ`. -/
def core {N : Type*} (c : S2 × ℝ → N) : Set N := range fun v => c (v, 0)

/-- A point of the middle level. -/
theorem mem_core {N : Type*} (c : S2 × ℝ → N) (v : S2) : c (v, 0) ∈ core c := mem_range_self v

/-- Off the middle height an injective map misses the middle level. -/
theorem notMem_core {N : Type*} {c : S2 × ℝ → N} (hc : Injective c) {v : S2} {t : ℝ}
    (ht : t ≠ 0) : c (v, t) ∉ core c :=
  KneserMilnor.bicollar_notMem_middle hc ht

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- `c` is a collared sphere in `N`. -/
structure IsSphereChart (c : S2 × ℝ → N) : Prop where
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c
  /-- It is injective. -/
  injective : Injective c

namespace IsSphereChart

variable {c : S2 × ℝ → N}

/-- A collared sphere is an open embedding. -/
theorem isOpenEmbedding (hc : IsSphereChart c) : IsOpenEmbedding c :=
  .of_continuous_injective_isOpenMap hc.isLocalDiffeomorph.contMDiff.continuous hc.injective
    hc.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap

/-- The sphere is compact. -/
theorem isCompact_core (hc : IsSphereChart c) : IsCompact (core c) :=
  KneserMilnor.isCompact_range_middle hc.isOpenEmbedding.continuous

/-- The part of a collar between two levels is compact. -/
theorem isCompact_band (hc : IsSphereChart c) (a b : ℝ) :
    IsCompact (c '' univ ×ˢ Icc a b) :=
  (isCompact_univ.prod isCompact_Icc).image hc.isOpenEmbedding.continuous

/-- The image of a collared sphere under an injective local diffeomorphism near it is one. -/
theorem comp {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    (hc : IsSphereChart c) {f : N → N'} {U : Set N} (hinj : InjOn f U) (hcU : range c ⊆ U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) : IsSphereChart (f ∘ c) where
  isLocalDiffeomorph p :=
    IsLocalDiffeomorphAt.comp _ _ (hc.isLocalDiffeomorph p) (hloc _ (hcU (mem_range_self p)))
  injective p q h := hc.injective (hinj (hcU (mem_range_self p)) (hcU (mem_range_self q)) h)

/-- The image of a collared sphere under a diffeomorphism is one. -/
theorem comp_diffeomorph {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] (hc : IsSphereChart c)
    (g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N') : IsSphereChart (g ∘ c) :=
  hc.comp g.injective.injOn (subset_univ _) fun x _ => g.isLocalDiffeomorph x

/-- A collared sphere precomposed with a change of parameters. -/
theorem comp_reparam (hc : IsSphereChart c)
    (θ : (S2 × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S2 × ℝ)) :
    IsSphereChart (c ∘ θ) where
  isLocalDiffeomorph p :=
    IsLocalDiffeomorphAt.comp _ _ (θ.isLocalDiffeomorph p) (hc.isLocalDiffeomorph _)
  injective := hc.injective.comp θ.injective

/-- Near every level there is a thin collar of it, with the same side upwards. -/
theorem exists_squeeze (hc : IsSphereChart c) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c' : S2 × ℝ → N, IsSphereChart c' ∧ (∀ v, c' (v, 0) = c (v, b)) ∧
      range c' ⊆ c '' univ ×ˢ Ioo (b - δ) (b + δ) ∧
      ∀ v t, ∃ s, c' (v, t) = c (v, s) ∧ (0 < t → b < s) ∧ (t < 0 → s < b) := by
  let φ : ℝ → ℝ := fun t => b + δ * (2 / Real.pi * Real.arctan t)
  have hφs : ContDiff ℝ ∞ φ :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul Real.contDiff_arctan))
  have hk : 0 < δ * (2 / Real.pi) := by positivity
  have hφd : ∀ t, 0 < deriv φ t := fun t => by
    have : HasDerivAt φ (δ * (2 / Real.pi * (1 / (1 + t ^ 2)))) t :=
      (((Real.hasDerivAt_arctan t).const_mul _).const_mul δ).const_add b
    rw [this.deriv]
    positivity
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφd
  have hlt : ∀ t, φ t ∈ Ioo (b - δ) (b + δ) := fun t => by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have e : δ = δ * (2 / Real.pi * (Real.pi / 2)) := by field_simp
    constructor
    · have := mul_lt_mul_of_pos_left h1 hk
      simp only [φ]
      nlinarith [this, e]
    · have := mul_lt_mul_of_pos_left h2 hk
      simp only [φ]
      nlinarith [this, e]
  have h0 : φ 0 = b := by simp [φ]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ := fun t =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => hφs.contMDiff z) (by
        rw [mfderiv_eq_fderiv]
        have h := (hφs.differentiable (by simp) t).hasDerivAt.hasFDerivAt.fderiv
        rw [h]
        have hb : Bijective (ContinuousLinearMap.toSpanSingleton ℝ (deriv φ t) : ℝ →L[ℝ] ℝ) :=
          ⟨fun x y hxy => mul_right_cancel₀ (hφd t).ne'
            (show x * deriv φ t = y * deriv φ t from hxy),
            fun y => ⟨y / deriv φ t, show y / deriv φ t * deriv φ t = y from
              div_mul_cancel₀ y (hφd t).ne'⟩⟩
        exact hb)
  refine ⟨fun p => c (p.1, φ p.2), ⟨fun p => ?_, fun p q h => ?_⟩, fun v => by simp [h0], ?_,
    fun v t => ⟨φ t, rfl, fun h => h0 ▸ hmono h, fun h => h0 ▸ hmono h⟩⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph.prodMap hloc) p)
      (hc.isLocalDiffeomorph _)
  · have := hc.injective h
    exact Prod.ext (Prod.mk.inj this).1 (hmono.injective (Prod.mk.inj this).2)
  · rintro _ ⟨⟨v, t⟩, rfl⟩
    exact ⟨(v, φ t), ⟨mem_univ _, hlt t⟩, rfl⟩

/-- A separating collared sphere of a connected manifold has two sides. -/
theorem exists_sides [T2Space N] [PreconnectedSpace N] (hc : IsSphereChart c)
    (hsep : ¬IsPreconnected (core c)ᶜ) :
    ∃ P Q : Set N, IsOpen P ∧ IsOpen Q ∧ Disjoint P Q ∧ P ∪ Q = (core c)ᶜ ∧
      IsPreconnected P ∧ IsPreconnected Q ∧ (∀ v t, 0 < t → c (v, t) ∈ P) ∧
      ∀ v t, t < 0 → c (v, t) ∈ Q :=
  KneserMilnor.exists_sides hc.isOpenEmbedding hsep

/-- A collared sphere whose two sides are joined off it does not separate. -/
theorem isPreconnected_compl_core [T2Space N] [PreconnectedSpace N] (hc : IsSphereChart c)
    {C : Set N} (hC : IsPreconnected C) (hCc : Disjoint C (core c)) {v w : S2} {s t : ℝ}
    (hs : 0 < s) (ht : t < 0) (hvs : c (v, s) ∈ C) (hwt : c (w, t) ∈ C) :
    IsPreconnected (core c)ᶜ := by
  by_contra hsep
  obtain ⟨P, Q, hP, hQ, hd, hu, -, -, hp, hq⟩ := hc.exists_sides hsep
  have hsub : C ⊆ P ∪ Q := hu.symm ▸ fun x hx hx' => disjoint_left.1 hCc hx hx'
  rcases hC.subset_or_subset hP hQ hd hsub with h | h
  · exact disjoint_left.1 hd (h hwt) (hq w t ht)
  · exact disjoint_left.1 hd (hp v s hs) (h hvs)

end IsSphereChart

end HandleCalculus
