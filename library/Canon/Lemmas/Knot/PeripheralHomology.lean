/-
The meridian and the parallel of a tube in the first homology of the knot complement.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.OpenTubeMeridian
import Canon.Lemmas.Knot.TubeCoreComplement
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# The peripheral elements of a tube in the first homology of the knot complement

Let `ν` be a tube of a subset `K` of a Hausdorff space `M` charted on Euclidean `3`-space, in the
sense of `Knot.IsTube`: a topological embedding of the solid torus with core `K`.  No smoothness
is assumed.

* `Knot.IsTube.map_eq_one_of_map_meridian`, `Knot.IsTube.zpowers_abelianization_meridian`: if `M`
  is simply connected, a homomorphism from the knot group to a group that kills the
  meridian of the tube is trivial, so the class of the meridian generates the abelianised knot
  group.  The meridian is first moved from the boundary torus to the torus of half the radius,
  which lies in the open tube `Knot.TubeCore.openTube ν`, and
  `Knot.OpenTube.map_eq_one_of_map_meridian` applies there.
* `Knot.IsTube.exists_abelianization_parallel_mul_meridian_zpow`: hence some product
  `parallel * meridian ^ n` is trivial in the abelianised knot group.
* `Knot.IsTube.nonempty_abelianization_addEquiv_int`,
  `Knot.IsTube.zpow_abelianization_meridian_injective`: in the 3-sphere the abelianised knot
  group is infinite cyclic (Alexander duality,
  `SingularHomology.nonempty_abelianization_fundamentalGroup_compl_range_circle_addEquiv`), so
  the class of the meridian has infinite order there, and the product `parallel * meridian ^ n`
  that is trivial in the abelianised knot group is unique.
-/

open Set Metric Topology unitInterval

/-- The point `v / (1 + r)` of the closed unit disc, for a point `v` of the unit circle and
`0 ≤ r ≤ 1`. -/
theorem Knot.inv_one_add_smul_mem_closedBall (v : Circle) (r : I) :
    (1 + (r : ℝ))⁻¹ • (v : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  have hr : 1 ≤ 1 + (r : ℝ) := by linarith [r.2.1]
  rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, norm_inv,
    Real.norm_of_nonneg (zero_le_one.trans hr)]
  exact inv_le_one_of_one_le₀ hr

namespace Knot.IsTube

variable {M : Type*} [TopologicalSpace M] {K : Set M} {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- A point of a tube of `K` with non-zero disc coordinate does not lie on `K`. -/
theorem apply_notMem (h : IsTube K ν) {q : Circle × closedBall (0 : ℂ) 1}
    (hq : (q.2 : ℂ) ≠ 0) : ν q ∉ K := by
  rw [← h.2.1]
  rintro ⟨q', hq', hqq⟩
  have h0 : (q'.2 : ℂ) = 0 := hq'
  exact hq (h.1.injective hqq ▸ h0)

/-- The tori of a tube parallel to its boundary torus, as a family of maps into the complement
of `K`: the pair of a point `(z, v)` of the torus and `0 ≤ r ≤ 1` goes to `ν (z, v / (1 + r))`.
For `r = 0` this is the boundary torus, for `r = 1` the torus of radius `1 / 2`. -/
noncomputable def collar (h : IsTube K ν) : C((Circle × Circle) × I, ↥Kᶜ) where
  toFun x := ⟨ν (x.1.1, ⟨(1 + (x.2 : ℝ))⁻¹ • (x.1.2 : ℂ), inv_one_add_smul_mem_closedBall x.1.2 x.2⟩),
    h.apply_notMem (smul_ne_zero (inv_ne_zero (by linarith [x.2.2.1]))
      (Circle.coe_ne_zero x.1.2))⟩
  continuous_toFun := by
    have hd : ∀ x : (Circle × Circle) × I, 1 + (x.2 : ℝ) ≠ 0 := fun x => by linarith [x.2.2.1]
    refine Continuous.subtype_mk (h.1.continuous.comp
      (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))) _
    fun_prop (disch := exact hd _)

/-- The first torus of the family is the boundary torus of the tube. -/
theorem collar_zero (h : IsTube K ν) (q : Circle × Circle) :
    h.collar (q, 0) = h.boundaryTorus q := by
  apply Subtype.ext
  show ν (q.1, ⟨(1 + ((0 : I) : ℝ))⁻¹ • (q.2 : ℂ), _⟩) = ν (torusInclusion q)
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  show (1 + ((0 : I) : ℝ))⁻¹ • (q.2 : ℂ) = (q.2 : ℂ)
  rw [Icc.coe_zero, add_zero, inv_one, one_smul]

/-- The last torus of the family is the unit torus of the open tube of `ν`. -/
theorem coe_collar_one (h : IsTube K ν) (q : Circle × Circle) :
    (h.collar (q, 1) : M) = TubeCore.openTube ν (q.1, (q.2 : ℂ)) := by
  show ν (q.1, ⟨(1 + ((1 : I) : ℝ))⁻¹ • (q.2 : ℂ), _⟩) =
    ν (q.1, ⟨TubeCore.discSqueeze (q.2 : ℂ), _⟩)
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  show (1 + ((1 : I) : ℝ))⁻¹ • (q.2 : ℂ) = TubeCore.discSqueeze (q.2 : ℂ)
  rw [TubeCore.discSqueeze, Circle.norm_coe, Icc.coe_one]

open FundamentalGroup in
/-- **The meridian normally generates the group of a knot with a tube.**  Let
`ν` be a tube of `K` in a simply connected Hausdorff space charted on Euclidean `3`-space, for
instance the 3-sphere.  A homomorphism from the knot group to a group that is
trivial on the meridian of the tube is trivial. -/
theorem map_eq_one_of_map_meridian [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [SimplyConnectedSpace M] (h : IsTube K ν) (p : Circle × Circle) {A : Type*} [Group A]
    (φ : FundamentalGroup ↥Kᶜ (h.boundaryTorus p) →* A) (hφ : φ (h.meridian p) = 1)
    (c : FundamentalGroup ↥Kᶜ (h.boundaryTorus p)) : φ c = 1 := by
  have hj := TubeCore.isOpenEmbedding_openTube h.1.continuous h.1.injective
  have hK : TubeCore.openTube ν '' {q | q.2 = 0} = K := TubeCore.image_openTube_core.trans h.2.1
  -- the meridian on the torus of half the radius, and the track of the base point
  let γ₁ : Path (h.collar (p, 1)) (h.collar (p, 1)) :=
    (torusMeridianLoop p).map (f := fun q => h.collar (q, 1))
      (h.collar.continuous.comp (by fun_prop))
  let δ : Path (h.boundaryTorus p) (h.collar (p, 1)) :=
    ⟨⟨fun r => h.collar (p, r), h.collar.continuous.comp (by fun_prop)⟩, h.collar_zero p, rfl⟩
  let R : C(I × I, ↥Kᶜ) :=
    h.collar.comp ⟨fun x => ((p.1, p.2 * Circle.exp (2 * Real.pi * x.2)), x.1), by fun_prop⟩
  have htr : fundamentalGroupMulEquivOfPath δ (h.meridian p) =
      fromPath (Path.Homotopic.Quotient.mk γ₁) := by
    refine transport_of_freeHomotopy R (fun r => ?_)
      ((torusMeridianLoop p).map h.boundaryTorus.continuous) γ₁ δ (fun s => ?_) (fun s => rfl)
      (fun r => ?_)
    · show h.collar ((p.1, p.2 * Circle.exp (2 * Real.pi * ((0 : I) : ℝ))), r) =
        h.collar ((p.1, p.2 * Circle.exp (2 * Real.pi * ((1 : I) : ℝ))), r)
      simp
    · exact (h.collar_zero _).symm
    · show h.collar (p, r) = h.collar ((p.1, p.2 * Circle.exp (2 * Real.pi * ((0 : I) : ℝ))), r)
      simp
  have hγ₁ : ∀ s : I, (γ₁ s : M) = TubeCore.openTube ν
      (p.1, (p.2 : ℂ) * Complex.exp (2 * Real.pi * s * Complex.I)) := by
    intro s
    show (h.collar ((p.1, p.2 * Circle.exp (2 * Real.pi * s)), 1) : M) = _
    rw [h.coe_collar_one, Circle.coe_mul, Circle.coe_exp]
    push_cast
    rfl
  have key := OpenTube.map_eq_one_of_map_meridian_of_eq hj hK p.1 (p.2 : ℂ) γ₁ hγ₁
    (φ.comp (fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom)
    (by
      show φ ((fundamentalGroupMulEquivOfPath δ).symm
        (fromPath (Path.Homotopic.Quotient.mk γ₁))) = 1
      rw [← htr, MulEquiv.symm_apply_apply, hφ])
    (fundamentalGroupMulEquivOfPath δ c)
  have h2 : φ ((fundamentalGroupMulEquivOfPath δ).symm (fundamentalGroupMulEquivOfPath δ c)) =
      1 := key
  rwa [MulEquiv.symm_apply_apply] at h2

/-- **The meridian generates the first homology of the complement of a knot with a tube.**  For a
tube of `K` in a simply connected Hausdorff space charted on Euclidean `3`-space, the class of
the meridian generates the abelianised knot group. -/
theorem zpowers_abelianization_meridian [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [SimplyConnectedSpace M] (h : IsTube K ν) (p : Circle × Circle) :
    Subgroup.zpowers (Abelianization.of (h.meridian p)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨c, rfl⟩ : ∃ c, Abelianization.of c = a := QuotientGroup.mk_surjective a
  have h1 := h.map_eq_one_of_map_meridian p
    ((QuotientGroup.mk' (Subgroup.zpowers (Abelianization.of (h.meridian p)))).comp
      Abelianization.of)
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)) c
  exact (QuotientGroup.eq_one_iff _).1 h1

/-- For a tube of `K` in a simply connected Hausdorff space charted on Euclidean `3`-space, some
product `parallel * meridian ^ n` is trivial in the abelianised knot group. -/
theorem exists_abelianization_parallel_mul_meridian_zpow [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [SimplyConnectedSpace M] (h : IsTube K ν)
    (p : Circle × Circle) :
    ∃ n : ℤ, Abelianization.of (h.parallel p * h.meridian p ^ n) = 1 := by
  have hmem : Abelianization.of (h.parallel p) ∈
      Subgroup.zpowers (Abelianization.of (h.meridian p)) := by
    rw [h.zpowers_abelianization_meridian p]
    exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
  exact ⟨-k, by rw [map_mul, map_zpow, ← hk, ← zpow_add, add_neg_cancel, zpow_zero]⟩

section Sphere

variable {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The abelianised group of a knot with a tube in the 3-sphere is infinite cyclic.** -/
theorem nonempty_abelianization_addEquiv_int (h : IsTube K ν) (x : ↥Kᶜ) :
    Nonempty (Additive (Abelianization (FundamentalGroup ↥Kᶜ x)) ≃+ ℤ) := by
  have hc : Continuous ν := h.1.continuous
  have hi : Function.Injective ν := h.1.injective
  have hK : ν '' {p | (p.2 : ℂ) = 0} = K := h.2.1
  clear h
  let γ : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun z => ν (z, 0), hc.comp (by fun_prop)⟩
  have hγ : Function.Injective γ := fun z z' hzz => (Prod.mk.inj (hi hzz)).1
  have hr : range γ = K := by
    rw [← hK]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      have hw' : w = 0 := Subtype.ext hw
      exact ⟨z, by rw [hw']; rfl⟩
  clear hK
  subst hr
  exact SingularHomology.nonempty_abelianization_fundamentalGroup_compl_range_circle_addEquiv
    (Homeomorph.refl _) γ hγ x

/-- The group of a knot with a tube in the 3-sphere has a nontrivial homomorphism to the
integers. -/
theorem exists_monoidHom_ne_one (h : IsTube K ν) (x : ↥Kᶜ) :
    ∃ Φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ, Φ ≠ 1 := by
  obtain ⟨e⟩ := h.nonempty_abelianization_addEquiv_int x
  obtain ⟨g, hg⟩ : ∃ g, Abelianization.of g = Additive.toMul (e.symm 1) :=
    QuotientGroup.mk_surjective _
  refine ⟨(AddMonoidHom.toMultiplicativeRight e.toAddMonoidHom).comp Abelianization.of,
    fun h1 => ?_⟩
  have h2 := DFunLike.congr_fun h1 g
  have h3 : Multiplicative.ofAdd (e (Additive.ofMul (Abelianization.of g))) = 1 := h2
  rw [hg, ofMul_toMul, AddEquiv.apply_symm_apply] at h3
  exact one_ne_zero (Multiplicative.ofAdd.injective h3)

/-- **The meridian has infinite order in the homology of a knot complement in the 3-sphere.**
For a tube of `K` in the 3-sphere, distinct integer powers of the class of the meridian in the
abelianised knot group are distinct. -/
theorem zpow_abelianization_meridian_injective (h : IsTube K ν) (p : Circle × Circle) :
    Function.Injective fun k : ℤ => Abelianization.of (h.meridian p) ^ k := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨Φ, hΦ⟩ := h.exists_monoidHom_ne_one (h.boundaryTorus p)
  exact Abelianization.zpow_of_injective_of_zpowers_eq_top (h.zpowers_abelianization_meridian p)
    Φ hΦ

end Sphere

end Knot.IsTube
