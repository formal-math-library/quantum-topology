/-
A smooth map from the complement of a knot in the 3-sphere to the unit circle that winds once
along the meridians.
-/
import Canon.Lemmas.Knot.SolidAngleCutoff
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# A circle-valued map on a knot complement

The complement of a knot `K` in the 3-sphere has a smooth map `u` to the unit circle of `ℂ` that
induces the abelianisation on fundamental groups: the winding number of `u` along every meridian
of `K` is `1`.  Its angular form `u⁻¹ du / 2πi` is a closed one-form on the complement whose
integral over a loop is the linking number of the loop with the knot.

The map is built from the solid angle.  A rotation of the sphere moves the knot off the pole, so
that it is the image of a knot `k` of `ℝ³` under the inverse stereographic projection.  The solid
angle of `k`, cut off near infinity (`Knot.Tube.exists_circle_map_winding_meridian`), is a smooth
circle-valued map on the complement of `k` that is constant outside a ball and winds once along
the meridian of a tube; it extends by a constant over the pole.  The abelianised group of the
knot is infinite cyclic and all meridians have the same class in it
(`Knot.Link.exists_monoidHom_meridian`), so the winding number along every meridian is the same
sign `±1`, and the complex conjugate of the map has the other sign.

## Main results

* `Knot.contMDiffOn_sphere_of_stereoProj`: a function on `ℝ³` that is smooth off a closed set
  and constant outside a ball gives a smooth function on the 3-sphere off the image of the set.
* `Knot.Link.exists_circle_map_complement`: the circle-valued map on a knot complement.
* `Knot.Link.exists_circle_map_complement_surjective`,
  `Knot.Link.exists_addCircle_map_complement_surjective`: it is surjective on fundamental groups;
  the same for a map to the circle `ℝ / ℤ`.
-/

open Set Metric Filter Topology
open scoped ContDiff Manifold

namespace Knot

/-- The stereographic projection `y ↦ (y₀, y₁, y₂) / (1 - y₃)` is smooth at the points with
`y₃ ≠ 1`. -/
theorem contDiffAt_stereoProj {y : EuclideanSpace ℝ (Fin 4)} (hy : y 3 ≠ 1) :
    ContDiffAt ℝ ∞ stereoProj y := by
  have hc : ∀ j : Fin 4, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => z j) y :=
    fun j => (contDiff_euclidean.1 contDiff_id j).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => (1 - z 3)⁻¹) y :=
    (contDiffAt_const.sub (hc 3)).inv (sub_ne_zero.2 (Ne.symm hy))
  have hv : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) =>
      (!₂[z 0, z 1, z 2] : EuclideanSpace ℝ (Fin 3))) y := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
  exact h3.smul hv

/-- **Functions on `ℝ³` that are constant near infinity extend smoothly over the pole.**  Let
`u` be a function on `ℝ³` that is smooth off a closed set `C` and equal to a constant `c` outside
a ball.  The function on the 3-sphere that is `c` at the pole `(0, 0, 0, 1)` and `u` composed
with the stereographic projection elsewhere is smooth off the image of `C` under the inverse
stereographic projection. -/
theorem contMDiffOn_sphere_of_stereoProj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C)
    {u : EuclideanSpace ℝ (Fin 3) → F} (hu : ContDiffOn ℝ ∞ u Cᶜ) {R : ℝ} {c : F}
    (hR : ∀ x, R ≤ ‖x‖ → u x = c) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        if (y : EuclideanSpace ℝ (Fin 4)) 3 = 1 then c else u (stereoProj y))
      (stereoInv '' C)ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  by_cases h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = 1
  · -- near the pole the function is constant
    have hcl : IsClosed (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :=
      ((isCompact_closedBall _ _).image continuous_stereoInv).isClosed
    have hmem : y ∈ (stereoInv '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ := by
      rintro ⟨x, -, rfl⟩
      exact stereoInv_apply_three_ne_one x h3
    have hev : (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        if (y : EuclideanSpace ℝ (Fin 4)) 3 = 1 then c else u (stereoProj y)) =ᶠ[𝓝 y]
        fun _ => c := by
      filter_upwards [hcl.isOpen_compl.mem_nhds hmem] with z hz
      by_cases hz3 : (z : EuclideanSpace ℝ (Fin 4)) 3 = 1
      · simp only [if_pos hz3]
      · simp only [if_neg hz3]
        apply hR
        by_contra hlt
        apply hz
        refine ⟨stereoProj z, ?_, Subtype.ext (stereoInv_stereoProj (by simp) hz3)⟩
        rw [mem_closedBall_zero_iff]
        exact (not_le.1 hlt).le
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  · -- away from the pole the function is `u` composed with the stereographic projection
    have hopen : IsOpen {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (z : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1} :=
      isOpen_ne_fun ((EuclideanSpace.proj (3 : Fin 4)).continuous.comp continuous_subtype_val)
        continuous_const
    have hev : (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        if (y : EuclideanSpace ℝ (Fin 4)) 3 = 1 then c else u (stereoProj y)) =ᶠ[𝓝 y]
        (u ∘ stereoProj) ∘ Subtype.val := by
      filter_upwards [hopen.mem_nhds h3] with z hz
      simp only [if_neg hz, Function.comp_apply]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have hyC : stereoProj y ∈ Cᶜ := by
      intro hx
      exact hy ⟨stereoProj y, hx, Subtype.ext (stereoInv_stereoProj (by simp) h3)⟩
    have h1 : ContDiffAt ℝ ∞ (u ∘ stereoProj) (y : EuclideanSpace ℝ (Fin 4)) :=
      (hu.contDiffAt (hC.isOpen_compl.mem_nhds hyC)).comp _ (contDiffAt_stereoProj h3)
    exact h1.contMDiffAt.comp y contMDiff_coe_sphere.contMDiffAt

namespace Link

open FundamentalGroup

/-- **A circle-valued map on a knot complement with a loop of winding number `±1`.**  The
complement of a knot in the 3-sphere has a smooth map to the unit circle and a loop along which
the map winds once around the circle, in one direction or the other. -/
theorem exists_circle_map_complement_winding
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (u : C(↥K.complement, Circle)) (x₁ : K.complement) (ℓ : FundamentalGroup K.complement x₁),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (u x : ℂ)) ∧
        (Circle.fundamentalGroupEquiv (u x₁) (FundamentalGroup.map u x₁ ℓ) =
            Multiplicative.ofAdd 1 ∨
          Circle.fundamentalGroupEquiv (u x₁) (FundamentalGroup.map u x₁ ℓ) =
            Multiplicative.ofAdd (-1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k, A, hA, -⟩ := K.exists_rotate_eq_toSphere
  obtain ⟨T⟩ := Tube.nonempty k
  obtain ⟨v, R, hv, hvR, Γ, hΓ, hΓ1⟩ := T.exists_circle_map_winding_meridian
  have hAK : ∀ t, Manifold.sphereEquiv A (K 0 t) = stereoInv (k 0 t) := fun t =>
    congrArg (fun L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 => L 0 t) hA
  have hCcl : IsClosed (range (k 0)) := by
    rw [k.range_eq_image_Icc 0]
    exact (isCompact_Icc.image (k.contMDiff 0).continuous).isClosed
  -- the map on the sphere
  let V : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle := fun y =>
    if (y : EuclideanSpace ℝ (Fin 4)) 3 = 1 then 1 else v (stereoProj y)
  have hV : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => (V y : ℂ)) (stereoInv '' range (k 0))ᶜ := by
    have h := contMDiffOn_sphere_of_stereoProj hCcl hv (c := (1 : ℂ)) (R := R)
      (fun x hx => by rw [hvR x hx]; rfl)
    refine h.congr fun y _ => ?_
    simp only [V]
    split_ifs <;> rfl
  have hVs : ∀ p : EuclideanSpace ℝ (Fin 3), V (stereoInv p) = v p := by
    intro p
    simp only [V, if_neg (stereoInv_apply_three_ne_one p), stereoProj_stereoInv]
  -- the complement of the knot goes to the complement of the curve
  have hmem : ∀ x : K.complement,
      Manifold.sphereEquiv A (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        (stereoInv '' range (k 0))ᶜ := by
    rintro x ⟨_, ⟨t, rfl⟩, ht⟩
    rw [← hAK t] at ht
    exact (K.mem_complement x).1 x.2 0 t ((Manifold.sphereEquiv A).injective ht)
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x : K.complement =>
      (V (Manifold.sphereEquiv A (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ℂ)) :=
    hV.comp_contMDiff (((Manifold.contMDiff_sphereEquiv A).of_le le_top).comp
      contMDiff_subtype_val) hmem
  have hcont : Continuous fun x : K.complement =>
      V (Manifold.sphereEquiv A (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    continuous_induced_rng.2 hsm.continuous
  let u : C(↥K.complement, Circle) := ⟨_, hcont⟩
  -- the meridian of the tube, carried to the complement of the knot
  have hpt : ∀ w : ℂ, w ≠ 0 → (Manifold.sphereEquiv A).symm (stereoInv (T 0 (0, w))) ∈
      K.complement := by
    intro w hw
    rw [K.mem_complement]
    intro i t ht
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have h1 : stereoInv (k 0 t) = stereoInv (T 0 (0, w)) := by
      rw [← hAK t, ht, Equiv.apply_symm_apply]
    exact T.apply_mem_compl_range 0 0 hw ⟨t, stereoInv_injective h1⟩
  have hexp1 : Complex.exp (2 * Real.pi * ((1 : unitInterval) : ℝ) * Complex.I) = 1 := by
    simp [Complex.exp_two_pi_mul_I]
  have hexp0 : Complex.exp (2 * Real.pi * ((0 : unitInterval) : ℝ) * Complex.I) = 1 := by
    simp
  let x₁ : K.complement := ⟨_, hpt 1 one_ne_zero⟩
  let μ : Path x₁ x₁ :=
    { toFun := fun t => ⟨(Manifold.sphereEquiv A).symm
        (stereoInv (T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)))),
        hpt _ (Complex.exp_ne_zero _)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun t : unitInterval =>
            T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)) :=
          (T.contMDiff 0).continuous.comp (by fun_prop)
        exact ((Manifold.contMDiff_sphereEquiv (n := 3) A.symm).continuous.comp
          (continuous_stereoInv.comp h1))
      source' := by
        apply Subtype.ext
        simp only [hexp0]
        rfl
      target' := by
        apply Subtype.ext
        simp only [hexp1]
        rfl }
  have huμ : ∀ t : unitInterval, Circle.exp (Γ t) = u (μ t) := by
    intro t
    rw [hΓ t]
    show _ = V (Manifold.sphereEquiv A ((Manifold.sphereEquiv A).symm
      (stereoInv (T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I))))))
    rw [Equiv.apply_symm_apply, hVs]
  refine ⟨u, x₁, fromPath (Path.Homotopic.Quotient.mk μ), hsm, ?_⟩
  have key := fun m : ℤ => Circle.fundamentalGroupEquiv_apply_eq_iff (μ.map u.continuous) Γ
    (fun t => huμ t) m
  rcases hΓ1 with h | h
  · left
    exact (key 1).2 (by rw [h]; push_cast; ring)
  · right
    exact (key (-1)).2 (by rw [h]; push_cast; ring)

/-- **A circle-valued map on a knot complement that winds once along the meridians.**  The
complement of a knot `K` in the 3-sphere has a smooth map `u` to the unit circle of `ℂ` whose
winding number along every meridian of `K`, at every base point, is `1`: the induced map on
fundamental groups, followed by the identification of the fundamental group of the circle with
the integers for which the counterclockwise loop is `1`, sends every meridian to `1`. -/
theorem exists_circle_map_complement
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ u : C(↥K.complement, Circle), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (u x : ℂ)) ∧
      ∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
        Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) =
          Multiplicative.ofAdd 1 := by
  have hpc := K.pathConnectedSpace_complement_sphere
  obtain ⟨u, x₁, ℓ, hu, hℓ⟩ := K.exists_circle_map_complement_winding
  obtain ⟨ψ, -, hψk, hψm⟩ := K.exists_monoidHom_meridian x₁
  -- a meridian at the base point
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  let g₁ : FundamentalGroup K.complement x₁ :=
    fundamentalGroupMulEquivOfPath (hpc.somePath (T.basePoint 0) x₁) (T.meridianClass 0)
  have hg₁ : K.IsMeridian 0 g₁ := ⟨T, ho, _, rfl⟩
  -- the winding number as a homomorphism
  let w : FundamentalGroup K.complement x₁ →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (u x₁)).toMonoidHom.comp (FundamentalGroup.map u x₁)
  have hw : ∀ g, w g = Circle.fundamentalGroupEquiv (u x₁) (FundamentalGroup.map u x₁ g) :=
    fun g => rfl
  have hker : ψ.ker ≤ w.ker := hψk ▸ Abelianization.commutator_subset_ker w
  have hfac : ∀ a b, ψ a = ψ b → w a = w b := by
    intro a b hab
    have h1 : a⁻¹ * b ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hab, inv_mul_cancel]
    have h2 := MonoidHom.mem_ker.1 (hker h1)
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2
  -- the loop of winding number `±1` is homologous to a power of the meridian
  set n : ℤ := Multiplicative.toAdd (ψ ℓ) 0 with hn
  have hψℓ : ψ ℓ = ψ (g₁ ^ n) := by
    rw [map_zpow, hψm 0 g₁ hg₁]
    apply Multiplicative.toAdd.injective
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [toAdd_zpow]
    simp [hn]
  have hwℓ : w ℓ = w g₁ ^ n := by rw [hfac _ _ hψℓ, map_zpow]
  have hunit : Multiplicative.toAdd (w g₁) = 1 ∨ Multiplicative.toAdd (w g₁) = -1 := by
    have h1 : Multiplicative.toAdd (w g₁) * n = Multiplicative.toAdd (w ℓ) := by
      rw [hwℓ, toAdd_zpow, smul_eq_mul, mul_comm]
    rcases hℓ with h | h
    · rw [hw ℓ, h, toAdd_ofAdd] at h1
      exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1)
    · rw [hw ℓ, h, toAdd_ofAdd] at h1
      have h2 : Multiplicative.toAdd (w g₁) * (-n) = 1 := by rw [mul_neg, h1, neg_neg]
      exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h2)
  -- all meridians at all base points have the same winding number
  have hall : ∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
      Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) = w g₁ := by
    intro x g hg
    have hg' := hg.map_path (hpc.somePath x x₁)
    have h1 : w (fundamentalGroupMulEquivOfPath (hpc.somePath x x₁) g) = w g₁ :=
      hfac _ _ (by rw [hψm 0 _ hg', hψm 0 g₁ hg₁])
    rw [← h1, hw, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      Circle.fundamentalGroupEquiv_mulEquivOfPath]
  rcases hunit with h | h
  · refine ⟨u, hu, fun x g hg => ?_⟩
    rw [hall x g hg, ← h, ofAdd_toAdd]
  · -- the complex conjugate of the map
    refine ⟨(Circle.zpowMap (-1)).comp u, ?_, fun x g hg => ?_⟩
    · have h1 : (fun x => (((Circle.zpowMap (-1)).comp u) x : ℂ)) =
          fun x => Complex.conjCLE (u x : ℂ) := by
        funext x
        show ((u x ^ (-1 : ℤ) : Circle) : ℂ) = _
        rw [zpow_neg_one, Circle.coe_inv_eq_conj]
        rfl
      rw [h1]
      exact Complex.conjCLE.contDiff.comp_contMDiff hu
    · have hmap : FundamentalGroup.map ((Circle.zpowMap (-1)).comp u) x g =
          FundamentalGroup.map (Circle.zpowMap (-1)) (u x) (FundamentalGroup.map u x g) := by
        induction g using Quotient.inductionOn with
        | _ γ => rfl
      rw [hmap]
      refine (Circle.fundamentalGroupEquiv_map_inv (u x) _).trans ?_
      rw [hall x g hg]
      apply Multiplicative.toAdd.injective
      rw [toAdd_inv, h, toAdd_ofAdd, neg_neg]

/-- Every base point of the complement of a link in the 3-sphere carries a meridian of each
component. -/
theorem exists_isMeridian_at {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i : Fin n) (x : L.complement) : ∃ g : FundamentalGroup L.complement x, L.IsMeridian i g := by
  have hpc := L.pathConnectedSpace_complement_sphere
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  exact ⟨_, T, ho, hpc.somePath (T.basePoint i) x, rfl⟩

/-- **A knot complement maps onto the circle on fundamental groups.**  The complement of a knot
`K` in the 3-sphere has a smooth map `u` to the unit circle of `ℂ` that sends every meridian to
the counterclockwise generator of the fundamental group of the circle, and that is therefore
surjective on fundamental groups at every base point. -/
theorem exists_circle_map_complement_surjective
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ u : C(↥K.complement, Circle), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (u x : ℂ)) ∧
      (∀ (x : K.complement) (g : FundamentalGroup K.complement x), K.IsMeridian 0 g →
        Circle.fundamentalGroupEquiv (u x) (FundamentalGroup.map u x g) =
          Multiplicative.ofAdd 1) ∧
      ∀ x : K.complement, Function.Surjective (FundamentalGroup.map u x) := by
  obtain ⟨u, hu, hm⟩ := K.exists_circle_map_complement
  refine ⟨u, hu, hm, fun x a => ?_⟩
  obtain ⟨g, hg⟩ := K.exists_isMeridian_at 0 x
  refine ⟨g ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv (u x) a), ?_⟩
  apply (Circle.fundamentalGroupEquiv (u x)).injective
  rw [map_zpow, map_zpow, hm x g hg]
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]

/-- **The classifying map of the infinite cyclic covering of a knot complement.**  The
complement of a knot in the 3-sphere has a continuous map to the circle `ℝ / ℤ` that is
surjective on fundamental groups at every base point; the pull-back along it of the covering
`ℝ → ℝ / ℤ` is the infinite cyclic covering of the knot complement. -/
theorem exists_addCircle_map_complement_surjective
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ φ : C(↥K.complement, AddCircle (1 : ℝ)),
      ∀ x : K.complement, Function.Surjective (FundamentalGroup.map φ x) := by
  obtain ⟨u, -, -, hs⟩ := K.exists_circle_map_complement_surjective
  let h : Circle ≃ₜ AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm
  refine ⟨(h : C(Circle, AddCircle (1 : ℝ))).comp u, fun x a => ?_⟩
  obtain ⟨b, hb⟩ := (FundamentalGroup.map_homeomorph_bijective h (u x)).2 a
  obtain ⟨g, hg⟩ := hs x b
  refine ⟨g, ?_⟩
  rw [← hb, ← hg]
  exact FundamentalGroup.map_comp_apply (h : C(Circle, AddCircle (1 : ℝ))) u x g

end Link

end Knot
