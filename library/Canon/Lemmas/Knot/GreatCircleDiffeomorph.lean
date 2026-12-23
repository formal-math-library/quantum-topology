/-
Orientation-preserving diffeomorphisms of the 3-sphere that fix the great circle.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Diffeomorphisms of the 3-sphere that fix the great circle

An orientation-preserving diffeomorphism of the 3-sphere that fixes every point of the great
circle maps the complement of the great circle onto itself, and on the group of the great
circle, which is infinite cyclic, it induces the identity: it carries an orientation-preserving
tube of the great circle to such a tube, and the meridian of each of them has integer `1`.  Hence
such a diffeomorphism cannot change the number of times a closed curve winds around the great
circle.

* `Knot.SphereTube.groupEquiv_map_of_preserves`: the induced homomorphism keeps the integer of
  every class.
* `Knot.SphereTube.groupEquiv_eq_of_preserves`: a loop and its image have the same integer.
* `Knot.SphereTube.groupEquiv_of_coe_eq_torusPoint`: the curve `t ↦ (r₁ e^{it}, r₂ e^{ikt})` has
  integer `k`.
* `Knot.SphereTube.eq_of_preserves_of_map_torusPoint`: the diffeomorphism cannot map the curve
  `t ↦ (r₁ e^{it}, r₂ e^{ikt})` to the curve `t ↦ (r₁' e^{it}, r₂' e^{ilt})` unless `k = l`.
-/

open scoped Manifold ContDiff
open unitInterval Metric

namespace Knot.SphereTube

variable {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A bijection of the 3-sphere that fixes every point of the great circle maps the complement of
the great circle onto itself. -/
theorem map_mem_complement_iff (hU : ∀ t, ψ (greatCircle 0 t) = greatCircle 0 t)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ψ x ∈ greatCircle.complement ↔ x ∈ greatCircle.complement := by
  rw [Link.mem_complement, Link.mem_complement]
  constructor
  · intro h i t ht
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h 0 t (by rw [← ht, hU])
  · intro h i t ht
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [← hU t] at ht
    exact h 0 t (ψ.injective ht)

/-- An orientation-preserving diffeomorphism of the 3-sphere that fixes every point of the great
circle acts as the identity on the group of the great circle, read in the integers: a continuous
map `f` of the complement that is the restriction of the diffeomorphism induces on the
fundamental group a homomorphism that keeps the integer of every class. -/
theorem groupEquiv_map_of_preserves
    (hψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ)
    (hU : ∀ t, ψ (greatCircle 0 t) = greatCircle 0 t)
    (f : C(greatCircle.complement, greatCircle.complement))
    (hf : ∀ x, ((f x : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ψ x)
    (x : greatCircle.complement) (g : FundamentalGroup greatCircle.complement x) :
    groupEquiv (f x) (FundamentalGroup.map f x g) = groupEquiv x g := by
  have hd : ∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ y) := by
    intro y
    obtain ⟨A, hA, -⟩ := hψ y
    intro v w hvw
    exact A.injective (by rw [hA, hA]; exact hvw)
  have hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := ψ.contMDiff
  let T : Tube greatCircle := tube 0
  let T' : Tube greatCircle := (T.map ψ hψs ψ.injective hd).copy greatCircle (fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (hU t).symm)
  have hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3) := by
    intro i p
    exact Manifold.Orientation.PreservesAt.comp (f := T i) (g := ψ) (x := p) (hψ _)
      (preservesOrientation_tube 0 i p) (hψs.mdifferentiable (by simp) _)
      (((T.contMDiff_self i) p).mdifferentiableAt (by simp))
  let x₀ : greatCircle.complement := ⟨T 0 (0, 1), T.mem_complement 0 0 one_ne_zero⟩
  let μ : Path x₀ x₀ :=
    { toFun := fun s => ⟨T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)),
        T.mem_complement 0 0 (Complex.exp_ne_zero _)⟩
      continuous_toFun :=
        Continuous.subtype_mk ((T.contMDiff 0).continuous.comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [x₀]
      target' := by
        apply Subtype.ext
        simp [x₀, Complex.exp_two_pi_mul_I] }
  have h1 : groupEquiv x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) =
      Multiplicative.ofAdd 1 :=
    groupEquiv_meridian_of_preservesOrientation T (preservesOrientation_tube 0) μ fun s => rfl
  have h2 : groupEquiv (f x₀) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (μ.map f.continuous))) = Multiplicative.ofAdd 1 :=
    groupEquiv_meridian_of_preservesOrientation T' hT' (μ.map f.continuous) fun s => hf _
  let Φ : Multiplicative ℤ →* Multiplicative ℤ :=
    ((groupEquiv (f x₀)).toMonoidHom.comp (FundamentalGroup.map f x₀)).comp
      (groupEquiv x₀).symm.toMonoidHom
  have hΦ : Φ = MonoidHom.id _ := by
    refine MonoidHom.ext_mint ?_
    change groupEquiv (f x₀) (FundamentalGroup.map f x₀ ((groupEquiv x₀).symm
      (Multiplicative.ofAdd 1))) = Multiplicative.ofAdd 1
    have h3 : (groupEquiv x₀).symm (Multiplicative.ofAdd 1) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ) := by
      rw [← h1, MulEquiv.symm_apply_apply]
    rw [h3]
    exact h2
  have key : ∀ g₀ : FundamentalGroup greatCircle.complement x₀,
      groupEquiv (f x₀) (FundamentalGroup.map f x₀ g₀) = groupEquiv x₀ g₀ := by
    intro g₀
    have h := congrArg (fun F : Multiplicative ℤ →* Multiplicative ℤ => F (groupEquiv x₀ g₀)) hΦ
    change groupEquiv (f x₀) (FundamentalGroup.map f x₀ ((groupEquiv x₀).symm
      (groupEquiv x₀ g₀))) = groupEquiv x₀ g₀ at h
    rwa [MulEquiv.symm_apply_apply] at h
  let δ : Path x₀ x := PathConnectedSpace.somePath x₀ x
  have hg : FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm g) = g := by
    have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply δ.symm g
    rwa [Path.symm_symm] at h
  rw [← hg, FundamentalGroup.map_fundamentalGroupMulEquivOfPath, groupEquiv_transport,
    groupEquiv_transport, key]

/-- An orientation-preserving diffeomorphism of the 3-sphere that fixes every point of the great
circle keeps the integer of every loop in the complement of the great circle: a loop and its
image have the same integer. -/
theorem groupEquiv_eq_of_preserves
    (hψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ)
    (hU : ∀ t, ψ (greatCircle 0 t) = greatCircle 0 t) {x y : greatCircle.complement}
    (γ : Path x x) (γ' : Path y y)
    (h : ∀ s, ((γ' s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ψ (γ s)) :
    groupEquiv y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) =
      groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  let f : C(greatCircle.complement, greatCircle.complement) :=
    ⟨fun z => ⟨ψ z, (map_mem_complement_iff hU z).2 z.2⟩,
      Continuous.subtype_mk (ψ.continuous.comp continuous_subtype_val) _⟩
  have hy : y = f x := by
    apply Subtype.ext
    have h0 := h 0
    rw [γ'.source, γ.source] at h0
    exact h0
  subst hy
  have hγ' : γ' = γ.map f.continuous := Path.ext (funext fun s => Subtype.ext (h s))
  rw [hγ']
  exact groupEquiv_map_of_preserves hψ hU f (fun _ => rfl) x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))

/-- A point of `ℝ⁴ = ℂ²` whose second complex coordinate has positive modulus, on the sphere,
lies in the complement of the great circle. -/
theorem mem_complement_of_coe_eq_torusPoint {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {r₁ r₂ θ φ : ℝ} (h2 : 0 < r₂) (hx : (x : EuclideanSpace ℝ (Fin 4)) = torusPoint r₁ r₂ θ φ) :
    x ∈ greatCircle.complement := by
  change x ∈ greatCircle.carrierᶜ
  rw [carrier_greatCircle]
  rintro ⟨h, h'⟩
  rw [hx] at h h'
  rw [torusPoint.apply_two] at h
  rw [torusPoint.apply_three] at h'
  have hc : Real.cos φ = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h h2.ne'
    · exact h
  have hs : Real.sin φ = 0 := by
    rcases mul_eq_zero.1 h' with h | h
    · exact absurd h h2.ne'
    · exact h
  have := Real.cos_sq_add_sin_sq φ
  rw [hc, hs] at this
  norm_num at this

/-- The integer, in the group of the great circle, of a loop that runs once along the closed
curve `t ↦ (r₁ e^{it}, r₂ e^{ikt})` with `r₂ > 0` is `k`. -/
theorem groupEquiv_of_coe_eq_torusPoint {r₁ r₂ : ℝ} (h2 : 0 < r₂) (k : ℤ)
    {x : greatCircle.complement} (γ : Path x x)
    (hγ : ∀ s : I, (((γ s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = torusPoint r₁ r₂ (2 * Real.pi * s) (k * (2 * Real.pi * s))) :
    groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k := by
  refine (groupEquiv_eq_iff γ ⟨fun s => k * (2 * Real.pi * s), by fun_prop⟩
    (fun _ => r₂) (fun _ => h2) (fun s => ?_) (fun s => ?_) k).2 ?_
  · rw [hγ s, torusPoint.apply_two]
    rfl
  · rw [hγ s, torusPoint.apply_three]
    rfl
  · show (k : ℝ) * (2 * Real.pi * ((1 : I) : ℝ)) =
      (k : ℝ) * (2 * Real.pi * ((0 : I) : ℝ)) + (k : ℝ) * (2 * Real.pi)
    simp

/-- An orientation-preserving diffeomorphism of the 3-sphere that fixes every point of the great
circle `z₂ = 0` cannot change the number of times a curve winds around it: if it maps the point
`(r₁ e^{it}, r₂ e^{ikt})` to the point `(r₁' e^{it}, r₂' e^{ilt})` for every `t`, the radii `r₂`
and `r₂'` being positive, then `k = l`. -/
theorem eq_of_preserves_of_map_torusPoint
    (hψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ)
    (hU : ∀ t, ψ (greatCircle 0 t) = greatCircle 0 t) {r₁ r₂ r₁' r₂' : ℝ} (h2 : 0 < r₂)
    (h2' : 0 < r₂') (k l : ℤ) (P : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hP : ∀ t, (P t : EuclideanSpace ℝ (Fin 4)) = torusPoint r₁ r₂ t (k * t))
    (hQ : ∀ t, (ψ (P t) : EuclideanSpace ℝ (Fin 4)) = torusPoint r₁' r₂' t (l * t)) : k = l := by
  have hPc : Continuous P := by
    refine continuous_induced_rng.2 ?_
    have h : (Subtype.val ∘ P) = fun t : ℝ => torusPoint r₁ r₂ t (k * t) := funext hP
    rw [h]
    exact (torusPoint.contDiff (n := 0) contDiff_const contDiff_const contDiff_id
      (contDiff_const.mul contDiff_id)).continuous
  have hper : P (2 * Real.pi * ((1 : I) : ℝ)) = P (2 * Real.pi * ((0 : I) : ℝ)) := by
    apply Subtype.ext
    rw [hP, hP]
    have h := torusPoint.add_int_mul_two_pi r₁ r₂ 0 0 1 k
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero]
    simpa using h
  let γ : Path (⟨P (2 * Real.pi * ((0 : I) : ℝ)), mem_complement_of_coe_eq_torusPoint h2 (hP _)⟩ :
      greatCircle.complement) ⟨P (2 * Real.pi * ((0 : I) : ℝ)),
        mem_complement_of_coe_eq_torusPoint h2 (hP _)⟩ :=
    { toFun := fun s => ⟨P (2 * Real.pi * s), mem_complement_of_coe_eq_torusPoint h2 (hP _)⟩
      continuous_toFun := Continuous.subtype_mk (hPc.comp (by fun_prop)) _
      source' := rfl
      target' := Subtype.ext hper }
  let γ' : Path (⟨ψ (P (2 * Real.pi * ((0 : I) : ℝ))),
        mem_complement_of_coe_eq_torusPoint h2' (hQ _)⟩ : greatCircle.complement)
      ⟨ψ (P (2 * Real.pi * ((0 : I) : ℝ))), mem_complement_of_coe_eq_torusPoint h2' (hQ _)⟩ :=
    { toFun := fun s => ⟨ψ (P (2 * Real.pi * s)), mem_complement_of_coe_eq_torusPoint h2' (hQ _)⟩
      continuous_toFun := Continuous.subtype_mk (ψ.continuous.comp (hPc.comp (by fun_prop))) _
      source' := rfl
      target' := Subtype.ext (congrArg ψ hper) }
  have h1 := groupEquiv_of_coe_eq_torusPoint h2 k γ fun s => hP _
  have h3 := groupEquiv_of_coe_eq_torusPoint h2' l γ' fun s => hQ _
  have h4 := groupEquiv_eq_of_preserves hψ hU γ γ' fun s => rfl
  rw [h1, h3] at h4
  exact (Multiplicative.ofAdd.injective h4).symm

end Knot.SphereTube
