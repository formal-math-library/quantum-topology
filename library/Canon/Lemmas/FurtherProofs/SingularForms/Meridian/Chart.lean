/-
Coordinates near a point of a link off its arc.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.LinkFrame

/-!
# Coordinates near a meridian

Near a point of a link off its arc a linear function and a defining function of the link are
coordinates of the three-sphere.  The circles round zero of the second coordinate are meridians.

## Main definition

* `FurtherProofs.InstantonKnot.IsMeridianChart`: the coordinates.

## Main result

* `FurtherProofs.InstantonKnot.exists_isMeridianChart`: they exist.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Metric Set SingularInstanton

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The map `S` parametrises the part `U` of the sphere by the values of the linear function `η` and
of the function `ζ`; the link is there the set of zeros of `ζ`, and there is no point of the arc. -/
structure IsMeridianChart (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (ζ : ℍ[ℝ] → ℂ)
    (η : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 1)) (U : Set ℍ[ℝ])
    (S : EuclideanSpace ℝ (Fin 1) × ℂ → ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 1)) (ε : ℝ) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ S (ball (t, 0) ε)
  mem {q : EuclideanSpace ℝ (Fin 1) × ℂ} : q ∈ ball (t, 0) ε → S q ∈ U
  norm_eq_one {q : EuclideanSpace ℝ (Fin 1) × ℂ} : q ∈ ball (t, 0) ε → ‖S q‖ = 1
  apply_eq {q : EuclideanSpace ℝ (Fin 1) × ℂ} : q ∈ ball (t, 0) ε → (η (S q), ζ (S q)) = q
  mem_complement {q : EuclideanSpace ℝ (Fin 1) × ℂ} : q ∈ ball (t, 0) ε → q.2 ≠ 0 →
    S q ∈ Γ.complement
  mem_ball {x : ℍ[ℝ]} : x ∈ U → ‖x‖ = 1 → (η x, ζ x) ∈ ball (t, (0 : ℂ)) ε
  leftInverse {x : ℍ[ℝ]} : x ∈ U → ‖x‖ = 1 → S (η x, ζ x) = x

/-- There is a point of the link off the arc. -/
private theorem exists_link_notMem_arc (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ i t, ∀ s ∈ Icc (0 : ℝ) 1, toQuaternion (Γ.link i t) ≠ toQuaternion (Γ.arcCoe s) := by
  obtain ⟨i, j, s, t, hij, e0, e1, -⟩ := Γ.exists_ends
  refine ⟨i, s + 1, fun u hu h => ?_⟩
  have h1 : Γ.link i (s + 1) = Γ.arc u :=
    Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)
  rcases eq_or_ne u 0 with rfl | hu0
  · obtain ⟨k, hk⟩ := (Γ.link.injective (h1.trans e0)).2
    rw [add_sub_cancel_left] at hk
    have h2 := Real.two_le_pi
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith
  rcases eq_or_ne u 1 with rfl | hu1
  · exact hij (Γ.link.injective (h1.trans e1)).1
  · exact Γ.arc_ne_link u ⟨hu.1.lt_of_ne' hu0, hu.2.lt_of_ne hu1⟩ i _ h1.symm

/-- A quaternion with the square `-1` is imaginary. -/
theorem re_eq_zero_of_mul_self {q : ℍ[ℝ]} (h : q * q = -1) : q.re = 0 := by
  have h0 := congrArg (fun q : ℍ[ℝ] => q.re) h
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] at h0 h1 h2 h3
  by_contra hq
  have e1 : q.imI = 0 := mul_left_cancel₀ hq (by linarith)
  have e2 : q.imJ = 0 := mul_left_cancel₀ hq (by linarith)
  have e3 : q.imK = 0 := mul_left_cancel₀ hq (by linarith)
  rw [e1, e2, e3] at h0
  nlinarith [mul_self_nonneg q.re]

/-- **Coordinates near a meridian** exist, and the holonomies of the model connections round small
meridians are imaginary. -/
theorem exists_isMeridianChart {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ ζ) :
    ∃ η U S t, ∃ ε > 0, IsMeridianChart Γ ζ η U S t ε ∧ ∀ A, IsSingularModel Γ A →
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (holonomyAround A fun τ : ℝ => S (t, r * Complex.exp (τ * Complex.I))).re = 0 := by
  obtain ⟨i, u, hne⟩ := exists_link_notMem_arc Γ
  set x := toQuaternion (Γ.link i u)
  have hx1 : ‖x‖ = 1 := ArcLink.norm_link i u
  have hx0 : ζ x = 0 := (hζ.2.1 _ hx1).2 ⟨i, u, rfl⟩
  obtain ⟨η, Ψ, hxΨ, hΨ, hs⟩ := hζ.simpleFunction.exists_coordinates hx1 hx0
  have hz {y : ℍ[ℝ]} (hy : ‖y‖ = 1) : hζ.simpleFunction.extension y = ζ y :=
    hζ.simpleFunction.extension_apply hy
  let j (q : EuclideanSpace ℝ (Fin 1) × ℂ) : EuclideanSpace ℝ (Fin 1) × ℝ × ℂ := (q.1, 0, q.2)
  have hj : ContDiff ℝ ∞ j := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hΨj {y : ℍ[ℝ]} (hy : ‖y‖ = 1) : Ψ y = j (η y, ζ y) := by
    rw [hΨ, hy, hz hy, one_pow, sub_self]
  have hΨx : Ψ x = (η x, 0, 0) := by rw [hΨj hx1, hx0]
  have ht : (η x, (0 : ℝ), (0 : ℂ)) ∈ Ψ.target := hΨx ▸ Ψ.map_source hxΨ
  have hxs : Ψ.symm (η x, 0, 0) = x := by rw [← hΨx, Ψ.left_inv hxΨ]
  have hK : IsClosed ((fun s => toQuaternion (Γ.arcCoe s)) '' Icc 0 1) :=
    (isCompact_Icc.image (continuous_toQuaternion.comp Γ.contDiff_arcCoe.continuous)).isClosed
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hj.continuous.continuousAt (x := (η x, (0 : ℂ)))).eventually
      ((Ψ.open_target.eventually_mem ht).and ((Ψ.continuousAt_symm ht).eventually
        (hK.isOpen_compl.mem_nhds fun ⟨s, hs, h⟩ => hne s hs (hxs.symm.trans h.symm)))))
  have hS {q : EuclideanSpace ℝ (Fin 1) × ℂ} (hq : q ∈ ball (η x, 0) ε) :
      ‖Ψ.symm (j q)‖ = 1 ∧ (η (Ψ.symm (j q)), ζ (Ψ.symm (j q))) = q := by
    have h := (hΨ _).symm.trans (Ψ.right_inv (hb q hq).1)
    simp only [j, Prod.mk.injEq] at h
    have h1 : ‖Ψ.symm (j q)‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← sub_eq_zero, h.2.1]
    exact ⟨h1, Prod.ext h.1 ((hz h1).symm.trans h.2.2)⟩
  refine ⟨η, Ψ.source ∩ {y | (η y, hζ.simpleFunction.extension y) ∈ ball (η x, (0 : ℂ)) ε},
    Ψ.symm ∘ j, η x, ε, hε, ⟨Ψ.open_source.inter (isOpen_ball.preimage (η.continuous.prodMk
      hζ.simpleFunction.contDiff_extension.continuous)), hs.comp hj.contDiffOn fun q hq =>
        (hb q hq).1, fun {q} hq => ⟨Ψ.map_target (hb q hq).1, ?_⟩, fun hq => (hS hq).1,
    fun hq => (hS hq).2, fun {q} hq hq0 => ⟨(hS hq).1, ?_⟩, fun {y} hy hy1 => hz hy1 ▸ hy.2,
    fun {y} hy hy1 => ?_⟩, fun A hA => ?_⟩
  · rw [mem_ofPred_eq, Function.comp_apply, hz (hS hq).1, (hS hq).2]
    exact hq
  · rintro (h | ⟨s, hs, h⟩)
    · exact hq0 ((congrArg Prod.snd (hS hq).2).symm.trans ((hζ.2.1 _ (hS hq).1).2 h))
    · exact (hb q hq).2 ⟨s, hs, h.symm⟩
  · rw [Function.comp_apply, ← hΨj hy1, Ψ.left_inv hy.1]
  · obtain ⟨ε', hε', h⟩ := Orbifold.exists_holonomyAround_mul_self hA hζ hΨ hs ht
      fun s hs => hxs.symm ▸ hne s hs
    filter_upwards [Ioo_mem_nhdsGT hε'] with r hr
    exact re_eq_zero_of_mul_self (h r hr.1 hr.2).2.2

end FurtherProofs.InstantonKnot
