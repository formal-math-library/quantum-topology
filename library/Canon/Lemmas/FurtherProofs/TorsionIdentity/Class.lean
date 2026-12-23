/-
The class of the dual knot as a linking number with the great circle.
-/
import Canon.Lemmas.FloerApplications.LensSpace.DualKnot.Class
import Canon.Lemmas.FurtherProofs.TorsionIdentity.GeneralPosition

/-!
# The class of the dual knot

The dual knot of a lens space surgery has an exponent `a`, the power of the deck transformation
that carries the start of a lift to its end.  Moved off the core of the surgery on the great
circle it is a knot of the sphere that winds `± q a` times round the great circle, modulo `p`.
So the torsion identity of separated surgeries holds for the class `a`.

## Main results

* `FurtherProofs.TorsionIdentity.modEq_of_hasTurns`: turns and exponent.
* `FurtherProofs.TorsionIdentity.sphereLinkingNumber_eq_of_hasTurns`: turns and linking.
* `FurtherProofs.TorsionIdentity.exists_torsion_identity_of_hasExponent`: the identity.
-/

open Set Metric Real Topology
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FurtherProofs.TorsionIdentity

open Knot Knot.SphereTube Manifold3.UnknotSurgery AddMonoidAlgebra
open FarFloer FarFloer.LensDual FloerLinks.Greene
open FarFloer.LensSpace (sphereSwap sideMap scaledTube)

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

variable {L : Type} {π₀ : S3 → L} {p : ℕ} {q : ℤ}

/-- **Turns and exponent.**  Let `W` be the `p`-th power of the direction of the second coordinate
of the lifts of a loop off the core.  If `W` turns `j` times and the loop has the exponent `a`,
then `j ≡ q a`. -/
theorem modEq_of_hasTurns (hp : 0 < p) {W : ℝ → Circle} {γ : ℝ → L} {a j : ℤ}
    (ha : HasExponent (π₀ ∘ Manifold3.complexCoordinates) p q γ a)
    (hγ : ∀ t v, π₀ v = γ t → wCoord (v : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
      W t = wDirection v ^ p)
    (hj : Circle.HasTurns (fun τ => W (2 * π * τ)) j) : j ≡ q * a [ZMOD p] := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨D, hD, hDj⟩ := hj
  obtain ⟨Γ, hΓ, hend⟩ := ha
  let s : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hs : Continuous s := continuous_subtype_val.comp continuous_projIcc
  let v : ℝ → S3 := fun t => Manifold3.complexCoordinates (Γ (2 * π * s t))
  have hv : ∀ t, π₀ (v t) = γ (2 * π * s t) := fun t => hΓ _
    ⟨mul_nonneg two_pi_pos.le (projIcc (0 : ℝ) 1 zero_le_one t).2.1,
      mul_le_of_le_one_right two_pi_pos.le (projIcc (0 : ℝ) 1 zero_le_one t).2.2⟩
  have hvc : Continuous v := by
    rw [show v = Manifold3.coordSphere ∘ fun t => Γ (2 * π * s t) from
      funext fun t => Subtype.ext rfl]
    exact Manifold3.coordSphere.continuous.comp (Γ.continuous.comp (continuous_const.mul hs))
  obtain ⟨B, hB⟩ := Circle.exists_lift_of_forall_map_eq_one
    (⟨_, continuous_wDirection_comp hvc fun t => (hγ _ _ (hv t)).1⟩ : C(ℝ, Circle)) 0
    fun α => by rw [Subsingleton.elim α 1, map_one]
  replace hB : ∀ t, Circle.exp (B t) = wDirection (v t) := hB
  replace hD : ∀ t, Circle.exp (D t) = W (2 * π * t) := hD
  obtain ⟨m, hm⟩ := Circle.exists_lift_sub_const (D := fun t => p * B t) (D' := fun t => D (s t))
    (by fun_prop) (D.continuous.comp hs) fun t => by
      rw [hD, (hγ _ _ (hv t)).2, ← nsmul_eq_mul, Circle.exp_nsmul, hB]
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s 1 = 1 := by simp [s]
  have hD1 : D 1 = D 0 + j * (2 * π) := by simpa using hDj 0
  have hB1 : B 1 = B 0 + j * (2 * π / p) := by
    have h0 := hm 0
    have h1 := hm 1
    simp only [hs0, hs1] at h0 h1
    field_simp
    linarith
  -- the end of the lift
  have hw : wDirection (v 1) = Circle.exp (2 * π / p) ^ (q * a) * wDirection (v 0) := by
    have h0 := (hγ _ _ (hv 0)).1
    refine wDirection_eq (norm_pos_iff.2 h0) ?_
    have e : ∀ t, wCoord (v t : EuclideanSpace ℝ (Fin 4)) =
        (Γ (2 * π * s t) : EuclideanSpace ℂ (Fin 2)) 1 := fun t => Complex.ext rfl rfl
    rw [Circle.coe_mul, mul_left_comm, wDirection, dif_neg h0, ← Circle.norm_mul_unitVector, e, e,
      hs0, hs1, mul_zero, mul_one, hend]
    rfl
  rw [← hB, ← hB, hB1, Circle.exp_add, mul_comm, ← zsmul_eq_mul, Circle.exp_zsmul] at hw
  have h1 := mul_right_cancel hw
  refine Int.modEq_iff_dvd.2 ((Circle.exp_two_pi_div_zpow_eq_one_iff hp.ne' _).1 ?_)
  rw [zpow_sub, h1, mul_inv_cancel]

/-- The factors of the torsion identity at two opposite classes differ by a unit. -/
theorem mul_single_sub_one_of_neg {x y : ZMod p} {A B : AddMonoidAlgebra ℤ (ZMod p)}
    (h : A * (single (-y) 1 - 1) * (single (-x) 1 - 1) = B) :
    A * (single x 1 - 1) * (single y 1 - 1) = single (x + y) 1 * B := by
  have key : ∀ a : ZMod p,
      (single a 1 - 1 : AddMonoidAlgebra ℤ (ZMod p)) = -(single a 1 * (single (-a) 1 - 1)) := by
    intro a
    rw [mul_sub, mul_one, single_mul_single, add_neg_cancel, one_mul, ← one_def, neg_sub]
  rw [key x, key y, ← h, ← show single x 1 * single y 1 = (single (x + y) 1 : ℤ[ZMod p]) by
    rw [single_mul_single, one_mul]]
  ring

/-- **The linking number with the great circle** is the number of turns of the direction of the
last two coordinates. -/
theorem sphereLinkingNumber_eq_of_hasTurns {Lk : Link (𝓡 3) S3 2} {U : Tube Lk}
    (hA : Lk.component 0 = greatCircle)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3)) {ρ : ℝ} (hρ : 0 < ρ)
    (hUA : ∀ x, U 0 x = tube 0 0 (x.1, OpenPartialHomeomorph.univBall (0 : ℂ) ρ x.2)) {N : ℤ}
    (hN : Circle.HasTurns (fun τ => wDirection (Lk 1 (2 * π * τ))) N) :
    Lk.sphereLinkingNumber 0 1 = N := by
  refine (hN.unique (hasTurns_sphereLinkingNumber U hU zero_ne_one
    (continuous_wDirection_comp continuous_subtype_val fun x => ?_) ?_)).symm
  · refine (Manifold3.UnknotSurgery.mem_complement_greatCircle _).1 ((Link.mem_complement _ _).2
      fun k s hs => x.2 ⟨s, ?_⟩)
    rw [← hA] at hs
    exact hs
  · obtain ⟨u', hu'⟩ := LensSpace.exists_univBall_exp hρ 0
    refine ⟨⟨fun τ => 2 * π * τ, by fun_prop⟩, fun τ => ?_, fun τ => ?_⟩
    · refine (wDirection_eq (c := (SphereTube.rho (0, Complex.exp ((u' : ℂ) +
        ((2 * π * τ : ℝ) : ℂ) * Complex.I)))⁻¹ * Real.exp u')
        (mul_pos (inv_pos.2 (rho_pos _)) (Real.exp_pos _)) ?_).symm
      have hz : Complex.exp (2 * π * τ * Complex.I) =
          Complex.exp (((0 : ℝ) : ℂ) + ((2 * π * τ : ℝ) : ℂ) * Complex.I) := by simp
      rw [hUA, hz, hu']
      show wCoord (tubeMap 0 (0, _) : EuclideanSpace ℝ (Fin 4)) = _
      rw [wCoord_tubeMap_zero, Circle.coe_exp, Complex.exp_add, ← Complex.ofReal_exp]
      simp only [ContinuousMap.coe_mk]
      push_cast
      ring
    · show 2 * π * (τ + 1) = 2 * π * τ + _
      push_cast
      ring

variable [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  [T2Space L] {oL : Manifold.Orientation (𝓡 3) L}

/-- **The torsion identity of the dual class.**  If a surgery map of slope `p` leaves out a knot of
`L(p, q)` with exponent `a`, then `p ∣ q a² + 1` and the torsion identity holds with the
class `a`. -/
theorem exists_torsion_identity_of_hasExponent (hp : 0 < p)
    (hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p q (π₀ ∘ Manifold3.complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves oL π₀) {C : Link (𝓡 3) L 1} {a : ℤ}
    (ha : HasExponent (π₀ ∘ Manifold3.complexCoordinates) p q (C 0) a)
    {K : Link (𝓡 3) S3 1} {T : Tube K} (hT : T.IsZeroFramed) {g : S3 → L}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oL g)
    (hcore : (g '' (K.complement : Set S3))ᶜ = range (C 0))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    (p : ℤ) ∣ q * a ^ 2 + 1 ∧ ∃ (η : ℤˣ) (m : ZMod p),
      mapDomain (Int.cast : ℤ → ZMod p) Δ * (single (a : ZMod p) 1 - 1) *
          (single ((q * a : ℤ) : ZMod p) 1 - 1) =
        (η : ℤ) • (single m 1 * (single 1 1 - 1) ^ 2) := by
  obtain ⟨n, hqn⟩ : ∃ n : ℤ, q * n ≡ 1 [ZMOD p] := by
    obtain ⟨x, y, hxy⟩ := hπ.isCoprime hp
    exact ⟨y, Int.modEq_iff_dvd.2 ⟨x, by linear_combination -hxy⟩⟩
  obtain ⟨g', hg', hg'c⟩ := LensSpace.exists_isSurgeryMap_of_projection hp hπ ho hqn
  have e₁ : ∀ x : ℤ, (fun _ : Fin 1 => x) = ![x] := fun x => funext fun k => by fin_cases k; rfl
  rw [e₁, e₁] at hg'
  obtain ⟨-, -, h', r', s', he', -, -, hhs', hho', hcov', hdet', hglue', -, -⟩ := id hg'
  -- the core of the surgery is moved off the core of the surgery on the great circle
  obtain ⟨D, TD, hTD⟩ := Manifold3.SurgeryData.exists_tube he'.isEmbedding hhs'
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho' i x)) hdet' hglue'
  have hrD := Manifold3.SurgeryData.range_eq_complement he'.isInducing
    (fun i => (hhs' i).continuous) hcov' hglue' fun i t => by rw [← TD.core, hTD]
  obtain ⟨Ψ, F, hΨ, hFc, hF0, hF1, hoff⟩ := exists_homotopy_core_mem_complement TD C oL
  choose c hc using fun t => hrD.symm.subset (hoff t)
  replace hc : ∀ t, g' (c t) = Ψ (C 0 t) := hc
  have hinj : ∀ x y : greatCircle.complement, g' x = g' y → x = y := fun x y h => he'.injective h
  have hcc : Continuous c := he'.isInducing.continuous_iff.2
    ((Ψ.continuous.comp (C.contMDiff 0).continuous).congr fun t => (hc t).symm)
  let W : ℝ → Circle := fun t => wDirection (c t)
  obtain ⟨j, hj⟩ := Circle.exists_hasTurns (f := fun τ => W (2 * π * τ))
    ((continuous_wDirection_comp (continuous_subtype_val.comp hcc) fun t =>
      (Manifold3.UnknotSurgery.mem_complement_greatCircle _).1 (c t).2).comp (by fun_prop))
    fun τ => by
      rw [mul_add, mul_one]
      exact congrArg (fun x : greatCircle.complement => wDirection x)
        (hinj _ _ (by rw [hc, hc, C.periodic]))
  have hjq : j ≡ q * a [ZMOD p] := by
    refine modEq_of_hasTurns (π₀ := π₀) (γ := fun t => Ψ (C 0 t)) hp ?_ (fun t v hv => ?_) hj
    · have hγ : Continuous fun t => Ψ (C 0 t) := Ψ.continuous.comp (C.contMDiff 0).continuous
      obtain ⟨b, hb⟩ := exists_hasExponent hπ.isQuotientMap hp (hπ.isCoprime hp)
        hπ.eq_iff_exists_zpow hγ (by simpa using congrArg Ψ (C.periodic 0 0))
      refine hb.congr (HasExponent.modEq_of_homotopy hπ.isQuotientMap hp (hπ.isCoprime hp)
        hπ.eq_iff_exists_zpow (fun x => F (x.1, C 0 x.2)) (hFc.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            ((C.contMDiff 0).continuous.comp continuous_snd)))
        (fun s => by simpa using congrArg (fun x => F (s, x)) (C.periodic 0 0)) ?_ ?_).symm
      · simpa [hF0] using ha
      · simpa [hF1] using hb
    · obtain ⟨y, hy⟩ := surjective_complMap (c t)
      have hyv : sideMap π₀ p n y = π₀ v := by rw [← hg'c, hy, hc, hv]
      refine ⟨?_, by rw [wDirection_pow_eq hp hπ hyv, hy]⟩
      obtain ⟨k, -, hw⟩ := (LensSpace.projection_eq_iff hπ _ _).1 hyv
      rw [hw, LensSpace.wCoord_sphereSwap, (LensSpace.coords_scaledTube p n y).1]
      exact mul_ne_zero (Circle.coe_ne_zero _) (mul_ne_zero
        (Complex.ofReal_ne_zero.2 (inv_ne_zero (rho_pos y).ne')) (Complex.exp_ne_zero _))
  -- the two links
  have hcr : ∀ x, x ∉ g '' (K.complement : Set S3) ↔ ∃ t, C 0 t = x := fun x =>
    Set.ext_iff.1 hcore x
  obtain ⟨Lk, Lk', Tk, Tk', Φ, r₀, s₀, r₁, s₁, ρ, ρ', hdet, -, hρ, hρ', hK, hA, hTk, hTk', hTkT,
      hTkA, h₁, h₂, hJ⟩ :=
    LensSpace.exists_separated_links_of_surgeryMap hg hg' hΨ fun x hx => by
      obtain ⟨t, rfl⟩ := (hcr x).1 hx
      exact ⟨c t, (c t).2, hc t⟩
  have hJmem : ∀ t, Lk' 1 t ∈ greatCircle.complement := fun t =>
    (Link.mem_complement _ _).2 fun k s hs => by
      rw [Subsingleton.elim k 0, ← hA] at hs
      exact absurd (Lk'.injective hs).1 (by decide)
  obtain ⟨ε, θ, hθ, hθC⟩ := Circle.exists_orderIso_flip_of_range_eq (a := fun t => Lk' 1 t)
    (b := fun t => (c t : S3)) (Lk'.contMDiff 1).continuous (continuous_subtype_val.comp hcc)
    (Lk'.periodic 1) (fun t => congrArg Subtype.val (hinj _ _ (by rw [hc, hc, C.periodic])))
    (fun s t hst => (Lk'.injective hst).2)
    (fun s t hst => (C.injective (Ψ.injective
      ((hc s).symm.trans ((congrArg g' hst).trans (hc t))))).2)
    (by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨s, hs⟩ := (hcr (Ψ.symm (g' (Lk' 1 t)))).1
          ((hJ _).2 ⟨t, (Ψ.apply_symm_apply _).symm⟩)
        exact ⟨s, congrArg Subtype.val (hinj (c s) ⟨_, hJmem t⟩ (by rw [hc, hs]; simp))⟩
      · rintro ⟨t, rfl⟩
        obtain ⟨s, hs⟩ := (hJ (C 0 t)).1 ((hcr _).2 ⟨t, rfl⟩)
        exact ⟨s, congrArg Subtype.val (hinj ⟨_, hJmem s⟩ (c t) (hs.trans (hc t).symm))⟩)
  obtain ⟨E, hE, hEj⟩ := hj
  replace hE : ∀ τ, Circle.exp (E τ) = W (2 * π * τ) := hE
  have hlink : Circle.HasTurns (fun τ => wDirection (Lk' 1 (2 * π * τ)))
      (bif ε then -j else j) := by
    convert hasTurns_exp_comp_flip (E := fun x => E (x / (2 * π))) (by fun_prop) (j := j)
      (fun x => by rw [add_div, div_self two_pi_pos.ne', hEj]) ε θ hθ using 2 with τ
    rw [hE, mul_div_cancel₀ _ two_pi_pos.ne']
    exact congrArg wDirection (hθC _)
  have hl := sphereLinkingNumber_eq_of_hasTurns hA hTk' hρ' hTkA hlink
  obtain ⟨η, m, hd, hid⟩ := LensSpace.exists_torsion_identity_linkingNumber (q := n) hp.ne'
    (by simpa using hdet) T hT Lk Lk' Tk Tk' hK hA hTk hTk' hρ hρ' hTkT hTkA Φ
    (fun y a b u hy => by simpa using h₁ y a b u hy)
    (fun y a b u hy => by simpa using h₂ y a b u hy) hΔ
  have hnj : n * j ≡ a [ZMOD p] := (hjq.mul_left n).trans (by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hqn.mul_right a)
  have hl2 : Lk'.sphereLinkingNumber 0 1 ^ 2 = j * j := by
    rw [hl]; cases ε <;> simp [sq]
  refine ⟨(Int.ModEq.dvd_iff ?_).1 hd, ?_⟩
  · rw [hl2, ← mul_assoc, show q * a ^ 2 = a * (q * a) by ring]
    exact (hnj.mul hjq).add_right 1
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ _).2 hjq
  replace hnj := (ZMod.intCast_eq_intCast_iff _ _ _).2 hnj
  cases ε
  · refine ⟨η, m, ?_⟩
    rw [hl, cond_false, hnj, hcast] at hid
    rw [mul_right_comm, hid]
  · refine ⟨η, m + (a + (q * a : ℤ)), ?_⟩
    rw [hl, cond_true, mul_neg, Int.cast_neg, Int.cast_neg, hnj, hcast] at hid
    rw [mul_single_sub_one_of_neg hid, mul_smul_comm, ← mul_assoc, single_mul_single, one_mul,
      add_comm m]

end FurtherProofs.TorsionIdentity

end
