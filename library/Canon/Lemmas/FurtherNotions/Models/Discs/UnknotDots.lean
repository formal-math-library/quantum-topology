/-
The dots on the cables of the round unknot have no common kernel below the top degree.
-/
import Canon.Lemmas.FurtherNotions.Models.Discs.ConcentricKernel
import Canon.Lemmas.FurtherNotions.UnknotHomology

/-!
# The dots on the cables of the round unknot

In a cabling functor of `gl₂` homology a dot on a parallel of the round unknot is half a handle, so
it is the dot on the cylinder over the parallel.  The classes that all these dots kill are the
multiples of one class, and the dots kill those of the top degree.  So they have no common kernel in
the other degrees.

## Main results

* `FurtherNotions.mem_dotKernel_of_parallelDot`: dots on parallels and on cylinders.
* `FurtherNotions.eq_zero_of_dotAt`: the dots of a cabling functor.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Filter Function Metric
open FoamCat.KirbyColour FoamCat.KirbyColour.HandledUnknot
open Lasagna (copyRadius)
open Knot (stereoInv)

noncomputable section

namespace FurtherNotions

attribute [local instance] Lasagna.optionOrder

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

section Kernel

variable {k : Type} [CommRing k] {A : Lasagna.Theory.{0} k 2} {p : ℤ × ℤ}
  {x : A.space Lasagna.roundUnknot p} {m : ℕ}

/-- A class which the dots on all parallels kill is killed by the dots of all cylinders. -/
theorem mem_dotKernel_of_parallelDot (hI : A.IgnoresFraming (concentricCable m))
    {v : ⨁ d, A.space (concentricCable m) d}
    (h : ∀ a, parallelDot unknotTube A a x v = 0) : v ∈ A.dotKernel x (concentricCable m) := by
  refine Lasagna.Theory.mem_dotKernel_iff.2 fun C F hC hF => ?_
  obtain ⟨s, hs0, hs1, hbC, hcC⟩ := hC
  obtain ⟨p, hp, t, ht, e⟩ := hcC.subset (Lasagna.DotSlide.centre_mem hF).1
  obtain ⟨j, hj, θ, rfl⟩ := mem_carrier_concentricCable.1 hp
  let a : Parallel fun _ : Fin 1 => m := ⟨0, ⟨j, hj⟩⟩
  obtain ⟨F₁, I₁, hb₁, hI₁, hF₁, ha₁⟩ := exists_parallelDotting unknotTube a
  have key : A.dotMap F x = A.dotMap F₁ x := by
    refine StatementNotions.dotMap_eq_of_cylinders A hI ⟨hs0, hs1⟩
      (r' := 1 / 2) ⟨by norm_num, by norm_num⟩ hbC
      (fun q _ => by rw [hb₁ q, levelRadius_one_zero]) hcC (carrier_straight hI₁) hF hF₁
      (W := range fun θ : ℝ => stereoInv (unknotTube 0 (θ, (copyRadius j : ℂ))))
      (isPreconnected_range ?_) ?_ ⟨t, hs0.trans_le ht.1, _, ⟨θ, rfl⟩, e⟩ ?_ x
    · exact Knot.contMDiff_stereoInv.continuous.comp ((unknotTube.contMDiff 0).continuous.comp
        (continuous_id.prodMk continuous_const))
    · rintro _ ⟨θ, rfl⟩
      exact mem_carrier_concentricCable.2 ⟨j, hj, θ, rfl⟩
    · obtain ⟨⟨u, θ'⟩, -, e'⟩ := ha₁
      exact ⟨_, levelRadius_pos _ _, _, ⟨θ', rfl⟩, e'.symm⟩
  rw [key, dotMap_eq_parallelDot A hb₁ hI₁ hF₁ ha₁ x, h a]

end Kernel

section Top

open LaurentPolynomial

/-- The top coefficient of `q^t (q + q⁻¹)^m`. -/
theorem coeff_unknot_top (t : ℤ) (m : ℕ) :
    ((T t : LaurentPolynomial ℤ) * (T 1 + T (-1)) ^ m).coeff (t + m) = 1 ∧
      ∀ d > t + m, ((T t : LaurentPolynomial ℤ) * (T 1 + T (-1)) ^ m).coeff d = 0 := by
  induction m generalizing t with
  | zero =>
    refine ⟨by simp, fun d hd => ?_⟩
    rw [pow_zero, mul_one, T_apply, if_neg (by simpa using hd.ne)]
  | succ m ih =>
    have e : (T t : LaurentPolynomial ℤ) * (T 1 + T (-1)) ^ (m + 1) =
        T (t + 1) * (T 1 + T (-1)) ^ m + T (t + -1) * (T 1 + T (-1)) ^ m := by
      rw [pow_succ', ← mul_assoc, mul_add, ← T_add, ← T_add, add_mul]
    have hc : ∀ d, ((T t : LaurentPolynomial ℤ) * (T 1 + T (-1)) ^ (m + 1)).coeff d =
        (T (t + 1) * (T 1 + T (-1)) ^ m : LaurentPolynomial ℤ).coeff d +
          (T (t + -1) * (T 1 + T (-1)) ^ m : LaurentPolynomial ℤ).coeff d := fun d => by
      rw [e]
      rfl
    refine ⟨?_, fun d hd => ?_⟩
    · rw [hc, show t + ((m + 1 : ℕ) : ℤ) = t + 1 + m by push_cast; ring, (ih _).1,
        (ih _).2 _ (by omega), add_zero]
    · push_cast at hd
      rw [hc, (ih _).2 _ (by omega), (ih _).2 _ (by omega), add_zero]

end Top

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}
  {Φ : MultilinearFunctor k 1}

/-- **The dots on the cables of the round unknot** have no common kernel but in the top degree. -/
theorem eq_zero_of_dotAt (hA : A.IsKhRTwo) (hΦ : IsKhovanovCablingFunctor A unknotTube Φ)
    (hr : KirbyColour.HasUnknotRanks Φ) {t : ℤ} {m : ℕ} {d : ℤ} (hd : d ≠ t + m)
    (v : Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) (0, d))
    (h : ∀ a, (Φ.toFunctor.map (dotAt (fun _ => t) (fun _ => m) a) (0, d)).hom v = 0) : v = 0 := by
  obtain ⟨η, -, -, hη⟩ := hΦ.exists_cableIso
  obtain ⟨x, hx, hcap⟩ := exists_isHandleValue hA
  obtain ⟨w, hw⟩ := exists_dotKernel_le_span_concentricCable hA.hasUnlinkValues hx m
  -- a vector that all dots kill goes to a class that all dots kill
  have hker : ∀ {d : ℤ} (v : Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) (0, d)),
      (∀ a, (Φ.toFunctor.map (dotAt (fun _ => t) (fun _ => m) a) (0, d)).hom v = 0) →
      ∃ c : k, c • w = DirectSum.of (fun q => A.space (concentricCable m) q) _
        (η (fun _ => t) (fun _ => m) (0, d) v) := fun {d} v h => by
    refine Submodule.mem_span_singleton.1 <| hw <|
      mem_dotKernel_of_parallelDot (ignoresFraming_unknotCable hA.hasUnlinkValues _ rfl)
        fun a => ?_
    obtain ⟨S, E, hS, hE, himg⟩ := hη (fun _ => t) (fun _ => m) a
    have h1 := himg (0, d) v
    rw [IsShellImage, h a, map_zero, smul_zero, map_zero] at h1
    have h2 := LinearMap.congr_fun (totalMap_eq_of_unknotCable hA.hasUnlinkValues hcap hS hE)
      (DirectSum.of (fun q => A.space (concentricCable m) q) _
        (η (fun _ => t) (fun _ => m) (0, d) v))
    rw [A.totalMap_of, h1, LinearMap.smul_apply] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left two_ne_zero
  -- the top degree
  obtain ⟨u, hu⟩ : ∃ u : Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) (0, t + m), u ≠ 0 := by
    have := hr.finite t m (0, t + m)
    have h1 := hr.finrank_eq t m (0, t + m)
    rw [if_pos rfl, (coeff_unknot_top t m).1] at h1
    exact (Module.finrank_pos_iff_exists_ne_zero (R := k)).1 (by omega)
  obtain ⟨c, hc⟩ := hker u fun a => by
    have e : (fun _ => t) - Pi.single a.1 2 = fun _ : Fin 1 => t - 2 := funext fun i => by
      rw [Subsingleton.elim a.1 i, Pi.sub_apply, Pi.single_eq_same]
    have h1 := hr.finrank_eq (t - 2) m (0, t + m)
    rw [if_pos rfl, (coeff_unknot_top _ m).2 _ (by omega), ← e] at h1
    have := hr.finite (t - 2) m (0, t + m)
    rw [← e] at this
    have := Module.finrank_zero_iff.1 (Nat.cast_injective (R := ℤ) h1)
    exact Subsingleton.elim _ _
  obtain ⟨c', hc'⟩ := hker v h
  have hc0 : c ≠ 0 := fun e => hu <| by
    rw [e, zero_smul] at hc
    exact (η _ _ _).map_eq_zero_iff.1 (DirectSum.of_injective
      (β := fun q => A.space (concentricCable m) q) _ (hc.symm.trans (map_zero _).symm))
  have hne : shiftedDegree (fun _ : Fin 1 => t) (0, t + m) ≠
      shiftedDegree (fun _ : Fin 1 => t) (0, d) := fun e => by
    have h2 := congrArg Prod.snd e
    simp only at h2
    omega
  refine (η _ _ _).map_eq_zero_iff.1 ?_
  rw [← DirectSum.of_eq_same (β := fun q => A.space (concentricCable m) q)
    (shiftedDegree (fun _ : Fin 1 => t) (0, d)) (η (fun _ => t) (fun _ => m) (0, d) v), ← hc',
    ← mul_inv_cancel_right₀ hc0 c', mul_assoc, mul_comm c, ← mul_assoc, mul_smul, hc,
    DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]

end FurtherNotions

end
