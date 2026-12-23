/-
The classes of links over the plane as multiples of the empty link, without negative powers of `z`.
-/
import Canon.Lemmas.Homfly.PlaneValue.Span

/-!
# Links over the plane as multiples of the empty link

The class of a framed link over the plane is a multiple of the class of the empty link.  The
coefficient lies in every ring that contains the parameters and the value `δ` of a circle, so the
variable `z` is inverted in `δ = (v⁻¹ - v) / z` only.

## Main result

* `SkeinCount.exists_mem_mk_eq_smul_empty`.
-/

noncomputable section

namespace SkeinCount

open Set Function Homfly Homfly.AnnulusLoop
open Braid (BraidGroup)

variable {R : Type*} [CommRing R] {x v : Rˣ} {z δ : R} {S : Subring R}

/-- Powers of `x v⁻¹` lie in a ring with the parameters and their inverses. -/
theorem zpow_mem_of_params (hx : (x : R) ∈ S) (hx' : ((x⁻¹ : Rˣ) : R) ∈ S) (hv : (v : R) ∈ S)
    (hv' : ((v⁻¹ : Rˣ) : R) ∈ S) (e : ℤ) : (((x * v⁻¹) ^ e : Rˣ) : R) ∈ S := by
  obtain ⟨n, rfl | rfl⟩ := e.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mul]
    exact pow_mem (mul_mem hx hv') n
  · rw [zpow_neg, zpow_natCast, ← inv_pow, mul_inv, inv_inv, Units.val_pow_eq_pow_val,
      Units.val_mul]
    exact pow_mem (mul_mem hx' hv) n

/-- A positive cycle beside a braid multiplies the class by an element of the ring. -/
theorem exists_mem_proj_braidClass_block (hx : (x : R) ∈ S) (hx' : ((x⁻¹ : Rˣ) : R) ∈ S)
    (hv : (v : R) ∈ S) (hv' : ((v⁻¹ : Rˣ) : R) ∈ S) (hδS : δ ∈ S) (hz : IsUnit z)
    (hδ : z * δ = ((v⁻¹ : Rˣ) : R) - v) {p m : ℕ} (hp : p ≤ m) (h : p ≤ m + 1)
    (β : BraidGroup p) :
    ∃ c ∈ S, ClosedSkein.proj univ x v z (Finsupp.single (braidClass mem_interior_univ
        (SkeinAlgebra.castBraid h β * SkeinAlgebra.cycleBraid m p)) 1) =
      c • ClosedSkein.proj univ x v z (Finsupp.single (braidClass mem_interior_univ β) 1) := by
  induction m, hp using Nat.le_induction with
  | base =>
    refine ⟨δ, hδS, ?_⟩
    have e : SkeinAlgebra.cycleBraid p p = 1 := by
      rw [SkeinAlgebra.cycleBraid, List.drop_of_length_le (by simp), List.map_nil, List.prod_nil]
    obtain ⟨u, rfl⟩ := hz
    refine (smul_left_cancel_iff u).1 ?_
    rw [Units.smul_def, Units.smul_def, smul_smul, hδ, e, mul_one, castBraid_succ]
    exact smul_proj_braidClass_inclSucc x v _ β
  | succ m hpm ih =>
    obtain ⟨c, hcS, hc⟩ := ih (hpm.trans (Nat.le_succ m))
    obtain ⟨e, he⟩ := exists_proj_braidClass_stabilised x v z
      (SkeinAlgebra.castBraid (hpm.trans (Nat.le_succ m)) β * SkeinAlgebra.cycleBraid m p)
      (Fin.last m : Fin (m + 2 - 1)) rfl true
    refine ⟨(((x * v⁻¹) ^ e : Rˣ) : R) * c, mul_mem (zpow_mem_of_params hx hx' hv hv' e) hcS, ?_⟩
    rw [cycleBraid_succ hpm, inclSucc_castBraid (hpm.trans (Nat.le_succ m)) h, ← mul_assoc,
      ← map_mul, mul_smul, ← hc]
    simpa using he

/-- **The class of a link over the plane** is a multiple of that of the empty link, with a
coefficient in every ring that contains the parameters and the value of the circle. -/
theorem exists_mem_mk_eq_smul_empty (hx : (x : R) ∈ S) (hx' : ((x⁻¹ : Rˣ) : R) ∈ S)
    (hv : (v : R) ∈ S) (hv' : ((v⁻¹ : Rˣ) : R) ∈ S) (hzS : z ∈ S) (hδS : δ ∈ S) (hz : IsUnit z)
    (hδ : z * δ = ((v⁻¹ : Rˣ) : R) - v) (L : ClosedLink (univ : Set ℂ)) :
    ∃ c ∈ S, ClosedSkein.mk x v z L = c • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
  let xS : Sˣ := ⟨⟨x, hx⟩, ⟨↑x⁻¹, hx'⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩
  let vS : Sˣ := ⟨⟨v, hv⟩, ⟨↑v⁻¹, hv'⟩, Subtype.ext v.mul_inv, Subtype.ext v.inv_mul⟩
  let zS : S := ⟨z, hzS⟩
  have hp : ParamMap S.subtype xS vS zS x v z := ⟨rfl, rfl, rfl⟩
  let m : ClosedSkein univ xS vS zS →ₗ[S] ClosedSkein univ x v z :=
    { toFun := ClosedSkein.map hp
      map_add' := map_add _
      map_smul' := fun r a => LinearMap.map_smulₛₗ _ r a }
  let P := (MultilinearMap.ofSubsingleton S _ _ (0 : Fin 1)).symm
    (ClosedSkein.pushMap isEmbeddingFamily_id_univ xS vS zS)
  obtain ⟨τ, hτ, hcomm⟩ : ∃ τ : ∀ k, SkeinAlgebra S (↑xS⁻¹ : S) zS k →ₗ[S] ClosedSkein univ x v z,
      (∀ k (g : BraidGroup k), τ k (SkeinAlgebra.ofBraid _ _ g) =
        ClosedSkein.proj univ x v z (Finsupp.single (braidClass mem_interior_univ g) 1)) ∧
      ∀ k a b, τ k (a * b) = τ k (b * a) := by
    refine ⟨fun k => m ∘ₗ P ∘ₗ Annulus.closure xS vS zS k, fun k g => ?_, fun k a b =>
      congrArg (fun y => m (P y)) (Annulus.closure_mul_comm xS vS zS a b)⟩
    show m (P (Annulus.closure xS vS zS k _)) = _
    rw [Annulus.closure_ofBraid, show P (Annulus.braidClosure xS vS zS g) = _ from
      pushMap_eq_proj_of_id mem_interior_univ xS vS zS isEmbeddingFamily_id_univ g]
    show ClosedSkein.map hp _ = _
    rw [ClosedSkein.map_proj, Finsupp.mapRange_single, map_one]
  set W := Submodule.span S {ClosedSkein.mk x v z (ClosedLink.empty (univ : Set ℂ))}
  have key : ∀ n (β : BraidGroup n), ClosedSkein.proj univ x v z
      (Finsupp.single (braidClass mem_interior_univ β) 1) ∈ W := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro β
      cases n with
      | zero => exact proj_braidClass_zero x v z β ▸ Submodule.mem_span_singleton_self _
      | succ k =>
        obtain ⟨u, hu⟩ := SkeinAlgebra.ofHecke_surjective xS zS (k + 1)
          (SkeinAlgebra.ofBraid _ _ β)
        rw [← hτ, ← hu]
        refine HeckeAlgebraB.Induced.traceMap_mem_of_cw
          ((τ (k + 1)).comp (SkeinAlgebra.ofHecke xS zS (k + 1)).toLinearMap)
          (fun u w => ?_) W (fun p hp' y => ?_) u
        · rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            AlgHom.toLinearMap_apply, map_mul (SkeinAlgebra.ofHecke _ _ _),
            map_mul (SkeinAlgebra.ofHecke _ _ _), hcomm]
        · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, SkeinAlgebra.ofHecke_incl,
            SkeinAlgebra.ofHecke_cw]
          refine mem_of_forall_braid xS zS (τ (k + 1)) (hp'.trans (Nat.le_succ k)) _ (fun g => ?_) _
          rw [hτ]
          obtain ⟨c, hcS, hc⟩ := exists_mem_proj_braidClass_block (S := S) hx hx' hv hv' hδS hz hδ
            hp' _ g
          rw [hc]
          exact W.smul_mem ⟨c, hcS⟩ (ih p (by omega) g)
  obtain ⟨m', K, hK⟩ := exists_ofFramedLink_eq L
  obtain ⟨κ, hκ, hbr⟩ := K.toLink.exists_isotopic_braided
  obtain ⟨n, β, w, L₀, -, ⟨f, hf⟩, hiso⟩ := Braid.IsBraided.exists_isClosure hbr
  obtain ⟨e, he⟩ := exists_proj_ofFramedLink_eq x v z hf (K := K) (hκ.trans hiso.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (key n (BraidGroup.mk n (FreeGroup.mk w)))
  refine ⟨(((x * v⁻¹) ^ e : Rˣ) : R) * c, mul_mem (zpow_mem_of_params hx hx' hv hv' e) c.2, ?_⟩
  rw [mul_smul, show (c : R) • ClosedSkein.mk x v z (ClosedLink.empty univ) = _ from hc, ← he, ← hK]
  rfl

end SkeinCount
