/-
Slices of automorphisms of bordisms over orbifolds which generate the groups at some ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.HiddenGroup
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerLines
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts

/-!
# Generators of the groups at the ends

The automorphisms of a bordism have slices at the ends.  They give all automorphisms in the groups
at some ends if they give generators of each group, up to gauge transformations.

## Main result

* `FurtherProofs.Orbifold.Bordism.exists_symmetry_of_le`
-/

open scoped Quaternion
open Set

namespace FurtherProofs.Orbifold

variable {ι κ η : Type} [Finite η] {N : ι → FloerSlice} {N' : κ → FloerSlice} {K : η → FloerSlice}
  {L : Bordism N (Sum.elim N' K)} {SL : ∀ i, (N i).Symmetry}
  {SL' : ∀ e, (Sum.elim N' K e).Symmetry}

/-- **The slices of automorphisms of a bordism** are all automorphisms in the groups at some ends,
up to gauge transformations, if they contain generators of each group. -/
theorem Bordism.exists_symmetry_of_le {A : ∀ e, Set ((K e).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hA : ∀ e, (SL' (.inr e)).group ≤
      (K e).bundle.innerAutomorphisms ⊔ Subgroup.closure (A e))
    (hL : ∀ e, ∀ a ∈ A e, ∃ U ∈ L.symmetries SL SL', ∃ t > 0,
      (fun x : (K e).Space => U (L.outgoing (.inr e) (t, x))) * a⁻¹ ∈
        (K e).bundle.innerAutomorphisms ∧ ∀ e' ≠ e,
          (fun x : (K e').Space => U (L.outgoing (.inr e') (t, x))) ∈
            (K e').bundle.innerAutomorphisms)
    {w : ∀ e, (K e).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hw : ∀ e, w e ∈ (SL' (.inr e)).group) :
    ∃ U ∈ L.symmetries SL SL', ∀ e, ∃ q, ∀ t > q,
      (fun x : (K e).Space => U (L.outgoing (.inr e) (t, x))) * (w e)⁻¹ ∈
        (K e).bundle.innerAutomorphisms := by
  classical
  let σ (U : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (e : η) (t : ℝ) : (K e).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    fun x => U (L.outgoing (.inr e) (t, x))
  have h1 {U : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ L.symmetries SL SL') (e : η) {s t : ℝ}
      (hs : 0 < s) (ht : 0 < t) : σ U e s * (σ U e t)⁻¹ ∈ (K e).bundle.innerAutomorphisms := by
    refine QuaternionBundle.slice_mul_inv_mem_innerAutomorphisms (L.agreesAlong_outgoing (.inr e))
      hU.1 isOpen_Ioi ordConnected_Ioi ?_ hs ht
    rw [L.source_outgoing]
    exact fun p hp => hp.1
  have h2 {U : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ L.symmetries SL SL') (e : η) :
      σ U e 1 ∈ (K e).bundle.automorphisms :=
    QuaternionBundle.slice_mem_automorphisms (L.agreesAlong_outgoing (.inr e)).isCovered
      (fun x => by rw [L.source_outgoing]; exact zero_lt_one' ℝ) hU.1
  let P : Subgroup (∀ e, (K e).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
    { carrier := {w | ∃ U ∈ L.symmetries SL SL', ∀ e,
        σ U e 1 * (w e)⁻¹ ∈ (K e).bundle.innerAutomorphisms}
      one_mem' := ⟨1, one_mem _, fun e => by
        convert one_mem (K e).bundle.innerAutomorphisms using 1
        exact mul_inv_cancel (1 : (K e).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])⟩
      mul_mem' := by
        rintro w w' ⟨U, hU, h⟩ ⟨U', hU', h'⟩
        refine ⟨U * U', mul_mem hU hU', fun e => ?_⟩
        convert mul_mem (QuaternionBundle.conj_mem_innerAutomorphisms (h2 hU e) (h' e)) (h e)
          using 1
        show σ U e 1 * σ U' e 1 * (w e * w' e)⁻¹ = _
        group
      inv_mem' := by
        rintro w ⟨U, hU, h⟩
        refine ⟨U⁻¹, inv_mem hU, fun e => ?_⟩
        convert QuaternionBundle.conj_mem_innerAutomorphisms (inv_mem (h2 hU e)) (inv_mem (h e))
          using 1
        show (σ U e 1)⁻¹ * (w e)⁻¹⁻¹ = _
        group }
  have h3 : w ∈ P := Subgroup.pi_mem_of_mulSingle_mem w fun e => by
    refine (hA e).trans (sup_le (c := P.comap (MonoidHom.mulSingle (fun e => (K e).Space → _) e))
      (fun a ha => ?_) ((Subgroup.closure_le _).2 fun a ha => ?_)) (hw e)
    · refine ⟨1, one_mem _, fun e' => ?_⟩
      obtain rfl | he := eq_or_ne e' e
      · convert inv_mem ha using 1
        rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
        exact one_mul _
      · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne he, inv_one, mul_one]
        exact one_mem _
    · obtain ⟨U, hU, t, ht, h3, h4⟩ := hL e a ha
      refine ⟨U, hU, fun e' => ?_⟩
      obtain rfl | he := eq_or_ne e' e
      · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
        convert mul_mem (h1 hU e' one_pos ht) h3 using 1
        show _ = σ U e' 1 * (σ U e' t)⁻¹ * (σ U e' t * a⁻¹)
        group
      · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne he, inv_one, mul_one]
        convert mul_mem (h1 hU e' one_pos ht) (h4 e' he) using 1
        exact (inv_mul_cancel_right _ _).symm
  obtain ⟨U, hU, h4⟩ := h3
  refine ⟨U, hU, fun e => ⟨0, fun t ht => ?_⟩⟩
  convert mul_mem (h1 hU e ht one_pos) (h4 e) using 1
  show σ U e t * _ = _
  group

end FurtherProofs.Orbifold
