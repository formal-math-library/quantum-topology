/-
Sums over the weights of an alcove in the root lattice as sums over residues.
-/
import Canon.Lemmas.RootSystem.WeylProductSquares

/-!
# Folding the root lattice onto the alcove

For a simply laced simple Lie algebra the residues modulo `p` of the root lattice, moved by `ρ`, are
the images under the Weyl group of the weights of the alcove at `p` that lie in the root lattice,
and of the points on the walls.

## Main results

* `FurtherNotions.LensSeries.card_mul_sum_alcove_root`
-/

noncomputable section

open QuantumGroup QuantumGroup.CartanDatum

namespace FurtherNotions.LensSeries

variable {I : Type*} [Fintype I] {C : CartanDatum I} {p : ℕ}

/-- The Weyl group keeps the weights that differ from `ρ` by an element of the root lattice. -/
theorem exists_toWeight_add_rho_eq [DecidableEq I] (hC : C.IsFiniteType)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (β : I → ℤ) :
    ∃ γ, C.toWeight γ + C.rho = w (C.toWeight β + C.rho) := by
  obtain ⟨γ, hγ⟩ := C.exists_toWeight_eq_apply hw β
  obtain ⟨ν, -, hν⟩ := hC.weylLowers C.rho (fun i => zero_le_one) _ hw
  refine ⟨γ - ν, ?_⟩
  rw [toWeight_sub, hγ, map_add, hν]
  abel

/-- **The fold.** A function on the root lattice that is periodic modulo `p`, invariant under the
Weyl group acting around `-ρ`, and zero on the walls has over the residues the order of the Weyl
group times its sum over the alcove. -/
theorem card_mul_sum_alcove_root [DecidableEq I] [NeZero p] (hC : C.IsSimple)
    (hd : ∀ i, C.d i = 1) (h0 : (0 : I → ℤ) ∈ C.alcove p) {A : Finset (I → ℤ)}
    (hA : ∀ β, β ∈ A ↔ C.toWeight β ∈ C.alcove p) (F : (I → ℤ) → ℂ)
    (hF : ∀ β γ, (∀ i, (p : ℤ) ∣ β i - γ i) → F β = F γ)
    (hFW : ∀ w ∈ C.weylGroup, ∀ β γ,
      C.toWeight γ + C.rho = w (C.toWeight β + C.rho) → F γ = F β)
    (hF0 : ∀ β, F β ≠ 0 → C.IsRegularAt p (C.toWeight β)) :
    (Nat.card C.weylGroup : ℂ) * ∑ β ∈ A, F β =
      ∑ b : I → ZMod p, F fun i => ((b i).val : ℤ) := by
  classical
  have hfin := hC.1
  have := hfin.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  have hdvd : ∀ i, C.d i ∣ p := fun i => by rw [hd i]; exact one_dvd p
  choose g hg using fun x : C.weylGroup × (I → ℤ) => exists_toWeight_add_rho_eq hfin x.1.2 x.2
  have hval : ∀ β : I → ℤ, F (fun i => (((β i : ℤ) : ZMod p).val : ℤ)) = F β := fun β =>
    hF _ _ fun i => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, sub_self]
  have hshift : ∀ {β γ : I → ℤ}, (∀ i, ((β i : ℤ) : ZMod p) = (γ i : ZMod p)) →
      C.toWeight γ - C.toWeight β ∈ C.linkageShifts p := fun {β γ} h =>
    (mem_linkageShifts_iff hdvd).2 ⟨γ - β, fun i => by
      rw [hd i, Nat.cast_one, mul_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Pi.sub_apply,
        Int.cast_sub, h i, sub_self], (toWeight_sub ..).symm⟩
  calc (Nat.card C.weylGroup : ℂ) * ∑ β ∈ A, F β
      = ∑ x ∈ (Finset.univ : Finset C.weylGroup) ×ˢ A, F (g x) := by
        rw [Finset.sum_product, Finset.sum_congr rfl fun w _ =>
          Finset.sum_congr rfl fun β _ => hFW _ w.2 β _ (hg (w, β)), Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = _ := by
        refine Finset.sum_bij_ne_zero (fun x _ _ i => ((g x i : ℤ) : ZMod p))
          (fun _ _ _ => Finset.mem_univ _) ?_ ?_ fun x _ _ => (hval _).symm
        · intro x hx _ y hy _ h
          have h1 := hshift fun i => congrFun h i
          rw [← add_sub_add_right_eq_sub _ _ C.rho, hg, hg] at h1
          obtain ⟨h2, h3⟩ := hC.eq_of_apply_sub_apply_mem_linkageShifts hdvd
            ((hA _).1 (Finset.mem_product.1 hx).2) ((hA _).1 (Finset.mem_product.1 hy).2)
            x.1.2 y.1.2 h1
          exact Prod.ext (Subtype.ext h2) (hfin.toWeight_injective h3)
        · intro b _ hb
          set β : I → ℤ := fun i => ((b i).val : ℤ) with hβ
          obtain ⟨z, hz, w, hw, c, hc, hwc⟩ :=
            IsSimple.exists_mem_alcove_isLinkedAt C hC h0 (hF0 β hb)
          obtain ⟨γ₀, hγ₀⟩ := exists_toWeight_add_rho_eq hfin hw β
          have hzγ : z = C.toWeight (γ₀ + c) := by
            rw [toWeight_add, ← add_left_inj C.rho, hwc, ← hγ₀]
            abel
          obtain ⟨c', hc', hcc'⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw) hc
          have he : C.toWeight (g (⟨w⁻¹, inv_mem hw⟩, γ₀ + c)) = C.toWeight (β + c') := by
            rw [← add_left_inj C.rho, hg, ← hzγ, hwc, map_add, hcc', toWeight_add]
            have : w⁻¹ (w (C.toWeight β + C.rho)) = C.toWeight β + C.rho :=
              w.symm_apply_apply _
            rw [this]
            abel
          have hgb : ∀ i, ((g (⟨w⁻¹, inv_mem hw⟩, γ₀ + c) i : ℤ) : ZMod p) = b i := fun i => by
            have h1 := hc' i
            rw [hd i, Nat.cast_one, mul_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
            rw [hfin.toWeight_injective he, Pi.add_apply, Int.cast_add, h1, add_zero, hβ]
            simp
          refine ⟨(⟨w⁻¹, inv_mem hw⟩, γ₀ + c), Finset.mem_product.2
            ⟨Finset.mem_univ _, (hA _).2 (hzγ ▸ hz)⟩, ?_, funext hgb⟩
          rw [← hval, show (fun i => (((g (⟨w⁻¹, inv_mem hw⟩, γ₀ + c) i : ℤ) : ZMod p).val : ℤ)) = β
            from funext fun i => by rw [hgb i]]
          exact hb

end FurtherNotions.LensSeries

end
