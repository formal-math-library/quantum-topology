/-
The Casimir element of the specialised form of quantum sl₂ and the l-centre.
-/
import Canon.Lemmas.FurtherTheory.DeConciniKacLCenter
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# The Casimir element of `U_ζ(𝔰𝔩₂)` is central and is not in `Z₀`

`Ω = F E + (ζ K + ζ⁻¹ K⁻¹) / (ζ - ζ⁻¹)²`.

## Main results

* `FurtherTheory.DeConciniKacLCenter.casimir_mem_center`: `Ω` is central for `ζ ≠ ζ⁻¹`.
* `FurtherTheory.DeConciniKacLCenter.casimir_notMem`: at a primitive root of odd order `l > 1`
  it is not in the `l`-centre of the longest word.
-/

noncomputable section

open Finsupp QuantumGroup QuantumGroup.Uq

namespace FurtherTheory.DeConciniKacLCenter

variable {k : Type*} [Field k] {ζ : kˣ}

/-- The Casimir element of `U_ζ(𝔰𝔩₂)`. -/
def casimir (ζ : kˣ) : deConciniKacSpecialization k (CartanDatum.typeA 1) ζ :=
  deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 *
      deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 +
    (((ζ : k) - (ζ : k)⁻¹) ^ 2)⁻¹ •
      ((ζ : k) • deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (single 0 1) +
        (ζ : k)⁻¹ • deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (single 0 (-1)))

/-- The Casimir element is central. -/
theorem casimir_mem_center (h : (ζ : k) - (ζ : k)⁻¹ ≠ 0) :
    casimir ζ ∈ Subalgebra.center k (deConciniKacSpecialization k (CartanDatum.typeA 1) ζ) := by
  have hd : (CartanDatum.typeA 1).d (0 : Fin 1) = 1 := rfl
  have hp : ∀ n : ℤ,
      (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 (single 0 n) = 2 * n := by
    intro n
    simp [RootDatum.rootLattice, LatticeDatum.pairing_mk,
      show (CartanDatum.typeA 1).cartan (0 : Fin 1) 0 = 2 by decide, hd, mul_comm]
  set K' := deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ with hK'
  set e := deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 with he
  set f := deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 with hf
  obtain ⟨-, hadd⟩ := deConciniKacSpecialization.K_relations k (CartanDatum.typeA 1) ζ
  have hKE : ∀ μ, K' μ * e = ((ζ ^ (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 μ :
      kˣ) : k) • (e * K' μ) := fun μ => deConciniKacSpecialization.K_mul_E k _ ζ μ 0
  have hKF : ∀ μ, K' μ * f = ((ζ ^ (-(RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 μ) :
      kˣ) : k) • (f * K' μ) := fun μ => deConciniKacSpecialization.K_mul_F k _ ζ μ 0
  have hroot : (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0 = single 0 1 := rfl
  have hEF : e * f - f * e = ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (K' (single 0 1) - K' (single 0 (-1))) := by
    have := deConciniKacSpecialization.E_mul_F_sub k (CartanDatum.typeA 1) ζ 0
    rw [hroot, ← single_neg, hd, pow_one, Units.val_inv_eq_inv_val, ← hK'] at this
    rw [this, inv_smul_smul₀ h]
  have hz : (ζ : k) ≠ 0 := ζ.ne_zero
  have hcomm : ∀ x ∈ ({e, f} : Set _) ∪ Set.range K', casimir ζ * x = x * casimir ζ := by
    rintro x ((rfl | rfl) | ⟨μ, rfl⟩)
    · rw [← sub_eq_zero]
      have h1 := hKE (single 0 1)
      have h2 := hKE (single 0 (-1))
      simp only [hp] at h1 h2
      calc casimir ζ * e - e * casimir ζ
          = -((e * f - f * e) * e) + (((ζ : k) - (ζ : k)⁻¹) ^ 2)⁻¹ •
              ((ζ : k) • (K' (single 0 1) * e - e * K' (single 0 1)) +
                (ζ : k)⁻¹ • (K' (single 0 (-1)) * e - e * K' (single 0 (-1)))) := by
            simp only [casimir, ← he, ← hf, ← hK', add_mul, mul_add, sub_mul, smul_sub,
              smul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
            abel
        _ = 0 := by
            rw [hEF, smul_mul_assoc, sub_mul, h1, h2]
            simp only [smul_sub, smul_add, smul_smul, neg_sub]
            match_scalars <;> (simp [zpow_neg, zpow_ofNat]; field_simp; ring)
    · rw [← sub_eq_zero]
      have h1 := hKF (single 0 1)
      have h2 := hKF (single 0 (-1))
      simp only [hp] at h1 h2
      calc casimir ζ * f - f * casimir ζ
          = f * (e * f - f * e) + (((ζ : k) - (ζ : k)⁻¹) ^ 2)⁻¹ •
              ((ζ : k) • (K' (single 0 1) * f - f * K' (single 0 1)) +
                (ζ : k)⁻¹ • (K' (single 0 (-1)) * f - f * K' (single 0 (-1)))) := by
            simp only [casimir, ← he, ← hf, ← hK', add_mul, mul_add, mul_sub, smul_sub,
              smul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
            abel
        _ = 0 := by
            rw [hEF, mul_smul_comm, mul_sub, h1, h2]
            simp only [smul_sub, smul_add, smul_smul]
            match_scalars <;> (simp [zpow_neg, zpow_ofNat]; field_simp; ring)
    · have hfe : f * e * K' μ = K' μ * (f * e) := by
        rw [← mul_assoc (K' μ), hKF μ, smul_mul_assoc, mul_assoc f (K' μ), hKE μ, mul_smul_comm,
          smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_smul, mul_assoc]
      have hKK : ∀ ν, K' ν * K' μ = K' μ * K' ν := fun ν => by
        rw [hK', hadd, hadd, add_comm]
      simp only [casimir, ← he, ← hf, ← hK', add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        hfe, hKK]
  refine Subalgebra.mem_center_iff.mpr fun u => ?_
  suffices hu : u ∈ Subalgebra.centralizer k {casimir ζ} from
    ((Subalgebra.mem_centralizer_iff k).mp hu _ rfl).symm
  have htop := (deConciniKacSpecialization.adjoin_eq_top k (CartanDatum.typeA 1) ζ).symm ▸
    (Algebra.mem_top : u ∈ ⊤)
  refine Algebra.adjoin_le ?_ htop
  rintro x hx
  rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
  rintro _ rfl
  refine hcomm x ?_
  rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
  · exact Or.inl (Or.inl (by rw [he, Subsingleton.elim i 0]))
  · exact Or.inl (Or.inr (by rw [hf, Subsingleton.elim i 0]; rfl))
  · exact Or.inr ⟨μ, rfl⟩

/-- At a primitive root of odd order `l > 1` the Casimir element is not in `Z₀`. -/
theorem casimir_notMem {l : ℕ} (hl : 1 < l) (hodd : Odd l) (hζ : IsPrimitiveRoot (ζ : k) l) :
    casimir ζ ∉ deConciniKacSpecialization.lCenter k (CartanDatum.typeA 1) ζ [0] l := by
  have hC := CartanDatum.isFiniteType_typeA 1
  have hd : ∀ i, l.Coprime ((CartanDatum.typeA 1).d i) := fun _ => Nat.coprime_one_right l
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have hw := CartanDatum.isLongestWord_typeA_one
  have : NeZero l := ⟨by omega⟩
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hgood hw
  have hlat := isCentralLattice_specMonomial hC hl hodd hd hζ hgood hw b hb
  intro h
  rw [lCenter_eq_range_latticeHom hC hgood hw b hb hlat, ← Subalgebra.mem_toSubmodule,
    hlat.range_latticeHom] at h
  have hK : ∀ μ, deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ μ = b (0, μ, 0) :=
    fun μ => by rw [hb, specMonomial_torus hC hgood hw]
  let r : Fin [(0 : Fin 1)].length := ⟨0, by simp⟩
  have hfe : deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 *
      deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 =
      b (Pi.single r 1, 0, Pi.single r 1) := by
    have hp : ∀ s, deConciniKacSpecialization.posRootVector k (CartanDatum.typeA 1) ζ [0] s =
        deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 := by
      rintro ⟨_ | n, hs⟩
      · simp [deConciniKacSpecialization.posRootVector, rootVectorE]
      · simp at hs
    rw [hb, specMonomial_eq_mul hC hgood hw,
      (deConciniKacSpecialization.K_relations k (CartanDatum.typeA 1) ζ).1, mul_one,
      OrderedMonomial.prod_ofFn_eq_of_ne _ r fun s hs => by rw [Pi.single_eq_of_ne hs, pow_zero],
      Pi.single_eq_same, hp, pow_one, chevalleySpec_E]
  have hsupp : Submodule.span k (Set.range fun t => b (l • t)) ≤
      LinearMap.ker
        ((Finsupp.lapply (Pi.single r 1, 0, Pi.single r 1)).comp b.repr.toLinearMap) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.repr_self, Finsupp.lapply_apply]
    refine Finsupp.single_eq_of_ne fun e => ?_
    have := congrArg (fun x => x.1 r) e
    simp at this
    exact absurd (Nat.dvd_one.mp ⟨t.1 r, this⟩) (by omega)
  have h0 := hsupp h
  simp [casimir, hfe, hK] at h0

end FurtherTheory.DeConciniKacLCenter

end
