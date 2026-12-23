/-
The linking of a skew primitive family.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.CartanTypeDatum
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Generation.Transport
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Basic
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.SerreElement

/-!
# The linking of a family

The Serre elements inside the components and a scalar for each pair of indices with inverse
characters form a linking.  A skew primitive family in a finite-dimensional bialgebra realises one
of them at every level above the components.

## Main definitions

* `CartanTypeDatum.serreRelations`: the Serre elements inside the components.
* `CartanTypeDatum.linking`: the linking of given scalars.

## Main statements

* `CartanTypeDatum.exists_isRealisation`: a family realises a linking.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

namespace CartanTypeDatum

variable {q : ι → ι → k} (T : CartanTypeDatum q)

/-- The Serre elements inside the components. -/
def serreRelations : Set (FreeAlgebra k ι) :=
  {u | ∃ i j, i ≠ j ∧ component T.C i = component T.C j ∧
    u = adString q i j (T.C.serreExp i j)}

/-- The exponent of a Serre element and its equation. -/
theorem serre_equation {i j : ι} (hij : i ≠ j) :
    T.C.serreExp i j = (-T.C.cartan i j).toNat + 1 ∧
      q i i ^ (-T.C.cartan i j).toNat * (q i j * q j i) = 1 := by
  refine ⟨?_, T.isCartan.pow_mul_edge T.large hij⟩
  have := T.C.cartan_nonpos i j hij
  rw [QuantumGroup.CartanDatum.serreExp]
  omega

variable {Γ : Type*} [CommGroup Γ] {D : Datum k Γ ι}

/-- The linking with given scalars. -/
def linking (T : CartanTypeDatum D.braiding) (lam : ι → ι → k)
    (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1) : Linking D where
  comp := component T.C
  lam := lam
  rel := T.serreRelations
  edge _ _ h := T.edge_of_component_ne h
  linked := hlam
  rel_comp := by
    rintro u ⟨i, j, -, hc, rfl⟩
    exact ⟨component T.C j, by simp [scaleHom_adString, hc]⟩
  rel_scale := by
    rintro u ⟨i, j, -, -, rfl⟩ c
    exact ⟨_, scaleHom_adString _ i c j _⟩
  rel_zero := by
    rintro u ⟨i, j, -, -, rfl⟩
    simp [scaleHom_adString]
  rel_leftD := by
    rintro u ⟨i, j, hij, -, rfl⟩ l
    obtain ⟨e, h⟩ := T.serre_equation hij
    rw [e, leftD_adString_succ_eq_zero D.braiding hij h]
  rel_rightD := by
    rintro u ⟨i, j, hij, -, rfl⟩ l
    obtain ⟨e, h⟩ := T.serre_equation hij
    rw [e, rightD_adString_succ_eq_zero D.braiding hij h]

variable {A : Type*} [Ring A] [Bialgebra k A] {F : SkewFamily k A Γ ι} [IsAlgClosed k] [CharZero k]
  [Finite Γ] [FiniteDimensional k A] (hΓ : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ)

include hΓ in
/-- **Serre relations inside the components.** -/
theorem lift_eq_zero_of_mem_serreRelations (T : CartanTypeDatum F.braiding)
    {u : FreeAlgebra k ι} (hu : u ∈ T.serreRelations) : lift k F.x u = 0 := by
  obtain ⟨i, j, hij, hc, rfl⟩ := hu
  change F.string i j _ = 0
  obtain ⟨hserre, c, -, h⟩ := F.exists_string_eq_smul hΓ T hij
  rcases (T.C.cartan_nonpos i j hij).eq_or_lt with h0 | h0
  · rw [(T.serre_equation hij).1, h fun e => chi_mul_chi_ne_one T hc h0 (MonoidHom.ext fun a => by
      simpa [h0] using DFunLike.congr_fun e a)]
  · rw [(T.serre_equation hij).1, show (-T.C.cartan i j).toNat + 1 = (1 - T.C.cartan i j).toNat by
      omega]
    exact hserre h0

include hΓ in
/-- The scalars of the linking relations of a family. -/
theorem exists_linkingScalars (T : CartanTypeDatum F.braiding) :
    ∃ lam : ι → ι → k, (∀ a b, lam a b ≠ 0 → F.χ a * F.χ b = 1) ∧
      ∀ i j, component T.C i < component T.C j →
        F.x i * F.x j - F.braiding i j • (F.x j * F.x i) =
          lam i j • (1 - F.group (F.g i * F.g j)) := by
  classical
  have key : ∀ i j, component T.C i < component T.C j → ∃ c : k,
      (c ≠ 0 → F.χ i * F.χ j = 1) ∧
        F.x i * F.x j - F.braiding i j • (F.x j * F.x i) =
          c • (1 - F.group (F.g i * F.g j)) := by
    intro i j hlt
    have hij : i ≠ j := fun e => hlt.ne (congrArg _ e)
    have h0 := cartan_eq_zero_of_component_ne hlt.ne
    obtain ⟨-, c, hc, hzero⟩ := F.exists_string_eq_smul hΓ T hij
    simp only [h0, neg_zero, Int.toNat_zero, zero_add, pow_one, SkewFamily.string_succ,
      SkewFamily.string_zero, pow_zero, one_mul] at hc hzero
    by_cases hχ : F.χ i * F.χ j = 1
    · exact ⟨c, fun _ => hχ, hc⟩
    · exact ⟨0, fun h => absurd rfl h, by
        rw [hzero fun e => hχ (MonoidHom.ext fun a => by simpa using DFunLike.congr_fun e a),
          zero_smul]⟩
  choose! lam hlam heq using key
  refine ⟨fun i j => if component T.C i < component T.C j then lam i j else 0, fun a b h => ?_,
    fun i j hlt => by simp only [if_pos hlt]; exact heq i j hlt⟩
  by_cases hlt : component T.C a < component T.C b
  · exact hlam a b hlt (by simpa [hlt] using h)
  · simp [hlt] at h

include hΓ in
/-- **A family realises a linking** at every level above the components. -/
theorem exists_isRealisation (T : CartanTypeDatum F.braiding) :
    ∃ (lam : ι → ι → k) (hlam : ∀ a b, lam a b ≠ 0 → F.χ a * F.χ b = 1),
      (T.linking lam hlam).IsRealisation (Nat.card ι) F.group F.x := by
  obtain ⟨lam, hlam, heq⟩ := exists_linkingScalars hΓ T
  exact ⟨lam, hlam,
    { K_mul := F.group_mul_x
      rel := fun u hu => lift_eq_zero_of_mem_serreRelations hΓ T hu
      link := fun i j hij _ => heq i j hij
      eq_zero := fun i hi => absurd (component_lt T.C i) (not_lt.2 hi) }⟩

end CartanTypeDatum

end GarsideBaxter.FiniteGeneration.Pointed
