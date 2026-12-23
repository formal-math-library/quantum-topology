import Canon.Lemmas.FoamCategories.KRSS.BaseVariable
import Canon.Lemmas.FoamCategories.KRSS.BlockTransport
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values

/-!
# The colour one is reduced HOMFLY-PT homology

In the colour one the cable of a word is the word and the symmetrizer is the regular bimodule. On
a block of one variable every class is invariant, so the reduced block homology is the homology at
that base point with the exterior generator of the base point dropped: reduced HOMFLY-PT homology.

## Main results

* `FoamCat.nonempty_reducedBlockHomology_one_equiv`: a block of one variable and the base point.
* `FoamCat.nonempty_colouredOne_equiv_reducedPiece`: the colour one and the reduced homology.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex KnotsQuivers
open Soergel.TwistedAction (hochschildX basepointD)

variable {k : Type} [CommRing k] {m n : ℕ}

/-- The variables outside a block of one are all but the first. -/
theorem outsideBlock_one (m : ℕ) : outsideBlock (m + 1) 1 = Finset.univ.erase 0 := by
  ext i
  simp only [outsideBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    and_true, Ne, Fin.ext_iff, Fin.val_zero]
  omega

/-- On a block of one variable every class is invariant when the symmetric polynomials act alike
on both sides. -/
theorem blockInvariants_one (M : BimoduleComplex k (m + 1))
    (h : ∀ f : MvPolynomial (Fin (m + 1)) k, f.IsSymmetric → lact M f = ract M f) :
    blockInvariants M 1 = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  simp only [blockInvariants, Submodule.mem_iInf, LinearMap.mem_ker]
  intro i hi
  obtain rfl : i = 0 := Fin.ext (by simpa using hi)
  have hθ : (⟨M.theta 0, M.theta_mem_biCentralizer 0⟩ : M.biCentralizer) =
      ⟨M.xl 0, TwistedAction.xl_mem_biCentralizer M 0⟩ -
        ⟨M.xr 0, TwistedAction.xr_mem_biCentralizer M 0⟩ := rfl
  rw [hθ, map_sub, hochschildEnd_xr_eq_xl M _ h (outsideBlock_one m).ge, sub_self,
    LinearMap.zero_apply]

/-- The multiples of the first variable of a block of one. -/
theorem blockMultiples_one (M : BimoduleComplex k (m + 1))
    (h : ∀ f : MvPolynomial (Fin (m + 1)) k, f.IsSymmetric → lact M f = ract M f) :
    blockMultiples M 1 = LinearMap.range (hochschildX M (outsideBlock (m + 1) 1) 0) := by
  rw [blockMultiples, blockInvariants_one M h, LinearMap.range_eq_map]
  exact le_antisymm (iSup₂_le fun i hi => by rw [show i = 0 from Fin.ext hi])
    (le_iSup₂_of_le (0 : Fin (m + 1)) rfl le_rfl)

/-- The reduced homology at a block of one variable is the homology at that base point. -/
theorem nonempty_reducedBlockHomology_one_equiv (M : BimoduleComplex k (m + 1))
    (h : ∀ f : MvPolynomial (Fin (m + 1)) k, f.IsSymmetric → lact M f = ract M f) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology M 1 a j b ≃ₗ[k]
      ↥(M.basepointPiece (Finset.univ.erase 0) 0 a j b)) := by
  rw [← outsideBlock_one m]
  set S := outsideBlock (m + 1) 1
  have hmem : ∀ z, z ∈ blockCycles M 1 a j b ↔ z ∈ M.hochschildPiece S a j b ∧
      M.hochschildDifferential S z ∈ LinearMap.range (hochschildX M S 0) := fun z => by
    rw [blockCycles, blockMultiples_one M h, blockInvariants_one M h, inf_top_eq]
    rfl
  let mk := (LinearMap.range (hochschildX M S 0)).mkQ
  have hker : ∀ z, mk z ∈ LinearMap.ker (basepointD M S 0) ↔
      M.hochschildDifferential S z ∈ LinearMap.range (hochschildX M S 0) := fun z => by
    rw [LinearMap.mem_ker]
    exact Submodule.Quotient.mk_eq_zero _
  let ψ : ↥(blockCycles M 1 a j b) →ₗ[k] M.BasepointHomology S 0 :=
    ((M.basepointBoundaries S 0).submoduleOf (LinearMap.ker (basepointD M S 0))).mkQ ∘ₗ
      (mk ∘ₗ (blockCycles M 1 a j b).subtype).codRestrict _
        fun z => (hker z.1).mpr ((hmem z.1).mp z.2).2
  have hψ : LinearMap.ker ψ = (blockBoundaries M 1).submoduleOf (blockCycles M 1 a j b) := by
    ext z
    refine Iff.trans (Submodule.Quotient.mk_eq_zero _) ?_
    change mk z.1 ∈ M.basepointBoundaries S 0 ↔ z.1 ∈ blockBoundaries M 1
    rw [blockBoundaries, blockMultiples_one M h, blockInvariants_one M h]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      have hx := (Submodule.Quotient.eq _).mp hy.symm
      exact Submodule.mem_sup.mpr ⟨_, ⟨x, Submodule.mem_top, rfl⟩, _, hx, add_sub_cancel _ _⟩
    · intro hz
      obtain ⟨_, ⟨x, -, rfl⟩, y, hy, hxy⟩ := Submodule.mem_sup.mp hz
      refine ⟨mk x, ?_⟩
      refine ((Submodule.Quotient.eq _).mpr ?_).symm
      rw [← hxy, add_sub_cancel_left]
      exact hy
  have hrange : LinearMap.range ψ = M.basepointPiece S 0 a j b := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, ⟨z.1, ((hmem z.1).mp z.2).1, rfl⟩, rfl⟩
    · rintro _ ⟨v, ⟨z, hz, hzv⟩, rfl⟩
      refine ⟨⟨z, (hmem z).mpr ⟨hz, (hker z).mp ?_⟩⟩,
        congrArg (Submodule.mkQ _) (Subtype.ext hzv)⟩
      change mk z = v.1 at hzv
      exact hzv ▸ v.2
  exact ⟨(Submodule.quotEquivOfEq _ _ hψ.symm).trans
    (ψ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))⟩

/-- The cable of width one of a word is the word. -/
theorem map_cableWord_one (h : n * 1 - 1 = n - 1) (w : List (Fin (n - 1) × Bool)) :
    (cableWord 1 w).map (fun x => (Fin.cast h x.1, x.2)) = w := by
  have hl : ∀ i : Fin (n - 1), (cableLetter 1 n i).map (fun x => (Fin.cast h x.1, x.2)) =
      [(i, true)] := fun i => by
    simp [cableLetter, List.finRange_succ]
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    have hc : cableWord 1 ((i, e) :: w) = (if e then cableLetter 1 n i
        else (cableLetter 1 n i).reverse.map fun y => (y.1, false)) ++ cableWord 1 w := rfl
    rw [hc, List.map_append, ih]
    cases e
    · simp [cableLetter, List.finRange_succ]
    · simp [hl]

/-- The reduced block homology does not see the name of the number of strands. -/
theorem nonempty_reducedBlockHomology_cast (w : List (Fin (n - 1) × Bool)) (r : ℕ) (a j b : ℤ) :
    ∀ (N : ℕ) (hN : N = n) (v : List (Fin (N - 1) × Bool)),
      v.map (fun x => (Fin.cast (by rw [hN]) x.1, x.2)) = w →
        Nonempty (ReducedBlockHomology (rouquierEH k N v) r a j b ≃ₗ[k]
          ReducedBlockHomology (rouquierEH k n w) r a j b) := by
  rintro N rfl v hv
  obtain rfl : v = w := by simpa using hv
  exact ⟨LinearEquiv.refl k _⟩

/-- In the colour one the coloured complex of a word has the reduced homology of the word at the
first strand in every tridegree. -/
theorem nonempty_colouredOne_equiv_basepointPiece {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) (hn : 0 < n) (w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (colouredComplex K 1 w) 1 a j b ≃ₗ[ℚ]
      ↥((rouquierEH ℚ n w).basepointPiece (Finset.univ.erase ⟨0, hn⟩) ⟨0, hn⟩ a j b)) := by
  have hle : 1 ≤ n * 1 := by omega
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv
    (((HtpyEquiv.refl (rouquierEH ℚ (n * 1) (cableWord 1 w))).tensor
      ((hK.1.extendTo hle).trans (htpyEquiv_extendTo_regular hle))).trans
        (HtpyEquiv.rightUnit _)) 1 a j b
  obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_cast (k := ℚ) w 1 a j b (n * 1) (mul_one n)
    (cableWord 1 w) (map_cableWord_one _ w)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨e₃⟩ := nonempty_reducedBlockHomology_one_equiv (rouquierEH ℚ (m + 1) w)
    (fun f hf => lact_eq_ract_rouquierEH w hf) a j b
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- In the colour one the coloured homology of internal degree `a'`, Hochschild degree `j` and
homological degree `b` is the part `(a, q, t)` of the reduced homology, with
`a = 2 j - n + e + 1`, `q = a' + 2 j + n - 1` and `t = j - b + e`, for exponent sum `e`. -/
theorem nonempty_colouredOne_equiv_reducedPiece {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) (hn : 0 < n) (w : List (Fin (n - 1) × Bool)) {e : ℤ}
    (he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e)
    {a q t a' j b : ℤ} (ha : 2 * j - n + e + 1 = a) (hq : a' + 2 * j + n - 1 = q)
    (ht : j - b + e = t) :
    Nonempty (ReducedBlockHomology (colouredComplex K 1 w) 1 a' j b ≃ₗ[ℚ]
      ↥(reducedPiece ℚ n w ⟨0, hn⟩ a q t)) := by
  rw [reducedPiece_eq_basepointPiece ⟨0, hn⟩ he ha hq ht]
  exact nonempty_colouredOne_equiv_basepointPiece hK hn w a' j b

end FoamCat
