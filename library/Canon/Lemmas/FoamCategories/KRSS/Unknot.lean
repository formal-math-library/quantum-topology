import Canon.Lemmas.FoamCategories.KRSS.BlockTransport
import Canon.Lemmas.FoamCategories.KRSS.RegularTotal
import Canon.Lemmas.FoamCategories.KRSS.SymmetrizerStep
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The reduced coloured homology of the unknot

For the empty word on one strand all the variables form the block, so the reduced block homology
is computed on the complex itself. Taking the invariants of the last variable lowers the size of a
symmetrizer by one and moves the two degrees by `(-2 l, 2 l)`, down to the regular bimodule in one
variable, whose reduced homology is the ring of coefficients in degree `(0, 0, 0)`.

## Main results

* `FoamCat.kerLastBlockEquiv`: removing the last variable of the block.
* `FoamCat.nonempty_regularBlock_equiv`: the regular bimodule in one variable.
* `FoamCat.finrank_reducedBlockHomology_unknot`: the unknot in every colour.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex KnotsQuivers MvPolynomial
open Soergel.TwistedAction (hochschildX xl_mem_biCentralizer d_mem_biCentralizer)

variable {k : Type} [CommRing k] {n : ℕ}

/-- The block of all the variables leaves no variable outside. -/
theorem outsideBlock_eq_empty (n r : ℕ) (h : n ≤ r) : outsideBlock n r = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun i _ => by have := i.isLt; omega

/-- With no variable outside the block the classes are the elements of the complex. -/
theorem exists_totalEquiv (M : BimoduleComplex k n) :
    ∀ S : Finset (Fin n), S = ∅ → ∃ Φ : M.HochschildTotal S ≃ₗ[k] M.carrier,
      (∀ f z, Φ (M.hochschildEnd S f z) = (f : Module.End k M.carrier) (Φ z)) ∧
        ∀ a j b, (M.hochschildPiece S a j b).map Φ.toLinearMap =
          if j = 0 then M.piece a b else ⊥ := by
  rintro S rfl
  exact ⟨totalEmptyEquiv M, totalEmptyEquiv_hochschildEnd M,
    map_totalEmptyEquiv_hochschildPiece M⟩

/-- The equivalence of the classes with the complex, for a block of all the variables. -/
def blockTotalEquiv (M : BimoduleComplex k n) (r : ℕ) (h : n ≤ r) :
    M.HochschildTotal (outsideBlock n r) ≃ₗ[k] M.carrier :=
  (exists_totalEquiv M _ (outsideBlock_eq_empty n r h)).choose

/-- The equivalence carries an induced operator to the operator of the complex. -/
theorem blockTotalEquiv_hochschildEnd (M : BimoduleComplex k n) (r : ℕ) (h : n ≤ r)
    (f : M.biCentralizer) (z : M.HochschildTotal (outsideBlock n r)) :
    blockTotalEquiv M r h (M.hochschildEnd _ f z) =
      (f : Module.End k M.carrier) (blockTotalEquiv M r h z) :=
  (exists_totalEquiv M _ (outsideBlock_eq_empty n r h)).choose_spec.1 f z

/-- The tridegrees of the classes for a block of all the variables. -/
theorem mem_hochschildPiece_iff_of_block (M : BimoduleComplex k n) (r : ℕ) (h : n ≤ r)
    (a j b : ℤ) (z : M.HochschildTotal (outsideBlock n r)) :
    z ∈ M.hochschildPiece (outsideBlock n r) a j b ↔
      blockTotalEquiv M r h z ∈ if j = 0 then M.piece a b else ⊥ := by
  rw [← (exists_totalEquiv M _ (outsideBlock_eq_empty n r h)).choose_spec.2 a j b]
  exact ⟨fun hz => ⟨z, hz, rfl⟩,
    fun ⟨y, hy, he⟩ => (blockTotalEquiv M r h).injective he ▸ hy⟩

/-- For a block of all the variables the invariant classes are those that every variable
multiplies alike from both sides. -/
theorem mem_blockInvariants_iff_of_block (M : BimoduleComplex k n) (r : ℕ) (h : n ≤ r)
    (z : M.HochschildTotal (outsideBlock n r)) :
    z ∈ blockInvariants M r ↔ ∀ i, M.theta i (blockTotalEquiv M r h z) = 0 := by
  simp only [blockInvariants, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun hz i => ?_, fun hz i _ => ?_⟩
  · have := congrArg (blockTotalEquiv M r h) (hz i (i.isLt.trans_le h))
    rwa [blockTotalEquiv_hochschildEnd, map_zero] at this
  · apply (blockTotalEquiv M r h).injective
    rw [blockTotalEquiv_hochschildEnd, map_zero]
    exact hz i

section Step

variable (M : BimoduleComplex k (n + 1))

/-- The classes of the invariants of the last variable among those of the complex. -/
def kerLastClass : M.kerLast.HochschildTotal (outsideBlock n n) →ₗ[k]
    M.HochschildTotal (outsideBlock (n + 1) (n + 1)) :=
  (blockTotalEquiv M (n + 1) le_rfl).symm.toLinearMap ∘ₗ M.kerLastIncl ∘ₗ
    (blockTotalEquiv M.kerLast n le_rfl).toLinearMap

/-- The element of the class of an invariant of the last variable. -/
theorem blockTotalEquiv_kerLastClass (z : M.kerLast.HochschildTotal (outsideBlock n n)) :
    blockTotalEquiv M (n + 1) le_rfl (kerLastClass M z) =
      M.kerLastIncl (blockTotalEquiv M.kerLast n le_rfl z) :=
  (blockTotalEquiv M (n + 1) le_rfl).apply_symm_apply _

/-- Operators that commute with the inclusion commute with the map of classes. -/
theorem kerLastClass_hochschildEnd (f : M.kerLast.biCentralizer) (g : M.biCentralizer)
    (h : ∀ x, M.kerLastIncl ((f : Module.End k _) x) =
      (g : Module.End k M.carrier) (M.kerLastIncl x))
    (z : M.kerLast.HochschildTotal (outsideBlock n n)) :
    kerLastClass M (M.kerLast.hochschildEnd _ f z) = M.hochschildEnd _ g (kerLastClass M z) := by
  apply (blockTotalEquiv M (n + 1) le_rfl).injective
  simp only [blockTotalEquiv_kerLastClass, blockTotalEquiv_hochschildEnd, h]

/-- A class of the invariants is invariant in the larger block exactly when it is in the smaller. -/
theorem kerLastClass_mem_blockInvariants_iff (z : M.kerLast.HochschildTotal (outsideBlock n n)) :
    kerLastClass M z ∈ blockInvariants M (n + 1) ↔ z ∈ blockInvariants M.kerLast n := by
  rw [mem_blockInvariants_iff_of_block _ _ le_rfl, mem_blockInvariants_iff_of_block _ _ le_rfl,
    blockTotalEquiv_kerLastClass]
  refine ⟨fun h i => M.kerLastIncl_injective ?_,
    fun h => Fin.lastCases (M.mem_lastKer.mp (Subtype.prop _)) fun i => ?_⟩
  · rw [map_zero]
    exact h i.castSucc
  · exact (congrArg M.kerLastIncl (h i)).trans (map_zero _)

/-- The invariant classes of the larger block all come from the invariants of the last variable. -/
theorem map_kerLastClass_blockInvariants :
    (blockInvariants M.kerLast n).map (kerLastClass M) = blockInvariants M (n + 1) := by
  ext y
  refine ⟨fun ⟨z, hz, h⟩ => h ▸ (kerLastClass_mem_blockInvariants_iff M z).mpr hz, fun hy => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : M.kerLast.carrier,
      M.kerLastIncl x = blockTotalEquiv M (n + 1) le_rfl y :=
    ⟨⟨_, M.mem_lastKer.mpr ((mem_blockInvariants_iff_of_block _ _ le_rfl y).mp hy _)⟩, rfl⟩
  have he : kerLastClass M ((blockTotalEquiv M.kerLast n le_rfl).symm x) = y :=
    (blockTotalEquiv M (n + 1) le_rfl).injective (by
      rw [blockTotalEquiv_kerLastClass, LinearEquiv.apply_symm_apply, hx])
  exact ⟨_, (kerLastClass_mem_blockInvariants_iff M _).mp (he ▸ hy), he⟩

/-- Taking the invariants of the last variable removes it from a block of all the variables. -/
def kerLastBlockEquiv (M : BimoduleComplex k (n + 2)) (a j b : ℤ) :
    ReducedBlockHomology M.kerLast (n + 1) a j b ≃ₗ[k] ReducedBlockHomology M (n + 2) a j b :=
  reducedBlockHomologyEquivOfInjective (kerLastClass M)
    (by
      intro x y hxy
      have := congrArg (blockTotalEquiv M (n + 2) le_rfl) hxy
      rw [blockTotalEquiv_kerLastClass, blockTotalEquiv_kerLastClass] at this
      exact (blockTotalEquiv M.kerLast (n + 1) le_rfl).injective (M.kerLastIncl_injective this))
    1
    (fun x => by
      rw [Units.val_one, one_smul]
      exact (kerLastClass_hochschildEnd M _ ⟨M.d, d_mem_biCentralizer M⟩ (fun _ => rfl) x).symm)
    (by
      rw [← map_kerLastClass_blockInvariants M]
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        refine ⟨?_, z, hz', rfl⟩
        rw [SetLike.mem_coe, mem_hochschildPiece_iff_of_block _ _ le_rfl] at hz
        rw [SetLike.mem_coe, mem_hochschildPiece_iff_of_block _ _ le_rfl]
        rw [blockTotalEquiv_kerLastClass]
        split_ifs at hz ⊢ with hj
        · exact hz
        · rw [(Submodule.mem_bot k).mp hz, map_zero]
          exact zero_mem _
      · rintro ⟨hy, z, hz', rfl⟩
        refine ⟨z, ⟨?_, hz'⟩, rfl⟩
        rw [SetLike.mem_coe, mem_hochschildPiece_iff_of_block _ _ le_rfl] at hy
        rw [SetLike.mem_coe, mem_hochschildPiece_iff_of_block _ _ le_rfl]
        rw [blockTotalEquiv_kerLastClass] at hy
        split_ifs at hy ⊢ with hj
        · exact hy
        · exact (Submodule.mem_bot k).mpr (M.kerLastIncl_injective
            ((Submodule.mem_bot k).mp hy |>.trans (map_zero _).symm)))
    (map_kerLastClass_blockInvariants M)
    (by
      have hX : ∀ z, kerLastClass M (hochschildX M.kerLast (outsideBlock (n + 1) (n + 1)) 0 z) =
          hochschildX M (outsideBlock (n + 2) (n + 2)) 0 (kerLastClass M z) := fun z =>
        kerLastClass_hochschildEnd M _ ⟨M.xl 0, xl_mem_biCentralizer M 0⟩ (fun _ => rfl) z
      have h0 : ∀ (m : ℕ) (N : BimoduleComplex k (m + 1)) (s : ℕ),
          blockMultiples N s =
            (blockInvariants N s).map (hochschildX N (outsideBlock (m + 1) s) 0) :=
        fun m N s => le_antisymm
          (iSup₂_le fun i hi => by rw [show i = 0 from Fin.ext hi])
          (le_iSup₂_of_le (0 : Fin (m + 1)) rfl le_rfl)
      rw [h0, h0, ← map_kerLastClass_blockInvariants M, ← Submodule.map_comp,
        ← Submodule.map_comp]
      exact congrArg (fun f => Submodule.map f _) (LinearMap.ext hX))

end Step

/-- The value at the origin of a polynomial in one variable. -/
def regularOrigin (k : Type) [CommRing k] : MvPolynomial (Fin 1) k →ₗ[k] k :=
  (aeval fun _ : Fin 1 => (0 : k)).toLinearMap

/-- A homogeneous polynomial of nonzero degree vanishes at the origin. -/
theorem regularOrigin_eq_zero {a : ℤ} (ha : a ≠ 0) {p : MvPolynomial (Fin 1) k}
    (hp : p ∈ polyPiece k 1 a) : regularOrigin k p = 0 := by
  have h : constantCoeff p = 0 := by
    by_contra hne
    exact ha ((by simpa using (hp hne) : (0 : ℤ) = a).symm)
  change aeval (fun _ : Fin 1 => (0 : k)) p = 0
  simpa using h

/-- The classes of the regular bimodule in one variable are the polynomials. -/
def regularClassEquiv (k : Type) [CommRing k] :
    (regular k 1).HochschildTotal (outsideBlock 1 1) ≃ₗ[k] MvPolynomial (Fin 1) k :=
  blockTotalEquiv (regular k 1) 1 le_rfl

/-- The tridegrees of the classes of the regular bimodule in one variable. -/
theorem mem_hochschildPiece_regular_iff (a j b : ℤ)
    (z : (regular k 1).HochschildTotal (outsideBlock 1 1)) :
    z ∈ (regular k 1).hochschildPiece (outsideBlock 1 1) a j b ↔
      regularClassEquiv k z ∈ if j = 0 ∧ b = 0 then polyPiece k 1 a else ⊥ := by
  refine (mem_hochschildPiece_iff_of_block _ _ le_rfl a j b z).trans ?_
  rcases eq_or_ne j 0 with rfl | hj
  · rcases eq_or_ne b 0 with rfl | hb
    · rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
      rfl
    · rw [if_pos rfl, if_neg fun h => hb h.2, show (regular k 1).piece a b = ⊥ from if_neg hb]
      rfl
  · rw [if_neg hj, if_neg fun h => hj h.1]
    rfl

/-- The variable acts on the classes of the regular bimodule by multiplication. -/
theorem regularClassEquiv_hochschildX (z : (regular k 1).HochschildTotal (outsideBlock 1 1)) :
    regularClassEquiv k (hochschildX (regular k 1) (outsideBlock 1 1) 0 z) =
      X (0 : Fin 1) * regularClassEquiv k z :=
  blockTotalEquiv_hochschildEnd _ _ le_rfl _ z

/-- The reduced homology of the regular bimodule in one variable is the ring of coefficients in
degree `(0, 0, 0)` and zero in the other degrees. -/
theorem nonempty_regularBlock_equiv (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (regular k 1) 1 a j b ≃ₗ[k]
      ↥(if a = 0 ∧ j = 0 ∧ b = 0 then (⊤ : Submodule k k) else ⊥)) := by
  have hinv : blockInvariants (regular k 1) 1 = ⊤ := eq_top_iff.mpr fun z _ =>
    (mem_blockInvariants_iff_of_block _ _ le_rfl z).mpr fun i => by
      rw [BimoduleComplex.theta_apply]
      exact sub_self _
  let v : (regular k 1).HochschildTotal (outsideBlock 1 1) →ₗ[k] k :=
    regularOrigin k ∘ₗ (regularClassEquiv k).toLinearMap
  have hmul : blockMultiples (regular k 1) 1 = LinearMap.ker v := by
    apply le_antisymm
    · refine iSup₂_le fun i hi => ?_
      rw [show i = 0 from Fin.ext hi]
      rintro _ ⟨z, -, rfl⟩
      change regularOrigin k (regularClassEquiv k _) = 0
      rw [regularClassEquiv_hochschildX]
      simp [regularOrigin]
    · intro z hz
      have hz' : regularClassEquiv k z ∈
          ⨆ i : Fin 1, LinearMap.range (LinearMap.mulLeft k (X i : MvPolynomial (Fin 1) k)) := by
        rw [ker_constantCoeff_eq_iSup_range]
        exact hz
      obtain ⟨p, hp⟩ := (iSup_le fun i => by rw [Subsingleton.elim i 0] :
        (⨆ i : Fin 1, LinearMap.range (LinearMap.mulLeft k (X i : MvPolynomial (Fin 1) k))) ≤
          LinearMap.range (LinearMap.mulLeft k (X 0 : MvPolynomial (Fin 1) k))) hz'
      refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem rfl
        ⟨(regularClassEquiv k).symm p, hinv ▸ Submodule.mem_top,
          (regularClassEquiv k).injective ?_⟩)
      rw [regularClassEquiv_hochschildX, LinearEquiv.apply_symm_apply]
      exact hp
  have hd : ∀ z, (regular k 1).hochschildDifferential (outsideBlock 1 1) z = 0 := fun z => by
    apply (regularClassEquiv k).injective
    rw [map_zero]
    exact blockTotalEquiv_hochschildEnd _ _ le_rfl _ z
  have hC : blockCycles (regular k 1) 1 a j b =
      (regular k 1).hochschildPiece (outsideBlock 1 1) a j b := by
    refine le_antisymm (fun z hz => hz.1.1) fun z hz => ⟨⟨hz, hinv ▸ Submodule.mem_top⟩, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hd]
    exact zero_mem _
  have hB : blockBoundaries (regular k 1) 1 = LinearMap.ker v := by
    rw [blockBoundaries, hmul]
    refine sup_eq_right.mpr ?_
    rintro _ ⟨z, -, rfl⟩
    rw [hd]
    exact zero_mem _
  have hrange : (blockCycles (regular k 1) 1 a j b).map v =
      if a = 0 ∧ j = 0 ∧ b = 0 then (⊤ : Submodule k k) else ⊥ := by
    rw [hC]
    apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [SetLike.mem_coe, mem_hochschildPiece_regular_iff] at hz
      split_ifs with h
      · exact Submodule.mem_top
      · rw [Submodule.mem_bot]
        change regularOrigin k (regularClassEquiv k z) = 0
        split_ifs at hz with hjb
        · exact regularOrigin_eq_zero (fun ha => h ⟨ha, hjb⟩) hz
        · rw [(Submodule.mem_bot k).mp hz, map_zero]
    · split_ifs with h
      · obtain ⟨rfl, rfl, rfl⟩ := h
        intro c _
        refine ⟨(regularClassEquiv k).symm (C c), ?_, ?_⟩
        · rw [SetLike.mem_coe, mem_hochschildPiece_regular_iff, if_pos ⟨rfl, rfl⟩,
            LinearEquiv.apply_symm_apply]
          exact isWeightedHomogeneous_C _ c
        · simp [v, regularOrigin]
      · exact bot_le
  refine ⟨(Submodule.quotEquivOfEq _ (LinearMap.ker (v.domRestrict
      (blockCycles (regular k 1) 1 a j b))) ?_).trans
    ((v.domRestrict (blockCycles (regular k 1) 1 a j b)).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ ?_))⟩
  · ext z
    simp [hB, Submodule.submoduleOf]
  · rw [LinearMap.range_domRestrict, hrange]

/-- The member on `l + 1` strands of a family of symmetrizers has the reduced homology of the
regular bimodule in one variable, moved by `(-(l + 1) l, 0, (l + 1) l)`. -/
theorem nonempty_reducedBlockHomology_symmetrizer_equiv {K : (l : ℕ) → BimoduleComplex k l}
    (hK : IsSymmetrizerFamily K) : ∀ (l : ℕ) (a j b : ℤ),
      Nonempty (ReducedBlockHomology (K (l + 1)) (l + 1) a j b ≃ₗ[k]
        ReducedBlockHomology (regular k 1) 1 (a + ((l + 1) * l : ℕ)) j (b - ((l + 1) * l : ℕ)))
  | 0, a, j, b => by
    rw [show a + (((0 + 1) * 0 : ℕ) : ℤ) = a by simp, show b - (((0 + 1) * 0 : ℕ) : ℤ) = b by simp]
    exact nonempty_reducedBlockHomology_equiv hK.1 1 a j b
  | l + 1, a, j, b => by
    have e := htpyEquiv_kerLast_of_isCone (K (l + 1)) (fun i => (hK.2.1 (l + 1) i).1) (K (l + 2))
      _ _ (hK.2.2 (l + 1) (by omega))
    obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv e (l + 1) a j b
    obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_symmetrizer_equiv hK l
      (a - (-((l : ℤ) + 1) - ((l + 1 : ℕ) : ℤ))) j (b - ((l : ℤ) + 1 - -((l + 1 : ℕ) : ℤ)))
    let e₀ : ReducedBlockHomology (K (l + 2)) (l + 2) a j b ≃ₗ[k] _ :=
      ((kerLastBlockEquiv (K (l + 2)) a j b).symm.trans e₁).trans
        (reducedBlockHomologyShiftEquiv (l + 1) (K (l + 1)) _ _ a j b)
    have ha : a - (-((l : ℤ) + 1) - ((l + 1 : ℕ) : ℤ)) + (((l + 1) * l : ℕ) : ℤ) =
        a + (((l + 1 + 1) * (l + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    have hb : b - ((l : ℤ) + 1 - -((l + 1 : ℕ) : ℤ)) - (((l + 1) * l : ℕ) : ℤ) =
        b - (((l + 1 + 1) * (l + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [← ha, ← hb]
    exact ⟨e₀.trans e₂⟩

/-- The complex of the empty word times the symmetrizer, on as many strands as the block. -/
theorem nonempty_reducedBlockHomology_nil_equiv (r : ℕ) (L : BimoduleComplex k r) (a j b : ℤ) :
    ∀ N : ℕ, N = r → Nonempty (ReducedBlockHomology
      ((rouquierEH k N []).tensor (L.extendTo N)) r a j b ≃ₗ[k]
        ReducedBlockHomology L r a j b) := by
  rintro N rfl
  rw [extendTo_self]
  exact nonempty_reducedBlockHomology_equiv (HtpyEquiv.leftUnit L) N a j b

/-- The unknot, as the closure of the empty word on one strand, has in every colour `r` and for
every family of symmetrizers reduced homology of rank one in the degree `(-r (r - 1), 0, r (r - 1))`
and none elsewhere. -/
theorem finrank_reducedBlockHomology_unknot {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) {r : ℕ} (hr : 1 ≤ r) (a j b : ℤ) :
    Module.Finite ℚ (ReducedBlockHomology (colouredComplex K r
        ([] : List (Fin (1 - 1) × Bool))) r a j b) ∧
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex K r
          ([] : List (Fin (1 - 1) × Bool))) r a j b) =
        if a = -((r : ℤ) * (r - 1)) ∧ j = 0 ∧ b = (r : ℤ) * (r - 1) then 1 else 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨e₀⟩ := nonempty_reducedBlockHomology_nil_equiv (l + 1) (K (l + 1)) a j b
    (1 * (l + 1)) (one_mul _)
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_symmetrizer_equiv hK l a j b
  obtain ⟨e₂⟩ := nonempty_regularBlock_equiv (k := ℚ)
    (a + ((l + 1) * l : ℕ)) j (b - ((l + 1) * l : ℕ))
  have hiff : (a + (((l + 1) * l : ℕ) : ℤ) = 0 ∧ j = 0 ∧ b - (((l + 1) * l : ℕ) : ℤ) = 0) ↔
      a = -((((l + 1 : ℕ) : ℤ)) * (((l + 1 : ℕ) : ℤ) - 1)) ∧ j = 0 ∧
        b = ((l + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - 1) := by
    push_cast
    rw [add_sub_cancel_right]
    constructor <;> rintro ⟨ha, hj, hb⟩ <;> exact ⟨by linarith, hj, by linarith⟩
  have e := (e₀.trans e₁).trans e₂
  refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans ?_⟩
  by_cases h : a + (((l + 1) * l : ℕ) : ℤ) = 0 ∧ j = 0 ∧ b - (((l + 1) * l : ℕ) : ℤ) = 0
  · exact ((LinearEquiv.ofEq _ _ (if_pos h)).finrank_eq.trans (finrank_top ℚ ℚ)).trans
      ((Module.finrank_self ℚ).trans (if_pos (hiff.mp h)).symm)
  · exact ((LinearEquiv.ofEq _ _ (if_neg h)).finrank_eq.trans (finrank_bot ℚ ℚ)).trans
      (if_neg (mt hiff.mpr h)).symm

end FoamCat
