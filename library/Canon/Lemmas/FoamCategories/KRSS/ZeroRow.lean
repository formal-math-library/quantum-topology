import Canon.Lemmas.FoamCategories.KRSS.BlockFinite
import Canon.Lemmas.FoamCategories.KRSS.Unknot

/-!
# Reduced block homology in Hochschild degree zero

In Hochschild degree zero every variable, of the block or not, only contributes the elements on
which it acts alike from both sides, so there the reduced block homology does not depend on the
size of the block, as long as the block has the first variable.

## Main results

* `FoamCat.zeroRowEquiv`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The elements on which every variable acts alike from both sides. -/
def commonInvariants : Submodule k M.carrier :=
  ⨅ i : Fin n, LinearMap.ker (M.theta i)

/-- The value of a class on the empty set of variables. -/
def emptyValue (S : Finset (Fin n)) : M.HochschildTotal S →ₗ[k] M.carrier :=
  Submodule.liftQ _
    (LinearMap.proj (⟨∅, Finset.empty_subset S⟩ : {I : Finset (Fin n) // I ⊆ S}) ∘ₗ
      (LinearMap.ker (M.koszulOn S)).subtype)
    (by
      rintro ⟨_, _⟩ ⟨ψ, rfl⟩
      change M.koszulOn S ψ ⟨∅, _⟩ = 0
      rw [koszulOn, LinearMap.sum_apply, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply,
        if_neg (Finset.notMem_empty i), map_zero])

/-- The cochain with one value, on the empty set of variables. -/
def emptyCochain (S : Finset (Fin n)) : M.carrier →ₗ[k] M.KoszulCochains S :=
  LinearMap.single k (fun _ => M.carrier) (⟨∅, Finset.empty_subset S⟩ : {I : Finset (Fin n) // I ⊆ S})

/-- The cochain of an element is a cocycle if all variables act on it alike from both sides. -/
theorem emptyCochain_mem_ker (S : Finset (Fin n)) (m : ↥(commonInvariants M)) :
    emptyCochain M S m.1 ∈ LinearMap.ker (M.koszulOn S) := by
  rw [LinearMap.mem_ker, koszulOn, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => funext fun I => ?_
  rw [Module.End.mul_apply, componentwise_apply, exteriorMul_apply]
  split
  · rw [map_zsmul, emptyCochain, LinearMap.coe_single, Pi.zero_apply]
    rcases eq_or_ne (⟨I.1.erase i, (Finset.erase_subset i _).trans I.2⟩ :
      {I : Finset (Fin n) // I ⊆ S}) ⟨∅, Finset.empty_subset S⟩ with h | h
    · rw [h, Pi.single_eq_same,
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp m.2 i), smul_zero]
    · rw [Pi.single_eq_of_ne h, map_zero, smul_zero]
  · rw [map_zero, Pi.zero_apply]

/-- The class of an element on which all variables act alike from both sides. -/
def emptyClass (S : Finset (Fin n)) : ↥(commonInvariants M) →ₗ[k] M.HochschildTotal S :=
  ((M.koszulBoundaries S).submoduleOf (LinearMap.ker (M.koszulOn S))).mkQ ∘ₗ
    (emptyCochain M S ∘ₗ (commonInvariants M).subtype).codRestrict _ (emptyCochain_mem_ker M S)

theorem emptyValue_emptyClass (S : Finset (Fin n)) (m : ↥(commonInvariants M)) :
    emptyValue M S (emptyClass M S m) = m.1 := by
  exact Pi.single_eq_same (M := fun _ : {I : Finset (Fin n) // I ⊆ S} => M.carrier)
    ⟨∅, Finset.empty_subset S⟩ m.1

theorem emptyValue_hochschildEnd (S : Finset (Fin n)) (f : M.biCentralizer)
    (z : M.HochschildTotal S) :
    emptyValue M S (M.hochschildEnd S f z) = f.1 (emptyValue M S z) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
  rfl

/-- The operators that commute with both actions preserve the common invariants. -/
theorem mem_commonInvariants_of_biCentralizer (f : M.biCentralizer) {m : M.carrier}
    (hm : m ∈ commonInvariants M) : f.1 m ∈ commonInvariants M := by
  simp only [commonInvariants, Submodule.mem_iInf, LinearMap.mem_ker] at hm ⊢
  intro i
  rw [← biHom_theta (mem_biHom_of_mem_biCentralizer f.2), hm i, map_zero]

theorem hochschildEnd_emptyClass (S : Finset (Fin n)) (f : M.biCentralizer)
    (m : ↥(commonInvariants M)) :
    M.hochschildEnd S f (emptyClass M S m) =
      emptyClass M S ⟨f.1 m.1, mem_commonInvariants_of_biCentralizer M f m.2⟩ := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))
  change f.1 (emptyCochain M S m.1 I) = emptyCochain M S (f.1 m.1) I
  simp only [emptyCochain, LinearMap.coe_single]
  rcases eq_or_ne I ⟨∅, Finset.empty_subset S⟩ with h | h
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

variable {M} {r : ℕ}

/-- Every variable acts alike from both sides on the value on the empty set of an invariant
class. -/
theorem emptyValue_mem_commonInvariants {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ blockInvariants M r) :
    emptyValue M (outsideBlock n r) z ∈ commonInvariants M := by
  refine (Submodule.mem_iInf _).mpr fun i => LinearMap.mem_ker.mpr ?_
  rw [← emptyValue_hochschildEnd M _ ⟨M.theta i, M.theta_mem_biCentralizer i⟩]
  rcases Nat.lt_or_ge i.val r with hi | hi
  · rw [LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz i) hi),
      map_zero]
  · rw [M.hochschildEnd_theta _ (by simp [outsideBlock, hi]), LinearMap.zero_apply, map_zero]

/-- The classes of common invariants are invariant. -/
theorem emptyClass_mem_blockInvariants (m : ↥(commonInvariants M)) :
    emptyClass M (outsideBlock n r) m ∈ blockInvariants M r := by
  refine (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun _ => ?_
  rw [LinearMap.mem_ker, hochschildEnd_emptyClass]
  convert map_zero (emptyClass M (outsideBlock n r)) using 2
  exact Subtype.ext (LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp m.2 i))

/-- In Hochschild degree zero a class is the class of its value. -/
theorem emptyClass_emptyValue {a b : ℤ} {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ M.hochschildPiece (outsideBlock n r) a 0 b) (hz' : z ∈ blockInvariants M r) :
    emptyClass M (outsideBlock n r) ⟨_, emptyValue_mem_commonInvariants hz'⟩ = z := by
  obtain ⟨v, hv, rfl⟩ := hz
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))
  change emptyCochain M _ (v.1 ⟨∅, _⟩) I = v.1 I
  rcases eq_or_ne I ⟨∅, Finset.empty_subset (outsideBlock n r)⟩ with h | h
  · simp [emptyCochain, h]
  · have hI : ((I.1.card : ℕ) : ℤ) ≠ 0 := fun h0 => h (Subtype.ext
      (Finset.card_eq_zero.mp (by exact_mod_cast h0)))
    have h2 : v.1 I = 0 := ((M.mem_koszulPiece _).mp hv I).2 hI
    rw [h2]
    simp [emptyCochain, Pi.single_eq_of_ne h]

/-- The tridegree of the class of an element. -/
theorem emptyClass_mem_hochschildPiece {S : Finset (Fin n)} {a b : ℤ}
    (m : ↥(commonInvariants M)) (hm : m.1 ∈ M.piece a b) :
    emptyClass M S m ∈ M.hochschildPiece S a 0 b := by
  refine ⟨⟨emptyCochain M S m.1, emptyCochain_mem_ker M S m⟩,
    (M.mem_koszulPiece S).mpr fun I => ?_, rfl⟩
  simp only [emptyCochain, LinearMap.coe_single]
  change (Pi.single _ m.1 : M.KoszulCochains S) I ∈ _ ∧ (_ → (Pi.single _ m.1 : M.KoszulCochains S) I = 0)
  rcases eq_or_ne I ⟨∅, Finset.empty_subset S⟩ with h | h
  · rw [h, Pi.single_eq_same]
    exact ⟨by simpa using hm, fun h0 => absurd rfl h0⟩
  · rw [Pi.single_eq_of_ne h]
    exact ⟨zero_mem _, fun _ => rfl⟩

/-- The degree of the value of a class. -/
theorem emptyValue_mem_piece {S : Finset (Fin n)} {a b : ℤ} {z : M.HochschildTotal S}
    (hz : z ∈ M.hochschildPiece S a 0 b) : emptyValue M S z ∈ M.piece a b := by
  obtain ⟨v, hv, rfl⟩ := hz
  have h : v.1 ⟨∅, Finset.empty_subset S⟩ ∈ M.piece (a + 2 * ((∅ : Finset (Fin n)).card : ℕ)) b :=
    ((M.mem_koszulPiece S).mp hv ⟨∅, Finset.empty_subset S⟩).1
  change v.1 ⟨∅, Finset.empty_subset S⟩ ∈ M.piece a b
  simpa using h

variable (M) in
/-- The class of the value of a class, for a block of another size. -/
def zeroRowMap (r r' : ℕ) :
    ↥(blockInvariants M r) →ₗ[k] M.HochschildTotal (outsideBlock n r') :=
  emptyClass M (outsideBlock n r') ∘ₗ
    ((emptyValue M (outsideBlock n r)).restrict fun _ hz => emptyValue_mem_commonInvariants hz)

variable {r' : ℕ}

theorem zeroRowMap_hochschildEnd (f : M.biCentralizer) {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ blockInvariants M r) :
    zeroRowMap M r r' ⟨_, hochschildEnd_mem_blockInvariants f hz⟩ =
      M.hochschildEnd (outsideBlock n r') f (zeroRowMap M r r' ⟨z, hz⟩) := by
  refine Eq.trans ?_ (hochschildEnd_emptyClass M _ f _).symm
  exact congrArg (emptyClass M _) (Subtype.ext (emptyValue_hochschildEnd M _ f z))

theorem zeroRowMap_mem_blockMultiples {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ blockMultiples M r) (hz' : z ∈ blockInvariants M r) :
    zeroRowMap M r r' ⟨z, hz'⟩ ∈ blockMultiples M r' := by
  have h : blockMultiples M r ≤
      ((blockMultiples M r').comap (zeroRowMap M r r')).map (blockInvariants M r).subtype := by
    refine iSup₂_le fun i hi => ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨_, hochschildEnd_mem_blockInvariants ⟨M.xl i, xl_mem_biCentralizer M i⟩ hw⟩, ?_, rfl⟩
    refine Submodule.mem_comap.mpr ?_
    rw [zeroRowMap_hochschildEnd _ hw]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      ⟨_, emptyClass_mem_blockInvariants _, rfl⟩)
  obtain ⟨y, hy, rfl⟩ := h hz
  exact hy

variable (M r r') in
/-- Cycles of Hochschild degree zero for one block give cycles for another. -/
def zeroRowCycles (a b : ℤ) : ↥(blockCycles M r a 0 b) →ₗ[k] ↥(blockCycles M r' a 0 b) :=
  (zeroRowMap M r r' ∘ₗ Submodule.inclusion
    (inf_le_left.trans inf_le_right : blockCycles M r a 0 b ≤ blockInvariants M r)).codRestrict
    (blockCycles M r' a 0 b)
    fun z => by
    refine ⟨⟨emptyClass_mem_hochschildPiece _ (emptyValue_mem_piece z.2.1.1),
      emptyClass_mem_blockInvariants _⟩, ?_⟩
    change M.hochschildEnd _ ⟨M.d, d_mem_biCentralizer M⟩ (zeroRowMap M r r' ⟨z.1, z.2.1.2⟩) ∈
      blockMultiples M r'
    rw [← zeroRowMap_hochschildEnd _ z.2.1.2]
    exact zeroRowMap_mem_blockMultiples z.2.2 _

theorem zeroRowMap_mem_blockBoundaries {z : M.HochschildTotal (outsideBlock n r)}
    (hz : z ∈ blockBoundaries M r) (hz' : z ∈ blockInvariants M r) :
    zeroRowMap M r r' ⟨z, hz'⟩ ∈ blockBoundaries M r' := by
  obtain ⟨_, ⟨u, hu, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  have hd := hochschildEnd_mem_blockInvariants ⟨M.d, d_mem_biCentralizer M⟩ hu
  have hy' : y ∈ blockInvariants M r := (Submodule.add_mem_iff_right _ hd).mp hz'
  rw [show (⟨_, hz'⟩ : ↥(blockInvariants M r)) = ⟨_, hd⟩ + ⟨y, hy'⟩ from rfl, map_add,
    zeroRowMap_hochschildEnd _ hu]
  exact Submodule.add_mem_sup ⟨_, emptyClass_mem_blockInvariants _, rfl⟩
    (zeroRowMap_mem_blockMultiples hy hy')

variable (M r r') in
/-- The map of the homology in Hochschild degree zero for two sizes of the block. -/
def zeroRowHom (a b : ℤ) :
    ReducedBlockHomology M r a 0 b →ₗ[k] ReducedBlockHomology M r' a 0 b :=
  Submodule.mapQ _ _ (zeroRowCycles M r r' a b) fun z hz =>
    zeroRowMap_mem_blockBoundaries hz z.2.1.2

theorem zeroRowHom_zeroRowHom (a b : ℤ) (x : ReducedBlockHomology M r a 0 b) :
    zeroRowHom M r' r a b (zeroRowHom M r r' a b x) = x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  refine Eq.trans ?_ (emptyClass_emptyValue hz.1.1 hz.1.2)
  refine congrArg (emptyClass M _) (Subtype.ext ?_)
  exact emptyValue_emptyClass M (outsideBlock n r') ⟨_, emptyValue_mem_commonInvariants hz.1.2⟩

variable (M) in
/-- In Hochschild degree zero the reduced block homology is that of the block of all the
variables, whatever the size of the block. -/
def zeroRowEquiv (r r' : ℕ) (a b : ℤ) :
    ReducedBlockHomology M r a 0 b ≃ₗ[k] ReducedBlockHomology M r' a 0 b :=
  LinearEquiv.ofLinearMap (zeroRowHom M r r' a b) (zeroRowHom M r' r a b)
    (LinearMap.ext fun x => zeroRowHom_zeroRowHom a b x)
    (LinearMap.ext fun x => zeroRowHom_zeroRowHom a b x)

end FoamCat
