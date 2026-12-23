/-
Reduced coloured homology and the multiplication by the variable of the base point.
-/
import Canon.Lemmas.FoamCategories.KRSS.ZeroRowClass
import Canon.Lemmas.Soergel.ConeHomology

/-!
# Reduced homology is unreduced homology with the base variable killed

Let `M` be free on the right and `x` its first variable. In Hochschild degree zero the reduced
homology at a block is the triply graded homology of the cone of `x : M → M`. So it sits in a long
exact sequence with the multiplication by `x` on the unreduced homology.

## Main definitions

* `FurtherTheory.variableCone M i`: the cone of the right action of the variable `i`.
* `FurtherTheory.coneToReduced`: the class of the target component of a cocycle of the cone.

## Main results

* `FurtherTheory.nonempty_coneEquivReduced`: the cone computes the reduced homology.
* `FurtherTheory.exists_reduced_exact`: the long exact sequence.
-/

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers FoamCat

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The right action of a variable, read as a map from the shifted complex. -/
def shiftedXr (i : Fin n) : (M.shift 2 (-1)).carrier →ₗ[k] M.carrier :=
  M.xr i

/-- The right action of a variable as a homomorphism of homological degree one from the shifted
complex. -/
theorem isHom_xr_shift (i : Fin n) : (M.shift 2 (-1)).IsHom M 1 (shiftedXr M i) := by
  refine ⟨fun j => LinearMap.ext fun m => (M.xl_xr_comm_apply j i m).symm, fun j =>
    LinearMap.ext fun m => M.xr_comm_apply i j m, fun a b m hm => ?_⟩
  have h := M.xr_mem i (a - 2) (b - -1) m hm
  rwa [show a - 2 + 2 = a by ring, show b - -1 = b + 1 by ring] at h

/-- The right action of a variable anticommutes with the differentials. -/
theorem d_comp_xr_add (i : Fin n) :
    M.d ∘ₗ shiftedXr M i + shiftedXr M i ∘ₗ (M.shift 2 (-1)).d = 0 := by
  refine LinearMap.ext fun (m : M.carrier) => ?_
  change M.d (M.xr i m) + M.xr i ((((-1 : ℤ).negOnePow : ℤ) : k) • M.d m) = 0
  rw [Int.negOnePow_odd (-1) odd_neg_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_smul, map_neg, M.d_xr_apply, add_neg_cancel]

/-- The cone of the right action of the variable `i`. -/
def variableCone (i : Fin n) : BimoduleComplex k n :=
  cone (M.shift 2 (-1)) M (shiftedXr M i) (isHom_xr_shift M i) (d_comp_xr_add M i)

/-- The component in the shifted complex of an element of the cone. -/
def coneSource (i : Fin n) : (variableCone M i).carrier →ₗ[k] M.carrier :=
  LinearMap.fst k M.carrier M.carrier

/-- The component in the complex itself of an element of the cone. -/
def coneTarget (i : Fin n) : (variableCone M i).carrier →ₗ[k] M.carrier :=
  LinearMap.snd k M.carrier M.carrier

/-- The element of the cone with given components. -/
def conePair (i : Fin n) (u m : M.carrier) : (variableCone M i).carrier :=
  (u, m)

/-- The source component of the differential of the cone. -/
theorem coneSource_d (i : Fin n) (p : (variableCone M i).carrier) :
    coneSource M i ((variableCone M i).d p) = -M.d (coneSource M i p) := by
  change (((-1 : ℤ).negOnePow : ℤ) : k) • M.d (coneSource M i p) = _
  rw [Int.negOnePow_odd (-1) odd_neg_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_smul]

/-- The target component of the differential of the cone. -/
theorem coneTarget_d (i : Fin n) (p : (variableCone M i).carrier) :
    coneTarget M i ((variableCone M i).d p) =
      M.xr i (coneSource M i p) + M.d (coneTarget M i p) :=
  rfl

variable {M}

/-- The common invariants of the cone are the pairs of common invariants. -/
theorem mem_commonInvariants_variableCone_iff {i : Fin n} {p : (variableCone M i).carrier} :
    p ∈ commonInvariants (variableCone M i) ↔
      coneSource M i p ∈ commonInvariants M ∧ coneTarget M i p ∈ commonInvariants M := by
  simp only [commonInvariants, Submodule.mem_iInf, LinearMap.mem_ker]
  rw [← forall_and]
  refine forall_congr' fun j => ?_
  exact Prod.ext_iff

/-- The value on the empty set of a cocycle of Hochschild degree zero is a common invariant. -/
theorem apply_empty_mem_commonInvariants {N : BimoduleComplex k n} {a b : ℤ}
    {φ : Finset (Fin n) → N.carrier} (hφ : φ ∈ N.hochschildCocycle a 0 b) :
    φ ∅ ∈ commonInvariants N := by
  refine (Submodule.mem_iInf _).mpr fun i => LinearMap.mem_ker.mpr ?_
  have h := congrFun (LinearMap.mem_ker.mp hφ.2) {i}
  rw [N.koszulD_apply, Finset.sum_singleton, Finset.erase_singleton, Pi.zero_apply] at h
  simpa [koszulSign, Finset.filter_singleton] using h

/-- A cocycle of Hochschild degree zero of a complex lies in its tridegree and its differential
vanishes. -/
theorem apply_empty_mem_piece_and_d {N : BimoduleComplex k n} {a b : ℤ}
    {φ : Finset (Fin n) → N.carrier} (hφ : φ ∈ N.tripleCocycle a 0 b) :
    φ ∅ ∈ N.piece a b ∧ N.d (φ ∅) = 0 := by
  refine ⟨by simpa using (hφ.1.1 ∅).1, ?_⟩
  have h := hφ.2
  rw [SetLike.mem_coe, Submodule.mem_comap, hochschildCoboundary_zero, Submodule.mem_bot] at h
  simpa using congrFun h ∅

variable (M) (r : ℕ) (hn : 0 < n)

/-- The class, in reduced homology, of the target component of a cocycle of the cone. -/
def coneToReduced (a b : ℤ) :
    ↥((variableCone M ⟨0, hn⟩).tripleCocycle a 0 b) →ₗ[k] ReducedBlockHomology M r a 0 b :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict (blockCycles M r a 0 b)
    (emptyClass M (outsideBlock n r) ∘ₗ LinearMap.codRestrict (commonInvariants M)
      (coneTarget M ⟨0, hn⟩ ∘ₗ LinearMap.proj (∅ : Finset (Fin n)) ∘ₗ
        ((variableCone M ⟨0, hn⟩).tripleCocycle a 0 b).subtype)
      fun φ => (mem_commonInvariants_variableCone_iff.mp
        (apply_empty_mem_commonInvariants φ.2.1)).2)
    fun φ => by
      obtain ⟨hp, hd⟩ := apply_empty_mem_piece_and_d φ.2
      have hinv := mem_commonInvariants_variableCone_iff.mp (apply_empty_mem_commonInvariants φ.2.1)
      refine ⟨⟨emptyClass_mem_hochschildPiece _ hp.2, emptyClass_mem_blockInvariants _⟩, ?_⟩
      change M.hochschildEnd _ ⟨M.d, d_mem_biCentralizer M⟩
        (emptyClass M (outsideBlock n r) ⟨coneTarget M ⟨0, hn⟩ (φ.1 ∅), hinv.2⟩) ∈
          blockMultiples M r
      rw [hochschildEnd_emptyClass]
      have hu : -(coneSource M ⟨0, hn⟩ (φ.1 ∅)) ∈ commonInvariants M := neg_mem hinv.1
      have he : M.d (coneTarget M ⟨0, hn⟩ (φ.1 ∅)) =
          M.xl ⟨0, hn⟩ (-(coneSource M ⟨0, hn⟩ (φ.1 ∅))) := by
        have h : M.xr ⟨0, hn⟩ (coneSource M ⟨0, hn⟩ (φ.1 ∅)) +
            M.d (coneTarget M ⟨0, hn⟩ (φ.1 ∅)) = 0 :=
          (coneTarget_d M _ _).symm.trans
            ((congrArg (coneTarget M ⟨0, hn⟩) hd).trans (map_zero _))
        rw [map_neg, xl_eq_xr_of_mem_commonInvariants hinv.1]
        exact eq_neg_of_add_eq_zero_right h
      refine Submodule.mem_iSup_of_mem ⟨0, hn⟩ (Submodule.mem_iSup_of_mem rfl
        ⟨_, emptyClass_mem_blockInvariants ⟨_, hu⟩, ?_⟩)
      refine (hochschildEnd_emptyClass M _ ⟨M.xl _, xl_mem_biCentralizer M _⟩ ⟨_, hu⟩).trans ?_
      exact congrArg _ (Subtype.ext he.symm)

variable {M r}

/-- Every class of reduced homology comes from a cocycle of the cone. -/
theorem coneToReduced_surjective (hM : M.RightFree) (a b : ℤ) :
    Function.Surjective (coneToReduced M r hn a b) := by
  intro y
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ y
  set m := emptyValue M (outsideBlock n r) z with hmdef
  have hm : m ∈ M.piece a b := emptyValue_mem_piece hz.1.1
  have hm' : m ∈ commonInvariants M := emptyValue_mem_commonInvariants hz.1.2
  obtain ⟨u₀, hu₀, he₀⟩ := exists_emptyValue_eq_xl hn hz.2
  have he : M.d m = M.xl ⟨0, hn⟩ u₀ := by
    rw [← he₀]
    exact (emptyValue_hochschildEnd M _ ⟨M.d, d_mem_biCentralizer M⟩ z).symm
  set u := -(Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a - 2, b + 1) u₀)
  have hu : u ∈ M.piece (a - 2) (b + 1) :=
    neg_mem (Internal.proj_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (a - 2, b + 1) _)
  have hu' : u ∈ commonInvariants M := neg_mem (proj_mem_commonInvariants hu₀ _)
  have hdm : M.xr ⟨0, hn⟩ u + M.d m = 0 := by
    rw [← xl_eq_xr_of_mem_commonInvariants hu', map_neg, ← proj_xl, ← he, proj_d,
      Internal.proj_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
        (i := (a, b + 1 - 1)) (by rwa [add_sub_cancel_right]), neg_add_cancel]
  have hdu : M.d u = 0 := by
    refine injective_xr_of_rightFree hM ⟨0, hn⟩ ?_
    have h := congrArg M.d hdm
    rw [map_add, M.d_d_apply, add_zero, M.d_xr_apply, map_zero] at h
    rwa [map_zero]
  set q := conePair M ⟨0, hn⟩ u m
  have hp : q ∈ (variableCone M ⟨0, hn⟩).piece a b :=
    ⟨show u ∈ M.piece (a - 2) (b - -1) by rwa [sub_neg_eq_add], hm⟩
  have hdq : (variableCone M ⟨0, hn⟩).d q = 0 := by
    refine Prod.ext ((coneSource_d M _ q).trans ?_) hdm
    change -M.d u = 0
    rw [hdu, neg_zero]
  have hC : (Pi.single ∅ q : Finset (Fin n) → (variableCone M ⟨0, hn⟩).carrier) ∈
      (variableCone M ⟨0, hn⟩).tripleCocycle a 0 b := by
    refine ⟨single_mem_hochschildCocycle hp
      (mem_commonInvariants_variableCone_iff.mpr ⟨hu', hm'⟩), ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hochschildCoboundary_zero, Submodule.mem_bot]
    funext I
    rcases eq_or_ne I ∅ with rfl | hI
    · simpa using hdq
    · simp [hI]
  refine ⟨⟨_, hC⟩, congrArg (Submodule.mkQ _) (Subtype.ext ?_)⟩
  refine Eq.trans ?_ (emptyClass_emptyValue hz.1.1 hz.1.2)
  refine congrArg (emptyClass M _) (Subtype.ext ?_)
  change coneTarget M ⟨0, hn⟩ ((Pi.single ∅ q : Finset (Fin n) → _) ∅) = m
  rw [Pi.single_eq_same]
  rfl

/-- The cocycles of the cone without a class in reduced homology are the coboundaries. -/
theorem coneToReduced_eq_zero_iff (hM : M.RightFree) {a b : ℤ}
    (φ : ↥((variableCone M ⟨0, hn⟩).tripleCocycle a 0 b)) :
    coneToReduced M r hn a b φ = 0 ↔
      φ.1 ∈ (variableCone M ⟨0, hn⟩).tripleCoboundary a 0 b := by
  obtain ⟨hp, hd⟩ := apply_empty_mem_piece_and_d φ.2
  have hinv := mem_commonInvariants_variableCone_iff.mp (apply_empty_mem_commonInvariants φ.2.1)
  rw [tripleCoboundary, hochschildCoboundary_zero, bot_sup_eq]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  change emptyClass M (outsideBlock n r) ⟨coneTarget M ⟨0, hn⟩ (φ.1 ∅), hinv.2⟩ ∈
    blockBoundaries M r ↔ _
  constructor
  · intro h
    obtain ⟨w, u, ⟨hw, hw'⟩, ⟨hu, hu'⟩, (he : _ = coneTarget M ⟨0, hn⟩ (φ.1 ∅))⟩ :=
      exists_eq_d_add_xl hn hp.2 hinv.2 h
    have hu1 : -M.d u = (coneSource M ⟨0, hn⟩ (φ.1 ∅)) := by
      refine injective_xr_of_rightFree hM ⟨0, hn⟩ ?_
      have h1 : M.xr ⟨0, hn⟩ (coneSource M ⟨0, hn⟩ (φ.1 ∅)) +
          M.d (coneTarget M ⟨0, hn⟩ (φ.1 ∅)) = 0 :=
        (coneTarget_d M _ _).symm.trans
          ((congrArg (coneTarget M ⟨0, hn⟩) hd).trans (map_zero _))
      rw [← he, map_add, M.d_d_apply, zero_add, xl_eq_xr_of_mem_commonInvariants hu',
        M.d_xr_apply] at h1
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left h1).symm
    set q := conePair M ⟨0, hn⟩ u w
    have hp' : q ∈ (variableCone M ⟨0, hn⟩).piece a (b - 1) :=
      ⟨show u ∈ M.piece (a - 2) (b - 1 - -1) by rwa [sub_neg_eq_add, sub_add_cancel], hw⟩
    have hdq : (variableCone M ⟨0, hn⟩).d q = φ.1 ∅ := by
      refine Prod.ext ((coneSource_d M _ q).trans hu1) ((coneTarget_d M _ q).trans ?_)
      change M.xr ⟨0, hn⟩ u + M.d w = _
      rw [← xl_eq_xr_of_mem_commonInvariants hu', add_comm]
      exact he
    refine ⟨Pi.single ∅ q, single_mem_hochschildCocycle hp'
      (mem_commonInvariants_variableCone_iff.mpr ⟨hu', hw'⟩), ?_⟩
    rw [eq_single_of_mem_hochschildCochain φ.2.1.1]
    funext I
    rcases eq_or_ne I ∅ with rfl | hI
    · simpa using hdq
    · simp [hI]
  · rintro ⟨ψ, hψ, he⟩
    have hψ' := mem_commonInvariants_variableCone_iff.mp (apply_empty_mem_commonInvariants hψ)
    have hx : M.xl ⟨0, hn⟩ (coneSource M ⟨0, hn⟩ (ψ ∅)) ∈ commonInvariants M :=
      mem_commonInvariants_of_biCentralizer M ⟨M.xl _, xl_mem_biCentralizer M _⟩ hψ'.1
    have hw : M.d (coneTarget M ⟨0, hn⟩ (ψ ∅)) ∈ commonInvariants M :=
      mem_commonInvariants_of_biCentralizer M ⟨M.d, d_mem_biCentralizer M⟩ hψ'.2
    have hsum : (⟨coneTarget M ⟨0, hn⟩ (φ.1 ∅), hinv.2⟩ : ↥(commonInvariants M)) =
        ⟨_, hw⟩ + ⟨_, hx⟩ := by
      refine Subtype.ext ?_
      change _ = M.d (coneTarget M ⟨0, hn⟩ (ψ ∅)) + M.xl ⟨0, hn⟩ (coneSource M ⟨0, hn⟩ (ψ ∅))
      rw [xl_eq_xr_of_mem_commonInvariants hψ'.1, add_comm]
      exact (congrArg (coneTarget M ⟨0, hn⟩) (congrFun he ∅)).symm
    rw [hsum, map_add]
    refine Submodule.add_mem_sup ⟨_, emptyClass_mem_blockInvariants ⟨_, hψ'.2⟩,
      hochschildEnd_emptyClass M _ ⟨M.d, d_mem_biCentralizer M⟩ ⟨_, hψ'.2⟩⟩ ?_
    exact Submodule.mem_iSup_of_mem ⟨0, hn⟩ (Submodule.mem_iSup_of_mem rfl
      ⟨_, emptyClass_mem_blockInvariants ⟨_, hψ'.1⟩,
        hochschildEnd_emptyClass M _ ⟨M.xl _, xl_mem_biCentralizer M _⟩ ⟨_, hψ'.1⟩⟩)

/-- In Hochschild degree zero the cone of the first variable computes the reduced homology. -/
theorem nonempty_coneEquivReduced (hM : M.RightFree) (r : ℕ) (a b : ℤ) :
    Nonempty (HHH (variableCone M ⟨0, hn⟩) a 0 b ≃ₗ[k] ReducedBlockHomology M r a 0 b) := by
  have hker : LinearMap.ker (HHH.ofCocycle (variableCone M ⟨0, hn⟩) a 0 b) =
      LinearMap.ker (coneToReduced M r hn a b) := by
    ext φ
    rw [LinearMap.mem_ker, LinearMap.mem_ker, HHH.ofCocycle_eq_zero_iff,
      coneToReduced_eq_zero_iff hn hM]
  exact ⟨((LinearMap.quotKerEquivOfSurjective _ (HHH.ofCocycle_surjective _ a 0 b)).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)).trans
      (LinearMap.quotKerEquivOfSurjective _ (coneToReduced_surjective hn hM a b))⟩

/-- In Hochschild degree zero the reduced homology sits between two copies of the unreduced
homology: `⋯ → HHH (a, b) → Reduced (a, b) → HHH (a - 2, b + 1) → HHH (a, b + 1) → ⋯`, the
last map being the connecting map of the multiplication by the first variable. -/
theorem exists_reduced_exact (hn : 0 < n) (hM : M.RightFree) (r : ℕ) (a : ℤ) :
    ∃ (α : ∀ b, HHH M a 0 b →ₗ[k] ReducedBlockHomology M r a 0 b)
      (β : ∀ b, ReducedBlockHomology M r a 0 b →ₗ[k] HHH (M.shift 2 (-1)) a 0 b)
      (δ : ∀ b, HHH (M.shift 2 (-1)) a 0 b →ₗ[k] HHH M a 0 (b + 1)),
      (∀ b, Function.Exact (α b) (β b)) ∧ (∀ b, Function.Exact (β b) (δ b)) ∧
        ∀ b, Function.Exact (δ b) (α (b + 1)) := by
  obtain ⟨α, β, δ, h1, h2, h3⟩ := HHH.exists_cone_exact (M.shift 2 (-1)) M (shiftedXr M ⟨0, hn⟩)
    (isHom_xr_shift M ⟨0, hn⟩) (d_comp_xr_add M ⟨0, hn⟩) a 0
  let e : ∀ b, HHH (cone (M.shift 2 (-1)) M (shiftedXr M ⟨0, hn⟩) (isHom_xr_shift M ⟨0, hn⟩)
      (d_comp_xr_add M ⟨0, hn⟩)) a 0 b ≃ₗ[k] ReducedBlockHomology M r a 0 b :=
    fun b => (nonempty_coneEquivReduced hn hM r a b).some
  refine ⟨fun b => (e b).toLinearMap ∘ₗ α b, fun b => β b ∘ₗ (e b).symm.toLinearMap, δ,
    fun b => (LinearEquiv.conj_exact_iff_exact _ _ (e b)).mpr (h1 b), fun b y => ?_, fun b y => ?_⟩
  · rw [h2 b y]
    exact ⟨fun ⟨x, hx⟩ => ⟨e b x, (congrArg (β b) ((e b).symm_apply_apply x)).trans hx⟩,
      fun ⟨x, hx⟩ => ⟨(e b).symm x, hx⟩⟩
  · exact ⟨fun h => (h3 b y).mp ((e (b + 1)).injective (h.trans (map_zero (e (b + 1))).symm)),
      fun h => (congrArg (e (b + 1)) ((h3 b y).mpr h)).trans (map_zero (e (b + 1)))⟩

end FurtherTheory

end
