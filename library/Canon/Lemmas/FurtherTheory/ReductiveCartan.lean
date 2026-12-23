import Canon.Lemmas.Lie.ReductiveDecomposition
import Canon.Lie.Reductive
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# Cartan subalgebras of a reductive Lie algebra

Let `L` be a reductive Lie algebra over a field of characteristic zero and `H` a Cartan subalgebra
that is split, that is, `ad h` is triangularisable for every `h` in `H`.  The centre of `L` lies in
`H`, and the part of `H` in the derived algebra is a Cartan subalgebra of that semisimple algebra.
So the theory of the semisimple case passes to `L`.

## Main results

* `LieAlgebra.ReductiveCartan.lie_eq_zero`: `H` is abelian.
* `LieAlgebra.ReductiveCartan.iSup_weightSpace_eq_top`: `L` is the sum of the common eigenspaces
  of `H`.
* `LieAlgebra.ReductiveCartan.exists_smul_eq`: the root spaces are lines.
-/

open LieModule

namespace LieAlgebra.ReductiveCartan

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]

section Basic

variable (H : LieSubalgebra K L)

/-- The part of a subalgebra in the derived algebra. -/
def derivedPart : LieSubalgebra K (derivedSeries K L 1) :=
  H.comap (derivedSeries K L 1).incl

theorem mem_derivedPart {d : derivedSeries K L 1} : d ∈ derivedPart H ↔ (d : L) ∈ H :=
  Iff.rfl

variable {H}

/-- A Cartan subalgebra contains the elements that commute with it. -/
theorem mem_of_forall_lie_eq_zero [H.IsCartanSubalgebra] {x : L}
    (hx : ∀ h : H, ⁅(h : L), x⁆ = 0) : x ∈ H := by
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
    LieSubalgebra.mem_normalizer_iff']
  intro y hy
  rw [hx ⟨y, hy⟩]
  exact zero_mem H

/-- A Cartan subalgebra contains the centre. -/
theorem mem_of_mem_center [H.IsCartanSubalgebra] {z : L} (hz : z ∈ center K L) : z ∈ H :=
  mem_of_forall_lie_eq_zero fun h => (LieModule.mem_maxTrivSubmodule K L L z).1 hz h

/-- A central summand does not matter in a bracket. -/
theorem add_lie_of_mem_center {z : L} (hz : z ∈ center K L) (x y : L) : ⁅z + x, y⁆ = ⁅x, y⁆ := by
  rw [add_lie, ← lie_skew z y, (LieModule.mem_maxTrivSubmodule K L L z).1 hz y, neg_zero, zero_add]

end Basic

variable [CharZero K]

/-- In a reductive Lie algebra every element is the sum of a central one and one of the derived
algebra. -/
theorem exists_center_add (hL : IsReductive K L) (x : L) :
    ∃ z ∈ center K L, ∃ d : derivedSeries K L 1, x = z + d := by
  have := hL.1
  obtain ⟨z, hz, d, hd, rfl⟩ := (LieSubmodule.mem_sup _ _ x).1
    ((isCompl_center_derivedSeries_of_radical_eq_center hL.2).sup_eq_top ▸ LieSubmodule.mem_top x)
  exact ⟨z, hz, ⟨d, hd⟩, rfl⟩

/-- Only zero is central and in the derived algebra. -/
theorem eq_zero_of_mem (hL : IsReductive K L) {x : L}
    (hx : x ∈ center K L) (hx' : x ∈ derivedSeries K L 1) : x = 0 := by
  have := hL.1
  have h := (isCompl_center_derivedSeries_of_radical_eq_center hL.2).inf_eq_bot
  have hmem : x ∈ center K L ⊓ derivedSeries K L 1 := ⟨hx, hx'⟩
  rwa [h, LieSubmodule.mem_bot] at hmem

variable {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-- The part of an element of a Cartan subalgebra in the derived algebra. -/
theorem exists_center_add_of_mem (hL : IsReductive K L) {x : L} (hx : x ∈ H) :
    ∃ z ∈ center K L, ∃ d : derivedPart H, x = z + ((d : derivedSeries K L 1) : L) := by
  obtain ⟨z, hz, d, rfl⟩ := exists_center_add hL x
  have hd : (d : L) ∈ H := by
    have := H.sub_mem hx (mem_of_mem_center hz)
    rwa [add_sub_cancel_left] at this
  exact ⟨z, hz, ⟨d, hd⟩, rfl⟩

/-- The part of a Cartan subalgebra in the derived algebra is a Cartan subalgebra of it. -/
theorem isCartanSubalgebra_derivedPart (hL : IsReductive K L) :
    (derivedPart H).IsCartanSubalgebra where
  nilpotent := by
    let f : derivedPart H →ₗ⁅K⁆ H :=
      { toFun := fun x => ⟨(x : derivedSeries K L 1), x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun {_ _} => rfl }
    exact Function.Injective.lieAlgebra_isNilpotent (f := f) fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun t : H => (t : L)) hxy))
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    rw [mem_derivedPart, ← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
      LieSubalgebra.mem_normalizer_iff]
    intro h hh
    obtain ⟨z, hz, d, rfl⟩ := exists_center_add_of_mem hL hh
    rw [← lie_skew, add_lie_of_mem_center hz, lie_skew]
    exact (LieSubalgebra.mem_normalizer_iff _ x).1 hx d d.2

variable [IsTriangularizable K H L]

omit [CharZero K] [H.IsCartanSubalgebra] in
/-- The part of a split subalgebra in the derived algebra is split. -/
theorem isTriangularizable_derivedPart [FiniteDimensional K L] :
    IsTriangularizable K (derivedPart H) (derivedSeries K L 1) where
  maxGenEigenspace_eq_top x := by
    have h := IsTriangularizable.maxGenEigenspace_eq_top (R := K) (L := H) (M := L)
      ⟨(x : derivedSeries K L 1), x.2⟩
    have hmaps : ∀ y ∈ (derivedSeries K L 1).toSubmodule,
        toEnd K H L ⟨(x : derivedSeries K L 1), x.2⟩ y ∈ (derivedSeries K L 1).toSubmodule :=
      fun y hy => (derivedSeries K L 1).lie_mem hy
    exact Module.End.genEigenspace_restrict_eq_top hmaps h

/-- A split Cartan subalgebra of a reductive Lie algebra is abelian. -/
theorem lie_eq_zero (hL : IsReductive K L) (h h' : H) : ⁅(h : L), (h' : L)⁆ = 0 := by
  have := hL.1
  have := hasTrivialRadical_derivedSeries_of_radical_eq_center hL.2
  have := isCartanSubalgebra_derivedPart hL (H := H)
  have := isTriangularizable_derivedPart (H := H)
  obtain ⟨z, hz, d, hd⟩ := exists_center_add_of_mem hL h.2
  obtain ⟨z', hz', d', hd'⟩ := exists_center_add_of_mem hL h'.2
  rw [hd, hd', add_lie_of_mem_center hz, ← lie_skew, add_lie_of_mem_center hz', lie_skew]
  exact congrArg (fun t : derivedPart H => ((t : derivedSeries K L 1) : L))
    (trivial_lie_zero (derivedPart H) (derivedPart H) d d')

omit [CharZero K] [H.IsCartanSubalgebra] [IsTriangularizable K H L] in
/-- The eigenvalues of a common eigenvector are a linear form. -/
theorem exists_dual {x : L} (hx : ∀ h : H, ∃ c : K, ⁅(h : L), x⁆ = c • x) :
    ∃ χ : Module.Dual K H, ∀ h : H, ⁅(h : L), x⁆ = χ h • x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, fun h => by simp⟩
  choose c hc using hx
  have hinj : ∀ {a b : K}, a • x = b • x → a = b := fun h => smul_left_injective K hx0 h
  exact ⟨{ toFun := c
           map_add' := fun h h' => hinj (by
            rw [← hc, add_smul, ← hc, ← hc, ← add_lie]; rfl)
           map_smul' := fun a h => hinj (by
            rw [← hc, RingHom.id_apply, smul_eq_mul, mul_smul, ← hc, ← smul_lie]; rfl) }, hc⟩

/-- **Root decomposition**: a reductive Lie algebra is the sum of the common eigenspaces of a split
Cartan subalgebra. -/
theorem span_eq_top (hL : IsReductive K L) :
    Submodule.span K {x : L | ∃ χ : Module.Dual K H, ∀ h : H, ⁅(h : L), x⁆ = χ h • x} = ⊤ := by
  have := hL.1
  have := hasTrivialRadical_derivedSeries_of_radical_eq_center hL.2
  have := isCartanSubalgebra_derivedPart hL (H := H)
  have := isTriangularizable_derivedPart (H := H)
  rw [eq_top_iff]
  rintro x -
  obtain ⟨z, hz, d, rfl⟩ := exists_center_add hL x
  refine add_mem (Submodule.subset_span ⟨0, fun h => ?_⟩) ?_
  · rw [(LieModule.mem_maxTrivSubmodule K L L z).1 hz, LinearMap.zero_apply, zero_smul]
  have hd : d ∈ ⨆ χ, rootSpace (derivedPart H) χ := by
    rw [iSup_genWeightSpace_eq_top K (derivedPart H) (derivedSeries K L 1)]
    exact LieSubmodule.mem_top d
  induction hd using LieSubmodule.iSup_induction' with
  | mem χ y hy =>
    refine Submodule.subset_span (exists_dual fun h => ?_)
    obtain ⟨z, hz, d, hd⟩ := exists_center_add_of_mem hL h.2
    refine ⟨χ d, ?_⟩
    rw [hd, add_lie_of_mem_center hz]
    exact congrArg Subtype.val (IsKilling.lie_eq_smul_of_mem_rootSpace hy d)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb

/-- **The root spaces of a reductive Lie algebra are lines.** -/
theorem exists_smul_eq (hL : IsReductive K L) {χ : Module.Dual K H} (hχ : χ ≠ 0) {x y : L}
    (hx0 : x ≠ 0) (hx : ∀ h : H, ⁅(h : L), x⁆ = χ h • x) (hy : ∀ h : H, ⁅(h : L), y⁆ = χ h • y) :
    ∃ c : K, c • x = y := by
  have := hL.1
  have := hasTrivialRadical_derivedSeries_of_radical_eq_center hL.2
  have := isCartanSubalgebra_derivedPart hL (H := H)
  have := isTriangularizable_derivedPart (H := H)
  obtain ⟨h₀, hh₀⟩ := DFunLike.ne_iff.1 hχ
  have hmem : ∀ {v : L}, (∀ h : H, ⁅(h : L), v⁆ = χ h • v) → v ∈ derivedSeries K L 1 :=
    fun {v} hv => by
      have e : v = (χ h₀)⁻¹ • ⁅(h₀ : L), v⁆ := by rw [hv, inv_smul_smul₀ hh₀]
      rw [e]
      exact (derivedSeries K L 1).smul_mem _
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
  let χ' : derivedPart H → K := fun d => χ ⟨(d : derivedSeries K L 1), d.2⟩
  have hroot : ∀ {v : L} (hv : ∀ h : H, ⁅(h : L), v⁆ = χ h • v),
      (⟨v, hmem hv⟩ : derivedSeries K L 1) ∈ rootSpace (derivedPart H) χ' := fun {v} hv =>
    weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).2 fun d =>
      Subtype.ext (hv ⟨(d : derivedSeries K L 1), d.2⟩))
  have hne : rootSpace (derivedPart H) χ' ≠ ⊥ := fun h0 => hx0 <| by
    have h1 := hroot hx
    rw [h0, LieSubmodule.mem_bot] at h1
    exact congrArg Subtype.val h1
  let w : Weight K (derivedPart H) (derivedSeries K L 1) := ⟨χ', hne⟩
  have hw : w.IsNonZero := fun h0 => hh₀ <| by
    obtain ⟨z, hz, d, hd⟩ := exists_center_add_of_mem hL h₀.2
    have h1 : ⁅(h₀ : L), x⁆ = ⁅((d : derivedSeries K L 1) : L), x⁆ := by
      rw [hd, add_lie_of_mem_center hz]
    have h2 : χ' d = 0 := congrFun h0 d
    rw [hx, hx ⟨(d : derivedSeries K L 1), d.2⟩] at h1
    exact (smul_left_injective K hx0 h1).trans h2
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, hroot hx⟩ : rootSpace (derivedPart H) χ')
    (fun h0 => hx0 (congrArg (fun t : rootSpace (derivedPart H) χ' =>
      ((t : derivedSeries K L 1) : L)) h0))).1 (IsKilling.finrank_rootSpace_eq_one w hw)
    ⟨_, hroot hy⟩
  exact ⟨c, congrArg (fun t : rootSpace (derivedPart H) χ' => ((t : derivedSeries K L 1) : L)) hc⟩

end LieAlgebra.ReductiveCartan
