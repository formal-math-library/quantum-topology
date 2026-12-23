import Canon.Lemmas.FurtherTheory.BandInsulator.DirectSum
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Stable equivalence of gapped systems

Two gapped systems have one phase exactly if a homotopy joins their sums with a common system.
-/

noncomputable section

open AltlandZirnbauer

namespace FurtherTheory.BandInsulator

variable {d : ℕ} {σ : LatticeSymmetry d} {A B C D P Q R P' Q' Y Z : GappedSystem σ}

/-- The order of the last two of three summands may be changed. -/
theorem isDirectSum_exchange (h : A.IsDirectSum B R) (hB : B.IsDirectSum P Q)
    (hC : C.IsDirectSum P R) : A.IsDirectSum C Q := by
  obtain ⟨D, hD⟩ := exists_isDirectSum Q R
  refine isDirectSum_swap (isDirectSum_assoc (isDirectSum_swap (isDirectSum_assoc h hB hD)) hD ?_)
  exact isDirectSum_swap hC

/-- A system is homotopic to itself. -/
theorem homotopic_refl (P : GappedSystem σ) : P.Homotopic P :=
  ⟨P.system, fun _ => P.hamiltonian, continuous_const, rfl, rfl⟩

/-- A homotopy joins two systems after augmentation by a common one. -/
def StablyHomotopic (P Q : GappedSystem σ) : Prop :=
  ∃ Y A B : GappedSystem σ, A.IsDirectSum P Y ∧ B.IsDirectSum Q Y ∧ A.Homotopic B

namespace StablyHomotopic

/-- Homotopic systems are stably homotopic. -/
theorem of_homotopic (h : P.Homotopic Q) : StablyHomotopic P Q := by
  obtain ⟨Y, -⟩ := exists_subsingleton_space σ
  obtain ⟨A, hA⟩ := exists_isDirectSum P Y
  obtain ⟨B, hAB, hB⟩ := exists_homotopic_sum hA h
  exact ⟨Y, A, B, hA, hB, hAB⟩

/-- Two direct sums of the same systems are stably homotopic. -/
theorem of_isDirectSum (h : A.IsDirectSum P Q) (h' : B.IsDirectSum P Q) : StablyHomotopic A B := by
  obtain ⟨Z, hZ⟩ := exists_subsingleton_space σ
  exact ⟨Z, A, A, isDirectSum_self hZ A, isDirectSum_unique hZ h h', homotopic_refl A⟩

/-- The relation is symmetric. -/
theorem symm (h : StablyHomotopic P Q) : StablyHomotopic Q P := by
  obtain ⟨Y, A, B, hA, hB, h⟩ := h
  exact ⟨Y, B, A, hB, hA, homotopic_symm h⟩

/-- The relation is transitive. -/
theorem trans (h : StablyHomotopic P Q) (h' : StablyHomotopic Q R) : StablyHomotopic P R := by
  obtain ⟨Y, A, B, hA, hB, h⟩ := h
  obtain ⟨Y', C, D, hC, hD, h'⟩ := h'
  obtain ⟨W, hW⟩ := exists_isDirectSum Y Y'
  obtain ⟨A', hA'⟩ := exists_isDirectSum A Y'
  obtain ⟨B', hAB, hB'⟩ := exists_homotopic_sum hA' h
  obtain ⟨D', hBD, hD'⟩ := exists_homotopic_sum (isDirectSum_exchange hB' hB hC) h'
  exact ⟨W, A', D', isDirectSum_assoc hA' hA hW, isDirectSum_assoc hD' hD (isDirectSum_swap hW),
    homotopic_trans hAB hBD⟩

/-- The relation respects direct sums. -/
theorem sum (h : StablyHomotopic P P') (hA : A.IsDirectSum P Q) (hB : B.IsDirectSum P' Q) :
    StablyHomotopic A B := by
  obtain ⟨Y, C, D, hC, hD, h⟩ := h
  obtain ⟨C', hC'⟩ := exists_isDirectSum C Q
  obtain ⟨D', hCD, hD'⟩ := exists_homotopic_sum hC' h
  exact ⟨Y, C', D', isDirectSum_exchange hC' hC hA, isDirectSum_exchange hD' hD hB, hCD⟩

/-- A common summand may be cancelled. -/
theorem cancel (hA : A.IsDirectSum P Q) (hB : B.IsDirectSum P' Q) (h : StablyHomotopic A B) :
    StablyHomotopic P P' := by
  obtain ⟨Y, C, D, hC, hD, h⟩ := h
  obtain ⟨W, hW⟩ := exists_isDirectSum Q Y
  exact ⟨W, C, D, isDirectSum_assoc hC hA hW, isDirectSum_assoc hD hB hW, h⟩

end StablyHomotopic

variable (σ) in
/-- Stable homotopy as an equivalence relation. -/
def stableSetoid : Setoid (GappedSystem σ) :=
  ⟨StablyHomotopic, fun P => .of_homotopic (homotopic_refl P), .symm, .trans⟩

variable (σ) in
/-- The classes of gapped systems up to stable homotopy. -/
def StableClass : Type 1 := Quotient (stableSetoid σ)

/-- The class of a system. -/
def StableClass.mk (P : GappedSystem σ) : StableClass σ := Quotient.mk (stableSetoid σ) P

/-- Systems with one class are stably homotopic. -/
theorem StableClass.mk_eq_mk_iff : StableClass.mk P = StableClass.mk Q ↔ StablyHomotopic P Q :=
  Quotient.eq (r := stableSetoid σ)

/-- A chosen direct sum. -/
def chosenSum (P Q : GappedSystem σ) : GappedSystem σ := (exists_isDirectSum P Q).choose

/-- It is a direct sum. -/
theorem chosenSum_spec (P Q : GappedSystem σ) : (chosenSum P Q).IsDirectSum P Q :=
  (exists_isDirectSum P Q).choose_spec

instance : Add (StableClass σ) :=
  ⟨Quotient.map₂ chosenSum fun P P' hP Q Q' hQ =>
    StablyHomotopic.trans (hP.sum (chosenSum_spec P Q) (chosenSum_spec P' Q))
      (StablyHomotopic.sum hQ (isDirectSum_swap (chosenSum_spec P' Q))
        (isDirectSum_swap (chosenSum_spec P' Q')))⟩

/-- The class of a direct sum is the sum of the classes. -/
theorem StableClass.mk_sum (h : A.IsDirectSum P Q) :
    StableClass.mk A = StableClass.mk P + StableClass.mk Q :=
  mk_eq_mk_iff.2 (.of_isDirectSum h (chosenSum_spec P Q))

instance : Zero (StableClass σ) := ⟨StableClass.mk (exists_subsingleton_space σ).choose⟩

instance : AddCancelCommMonoid (StableClass σ) where
  add_assoc := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨R⟩
    exact StableClass.mk_sum (isDirectSum_assoc (chosenSum_spec (chosenSum P Q) R)
      (chosenSum_spec P Q) (chosenSum_spec Q R))
  add_comm := by
    rintro ⟨P⟩ ⟨Q⟩
    exact StableClass.mk_sum (isDirectSum_swap (chosenSum_spec P Q))
  zero_add := by
    rintro ⟨P⟩
    exact (StableClass.mk_sum (isDirectSum_swap
      (isDirectSum_self (exists_subsingleton_space σ).choose_spec P))).symm
  add_zero := by
    rintro ⟨P⟩
    exact (StableClass.mk_sum (isDirectSum_self (exists_subsingleton_space σ).choose_spec P)).symm
  nsmul := nsmulRec
  add_left_cancel := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨R⟩ h
    exact StableClass.mk_eq_mk_iff.2 (.cancel (isDirectSum_swap (chosenSum_spec P Q))
      (isDirectSum_swap (chosenSum_spec P R)) (StableClass.mk_eq_mk_iff.1 h))

variable (σ) in
/-- A phase as a difference of stable classes. -/
def phaseToClasses : PhaseGroup σ →+ Algebra.GrothendieckAddGroup (StableClass σ) :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun P => Algebra.GrothendieckAddGroup.of (StableClass.mk P)) <| by
    rw [AddSubgroup.closure_le]
    rintro a (⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩)
    · simp [StableClass.mk_eq_mk_iff.2 (.of_homotopic h)]
    · simp [StableClass.mk_sum h]

/-- Homotopic systems have one phase. -/
theorem phase_mk_eq_of_homotopic (h : P.Homotopic Q) :
    PhaseGroup.mk P = PhaseGroup.mk Q :=
  QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure (.inl ⟨P, Q, h, rfl⟩))

/-- The phase of a direct sum is the sum of the phases. -/
theorem phase_mk_sum (h : A.IsDirectSum P Q) :
    PhaseGroup.mk A = PhaseGroup.mk P + PhaseGroup.mk Q :=
  QuotientAddGroup.eq_iff_sub_mem.2 <| by
    rw [← sub_sub]
    exact AddSubgroup.subset_closure (.inr ⟨A, P, Q, h, rfl⟩)

/-- **Stable equivalence**: two systems have one phase exactly if a homotopy joins them after
augmentation by a common system. -/
theorem phase_mk_eq_mk_iff :
    PhaseGroup.mk P = PhaseGroup.mk Q ↔
      ∃ Y A B : GappedSystem σ, A.IsDirectSum P Y ∧ B.IsDirectSum Q Y ∧ A.Homotopic B := by
  refine ⟨fun h => StableClass.mk_eq_mk_iff.1 (Algebra.GrothendieckAddGroup.of_injective ?_),
    fun ⟨Y, A, B, hA, hB, h⟩ => add_right_cancel (b := PhaseGroup.mk Y) ?_⟩
  · have hφ : ∀ R, phaseToClasses σ (PhaseGroup.mk R) =
        Algebra.GrothendieckAddGroup.of (StableClass.mk R) := fun R =>
      FreeAbelianGroup.lift_apply_of _ _
    rw [← hφ, ← hφ, h]
  · rw [← phase_mk_sum hA, ← phase_mk_sum hB, phase_mk_eq_of_homotopic h]

/-- **Phases are differences** of systems. -/
theorem exists_eq_phase_sub (a : PhaseGroup σ) :
    ∃ P Q : GappedSystem σ, a = PhaseGroup.mk P - PhaseGroup.mk Q := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  induction a using FreeAbelianGroup.induction_on with
  | zero =>
    obtain ⟨Z, -⟩ := exists_subsingleton_space σ
    exact ⟨Z, Z, (sub_self _).symm⟩
  | of P =>
    obtain ⟨A, hA⟩ := exists_isDirectSum P P
    exact ⟨A, P, by rw [phase_mk_sum hA, add_sub_cancel_right]; rfl⟩
  | neg P _ =>
    obtain ⟨A, hA⟩ := exists_isDirectSum P P
    exact ⟨P, A, by rw [phase_mk_sum hA, sub_add_cancel_left]; rfl⟩
  | add a b ha hb =>
    obtain ⟨P, Q, ha⟩ := ha
    obtain ⟨P', Q', hb⟩ := hb
    obtain ⟨A, hA⟩ := exists_isDirectSum P P'
    obtain ⟨B, hB⟩ := exists_isDirectSum Q Q'
    refine ⟨A, B, (congrArg₂ (· + ·) ha hb).trans ?_⟩
    rw [phase_mk_sum hA, phase_mk_sum hB]
    abel

variable (σ) in
/-- **The group of phases is a Grothendieck group**: that of the monoid of gapped systems up to
stable homotopy, whose addition is the direct sum. -/
theorem exists_phaseGroup_addEquiv :
    ∃ e : PhaseGroup σ ≃+ Algebra.GrothendieckAddGroup (StableClass σ),
      ∀ P, e (PhaseGroup.mk P) = .of (StableClass.mk P) := by
  have hφ (P) : phaseToClasses σ (PhaseGroup.mk P) = .of (StableClass.mk P) :=
    FreeAbelianGroup.lift_apply_of _ _
  refine ⟨.ofBijective (phaseToClasses σ) ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_,
    fun x => ?_⟩, hφ⟩
  · obtain ⟨P, Q, rfl⟩ := exists_eq_phase_sub a
    rw [map_sub, sub_eq_zero, hφ, hφ] at ha
    exact sub_eq_zero.2 (phase_mk_eq_mk_iff.2
      (StableClass.mk_eq_mk_iff.1 (Algebra.GrothendieckAddGroup.of_injective ha)))
  · induction x using AddLocalization.ind with | H y => ?_
    obtain ⟨⟨P⟩, ⟨Q⟩, -⟩ := y
    refine ⟨PhaseGroup.mk P - PhaseGroup.mk Q, ?_⟩
    rw [map_sub, hφ, hφ]
    exact (Algebra.GrothendieckAddGroup.mk_sub_mk _ _ 0 0).trans (by simp; rfl)

/-- **Isomorphic systems have one phase**: an isometry carries the representation and the
Hamiltonian of one to those of the other and has a continuous Bloch symbol. -/
theorem phase_mk_eq_of_equiv (u : P.system.space ≃ₗᵢ[ℂ] Q.system.space)
    (hu : ∀ g v, u (P.system.rep g v) = Q.system.rep g (u v))
    (hH : ∀ v, u (P.hamiltonian.op v) = Q.hamiltonian.op (u v))
    (hU : ∃ U, σ.HasBlochSymbol 1
      (fun f => Q.system.frame (u (Function.invFun P.system.frame (P.system.projOp f)))) U) :
    PhaseGroup.mk P = PhaseGroup.mk Q := by
  obtain ⟨Z, hZ⟩ := exists_subsingleton_space σ
  have h₀ : PhaseGroup.mk Z = 0 := by simpa using phase_mk_sum (isDirectSum_self hZ Z)
  simpa [h₀] using phase_mk_sum ((isDirectSum_iff_isometry hZ).2 ⟨u, hu, hH, hU⟩)

end FurtherTheory.BandInsulator
