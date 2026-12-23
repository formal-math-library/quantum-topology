import Canon.Lemmas.FurtherTheory.BandInsulator.OddSystems
import Canon.Lemmas.FurtherTheory.BandInsulator.PointSystems
import Canon.Lemmas.FurtherTheory.BandInsulator.StableEquivalence
import Canon.Lemmas.KTheory.Monodromy

/-!
# The levels of a phase

The numbers of levels above and below zero at a momentum are additive on phases.  Over one momentum
and without symmetry they classify the phases.
-/

noncomputable section

open KTheory Matrix AltlandZirnbauer

namespace FurtherTheory.BandInsulator

/-- The dimension of an eigenspace of an involution. -/
theorem finrank_eigenspace_involution {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {η : V →ₗ[ℂ] V} (hη : ∀ v, η (η v) = v) (s : ℤˣ) :
    (Module.finrank ℂ (Module.End.eigenspace η ((s : ℤ) : ℂ)) : ℂ) =
      2⁻¹ * (Module.finrank ℂ V + (s : ℤ) * LinearMap.trace ℂ V η) := by
  have hs : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have h : LinearMap.IsProj (Module.End.eigenspace η ((s : ℤ) : ℂ))
      ((2⁻¹ : ℂ) • (LinearMap.id + ((s : ℤ) : ℂ) • η)) := by
    refine ⟨fun v => Module.End.mem_eigenspace_iff.2 ?_, fun v hv => ?_⟩
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
        hη, smul_smul, smul_add, mul_left_comm _ (2⁻¹ : ℂ), hs]
      module
    · have := Module.End.mem_eigenspace_iff.1 hv
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, this, smul_smul, hs]
      module
  rw [← h.trace, map_smul, map_add, map_smul, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]

section Levels

variable {τ : EquivariantTwist} {A P Q : GradedTwistedBundle τ (.trivial τ)}

/-- The number of levels of sign `s` of a graded bundle over a point. -/
def levelCount (P : GradedTwistedBundle τ (.trivial τ)) (x : τ.space) (s : ℤˣ) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (P.grading.toFun x) ((s : ℤ) : ℂ))

/-- The number of levels by traces. -/
theorem levelCount_eq (P : GradedTwistedBundle τ (.trivial τ)) (x : τ.space) (s : ℤˣ) :
    (levelCount P x s : ℂ) = 2⁻¹ * (Module.finrank ℂ (P.toTwistedBundle.bundle.E x) +
      (s : ℤ) * LinearMap.trace ℂ _ (P.grading.toFun x)) :=
  have := Monodromy.finite_fibre P.toTwistedBundle.bundle x
  finrank_eigenspace_involution (P.grading.toFun_toFun x) s

/-- Isomorphic graded bundles have the same levels. -/
theorem levelCount_iso (h : P.Iso Q) (x : τ.space) (s : ℤˣ) :
    levelCount P x s = levelCount Q x s := by
  obtain ⟨f, -, hf⟩ := h
  have e : (f x).conj (P.grading.toFun x) = Q.grading.toFun x := LinearMap.ext fun v => by
    rw [LinearEquiv.conj_apply_apply, hf, (f x).apply_symm_apply]
  refine Nat.cast_injective (R := ℂ) ?_
  rw [levelCount_eq, levelCount_eq, (f x).finrank_eq, ← e, LinearMap.trace_conj']

/-- The levels of a direct sum are those of the summands. -/
theorem levelCount_sum (h : A.IsDirectSum P Q) (x : τ.space) (s : ℤˣ) :
    levelCount A x s = levelCount P x s + levelCount Q x s := by
  obtain ⟨f, -, hf, -⟩ := h
  have := Monodromy.finite_fibre P.toTwistedBundle.bundle x
  have := Monodromy.finite_fibre Q.toTwistedBundle.bundle x
  have e : (f x).conj (A.grading.toFun x) =
      (P.grading.toFun x).prodMap (Q.grading.toFun x) := LinearMap.ext fun v => by
    rw [LinearEquiv.conj_apply_apply, hf, (f x).apply_symm_apply]
    rfl
  refine Nat.cast_injective (R := ℂ) ?_
  rw [Nat.cast_add, levelCount_eq, levelCount_eq, levelCount_eq, (f x).finrank_eq,
    Module.finrank_prod, ← LinearMap.trace_conj' _ (f x), e, LinearMap.trace_prodMap']
  push_cast
  ring

end Levels

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The numbers of levels above and below zero at a momentum. -/
def phaseLevels (χ : σ.twist.space) : PhaseGroup σ →+ ℤ × ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun P =>
    ((levelCount P.bandGraded χ 1 : ℤ), (levelCount P.bandGraded χ (-1) : ℤ))) <| by
    rw [AddSubgroup.closure_le]
    rintro a (⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) <;>
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    · have h' := bandGraded_iso_of_homotopic h
      rw [levelCount_iso h', levelCount_iso h', sub_self]
    · have h' := bandGraded_isDirectSum h
      rw [levelCount_sum h', levelCount_sum h']
      ext <;> simp

/-- The levels of the phase of a system. -/
theorem phaseLevels_mk (χ : σ.twist.space) (P : GappedSystem σ) :
    phaseLevels χ (PhaseGroup.mk P) =
      ((levelCount P.bandGraded χ 1 : ℤ), (levelCount P.bandGraded χ (-1) : ℤ)) :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The levels of the phase of a system by its Bloch transform. -/
theorem phaseLevels_of_isBlochTransform {P : GappedSystem σ}
    {T : GradedTwistedBundle σ.twist (.trivial _)}
    (hT : P.IsBlochTransform T) (χ : σ.twist.space) : phaseLevels χ (PhaseGroup.mk P) =
      ((Module.finrank ℂ (Module.End.eigenspace (T.grading.toFun χ) 1) : ℤ),
        (Module.finrank ℂ (Module.End.eigenspace (T.grading.toFun χ) (-1)) : ℤ)) := by
  have h := P.iso_of_isBlochTransform hT
  have e : (((1 : ℤˣ) : ℤ) : ℂ) = 1 ∧ (((-1 : ℤˣ) : ℤ) : ℂ) = -1 := by simp
  rw [phaseLevels_mk, ← levelCount_iso h, ← levelCount_iso h, levelCount, levelCount, e.1, e.2]

/-- The projection onto the levels of sign `s`. -/
def levelProj (P : GappedSystem σ) (s : ℤˣ) (χ : σ.twist.space) :
    Matrix (Fin P.system.rank) (Fin P.system.rank) ℂ :=
  (2⁻¹ : ℂ) • (P.system.bandFrame.P χ + ((s : ℤ) : ℂ) • P.hamiltonian.sign χ)

/-- Its trace is the number of levels. -/
theorem trace_levelProj (P : GappedSystem σ) (s : ℤˣ) (χ : σ.twist.space) :
    (levelProj P s χ).trace = levelCount P.bandGraded χ s := by
  have h : (Module.finrank ℂ (P.bandGraded.toTwistedBundle.bundle.E χ) : ℂ) =
      (P.system.bandFrame.P χ).trace := by
    have hp : IsIdempotentElem (P.system.bandFrame.P χ).toLin' :=
      (Matrix.toLin'_mul _ _).symm.trans (congrArg _ (P.system.bandFrame.idem χ))
    rw [← Matrix.trace_toLin'_eq]
    exact ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hp).trace.symm
  rw [levelCount_eq, h, trace_bandGraded, levelProj, trace_smul, trace_add, trace_smul, smul_eq_mul,
    smul_eq_mul]

/-- Two pairs of orthogonal projections of the same ranks are carried to one another by a partial
isometry. -/
theorem exists_matching {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {L : ℤˣ → Matrix n n ℂ} {M : ℤˣ → Matrix m m ℂ} (hL : ∀ s, (L s).IsHermitian)
    (hM : ∀ s, (M s).IsHermitian) (hLL : ∀ s, L s * L s = L s) (hMM : ∀ s, M s * M s = M s)
    (hL0 : L 1 * L (-1) = 0) (hM0 : M 1 * M (-1) = 0) (ht : ∀ s, (L s).trace = (M s).trace) :
    ∃ X : Matrix m n ℂ, Xᴴ * X = L 1 + L (-1) ∧ X * Xᴴ = M 1 + M (-1) ∧
      X * (L 1 + L (-1)) = X ∧ ∀ s, X * L s = M s * X := by
  have h : ∀ s, ∃ (k : ℕ) (W : Matrix n (Fin k) ℂ) (V : Matrix m (Fin k) ℂ),
      Wᴴ * W = 1 ∧ W * Wᴴ = L s ∧ Vᴴ * V = 1 ∧ V * Vᴴ = M s := fun s => by
    obtain ⟨k, W, hW, hWL⟩ := FreeFermion.Point.exists_isometry (hL s) (hLL s)
    obtain ⟨V, hV, hVM⟩ := Spinors.exists_isometry_of_isIdempotentElem (hM s) (hMM s) (N := k) <| by
      rw [← ht, ← hWL, trace_mul_comm, hW, trace_one, Fintype.card_fin]
    exact ⟨k, W, V, hW, hWL, hV, hVM⟩
  obtain ⟨k, W, V, hW, hWL, hV, hVM⟩ := h 1
  obtain ⟨l, W', V', hW', hWL', hV', hVM'⟩ := h (-1)
  have key : ∀ {a : Type} [Fintype a] [DecidableEq a] {T : Matrix a (Fin k) ℂ}
      {T' : Matrix a (Fin l) ℂ}, Tᴴ * T = 1 → T'ᴴ * T' = 1 → T * Tᴴ * (T' * T'ᴴ) = 0 →
      Tᴴ * T' = 0 ∧ T'ᴴ * T = 0 := by
    intro a _ _ T T' h₁ h₂ h₃
    have h₄ : Tᴴ * T' = 0 := calc
      Tᴴ * T' = Tᴴ * T * Tᴴ * T' * (T'ᴴ * T') := by rw [h₁, h₂, Matrix.one_mul, Matrix.mul_one]
      _ = Tᴴ * (T * Tᴴ * (T' * T'ᴴ)) * T' := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h₃, Matrix.mul_zero, Matrix.zero_mul]
    exact ⟨h₄, by simpa using congrArg conjTranspose h₄⟩
  obtain ⟨o₁, o₂⟩ := key hW hW' (by rw [hWL, hWL', hL0])
  obtain ⟨o₃, o₄⟩ := key hV hV' (by rw [hVM, hVM', hM0])
  have r : ∀ {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {T : Matrix a b ℂ}
      {T' : Matrix a c ℂ} {D : Matrix b c ℂ}, Tᴴ * T' = D → ∀ {e : Type} [Fintype e]
      (X : Matrix c e ℂ), Tᴴ * (T' * X) = D * X := fun h _ _ X => by rw [← Matrix.mul_assoc, h]
  refine ⟨V * Wᴴ + V' * W'ᴴ, ?_, ?_, ?_, fun s => ?_⟩
  · simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc, r hV, r hV', r o₃, r o₄, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, hWL, hWL']
  · simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc, r hW, r hW', r o₁, r o₂, Matrix.one_mul, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, hVM, hVM']
  · rw [← hWL, ← hWL']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, r hW, r hW', r o₁, r o₂,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · rw [← hWL, ← hVM]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, r hW, r hV, r o₂, r o₃,
        Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    · rw [← hWL', ← hVM']
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, r hW', r hV', r o₁, r o₄,
        Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add]

/-- The products of the projections onto the levels of a system. -/
theorem levelProj_mul (P : GappedSystem σ) (s t : ℤˣ) (χ : σ.twist.space) :
    levelProj P s χ * levelProj P t χ = if s = t then levelProj P s χ else 0 := by
  have h := P.hamiltonian.isSign_sign
  have e : levelProj P s χ * levelProj P t χ = (2⁻¹ * 2⁻¹ : ℂ) •
      ((1 + ((s : ℤ) : ℂ) * ((t : ℤ) : ℂ)) • P.system.bandFrame.P χ +
        (((s : ℤ) : ℂ) + ((t : ℤ) : ℂ)) • P.hamiltonian.sign χ) := by
    simp only [levelProj, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, P.system.bandFrame.idem, h.odd.proj_mul, h.odd.mul_proj, h.sq]
    module
  rw [e]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
  · simp only [levelProj, if_true, Units.val_one, Int.cast_one]
    module
  · rw [if_neg (by decide)]
    simp
  · rw [if_neg (by decide)]
    simp
  · simp only [levelProj, if_true, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    module

/-- The projections onto the levels are Hermitian. -/
theorem isHermitian_levelProj (P : GappedSystem σ) (s : ℤˣ) (χ : σ.twist.space) :
    (levelProj P s χ).IsHermitian := by
  have h := (P.hamiltonian.isSign_sign.herm χ).eq
  have h' := (P.system.bandFrame.herm χ).eq
  rw [IsHermitian, levelProj, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, h, h']
  simp

/-- The projections onto the levels add up to the projection onto the band. -/
theorem levelProj_add (P : GappedSystem σ) (χ : σ.twist.space) :
    levelProj P 1 χ + levelProj P (-1) χ = P.system.projMatrix χ := by
  show _ = P.system.bandFrame.P χ
  simp only [levelProj, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  module

/-- The sign of a flat Hamiltonian is its field. -/
theorem sign_eq_field {S : LatticeSystem σ} {F : S.Hamiltonian} (hF : ∀ v, F.op (F.op v) = v) :
    F.sign = F.field :=
  BandFrame.IsSign.flatField_eq ⟨F.isGapped_field.odd, F.isGapped_field.herm, field_sq_of_op hF⟩

open scoped ComplexOrder in
/-- **Only the empty system has phase zero.** -/
theorem phase_mk_eq_zero_iff {P : GappedSystem σ} :
    PhaseGroup.mk P = 0 ↔ Subsingleton P.system.space := by
  refine ⟨fun h => ?_, fun h => by simpa using phase_mk_sum (isDirectSum_self h P)⟩
  have ht : ∀ χ : σ.twist.space, Matrix.trace (P.system.projMatrix χ) = 0 := fun χ => by
    have e := phaseLevels_mk χ P
    rw [h, map_zero] at e
    rw [← levelProj_add, trace_add, trace_levelProj, trace_levelProj,
      Nat.cast_eq_zero.1 (congrArg Prod.fst e).symm, Nat.cast_eq_zero.1 (congrArg Prod.snd e).symm,
      Nat.cast_zero, add_zero]
  have hp : ∀ χ, P.system.projMatrix χ = 0 := fun χ =>
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 <| by
      rw [(P.system.projMatrix_herm χ).eq, P.system.projMatrix_idem]
      exact ht χ
  refine ⟨fun v w => P.system.frame.injective ?_⟩
  have hf : ∀ v, P.system.frame v = 0 := fun v => by
    rw [← P.system.projOp_frame, P.system.projOp_eq, LatticeSymmetry.mulOp_eq_zero hp]
    rfl
  rw [hf, hf]

section Point

variable {σ : LatticeSymmetry 0} [Subsingleton σ.sym]

/-- Flat systems over one momentum and without symmetry with the same levels are isomorphic. -/
theorem isDirectSum_of_levels {P Q Z : GappedSystem σ} (hZ : Subsingleton Z.system.space)
    (hP : ∀ v, P.hamiltonian.op (P.hamiltonian.op v) = v)
    (hQ : ∀ v, Q.hamiltonian.op (Q.hamiltonian.op v) = v) (χ : σ.twist.space)
    (h : ∀ s, levelCount P.bandGraded χ s = levelCount Q.bandGraded χ s) : P.IsDirectSum Q Z := by
  obtain ⟨X, hX, hX', hXp, hXL⟩ := exists_matching (L := fun s => levelProj P s χ)
    (M := fun s => levelProj Q s χ) (fun s => isHermitian_levelProj P s χ)
    (fun s => isHermitian_levelProj Q s χ) (fun s => by simp [levelProj_mul])
    (fun s => by simp [levelProj_mul]) (by rw [levelProj_mul, if_neg (by decide)])
    (by rw [levelProj_mul, if_neg (by decide)]) fun s => by
      rw [trace_levelProj, trace_levelProj, h]
  have hs : ∀ R : GappedSystem σ,
      levelProj R 1 χ - levelProj R (-1) χ = R.hamiltonian.sign χ := fun R => by
      simp only [levelProj, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      module
  have hχ : ∀ ξ : σ.twist.space, ξ = χ := fun ξ =>
    DFunLike.ext (F := σ.Torus) ξ χ fun n => by
      rw [Subsingleton.elim n 1]
      exact (MonoidHom.map_one (ξ : _ →* Circle)).trans (MonoidHom.map_one (χ : _ →* Circle)).symm
  have hXq : (levelProj Q 1 χ + levelProj Q (-1) χ) * X = X := by
    rw [Matrix.add_mul, ← hXL, ← hXL, ← Matrix.mul_add, hXp]
  rw [levelProj_add] at hX hX' hXp hXq
  refine isDirectSum_of_isometry hZ (W := fun _ => X)
    ⟨⟨continuous_const, fun ξ => ?_, fun ξ => ?_, fun e ξ => ?_⟩, fun ξ => ?_⟩ (fun ξ => ?_)
    fun ξ => ?_
  all_goals rw [hχ ξ]
  · exact hXq
  · exact hXp
  · obtain ⟨z, rfl⟩ : e ∈ σ.twist.extension.ext.inl.range := by
      rw [σ.twist.extension.ext.range_inl_eq_ker_rightHom]
      exact Subsingleton.elim (α := σ.sym) _ _
    have hr : σ.twist.extension.ext.rightHom (σ.twist.extension.ext.inl z) = 1 :=
      σ.twist.extension.ext.rightHom_inl z
    rw [BandFrame.inl, BandFrame.inl, EquivariantTwist.antiFlag, hr, map_one]
    simp only [show decide ((1 : ℤˣ) = -1) = false from rfl, FreeFermion.cj_false, Matrix.smul_mul,
      Matrix.mul_smul]
    exact congrArg _ (hXq.trans hXp.symm)
  · rw [← sign_eq_field hP, ← sign_eq_field hQ, ← hs, ← hs, Matrix.mul_sub, Matrix.sub_mul, hXL, hXL]
  · exact hX
  · exact hX'

/-- **Over one momentum and without symmetry systems with the same levels have one phase.** -/
theorem phase_mk_eq_of_levels {P Q : GappedSystem σ} (χ : σ.twist.space)
    (h : phaseLevels χ (PhaseGroup.mk P) = phaseLevels χ (PhaseGroup.mk Q)) :
    PhaseGroup.mk P = PhaseGroup.mk Q := by
  obtain ⟨F, hF, -, -, hPF⟩ := exists_flattening P
  obtain ⟨G, hG, -, -, hQG⟩ := exists_flattening Q
  obtain ⟨Z, hZ⟩ := exists_subsingleton_space σ
  rw [phase_mk_eq_of_homotopic hPF, phase_mk_eq_of_homotopic hQG] at h ⊢
  rw [phaseLevels_mk, phaseLevels_mk, Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj] at h
  have e := isDirectSum_of_levels (P := ⟨P.system, F⟩) (Q := ⟨Q.system, G⟩) hZ hF hG χ fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [h.1, h.2]
  have hZ0 : PhaseGroup.mk Z = 0 := by
    have := phase_mk_sum (isDirectSum_self hZ Z)
    simpa using this
  rw [phase_mk_sum e, hZ0, add_zero]

/-- The levels of a single level at height `±1`. -/
theorem levelCount_level (s t : ℤˣ) (χ : σ.twist.space) :
    levelCount (level σ (r := ((s : ℤ) : ℝ)) (by simp)).bandGraded χ t = if s = t then 1 else 0 := by
  have : Subsingleton σ.twist.sym := ‹Subsingleton σ.sym›
  have hr : ((s : ℤ) : ℝ) ≠ 0 := by simp
  have hh := isGapped_levelBand σ.twist hr
  have h : (level σ hr).hamiltonian.sign = fun _ => (((s : ℤ) : ℝ) : ℂ) • 1 :=
    (BandFrame.sign_hamiltonianOf _).trans
      (BandFrame.IsSign.flatField_eq ⟨hh.odd, hh.herm, fun _ => by simp [levelBand, smul_smul]⟩)
  have h1 : (1 : Matrix (Fin (level σ hr).system.rank) (Fin (level σ hr).system.rank) ℂ).trace =
      1 := by
    rw [trace_one, Fintype.card_fin]
    exact Nat.cast_one
  have hp : ((level σ hr).system.bandFrame.P χ).trace = 1 :=
    (congrArg Matrix.trace (BandFrame.latticeSystem_projMatrix (levelBand σ.twist) χ)).trans h1
  refine Nat.cast_injective (R := ℂ) ?_
  rw [← trace_levelProj, levelProj, trace_smul, trace_add, trace_smul, hp, h, trace_smul, h1]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    norm_num

/-- **Over one momentum and without symmetry the phases are pairs of integers**, the numbers of
levels above and below zero. -/
theorem bijective_phaseLevels (χ : σ.twist.space) : Function.Bijective (phaseLevels χ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun n => ?_⟩
  · obtain ⟨P, Q, rfl⟩ := exists_eq_phase_sub a
    rw [map_sub, sub_eq_zero] at ha
    exact sub_eq_zero.2 (phase_mk_eq_of_levels χ ha)
  · refine ⟨n.1 • PhaseGroup.mk (level σ (r := (((1 : ℤˣ) : ℤ) : ℝ)) (by simp)) +
      n.2 • PhaseGroup.mk (level σ (r := (((-1 : ℤˣ) : ℤ) : ℝ)) (by simp)), ?_⟩
    rw [map_add, map_zsmul, map_zsmul, phaseLevels_mk, phaseLevels_mk]
    simp only [levelCount_level]
    ext <;> simp

end Point

end FurtherTheory.BandInsulator
