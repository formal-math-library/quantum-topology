import Canon.Lemmas.FurtherTheory.BandInsulator.FieldHamiltonian

/-!
# Direct sums of gapped systems

Two gapped systems have a direct sum, and up to isomorphism only one; sums are commutative and
associative, and a path of Hamiltonians on a summand extends to the sum. An isomorphism of gapped
systems is written as a direct sum with a system on the zero space.

## Main definitions

* `FurtherTheory.BandInsulator.IsIntertwiner`: fields that commute with the symmetries and with the
  Hamiltonians.

## Main results

* `FurtherTheory.BandInsulator.exists_isDirectSum`, `FurtherTheory.BandInsulator.isDirectSum_swap`,
  `FurtherTheory.BandInsulator.isDirectSum_assoc`: sums exist, commute and associate.
* `FurtherTheory.BandInsulator.exists_homotopic_of_isDirectSum`: deformed summands have deformed
  sums.
* `FurtherTheory.BandInsulator.homotopic_symm`, `FurtherTheory.BandInsulator.homotopic_trans`:
  homotopy is an equivalence relation.
-/

noncomputable section

open KTheory Matrix AltlandZirnbauer

namespace KTheory.BandFrame

open FreeFermion (cj sgn)

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {B : BandFrame τ n} {B' : BandFrame τ m}

/-- The sum of two intertwiners. -/
lemma Intertwines.add {R S : τ.space → Matrix m n ℂ} (hR : B.Intertwines B' R)
    (hS : B.Intertwines B' S) : B.Intertwines B' fun x => R x + S x where
  continuous := hR.continuous.add hS.continuous
  proj_mul x := by rw [Matrix.mul_add, hR.proj_mul, hS.proj_mul]
  mul_proj x := by rw [Matrix.add_mul, hR.mul_proj, hS.mul_proj]
  equiv e x := by rw [FreeFermion.cj_add, Matrix.mul_add, hR.equiv, hS.equiv, Matrix.add_mul]

/-- The sum of two odd fields. -/
lemma IsOddField.add {A D : τ.space → Matrix n n ℂ} (hA : B.IsOddField A) (hD : B.IsOddField D) :
    B.IsOddField fun x => A x + D x where
  continuous := hA.continuous.add hD.continuous
  proj_mul x := by rw [Matrix.mul_add, hA.proj_mul, hD.proj_mul]
  mul_proj x := by rw [Matrix.add_mul, hA.mul_proj, hD.mul_proj]
  equiv e x := by
    rw [FreeFermion.cj_add, Matrix.mul_add, hA.equiv, hD.equiv, Matrix.add_mul, smul_add]

/-- An odd field pulled back along an intertwiner. -/
lemma IsOddField.pullback {R : τ.space → Matrix m n ℂ} (hR : B.Intertwines B' R)
    {A : τ.space → Matrix m m ℂ} (hA : B'.IsOddField A) :
    B.IsOddField fun x => (R x)ᴴ * A x * R x where
  continuous := (hR.adjoint.continuous.matrix_mul hA.continuous).matrix_mul hR.continuous
  proj_mul x := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR.adjoint.proj_mul]
  mul_proj x := by rw [Matrix.mul_assoc, hR.mul_proj]
  equiv e x := by
    rw [FreeFermion.cj_mul, FreeFermion.cj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hR.adjoint.equiv, Matrix.mul_assoc _ (B'.U e x), hA.equiv, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (B'.U e x), hR.equiv, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]

/-- Two gapped fields pulled back along the projections of a splitting add to a gapped field. -/
lemma isGapped_pullback {a : Type} [Fintype a] [DecidableEq a] {D : BandFrame τ a}
    {U : τ.space → Matrix n a ℂ} {V : τ.space → Matrix m a ℂ} (hU : D.Intertwines B U)
    (hV : D.Intertwines B' V) (hUU : ∀ x, U x * (U x)ᴴ = B.P x) (hVV : ∀ x, V x * (V x)ᴴ = B'.P x)
    (hUV : ∀ x, U x * (V x)ᴴ = 0) (hD : ∀ x, (U x)ᴴ * U x + (V x)ᴴ * V x = D.P x)
    {h : τ.space → Matrix n n ℂ} {h' : τ.space → Matrix m m ℂ} (hh : B.IsGapped h)
    (hh' : B'.IsGapped h') :
    D.IsGapped fun x => (U x)ᴴ * h x * U x + (V x)ᴴ * h' x * V x where
  odd := (IsOddField.pullback hU hh.odd).add (IsOddField.pullback hV hh'.odd)
  herm x := (isHermitian_conjTranspose_mul_mul _ (hh.herm x)).add
    (isHermitian_conjTranspose_mul_mul _ (hh'.herm x))
  unit x := by
    have hVU : V x * (U x)ᴴ = 0 := by simpa using congrArg conjTranspose (hUV x)
    rw [← mulVec_injective_iff_isUnit]
    intro v w e
    have e₁ : U x * ((U x)ᴴ * h x * U x + (V x)ᴴ * h' x * V x + (1 - D.P x)) =
        (h x + (1 - B.P x)) * U x := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, hU.mul_proj, hU.proj_mul, ← Matrix.mul_assoc, hUU, hUV, Matrix.zero_mul,
        hh.odd.proj_mul, add_zero]
    have e₂ : V x * ((U x)ᴴ * h x * U x + (V x)ᴴ * h' x * V x + (1 - D.P x)) =
        (h' x + (1 - B'.P x)) * V x := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, hV.mul_proj, hV.proj_mul, ← Matrix.mul_assoc, hVV, hVU, Matrix.zero_mul,
        hh'.odd.proj_mul, zero_add]
    have hu : U x *ᵥ v = U x *ᵥ w := mulVec_injective_iff_isUnit.2 (hh.unit x) (by
      simpa only [mulVec_mulVec, ← e₁] using congrArg (U x *ᵥ ·) e)
    have hv : V x *ᵥ v = V x *ᵥ w := mulVec_injective_iff_isUnit.2 (hh'.unit x) (by
      simpa only [mulVec_mulVec, ← e₂] using congrArg (V x *ᵥ ·) e)
    simpa [← hD x, add_mulVec, sub_mulVec, ← mulVec_mulVec, hu, hv] using e

end KTheory.BandFrame

namespace FurtherTheory.BandInsulator

variable {d : ℕ} {σ : LatticeSymmetry d} {A A' D P P' Q R Z : GappedSystem σ}

/-- A field of maps between the bands of two gapped systems that commutes with the symmetries and
with the Hamiltonians. -/
structure IsIntertwiner (P Q : GappedSystem σ)
    (W : σ.twist.space → Matrix (Fin Q.system.rank) (Fin P.system.rank) ℂ) : Prop where
  /-- It intertwines the bands. -/
  band : P.system.bandFrame.Intertwines Q.system.bandFrame W
  /-- It intertwines the Hamiltonians. -/
  field : ∀ χ, W χ * P.hamiltonian.field χ = Q.hamiltonian.field χ * W χ

namespace IsIntertwiner

variable {W : σ.twist.space → Matrix (Fin Q.system.rank) (Fin P.system.rank) ℂ}

/-- The composite of two intertwiners. -/
lemma comp {V : σ.twist.space → Matrix (Fin R.system.rank) (Fin Q.system.rank) ℂ}
    (hV : IsIntertwiner Q R V) (hW : IsIntertwiner P Q W) :
    IsIntertwiner P R fun χ => V χ * W χ :=
  ⟨hV.band.comp hW.band, fun χ => by
    rw [Matrix.mul_assoc, hW.field, ← Matrix.mul_assoc, hV.field, Matrix.mul_assoc]⟩

/-- The adjoint of an intertwiner. -/
lemma adjoint (hW : IsIntertwiner P Q W) : IsIntertwiner Q P fun χ => (W χ)ᴴ :=
  ⟨hW.band.adjoint, fun χ => by
    simpa [(P.hamiltonian.field_herm χ).eq, (Q.hamiltonian.field_herm χ).eq] using
      (congrArg conjTranspose (hW.field χ)).symm⟩

/-- The sum of two intertwiners. -/
lemma add {V : σ.twist.space → Matrix (Fin Q.system.rank) (Fin P.system.rank) ℂ}
    (hV : IsIntertwiner P Q V) (hW : IsIntertwiner P Q W) :
    IsIntertwiner P Q fun χ => V χ + W χ :=
  ⟨hV.band.add hW.band, fun χ => by rw [Matrix.add_mul, Matrix.mul_add, hV.field, hW.field]⟩

end IsIntertwiner

/-- A direct sum in terms of fields: two intertwiners onto the summands, which together are an
isometry. -/
theorem isDirectSum_iff : A.IsDirectSum P Q ↔
    ∃ U V, IsIntertwiner A P U ∧ IsIntertwiner A Q V ∧
      (∀ χ, U χ * (U χ)ᴴ = P.system.projMatrix χ) ∧ (∀ χ, V χ * (V χ)ᴴ = Q.system.projMatrix χ) ∧
      (∀ χ, U χ * (V χ)ᴴ = 0) ∧
      ∀ χ, (U χ)ᴴ * U χ + (V χ)ᴴ * V χ = A.system.projMatrix χ := by
  constructor
  · rintro ⟨e, he, hH⟩
    obtain ⟨s, hs⟩ := LatticeSystem.exists_splitting he
    obtain ⟨hl, hr⟩ := hs _ _ _ hH
    exact ⟨s.left, s.right,
      ⟨⟨s.left.continuous, s.proj_mul_left, s.left_mul_proj, s.left_equiv⟩, hl⟩,
      ⟨⟨s.right.continuous, s.proj_mul_right, s.right_mul_proj, s.right_equiv⟩, hr⟩,
      s.left_coisometry, s.right_coisometry, s.left_right, s.isometry⟩
  · rintro ⟨U, V, hU, hV, hUU, hVV, hUV, hA⟩
    let s : LatticeSystem.Splitting A.system P.system Q.system :=
      ⟨⟨U, hU.band.continuous⟩, ⟨V, hV.band.continuous⟩, hUU, hVV, hUV, hA, hU.band.equiv,
        hV.band.equiv⟩
    exact ⟨s.equiv, s.isSumMap, s.equiv_op hU.field hV.field⟩

/-- The summands of a direct sum may be interchanged. -/
theorem isDirectSum_swap (h : A.IsDirectSum P Q) : A.IsDirectSum Q P := by
  obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hA⟩ := isDirectSum_iff.1 h
  exact isDirectSum_iff.2 ⟨V, U, hV, hU, hVV, hUU,
    fun χ => by simpa using congrArg conjTranspose (hUV χ),
    fun χ => (add_comm _ _).trans (hA χ)⟩

/-- The band of a system on the zero space is zero. -/
lemma projMatrix_eq_zero {S : LatticeSystem σ} (h : Subsingleton S.space) (χ : σ.Torus) :
    S.projMatrix χ = 0 := by
  let N : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) := ⟨fun _ => 0, continuous_const⟩
  refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := S.projMatrix) (a₂ := N)
    (ContinuousLinearMap.ext fun f => ?_)) χ
  rw [← S.projOp_eq, ← S.frame_toSpace, LatticeSymmetry.mulOp_eq_zero (K := N) fun _ => rfl,
    Subsingleton.elim (S.toSpace f) 0, map_zero, _root_.zero_apply]

/-- An isometry of the bands that commutes with everything is a direct sum with a system on the
zero space. -/
theorem isDirectSum_of_isometry (hZ : Subsingleton Z.system.space)
    {W : σ.twist.space → Matrix (Fin Q.system.rank) (Fin P.system.rank) ℂ}
    (hW : IsIntertwiner P Q W) (hl : ∀ χ, (W χ)ᴴ * W χ = P.system.projMatrix χ)
    (hr : ∀ χ, W χ * (W χ)ᴴ = Q.system.projMatrix χ) : P.IsDirectSum Q Z := by
  refine isDirectSum_iff.2 ⟨W, fun _ => 0, hW,
    ⟨⟨continuous_const, fun _ => Matrix.mul_zero _, fun _ => Matrix.zero_mul _, fun e χ => ?_⟩,
      fun χ => ?_⟩, hr, fun χ => ?_, fun χ => ?_, fun χ => ?_⟩
  · rw [FreeFermion.cj_zero, Matrix.mul_zero, Matrix.zero_mul]
  · rw [Matrix.mul_zero, Matrix.zero_mul]
  · exact (Matrix.zero_mul _).trans (projMatrix_eq_zero hZ χ).symm
  · rw [conjTranspose_zero, Matrix.mul_zero]
  · rw [Matrix.mul_zero, add_zero, hl]

/-- A system is a direct sum of itself and a system on the zero space. -/
theorem isDirectSum_self (hZ : Subsingleton Z.system.space) (P : GappedSystem σ) :
    P.IsDirectSum P Z := by
  have h := P.system.bandFrame.isEvenField_P
  exact isDirectSum_of_isometry hZ ⟨⟨h.continuous, h.proj_mul, h.mul_proj, h.equiv⟩, fun χ =>
    (P.hamiltonian.proj_mul_field χ).trans (P.hamiltonian.field_mul_proj χ).symm⟩
    (fun χ => (congrArg (· * _) (P.system.bandFrame.herm χ).eq).trans (P.system.bandFrame.idem χ))
    fun χ => (congrArg (_ * ·) (P.system.bandFrame.herm χ).eq).trans (P.system.bandFrame.idem χ)

/-- Conversely a direct sum with a system on the zero space is such an isometry. -/
theorem exists_isometry (hZ : Subsingleton Z.system.space) (h : P.IsDirectSum Q Z) :
    ∃ W, IsIntertwiner P Q W ∧ (∀ χ, (W χ)ᴴ * W χ = P.system.projMatrix χ) ∧
      ∀ χ, W χ * (W χ)ᴴ = Q.system.projMatrix χ := by
  obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hA⟩ := isDirectSum_iff.1 h
  refine ⟨U, hU, fun χ => ?_, hUU⟩
  have hV0 : V χ = 0 := by
    rw [← hV.band.proj_mul χ]
    exact (congrArg (· * V χ) (projMatrix_eq_zero hZ χ)).trans (Matrix.zero_mul _)
  rw [← hA χ, hV0, Matrix.mul_zero, add_zero]

/-- Two direct sums of the same systems are isomorphic. -/
theorem isDirectSum_unique (hZ : Subsingleton Z.system.space) (h : A.IsDirectSum P Q)
    (h' : A'.IsDirectSum P Q) : A.IsDirectSum A' Z := by
  obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hA⟩ := isDirectSum_iff.1 h
  obtain ⟨U', V', hU', hV', hUU', hVV', hUV', hA'⟩ := isDirectSum_iff.1 h'
  have key : ∀ {N M K L : Type} [Fintype N] [Fintype M] [Fintype K] [Fintype L]
      (U : Matrix K N ℂ) (V : Matrix L N ℂ) (U' : Matrix K M ℂ) (V' : Matrix L M ℂ),
      U' * U'ᴴ * U = U → V' * V'ᴴ * V = V → U' * V'ᴴ = 0 →
        (U'ᴴ * U + V'ᴴ * V)ᴴ * (U'ᴴ * U + V'ᴴ * V) = Uᴴ * U + Vᴴ * V := by
    intro N M K L _ _ _ _ U V U' V' h₁ h₂ h₃
    have h₄ : V' * U'ᴴ = 0 := by simpa using congrArg conjTranspose h₃
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc] at h₁ h₂ ⊢
    rw [h₁, h₂, ← Matrix.mul_assoc V', h₄, ← Matrix.mul_assoc U' V'ᴴ, h₃]
    simp
  refine isDirectSum_of_isometry hZ ((hU'.adjoint.comp hU).add (hV'.adjoint.comp hV))
    (fun χ => ?_) fun χ => ?_
  · rw [← hA χ]
    exact key _ _ _ _ (by rw [hUU']; exact hU.band.proj_mul χ)
      (by rw [hVV']; exact hV.band.proj_mul χ) (hUV' χ)
  · rw [← hA' χ]
    have := key (U' χ) (V' χ) (U χ) (V χ) (by rw [hUU]; exact hU'.band.proj_mul χ)
      (by rw [hVV]; exact hV'.band.proj_mul χ) (hUV χ)
    simpa using this

/-- A summand may be replaced by an isomorphic one. -/
theorem isDirectSum_congr (hZ : Subsingleton Z.system.space) (h : A.IsDirectSum P Q)
    (hP : P.IsDirectSum P' Z) : A.IsDirectSum P' Q := by
  obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hA⟩ := isDirectSum_iff.1 h
  obtain ⟨W, hW, hl, hr⟩ := exists_isometry hZ hP
  refine isDirectSum_iff.2 ⟨_, V, hW.comp hU, hV, fun χ => ?_, hVV, fun χ => ?_, fun χ => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U χ), hUU, ← hr χ]
    exact congrArg (W χ * ·) (hW.adjoint.band.proj_mul χ)
  · rw [Matrix.mul_assoc, hUV, Matrix.mul_zero]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W χ)ᴴ, hl, ← hA χ]
    exact congrArg (fun M => (U χ)ᴴ * M + (V χ)ᴴ * V χ) (hU.band.proj_mul χ)

/-- The matrices behind associativity: the projections onto the last two of three summands,
put together from two splittings. -/
lemma regroup {a b p q r t : Type} [Fintype a] [Fintype b] [Fintype p] [Fintype q] [Fintype r]
    [Fintype t] {U : Matrix b a ℂ} {V : Matrix r a ℂ} {X : Matrix p b ℂ} {Y : Matrix q b ℂ}
    {S : Matrix q t ℂ} {T : Matrix r t ℂ} (hX : X * (U * Uᴴ) = X) (hY : Y * (U * Uᴴ) = Y)
    (hUV : U * Vᴴ = 0) (hXY : X * Yᴴ = 0) (hST : S * Tᴴ = 0) (hS : S * Sᴴ * Y = Y)
    (hT : T * Tᴴ * V = V) (hT' : V * Vᴴ * T = T) (hS' : Y * Yᴴ * S = S)
    (hB : (Xᴴ * X + Yᴴ * Y) * U = U) :
    X * U * (X * U)ᴴ = X * Xᴴ ∧
      (Sᴴ * (Y * U) + Tᴴ * V) * (Sᴴ * (Y * U) + Tᴴ * V)ᴴ = Sᴴ * S + Tᴴ * T ∧
      X * U * (Sᴴ * (Y * U) + Tᴴ * V)ᴴ = 0 ∧
      (X * U)ᴴ * (X * U) + (Sᴴ * (Y * U) + Tᴴ * V)ᴴ * (Sᴴ * (Y * U) + Tᴴ * V) =
        Uᴴ * U + Vᴴ * V := by
  have hVU : V * Uᴴ = 0 := by simpa using congrArg conjTranspose hUV
  have hTS : T * Sᴴ = 0 := by simpa using congrArg conjTranspose hST
  have r₁ : ∀ {k : Type} [Fintype k] (M : Matrix b k ℂ), X * (U * (Uᴴ * M)) = X * M := fun M => by
    rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc X, hX]
  have r₂ : ∀ {k : Type} [Fintype k] (M : Matrix b k ℂ), Y * (U * (Uᴴ * M)) = Y * M := fun M => by
    rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc Y, hY]
  have r₃ : ∀ {k : Type} [Fintype k] (M : Matrix r k ℂ), U * (Vᴴ * M) = 0 := fun M => by
    rw [← Matrix.mul_assoc, hUV, Matrix.zero_mul]
  have r₄ : ∀ {k : Type} [Fintype k] (M : Matrix b k ℂ), V * (Uᴴ * M) = 0 := fun M => by
    rw [← Matrix.mul_assoc, hVU, Matrix.zero_mul]
  have r₅ : ∀ {k : Type} [Fintype k] (M : Matrix q k ℂ), X * (Yᴴ * M) = 0 := fun M => by
    rw [← Matrix.mul_assoc, hXY, Matrix.zero_mul]
  have r₆ : ∀ {k : Type} [Fintype k] (M : Matrix r k ℂ), S * (Tᴴ * M) = 0 := fun M => by
    rw [← Matrix.mul_assoc, hST, Matrix.zero_mul]
  have r₇ : ∀ {k : Type} [Fintype k] (M : Matrix q k ℂ), T * (Sᴴ * M) = 0 := fun M => by
    rw [← Matrix.mul_assoc, hTS, Matrix.zero_mul]
  have r₈ : ∀ {k : Type} [Fintype k] (M : Matrix b k ℂ), S * (Sᴴ * (Y * M)) = Y * M := fun M => by
    rw [← Matrix.mul_assoc S, ← Matrix.mul_assoc (S * Sᴴ), hS]
  have hB' : Xᴴ * (X * U) + Yᴴ * (Y * U) = U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, hB]
  rw [Matrix.mul_assoc] at hS hT hT' hS'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [conjTranspose_mul, Matrix.mul_assoc, r₁]
  · simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.mul_add, Matrix.add_mul, r₂, r₃, r₄, hS', hT', Matrix.mul_zero, add_zero, zero_add]
  · simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.mul_add, r₁, r₃, r₅, Matrix.mul_zero, add_zero]
  · simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.mul_add, Matrix.add_mul, r₆, r₇, r₈, hT, Matrix.mul_zero, add_zero, zero_add]
    rw [← add_assoc, ← Matrix.mul_add, hB']

/-- Direct sums associate. -/
theorem isDirectSum_assoc {B : GappedSystem σ} (h : A.IsDirectSum B R) (hB : B.IsDirectSum P Q)
    (hD : D.IsDirectSum Q R) : A.IsDirectSum P D := by
  obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hA⟩ := isDirectSum_iff.1 h
  obtain ⟨X, Y, hX, hY, hXX, hYY, hXY, hB⟩ := isDirectSum_iff.1 hB
  obtain ⟨S, T, hS, hT, hSS, hTT, hST, hD⟩ := isDirectSum_iff.1 hD
  have key := fun χ => regroup (U := U χ) (V := V χ) (X := X χ) (Y := Y χ) (S := S χ) (T := T χ)
    (by rw [hUU]; exact hX.band.mul_proj χ) (by rw [hUU]; exact hY.band.mul_proj χ) (hUV χ) (hXY χ)
    (hST χ) (by rw [hSS]; exact hY.band.proj_mul χ) (by rw [hTT]; exact hV.band.proj_mul χ)
    (by rw [hVV]; exact hT.band.proj_mul χ) (by rw [hYY]; exact hS.band.proj_mul χ)
    (by rw [hB]; exact hU.band.proj_mul χ)
  exact isDirectSum_iff.2 ⟨_, _, hX.comp hU, (hS.adjoint.comp (hY.comp hU)).add
    (hT.adjoint.comp hV), fun χ => (key χ).1.trans (hXX χ), fun χ => (key χ).2.1.trans (hD χ),
    fun χ => (key χ).2.2.1, fun χ => (key χ).2.2.2.trans (hA χ)⟩

/-- There is a system on the zero space. -/
theorem exists_subsingleton_space (σ : LatticeSymmetry d) :
    ∃ Z : GappedSystem σ, Subsingleton Z.system.space :=
  ⟨BandFrame.crystallineSystem isGapped_zero, ⟨fun _ _ => Subtype.ext (lp.ext (funext fun _ =>
    PiLp.ext fun i => i.elim0))⟩⟩

section Fields

variable {S : LatticeSystem σ} {U : σ.twist.space → Matrix (Fin P.system.rank) (Fin S.rank) ℂ}
  {V : σ.twist.space → Matrix (Fin Q.system.rank) (Fin S.rank) ℂ}

/-- The Hamiltonian of two summands on a system that splits. -/
theorem exists_hamiltonian_of_splitting (hU : S.bandFrame.Intertwines P.system.bandFrame U)
    (hV : S.bandFrame.Intertwines Q.system.bandFrame V)
    (hUU : ∀ χ, U χ * (U χ)ᴴ = P.system.projMatrix χ)
    (hVV : ∀ χ, V χ * (V χ)ᴴ = Q.system.projMatrix χ) (hUV : ∀ χ, U χ * (V χ)ᴴ = 0)
    (hS : ∀ χ, (U χ)ᴴ * U χ + (V χ)ᴴ * V χ = S.projMatrix χ) :
    (⟨S, ofField S (BandFrame.isGapped_pullback hU hV hUU hVV hUV hS P.hamiltonian.isGapped_field
      Q.hamiltonian.isGapped_field)⟩ : GappedSystem σ).IsDirectSum P Q := by
  refine isDirectSum_iff.2 ⟨U, V, ⟨hU, fun χ => ?_⟩, ⟨hV, fun χ => ?_⟩, hUU, hVV, hUV, hS⟩
  · refine (congrArg (U χ * ·) (field_ofField _ χ)).trans ?_
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hUU, hUV, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    exact congrArg (· * U χ) (P.hamiltonian.proj_mul_field χ)
  · have hVU : V χ * (U χ)ᴴ = 0 := by simpa using congrArg conjTranspose (hUV χ)
    refine (congrArg (V χ * ·) (field_ofField _ χ)).trans ?_
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hVU, hVV, Matrix.zero_mul, Matrix.zero_mul, zero_add]
    exact congrArg (· * V χ) (Q.hamiltonian.proj_mul_field χ)

end Fields

/-- Any two gapped systems have a direct sum. -/
theorem exists_isDirectSum (P Q : GappedSystem σ) :
    ∃ A : GappedSystem σ, A.IsDirectSum P Q := by
  let B := (P.system.bandFrame.sum Q.system.bandFrame).reindex finSumFinEquiv
  let s : LatticeSystem.Splitting B.latticeSystem P.system Q.system :=
    ⟨BandFrame.sumFst P.system.bandFrame, BandFrame.sumSnd Q.system.bandFrame,
      BandFrame.sumFst_mul_adjoint _, BandFrame.sumSnd_mul_adjoint _,
      BandFrame.sumFst_mul_sumSnd _ _,
      fun χ => (BandFrame.sum_adjoint_mul P.system.bandFrame Q.system.bandFrame χ).trans
        (B.latticeSystem_projMatrix χ).symm,
      fun e χ => (BandFrame.sumFst_equiv P.system.bandFrame Q.system.bandFrame e χ).trans
        (congrArg (_ * ·) (B.latticeSystem_repMatrix e χ).symm),
      fun e χ => (BandFrame.sumSnd_equiv P.system.bandFrame Q.system.bandFrame e χ).trans
        (congrArg (_ * ·) (B.latticeSystem_repMatrix e χ).symm)⟩
  exact ⟨_, exists_hamiltonian_of_splitting
    ⟨s.left.continuous, s.proj_mul_left, s.left_mul_proj, s.left_equiv⟩
    ⟨s.right.continuous, s.proj_mul_right, s.right_mul_proj, s.right_equiv⟩ s.left_coisometry
    s.right_coisometry s.left_right s.isometry⟩

/-- A path of Hamiltonians on a summand extends to the sum. -/
theorem exists_homotopic_sum (h : A.IsDirectSum P Q) (hP : P.Homotopic R) :
    ∃ B, A.Homotopic B ∧ B.IsDirectSum R Q := by
  obtain ⟨S, a, ha, rfl, rfl⟩ := hP
  obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hA⟩ := isDirectSum_iff.1 h
  obtain ⟨T, H⟩ := A
  have hg := fun t => BandFrame.isGapped_pullback hU.band hV.band hUU hVV hUV hA
    (a t).isGapped_field Q.hamiltonian.isGapped_field
  refine ⟨_, ⟨T, fun t => ofField T (hg t), ?_,
    congrArg _ (ofField_field T H (hg 0) fun χ => ?_).symm, rfl⟩,
    exists_hamiltonian_of_splitting (P := ⟨S, a 1⟩) hU.band hV.band hUU hVV hUV hA⟩
  · refine continuous_ofField_op T hg ?_
    have hs : Continuous fun p : unitInterval × σ.twist.space => p.2 := continuous_snd
    have hu := hU.band.continuous.comp hs
    have hv := hV.band.continuous.comp hs
    have hf := LatticeSystem.Hamiltonian.continuous_field ha
    exact ((hu.matrix_conjTranspose.matrix_mul hf).matrix_mul hu).add
      ((hv.matrix_conjTranspose.matrix_mul
        (Q.hamiltonian.field.continuous.comp hs)).matrix_mul hv)
  · have e₁ := hU.field χ
    have e₂ := hV.field χ
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    refine (congrArg₂ (fun M N => (U χ)ᴴ * M + (V χ)ᴴ * N) e₁.symm e₂.symm).trans ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul]
    exact (congrArg (· * H.field χ) (hA χ)).trans (H.proj_mul_field χ)

/-- Sums of systems that are deformed into one another up to isomorphism are deformed into one
another up to isomorphism. -/
theorem exists_homotopic_of_isDirectSum (hZ : Subsingleton Z.system.space) (h : A.IsDirectSum P Q)
    (h' : A'.IsDirectSum P' Q) (hP : P.Homotopic R) (hR : R.IsDirectSum P' Z) :
    ∃ B, A.Homotopic B ∧ B.IsDirectSum A' Z := by
  obtain ⟨B, hB, hBR⟩ := exists_homotopic_sum h hP
  exact ⟨B, hB, isDirectSum_unique hZ (isDirectSum_congr hZ hBR hR) h'⟩

/-- The topology of the operator norm on the Hamiltonians of a system. -/
abbrev normTopology (S : LatticeSystem σ) : TopologicalSpace S.Hamiltonian :=
  .induced (·.op) inferInstance

/-- Homotopy of gapped systems is being joined in the space of Hamiltonians of one system. -/
theorem homotopic_iff_joined : P.Homotopic Q ↔ ∃ (S : LatticeSystem σ) (H K : S.Hamiltonian),
    @Joined _ (normTopology S) H K ∧ P = ⟨S, H⟩ ∧ Q = ⟨S, K⟩ := by
  constructor
  · rintro ⟨S, a, ha, rfl, rfl⟩
    let := normTopology S
    exact ⟨S, a 0, a 1, ⟨⟨a, continuous_induced_rng.2 ha⟩, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨S, H, K, h, rfl, rfl⟩
    let := normTopology S
    obtain ⟨γ⟩ : Joined H K := h
    exact ⟨S, γ, continuous_induced_dom.comp γ.continuous, by rw [γ.source], by rw [γ.target]⟩

/-- A path of Hamiltonians may be reversed. -/
theorem homotopic_symm (h : P.Homotopic Q) : Q.Homotopic P := by
  obtain ⟨S, H, K, h, hP, hQ⟩ := homotopic_iff_joined.1 h
  let := normTopology S
  exact homotopic_iff_joined.2 ⟨S, K, H, Joined.symm h, hQ, hP⟩

/-- Paths of Hamiltonians may be joined. -/
theorem homotopic_trans (h : P.Homotopic Q) (h' : Q.Homotopic R) : P.Homotopic R := by
  obtain ⟨S, H, K, j, hP, rfl⟩ := homotopic_iff_joined.1 h
  obtain ⟨T, L, M, j', e, hR⟩ := homotopic_iff_joined.1 h'
  cases e
  let := normTopology S
  exact homotopic_iff_joined.2 ⟨S, H, M, Joined.trans j j', hP, hR⟩

/-- An isomorphism may be reversed. -/
theorem isDirectSum_symm (hZ : Subsingleton Z.system.space) (h : P.IsDirectSum Q Z) :
    Q.IsDirectSum P Z := by
  obtain ⟨W, hW, hl, hr⟩ := exists_isometry hZ h
  exact isDirectSum_of_isometry hZ hW.adjoint (fun χ => by simpa using hr χ)
    fun χ => by simpa using hl χ

/-- The first component of a sum with the zero space. -/
def fstIsometry (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [Subsingleton F] : WithLp 2 (E × F) ≃ₗᵢ[ℂ] E where
  toFun w := w.fst
  invFun v := WithLp.toLp 2 (v, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := WithLp.ofLp_injective 2 (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl
  norm_map' w := by
    rw [WithLp.prod_norm_eq_of_L2, Subsingleton.elim w.snd 0, norm_zero, zero_pow two_ne_zero,
      add_zero, Real.sqrt_sq (norm_nonneg _)]
    rfl

/-- An isomorphism presents a system as the orthogonal sum of another one and the zero space. -/
lemma isSumMap_of_isometry {S S' Z : LatticeSystem σ} (hZ : Subsingleton Z.space)
    {u : S.space ≃ₗᵢ[ℂ] S'.space} (hu : ∀ g v, u (S.rep g v) = S'.rep g (u v))
    (hU : ∃ U, σ.HasBlochSymbol 1
      (fun f => S'.frame (u (Function.invFun S.frame (S.projOp f)))) U) :
    S.IsSumMap S' Z (u.trans (fstIsometry _ _).symm) := by
  let K : C(σ.Torus, Matrix (Fin Z.rank) (Fin S.rank) ℂ) := ⟨fun _ => 0, continuous_const⟩
  refine ⟨fun g v => ?_, hU, _, (?_ : _ = σ.symbolOp 1 K) ▸ σ.hasBlochSymbol_symbolOp 1 K⟩
  · exact WithLp.ofLp_injective 2 (Prod.ext (hu g v) (Subsingleton.elim _ _))
  · funext f
    rw [σ.symbolOp_one, LatticeSymmetry.mulOp_eq_zero (K := K) fun _ => rfl, _root_.zero_apply]
    exact (congrArg Z.frame (Subsingleton.elim _ 0)).trans (map_zero _)

/-- A direct sum with a system on the zero space is an isomorphism: an isometry that commutes with
the representations and the Hamiltonians and has a continuous Bloch symbol. -/
theorem isDirectSum_iff_isometry (hZ : Subsingleton Z.system.space) : P.IsDirectSum Q Z ↔
    ∃ u : P.system.space ≃ₗᵢ[ℂ] Q.system.space,
      (∀ g v, u (P.system.rep g v) = Q.system.rep g (u v)) ∧
      (∀ v, u (P.hamiltonian.op v) = Q.hamiltonian.op (u v)) ∧
      ∃ U, σ.HasBlochSymbol 1
        (fun f => Q.system.frame (u (Function.invFun P.system.frame (P.system.projOp f)))) U :=
  ⟨fun ⟨e, ⟨he, hU, _⟩, hH⟩ => ⟨e.trans (fstIsometry _ _), fun g v =>
      congrArg (fun w => w.fst) (he g v), fun v => congrArg (fun w => w.fst) (hH v), hU⟩,
    fun ⟨_, hu, hH, hU⟩ => ⟨_, isSumMap_of_isometry hZ hu hU, fun v =>
      WithLp.ofLp_injective 2 (Prod.ext (hH v) (Subsingleton.elim _ _))⟩⟩

end FurtherTheory.BandInsulator

end
