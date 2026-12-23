import Canon.Lemmas.KTheory.FramePart

/-!
# The two presentations of twisted K-theory at a point

At a point on which a group acts through a finite quotient the classes of graded twisted bundles are
Karoubi's group, with odd elements of the group too. The anticommutator of two sign fields commutes
with both. Where it is not `2` the first is turned into the opposite of the second, and where it is
not `-2` into the second; where it is neither, a third sign field anticommutes with the first. So
the part where it is below a number has a class that does not depend on the number, and this class
depends on the pair continuously.

## Main definitions

* `KTheory.TwistFrame.IsCut`: a part of a frame outside which two sign fields are homotopic, while
  on it one is homotopic to the opposite of the other.
* `KTheory.FramePair.cutClass`: the class of such a part.

## Main results

* `KTheory.isFrameInvariant_cutClass`: the class is an invariant of pairs.
* `KTheory.ModuleClasses.exists_addEquiv_point`: the isomorphism.
-/

noncomputable section

open Matrix
open scoped Topology unitInterval

namespace KTheory

open FreeFermion (cj sgn flat)

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

namespace TwistFrame

variable {M : TwistFrame τ n} {M' : TwistFrame τ m} {a b P Q : τ.space → Matrix n n ℂ}
  {a' b' P' : τ.space → Matrix m m ℂ}

variable (M a b P) in
/-- A part on which `a - b` is injective, while `a + b` is injective on the complement. So on the
complement `b` is homotopic to `a`, and on the part to `-a`. -/
structure IsCut : Prop extends M.IsPart a P where
  /-- The projections commute with `b` too. -/
  comm_right : ∀ x, b x * P x = P x * b x
  /-- The sum is injective on the complement. -/
  inj_add : ∀ x v, P x *ᵥ v = 0 → (a x + b x) *ᵥ v = 0 → v = 0
  /-- The difference is injective on the part. -/
  inj_sub : ∀ x v, P x *ᵥ v = v → (a x - b x) *ᵥ v = 0 → v = 0

variable (a b) in
/-- The anticommutator of two fields, less a number. -/
def level (r : ℝ) (x : τ.space) : Matrix n n ℂ := a x * b x + b x * a x - (r : ℂ) • 1

variable (a b) in
/-- The projection onto the part where the anticommutator is below a number. -/
def below (r : ℝ) (x : τ.space) : Matrix n n ℂ := (1 / 2 : ℂ) • (1 - flat (level a b r x))

/-- The anticommutator is Hermitian. -/
theorem isHermitian_level (ha : M.IsSign a) (hb : M.IsSign b) (r : ℝ) (x : τ.space) :
    (level a b r x).IsHermitian := by
  refine IsHermitian.sub ?_ ?_
  · rw [IsHermitian, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, (ha.herm x).eq,
      (hb.herm x).eq, add_comm]
  · exact isHermitian_one.smul (by simp [IsSelfAdjoint])

/-- What commutes with both fields commutes with the part where their anticommutator is below a
number. -/
theorem comm_below (ha : M.IsSign a) (hb : M.IsSign b) (r : ℝ) (x : τ.space) {W : Matrix n n ℂ}
    (h : W * (a x * b x + b x * a x) = (a x * b x + b x * a x) * W) :
    W * below a b r x = below a b r x * W := by
  have hl := isHermitian_level ha hb r x
  rw [below, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    FreeFermion.flat_intertwine hl hl (by
      rw [level, Matrix.mul_sub, Matrix.sub_mul, h, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]), Matrix.mul_one, Matrix.one_mul]

/-- The expectation of the anticommutator less a number at an eigenvector. -/
theorem re_level {r c : ℝ} {x : τ.space} {v : n → ℂ}
    (h : (a x * b x + b x * a x) *ᵥ v = (c : ℂ) • v) :
    (star v ⬝ᵥ (level a b r x *ᵥ v)).re = (c - r) * (star v ⬝ᵥ v).re := by
  rw [level, sub_mulVec, h, smul_mulVec, one_mulVec, ← sub_smul, dotProduct_smul, smul_eq_mul,
    ← Complex.ofReal_sub, Complex.re_ofReal_mul]

/-- A number between `-2` and `2` outside the spectrum of the anticommutator gives a cut. -/
theorem isCut_below (ha : M.IsSign a) (hb : M.IsSign b) {r : ℝ} (hr : r ∈ Set.Ioo (-2) 2)
    (hu : ∀ x, IsUnit (level a b r x)) : M.IsCut a b (below a b r) := by
  have hl := isHermitian_level ha hb r
  have hsq := fun x => FreeFermion.flat_mul_flat (hl x) (hu x)
  have hp : ∀ {v : n → ℂ}, v ≠ 0 → 0 < (star v ⬝ᵥ v).re := fun hv => by
    open ComplexOrder in exact (Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hv)).1
  have hc : Continuous (level a b r) :=
    ((ha.odd.1.matrix_mul hb.odd.1).add (hb.odd.1.matrix_mul ha.odd.1)).sub continuous_const
  refine ⟨⟨⟨((continuous_const.sub (FreeFermion.continuous_flat_comp hc hl hu)).const_smul
    (1 / 2 : ℂ)), fun e x => ?_⟩, fun x => ?_, fun x => ?_, fun x => ?_⟩, fun x => ?_,
    fun x v hv h0 => ?_, fun x v hv h0 => ?_⟩
  · have h : M.U e x * cj (τ.antiFlag e) (level a b r x) =
        level a b r (τ.liftAct e x) * M.U e x := by
      have hab : ∀ {a b : τ.space → Matrix n n ℂ}, M.IsSign a → M.IsSign b →
          M.U e x * cj (τ.antiFlag e) (a x * b x) =
            a (τ.liftAct e x) * b (τ.liftAct e x) * M.U e x := fun ha hb => by
        rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, ha.odd.2, Matrix.smul_mul, Matrix.mul_assoc,
          hb.odd.2, Matrix.mul_smul, smul_smul, FreeFermion.sgn_mul_self, one_smul,
          Matrix.mul_assoc]
      simp only [level, FreeFermion.cj_sub, FreeFermion.cj_add, FreeFermion.cj_smul,
        FreeFermion.cj_one, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
        hab ha hb, hab hb ha, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      cases τ.antiFlag e <;> simp
    have hf := FreeFermion.flat_intertwine (hl _) (FreeFermion.isHermitian_cj _ (hl x)) h
    rw [FreeFermion.flat_cj _ (hl x)] at hf
    simp only [below, FreeFermion.cj_sub, FreeFermion.cj_smul, FreeFermion.cj_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hf, Matrix.mul_one, Matrix.one_mul]
    cases τ.antiFlag e <;> simp [map_ofNat]
  · exact (isHermitian_one.sub (FreeFermion.isHermitian_flat (hl x))).smul (by simp [IsSelfAdjoint])
  · simp only [below, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, hsq,
      Matrix.mul_one, Matrix.one_mul]
    module
  · refine comm_below ha hb r x ?_
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ha.sq, Matrix.mul_assoc (b x), ha.sq,
      Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc, add_comm]
  · refine comm_below ha hb r x ?_
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb.sq,
      Matrix.mul_assoc (a x), hb.sq, Matrix.one_mul, Matrix.mul_one, add_comm]
  · by_contra hne
    have h1 := FreeFermion.pos_of_flat_mulVec_eq (hl x) (hu x) hne (by
      rw [below, smul_mulVec, sub_mulVec, one_mulVec, smul_eq_zero_iff_right (by norm_num),
        sub_eq_zero] at hv
      exact hv.symm)
    have hb' : b x *ᵥ v = -(a x *ᵥ v) := by
      rwa [add_mulVec, add_comm, add_eq_zero_iff_eq_neg] at h0
    have h2 := re_level (r := r) (c := -2) (v := v) (x := x) (a := a) (b := b) (by
      have ha' : a x *ᵥ v = -(b x *ᵥ v) := by rw [hb', neg_neg]
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hb', mulVec_neg, mulVec_mulVec, ha.sq, ha',
        mulVec_neg, mulVec_mulVec, hb.sq, one_mulVec]
      push_cast
      module)
    nlinarith [hr.1, hp hne]
  · by_contra hne
    have h1 := FreeFermion.neg_of_flat_mulVec_eq (hl x) (hu x) hne (by
      rw [below, smul_mulVec, sub_mulVec, one_mulVec] at hv
      rw [← sub_eq_zero, show flat (level a b r x) *ᵥ v - -v =
        (2 : ℂ) • (v - (1 / 2 : ℂ) • (v - flat (level a b r x) *ᵥ v)) by module, hv, sub_self,
        smul_zero])
    have hb' : b x *ᵥ v = a x *ᵥ v := by
      rw [sub_mulVec, sub_eq_zero] at h0
      exact h0.symm
    have h2 := re_level (r := r) (c := 2) (v := v) (x := x) (a := a) (b := b) (by
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hb', mulVec_mulVec, ha.sq, ← hb',
        mulVec_mulVec, hb.sq, one_mulVec]
      push_cast
      module)
    nlinarith [hr.2, hp hne]

/-- At a point some number is outside the spectrum of the anticommutator. -/
theorem exists_isUnit_level [Subsingleton τ.space] (a b : τ.space → Matrix n n ℂ) :
    ∃ r ∈ Set.Ioo (-2 : ℝ) 2, ∀ x, IsUnit (level a b r x) := by
  rcases isEmpty_or_nonempty τ.space with h | ⟨⟨x⟩⟩
  · exact ⟨0, by norm_num, fun x => (h.false x).elim⟩
  · obtain ⟨r, hr, hs⟩ := ((Set.Ioo_infinite (show (-2 : ℝ) < 2 by norm_num)).sdiff
      (a x * b x + b x * a x).finite_real_spectrum).nonempty
    refine ⟨r, hr, fun y => ?_⟩
    rw [Subsingleton.elim y x, ← IsUnit.neg_iff]
    have := spectrum.notMem_iff.1 hs
    rwa [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, ← neg_sub] at this

/-- Commuting cuts have one class. -/
theorem IsCut.cls_eq (h : M.IsCut a b P) (k : M.IsCut a b Q) (ha : M.IsSign a) (hb : M.IsSign b)
    (hc : ∀ x, P x * Q x = Q x * P x) : h.toIsPart.cls ha = k.toIsPart.cls ha := by
  have key : ∀ {P Q : τ.space → Matrix n n ℂ} (h : M.IsCut a b P) (k : M.IsCut a b Q)
      (hc : ∀ x, P x * Q x = Q x * P x),
      h.toIsPart.cls ha = (h.toIsPart.mul k.toIsPart hc).cls ha := by
    intro P Q h k hc
    have hc' : ∀ x, P x * (1 - Q x) = (1 - Q x) * P x := fun x => by
      rw [Matrix.mul_sub, Matrix.sub_mul, hc, Matrix.mul_one, Matrix.one_mul]
    rw [h.toIsPart.cls_split ha k.toIsPart hc hc', add_eq_left]
    refine (h.toIsPart.mul k.toIsPart.compl hc').cls_eq_zero ha hb (fun x => ?_)
      (fun x v hv => k.inj_add x v ?_) fun x v hv => h.inj_sub x v ?_
    · rw [← Matrix.mul_assoc, h.comm_right, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
        k.comm_right, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]
    · rw [← hv, mulVec_mulVec, hc', ← Matrix.mul_assoc, Matrix.mul_sub, k.idem, Matrix.mul_one,
        sub_self, Matrix.zero_mul, zero_mulVec]
    · rw [← hv, mulVec_mulVec, ← Matrix.mul_assoc, h.idem]
  rw [key h k hc, key k h fun x => (hc x).symm]
  exact IsPart.cls_congr _ ha _ hc

/-- An even field is an intertwiner of the whole frame. -/
theorem isEven_iff : M.IsEven P ↔ M.fullBand.Intertwines M.fullBand P := by
  have hU : ∀ e x, M.fullBand.U e x = M.U e x := fun e x => by
    show M.U e x * cj _ 1 = _
    rw [FreeFermion.cj_one, Matrix.mul_one]
  exact ⟨fun h => ⟨h.1, fun _ => Matrix.one_mul _, fun _ => Matrix.mul_one _, fun e x => by
    rw [hU]; exact h.2 e x⟩, fun h => ⟨h.continuous, fun e x => by rw [← hU]; exact h.equiv e x⟩⟩

/-- Unitary intertwiners carry cuts to cuts. -/
theorem IsCut.map (h : M.IsCut a b P) {L : τ.space → Matrix m n ℂ}
    (hL : M.fullBand.Intertwines M'.fullBand L) (hl : ∀ x, (L x)ᴴ * L x = 1)
    (hr : ∀ x, L x * (L x)ᴴ = 1) (ha : ∀ x, L x * a x = a' x * L x)
    (hb : ∀ x, L x * b x = b' x * L x) : M'.IsCut a' b' fun x => L x * P x * (L x)ᴴ := by
  have hadj : ∀ {a : τ.space → Matrix n n ℂ} {a' : τ.space → Matrix m m ℂ},
      (∀ x, L x * a x = a' x * L x) → ∀ x, (L x)ᴴ * a' x = a x * (L x)ᴴ := fun h x => by
    rw [← Matrix.mul_one (_ * _), ← hr, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (L x), ← h,
      ← Matrix.mul_assoc, hl, Matrix.one_mul]
  have hc : ∀ {a : τ.space → Matrix n n ℂ} {a' : τ.space → Matrix m m ℂ},
      (∀ x, a x * P x = P x * a x) → (∀ x, L x * a x = a' x * L x) →
      ∀ x, a' x * (L x * P x * (L x)ᴴ) = L x * P x * (L x)ᴴ * a' x := fun hP h x => by
    rw [Matrix.mul_assoc _ _ (_ : Matrix m m ℂ), hadj h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← h, Matrix.mul_assoc (L x), hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hP : ∀ x, (L x)ᴴ * (L x * P x * (L x)ᴴ) = P x * (L x)ᴴ := fun x => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  have h0 : ∀ x v, (L x)ᴴ *ᵥ v = 0 → v = 0 := fun x v hv => by
    rw [← one_mulVec v, ← hr, ← mulVec_mulVec, hv, mulVec_zero]
  refine ⟨⟨isEven_iff.2 ((hL.comp (isEven_iff.1 h.even)).comp hL.adjoint),
    fun x => isHermitian_mul_mul_conjTranspose _ (h.herm x), fun x => ?_, hc h.comm ha⟩,
    hc h.comm_right hb, fun x v hv hv' => h0 x v (h.inj_add x _ ?_ ?_),
    fun x v hv hv' => h0 x v (h.inj_sub x _ ?_ ?_)⟩
  · rw [Matrix.mul_assoc (L x * P x), hP, ← Matrix.mul_assoc, Matrix.mul_assoc (L x), h.idem]
  · rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, hv, mulVec_zero]
  · rw [mulVec_mulVec, Matrix.add_mul, ← hadj ha, ← hadj hb, ← Matrix.mul_add, ← mulVec_mulVec, hv',
      mulVec_zero]
  · rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, hv]
  · rw [mulVec_mulVec, Matrix.sub_mul, ← hadj ha, ← hadj hb, ← Matrix.mul_sub, ← mulVec_mulVec, hv',
      mulVec_zero]

/-- Cuts of the summands give one of the block sum. -/
theorem IsCut.sum (h : M.IsCut a b P) (k : M'.IsCut a' b' P') :
    (M.sum M').IsCut (fun x => fromBlocks (a x) 0 0 (a' x)) (fun x => fromBlocks (b x) 0 0 (b' x))
      fun x => fromBlocks (P x) 0 0 (P' x) := by
  have hv : ∀ (A : Matrix n n ℂ) (B : Matrix m m ℂ) v w, fromBlocks A 0 0 B *ᵥ v = w ↔
      A *ᵥ (v ∘ Sum.inl) = w ∘ Sum.inl ∧ B *ᵥ (v ∘ Sum.inr) = w ∘ Sum.inr := fun A B v w => by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    exact ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by rw [h.1, h.2, Sum.elim_comp_inl_inr]⟩
  have h0 : ∀ v : n ⊕ m → ℂ, v ∘ Sum.inl = 0 → v ∘ Sum.inr = 0 → v = 0 := fun v h h' => by
    rw [← Sum.elim_comp_inl_inr v, h, h', Sum.elim_zero_zero]
  refine ⟨⟨⟨h.even.1.matrix_fromBlocks continuous_const continuous_const k.even.1, fun e x => ?_⟩,
    fun x => (h.herm x).fromBlocks (by simp) (k.herm x), fun x => ?_, fun x => ?_⟩, fun x => ?_,
    fun x v h₁ h₂ => ?_, fun x v h₁ h₂ => ?_⟩
  · simp [TwistFrame.sum, fromBlocks_multiply, FreeFermion.cj_fromBlocks, h.even.2, k.even.2]
  · simp [fromBlocks_multiply, h.idem, k.idem]
  · simp [fromBlocks_multiply, h.comm, k.comm]
  · simp [fromBlocks_multiply, h.comm_right, k.comm_right]
  · rw [fromBlocks_add, add_zero, add_zero, hv] at h₂
    rw [hv] at h₁
    exact h0 v (h.inj_add x _ h₁.1 h₂.1) (k.inj_add x _ h₁.2 h₂.2)
  · rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, neg_zero, add_zero, add_zero,
      ← sub_eq_add_neg, ← sub_eq_add_neg, hv] at h₂
    rw [hv] at h₁
    exact h0 v (h.inj_sub x _ h₁.1 h₂.1) (k.inj_sub x _ h₁.2 h₂.2)

/-- A cut of the frame with renamed basis. -/
theorem IsCut.exists_reindex (h : M.IsCut a b P) (ha : M.IsSign a) (e : n ≃ m) :
    ∃ (Q : τ.space → Matrix m m ℂ) (k : (M.reindex e).IsCut
      (fun x => (a x).submatrix e.symm e.symm) (fun x => (b x).submatrix e.symm e.symm) Q),
      k.toIsPart.cls (ha.reindex e) = h.toIsPart.cls ha := by
  let E : Matrix m n ℂ := (1 : Matrix n n ℂ).submatrix e.symm id
  have hE : ∀ {k : Type} (A : Matrix n k ℂ), E * A = A.submatrix e.symm id := fun A => by
    ext i j
    simp [E, Matrix.mul_apply, Matrix.one_apply]
  have hE' : ∀ A : Matrix n n ℂ, A.submatrix e.symm e.symm * E = A.submatrix e.symm id :=
    fun A => by rw [submatrix_mul_equiv, Matrix.mul_one]
  have hl : Eᴴ * E = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.mul_one,
      submatrix_id_id]
  have hr : E * Eᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, hE, submatrix_submatrix]
    exact submatrix_one_equiv e.symm
  have hL : M.fullBand.Intertwines (M.reindex e).fullBand fun _ => E := by
    refine ⟨continuous_const, fun _ => Matrix.one_mul _, fun _ => Matrix.mul_one _, fun g x => ?_⟩
    show (M.U g x).submatrix e.symm e.symm * cj _ 1 * cj _ E = E * (M.U g x * cj _ 1)
    rw [FreeFermion.cj_submatrix, FreeFermion.cj_one, FreeFermion.cj_one, Matrix.mul_one,
      Matrix.mul_one, hE, hE']
  have k := h.map hL (fun _ => hl) (fun _ => hr) (fun x => (hE (a x)).trans (hE' _).symm)
    fun x => (hE (b x)).trans (hE' _).symm
  refine ⟨_, k, (h.toIsPart.cls_eq ha k.toIsPart _ hL hL.adjoint (fun _ => hl) (fun _ => hr)
    (fun x => ?_) fun x => (hE (a x)).trans (hE' _).symm).symm⟩
  rw [Matrix.mul_assoc, hl, Matrix.mul_one]

/-- The inverse of an even field is even. -/
theorem IsEven.inverse {L L' : τ.space → Matrix n n ℂ} (hL : M.IsEven L) (hc : Continuous L')
    (hl : ∀ x, L' x * L x = 1) (hr : ∀ x, L x * L' x = 1) : M.IsEven L' :=
  ⟨hc, fun e x => by
    rw [← Matrix.mul_one (L' _ * _), ← FreeFermion.cj_one (τ.antiFlag e), ← hr x,
      FreeFermion.cj_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (L' _), hL.2,
      ← Matrix.mul_assoc (L' _), hl, Matrix.one_mul]⟩

/-- **Close cuts have one class**: the average of an identification over the group that the field
and the projections generate. -/
theorem IsCut.cls_eq_of_isUnit {a₀ b₀ P₀ : τ.space → Matrix n n ℂ} (h₀ : M.IsCut a₀ b₀ P₀)
    (ha₀ : M.IsSign a₀) (h : M.IsCut a b P) (ha : M.IsSign a) [Subsingleton τ.space]
    (hu : ∀ x, IsUnit (P x * P₀ x + (1 - P x) * (1 - P₀ x) +
      a x * (P x * P₀ x + (1 - P x) * (1 - P₀ x)) * a₀ x)) :
    h₀.toIsPart.cls ha₀ = h.toIsPart.cls ha := by
  let X : τ.space → Matrix n n ℂ := fun x => P x * P₀ x + (1 - P x) * (1 - P₀ x)
  let L : τ.space → Matrix n n ℂ := fun x => X x + a x * X x * a₀ x
  have hX : M.IsEven X := (h.even.mul h₀.even).add (h.compl.even.mul h₀.compl.even)
  have hL : M.IsEven L := hX.add ⟨(ha.odd.1.matrix_mul hX.1).matrix_mul ha₀.odd.1, fun e x => by
    rw [FreeFermion.cj_mul, FreeFermion.cj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha.odd.2,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (a _), hX.2, Matrix.mul_assoc,
      Matrix.mul_assoc (X _), ha₀.odd.2, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      FreeFermion.sgn_mul_self, one_smul, Matrix.mul_assoc, Matrix.mul_assoc]⟩
  have hd : ∀ x, IsUnit (L x).det := fun x => (isUnit_iff_isUnit_det _).1 (hu x)
  have hl : ∀ x, (L x)⁻¹ * L x = 1 := fun x => nonsing_inv_mul _ (hd x)
  have hr : ∀ x, L x * (L x)⁻¹ = 1 := fun x => mul_nonsing_inv _ (hd x)
  have hXP : ∀ x, X x * P₀ x = P x * X x := fun x => by
    have e₁ : (1 - P₀ x) * P₀ x = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, h₀.idem, sub_self]
    have e₂ : P x * (1 - P x) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.idem, sub_self]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, h₀.idem, Matrix.mul_assoc, e₁,
      Matrix.mul_zero, ← Matrix.mul_assoc (P x), h.idem, ← Matrix.mul_assoc (P x), e₂,
      Matrix.zero_mul]
  clear_value X
  have hLx : ∀ x, L x = X x + a x * X x * a₀ x := fun _ => rfl
  refine h₀.toIsPart.cls_eq ha₀ h.toIsPart ha (isEven_iff.1 hL)
    (isEven_iff.1 (hL.inverse continuous_of_discreteTopology hl hr)) hl hr (fun x => ?_) fun x => ?_
  · rw [hLx, Matrix.add_mul, Matrix.mul_add, hXP, Matrix.mul_assoc, h₀.comm, ← Matrix.mul_assoc,
      Matrix.mul_assoc (a x), hXP, ← Matrix.mul_assoc, h.comm, Matrix.mul_assoc (P x),
      Matrix.mul_assoc (P x)]
  · rw [hLx, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ha₀.sq, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha.sq, Matrix.one_mul, add_comm]

end TwistFrame

namespace BandFrame

variable {B : BandFrame τ n} {A A' D : τ.space → Matrix n n ℂ}

/-- Two sign fields whose sum is injective on the band are joined by a path. -/
theorem mk_triple_eq (h : B.IsSign A) (h' : B.IsSign A') (k : B.IsSign D)
    (hi : ∀ x v, B.P x *ᵥ v = v → (A x + A' x) *ᵥ v = 0 → v = 0) :
    KaroubiK.mk (B.triple k.odd k.sq h.odd h.sq) =
      KaroubiK.mk (B.triple k.odd k.sq h'.odd h'.sq) := by
  let g : I → τ.space → Matrix n n ℂ := fun t x =>
    (1 - (t : ℝ) : ℂ) • A x + ((t : ℝ) : ℂ) • A' x
  have hg : ∀ t, B.IsGapped (g t) := fun t => by
    refine ⟨⟨(h.odd.continuous.const_smul (1 - (t : ℝ) : ℂ)).add
      (h'.odd.continuous.const_smul ((t : ℝ) : ℂ)), fun x => ?_, fun x => ?_, fun e x => ?_⟩,
      fun x => ?_, fun x => ?_⟩
    · simp [g, Matrix.mul_add, h.odd.proj_mul, h'.odd.proj_mul]
    · simp [g, Matrix.add_mul, h.odd.mul_proj, h'.odd.mul_proj]
    · simp only [g, FreeFermion.cj_add, FreeFermion.cj_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, h.odd.equiv, h'.odd.equiv, smul_add, smul_smul]
      cases τ.antiFlag e <;> simp <;> module
    · exact ((h.herm x).smul (by simp [IsSelfAdjoint])).add
        ((h'.herm x).smul (by simp [IsSelfAdjoint]))
    · refine mulVec_injective_iff_isUnit.1 fun v w hvw => sub_eq_zero.1 ?_
      have h0 : (g t x + (1 - B.P x)) *ᵥ (v - w) = 0 := by
        rw [mulVec_sub, sub_eq_zero]
        exact hvw
      generalize v - w = u at h0 ⊢
      have hP : B.P x *ᵥ u = u := by
        have e := congrArg ((1 - B.P x) *ᵥ ·) h0
        have e' : (1 - B.P x) * (g t x + (1 - B.P x)) = 1 - B.P x := by
          simp [g, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, h.odd.proj_mul, h'.odd.proj_mul,
            B.idem]
        simp only [mulVec_mulVec, e', mulVec_zero, sub_mulVec, one_mulVec, sub_eq_zero] at e
        exact e.symm
      have e : (1 - (t : ℝ) : ℂ) • (A x *ᵥ u) = -(((t : ℝ) : ℂ) • (A' x *ᵥ u)) := by
        rwa [add_mulVec, sub_mulVec, one_mulVec, hP, sub_self, add_zero, add_mulVec, smul_mulVec,
          smul_mulVec, add_eq_zero_iff_eq_neg] at h0
      have hn : ∀ {A : τ.space → Matrix n n ℂ}, B.IsSign A →
          star (A x *ᵥ u) ⬝ᵥ (A x *ᵥ u) = star u ⬝ᵥ u := fun h => by
        rw [star_mulVec, (h.herm x).eq, ← dotProduct_mulVec, mulVec_mulVec, h.sq, hP]
      have e2 := congrArg (fun z => star z ⬝ᵥ z) e
      simp only [star_smul, star_neg, smul_dotProduct, dotProduct_smul, neg_dotProduct_neg, hn h,
        hn h', star_sub, star_one, smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at e2
      rcases mul_eq_zero.1 (show (1 - 2 * ((t : ℝ) : ℂ)) * (star u ⬝ᵥ u) = 0 by
        linear_combination e2) with ht | hu
      · refine hi x u hP ?_
        have ht' : ((t : ℝ) : ℂ) = 1 / 2 := by linear_combination -(1 / 2 : ℂ) * ht
        rw [ht', show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num, ← smul_neg] at e
        rw [add_mulVec, smul_right_injective _ (by norm_num : (1 / 2 : ℂ) ≠ 0) e, neg_add_cancel]
      · open ComplexOrder in exact dotProduct_star_self_eq_zero.1 hu
  have hc : Continuous fun p : I × τ.space => g p.1 p.2 := by
    have ht : Continuous fun p : I × τ.space => ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_const.sub ht).smul (h.odd.continuous.comp continuous_snd)).add
      (ht.smul (h'.odd.continuous.comp continuous_snd))
  have key := B.mk_triple_path (continuous_flatField hc hg) (fun t => (hg t).isSign_flatField.odd)
    (fun t => (hg t).isSign_flatField.sq) k.odd k.sq
  have h₀ : B.flatField (g 0) = A := by
    rw [show g 0 = A from funext fun x => by simp [g], h.flatField_eq]
  have h₁ : B.flatField (g 1) = A' := by
    rw [show g 1 = A' from funext fun x => by simp [g], h'.flatField_eq]
  simpa only [h₀, h₁] using key

end BandFrame

/-- The opposite of a sign field of a band. -/
theorem BandFrame.IsSign.neg {B : BandFrame τ n} {A : τ.space → Matrix n n ℂ} (h : B.IsSign A) :
    B.IsSign fun x => -A x where
  odd := ⟨h.odd.continuous.neg, fun x => by rw [Matrix.mul_neg, h.odd.proj_mul],
    fun x => by rw [Matrix.neg_mul, h.odd.mul_proj], fun e x => by
      rw [← neg_one_smul ℂ (A x), FreeFermion.cj_smul, Matrix.mul_smul, h.odd.equiv]
      cases τ.antiFlag e <;> simp⟩
  herm x := (h.herm x).neg
  sq x := by rw [neg_mul_neg, h.sq]

/-- The class of a band in Karoubi's group. -/
theorem KaroubiK.ofGraded_band {B : BandFrame τ n} {A : τ.space → Matrix n n ℂ} (h : B.IsSign A) :
    ofGraded (B.graded h.odd h.sq) = mk (B.triple h.odd h.sq h.neg.odd h.neg.sq) := by
  refine congrArg (fun η => KaroubiK.mk ⟨B.twisted, _, η⟩)
    (TwistedBundle.Gradation.ext_toFun fun x v => Subtype.ext ?_)
  show -(A x *ᵥ v.1) = (-A x) *ᵥ v.1
  rw [neg_mulVec]

section Point

variable [Subsingleton τ.space]

namespace FramePair

/-- Two sign fields at a point have a cut. -/
theorem exists_isCut (P : FramePair τ) :
    ∃ r, P.frame.IsCut P.first P.second (TwistFrame.below P.first P.second r) := by
  obtain ⟨r, hr, hu⟩ := TwistFrame.exists_isUnit_level P.first P.second
  exact ⟨r, TwistFrame.isCut_below P.first_isSign P.second_isSign hr hu⟩

/-- The class of the part on which the fields of a pair are opposite, up to homotopy. -/
def cutClass (P : FramePair τ) : ModuleClasses τ :=
  P.exists_isCut.choose_spec.toIsPart.cls P.first_isSign

/-- Every cut has this class. -/
theorem cutClass_eq {P : FramePair τ} {Q : τ.space → Matrix (Fin P.rank) (Fin P.rank) ℂ}
    (h : P.frame.IsCut P.first P.second Q) : P.cutClass = h.toIsPart.cls P.first_isSign :=
  P.exists_isCut.choose_spec.cls_eq h P.first_isSign P.second_isSign fun x => by
    refine (TwistFrame.comm_below P.first_isSign P.second_isSign _ x ?_).symm
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← h.comm, Matrix.mul_assoc (P.first x),
      ← h.comm_right, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.comm_right,
      Matrix.mul_assoc (P.second x), ← h.comm, ← Matrix.mul_assoc]

end FramePair

/-- **The class of the part where two fields are opposite is an invariant of pairs.** -/
theorem isFrameInvariant_cutClass : IsFrameInvariant (FramePair.cutClass (τ := τ)) where
  iso P Q := by
    rintro ⟨W, hc, hl, hr, hU, h₁, h₂⟩
    have hW : P.frame.fullBand.Intertwines Q.frame.fullBand W :=
      ⟨hc, fun _ => Matrix.one_mul _, fun _ => Matrix.mul_one _, fun e x => by
        show Q.frame.U e x * cj _ 1 * cj _ (W x) = W _ * (P.frame.U e x * cj _ 1)
        rw [FreeFermion.cj_one, FreeFermion.cj_one, Matrix.mul_one, Matrix.mul_one, hU]⟩
    obtain ⟨r, h⟩ := P.exists_isCut
    have k := h.map hW hl hr (fun x => (h₁ x).symm) fun x => (h₂ x).symm
    rw [FramePair.cutClass_eq h, FramePair.cutClass_eq k]
    exact h.toIsPart.cls_eq _ k.toIsPart _ hW hW.adjoint hl hr
      (fun x => by rw [Matrix.mul_assoc, hl, Matrix.mul_one]) fun x => (h₁ x).symm
  path {N} M a b ha hb hac hbc := by
    let F : I → ModuleClasses τ := fun t => FramePair.cutClass ⟨_, M, a t, b t, ha t, hb t⟩
    have hF : IsLocallyConstant F := by
      refine (IsLocallyConstant.iff_eventually_eq F).2 fun t₀ => ?_
      obtain ⟨r, hr, hu₀⟩ := TwistFrame.exists_isUnit_level (a t₀) (b t₀)
      have hat : ∀ x, Continuous fun t => a t x := fun x => hac.comp (.prodMk_left x)
      have hbt : ∀ x, Continuous fun t => b t x := fun x => hbc.comp (.prodMk_left x)
      have hunit : ∀ {K : I → Matrix (Fin N) (Fin N) ℂ}, ContinuousAt K t₀ → IsUnit (K t₀) →
          ∀ᶠ t in 𝓝 t₀, IsUnit (K t) := fun hK h => by
        have h' := (isUnit_iff_isUnit_det _).1 h
        refine ((Continuous.matrix_det continuous_id).continuousAt.comp hK |>.eventually_ne
          h'.ne_zero).mono fun t ht => (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ht)
      have hlc : ∀ x, Continuous fun t => TwistFrame.level (a t) (b t) r x := fun x =>
        (((hat x).matrix_mul (hbt x)).add ((hbt x).matrix_mul (hat x))).sub continuous_const
      have hlu : ∀ x, ∀ᶠ t in 𝓝 t₀, IsUnit (TwistFrame.level (a t) (b t) r x) := fun x =>
        hunit (hlc x).continuousAt (hu₀ x)
      let P : I → τ.space → Matrix (Fin N) (Fin N) ℂ := fun t => TwistFrame.below (a t) (b t) r
      have hP : ∀ x, ContinuousAt (fun t => P t x) t₀ := fun x => by
        have ht : Filter.Tendsto (fun t => TwistFrame.level (a t) (b t) r x) (𝓝 t₀)
            (𝓝[{B | B.IsHermitian ∧ IsUnit B}] TwistFrame.level (a t₀) (b t₀) r x) :=
          tendsto_nhdsWithin_iff.2 ⟨(hlc x).continuousAt, (hlu x).mono fun t ht =>
            ⟨TwistFrame.isHermitian_level (ha t) (hb t) r x, ht⟩⟩
        have hf := FreeFermion.tendsto_flat
          (TwistFrame.isHermitian_level (ha t₀) (hb t₀) r x) (hu₀ x)
        exact (tendsto_const_nhds.sub (hf.comp ht)).const_smul (1 / 2 : ℂ)
      have h₀ : M.IsCut (a t₀) (b t₀) (P t₀) := TwistFrame.isCut_below (ha t₀) (hb t₀) hr hu₀
      let X : τ.space → I → Matrix (Fin N) (Fin N) ℂ := fun x t =>
        P t x * P t₀ x + (1 - P t x) * (1 - P t₀ x)
      have hX : ∀ x, ContinuousAt (X x) t₀ := fun x =>
        ((hP x).mul continuousAt_const).add ((continuousAt_const.sub (hP x)).mul continuousAt_const)
      have hX₀ : ∀ x, X x t₀ = 1 := fun x =>
        (congrArg₂ (· + ·) (h₀.idem x) (h₀.compl.idem x)).trans (add_sub_cancel _ _)
      have hK : ∀ x, ∀ᶠ t in 𝓝 t₀, IsUnit (X x t + a t x * X x t * a t₀ x) := fun x => by
        refine hunit ((hX x).add (((hat x).continuousAt.mul (hX x)).mul continuousAt_const)) ?_
        show IsUnit (X x t₀ + a t₀ x * X x t₀ * a t₀ x)
        rw [hX₀, Matrix.mul_one, (ha t₀).sq, ← two_smul ℂ]
        exact (isUnit_one.smul (Units.mk0 (2 : ℂ) two_ne_zero))
      filter_upwards [Filter.eventually_all.2 hlu, Filter.eventually_all.2 hK] with t ht hkt
      have h := TwistFrame.isCut_below (ha t) (hb t) hr ht
      exact (FramePair.cutClass_eq (P := ⟨N, M, a t, b t, ha t, hb t⟩) h).trans
        ((h₀.cls_eq_of_isUnit (ha t₀) h (ha t) hkt).symm.trans
          (FramePair.cutClass_eq (P := ⟨N, M, a t₀, b t₀, ha t₀, hb t₀⟩) h₀).symm)
    exact hF.apply_eq_of_preconnectedSpace 0 1
  sum P Q := by
    obtain ⟨r, h⟩ := P.exists_isCut
    obtain ⟨r', h'⟩ := Q.exists_isCut
    have hs := h.sum h'
    obtain ⟨R, k, hk⟩ := hs.exists_reindex (P.first_isSign.sum Q.first_isSign) finSumFinEquiv
    rw [FramePair.cutClass_eq h, FramePair.cutClass_eq h', ← h.toIsPart.cls_sum _ h'.toIsPart _
      hs.toIsPart, ← hk]
    exact FramePair.cutClass_eq (P := P.sum Q) k
  eq M a ha := by
    have h : M.IsCut a a fun _ => 0 := by
      refine ⟨⟨⟨continuous_const, fun e x => by simp⟩, fun _ => isHermitian_zero, fun _ => by simp,
        fun _ => by simp⟩, fun _ => by simp, fun x v _ hv => ?_, fun x v hv _ => ?_⟩
      · rw [← two_smul ℂ, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at hv
        rw [← one_mulVec v, ← ha.sq x, ← mulVec_mulVec, hv, mulVec_zero]
      · rw [← hv, zero_mulVec]
    refine (FramePair.cutClass_eq (P := ⟨_, M, a, a, ha, ha⟩) h).trans
      (h.toIsPart.cls_eq_zero ha ha h.comm_right (fun x v hv _ => ?_) fun x v hv _ => ?_) <;>
    rw [← hv, zero_mulVec]

/-- A pair has the class of the part that it cuts out. -/
theorem FramePair.toKaroubiK_cutClass (P : FramePair τ) :
    ModuleClasses.toKaroubiK τ P.cutClass = KaroubiK.mk P.triple := by
  obtain ⟨r, h⟩ := P.exists_isCut
  set Q := TwistFrame.below P.first P.second r
  have hs := h.isSign P.first_isSign
  let C : h.band.Completion :=
    { rank := P.rank
      frame := P.frame
      embed := Q
      rest := fun x => P.first x * (1 - Q x)
      intertwines := ⟨h.even.1, fun x => Matrix.one_mul _, h.idem, fun e x => by
        show P.frame.U e x * cj _ 1 * cj _ (Q x) = Q _ * (P.frame.U e x * cj _ (Q x))
        rw [FreeFermion.cj_one, Matrix.mul_one, ← Matrix.mul_assoc, ← h.even.2, Matrix.mul_assoc,
          ← FreeFermion.cj_mul, h.idem]⟩
      isometry := fun x => by rw [(h.herm x).eq]; exact h.idem x
      rest_odd := ⟨P.first_isSign.odd.1.matrix_mul h.compl.even.1, fun e x => by
        rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, P.first_isSign.odd.2, Matrix.smul_mul,
          Matrix.mul_assoc, h.compl.even.2, ← Matrix.mul_assoc]⟩
      rest_herm := (h.compl.isSign P.first_isSign).herm
      rest_sq := fun x => by
        rw [(h.herm x).eq, h.idem]
        exact (h.compl.isSign P.first_isSign).sq x
      rest_embed := fun x => by
        rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h.idem, sub_self, Matrix.mul_zero] }
  have hf : ∀ {A : τ.space → Matrix (Fin P.rank) (Fin P.rank) ℂ}, P.frame.IsSign A →
      P.frame.fullBand.IsSign A := fun h => ⟨h.isOddField, h.herm, h.sq_band⟩
  have hQ : ∀ x, Q x * (P.first x * Q x) * (Q x)ᴴ = P.first x * Q x := fun x => by
    rw [(h.herm x).eq, Matrix.mul_assoc, Matrix.mul_assoc, h.idem, h.comm, ← Matrix.mul_assoc,
      h.idem]
  have e : C.complete (fun x => P.first x * Q x) = P.first := funext fun x => by
    rw [BandFrame.Completion.complete, hQ, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have e' : ∀ x, C.complete (fun x => -(P.first x * Q x)) x =
      P.first x - (2 : ℂ) • (P.first x * Q x) := fun x => by
    show Q x * -(P.first x * Q x) * (Q x)ᴴ + P.first x * (1 - Q x) = _
    rw [Matrix.mul_neg, Matrix.neg_mul, hQ, Matrix.mul_sub, Matrix.mul_one]
    module
  have hc := C.isSign_complete hs.neg
  rw [cutClass_eq h, TwistFrame.IsPart.cls, ModuleClasses.toKaroubiK_mk, KaroubiK.ofGraded_band hs]
  rw [← C.mk_pair hs hs.neg]
  refine Eq.trans ?_ (BandFrame.mk_triple_eq (hf hc) (hf P.second_isSign) (hf P.first_isSign)
    fun x v _ h0 => ?_)
  · simp only [BandFrame.Completion.pair, e]
    rfl
  · have hv : Q x *ᵥ v = 0 := by
      refine h.inj_sub x _ (by rw [mulVec_mulVec, h.idem]) ?_
      have h1 := congrArg (Q x *ᵥ ·) h0
      have e₁ : Q x * (P.first x - (2 : ℂ) • (P.first x * Q x) + P.second x) =
          -((P.first x - P.second x) * Q x) := by
        rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, ← h.comm,
          ← h.comm_right, Matrix.mul_assoc, h.idem, Matrix.sub_mul]
        module
      simp only [e', mulVec_mulVec, mulVec_zero, e₁, neg_mulVec, neg_eq_zero] at h1
      rw [mulVec_mulVec, h1]
    refine h.inj_add x v hv ?_
    rwa [e', add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hv, mulVec_zero, smul_zero,
      sub_zero, ← add_mulVec] at h0

/-- A sign field of a band is the part cut out by its completion and that of its opposite. -/
theorem cutClass_pair {B : BandFrame τ n} {A : τ.space → Matrix n n ℂ} (h : B.IsSign A)
    (C : B.Completion) : (C.pair h h.neg).cutClass = .mk (B.graded h.odd h.sq) := by
  let Q := fun x => C.embed x * (C.embed x)ᴴ
  have hPE : ∀ x, B.P x * (C.embed x)ᴴ = (C.embed x)ᴴ := C.intertwines.adjoint.proj_mul
  have hQE : ∀ x, Q x * C.embed x = C.embed x := fun x => by
    rw [Matrix.mul_assoc, C.isometry]
    exact C.intertwines.mul_proj x
  have hEQ : ∀ x, (C.embed x)ᴴ * Q x = (C.embed x)ᴴ := fun x => by
    rw [← Matrix.mul_assoc, C.isometry, hPE]
  have hl : ∀ {A : τ.space → Matrix n n ℂ}, B.IsSign A → ∀ x,
      C.complete A x * Q x = C.embed x * A x * (C.embed x)ᴴ := fun h x => by
    rw [BandFrame.Completion.complete, Matrix.add_mul, Matrix.mul_assoc (_ * _), hEQ,
      ← Matrix.mul_assoc (C.rest x), C.rest_embed, Matrix.zero_mul, add_zero]
  have hr : ∀ {A : τ.space → Matrix n n ℂ}, B.IsSign A → ∀ x,
      Q x * C.complete A x = C.embed x * A x * (C.embed x)ᴴ := fun h x => by
    rw [BandFrame.Completion.complete, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQE,
      Matrix.mul_assoc _ _ (C.rest x), C.embed_rest, Matrix.mul_zero, add_zero]
  have hQQ : ∀ x, Q x * Q x = Q x := fun x => by
    show Q x * (C.embed x * _) = _
    rw [← Matrix.mul_assoc, hQE]
  have hcut : C.frame.IsCut (C.complete A) (C.complete fun x => -A x) Q := by
    refine ⟨⟨TwistFrame.isEven_iff.2 (C.intertwines.comp C.intertwines.adjoint),
      fun x => isHermitian_mul_conjTranspose_self _, fun x => ?_,
      fun x => (hl h x).trans (hr h x).symm⟩,
      fun x => (hl h.neg x).trans (hr h.neg x).symm, fun x v hv h0 => ?_, fun x v hv h0 => ?_⟩
    · exact hQQ x
    · have e : C.complete A x + C.complete (fun x => -A x) x = (2 : ℂ) • C.rest x := by
        simp only [BandFrame.Completion.complete, Matrix.mul_neg, Matrix.neg_mul]
        module
      rw [e, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at h0
      have e' := congrArg (C.rest x *ᵥ ·) h0
      simp only [mulVec_mulVec, C.rest_sq, sub_mulVec, one_mulVec, mulVec_zero] at e'
      rwa [show C.embed x * (C.embed x)ᴴ = Q x from rfl, hv, sub_zero] at e'
    · have e : C.complete A x - C.complete (fun x => -A x) x =
          (2 : ℂ) • (C.embed x * A x * (C.embed x)ᴴ) := by
        simp only [BandFrame.Completion.complete, Matrix.mul_neg, Matrix.neg_mul]
        module
      rw [e, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at h0
      have e' : C.embed x * A x * (C.embed x)ᴴ * (C.embed x * A x * (C.embed x)ᴴ) = Q x := by
        rw [← hl h, Matrix.mul_assoc, ← Matrix.mul_assoc (Q x), hr h, ← hl h,
          Matrix.mul_assoc _ (Q x) (Q x), hQQ, ← Matrix.mul_assoc, (C.isSign_complete h).sq,
          Matrix.one_mul]
      rw [← hv, ← e', ← mulVec_mulVec, h0, mulVec_zero]
  refine (FramePair.cutClass_eq (P := C.pair h h.neg) hcut).trans (BandFrame.mk_graded_eq h
    (hcut.isSign (C.isSign_complete h)) (hcut.intertwines_proj.comp C.intertwines)
    (C.intertwines.adjoint.comp hcut.intertwines) (fun x => ?_) (fun x => ?_) fun x => ?_).symm
  · show (C.embed x)ᴴ * Q x * (Q x * C.embed x) = B.P x
    rw [hEQ, hQE, C.isometry]
  · show Q x * C.embed x * ((C.embed x)ᴴ * Q x) = Q x
    rw [hEQ, hQE]
  · show Q x * C.embed x * A x = C.complete A x * Q x * (Q x * C.embed x)
    rw [hQE, hl h, Matrix.mul_assoc, C.isometry, Matrix.mul_assoc, h.odd.mul_proj]

variable [τ.kernel.FiniteIndex]

/-- **The two presentations of twisted K-theory agree at a point** on which a group acts through a
finite quotient, whatever the signs of the group are. -/
theorem ModuleClasses.exists_addEquiv_point :
    ∃ e : ModuleClasses τ ≃+ KaroubiK τ, ∀ P, e (.mk P) = .ofGraded P := by
  let _ : Fintype (τ.sym ⧸ τ.kernel) := Fintype.ofFinite _
  let f := ModuleClasses.toKaroubiK τ
  let g := (isFrameInvariant_cutClass (τ := τ)).hom
  have hg : ∀ P : FramePair τ, g (KaroubiK.mk P.triple) = P.cutClass :=
    isFrameInvariant_cutClass.hom_triple
  have h₁ : g.comp f = .id _ := ModuleClasses.hom_ext fun T => by
    obtain ⟨N, B, A, hA, hs, hh, hi⟩ := T.exists_band
    have h : B.IsSign A := ⟨hA, hh, hs⟩
    obtain ⟨C⟩ := B.nonempty_completion h
    rw [ModuleClasses.mk_iso hi, AddMonoidHom.comp_apply, ModuleClasses.toKaroubiK_mk,
      KaroubiK.ofGraded_band h, ← C.mk_pair h h.neg, hg, cutClass_pair]
    rfl
  have h₂ : f.comp g = .id _ := FramePair.hom_ext fun P => by
    rw [AddMonoidHom.comp_apply, hg]
    exact P.toKaroubiK_cutClass
  exact ⟨f.toAddEquiv g h₁ h₂, ModuleClasses.toKaroubiK_mk⟩

end Point

end KTheory

end
