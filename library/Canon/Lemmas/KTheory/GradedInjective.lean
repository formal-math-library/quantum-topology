import Canon.Lemmas.KTheory.BandCopies
import Canon.Lemmas.KTheory.DifferenceClass
import Canon.Lemmas.KTheory.GradedStable
import Canon.Lemmas.KTheory.InvolutionChain

/-!
# Graded twisted bundles in Karoubi's group

Over a compact Hausdorff space on which a group acts through a finite quotient, the group of classes
of graded twisted bundles embeds in Karoubi's group, whatever the signs of the group are. If the
gradation of a bundle is homotopic to its opposite, the steps of the homotopy are the sites of a
chain whose operator anticommutes with an alternating gradation of an odd number of copies of the
bundle. So this gradation has class zero, and its class is that of the bundle.

## Main results

* `RefinedNotions.mk_eq_zero_of_homotopic`: a gradation homotopic to its opposite has class zero.
* `RefinedNotions.injective_toKaroubiK`: the embedding.
-/

noncomputable section

open Matrix KTheory

namespace RefinedNotions

open BandCopies InvolutionChain

section Field

variable {τ : EquivariantTwist} {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  {B : BandFrame τ n} {A A' : τ.space → Matrix n n ℂ}

/-- The sign of a gapped field anticommutes with the involutions that the field anticommutes
with. -/
theorem flatField_anticomm {A h : τ.space → Matrix n n ℂ} (hA : B.IsSign A) (hh : B.IsGapped h)
    (hc : ∀ x, A x * h x = -(h x * A x)) (x : τ.space) :
    B.flatField h x * A x = -(A x * B.flatField h x) := by
  have hF := hh.isSign_flatField
  have e₁ : ∀ X, A x * (A x * X) = B.P x * X := fun X => by rw [← Matrix.mul_assoc, hA.sq]
  have e₂ : ∀ X, B.P x * (A x * X) = A x * X := fun X => by
    rw [← Matrix.mul_assoc, hA.odd.proj_mul]
  have e₃ : ∀ X, B.P x * (B.flatField h x * X) = B.flatField h x * X := fun X => by
    rw [← Matrix.mul_assoc, hF.odd.proj_mul]
  have e₄ : ∀ X, B.flatField h x * (B.flatField h x * X) = B.P x * X := fun X => by
    rw [← Matrix.mul_assoc, hF.sq]
  have e₅ : ∀ X, A x * (h x * X) = -(h x * (A x * X)) := fun X => by
    rw [← Matrix.mul_assoc, hc, Matrix.neg_mul, Matrix.mul_assoc]
  have e₆ : ∀ X, B.flatField h x * (h x * X) = h x * (B.flatField h x * X) := fun X => by
    rw [← Matrix.mul_assoc, hh.flatField_comm, Matrix.mul_assoc]
  have e := hh.flatField_unique (A := -(A x * (B.flatField h x * A x))) x
    (by rw [Matrix.mul_neg, e₂])
    (by rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, hA.odd.mul_proj])
    (by rw [neg_mul_neg, Matrix.mul_assoc, Matrix.mul_assoc, e₁, e₃, e₄, hA.odd.proj_mul, hA.sq])
    (by rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc, hc, Matrix.mul_neg,
      Matrix.mul_neg, e₆, e₅, neg_neg]) fun v hv hv₀ => by
      have hAv : A x *ᵥ (A x *ᵥ v) = v := by rw [mulVec_mulVec, hA.sq, hv]
      have hp := hh.pos_flatField x (v := A x *ᵥ v) (by rw [mulVec_mulVec, hA.odd.proj_mul])
        fun h₀ => hv₀ (by rw [← hAv, h₀, mulVec_zero])
      rw [star_mulVec, (hA.herm x).eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at hp
      rwa [Matrix.mul_neg, ← e₅, ← Matrix.mul_assoc (h x), ← Matrix.mul_assoc (A x)]
  have e' := congrArg (A x * ·) e
  simp only [Matrix.mul_neg, e₁, e₃] at e'
  rw [← e', neg_neg]

/-- A graded band has class zero if a gapped field anticommutes with its gradation. -/
theorem mk_eq_zero_of_anticomm {A h : τ.space → Matrix n n ℂ} (hA : B.IsSign A)
    (hh : B.IsGapped h) (hc : ∀ x, A x * h x = -(h x * A x)) :
    ModuleClasses.mk (B.graded hA.odd hA.sq) = 0 :=
  ModuleClasses.mk_of_hasOddInvolution (Supplements.hasOddInvolution_of_gradation
    (B.gradation hh.isSign_flatField.odd hh.isSign_flatField.sq) fun x v => Subtype.ext (by
      show B.flatField h x *ᵥ (A x *ᵥ v.1) = -(A x *ᵥ (B.flatField h x *ᵥ v.1))
      rw [mulVec_mulVec, mulVec_mulVec, flatField_anticomm hA hh hc, neg_mulVec]))

open scoped Matrix.Norms.L2Operator

/-- The values of a sign field are involutions of norm at most one. -/
theorem isRangeInvolution (hA : B.IsSign A) (x : τ.space) : IsRangeInvolution (B.P x) (A x) where
  sq := hA.sq x
  left := hA.odd.proj_mul x
  right := hA.odd.mul_proj x
  norm_le := by
    have h₁ := (show IsSelfAdjoint (A x) from hA.herm x).norm_mul_self
    have h₂ := (show IsSelfAdjoint (B.P x) from B.herm x).norm_mul_self
    rw [hA.sq] at h₁
    rw [B.idem] at h₂
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 (h₁ ▸ le_of_not_gt fun h => ?_)
    nlinarith

/-- The sum of odd fields is odd. -/
theorem isOddField_add (h : B.IsOddField A) (h' : B.IsOddField A') :
    B.IsOddField fun x => A x + A' x where
  continuous := h.continuous.add h'.continuous
  proj_mul x := by rw [Matrix.mul_add, h.proj_mul, h'.proj_mul]
  mul_proj x := by rw [Matrix.add_mul, h.mul_proj, h'.mul_proj]
  equiv e x := by
    rw [FreeFermion.cj_add, Matrix.mul_add, h.equiv, h'.equiv, Matrix.add_mul, smul_add]

/-- The difference of odd fields is odd. -/
theorem isOddField_sub (h : B.IsOddField A) (h' : B.IsOddField A') :
    B.IsOddField fun x => A x - A' x where
  continuous := h.continuous.sub h'.continuous
  proj_mul x := by rw [Matrix.mul_sub, h.proj_mul, h'.proj_mul]
  mul_proj x := by rw [Matrix.sub_mul, h.mul_proj, h'.mul_proj]
  equiv e x := by
    rw [FreeFermion.cj_sub, Matrix.mul_sub, h.equiv, h'.equiv, Matrix.sub_mul, smul_sub]

/-- The conjugate of an odd field by an odd field is odd. -/
theorem isOddField_conj (h : B.IsOddField A) (h' : B.IsOddField A') :
    B.IsOddField fun x => A x * A' x * A x where
  continuous := (h.continuous.matrix_mul h'.continuous).matrix_mul h.continuous
  proj_mul x := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.proj_mul]
  mul_proj x := by rw [Matrix.mul_assoc, h.mul_proj]
  equiv e x := by
    rw [FreeFermion.cj_mul, FreeFermion.cj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.equiv,
      Matrix.smul_mul, Matrix.mul_assoc (A _), h'.equiv, Matrix.mul_smul, smul_smul,
      FreeFermion.sgn_mul_self, one_smul, Matrix.mul_assoc (A _), Matrix.mul_assoc (A' _), h.equiv,
      Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- The anticommuting part of an odd field is odd. -/
theorem isOddField_turn (h : B.IsOddField A) (h' : B.IsOddField A') :
    B.IsOddField fun x => turn (A x) (A' x) :=
  isOddField_add (isOddField_sub h' (isOddField_conj h h'))
    (isOddField_sub h' (isOddField_conj h h'))

/-- The commuting part of an odd field is odd. -/
theorem isOddField_link (h : B.IsOddField A) (h' : B.IsOddField A') :
    B.IsOddField fun x => link (A x) (A' x) :=
  isOddField_add (isOddField_add h h) (isOddField_add h' (isOddField_conj h h'))

omit [DecidableEq n] in
/-- The conjugate of a Hermitian matrix by a Hermitian matrix. -/
theorem isHermitian_conj {T a : Matrix n n ℂ} (hT : T.IsHermitian) (ha : a.IsHermitian) :
    (T * a * T).IsHermitian := by
  simpa only [hT.eq] using isHermitian_mul_mul_conjTranspose T ha

/-- The anticommuting part of a Hermitian matrix. -/
theorem isHermitian_turn {T a : Matrix n n ℂ} (hT : T.IsHermitian) (ha : a.IsHermitian) :
    (turn T a).IsHermitian :=
  (ha.sub (isHermitian_conj hT ha)).add (ha.sub (isHermitian_conj hT ha))

/-- The commuting part of a Hermitian matrix. -/
theorem isHermitian_link {T a : Matrix n n ℂ} (hT : T.IsHermitian) (ha : a.IsHermitian) :
    (link T a).IsHermitian :=
  (hT.add hT).add (ha.add (isHermitian_conj hT ha))

/-- An odd Hermitian field is gapped if it is injective on the band. -/
theorem isGapped_of_injective {h : τ.space → Matrix n n ℂ} (ho : B.IsOddField h)
    (hh : ∀ x, (h x).IsHermitian) (hi : ∀ x v, B.P x *ᵥ v = v → h x *ᵥ v = 0 → v = 0) :
    B.IsGapped h := by
  refine ⟨ho, hh, fun x => mulVec_injective_iff_isUnit.1 fun v v' hv => sub_eq_zero.1 ?_⟩
  have h₀ : (h x + (1 - B.P x)) *ᵥ (v - v') = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    exact hv
  have h₁ : B.P x *ᵥ (v - v') = v - v' := by
    have e := congrArg ((1 - B.P x) *ᵥ ·) h₀
    have e' : (1 - B.P x) * (h x + (1 - B.P x)) = 1 - B.P x := by
      simp [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, ho.proj_mul, B.idem]
    rw [mulVec_mulVec, e', mulVec_zero, sub_mulVec, one_mulVec, sub_eq_zero] at e
    exact e.symm
  refine hi x _ h₁ ?_
  rwa [add_mulVec, sub_mulVec, one_mulVec, h₁, sub_self, add_zero] at h₀

/-- The operator of a chain of sign fields is gapped. -/
theorem isGapped_chainMatrix (σ : Equiv.Perm κ) {T a : κ → τ.space → Matrix n n ℂ}
    (hT : ∀ j, B.IsSign (T j)) (ha : ∀ j, B.IsSign (a j))
    (h : ∀ j x, IsNeighbour (T j x) (T (σ j) x) (a j x) (a (σ j) x)) :
    (copies κ B).IsGapped fun x =>
      comp κ κ n n ℂ (chainMatrix σ (fun j => T j x) fun j => a j x) := by
  have hz : ∀ (c : Prop) [Decidable c] {M : τ.space → Matrix n n ℂ} (_ : B.IsOddField M),
      B.IsOddField fun x => if c then M x else 0 := fun c _ M hM => by
    split_ifs
    · exact hM
    · exact isOddField_zero
  have hz' : ∀ (c : Prop) [Decidable c] {M : Matrix n n ℂ} (_ : M.IsHermitian),
      (if c then M else 0)ᴴ = if c then M else 0 := fun c _ M hM => by
    split_ifs
    · exact hM
    · exact conjTranspose_zero
  refine isGapped_of_injective (isOddField_comp fun i j => isOddField_add (isOddField_add
    (hz _ (isOddField_turn (hT i).odd (ha i).odd)) (hz _ (isOddField_link (hT i).odd (ha i).odd)))
    (hz _ (isOddField_link (hT j).odd (ha j).odd))) (fun x => ?_) fun x v hP hv => ?_
  · refine (conjTranspose_comp _).trans (congrArg _ (Matrix.ext fun i j => ?_))
    rw [conjTranspose_apply, star_eq_conjTranspose, chainMatrix, of_apply, of_apply,
      conjTranspose_add, conjTranspose_add, hz' _ (isHermitian_turn ((hT j).herm x)
      ((ha j).herm x)), hz' _ (isHermitian_link ((hT j).herm x) ((ha j).herm x)),
      hz' _ (isHermitian_link ((hT i).herm x) ((ha i).herm x)), add_right_comm]
    congr 2
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [if_neg hij, if_neg hij.symm]
  · have key := eq_zero_of_isNeighbour σ (fun j => isRangeInvolution (hT j) x)
      (fun j => isRangeInvolution (ha j) x) (fun j => h j x) (v := fun j i => v (j, i))
      (fun j => ?_) fun j => ?_
    · exact funext fun p => congrFun (key p.1) p.2
    · refine Eq.trans ?_ (congrArg (fun w i => w (j, i)) hP)
      refine Eq.trans ?_ (comp_mulVec (diagonal fun _ => B.P x) v j).symm
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [diagonal_apply_ne _ hk.symm, zero_mulVec])
        fun hj => absurd (Finset.mem_univ j) hj, diagonal_apply_eq]
    · exact (chainMatrix_mulVec σ (fun j => T j x) (fun j => a j x) v j).symm.trans
        (congrArg (fun w i => w (σ j, i)) hv)

/-- **The classes along a chain add up to zero.** -/
theorem sum_mk_eq_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) {T a : Fin k → τ.space → Matrix n n ℂ}
    (hT : ∀ j, B.IsSign (T j)) (ha : ∀ j, B.IsSign (a j))
    (h : ∀ j x, IsNeighbour (T j x) (T (σ j) x) (a j x) (a (σ j) x)) :
    ∑ j, ModuleClasses.mk (B.graded (hT j).odd (hT j).sq) = 0 := by
  rw [← mk_diagonal hT]
  refine mk_eq_zero_of_anticomm (isSign_diagonal hT) (isGapped_chainMatrix σ hT ha h) fun x => ?_
  rw [comp_mul, comp_mul, diagonal_mul_chainMatrix σ (fun j => isRangeInvolution (hT j) x)
    (fun j => isRangeInvolution (ha j) x) fun j => h j x]
  rfl

open scoped unitInterval

/-- The opposite sign field has the opposite class. -/
theorem mk_graded_neg {A : τ.space → Matrix n n ℂ} (hA : B.IsSign A) :
    ModuleClasses.mk (B.graded hA.neg.odd hA.neg.sq) = -.mk (B.graded hA.odd hA.sq) := by
  rw [← ModuleClasses.mk_neg (B.graded hA.odd hA.sq)]
  refine congrArg (fun η : B.twisted.Gradation => ModuleClasses.mk (.ofGradation η))
    (TwistedBundle.Gradation.ext_toFun fun x v => Subtype.ext ?_)
  show (-A x) *ᵥ v.1 = -(A x *ᵥ v.1)
  rw [neg_mulVec]

/-- An alternating sum of an odd number of equal terms. -/
theorem sum_alternating {G : Type*} [AddCommGroup G] (g : G) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N + 1), (if Even j then g else -g) = g := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [parity_simps]

/-- A path of fields over a compact base has small steps. -/
theorem exists_small_steps [CompactSpace τ.space] {a : I → τ.space → Matrix n n ℂ}
    (hc : Continuous fun p : I × τ.space => a p.1 p.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s t : I, |(s : ℝ) - t| ≤ 1 / (N + 1) → ∀ x, ‖a s x - a t x‖ ≤ ε := by
  let g : C(I, C(τ.space, Matrix n n ℂ)) := ContinuousMap.curry ⟨_, hc⟩
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun s t hst x => ?_⟩
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f := g s) (g := g t) x).trans
    (h (lt_of_le_of_lt hst hN)).le

/-- **A gradation homotopic to its opposite has class zero.** -/
theorem mk_eq_zero_of_path [CompactSpace τ.space] {a : I → τ.space → Matrix n n ℂ}
    (hc : Continuous fun p : I × τ.space => a p.1 p.2) (ha : ∀ t, B.IsSign (a t))
    (h₁ : ∀ x, a 1 x = -a 0 x) : ModuleClasses.mk (B.graded (ha 0).odd (ha 0).sq) = 0 := by
  obtain ⟨N, hN⟩ := exists_small_steps hc (show (0 : ℝ) < 1 / 16 by norm_num)
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (N + 1) := ⟨_, rfl⟩
  have hK₀ : (0 : ℝ) < K := by
    rw [hK]
    positivity
  have hKe : Even K := hK ▸ even_two_mul _
  let s : Fin (K + 1) → I := fun j => ⟨j / K, by positivity, by
    rw [div_le_one hK₀]
    exact_mod_cast Nat.lt_succ_iff.1 j.2⟩
  let T : Fin (K + 1) → τ.space → Matrix n n ℂ := fun j x => if Even (j : ℕ) then a 0 x else -a 0 x
  have hT : ∀ j, B.IsSign (T j) := fun j => by
    by_cases hj : Even (j : ℕ)
    · simpa only [T, if_pos hj] using ha 0
    · simpa only [T, if_neg hj] using (ha 0).neg
  have e : ∀ j, ModuleClasses.mk (B.graded (hT j).odd (hT j).sq) = if Even (j : ℕ) then
      .mk (B.graded (ha 0).odd (ha 0).sq) else -.mk (B.graded (ha 0).odd (ha 0).sq) := fun j => by
    split_ifs with hj
    · exact mk_graded_congr (hT j) (ha 0) rfl rfl (funext fun x => if_pos hj)
    · rw [← mk_graded_neg (ha 0)]
      exact mk_graded_congr (hT j) (ha 0).neg rfl rfl (funext fun x => if_neg hj)
  have key := sum_mk_eq_zero (finRotate (K + 1)) hT (fun j => ha (s j)) fun j x => ?_
  · rw [Finset.sum_congr rfl fun j _ => e j, Fin.sum_univ_eq_sum_range (fun j => if Even j then
      ModuleClasses.mk (B.graded (ha 0).odd (ha 0).sq) else -.mk (B.graded (ha 0).odd (ha 0).sq)),
      hK, sum_alternating] at key
    exact key
  · rcases eq_or_ne j (Fin.last K) with rfl | hj
    · have hs : s (Fin.last K) = 1 := Subtype.ext (div_self hK₀.ne')
      have hs' : s 0 = 0 := Subtype.ext (by simp [s])
      have hl : T (Fin.last K) = a 0 := funext fun x => if_pos hKe
      have hl' : T 0 = a 0 := funext fun x => if_pos ⟨0, rfl⟩
      exact Or.inr ⟨by rw [finRotate_last, hl, hl'], by rw [finRotate_last, hl, hs'],
        by rw [hs, h₁, hl]⟩
    · have hv : (finRotate (K + 1) j : ℕ) = j + 1 := coe_finRotate_of_ne_last hj
      refine Or.inl ⟨?_, hN _ _ ?_ x⟩
      · simp only [T, hv, Nat.even_add_one]
        split_ifs <;> simp_all
      · have : (s (finRotate (K + 1) j) : ℝ) - s j = 1 / K := by
          simp only [s, hv, Nat.cast_add, Nat.cast_one]
          ring
        rw [this, abs_of_nonneg (by positivity), hK]
        push_cast
        gcongr
        linarith

end Field

section Injective

open scoped unitInterval

variable {τ : EquivariantTwist}

/-- The field of a gradation of a band is determined by the gradation. -/
theorem gradationField_eq {n : Type} [Fintype n] [DecidableEq n] {B : BandFrame τ n}
    {A : τ.space → Matrix n n ℂ} (hA : B.IsSign A) {η : B.twisted.Gradation}
    (h : η = B.gradation hA.odd hA.sq) : B.gradationField η = A := by
  funext x
  have ho := B.isOddField_gradationField η
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have e := congrArg (fun θ : B.twisted.Gradation =>
    (θ.toFun x ((B.P x).mulVecLin.rangeRestrict (Pi.single i 1))).1)
    ((B.gradation_gradationField η).trans h)
  change B.gradationField η x *ᵥ (B.P x *ᵥ _) = A x *ᵥ (B.P x *ᵥ _) at e
  rwa [mulVec_mulVec, mulVec_mulVec, ho.mul_proj, hA.odd.mul_proj] at e

/-- A path of gradations of a band from one given by a sign field to its opposite. -/
theorem mk_eq_zero_of_gradation_path [CompactSpace τ.space] {n : Type} [Fintype n] [DecidableEq n]
    {B : BandFrame τ n} {A : τ.space → Matrix n n ℂ} (hA : B.IsSign A)
    {η : I → B.twisted.Gradation}
    (hη : Continuous fun p : I × Bundle.TotalSpace ℂ B.twisted.bundle.E =>
      (⟨p.2.proj, (η p.1).toFun p.2.proj p.2.snd⟩ : Bundle.TotalSpace ℂ B.twisted.bundle.E))
    (h₀ : η 0 = B.gradation hA.odd hA.sq) (h₁ : η 1 = B.gradation hA.neg.odd hA.neg.sq) :
    ModuleClasses.mk (B.graded hA.odd hA.sq) = 0 := by
  have hF : ∀ t, B.IsOddField (B.gradationField (η t)) := fun t => B.isOddField_gradationField _
  have hF' : ∀ t x, B.gradationField (η t) x * B.gradationField (η t) x = B.P x := fun t =>
    B.gradationField_sq (η t)
  have hS : ∀ t, B.IsSign (B.hermPart (B.gradationField (η t))) := fun t =>
    B.isSign_hermPart (hF t) (hF' t)
  have e₀ : B.hermPart (B.gradationField (η 0)) = A := by
    rw [gradationField_eq hA h₀, hA.hermPart_eq]
  have e₁ : B.hermPart (B.gradationField (η 1)) = fun x => -A x := by
    rw [gradationField_eq hA.neg h₁, hA.neg.hermPart_eq]
  have hc : Continuous fun p : I × τ.space => B.hermPart (B.gradationField (η p.1)) p.2 :=
    BandFrame.continuous_hermPart (B := B) (A := fun t => B.gradationField (η t))
      (B.continuous_gradationField_path η hη) hF hF'
  have key := mk_eq_zero_of_path (a := fun t => B.hermPart (B.gradationField (η t))) hc hS
    fun x => by rw [e₀, e₁]
  rw [← key]
  exact mk_graded_congr hA (hS 0) rfl rfl e₀.symm

variable [CompactSpace τ.space] [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)]

/-- **A bundle whose gradation is homotopic to the opposite one has class zero.** -/
theorem mk_eq_zero_of_homotopic {E : TwistedBundle τ} {η : E.Gradation}
    (h : GradationTriple.Homotopic ⟨E, η, -η⟩) : ModuleClasses.mk (.ofGradation η) = 0 := by
  obtain ⟨N, B, A, hA, hs, hh, f, hf, hg⟩ := GradedTwistedBundle.exists_band (.ofGradation η)
  obtain ⟨u, hu, hu₀, hu₁⟩ := h
  have hS : B.IsSign A := ⟨hA, hh, hs⟩
  refine (ModuleClasses.mk_iso ⟨f, hf, hg⟩).trans (mk_eq_zero_of_gradation_path hS
    (η := fun t => hf.push (u t)) (hf.continuous_push hu) ?_ ?_)
  · refine TwistedBundle.Gradation.ext_toFun fun x v => ?_
    obtain ⟨v, rfl⟩ := (f x).surjective v
    refine Eq.trans ?_ (hg x v)
    simp [hu₀, TwistedBundle.IsIsoMap.push]
  · refine TwistedBundle.Gradation.ext_toFun fun x v => ?_
    obtain ⟨v, rfl⟩ := (f x).surjective v
    have e : (hf.push (u 1)).toFun x (f x v) = -f x (η.toFun x v) := by
      simp [hu₁, TwistedBundle.IsIsoMap.push, TwistedBundle.Gradation.neg_toFun]
    refine e.trans ((congrArg _ (hg x v)).trans (Subtype.ext ?_))
    exact (neg_mulVec _ _).symm

omit [CompactSpace τ.space] [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)] in
/-- The class of the sum of two gradations. -/
theorem mk_gradation_sum {E F : TwistedBundle τ} (a : E.Gradation) (b : F.Gradation) :
    ModuleClasses.mk (.ofGradation (a.sum b)) =
      ModuleClasses.mk (.ofGradation a) + ModuleClasses.mk (.ofGradation b) :=
  ModuleClasses.mk_of_isDirectSum (Supplements.isDirectSum_iff.2
    ⟨fun _ => LinearEquiv.refl ℂ _, ⟨continuous_id, continuous_id, fun _ _ _ _ _ => rfl⟩,
      fun _ _ => rfl⟩)

omit [CompactSpace τ.space] [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)] in
/-- Every class is the class of a gradation. -/
theorem exists_mk_gradation_eq (z : ModuleClasses τ) :
    ∃ (E : TwistedBundle τ) (η : E.Gradation), ModuleClasses.mk (.ofGradation η) = z := by
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine FreeAbelianGroup.induction_on w ?_ ?_ ?_ ?_
  · obtain ⟨E, a, -⟩ := BandFrame.zeroTriple τ
    refine ⟨E.sum E, a.sum (-a), (mk_gradation_sum a (-a)).trans ?_⟩
    rw [ModuleClasses.mk_neg (.ofGradation a)]
    exact add_neg_cancel _
  · rintro ⟨E, η, M, hM⟩
    exact ⟨E, η, (ModuleClasses.mk_iso (P := ⟨E, η, M, hM⟩) (Q := .ofGradation η)
      ⟨_, TwistedBundle.IsIsoMap.refl _, fun _ _ => rfl⟩).symm⟩
  · rintro _ ⟨E, η, h⟩
    exact ⟨E, -η, (ModuleClasses.mk_neg (.ofGradation η)).trans
      (congrArg (fun a : ModuleClasses τ => -a) h)⟩
  · rintro _ _ ⟨E, η, h⟩ ⟨F, θ, k⟩
    exact ⟨E.sum F, η.sum θ, (mk_gradation_sum η θ).trans
      (congrArg₂ (fun a b : ModuleClasses τ => a + b) h k)⟩

variable (τ) in
open KTheory renaming ModuleClasses → GradedClasses in
/-- **The classes of graded bundles embed in Karoubi's group.** -/
theorem injective_toKaroubiK : Function.Injective (ModuleClasses.toKaroubiK τ) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨E, η, rfl⟩ := exists_mk_gradation_eq z
  rw [ModuleClasses.toKaroubiK_mk] at hz
  obtain ⟨⟨F, y, y'⟩, T, hS, hT, h⟩ := (KaroubiK.mk_eq_mk_iff (P := ⟨E, η, -η⟩)).1
    (hz.trans (KaroubiK.mk_of_eq (P := BandFrame.zeroTriple τ) rfl).symm)
  have h₀ : (BandFrame.zeroTriple τ).Homotopic := GradationTriple.homotopic_self _ _
  have h₁ : GradationTriple.Homotopic ⟨E.sum F, η.sum y, (-η).sum y⟩ :=
    ((h₀.sum hT).of_iso h.symm).trans ((GradationTriple.homotopic_self E (-η)).sum hS.reverse)
  have h₂ := h₁.sum (GradationTriple.homotopic_self F (-y))
  have h₃ := ((GradationTriple.homotopic_self E (-η)).sum
    (GradationTriple.homotopic_sum_reverse ⟨F, y, -y⟩)).of_iso
    (Q := ⟨(E.sum F).sum F, ((-η).sum y).sum (-y), ((-η).sum (-y)).sum y⟩)
    ⟨_, (TwistedBundle.isIsoMap_assoc E F F).symm, fun _ _ => rfl, fun _ _ => rfl⟩
  have e : ((-η).sum (-y)).sum y = -((η.sum y).sum (-y)) :=
    TwistedBundle.Gradation.ext_toFun fun x v => Prod.ext rfl (neg_neg _).symm
  have key := mk_eq_zero_of_homotopic (e ▸ h₂.trans h₃)
  rw [mk_gradation_sum, mk_gradation_sum, GradedClasses.mk_neg (.ofGradation y),
    add_neg_cancel_right] at key
  exact key

end Injective

end RefinedNotions

end
