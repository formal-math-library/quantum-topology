import Canon.Lemmas.BandInsulator.ProductTransport
import Canon.Lemmas.FurtherNotions.FredholmK.FrameBundle

/-!
# From Karoubi's group to Fredholm families

The class in the group of Fredholm families of two fields of involutions on a frame is an invariant
of pairs, which gives a homomorphism from Karoubi's group.

## Main results

* `KTheory.isFrameInvariant_of_second`: paths of the second field suffice for an invariant.
* `FurtherNotions.isFrameInvariant_framePairClass`: the class is an invariant.
-/

noncomputable section

open Matrix
open FreeFermion (cj cjVec sgn)
open scoped unitInterval

namespace KTheory

variable {τ : EquivariantTwist}

/-- A sign field of the sum of the bands of two frames is one of the sum of the frames. -/
lemma TwistFrame.isSign_sum_of_band {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {M : TwistFrame τ n} {M' : TwistFrame τ m}
    {A : τ.space → Matrix (n ⊕ m) (n ⊕ m) ℂ} (h : (M.fullBand.sum M'.fullBand).IsSign A) :
    (M.sum M').IsSign A where
  odd := ⟨h.odd.continuous, fun e x => by
    simpa [TwistFrame.fullBand, TwistFrame.band, TwistFrame.sum] using h.odd.equiv e x⟩
  herm := h.herm
  sq x := by simpa [TwistFrame.fullBand, TwistFrame.band] using h.sq x

/-- **An additive invariant of pairs need only be constant along paths of the second field.** -/
theorem isFrameInvariant_of_second {G : Type*} [AddCommGroup G] {f : FramePair τ → G}
    (iso : ∀ P Q : FramePair τ, P.Iso Q → f P = f Q)
    (path : ∀ {N : ℕ} (M : TwistFrame τ (Fin N)) {a : τ.space → Matrix (Fin N) (Fin N) ℂ}
      (ha : M.IsSign a) (b : I → τ.space → Matrix (Fin N) (Fin N) ℂ) (hb : ∀ t, M.IsSign (b t)),
      (Continuous fun p : I × τ.space => b p.1 p.2) →
        f ⟨N, M, a, b 0, ha, hb 0⟩ = f ⟨N, M, a, b 1, ha, hb 1⟩)
    (sum : ∀ P Q : FramePair τ, f (P.sum Q) = f P + f Q)
    (eq : ∀ {N : ℕ} (M : TwistFrame τ (Fin N)) (a : τ.space → Matrix (Fin N) (Fin N) ℂ)
      (ha : M.IsSign a), f ⟨N, M, a, a, ha, ha⟩ = 0) : IsFrameInvariant f := by
  have add {N : ℕ} {M : TwistFrame τ (Fin N)} {a b c : τ.space → Matrix (Fin N) (Fin N) ℂ}
      (ha : M.IsSign a) (hb : M.IsSign b) (hc : M.IsSign c) :
      f ⟨N, M, a, b, ha, hb⟩ + f ⟨N, M, b, c, hb, hc⟩ = f ⟨N, M, a, c, ha, hc⟩ := by
    obtain ⟨F, hFc, hF, h0, h1⟩ := M.fullBand.exists_swap_path (A := b) (A' := c)
      ⟨hb.isOddField, hb.herm, hb.sq_band⟩ ⟨hc.isOddField, hc.herm, hc.sq_band⟩
    have key := path ((M.sum M).reindex finSumFinEquiv) ((ha.sum hb).reindex finSumFinEquiv)
      (fun t x => (F t x).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
      (fun t => (TwistFrame.isSign_sum_of_band (hF t)).reindex finSumFinEquiv)
      (hFc.matrix_submatrix _ _)
    simp only [h0, h1] at key
    rw [← sum]
    refine (Eq.trans key ?_).trans ((sum ⟨N, M, a, c, ha, hc⟩ ⟨N, M, b, b, hb, hb⟩).trans ?_)
    · rfl
    · rw [eq, add_zero]
  refine ⟨iso, fun M a b ha hb hac hbc => ?_, sum, eq⟩
  have h₁ := path M (ha 0) a ha hac
  have h₂ := path M (ha 0) b hb hbc
  have h₃ := add (ha 0) (ha 1) (hb 1)
  rw [eq] at h₁
  rw [← h₁, zero_add] at h₃
  rw [h₂, h₃]

end KTheory

namespace FurtherNotions

open KTheory

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The class is constant along paths of the second field. -/
lemma frameClass_path {M : TwistFrame τ n} {s : τ.space → Matrix n n ℂ} (hs : M.IsSign s)
    (b : I → τ.space → Matrix n n ℂ) (hb : ∀ t, M.IsSign (b t))
    (hc : Continuous fun p : I × τ.space => b p.1 p.2) :
    frameClass hs (hb 0) = frameClass hs (hb 1) :=
  TwistedHilbertBundle.SecondGradation.cls_eq_of_path (fun t => frameGradation hs (hb t))
    (continuous_euclid.comp hc) fun _ _ => isCompactOperator_frameBundle hs _

/-- Equal fields have class zero. -/
lemma frameClass_self {M : TwistFrame τ n} {s : τ.space → Matrix n n ℂ} (hs : M.IsSign s) :
    frameClass hs hs = 0 :=
  (frameGradation hs hs).cls_eq_zero fun _ => (frameGradation hs hs).neg_eq_zero rfl

/-- Unitarily equivalent pairs have one class. -/
lemma frameClass_eq_of_unitary {M : TwistFrame τ n} {M' : TwistFrame τ m}
    {s a : τ.space → Matrix n n ℂ} {s' a' : τ.space → Matrix m m ℂ} (hs : M.IsSign s)
    (ha : M.IsSign a) (hs' : M'.IsSign s') (ha' : M'.IsSign a') {W : τ.space → Matrix m n ℂ}
    (hW : Continuous W) (hl : ∀ x, (W x)ᴴ * W x = 1) (hr : ∀ x, W x * (W x)ᴴ = 1)
    (hop : ∀ e x, M'.U e x * cj (τ.antiFlag e) (W x) = W (τ.liftAct e x) * M.U e x)
    (h₁ : ∀ x, s' x * W x = W x * s x) (h₂ : ∀ x, a' x * W x = W x * a x) :
    frameClass hs ha = frameClass hs' ha' := by
  have hc {A : τ.space → Matrix n n ℂ} {A' : τ.space → Matrix m m ℂ}
      (h : ∀ x, A' x * W x = W x * A x) (x : τ.space) (v : EuclideanSpace ℂ n) :
      euclid (W x) (euclid (A x) v) = euclid (A' x) (euclid (W x) v) := by
    rw [← euclid_mul, ← euclid_mul, h]
  let S : (frameBundle M hs).Splitting (frameBundle M' hs') (.trivial τ) := .ofEquiv
    ⟨fun x => euclid (W x), continuous_euclid.comp hW⟩
    (fun x => ⟨fun (v : EuclideanSpace ℂ m) => ⟨euclid (W x)ᴴ v, by
      show euclid (W x) (euclid (W x)ᴴ v) = v
      rw [← euclid_mul, hr, euclid_one]⟩, norm_euclid (hl x)⟩)
    (fun e x (v : EuclideanSpace ℂ n) => by
      show euclid (W (τ.liftAct e x)) (frameOp M e x v) = frameOp M' e x (euclid (W x) v)
      simp only [frameOp_apply, euclid_apply]
      rw [← FreeFermion.cj_mulVec, mulVec_mulVec, mulVec_mulVec, hop])
    (hc h₁)
  exact TwistedHilbertBundle.SecondGradation.cls_eq_of_equiv S _ _ (hc h₂)

/-- A renaming of the coordinates is unitary. -/
lemma exists_renaming (r : n ≃ m) : ∃ R : Matrix n m ℂ, Rᴴ * R = 1 ∧ R * Rᴴ = 1 ∧
    (∀ b, cj b R = R) ∧ ∀ A : Matrix n n ℂ, R * A.submatrix r.symm r.symm = A * R := by
  refine ⟨(1 : Matrix n n ℂ).submatrix id r.symm, ?_, ?_, fun b => ?_, KTheory.one_submatrix_mul r⟩
  · rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul]
    exact submatrix_one_equiv r.symm
  · rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_id_id]
  · rw [FreeFermion.cj_submatrix, FreeFermion.cj_one]

/-- The class of renamed fields. -/
lemma frameClass_reindex {M : TwistFrame τ n} {s a : τ.space → Matrix n n ℂ} (hs : M.IsSign s)
    (ha : M.IsSign a) (r : n ≃ m) :
    frameClass (hs.reindex r) (ha.reindex r) = frameClass hs ha := by
  obtain ⟨R, hl, hr, hc, h⟩ := exists_renaming r
  exact frameClass_eq_of_unitary (hs.reindex r) (ha.reindex r) hs ha (W := fun _ => R)
    continuous_const (fun _ => hl) (fun _ => hr) (fun e x => by rw [hc]; exact (h _).symm)
    (fun _ => (h _).symm) fun _ => (h _).symm

/-- The class of a block sum. -/
lemma frameClass_sum {M : TwistFrame τ n} {M' : TwistFrame τ m} {s a : τ.space → Matrix n n ℂ}
    {s' a' : τ.space → Matrix m m ℂ} (hs : M.IsSign s) (ha : M.IsSign a) (hs' : M'.IsSign s')
    (ha' : M'.IsSign a') :
    frameClass (hs.sum hs') (ha.sum ha') = frameClass hs ha + frameClass hs' ha' := by
  have h₁ (v : EuclideanSpace ℂ (n ⊕ m)) :
      euclid (fromCols (1 : Matrix n n ℂ) (0 : Matrix n m ℂ)) v =
        WithLp.toLp 2 (v.ofLp ∘ Sum.inl) := by
    simp [euclid_apply, fromCols_mulVec]
  have h₂ (v : EuclideanSpace ℂ (n ⊕ m)) :
      euclid (fromCols (0 : Matrix m n ℂ) (1 : Matrix m m ℂ)) v =
        WithLp.toLp 2 (v.ofLp ∘ Sum.inr) := by
    simp [euclid_apply, fromCols_mulVec]
  have h₃ {A : Matrix n n ℂ} {B : Matrix m m ℂ} (v : EuclideanSpace ℂ (n ⊕ m)) :
      euclid (fromCols (1 : Matrix n n ℂ) (0 : Matrix n m ℂ)) (euclid (fromBlocks A 0 0 B) v) =
        euclid A (euclid (fromCols (1 : Matrix n n ℂ) (0 : Matrix n m ℂ)) v) := by
    simp [h₁, euclid_apply, fromBlocks_mulVec]
  have h₄ {A : Matrix n n ℂ} {B : Matrix m m ℂ} (v : EuclideanSpace ℂ (n ⊕ m)) :
      euclid (fromCols (0 : Matrix m n ℂ) (1 : Matrix m m ℂ)) (euclid (fromBlocks A 0 0 B) v) =
        euclid B (euclid (fromCols (0 : Matrix m n ℂ) (1 : Matrix m m ℂ)) v) := by
    simp [h₂, euclid_apply, fromBlocks_mulVec]
  have h₅ (v : EuclideanSpace ℂ (n ⊕ m)) :
      ‖euclid (fromCols (1 : Matrix n n ℂ) (0 : Matrix n m ℂ)) v‖ ^ 2 +
        ‖euclid (fromCols (0 : Matrix m n ℂ) (1 : Matrix m m ℂ)) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [h₁, h₂, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    rfl
  let S : (frameBundle (M.sum M') (hs.sum hs')).Splitting (frameBundle M hs) (frameBundle M' hs') :=
    { fst := ContinuousMap.const _ (euclid (fromCols 1 0))
      snd := ContinuousMap.const _ (euclid (fromCols 0 1))
      norm_sq := fun x => h₅
      surjective := fun x (v : EuclideanSpace ℂ n) (w : EuclideanSpace ℂ m) =>
        ⟨WithLp.toLp 2 (Sum.elim v.ofLp w.ofLp), h₁ _, h₂ _⟩
      fst_op := fun e x (v : EuclideanSpace ℂ (n ⊕ m)) => by
        refine (h₃ _).trans (congrArg (euclid (M.U e x)) ((h₁ _).trans
          (Eq.trans ?_ (congrArg (conjVec n (τ.antiFlag e)) (h₁ v).symm))))
        cases τ.antiFlag e <;> rfl
      snd_op := fun e x (v : EuclideanSpace ℂ (n ⊕ m)) => by
        refine (h₄ _).trans (congrArg (euclid (M'.U e x)) ((h₂ _).trans
          (Eq.trans ?_ (congrArg (conjVec m (τ.antiFlag e)) (h₂ v).symm))))
        cases τ.antiFlag e <;> rfl
      fst_grading := fun x => h₃
      snd_grading := fun x => h₄ }
  exact TwistedHilbertBundle.SecondGradation.cls_eq_add S _ _ _ (fun x => h₃) fun x => h₄

/-- The class of a pair of fields of involutions. -/
def framePairClass (P : FramePair τ) : FredholmK τ := frameClass P.first_isSign P.second_isSign

/-- **The class is an invariant of pairs.** -/
theorem isFrameInvariant_framePairClass : IsFrameInvariant (framePairClass (τ := τ)) :=
  isFrameInvariant_of_second
    (fun P Q ⟨_, hW, hl, hr, hop, h₁, h₂⟩ => frameClass_eq_of_unitary P.first_isSign
      P.second_isSign Q.first_isSign Q.second_isSign hW hl hr hop h₁ h₂)
    (fun _ _ ha => frameClass_path ha)
    (fun P Q => (frameClass_reindex (P.first_isSign.sum Q.first_isSign)
      (P.second_isSign.sum Q.second_isSign) finSumFinEquiv).trans (frameClass_sum _ _ _ _))
    fun _ _ => frameClass_self

end FurtherNotions

end
