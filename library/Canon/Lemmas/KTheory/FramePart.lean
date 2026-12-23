import Canon.Lemmas.BandInsulator.FlatField
import Canon.Lemmas.BandInsulator.FrameLift
import Canon.Lemmas.KTheory.GradedKaroubi

/-!
# Parts of a frame with a sign field

An invariant part of a frame that a sign field preserves is a graded twisted bundle.  Its class is
additive and unchanged by intertwiners, and it vanishes if the field anticommutes with another sign
field on the part.

## Main definitions

* `KTheory.TwistFrame.IsPart`: invariant projections that commute with a sign field.
* `KTheory.TwistFrame.IsPart.cls`: the class of the part.

## Main results

* `KTheory.TwistFrame.IsPart.cls_split`: a part split by another one.
* `KTheory.TwistFrame.IsPart.cls_eq`: intertwiners keep the class.
-/

noncomputable section

open Matrix

namespace KTheory

open FreeFermion (cj sgn)

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

namespace BandFrame

variable {B : BandFrame τ n} {B' : BandFrame τ m} {A : τ.space → Matrix n n ℂ}
  {A' : τ.space → Matrix m m ℂ}

/-- An invertible intertwiner of graded bands keeps the class. -/
theorem mk_graded_eq (hA : B.IsSign A) (hA' : B'.IsSign A') {R : τ.space → Matrix m n ℂ}
    {R' : τ.space → Matrix n m ℂ} (hR : B.Intertwines B' R) (hR' : B'.Intertwines B R')
    (hl : ∀ x, R' x * R x = B.P x) (hr : ∀ x, R x * R' x = B'.P x)
    (hc : ∀ x, R x * A x = A' x * R x) :
    ModuleClasses.mk (B.graded hA.odd hA.sq) = .mk (B'.graded hA'.odd hA'.sq) :=
  ModuleClasses.mk_iso ⟨_, isIsoMap_isoMap hR hR' hl hr, fun x v => Subtype.ext (by
    show R x *ᵥ (A x *ᵥ v.1) = A' x *ᵥ (R x *ᵥ v.1)
    rw [mulVec_mulVec, mulVec_mulVec, hc])⟩

/-- The class of a block sum of graded bands. -/
theorem mk_graded_sum (hA : B.IsSign A) (hA' : B'.IsSign A') :
    ModuleClasses.mk ((B.sum B').graded (hA.sum hA').odd (hA.sum hA').sq) =
      .mk (B.graded hA.odd hA.sq) + .mk (B'.graded hA'.odd hA'.sq) :=
  ModuleClasses.mk_of_isDirectSum (Supplements.isDirectSum_iff.2 ⟨_, B.isSumMap_sum B',
    B.gradation_sum_apply B' hA.odd hA.sq hA'.odd hA'.sq (hA.sum hA').odd (hA.sum hA').sq⟩)

end BandFrame

namespace TwistFrame

variable (M : TwistFrame τ n) (M' : TwistFrame τ m)

/-- An even field of Hermitian projections that commutes with a given field. -/
structure IsPart (a P : τ.space → Matrix n n ℂ) : Prop where
  /-- It is even. -/
  even : M.IsEven P
  /-- The projections are Hermitian. -/
  herm : ∀ x, (P x).IsHermitian
  /-- They are idempotent. -/
  idem : ∀ x, P x * P x = P x
  /-- They commute with the field. -/
  comm : ∀ x, a x * P x = P x * a x

variable {M M'} {a P Q : τ.space → Matrix n n ℂ} {a' P' : τ.space → Matrix m m ℂ}

/-- The product of two even fields. -/
theorem IsEven.mul (hP : M.IsEven P) (hQ : M.IsEven Q) : M.IsEven fun x => P x * Q x :=
  ⟨hP.1.matrix_mul hQ.1, fun e x => by
    rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, hP.2, Matrix.mul_assoc, hQ.2, ← Matrix.mul_assoc]⟩

/-- The sum of two even fields. -/
theorem IsEven.add (hP : M.IsEven P) (hQ : M.IsEven Q) : M.IsEven fun x => P x + Q x :=
  ⟨hP.1.add hQ.1, fun e x => by
    rw [FreeFermion.cj_add, Matrix.mul_add, hP.2, hQ.2, Matrix.add_mul]⟩

namespace IsPart

/-- The band of a part. -/
abbrev band (h : M.IsPart a P) : BandFrame τ n := M.band h.even h.herm h.idem

/-- The field on a part. -/
theorem isSign (h : M.IsPart a P) (ha : M.IsSign a) : h.band.IsSign fun x => a x * P x where
  odd := M.isOddField_band h.even h.herm h.idem ha.odd h.comm
  herm x := ((ha.herm x).commute_iff (h.herm x)).1 (h.comm x)
  sq x := by
    show a x * P x * (a x * P x) = P x
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P x), ← h.comm, Matrix.mul_assoc, h.idem,
      ← Matrix.mul_assoc, ha.sq, Matrix.one_mul]

/-- The class of a part with the field on it. -/
def cls (h : M.IsPart a P) (ha : M.IsSign a) : ModuleClasses τ :=
  .mk (h.band.graded (h.isSign ha).odd (h.isSign ha).sq)

/-- The complement of a part. -/
theorem compl (h : M.IsPart a P) : M.IsPart a fun x => 1 - P x where
  even := ⟨continuous_const.sub h.even.1, fun e x => by
    rw [FreeFermion.cj_sub, FreeFermion.cj_one, Matrix.mul_sub, h.even.2, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul]⟩
  herm x := isHermitian_one.sub (h.herm x)
  idem x := by simp [Matrix.mul_sub, Matrix.sub_mul, h.idem]
  comm x := by rw [Matrix.mul_sub, Matrix.sub_mul, h.comm, Matrix.mul_one, Matrix.one_mul]

/-- The intersection of two commuting parts. -/
theorem mul (h : M.IsPart a P) (k : M.IsPart a Q) (hc : ∀ x, P x * Q x = Q x * P x) :
    M.IsPart a fun x => P x * Q x where
  even := h.even.mul k.even
  herm x := ((h.herm x).commute_iff (k.herm x)).1 (hc x)
  idem x := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q x), ← hc, Matrix.mul_assoc, k.idem,
      ← Matrix.mul_assoc, h.idem]
  comm x := by rw [← Matrix.mul_assoc, h.comm, Matrix.mul_assoc, k.comm, Matrix.mul_assoc]

/-- A part in the whole frame. -/
theorem intertwines (h : M.IsPart a P) : h.band.Intertwines M.fullBand P where
  continuous := h.even.1
  proj_mul _ := Matrix.one_mul _
  mul_proj := h.idem
  equiv e x := by
    show M.U e x * cj _ 1 * cj _ (P x) = P _ * (M.U e x * cj _ (P x))
    rw [FreeFermion.cj_one, Matrix.mul_one, ← Matrix.mul_assoc, ← h.even.2, Matrix.mul_assoc,
      ← FreeFermion.cj_mul, h.idem]

/-- The projection onto a part. -/
theorem intertwines_proj (h : M.IsPart a P) : M.fullBand.Intertwines h.band P := by
  simpa only [(h.herm _).eq] using h.intertwines.adjoint

/-- **Intertwiners keep the class of a part.** -/
theorem cls_eq (h : M.IsPart a P) (ha : M.IsSign a) (h' : M'.IsPart a' P') (ha' : M'.IsSign a')
    {L : τ.space → Matrix m n ℂ} {L' : τ.space → Matrix n m ℂ}
    (hL : M.fullBand.Intertwines M'.fullBand L) (hL' : M'.fullBand.Intertwines M.fullBand L')
    (hl : ∀ x, L' x * L x = 1) (hr : ∀ x, L x * L' x = 1) (hP : ∀ x, L x * P x = P' x * L x)
    (hc : ∀ x, L x * a x = a' x * L x) : h.cls ha = h'.cls ha' := by
  have hP' : ∀ x, L' x * P' x = P x * L' x := fun x => by
    rw [← Matrix.mul_one (P' x), ← hr x, ← Matrix.mul_assoc (P' x), ← hP, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hl, Matrix.one_mul]
  refine BandFrame.mk_graded_eq (h.isSign ha) (h'.isSign ha')
    (h'.intertwines_proj.comp (hL.comp h.intertwines))
    (h.intertwines_proj.comp (hL'.comp h'.intertwines)) (fun x => ?_) (fun x => ?_) fun x => ?_
  · show P x * (L' x * P' x) * (P' x * (L x * P x)) = P x
    rw [hP, ← Matrix.mul_assoc (P' x), h'.idem, ← hP, hP', ← Matrix.mul_assoc (P x), h.idem,
      ← Matrix.mul_assoc, Matrix.mul_assoc (P x), hl, Matrix.mul_one, h.idem]
  · show P' x * (L x * P x) * (P x * (L' x * P' x)) = P' x
    rw [hP', ← Matrix.mul_assoc (P x), h.idem, ← hP', hP, ← Matrix.mul_assoc (P' x), h'.idem,
      ← Matrix.mul_assoc, Matrix.mul_assoc (P' x), hr, Matrix.mul_one, h'.idem]
  · show P' x * (L x * P x) * (a x * P x) = a' x * P' x * (P' x * (L x * P x))
    rw [Matrix.mul_assoc (P' x), Matrix.mul_assoc (L x), h.comm, ← Matrix.mul_assoc (P x), h.idem,
      ← h.comm, ← Matrix.mul_assoc (L x), hc, Matrix.mul_assoc (a' x) (P' x),
      ← Matrix.mul_assoc (P' x) (P' x), h'.idem, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← h'.comm, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The class of a block sum of parts. -/
theorem cls_sum (h : M.IsPart a P) (ha : M.IsSign a) (h' : M'.IsPart a' P') (ha' : M'.IsSign a')
    (hs : (M.sum M').IsPart (fun x => fromBlocks (a x) 0 0 (a' x))
      fun x => fromBlocks (P x) 0 0 (P' x)) :
    hs.cls (ha.sum ha') = h.cls ha + h'.cls ha' := by
  refine Eq.trans ?_ (BandFrame.mk_graded_sum (h.isSign ha) (h'.isSign ha'))
  have hU : ∀ e x, hs.band.U e x = (h.band.sum h'.band).U e x := fun e x => by
    show fromBlocks (M.U e x) 0 0 (M'.U e x) * cj _ (fromBlocks (P x) 0 0 (P' x)) =
      fromBlocks (M.U e x * cj _ (P x)) 0 0 (M'.U e x * cj _ (P' x))
    simp [FreeFermion.cj_fromBlocks, fromBlocks_multiply]
  have hE := hs.band.isEvenField_P
  have hE' := (h.band.sum h'.band).isEvenField_P
  have hA := hs.isSign (ha.sum ha')
  refine BandFrame.mk_graded_eq hA ((h.isSign ha).sum (h'.isSign ha'))
    (R := hs.band.P) (R' := hs.band.P)
    ⟨hE.continuous, hE.proj_mul, hE.mul_proj, fun e x => (congrArg (· * _) (hU e x).symm).trans
      (hE.equiv e x)⟩
    ⟨hE.continuous, hE.proj_mul, hE.mul_proj, fun e x => (hE.equiv e x).trans
      (congrArg (_ * ·) (hU e x))⟩ hs.idem hs.idem fun x => ?_
  refine (hA.odd.proj_mul x).trans ((hA.odd.mul_proj x).symm.trans (congrArg (· * _) ?_))
  show fromBlocks (a x) 0 0 (a' x) * fromBlocks (P x) 0 0 (P' x) =
    fromBlocks (a x * P x) 0 0 (a' x * P' x)
  simp [fromBlocks_multiply]

/-- **A part is split by every part commuting with it.** -/
theorem cls_split (h : M.IsPart a P) (ha : M.IsSign a) (k : M.IsPart a Q)
    (hc : ∀ x, P x * Q x = Q x * P x) (hc' : ∀ x, P x * (1 - Q x) = (1 - Q x) * P x) :
    h.cls ha = (h.mul k hc).cls ha + (h.mul k.compl hc').cls ha := by
  have h₁ := h.mul k hc
  have h₂ := h.mul k.compl hc'
  refine Eq.trans ?_ (BandFrame.mk_graded_sum (h₁.isSign ha) (h₂.isSign ha))
  have e₁ : ∀ x, P x * Q x * P x = P x * Q x := fun x => by
    rw [hc, Matrix.mul_assoc, h.idem]
  have e₂ : ∀ x, P x * (1 - Q x) * P x = P x * (1 - Q x) := fun x => by
    rw [hc', Matrix.mul_assoc, h.idem]
  have e₃ : ∀ x, P x * Q x * (P x * (1 - Q x)) = 0 := fun x => by
    rw [← Matrix.mul_assoc, e₁, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, k.idem, sub_self,
      Matrix.mul_zero]
  have e₄ : ∀ x, P x * (1 - Q x) * (P x * Q x) = 0 := fun x => by
    rw [← Matrix.mul_assoc, e₂, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, k.idem, sub_self,
      Matrix.mul_zero]
  have hP : ∀ x, (h₁.band.sum h₂.band).P x = fromBlocks (P x * Q x) 0 0 (P x * (1 - Q x)) :=
    fun x => rfl
  have hU : ∀ e x, (h₁.band.sum h₂.band).U e x =
      fromBlocks (M.U e x * cj (τ.antiFlag e) (P x * Q x)) 0 0
        (M.U e x * cj (τ.antiFlag e) (P x * (1 - Q x))) := fun e x => rfl
  have hR : h.band.Intertwines (h₁.band.sum h₂.band)
      fun x => fromRows (P x * Q x) (P x * (1 - Q x)) := by
    refine ⟨continuous_matrix fun i j => ?_, fun x => ?_, fun x => ?_, fun e x => ?_⟩
    · rcases i with i | i
      · exact h₁.even.1.matrix_elem i j
      · exact h₂.even.1.matrix_elem i j
    · rw [hP, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add,
        h₁.idem, h₂.idem]
    · show fromRows _ _ * P x = _
      rw [fromRows_mul, e₁, e₂]
    · have e' : ∀ A B : Matrix n n ℂ, cj (τ.antiFlag e) (fromRows A B) =
          fromRows (cj (τ.antiFlag e) A) (cj (τ.antiFlag e) B) := fun A B => by
        ext (i | i) j <;> cases τ.antiFlag e <;> simp [cj]
      rw [hU, e', fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add,
        show h.band.U e x = M.U e x * cj (τ.antiFlag e) (P x) from rfl,
        Matrix.mul_assoc, ← FreeFermion.cj_mul, h₁.idem, Matrix.mul_assoc, ← FreeFermion.cj_mul,
        h₂.idem, fromRows_mul, h.even.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e₁, e₂, h₁.even.2,
        h₂.even.2]
  have hR' : (h₁.band.sum h₂.band).Intertwines h.band
      fun x => fromCols (P x * Q x) (P x * (1 - Q x)) := by
    simpa only [conjTranspose_fromRows_eq_fromCols_conjTranspose, (h₁.herm _).eq, (h₂.herm _).eq]
      using hR.adjoint
  refine BandFrame.mk_graded_eq (h.isSign ha) ((h₁.isSign ha).sum (h₂.isSign ha)) hR hR'
    (fun x => ?_) (fun x => ?_) fun x => ?_
  · show fromCols _ _ * fromRows _ _ = P x
    rw [fromCols_mul_fromRows, h₁.idem, h₂.idem, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  · rw [hP, fromRows_mul_fromCols, h₁.idem, h₂.idem, e₃, e₄]
  · show fromRows _ _ * (a x * P x) = fromBlocks (a x * (P x * Q x)) 0 0 (a x * (P x * (1 - Q x))) *
      fromRows _ _
    rw [fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add, fromRows_mul,
      h.comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e₁, e₂, Matrix.mul_assoc (a x), h₁.idem,
      Matrix.mul_assoc (a x), h₂.idem, h₁.comm, h₂.comm]

/-- The class depends on the projections only. -/
theorem cls_congr (h : M.IsPart a P) (ha : M.IsSign a) (h' : M.IsPart a Q) (e : ∀ x, P x = Q x) :
    h.cls ha = h'.cls ha := by
  obtain rfl : P = Q := funext e
  rfl

/-- **A part on which two sign fields are nowhere equal or opposite has class zero**: a third sign
field anticommutes with the first one there. -/
theorem cls_eq_zero {b : τ.space → Matrix n n ℂ} (h : M.IsPart a P) (ha : M.IsSign a)
    (hb : M.IsSign b) (hbP : ∀ x, b x * P x = P x * b x)
    (h₁ : ∀ x v, P x *ᵥ v = v → (a x + b x) *ᵥ v = 0 → v = 0)
    (h₂ : ∀ x v, P x *ᵥ v = v → (a x - b x) *ᵥ v = 0 → v = 0) : h.cls ha = 0 := by
  let w : τ.space → Matrix n n ℂ := fun x => b x - a x * b x * a x
  have hwP : ∀ x, w x * P x = P x * w x := fun x => by
    simp only [w, Matrix.sub_mul, Matrix.mul_sub, hbP]
    rw [Matrix.mul_assoc, h.comm, ← Matrix.mul_assoc, Matrix.mul_assoc (a x), hbP,
      ← Matrix.mul_assoc, h.comm, Matrix.mul_assoc (P x), Matrix.mul_assoc (P x)]
  have haw : ∀ x, a x * w x = -(w x * a x) := fun x => by
    simp only [w, Matrix.mul_sub, Matrix.sub_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha.sq, Matrix.one_mul, Matrix.mul_assoc _ (a x),
      ha.sq, Matrix.mul_one, neg_sub]
  have hw : M.IsOdd w := by
    refine ⟨hb.odd.1.sub ((ha.odd.1.matrix_mul hb.odd.1).matrix_mul ha.odd.1), fun e x => ?_⟩
    have e₁ := ha.odd.2 e x
    have e₂ := hb.odd.2 e x
    have e₃ := FreeFermion.sgn_mul_self (τ.parity e)
    simp only [w, FreeFermion.cj_sub, FreeFermion.cj_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    rw [e₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e₁, Matrix.smul_mul, Matrix.mul_assoc (a _), e₂,
      Matrix.mul_smul, smul_smul, e₃, one_smul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (M.U e x),
      e₁, Matrix.mul_smul, ← Matrix.mul_assoc]
  have hg : h.band.IsGapped fun x => w x * P x := by
    refine ⟨M.isOddField_band h.even h.herm h.idem hw hwP, fun x => ?_, fun x => ?_⟩
    · refine (IsHermitian.commute_iff ?_ (h.herm x)).1 (hwP x)
      refine (hb.herm x).sub ?_
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, (ha.herm x).eq, (hb.herm x).eq,
        Matrix.mul_assoc]
    · refine mulVec_injective_iff_isUnit.1 fun v v' hv => sub_eq_zero.1 ?_
      have h0 : (w x * P x + (1 - P x)) *ᵥ (v - v') = 0 := by
        rw [mulVec_sub, sub_eq_zero]
        exact hv
      generalize v - v' = u at h0 ⊢
      have hu : P x *ᵥ u = u := by
        have e := congrArg ((1 - P x) *ᵥ ·) h0
        have e' : (1 - P x) * (w x * P x + (1 - P x)) = 1 - P x := by
          rw [Matrix.mul_add, h.compl.idem, Matrix.sub_mul, Matrix.one_mul, hwP, ← Matrix.mul_assoc,
            h.idem, sub_self, zero_add]
        simp only [mulVec_mulVec, e', mulVec_zero, sub_mulVec, one_mulVec, sub_eq_zero] at e
        exact e.symm
      have hwu : w x *ᵥ u = 0 := by
        rwa [add_mulVec, sub_mulVec, one_mulVec, hu, sub_self, add_zero, ← mulVec_mulVec, hu] at h0
      have e : (a x + b x) * (a x - b x) = -(a x * w x) := by
        simp only [w, Matrix.mul_sub, Matrix.add_mul, ← Matrix.mul_assoc, ha.sq, hb.sq,
          Matrix.one_mul]
        abel
      refine h₂ x u hu (h₁ x _ ?_ ?_)
      · rw [mulVec_mulVec, Matrix.mul_sub, ← h.comm, ← hbP, ← Matrix.sub_mul, ← mulVec_mulVec, hu]
      · rw [mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, hwu, mulVec_zero, neg_zero]
  have hq := hg.isSign_flatField
  set q := h.band.flatField fun x => w x * P x with hqd
  have hA := h.isSign ha
  have key : ∀ x, q x * (a x * P x) = -(a x * P x * q x) := fun x => by
    have hAw : a x * P x * (w x * P x) = -(w x * P x * (a x * P x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P x), ← hwP, Matrix.mul_assoc (w x), h.idem,
        ← Matrix.mul_assoc, haw, Matrix.neg_mul, Matrix.mul_assoc (w x) (P x),
        ← Matrix.mul_assoc (P x), ← h.comm, Matrix.mul_assoc (a x), h.idem, Matrix.mul_assoc]
    have hA₁ : ∀ X, a x * P x * (a x * P x * X) = P x * X := fun X => by
      rw [← Matrix.mul_assoc, hA.sq x]; rfl
    have hA₂ : ∀ X, P x * (a x * P x * X) = a x * P x * X := fun X => by
      rw [← Matrix.mul_assoc]; exact congrArg (· * X) (hA.odd.proj_mul x)
    have hA₃ : a x * P x * P x = a x * P x := hA.odd.mul_proj x
    have hA₄ : P x * (a x * P x) = a x * P x := hA.odd.proj_mul x
    have hA₅ : a x * P x * (a x * P x) = P x := hA.sq x
    have hq₁ : ∀ X, q x * (q x * X) = P x * X := fun X => by
      rw [← Matrix.mul_assoc, hq.sq x]; rfl
    have hq₂ : ∀ X, P x * (q x * X) = q x * X := fun X => by
      rw [← Matrix.mul_assoc]; exact congrArg (· * X) (hq.odd.proj_mul x)
    have hw₁ : ∀ X, a x * P x * (w x * P x * X) = -(w x * P x * (a x * P x * X)) := fun X => by
      rw [← Matrix.mul_assoc, hAw, Matrix.neg_mul, Matrix.mul_assoc]
    have hqw : ∀ X, q x * (w x * P x * X) = w x * P x * (q x * X) := fun X => by
      rw [← Matrix.mul_assoc, hg.flatField_comm x, Matrix.mul_assoc]
    have hAh := hA.herm x
    have hpos := fun v => hg.pos_flatField x (v := v)
    have huniq := hg.flatField_unique (A := -(a x * P x * (q x * (a x * P x)))) x
    beta_reduce at hpos huniq hAh
    generalize a x * P x = A at *
    generalize w x * P x = W at *
    have hJ : -(A * (q x * A)) = q x := by
      refine huniq ?_ ?_ ?_ ?_ fun v hv hv0 => ?_
      · exact (Matrix.mul_neg _ _).trans (congrArg _ (hA₂ _))
      · rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        exact congrArg (fun X => -(A * (q x * X))) hA₃
      · rw [neg_mul_neg]
        simp only [Matrix.mul_assoc, hA₁, hq₂, hq₁, hA₄, hA₅]
        rfl
      · simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hAw, hqw, hw₁, neg_neg]
      · have hv' : P x *ᵥ v = v := hv
        have e : W * -(A * (q x * A)) = A * (W * q x * A) := by
          rw [Matrix.mul_assoc W, hw₁, Matrix.mul_neg]
        have e' : A *ᵥ (A *ᵥ v) = v := by rw [mulVec_mulVec, hA₅, hv']
        have hp := hpos (A *ᵥ v) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) hA₄))
          fun h0 => hv0 (by rw [← e', h0, mulVec_zero])
        rwa [star_mulVec, hAh.eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc, ← e] at hp
    have e := congrArg (A * ·) hJ
    simp only [Matrix.mul_neg, hA₁, hq₂] at e
    rw [← e, neg_neg]
  exact ModuleClasses.mk_of_hasOddInvolution (Supplements.hasOddInvolution_of_gradation
    (h.band.gradation hq.odd hq.sq) fun x v => Subtype.ext (by
      show q x *ᵥ ((a x * P x) *ᵥ v.1) = -((a x * P x) *ᵥ (q x *ᵥ v.1))
      rw [mulVec_mulVec, mulVec_mulVec, key, neg_mulVec]))

end IsPart

end TwistFrame

end KTheory

end
