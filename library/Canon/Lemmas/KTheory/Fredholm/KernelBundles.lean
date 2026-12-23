import Canon.Lemmas.KTheory.Fredholm.KernelFrames

/-!
# The class of a kernel bundle

Over a space with trivial involution the kernels of a family of surjective Fredholm operators of the
real Hilbert space `ℓ²` give a Real vector bundle.  Operators that carry the kernels of one family
to those of another give an isomorphism of the bundles.

## Main definitions

* `KTheory.KernelFrame.bundle`: the Real bundle of a frame of the kernels.

## Main results

* `KTheory.KernelFrame.isomorphic_of_inverse`: isomorphisms from operators.
* `KTheory.KernelFrame.exists_shift_isomorphic`: a shift to the left adds a trivial summand.
-/

open Topology Set Filter ContinuousLinearMap Matrix FreeFermion
open FurtherTheory.KPair
open FurtherNotions (seqTail consZero)

noncomputable section

namespace KTheory

section Complexify

variable {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k]
  [DecidableEq k]

/-- The complex matrix of a real linear map. -/
def complexifiedMatrix (u : (n → ℝ) →L[ℝ] (m → ℝ)) : Matrix m n ℂ :=
  (LinearMap.toMatrix' u.toLinearMap).map (algebraMap ℝ ℂ)

omit [Fintype m] [DecidableEq m] in
/-- Its entries. -/
theorem complexifiedMatrix_apply (u : (n → ℝ) →L[ℝ] (m → ℝ)) (i : m) (j : n) :
    complexifiedMatrix u i j = (u (Pi.single j 1) i : ℂ) := by
  simp [complexifiedMatrix, LinearMap.toMatrix'_apply]

omit [Fintype m] [DecidableEq m] in
/-- Real maps are determined by their complex matrices. -/
theorem complexifiedMatrix_injective :
    Function.Injective (complexifiedMatrix : ((n → ℝ) →L[ℝ] (m → ℝ)) → Matrix m n ℂ) :=
  fun _ _ h => ContinuousLinearMap.coe_injective
    (LinearMap.toMatrix'.injective (Matrix.map_injective Complex.ofReal_injective h))

omit [Fintype k] [DecidableEq k] in
/-- Products of the complex matrices of real maps. -/
theorem complexifiedMatrix_mul_eq_iff {u : (m → ℝ) →L[ℝ] (k → ℝ)} {v : (n → ℝ) →L[ℝ] (m → ℝ)}
    {w : (n → ℝ) →L[ℝ] (k → ℝ)} :
    complexifiedMatrix u * complexifiedMatrix v = complexifiedMatrix w ↔ ∀ x, u (v x) = w x := by
  have h : complexifiedMatrix (u ∘L v) = complexifiedMatrix u * complexifiedMatrix v := by
    rw [complexifiedMatrix, ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix'_comp,
      Matrix.map_mul]
    rfl
  rw [← h, complexifiedMatrix_injective.eq_iff, ContinuousLinearMap.ext_iff]
  rfl

omit [Fintype m] [DecidableEq m] in
/-- It is equal to its conjugate. -/
theorem cj_complexifiedMatrix (b : Bool) (u : (n → ℝ) →L[ℝ] (m → ℝ)) :
    cj b (complexifiedMatrix u) = complexifiedMatrix u := by
  cases b
  · rfl
  · ext i j
    simp [cj, complexifiedMatrix_apply]

omit [Fintype m] [DecidableEq m] in
/-- It depends continuously on the map. -/
theorem continuous_complexifiedMatrix {Y : Type*} [TopologicalSpace Y]
    {u : Y → (n → ℝ) →L[ℝ] (m → ℝ)} (hu : Continuous u) :
    Continuous fun y => complexifiedMatrix (u y) :=
  continuous_pi fun i => continuous_pi fun j => by
    simp only [complexifiedMatrix_apply]
    fun_prop

end Complexify

namespace KernelFrame

variable {X : RealSpace} {B B' : X.carrier → RealHilbert →L[ℝ] RealHilbert} {n m : Type} [Fintype n]
  [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The field of projections of a frame. -/
theorem projField (hX : ∀ x, X.conj x = x) (F : KernelFrame B n) :
    ProjField (stdRep n) (RealPhases.act X) fun x => complexifiedMatrix (F.b x ∘L F.a x) where
  continuous := continuous_complexifiedMatrix (by fun_prop)
  herm x := by
    ext i j
    have h := F.symm x (Pi.single i 1) (Pi.single j 1)
    rw [dotProduct_single, single_dotProduct, mul_one, one_mul] at h
    rw [conjTranspose_apply, complexifiedMatrix_apply, complexifiedMatrix_apply]
    exact (Complex.conj_ofReal _).trans (congrArg _ h)
  idem x := complexifiedMatrix_mul_eq_iff.2 fun v => congrArg (F.b x) (F.a_b x _ (F.map_a x v))
  equiv i x := by
    have h : RealPhases.act X i x = x := hX x
    rw [cj_complexifiedMatrix, h]
    simp [stdRep]

/-- The Real bundle of the kernels. -/
def bundle (hX : ∀ x, X.conj x = x) (F : KernelFrame B n) : RealBundle X :=
  RealPhases.fieldBundle (F.projField hX)

/-- **Operators that identify the kernels of two families give an isomorphism of the bundles.** -/
theorem isomorphic_of_inverse (hX : ∀ x, X.conj x = x) (F : KernelFrame B n) (F' : KernelFrame B' m)
    {g g' : X.carrier → RealHilbert →L[ℝ] RealHilbert} (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ x v, B x v = 0 → B' x (g x v) = 0 ∧ g' x (g x v) = v)
    (h' : ∀ x v, B' x v = 0 → B x (g' x v) = 0 ∧ g x (g' x v) = v) :
    (F.bundle hX).Isomorphic (F'.bundle hX) := by
  refine RealPhases.fieldBundle_iso (F.projField hX) (F'.projField hX)
    (a := fun x => complexifiedMatrix (F'.b x ∘L g x ∘L F.a x))
    (b := fun x => complexifiedMatrix (F.b x ∘L g' x ∘L F'.a x))
    ⟨continuous_complexifiedMatrix (by fun_prop), continuous_complexifiedMatrix (by fun_prop),
      fun x => ⟨complexifiedMatrix_mul_eq_iff.2 fun v => ?_,
        complexifiedMatrix_mul_eq_iff.2 fun v => ?_⟩,
      fun x => ⟨complexifiedMatrix_mul_eq_iff.2 fun v => ?_,
        complexifiedMatrix_mul_eq_iff.2 fun v => ?_⟩,
      fun x => complexifiedMatrix_mul_eq_iff.2 fun v => ?_,
      fun x => complexifiedMatrix_mul_eq_iff.2 fun v => ?_, fun i x => ?_, fun i x => ?_⟩
  · exact congrArg (F'.b x) (F'.a_b x _ (h x _ (F.map_a x v)).1)
  · exact congrArg (fun w => F'.b x (g x w)) (F.a_b x _ (F.map_a x v))
  · exact congrArg (F.b x) (F.a_b x _ (h' x _ (F'.map_a x v)).1)
  · exact congrArg (fun w => F.b x (g' x w)) (F'.a_b x _ (F'.map_a x v))
  · exact (congrArg (fun w => F.b x (g' x w)) (F'.a_b x _ (h x _ (F.map_a x v)).1)).trans
      (congrArg (F.b x) (h x _ (F.map_a x v)).2)
  · exact (congrArg (fun w => F'.b x (g x w)) (F.a_b x _ (h' x _ (F'.map_a x v)).1)).trans
      (congrArg (F'.b x) (h' x _ (F'.map_a x v)).2)
  · have hx : RealPhases.act X i x = x := hX x
    rw [cj_complexifiedMatrix, hx]
    simp [stdRep]
  · have hx : RealPhases.act X i x = x := hX x
    rw [cj_complexifiedMatrix, hx]
    simp [stdRep]

/-- Families that differ by invertible operators have isomorphic kernels. -/
theorem isomorphic_of_mul_eq (hX : ∀ x, X.conj x = x) (F : KernelFrame B n) (F' : KernelFrame B' m)
    {g : X.carrier → RealHilbert →L[ℝ] RealHilbert} (hg : Continuous g) (hu : ∀ x, IsUnit (g x))
    (h : ∀ x, B' x * g x = B x) : (F.bundle hX).Isomorphic (F'.bundle hX) := by
  have h1 x v : B' x (g x v) = B x v := congr($(h x) v)
  have h2 x v : g x (Ring.inverse (g x) v) = v := congr($(Ring.mul_inverse_cancel _ (hu x)) v)
  have h3 x v : Ring.inverse (g x) (g x v) = v := congr($(Ring.inverse_mul_cancel _ (hu x)) v)
  exact F.isomorphic_of_inverse hX F' hg (FurtherNotions.continuous_ringInverse hg hu)
    (fun x v hv => ⟨by rw [h1, hv], h3 x v⟩) fun x v hv => ⟨by rw [← h1, h2, hv], h2 x v⟩

/-- Frames pull back. -/
def comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {B : Y → RealHilbert →L[ℝ] RealHilbert} (F : KernelFrame B n) (f : C(Z, Y)) :
    KernelFrame (fun z => B (f z)) n where
  a := F.a.comp f
  b := F.b.comp f
  map_a z := F.map_a (f z)
  a_b z := F.a_b (f z)
  symm z := F.symm (f z)

/-- The bundle of a frame that is pulled back. -/
theorem pullback_bundle {W : RealSpace} (hX : ∀ x, X.conj x = x) (hW : ∀ w, W.conj w = w)
    (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w)) (F : KernelFrame B n) :
    (RealBundle.pullback f hf (F.bundle hX)).Isomorphic ((F.comp f).bundle hW) :=
  RealPhases.pullback_fieldBundle f hf (F.projField hX) ((F.comp f).projField hW)

section Shift

variable {Y : Type*} [TopologicalSpace Y] {B : Y → RealHilbert →L[ℝ] RealHilbert}
  {R : Y → RealHilbert →L[ℝ] RealHilbert}

/-- The first unit vector spans the kernel of the shift to the left. -/
theorem seqTail_eq_zero_iff {x : RealHilbert} :
    seqTail x = 0 ↔ x 0 • (lp.single 2 0 1 : RealHilbert) = x := by
  rw [← lp.single_smul, smul_eq_mul, mul_one]
  constructor
  · intro h
    simpa [h] using FurtherNotions.single_add_consZero_seqTail x
  · intro h
    rw [← h]
    ext k
    exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 0 (x 0) k.succ_ne_zero

/-- The kernels of the operators shifted once to the left have one dimension more. -/
theorem exists_frame_shift (F : KernelFrame B n) (hB : Continuous B) (hR : Continuous R)
    (hBR : ∀ y, B y * R y = 1) :
    ∃ F' : KernelFrame (fun y => seqTail * B y) (n ⊕ Unit), ∀ y v,
      F'.b y (F'.a y v) = Sum.elim (F.b y (F.a y (v ∘ Sum.inl))) (v ∘ Sum.inr) := by
  let a : C(Y, (n ⊕ Unit → ℝ) →L[ℝ] RealHilbert) :=
    ⟨fun y => F.a y ∘L ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Sum.inl i)) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ⊕ Unit => ℝ) (Sum.inr ())).smulRight
        (R y (lp.single 2 0 1)), by fun_prop⟩
  let b : C(Y, RealHilbert →L[ℝ] (n ⊕ Unit → ℝ)) :=
    ⟨fun y => ContinuousLinearMap.pi (Sum.elim
        (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) i) fun _ => 0) ∘L
          F.b y ∘L (1 - R y * B y) +
      (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0 ∘L B y).smulRight (Pi.single (Sum.inr ()) 1), by fun_prop⟩
  have ha y v : a y v = F.a y (v ∘ Sum.inl) + v (Sum.inr ()) • R y (lp.single 2 0 1) := rfl
  have hb y x : b y x = Sum.elim (F.b y (x - R y (B y x))) fun _ => B y x 0 := by
    ext (i | i)
    · simp [b]
    · exact (by simp [b] : b y x (Sum.inr i) = lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0 (B y x))
  have hRB y x : B y (R y x) = x := congr($(hBR y) x)
  have hBa y v : B y (a y v) = v (Sum.inr ()) • lp.single 2 0 1 := by
    rw [ha, map_add, F.map_a, map_smul, hRB, zero_add]
  have hba y v : b y (a y v) = Sum.elim (F.b y (F.a y (v ∘ Sum.inl))) (v ∘ Sum.inr) := by
    rw [hb, hBa, ha, map_smul, add_sub_cancel_right]
    ext (i | i)
    · rfl
    · simp
  refine ⟨{ a := a, b := b, map_a := fun y v => ?_, a_b := fun y x hx => ?_,
            symm := fun y v w => ?_ }, hba⟩
  · show seqTail (B y (a y v)) = 0
    rw [hBa, map_smul, seqTail_eq_zero_iff.2 (by simp), smul_zero]
  · have h1 := seqTail_eq_zero_iff.1 hx
    rw [ha, hb]
    show F.a y (F.b y (x - R y (B y x))) + B y x 0 • R y (lp.single 2 0 1) = x
    rw [F.a_b _ _ (by rw [map_sub, hRB, sub_self]), ← map_smul]
    exact (congrArg (fun z => x - R y (B y x) + R y z) h1).trans (sub_add_cancel _ _)
  · have h := F.symm y (v ∘ Sum.inl) (w ∘ Sum.inl)
    rw [dotProduct, dotProduct] at h
    rw [hba, hba, dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact congrArg (· + _) h

end Shift

/-- The bundle of the kernels of the shifted operators has one more trivial summand. -/
theorem exists_shift_isomorphic (hX : ∀ x, X.conj x = x) (F : KernelFrame B n)
    {R : X.carrier → RealHilbert →L[ℝ] RealHilbert} (hB : Continuous B) (hR : Continuous R)
    (hBR : ∀ x, B x * R x = 1) :
    ∃ F' : KernelFrame (fun x => seqTail * B x) (n ⊕ Unit),
      (F'.bundle hX).Isomorphic ((F.bundle hX).whitneySum (oneReal X Unit)) := by
  obtain ⟨F', hF'⟩ := F.exists_frame_shift hB hR hBR
  refine ⟨F', isomorphic_trans ?_ (RealPhases.fieldBundle_sum (F.projField hX)
    (projField_one X Unit))⟩
  have hP := F'.projField hX
  have key x : fromBlocks (complexifiedMatrix (F.b x ∘L F.a x)) 0 0 (1 : Matrix Unit Unit ℂ) =
      complexifiedMatrix (F'.b x ∘L F'.a x) := by
    have h0 j : (Pi.single (Sum.inr j) 1 : n ⊕ Unit → ℝ) ∘ Sum.inl = 0 := funext fun i => by simp
    have h1 j : (Pi.single (Sum.inl j) 1 : n ⊕ Unit → ℝ) ∘ Sum.inl = Pi.single j 1 :=
      funext fun i => by simp [Pi.single_apply]
    ext (i | i) (j | j) <;> simp [complexifiedMatrix_apply, hF', h0, h1]
  refine RealPhases.fieldBundle_iso hP _ (a := fun x => complexifiedMatrix (F'.b x ∘L F'.a x))
    (b := fun x => complexifiedMatrix (F'.b x ∘L F'.a x)) ⟨hP.continuous, hP.continuous,
      fun x => ⟨?_, hP.idem x⟩, fun x => ⟨hP.idem x, ?_⟩, hP.idem, fun x => ?_, ?_, ?_⟩
  · rw [key, hP.idem]
  · rw [key, hP.idem]
  · rw [key, hP.idem]
  all_goals
    intro i x
    have hx : RealPhases.act X i x = x := hX x
    rw [cj_complexifiedMatrix, hx]
    simp [stdRep, Rep.sum]

end KernelFrame

end KTheory
