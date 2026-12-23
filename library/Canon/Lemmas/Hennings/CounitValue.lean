/-
The surgery formula of a ribbon Hopf algebra with the counit as the linear form.
-/
import Canon.Hennings.BottomTangle
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.UniversalInvariant

/-!
# The surgery formula with the counit

The counit is an algebra map that is unchanged by the antipode and sends both legs of a universal
R-matrix and the balancing element to `1`.  So it sends the universal invariant of every bottom
tangle to `1`, and the surgery formula with the counit in every factor gives `1` on every
presentation.

## Main results

* `Hopf.piTensorForm_counit_universalInvariant`: `(ε ⊗ ⋯ ⊗ ε)(J_T) = 1`.
* `Hennings.surgeryValue_counit`: the formula with the counit has the value `1`.
-/

open TensorProduct Diagram.Sliced

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The counit in every factor is multiplicative. -/
theorem piTensorForm_counit_mul {n : ℕ} (x y : PiTensorProduct k fun _ : Fin n => A) :
    piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A)) (x * y) =
      piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A)) x *
        piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A)) y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod t b =>
      simp only [smul_mul_smul_comm, map_smul, smul_eq_mul, PiTensorProduct.tprod_mul_tprod,
        piTensorForm_tprod, Pi.mul_apply, Bialgebra.counit_mul, Finset.prod_mul_distrib]
      ring
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]

/-- The counit in every factor sends `1` to `1`. -/
theorem piTensorForm_counit_one (n : ℕ) :
    piTensorForm k (fun _ : Fin n => Coalgebra.counit (R := k) (A := A)) 1 = 1 := by
  simp [PiTensorProduct.one_def, piTensorForm_tprod]

/-- The counit in every factor of a pure tensor with one factor that is not `1`. -/
theorem piTensorForm_counit_mulSingle {n : ℕ} (p : Fin n) (a : A) :
    piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A))
        (PiTensorProduct.tprod k (Pi.mulSingle p a)) = Coalgebra.counit (R := k) a := by
  rw [piTensorForm_tprod, Fintype.prod_eq_single p fun q hq => by simp [hq]]
  simp

/-- The counit in every factor of an element put in one factor. -/
theorem piTensorForm_counit_single {n : ℕ} (p : Fin n) (a : A) :
    piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A))
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p a) =
      Coalgebra.counit (R := k) a := by
  rw [PiTensorProduct.singleAlgHom_apply]
  exact piTensorForm_counit_mulSingle p a

/-- The counit in every factor of a two-tensor put in two factors. -/
theorem piTensorForm_counit_pair {n : ℕ} (p q : Fin n) (T : A ⊗[k] A) :
    piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A))
        (LinearMap.mul' k (PiTensorProduct k fun _ : Fin n => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap T)) =
      Coalgebra.counit (R := k) (counitRight k A T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.mul'_apply,
      piTensorForm_counit_mul, piTensorForm_counit_single, counitRight_tmul, map_smul,
      smul_eq_mul]
    ring
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The counit in every factor sends the universal invariant of a bottom tangle to `1`. -/
theorem piTensorForm_counit_universalInvariant (hv : IsRibbonElement k R v) {n : ℕ}
    {w : List (List Diagram.Elementary)} (hw : IsBottomTangle w n) :
    piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A))
      (universalInvariant k R v w n) = 1 := by
  have hR := hv.toIsUniversalRMatrix
  have hT : ∀ T : A ⊗[k] A, T * R = 1 → Coalgebra.counit (R := k) (counitRight k A T) = 1 := by
    intro T hT
    have h : ∀ X Y : A ⊗[k] A, Coalgebra.counit (R := k) (counitRight k A (X * Y)) =
        Coalgebra.counit (R := k) (counitRight k A X) *
          Coalgebra.counit (R := k) (counitRight k A Y) := fun X Y => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
      | tmul a b =>
        induction Y using TensorProduct.induction_on with
        | zero => simp
        | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
        | tmul c d =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, counitRight_tmul, map_smul,
            Bialgebra.counit_mul, smul_eq_mul]
          ring
    have h2 := h T R
    rw [hT, hR.counitRight_eq_one, Bialgebra.counit_one, mul_one,
      Algebra.TensorProduct.one_def, counitRight_tmul, Bialgebra.counit_one, one_smul,
      Bialgebra.counit_one] at h2
    exact h2.symm
  have hεR : Coalgebra.counit (R := k) (counitRight k A R) = 1 := by
    rw [hR.counitRight_eq_one, Bialgebra.counit_one]
  have hεRi := hT _ (Ring.inverse_mul_cancel R hR.isUnit)
  have hεg : Coalgebra.counit (R := k) (balancingElement k R v) = 1 := by
    have h := congrArg (Coalgebra.counit (R := k))
      (Ring.inverse_mul_cancel v hv.isUnit_ribbon)
    rw [Bialgebra.counit_mul, hv.counit_eq, mul_one, Bialgebra.counit_one] at h
    rw [balancingElement, Bialgebra.counit_mul, hR.counit_drinfeldElement, h, one_mul]
  have hεgi : Coalgebra.counit (R := k) (Ring.inverse (balancingElement k R v)) = 1 := by
    have hu : IsUnit (balancingElement k R v) := by
      obtain ⟨a, ha⟩ := hv.isUnit_ribbon
      rw [balancingElement, ← ha, Ring.inverse_unit]
      exact hR.isUnit_drinfeldElement.mul a⁻¹.isUnit
    have h := congrArg (Coalgebra.counit (R := k)) (Ring.inverse_mul_cancel _ hu)
    rwa [Bialgebra.counit_mul, hεg, mul_one, Bialgebra.counit_one] at h
  rw [universalInvariant_of_isBottomTangle _ _ hw, beadProduct]
  have hcode : (tangleBeads w n).length = n := by simp [tangleBeads]
  generalize tangleBeads w n = code at hcode ⊢
  have hlt : ∀ s ∈ beadSlots code, s.1 < n := fun s hs => by
    simp only [beadSlots, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨⟨l, i⟩, hl, b, -, rfl⟩ := hs
    exact hcode ▸ (List.mem_zipIdx' hl).1
  suffices key : ∀ slots : List (ℕ × Bead), (∀ s ∈ slots, s.1 < n) →
      piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A))
        (PiTensorProduct.lift (beadMul k (HopfAlgebra.antipode k) n slots.length slots)
          (List.ofFn (slotElement k R (Ring.inverse R) (balancingElement k R v)
            (Ring.inverse (balancingElement k R v)) slots.length slots)).prod) = 1 from
    key _ hlt
  clear hlt hcode code
  intro slots hlt
  have hmul : ∀ P : PiTensorProduct k fun _ : Fin slots.length => A,
      piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A))
          (PiTensorProduct.lift (beadMul k (HopfAlgebra.antipode k) n slots.length slots) P) =
        piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A)) P := by
    intro P
    induction P using PiTensorProduct.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul_tprod r a =>
      rw [map_smul, map_smul, map_smul, PiTensorProduct.lift.tprod, beadMul,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
        piTensorForm_tprod]
      congr 1
      have hprod : ∀ L : List (PiTensorProduct k fun _ : Fin n => A),
          piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A)) L.prod =
            (L.map (piTensorForm k fun _ => Coalgebra.counit (R := k) (A := A))).prod := by
        intro L
        induction L with
        | nil => simp [piTensorForm_counit_one]
        | cons x L ih =>
          rw [List.prod_cons, piTensorForm_counit_mul, ih, List.map_cons, List.prod_cons]
      rw [hprod, List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hp := hlt _ (List.getElem_mem p.isLt)
      simp only [Function.comp_apply, List.getElem?_eq_getElem p.isLt]
      generalize slots[p.val] = s at hp ⊢
      obtain ⟨i, ⟨c, b₁, b₂, b₃⟩ | b⟩ := s
      · cases b₃ <;> simp [slotMap, show i < n from hp, piTensorForm_counit_mulSingle]
      · simp [slotMap, show i < n from hp, piTensorForm_counit_mulSingle]
  rw [hmul]
  have hslot : ∀ p, piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A))
      (slotElement k R (Ring.inverse R) (balancingElement k R v)
        (Ring.inverse (balancingElement k R v)) slots.length slots p) = 1 := by
    intro p
    unfold slotElement
    split
    · split
      · rw [piTensorForm_counit_pair]
        split <;> assumption
      · exact piTensorForm_counit_one _
    · rw [piTensorForm_counit_single]
      split <;> assumption
    · exact piTensorForm_counit_one _
  generalize hL : List.ofFn _ = L
  have : ∀ x ∈ L, piTensorForm k (fun _ => Coalgebra.counit (R := k) (A := A)) x = 1 := by
    intro x hx
    rw [← hL] at hx
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hx
    exact hslot p
  clear hL
  induction L with
  | nil => simp [piTensorForm_counit_one]
  | cons x L ih =>
    rw [List.prod_cons, piTensorForm_counit_mul, this x List.mem_cons_self, one_mul,
      ih fun y hy => this y (List.mem_cons_of_mem _ hy)]

end Hopf

namespace Hennings

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The surgery formula with the counit as the form has the value `1` on every bottom tangle. -/
theorem surgeryValue_counit (hv : Hopf.IsRibbonElement k R v) {n : ℕ}
    {w : List (List Diagram.Elementary)} (hw : IsBottomTangle w n) (f : Fin n → ℤ) :
    surgeryValue k R v Coalgebra.counit w f = 1 := by
  have hi : Coalgebra.counit (R := k) (Ring.inverse v) = 1 := by
    have h := congrArg (Coalgebra.counit (R := k)) (Ring.inverse_mul_cancel v hv.isUnit_ribbon)
    rwa [Bialgebra.counit_mul, hv.counit_eq, mul_one, Bialgebra.counit_one] at h
  have hz : ∀ m : ℤ, Coalgebra.counit (R := k) (zpowInverse v m) = 1 := fun m => by
    cases m <;> simp [zpowInverse, hv.counit_eq, hi]
  simp [surgeryValue, hi, hv.counit_eq, Hopf.piTensorForm_counit_mul, Hopf.piTensorForm_tprod, hz,
    Hopf.piTensorForm_counit_universalInvariant hv hw, Ring.inverse_one]

end Hennings
