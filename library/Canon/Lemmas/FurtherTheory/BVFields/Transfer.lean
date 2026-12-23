/-
Isomorphic bundles of fields carry the same structures.
-/
import Canon.Lemmas.FurtherTheory.BVFields.MulVec
import Canon.Lemmas.FurtherTheory.BVFields.Symbol

/-!
# Isomorphisms of bundles of fields

A smooth family of matrices of degree `0` that is inverse on the fibres to another one carries
operators on the fields of one bundle to those of the other, and with them elliptic complexes and
generalised Laplacians.

## Main results

* `FurtherTheory.BV.IsBundleIso.isEllipticComplex`
* `FurtherTheory.BV.IsBundleIso.isGeneralisedLaplacian`
-/

open scoped Manifold ContDiff Matrix
open BVTheory

noncomputable section

namespace FurtherTheory.BV

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E E' : BVTheory.FieldBundle n M}

/-- `A` is an isomorphism of `E` with `E'` and `B` its inverse, both extended by zero on the
complements. -/
structure IsBundleIso (A : M → Matrix (Fin E'.size) (Fin E.size) ℝ)
    (B : M → Matrix (Fin E.size) (Fin E'.size) ℝ) : Prop where
  /-- `A` is smooth. -/
  smooth : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => A x a b
  /-- `B` is smooth. -/
  smooth_inv : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => B x a b
  /-- `A` takes values in the fibres. -/
  proj_mul : ∀ x, E'.proj x * A x = A x
  /-- `B` takes values in the fibres. -/
  proj_mul_inv : ∀ x, E.proj x * B x = B x
  /-- `B` is a left inverse on the fibres. -/
  inv_mul : ∀ x, B x * A x = E.proj x
  /-- `B` is a right inverse on the fibres. -/
  mul_inv : ∀ x, A x * B x = E'.proj x
  /-- `A` keeps the degree. -/
  degree_eq : ∀ x a b, E'.degree a ≠ E.degree b → A x a b = 0
  /-- `B` keeps the degree. -/
  inv_degree_eq : ∀ x a b, E.degree a ≠ E'.degree b → B x a b = 0

/-- The operator carried along. -/
def transport (A : M → Matrix (Fin E'.size) (Fin E.size) ℝ)
    (B : M → Matrix (Fin E.size) (Fin E'.size) ℝ) (Q : FieldOp E) : FieldOp E' :=
  fun u x => A x *ᵥ Q (fun y => B y *ᵥ u y) x

variable {A : M → Matrix (Fin E'.size) (Fin E.size) ℝ}
  {B : M → Matrix (Fin E.size) (Fin E'.size) ℝ}

/-- An order of the operator is one of the transported operator. -/
theorem IsBundleIso.isDiffOpOfOrder (h : IsBundleIso A B) {Q : FieldOp E} {r : ℕ}
    (hQ : IsDiffOpOfOrder (𝓡 n) r Q) : IsDiffOpOfOrder (𝓡 n) r (transport A B Q) := by
  have h1 := (isDiffOpOfOrder_mulVec h.smooth).comp (hQ.comp (isDiffOpOfOrder_mulVec h.smooth_inv))
  rwa [Nat.zero_add, Nat.add_zero] at h1

/-- Iterated commutators commute with transporting. -/
theorem iteratedCommutator_transport (Q : FieldOp E) :
    ∀ (fs : List (M → ℝ)) (u : M → Fin E'.size → ℝ),
      iteratedCommutator fs (transport A B Q) u =
        transport A B (iteratedCommutator fs Q) u := by
  intro fs
  induction fs with
  | nil => exact fun u => rfl
  | cons f fs ih =>
    intro u
    show iteratedCommutator fs (transport A B Q) (f • u) -
      f • iteratedCommutator fs (transport A B Q) u = _
    rw [ih, ih]
    funext x
    have e : (fun y => B y *ᵥ (f • u) y) = f • fun y => B y *ᵥ u y :=
      funext fun y => Matrix.mulVec_smul (B y) (f y) (u y)
    show A x *ᵥ iteratedCommutator fs Q (fun y => B y *ᵥ (f • u) y) x -
        f x • A x *ᵥ iteratedCommutator fs Q (fun y => B y *ᵥ u y) x =
      A x *ᵥ (iteratedCommutator fs Q (f • fun y => B y *ᵥ u y) -
        f • iteratedCommutator fs Q (fun y => B y *ᵥ u y)) x
    rw [e, Pi.sub_apply, Matrix.mulVec_sub, Pi.smul_apply', Matrix.mulVec_smul]

/-- The symbol of the transported operator. -/
theorem IsBundleIso.symbol_transport (h : IsBundleIso A B) {Q : FieldOp E} {r : ℕ}
    (hQ : IsDiffOpOfOrder (𝓡 n) r Q) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (v : Fin E'.size → ℝ) :
    (transport A B Q).symbol r f x v = A x *ᵥ Q.symbol r f x (B x *ᵥ v) := by
  show iteratedCommutator _ (transport A B Q) (fun _ => v) x = _
  rw [iteratedCommutator_transport]
  show A x *ᵥ iteratedCommutator _ Q (fun y => B y *ᵥ v) x = _
  rw [iteratedCommutator_apply_eq_symbol hQ hf (contMDiff_mulVec h.smooth_inv contMDiff_const)]

/-- The inverse kills the complement. -/
theorem IsBundleIso.inv_mul_proj (h : IsBundleIso A B) (x : M) : B x * E'.proj x = B x := by
  rw [← h.mul_inv, ← Matrix.mul_assoc, h.inv_mul, h.proj_mul_inv]

/-- The inverse of the iso is an iso. -/
theorem IsBundleIso.symm (h : IsBundleIso A B) : IsBundleIso B A :=
  ⟨h.smooth_inv, h.smooth, h.proj_mul_inv, h.proj_mul, h.mul_inv, h.inv_mul, h.inv_degree_eq,
    h.degree_eq⟩

/-- Operators on the fields go to operators on the fields. -/
theorem IsBundleIso.isFieldOperator (h : IsBundleIso A B) {Q : FieldOp E} {d : ℤ}
    (hQ : IsFieldOperator d Q) : IsFieldOperator d (transport A B Q) where
  isDiffOp := hQ.isDiffOp.imp fun _ => h.isDiffOpOfOrder
  apply_projectField u _ := by
    funext x
    show A x *ᵥ Q (fun y => B y *ᵥ E'.proj y *ᵥ u y) x = A x *ᵥ Q (fun y => B y *ᵥ u y) x
    simp only [Matrix.mulVec_mulVec, h.inv_mul_proj]
  projectField_apply u _ := by
    funext x
    show E'.proj x *ᵥ A x *ᵥ _ = A x *ᵥ _
    rw [Matrix.mulVec_mulVec, h.proj_mul]
  apply_eq_zero u hu a x hz := by
    show ∑ b, A x a b * Q (fun y => B y *ᵥ u y) x b = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases eq_or_ne (E'.degree a) (E.degree b) with he | he
    · refine mul_eq_zero_of_right _ (hQ.apply_eq_zero _ (contMDiff_mulVec h.smooth_inv hu) b x
        fun y c hc => by
        show ∑ c', B y c c' * u y c' = 0
        refine Finset.sum_eq_zero fun c' _ => ?_
        rcases eq_or_ne (E.degree c) (E'.degree c') with hc' | hc'
        · exact mul_eq_zero_of_right _ (hz y c' (by omega))
        · exact mul_eq_zero_of_left (h.inv_degree_eq y c c' hc') _)
    · exact mul_eq_zero_of_left (h.degree_eq x a b he) _

/-- Transporting commutes with restricting to a degree. -/
theorem IsBundleIso.onDegree_transport (h : IsBundleIso A B) (Q : FieldOp E) (p : ℤ) :
    (transport A B Q).onDegree p = transport A B (Q.onDegree p) := by
  funext u x
  show A x *ᵥ Q (fun y => B y *ᵥ fun a => if E'.degree a = p then u y a else 0) x =
    A x *ᵥ Q (fun y a => if E.degree a = p then (B y *ᵥ u y) a else 0) x
  refine congrArg (fun w => A x *ᵥ Q w x) (funext fun y => funext fun a => ?_)
  show ∑ c, B y a c * (if E'.degree c = p then u y c else 0) =
    if E.degree a = p then ∑ c, B y a c * u y c else 0
  split_ifs with ha
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : E.degree a = E'.degree c
    · rw [if_pos (hc ▸ ha)]
    · rw [h.inv_degree_eq y a c hc, zero_mul, zero_mul]
  · refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : E.degree a = E'.degree c
    · rw [if_neg (hc ▸ ha), mul_zero]
    · rw [h.inv_degree_eq y a c hc, zero_mul]

/-- **Elliptic complexes go to elliptic complexes.** -/
theorem IsBundleIso.isEllipticComplex (h : IsBundleIso A B) {Q : FieldOp E}
    (hQ : IsEllipticComplex Q) : IsEllipticComplex (transport A B Q) where
  isFieldOperator := h.isFieldOperator hQ.isFieldOperator
  apply_apply u hu := by
    have hBu := contMDiff_mulVec h.smooth_inv hu
    obtain ⟨r, hr⟩ := hQ.isFieldOperator.isDiffOp
    have e : (fun y => B y *ᵥ A y *ᵥ Q (fun z => B z *ᵥ u z) y) = Q (fun z => B z *ᵥ u z) := by
      funext y
      rw [Matrix.mulVec_mulVec, h.inv_mul]
      exact congrFun (hQ.isFieldOperator.projectField_apply _ hBu) y
    funext x
    show A x *ᵥ Q (fun y => B y *ᵥ A y *ᵥ Q (fun z => B z *ᵥ u z) y) x = 0
    rw [e, hQ.apply_apply _ hBu]
    exact Matrix.mulVec_zero (A x)
  exists_orders := by
    obtain ⟨r, hord, hex⟩ := hQ.exists_orders
    refine ⟨r, fun p => h.onDegree_transport Q p ▸ h.isDiffOpOfOrder (hord p),
      fun x f hf hne p v hv hdeg h0 => ?_⟩
    rw [h.onDegree_transport, h.symbol_transport (hord p) hf] at h0
    have hq : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        E.projectField (Q.onDegree p u) = Q.onDegree p u := fun u hu =>
      hQ.isFieldOperator.projectField_apply _ (contMDiff_pi_space.2 fun a => by
        by_cases ha : E.degree a = p
        · simpa [ha] using contMDiff_pi_space.1 hu a
        · simpa [ha] using contMDiff_const)
    have hfix : E.proj x *ᵥ (Q.onDegree p).symbol (r p) f x (B x *ᵥ v) =
        (Q.onDegree p).symbol (r p) f x (B x *ᵥ v) :=
      congrFun (projectField_iteratedCommutator hq _
        (fun g hg => List.eq_of_mem_replicate hg ▸ hf) _ contMDiff_const) x
    have h1 : (Q.onDegree p).symbol (r p) f x (B x *ᵥ v) = 0 := by
      rw [← hfix, ← h.inv_mul, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    obtain ⟨w, hw⟩ := hex x f hf hne p (B x *ᵥ v)
      (by rw [Matrix.mulVec_mulVec, h.proj_mul_inv])
      (fun a ha => show ∑ c, B x a c * v c = 0 from Finset.sum_eq_zero fun c _ => by
        by_cases hc : E.degree a = E'.degree c
        · rw [hdeg c (hc ▸ ha), mul_zero]
        · rw [h.inv_degree_eq x a c hc, zero_mul]) h1
    refine ⟨A x *ᵥ w, ?_⟩
    have hp : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        Q.onDegree (p - 1) (E.projectField u) = Q.onDegree (p - 1) u := fun u hu => by
      have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞
          fun y a => if E.degree a = p - 1 then u y a else 0 := contMDiff_pi_space.2 fun a => by
        by_cases ha : E.degree a = p - 1
        · simpa [ha] using contMDiff_pi_space.1 hu a
        · simpa [ha] using contMDiff_const
      refine (congrArg Q ?_).trans (hQ.isFieldOperator.apply_projectField _ hsm)
      funext y a
      show (if E.degree a = p - 1 then ∑ c, E.proj y a c * u y c else 0) =
        ∑ c, E.proj y a c * (if E.degree c = p - 1 then u y c else 0)
      split_ifs with ha
      · refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : E.degree a = E.degree c
        · rw [if_pos (hc ▸ ha)]
        · rw [E.proj_eq_zero y a c hc, zero_mul, zero_mul]
      · refine (Finset.sum_eq_zero fun c _ => ?_).symm
        by_cases hc : E.degree a = E.degree c
        · rw [if_neg (hc ▸ ha), mul_zero]
        · rw [E.proj_eq_zero y a c hc, zero_mul]
    rw [h.onDegree_transport, h.symbol_transport (hord (p - 1)) hf, Matrix.mulVec_mulVec,
      h.inv_mul, symbol_mulVec (hord (p - 1)) hp hf, hw, Matrix.mulVec_mulVec, h.mul_inv, hv]

/-- **Generalised Laplacians go to generalised Laplacians**, with the same inner products. -/
theorem IsBundleIso.isGeneralisedLaplacian (h : IsBundleIso A B) {D : FieldOp E}
    (hD : IsGeneralisedLaplacian D) : IsGeneralisedLaplacian (transport A B D) where
  isFieldOperator := h.isFieldOperator hD.isFieldOperator
  isDiffOp := h.isDiffOpOfOrder hD.isDiffOp
  exists_metric x := by
    obtain ⟨g, hg, hs⟩ := hD.exists_metric x
    refine ⟨g, hg, fun f hf v => ?_⟩
    rw [h.symbol_transport hD.isDiffOp hf, hs f hf, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec (M := E.proj x) (N := B x), h.proj_mul_inv, Matrix.mulVec_mulVec,
      h.mul_inv]

end FurtherTheory.BV
