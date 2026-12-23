/-
The grading of the state spaces.
-/
import Canon.LinkPoly.FoamEvaluation.StateSpace
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeHomogeneous
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated
import Mathlib.Algebra.DirectSum.Module

/-!
# The grading of the state spaces

A decoration is the sum of its homogeneous components and the evaluation is additive in each
decoration, so a state space is the sum of its parts.  The sum is direct: a class of degree `j`
pairs with a foam with homogeneous decorations of degree `e` to a polynomial of degree `j + e`,
the variables having degree two, and the pairings with these foams determine a class.

* `GlFoam.StateSpace.smul_mem_part`: a polynomial of degree `d` raises the degree by `2 d`.
* `GlFoam.StateSpace.isInternal_part`: a state space is the direct sum of its parts.
-/

namespace GlFoam

open MvPolynomial

/-- A homogeneous component of a symmetric polynomial, as a symmetric polynomial. -/
noncomputable def symmetricComponent {σ R : Type*} [CommRing R] (i : ℕ)
    (p : symmetricSubalgebra σ R) : symmetricSubalgebra σ R :=
  ⟨homogeneousComponent i p.1, fun e => by rw [rename_homogeneousComponent]; rw [p.2 e]⟩

namespace DecoratedFoam

variable {α : Type} [DecidableEq α] {N : ℕ}

/-- If the evaluation of a closed foam is a sum of evaluations of closed foams, then so is its
symmetric polynomial. -/
theorem polynomialValue_eq_sum {ι : Type*} (s : Finset ι) (F : DecoratedFoam α)
    (G : ι → DecoratedFoam α) (hF : F.toFoam.IsClosed) (hG : ∀ i, (G i).toFoam.IsClosed)
    (h : F.evaluation N = ∑ i ∈ s, (G i).evaluation N) (k : Type) [CommRing k] :
    F.polynomialValue N k = ∑ i ∈ s, (G i).polynomialValue N k := by
  have e : F.integralValue N = ∑ i ∈ s, (G i).integralValue N := by
    refine F.integralValue_eq N hF _ ?_
    simp only [AddSubmonoidClass.coe_finsetSum, map_sum, h,
      fun i => (G i).algebraMap_integralValue N (hG i)]
  refine Subtype.ext ?_
  show MvPolynomial.map (Int.castRingHom k) (F.integralValue N).1 = _
  rw [e, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, map_sum]
  rfl

/-- The evaluation is additive in the numerators of decorations of one foam. -/
theorem evaluation_eq_sum {ι : Type*} (s : Finset ι) (F : DecoratedFoam α)
    (d : ι → ∀ f : Triangulation.Facet F.vertex, symmetricSubalgebra (Fin (F.thickness f)) ℤ)
    (h : ∀ c : Colouring N F.toFoam,
      F.numerator c = ∑ i ∈ s, (DecoratedFoam.mk F.toFoam (d i)).numerator c) :
    F.evaluation N = ∑ i ∈ s, (DecoratedFoam.mk F.toFoam (d i)).evaluation N := by
  unfold evaluation
  show _ = ∑ i ∈ s, ∑ c : Colouring N F.toFoam,
    (DecoratedFoam.mk F.toFoam (d i)).colourValue c
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [colourValue, h, map_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]

/-- The monomials of the symmetric polynomial of a closed foam with homogeneous decorations have
the degree of the foam. -/
theorem two_mul_degree_eq_of_mem_support_polynomialValue (F : DecoratedFoam α)
    (hF : F.toFoam.IsClosed) (hh : F.IsHomogeneous) {k : Type} [CommRing k] {d : Fin N →₀ ℕ}
    (hd : d ∈ (F.polynomialValue N k).1.support) : 2 * (d.degree : ℤ) = F.degree N :=
  F.two_mul_degree_eq_of_mem_support hF hh (F.algebraMap_integralValue N hF)
    (support_map_subset _ _ hd)

end DecoratedFoam

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {N : ℕ}

/-- The foam decorated by the homogeneous components of the given degrees of its decorations. -/
noncomputable abbrev componentFoam (F : FoamBetween Γ₀ Γ₁)
    (i : Triangulation.Facet F.vertex → ℕ) : FoamBetween Γ₀ Γ₁ :=
  { F with decoration := fun f => symmetricComponent (i f) (F.decoration f) }

/-- Its decorations are homogeneous. -/
theorem componentFoam_isHomogeneous (F : FoamBetween Γ₀ Γ₁)
    (i : Triangulation.Facet F.vertex → ℕ) : (F.componentFoam i).toDecoratedFoam.IsHomogeneous :=
  fun f => ⟨i f, homogeneousComponent_isHomogeneous _ _⟩

/-- The numerators of a foam are the sums of those of finitely many of its component foams. -/
theorem exists_numerator_eq_sum (F : FoamBetween Γ₀ Γ₁) :
    ∃ s : Finset (Triangulation.Facet F.vertex → ℕ), ∀ c : Colouring N F.toFoam,
      F.numerator c = ∑ i ∈ s, (F.componentFoam i).numerator c := by
  classical
  let _ : Fintype (Triangulation.Facet F.vertex) := Fintype.ofFinite _
  refine ⟨Fintype.piFinset fun f => Finset.range ((F.decoration f).1.totalDegree + 1),
    fun c => ?_⟩
  let e := fun f => rename (R := ℤ) ((c.1 f).orderEmbOfFin (c.2.1 f))
  show ∏ f, e f (F.decoration f).1 = _
  refine (Finset.prod_congr rfl fun f _ => ?_).trans
    ((Finset.prod_univ_sum _ fun f n => e f (homogeneousComponent n (F.decoration f).1)).trans
      (Finset.sum_congr rfl fun i _ => rfl))
  rw [← map_sum, sum_homogeneousComponent]

/-- The evaluation of a stack is additive in the decorations of the lower foam. -/
theorem evaluation_stack_left {ι : Type*} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)
    (s : Finset ι)
    (d : ι → ∀ f : Triangulation.Facet F.vertex, symmetricSubalgebra (Fin (F.thickness f)) ℤ)
    (h : ∀ c : Colouring N F.toFoam,
      F.numerator c = ∑ i ∈ s, (DecoratedFoam.mk F.toFoam (d i)).numerator c) :
    (F.stack G).evaluation N =
      ∑ i ∈ s, (FoamBetween.stack { F with decoration := d i } G).evaluation N := by
  have key := fun c : Colouring N (F.stack G).toFoam => F.numerator_stack G c
  have keys := fun i => FoamBetween.numerator_stack (N := N) { F with decoration := d i } G
  simp only [stack] at key keys ⊢
  refine DecoratedFoam.evaluation_eq_sum s _ _ fun c => ?_
  refine (key c).trans ((congrArg (· * _) (h _)).trans ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (keys i c).symm

/-- The evaluation of a stack is additive in the decorations of the upper foam. -/
theorem evaluation_stack_right {ι : Type*} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)
    (s : Finset ι)
    (d : ι → ∀ f : Triangulation.Facet G.vertex, symmetricSubalgebra (Fin (G.thickness f)) ℤ)
    (h : ∀ c : Colouring N G.toFoam,
      G.numerator c = ∑ i ∈ s, (DecoratedFoam.mk G.toFoam (d i)).numerator c) :
    (F.stack G).evaluation N =
      ∑ i ∈ s, (F.stack { G with decoration := d i }).evaluation N := by
  have key := fun c : Colouring N (F.stack G).toFoam => F.numerator_stack G c
  have keys := fun i => F.numerator_stack (N := N) { G with decoration := d i }
  simp only [stack] at key keys ⊢
  refine DecoratedFoam.evaluation_eq_sum s _ _ fun c => ?_
  refine (key c).trans ((congrArg (_ * ·) (h _)).trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (keys i c).symm

end FoamBetween

namespace StateSpace

variable (N : ℕ) (k : Type) [CommRing k] {Γ : PlaneWeb}

/-- The pairing of classes with a foam out of the web. -/
noncomputable def pairingWith (G : FoamBetween Γ PlaneWeb.empty) :
    StateSpace N k Γ →ₗ[SymPoly N k] SymPoly N k :=
  Submodule.liftQ _ ((foamPairing N k Γ).flip (Finsupp.single G 1)) fun u hu => by
    simp [LinearMap.mem_ker.1 hu]

/-- The pairing of the class of a foam is the evaluation of the composite. -/
theorem pairingWith_foamClass (G : FoamBetween Γ PlaneWeb.empty)
    (F : FoamBetween PlaneWeb.empty Γ) :
    pairingWith N k G (foamClass N k F) = (F.stack G).toDecoratedFoam.polynomialValue N k := by
  show foamPairing N k Γ (Finsupp.single F 1) (Finsupp.single G 1) = _
  simp [foamPairing]

/-- A class that pairs to zero with every foam out of the web is zero. -/
theorem eq_zero_of_pairingWith {x : StateSpace N k Γ}
    (h : ∀ G : FoamBetween Γ PlaneWeb.empty, pairingWith N k G x = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun G b => ?_
    have hG : foamPairing N k Γ u (Finsupp.single G 1) = 0 := h G
    rw [← mul_one b, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, hG]
    simp

/-- The class of a foam is a sum of classes of foams with homogeneous decorations. -/
theorem exists_foamClass_eq_sum (F : FoamBetween PlaneWeb.empty Γ) :
    ∃ s : Finset (Triangulation.Facet F.vertex → ℕ),
      foamClass N k F = ∑ i ∈ s, foamClass N k (F.componentFoam i) := by
  obtain ⟨s, hs⟩ := F.exists_numerator_eq_sum (N := N)
  refine ⟨s, sub_eq_zero.1 (eq_zero_of_pairingWith N k fun G => ?_)⟩
  simp only [map_sub, map_sum, pairingWith_foamClass, sub_eq_zero]
  exact DecoratedFoam.polynomialValue_eq_sum s _
    (fun i => ((F.componentFoam i).stack G).toDecoratedFoam)
    (FoamBetween.isClosed_stack _ _) (fun _ => FoamBetween.isClosed_stack _ _)
    (F.evaluation_stack_left G s _ hs) k

/-- A class that pairs to zero with every foam with homogeneous decorations is zero. -/
theorem eq_zero_of_pairingWith_homogeneous {x : StateSpace N k Γ}
    (h : ∀ G : FoamBetween Γ PlaneWeb.empty, G.toDecoratedFoam.IsHomogeneous →
      pairingWith N k G x = 0) : x = 0 := by
  refine eq_zero_of_pairingWith N k fun G => ?_
  obtain ⟨s, hs⟩ := G.exists_numerator_eq_sum (N := N)
  have e : pairingWith N k G = ∑ i ∈ s, pairingWith N k (G.componentFoam i) := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun F b => ?_)
    have hb : Finsupp.single F b = b • Finsupp.single F (1 : SymPoly N k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [LinearMap.comp_apply, hb, map_smul]
    congr 1
    show pairingWith N k G (foamClass N k F) =
      (∑ i ∈ s, pairingWith N k (G.componentFoam i)) (foamClass N k F)
    simp only [LinearMap.sum_apply, pairingWith_foamClass]
    exact DecoratedFoam.polynomialValue_eq_sum s _
      (fun i => (F.stack (G.componentFoam i)).toDecoratedFoam)
      (FoamBetween.isClosed_stack _ _) (fun _ => FoamBetween.isClosed_stack _ _)
      (F.evaluation_stack_right G s _ hs) k
  rw [e, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => h _ (G.componentFoam_isHomogeneous i)

/-- Two foams with homogeneous decorations pair to a polynomial of the sum of their degrees. -/
theorem two_mul_degree_eq_of_mem_support_pairing (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) (hF : F.toDecoratedFoam.IsHomogeneous)
    (hG : G.toDecoratedFoam.IsHomogeneous) {d : Fin N →₀ ℕ}
    (hd : d ∈ (pairingWith N k G (foamClass N k F)).1.support) :
    2 * (d.degree : ℤ) = F.toDecoratedFoam.degree N + G.toDecoratedFoam.degree N := by
  rw [pairingWith_foamClass] at hd
  by_cases h : (∀ f, (F.decoration f).1 ≠ 0) ∧ ∀ f, (G.decoration f).1 ≠ 0
  · rw [← FoamBetween.stack_decoratedDegree F G N h.1 h.2]
    exact (F.stack G).two_mul_degree_eq_of_mem_support_polynomialValue
      (FoamBetween.isClosed_stack F G) (F.stack_isHomogeneous G hF hG) hd
  · have e : (F.stack G).evaluation N = 0 := Finset.sum_eq_zero fun c _ => by
      rw [DecoratedFoam.colourValue, FoamBetween.numerator_stack]
      simp only [not_and_or, not_forall, not_not] at h
      rcases h with ⟨f, hf⟩ | ⟨f, hf⟩ <;> rw [DecoratedFoam.numerator_eq_zero _ hf] <;> simp
    rw [DecoratedFoam.polynomialValue_eq_sum (∅ : Finset Unit) _
      (fun _ => (F.stack G).toDecoratedFoam) (FoamBetween.isClosed_stack F G)
      (fun _ => FoamBetween.isClosed_stack F G) (by simpa using e) k] at hd
    simp at hd

/-- A class of degree `j` pairs with a foam with homogeneous decorations of degree `e` to a
polynomial of degree `j + e`. -/
theorem two_mul_degree_eq_of_mem_part {j : ℤ} {x : StateSpace N k Γ} (hx : x ∈ part N k Γ j)
    (G : FoamBetween Γ PlaneWeb.empty) (hG : G.toDecoratedFoam.IsHomogeneous) {d : Fin N →₀ ℕ}
    (hd : coeff d (pairingWith N k G x).1 ≠ 0) :
    2 * (d.degree : ℤ) = j + G.toDecoratedFoam.degree N := by
  induction hx using Submodule.span_induction generalizing d with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    rw [map_smul, smul_eq_mul, MulMemClass.coe_mul] at hd
    classical
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul _ _ (mem_support_iff.2 hd))
    have h₁ := two_mul_degree_eq_of_mem_support_pairing N k F G hF hG hb
    have h₂ : a.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.1 ha)
    rw [map_add, Nat.cast_add, h₂, mul_add, h₁]
    ring
  | zero => simp at hd
  | add x y _ _ hx hy =>
    rw [map_add, AddMemClass.coe_add, coeff_add] at hd
    by_cases h : coeff d (pairingWith N k G x).1 = 0
    · exact hy (by simpa [h] using hd)
    · exact hx h
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower] at hd
    exact hx fun h => hd (by simp [h])

/-- Multiplication by a homogeneous polynomial of degree `d` raises the degree by `2 d`. -/
theorem smul_mem_part {p : SymPoly N k} {d : ℕ} (hp : p.1.IsHomogeneous d) {j : ℤ}
    {x : StateSpace N k Γ} (hx : x ∈ part N k Γ j) : p • x ∈ part N k Γ (j + 2 * d) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, n, F, hq, hF, rfl, rfl⟩ := hx
    exact Submodule.subset_span ⟨p * q, d + n, F, hp.mul hq, hF, by push_cast; ring,
      (smul_smul p q _).symm⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm p a x]; exact Submodule.smul_mem _ a hx

/-- The parts of a state space are independent. -/
theorem iSupIndep_part (Γ : PlaneWeb) : iSupIndep (part N k Γ) := fun j => by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  refine eq_zero_of_pairingWith_homogeneous N k fun G hG => Subtype.ext ?_
  ext d
  by_contra h
  rw [ZeroMemClass.coe_zero, coeff_zero] at h
  have h₁ := two_mul_degree_eq_of_mem_part N k hx G hG h
  clear hx
  induction hx' using Submodule.iSup_induction' generalizing d with
  | mem i x hx =>
    rcases eq_or_ne i j with rfl | hij
    · simp only [ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hx
      simp [hx] at h
    · rw [iSup_pos hij] at hx
      exact hij (by linarith [two_mul_degree_eq_of_mem_part N k hx G hG h, h₁])
  | zero => simp at h
  | add x y _ _ hx hy =>
    rw [map_add, AddMemClass.coe_add, coeff_add] at h
    by_cases h' : coeff d (pairingWith N k G x).1 = 0
    · exact hy d (by simpa [h'] using h) h₁
    · exact hx d h' h₁

/-- A state space is the sum of its parts. -/
theorem iSup_part (Γ : PlaneWeb) : ⨆ j, part N k Γ j = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    induction u using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add u v hu hv => rw [Submodule.Quotient.mk_add]; exact add_mem hu hv
    | single F a =>
      obtain ⟨s, hs⟩ := exists_foamClass_eq_sum N k F
      have ea : a = ∑ n ∈ Finset.range (a.1.totalDegree + 1), symmetricComponent n a :=
        Subtype.ext (by
          rw [AddSubmonoidClass.coe_finsetSum]
          exact (sum_homogeneousComponent a.1).symm)
      have e : Submodule.Quotient.mk (Finsupp.single F a) = a • foamClass N k F := by
        rw [foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e, hs, Finset.smul_sum]
      refine sum_mem fun i _ => ?_
      rw [ea, Finset.sum_smul]
      exact sum_mem fun n _ => Submodule.mem_iSup_of_mem _ (Submodule.subset_span
        ⟨symmetricComponent n a, n, F.componentFoam i, homogeneousComponent_isHomogeneous _ _,
          F.componentFoam_isHomogeneous i, rfl, rfl⟩)

/-- A state space is the direct sum of its parts. -/
theorem isInternal_part (Γ : PlaneWeb) : DirectSum.IsInternal (part N k Γ) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_part N k Γ)
    (iSup_part N k Γ)

end StateSpace

end GlFoam
