import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.Homology
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The Koszul algebra of an element

For an element `f` of a commutative algebra `P`, the dual numbers `P[ε]` with `ε` in degree one and
`dε = f`: a commutative dg algebra with differential `a + bε ↦ bf`.
-/

universe u v

open CategoryTheory TrivSqZeroExt

namespace FurtherTheory.KoszulAlgebra

variable (k : Type v) [CommRing k] {P : Type u} [CommRing P] [Algebra k P]

variable (P) in
/-- The elements of `P` in degree `0` and the multiples of `ε` in degree `1`. -/
def grading : ℤ → Submodule k (DualNumber P)
  | 0 => LinearMap.ker ((sndHom P P).restrictScalars k)
  | 1 => LinearMap.ker (fstHom k P P).toLinearMap
  | _ => ⊥

theorem mem_grading_zero {x : DualNumber P} : x ∈ grading k P 0 ↔ x.snd = 0 :=
  Iff.rfl

theorem mem_grading_one {x : DualNumber P} : x ∈ grading k P 1 ↔ x.fst = 0 :=
  Iff.rfl

theorem grading_eq_bot {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : grading k P n = ⊥ := by
  match n, h0, h1 with
  | 0, h0, _ => exact absurd rfl h0
  | 1, _, h1 => exact absurd rfl h1
  | .negSucc _, _, _ => rfl
  | (_ + 2 : ℕ), _, _ => rfl

/-- A homogeneous element lies in `P`, is a multiple of `ε` or vanishes. -/
theorem cases_of_mem {n : ℤ} {x : DualNumber P} (hx : x ∈ grading k P n) :
    n = 0 ∧ x.snd = 0 ∨ n = 1 ∧ x.fst = 0 ∨ x = 0 := by
  by_cases h0 : n = 0
  · subst h0
    exact .inl ⟨rfl, hx⟩
  by_cases h1 : n = 1
  · subst h1
    exact .inr (.inl ⟨rfl, hx⟩)
  · rw [grading_eq_bot k h0 h1, Submodule.mem_bot] at hx
    exact .inr (.inr hx)

instance gradedMonoid : SetLike.GradedMonoid (grading k P) where
  one_mem := (mem_grading_zero k).2 rfl
  mul_mem i j a b ha hb := by
    rcases cases_of_mem k ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · rcases cases_of_mem k hb with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | rfl
      · exact (mem_grading_zero k).2 (by simp [h, h'])
      · exact (mem_grading_one k).2 (by simp [h'])
      · simp
    · rcases cases_of_mem k hb with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | rfl
      · exact (mem_grading_one k).2 (by simp [h])
      · rw [show a * b = 0 by ext <;> simp [h, h']]
        exact zero_mem _
      · simp
    · simp

theorem isInternal_grading : DirectSum.IsInternal (grading k P) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    rcases cases_of_mem k hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · have hle : (⨆ (j : ℤ) (_ : j ≠ 0), grading k P j) ≤ grading k P 1 :=
        iSup₂_le fun j hj => by
          by_cases h : j = 1
          · rw [h]
          · rw [grading_eq_bot k hj h]; exact bot_le
      exact TrivSqZeroExt.ext (hle hx') h
    · have hle : (⨆ (j : ℤ) (_ : j ≠ 1), grading k P j) ≤ grading k P 0 :=
        iSup₂_le fun j hj => by
          by_cases h : j = 0
          · rw [h]
          · rw [grading_eq_bot k h hj]; exact bot_le
      exact TrivSqZeroExt.ext h (hle hx')
    · rfl
  · refine eq_top_iff.2 fun x _ => ?_
    rw [← inl_fst_add_inr_snd_eq x]
    exact add_mem (Submodule.mem_iSup_of_mem 0 ((mem_grading_zero k).2 (snd_inl ..)))
      (Submodule.mem_iSup_of_mem 1 ((mem_grading_one k).2 (fst_inr ..)))

noncomputable instance gradedAlgebra : GradedAlgebra (grading k P) :=
  { gradedMonoid k with
    toDecomposition := (isInternal_grading k).chooseDecomposition }

/-- The differential `a + bε ↦ bf`. -/
def differential (f : P) : DualNumber P →ₗ[k] DualNumber P where
  toFun x := inl (x.snd * f)
  map_add' x y := by ext <;> simp [add_mul]
  map_smul' c x := by ext <;> simp

@[simp] theorem fst_differential (f : P) (x : DualNumber P) :
    (differential k f x).fst = x.snd * f :=
  rfl

@[simp] theorem snd_differential (f : P) (x : DualNumber P) : (differential k f x).snd = 0 :=
  rfl

end KoszulAlgebra

open KoszulAlgebra

/-- The Koszul algebra of `f`: the dual numbers `P[ε]` with `ε` in degree `1` and `dε = f`. -/
noncomputable def koszulAlgebra (k : Type v) [CommRing k] {P : Type u} [CommRing P] [Algebra k P]
    (f : P) : CommDGAlgCat.{u} k where
  obj :=
    { carrier := DualNumber P
      deg := grading k P
      d := differential k f
      d_mem := fun {n x} hx => by
        rcases cases_of_mem k hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
        · rw [show differential k f x = 0 by ext <;> simp [h]]
          exact zero_mem _
        · exact (mem_grading_zero k).2 rfl
        · simp
      d_d := fun x => by ext <;> simp
      d_mul := fun {n x} y hx => by
        rcases cases_of_mem k hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
        · ext <;> simp [h, mul_assoc]
        · ext
          · simp [h, mul_right_comm]
          · simp [h, Int.negOnePow_one]
            ring
        · simp }
  property {m n x y} hx hy := by
    show (show DualNumber P from x) * y = _ • ((show DualNumber P from y) * x)
    rcases cases_of_mem k hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
    · simp [mul_comm]
    · rcases cases_of_mem k hy with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | h'
      · simp [mul_comm]
      · ext <;> simp [h, h']
      · simp [h']
    · simp [h]

namespace KoszulAlgebra

variable (k : Type v) [CommRing k] {P Q : Type u} [CommRing P] [Algebra k P] [CommRing Q]
  [Algebra k Q] (f : P)

/-- The generator of degree one. -/
def eps : (koszulAlgebra k f).obj.carrier :=
  (DualNumber.eps : DualNumber P)

theorem eps_mem : eps k f ∈ (koszulAlgebra k f).obj.deg 1 :=
  (mem_grading_one k).2 (fst_inr ..)

/-- The differential of the generator is `f`. -/
theorem d_eps : (koszulAlgebra k f).obj.d (eps k f) = (inl f : DualNumber P) := by
  show differential k f DualNumber.eps = inl f
  ext <;> simp

/-- The elements of `P`, as cycles of degree zero. -/
noncomputable def ofBase : P →ₐ[k] CommDGAlgCat.zeroCycles (koszulAlgebra k f) :=
  (inlAlgHom k P P).codRestrict (CommDGAlgCat.zeroCycles (koszulAlgebra k f)) fun p =>
    ⟨(mem_grading_zero k).2 (snd_inl ..), by
      show differential k f (inl p) = 0
      ext <;> simp⟩

theorem ofBase_coe (p : P) : (ofBase k f p).1 = (inl p : DualNumber P) :=
  rfl

theorem ofBase_bijective : Function.Bijective (ofBase k f) :=
  ⟨fun _ _ h => inl_injective (congrArg Subtype.val h), fun z =>
    ⟨fst (show DualNumber P from z.1), Subtype.ext (TrivSqZeroExt.ext (fst_inl ..)
      ((snd_inl ..).trans ((mem_grading_zero k).1 z.2.1).symm))⟩⟩

/-- An element of `P` is a boundary exactly when it is a multiple of `f`. -/
theorem ofBase_mem_zeroBoundaries (p : P) :
    ofBase k f p ∈ CommDGAlgCat.zeroBoundaries (koszulAlgebra k f) ↔ f ∣ p := by
  constructor
  · rintro ⟨y, -, e⟩
    exact ⟨snd (show DualNumber P from y), by
      rw [mul_comm]
      exact (congrArg fst (e : (_ : DualNumber P) = inl p)).symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨(inr q : DualNumber P), (mem_grading_one k).2 (fst_inr ..), ?_⟩
    show differential k f (inr q) = inl (f * q)
    ext <;> simp [mul_comm]

/-- The homology of degree zero is the quotient of `P` by the multiples of `f`. -/
noncomputable def zeroHomologyEquiv :
    (P ⧸ Ideal.span {f}) ≃ₐ[k] (koszulAlgebra k f).zeroHomology :=
  let e := AlgEquiv.ofBijective (ofBase k f) (ofBase_bijective k f)
  Ideal.quotientEquivAlg _ _ e (by
    ext z
    obtain ⟨p, rfl⟩ := e.surjective z
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact (ofBase_mem_zeroBoundaries k f p).trans (map_dvd_iff e).symm)

end KoszulAlgebra

section Augmentation

variable (k : Type u) [CommRing k] {P Q : Type u} [CommRing P] [Algebra k P] [CommRing Q]
  [Algebra k Q] {f : P}

/-- A map of algebras that kills `f`, on the Koszul algebra: it sends `a + bε` to the value at
`a`. -/
noncomputable def koszulAugmentation (φ : P →ₐ[k] Q) (hφ : φ f = 0) :
    koszulAlgebra k f ⟶ CommDGAlgCat.ofAlgebra k Q :=
  ObjectProperty.homMk
    { toAlgHom := φ.comp (fstHom k P P)
      map_mem := fun {n x} hx => by
        rcases cases_of_mem k hx with ⟨rfl, -⟩ | ⟨rfl, h⟩ | rfl
        · exact CommDGAlgCat.mem_degreeZeroDeg_zero _
        · show φ (fst (show DualNumber P from x)) ∈ _
          rw [h, map_zero]
          exact zero_mem _
        · show φ (fst (0 : DualNumber P)) ∈ _
          rw [fst_zero, map_zero]
          exact zero_mem _
      map_d := fun x => by
        show φ (snd (show DualNumber P from x) * f) = 0
        rw [map_mul, hφ, mul_zero] }

theorem koszulAugmentation_apply (φ : P →ₐ[k] Q) (hφ : φ f = 0) (x : DualNumber P) :
    (koszulAugmentation k φ hφ).hom.toAlgHom x = φ x.fst :=
  rfl

end Augmentation

end FurtherTheory
