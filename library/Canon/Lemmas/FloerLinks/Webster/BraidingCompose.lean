import Canon.Lemmas.FloerLinks.Webster.BraidingStack

/-!
# The product of the bimodules of crossed red strands

When the inversions of `σ` and `τ` add up to those of `τ * σ`, putting a diagram over another gives
a bilinear map `B_σ × B_τ → B_(τσ)`. It is balanced over the algebra between the two, commutes with
the two outer actions and adds the degrees.

## Main definitions

* `FloerLinks.Webster.composeBraiding`: the product `B_σ × B_τ → B_(τσ)`.

## Main results

* `composeBraiding_balanced`: it is balanced over the middle algebra.
* `composeBraiding_smul`, `composeBraiding_op_smul`: it commutes with the outer actions.
* `composeBraiding_mem_deg`: it adds the degrees.
-/

universe u v

open MulOpposite

namespace FloerLinks.Webster

open KLR KLR.WStendhalDiagram
open StendhalAlgebra (Gen genTop genBottom)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} {lam lam' : Fin l → I → ℕ}
  {ν : Multiset I} {σ τ : Equiv.Perm (Fin l)}

/-! ### Generating diagrams -/

/-- Putting a list over commutes with generating diagrams at the bottom. -/
theorem relabelRaw_rawGenBottom {lam'' : Fin l → I → ℕ} (g : Gen lam'' ν)
    (y : Raw lam ν →₀ k) :
    relabelRaw lam' (rawGenBottom g y) = rawGenBottom g (relabelRaw lam' y) := by
  classical
  refine LinearMap.congr_fun (raw_ext (f := relabelRaw lam' ∘ₗ rawGenBottom g)
    (g := rawGenBottom g ∘ₗ relabelRaw lam') fun ⟨b, D, t⟩ => ?_) y
  simp only [LinearMap.comp_apply, rawGenBottom, Finsupp.linearCombination_single, one_smul,
    relabelRaw_single]
  by_cases h : b = (genTop g).relabel lam
  · rw [if_pos h, relabelRaw_single, if_pos (congrArg (StendhalTriple.relabel lam') h :),
      List.map_append, relabelPiece_genPieces]
  · rw [if_neg h, map_zero, if_neg fun e => h (congrArg (StendhalTriple.relabel lam) e :)]

/-- A basis diagram is the value of its list. -/
theorem exists_of_eq_toSpan (x : WStendhalModule.Index lam σ ν) :
    ∃ D : List (Piece lam ν), IsStack D (x.1.relabel lam) x.2.1 ∧ IsReducedFor σ D ∧
      WStendhalModule.of x = toSpan (k := k) σ (Finsupp.single (x.1.relabel lam, D, x.2.1) 1) := by
  obtain ⟨b, t, d⟩ := x
  induction d using Quot.ind with
  | mk D =>
    exact ⟨D.1, D.2.1, D.2.2,
      ((toSpan_of (k := k) D.2.1 D.2.2).trans rfl :
        _ = WStendhalModule.of ⟨b, t, Quot.mk _ D⟩).symm⟩

/-- A generating diagram at the top acts on lists. -/
theorem topGen_toSpan {lam'' : Fin l → I → ℕ} (g : Gen lam'' ν) (y : Raw lam ν →₀ k) :
    (WStendhalModule.topValue k lam σ ν).gen g (toSpan σ y) = toSpan σ (rawGen g y) :=
  LinearMap.congr_fun (topGen_comp_toSpan g) y

/-- A generating diagram at the bottom acts on lists. -/
theorem bottomGen_toSpan {lam'' : Fin l → I → ℕ} (g : Gen lam'' ν) (y : Raw lam ν →₀ k) :
    ((WStendhalModule.bottomValue k lam σ ν).gen g).unop (toSpan σ y) =
      toSpan σ (rawGenBottom g y) :=
  LinearMap.congr_fun (bottomGen_comp_toSpan g) y

variable (hlen : inversions (τ * σ) = inversions σ + inversions τ)

/-- A generating diagram between the two diagrams may be attached to either. -/
theorem composeSpan_gen_balanced {lam'' : Fin l → I → ℕ} (g : Gen lam'' ν)
    (z : WStendhalModule k lam σ ν) (w : WStendhalModule k (lam ∘ ⇑σ⁻¹) τ ν) :
    composeSpan hlen (((WStendhalModule.bottomValue k lam σ ν).gen g).unop z) w =
      composeSpan hlen z ((WStendhalModule.topValue k (lam ∘ ⇑σ⁻¹) τ ν).gen g w) := by
  induction z using WStendhalModule.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | smul x r =>
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    induction w using WStendhalModule.induction_linear with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | smul y s =>
      simp only [map_smul]
      congr 1
      obtain ⟨b, t, d⟩ := x
      obtain ⟨a, c, d'⟩ := y
      induction d using Quot.ind with
      | mk D =>
        induction d' using Quot.ind with
        | mk D' =>
          change composeSpan hlen (((WStendhalModule.bottomValue k lam σ ν).gen g).unop
              (WStendhalModule.of ⟨b, t, WStendhalDiagram.mk D.1 D.2.1 D.2.2⟩))
              (WStendhalModule.of ⟨a, c, WStendhalDiagram.mk D'.1 D'.2.1 D'.2.2⟩) =
            composeSpan hlen (WStendhalModule.of ⟨b, t, WStendhalDiagram.mk D.1 D.2.1 D.2.2⟩)
              ((WStendhalModule.topValue k (lam ∘ ⇑σ⁻¹) τ ν).gen g
                (WStendhalModule.of ⟨a, c, WStendhalDiagram.mk D'.1 D'.2.1 D'.2.2⟩))
          classical
          conv_lhs =>
            enter [1, 2]
            rw [show WStendhalModule.of ⟨b, t, WStendhalDiagram.mk D.1 D.2.1 D.2.2⟩ =
              toSpan (k := k) σ (Finsupp.single (b.relabel lam, D.1, t) 1) from
              (toSpan_of D.2.1 D.2.2).symm,
              bottomGen_toSpan]
          conv_rhs =>
            enter [2]
            rw [show WStendhalModule.of ⟨a, c, WStendhalDiagram.mk D'.1 D'.2.1 D'.2.2⟩ =
              toSpan (k := k) τ (Finsupp.single (a.relabel (lam ∘ ⇑σ⁻¹), D'.1, c) 1) from
              (toSpan_of D'.2.1 D'.2.2).symm,
              topGen_toSpan]
          rw [composeSpan_toSpan_left, composeSpan_toSpan_right]
          congr 1
          simp only [rawGenBottom, rawGen, Finsupp.linearCombination_single, one_smul]
          by_cases h1 : b.relabel lam = (genTop g).relabel lam
          · rw [if_pos h1, underRaw_single]
            by_cases h2 : c = (genBottom g).relabel _
            · subst h2
              rw [if_pos rfl, if_pos rfl, overRaw, LinearMap.comp_apply, relabelRaw_single,
                prepend, Finsupp.linearCombination_single, one_smul,
                if_pos (h1 ▸ D.2.1), List.map_append, relabelPiece_genPieces,
                List.append_assoc]
            · rw [if_neg fun e : (genBottom g).relabel lam = c.relabel lam =>
                h2 (congrArg (StendhalTriple.relabel (lam ∘ ⇑σ⁻¹)) e.symm :),
                if_neg h2, map_zero]
          · rw [if_neg h1, map_zero]
            by_cases h2 : c = (genBottom g).relabel _
            · subst h2
              rw [if_pos rfl, overRaw, LinearMap.comp_apply, relabelRaw_single, prepend,
                Finsupp.linearCombination_single, one_smul,
                if_neg fun h => h1 (D.2.1.bottom_unique h)]
            · rw [if_neg h2, map_zero]

/-- A generating diagram at the top of the upper diagram stays at the top. -/
theorem composeSpan_topGen {lam'' : Fin l → I → ℕ} (g : Gen lam'' ν)
    (z : WStendhalModule k lam σ ν) (w : WStendhalModule k (lam ∘ ⇑σ⁻¹) τ ν) :
    composeSpan hlen ((WStendhalModule.topValue k lam σ ν).gen g z) w =
      (WStendhalModule.topValue k lam (τ * σ) ν).gen g (composeSpan hlen z w) := by
  induction w using WStendhalModule.induction_linear with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | smul y s =>
    simp only [map_smul]
    congr 1
    induction z using WStendhalModule.induction_linear with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
    | smul x r =>
      simp only [map_smul, LinearMap.smul_apply]
      congr 1
      obtain ⟨D, hD, hr, hx⟩ := exists_of_eq_toSpan (k := k) x
      obtain ⟨a, c, d'⟩ := y
      induction d' using Quot.ind with
      | mk D' =>
        change composeSpan hlen ((WStendhalModule.topValue k lam σ ν).gen g (WStendhalModule.of x))
            (WStendhalModule.of ⟨a, c, WStendhalDiagram.mk D'.1 D'.2.1 D'.2.2⟩) =
          (WStendhalModule.topValue k lam (τ * σ) ν).gen g (composeSpan hlen (WStendhalModule.of x)
            (WStendhalModule.of ⟨a, c, WStendhalDiagram.mk D'.1 D'.2.1 D'.2.2⟩))
        rw [hx, topGen_toSpan, composeSpan_toSpan_left, composeSpan_toSpan_left, underRaw_rawGen,
          topGen_toSpan]

/-- A generating diagram at the bottom of the lower diagram stays at the bottom. -/
theorem composeSpan_bottomGen {lam'' : Fin l → I → ℕ} (g : Gen lam'' ν)
    (z : WStendhalModule k lam σ ν) (w : WStendhalModule k (lam ∘ ⇑σ⁻¹) τ ν) :
    composeSpan hlen z (((WStendhalModule.bottomValue k (lam ∘ ⇑σ⁻¹) τ ν).gen g).unop w) =
      ((WStendhalModule.bottomValue k lam (τ * σ) ν).gen g).unop (composeSpan hlen z w) := by
  induction z using WStendhalModule.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | smul x r =>
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    induction w using WStendhalModule.induction_linear with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | smul y s =>
      simp only [map_smul]
      congr 1
      obtain ⟨D', hD', hr', hy⟩ := exists_of_eq_toSpan (k := k) y
      obtain ⟨b, t, d⟩ := x
      induction d using Quot.ind with
      | mk D =>
        change composeSpan hlen (WStendhalModule.of ⟨b, t, WStendhalDiagram.mk D.1 D.2.1 D.2.2⟩)
            (((WStendhalModule.bottomValue k (lam ∘ ⇑σ⁻¹) τ ν).gen g).unop
              (WStendhalModule.of y)) =
          ((WStendhalModule.bottomValue k lam (τ * σ) ν).gen g).unop
            (composeSpan hlen (WStendhalModule.of ⟨b, t, WStendhalDiagram.mk D.1 D.2.1 D.2.2⟩)
              (WStendhalModule.of y))
        rw [hy, bottomGen_toSpan, composeSpan_toSpan_right, composeSpan_toSpan_right, overRaw,
          LinearMap.comp_apply, relabelRaw_rawGenBottom, ← rawGenBottom_prepend, bottomGen_toSpan]
        rfl

/-- The degree of a list, read for the labels above a stack. -/
theorem stackDegree_relabel {A : Type*} [AddCommGroupWithOne A] (C : QuantumGroup.CartanDatum I)
    (pair : Fin l → Fin l → A) (ρ π : Equiv.Perm (Fin l)) (D : List (Piece (lam ∘ ⇑ρ) ν)) :
    stackDegree C pair (ρ * π) (D.map (relabelPiece lam)) =
      stackDegree C (fun a b => pair (ρ a) (ρ b)) π D := by
  induction D generalizing π with
  | nil => rfl
  | cons p D ih =>
    have h1 : (relabelPiece lam p).redPerm = p.redPerm := by
      rcases p with p | ⟨m, s⟩ <;> rfl
    have h2 : Piece.degree C pair (ρ * π) (relabelPiece lam p) =
        Piece.degree C (fun a b => pair (ρ a) (ρ b)) π p := by
      rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> rfl
    rw [List.map_cons, stackDegree, stackDegree, h1, h2, mul_assoc, ih]

/-- A diagram over a diagram has the sum of their degrees. -/
theorem composeSpan_of_mem_span {A : Type*} [AddCommGroupWithOne A]
    (C : QuantumGroup.CartanDatum I) (pair : Fin l → Fin l → A)
    (x : WStendhalModule.Index lam σ ν) (y : WStendhalModule.Index (lam ∘ ⇑σ⁻¹) τ ν) :
    composeSpan (k := k) hlen (WStendhalModule.of x) (WStendhalModule.of y) = 0 ∨
      ∃ z : WStendhalModule.Index lam (τ * σ) ν,
        composeSpan (k := k) hlen (WStendhalModule.of x) (WStendhalModule.of y) =
          WStendhalModule.of z ∧
        pairDegree C pair z.2.2 = pairDegree C pair x.2.2 +
          pairDegree C (fun a b => pair (σ⁻¹ a) (σ⁻¹ b)) y.2.2 := by
  rw [composeSpan_of, composeDiagram]
  split_ifs with h
  · refine Or.inr ⟨_, rfl, ?_⟩
    obtain ⟨b, t, d⟩ := x
    obtain ⟨a, c, d'⟩ := y
    induction d using Quot.ind with
    | mk D =>
      induction d' using Quot.ind with
      | mk D' =>
        show stackDegree C pair 1 (D.1 ++ D'.1.map (relabelPiece lam)) =
          stackDegree C pair 1 D.1 + stackDegree C (fun a b => pair (σ⁻¹ a) (σ⁻¹ b)) 1 D'.1
        rw [stackDegree_append, D.2.2.1, one_mul, ← stackDegree_relabel C pair σ⁻¹ 1 D'.1, mul_one]
  · exact Or.inl rfl

/-! ### On the bimodules -/

/-- The class in `B_σ` of a combination of diagrams. -/
noncomputable def braidingClass (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)
    (σ : Equiv.Perm (Fin l)) (ν : Multiset I) : WStendhalModule k lam σ ν →ₗ[k] BraidingBimodule Q lam σ ν :=
  BraidingBimodule.mk Q lam σ ν ∘ₗ LocalWQuotient.mk

variable (Q : I → I → MvPolynomial (Fin 2) k)

/-- Every element is the class of a combination of diagrams. -/
theorem braidingClass_surjective : Function.Surjective (braidingClass Q lam σ ν) := fun x => by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LocalWQuotient.violatedSubbimodule Q lam σ ν) x
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨v, rfl⟩

/-- The combinations with class zero are those of local relations and violated diagrams. -/
theorem ker_braidingClass_le :
    LinearMap.ker (braidingClass Q lam σ ν) ≤
      localRelationSpan Q lam σ ν ⊔ violatedSubmodule k lam σ ν := fun x hx => by
  obtain ⟨v, hv, he⟩ := (Submodule.Quotient.mk_eq_zero
    (LocalWQuotient.violatedSubbimodule Q lam σ ν)).1 (LinearMap.mem_ker.1 hx)
  rw [← sub_add_cancel x v]
  exact Submodule.add_mem_sup ((Submodule.Quotient.eq _).1 he.symm) hv

/-- Local relations and violated diagrams have class zero. -/
theorem le_ker_braidingClass :
    localRelationSpan Q lam σ ν ⊔ violatedSubmodule k lam σ ν ≤
      LinearMap.ker (braidingClass Q lam σ ν) :=
  sup_le (fun x hx => LinearMap.mem_ker.2 <| (congrArg (BraidingBimodule.mk Q lam σ ν)
      ((Submodule.Quotient.mk_eq_zero _).2 hx : LocalWQuotient.mk x = 0)).trans (map_zero _))
    fun x hx => LinearMap.mem_ker.2 <| (Submodule.Quotient.mk_eq_zero
      (LocalWQuotient.violatedSubbimodule Q lam σ ν)).2 ⟨x, hx, rfl⟩

/-- A linear map that is zero on the diagrams of class zero, on the classes. -/
noncomputable def braidingLift {X : Type*} [AddCommGroup X] [Module k X]
    (f : WStendhalModule k lam σ ν →ₗ[k] X)
    (hf : LinearMap.ker (braidingClass Q lam σ ν) ≤ LinearMap.ker f) :
    BraidingBimodule Q lam σ ν →ₗ[k] X :=
  (LinearMap.ker (braidingClass Q lam σ ν)).liftQ f hf ∘ₗ
    ((braidingClass Q lam σ ν).quotKerEquivOfSurjective (braidingClass_surjective Q)).symm

/-- Its value on a class. -/
theorem braidingLift_class {X : Type*} [AddCommGroup X] [Module k X]
    (f : WStendhalModule k lam σ ν →ₗ[k] X)
    (hf : LinearMap.ker (braidingClass Q lam σ ν) ≤ LinearMap.ker f)
    (x : WStendhalModule k lam σ ν) :
    braidingLift Q f hf (braidingClass Q lam σ ν x) = f x := by
  rw [braidingLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

include hlen in
/-- The product respects the classes in both factors. -/
theorem braidingClass_composeSpan_eq_zero (x : WStendhalModule k lam σ ν)
    (y : WStendhalModule k (lam ∘ ⇑σ⁻¹) τ ν)
    (h : braidingClass Q lam σ ν x = 0 ∨ braidingClass Q (lam ∘ ⇑σ⁻¹) τ ν y = 0) :
    braidingClass Q lam (τ * σ) ν (composeSpan hlen x y) = 0 := by
  refine LinearMap.mem_ker.1 (le_ker_braidingClass Q ?_)
  rcases h with h | h
  · refine (sup_le (le_trans (composeSpan_localRelation_left hlen Q y)
      (Submodule.comap_mono le_sup_left)) (le_trans (composeSpan_violated_left hlen y)
      (Submodule.comap_mono le_sup_right)) : localRelationSpan Q lam σ ν ⊔
        violatedSubmodule k lam σ ν ≤ (localRelationSpan Q lam (τ * σ) ν ⊔
        violatedSubmodule k lam (τ * σ) ν).comap ((composeSpan hlen).flip y))
      (ker_braidingClass_le Q (LinearMap.mem_ker.2 h))
  · exact (sup_le (le_trans (composeSpan_localRelation_right hlen Q x)
      (Submodule.comap_mono le_sup_left)) (le_trans (composeSpan_violated_right hlen x)
      (Submodule.comap_mono le_sup_right)) : localRelationSpan Q (lam ∘ ⇑σ⁻¹) τ ν ⊔
        violatedSubmodule k (lam ∘ ⇑σ⁻¹) τ ν ≤ (localRelationSpan Q lam (τ * σ) ν ⊔
        violatedSubmodule k lam (τ * σ) ν).comap (composeSpan hlen x))
      (ker_braidingClass_le Q (LinearMap.mem_ker.2 h))

/-- The product `B_σ × B_τ → B_(τσ)`: one diagram over the other. -/
noncomputable def composeBraiding : BraidingBimodule Q lam σ ν →ₗ[k]
    BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν →ₗ[k] BraidingBimodule Q lam (τ * σ) ν :=
  braidingLift Q
    (LinearMap.flip (braidingLift Q
      ((composeSpan hlen).compr₂ (braidingClass Q lam (τ * σ) ν)).flip fun y hy =>
        LinearMap.mem_ker.2 <| LinearMap.ext fun x =>
          braidingClass_composeSpan_eq_zero hlen Q x y (Or.inr hy)))
    fun x hx => LinearMap.mem_ker.2 <| LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := braidingClass_surjective Q y
      rw [LinearMap.flip_apply, braidingLift_class]
      exact braidingClass_composeSpan_eq_zero hlen Q x y (Or.inl hx)

/-- Its value on classes. -/
theorem composeBraiding_class (x : WStendhalModule k lam σ ν)
    (y : WStendhalModule k (lam ∘ ⇑σ⁻¹) τ ν) :
    composeBraiding hlen Q (braidingClass Q lam σ ν x) (braidingClass Q (lam ∘ ⇑σ⁻¹) τ ν y) =
      braidingClass Q lam (τ * σ) ν (composeSpan hlen x y) := by
  rw [composeBraiding, braidingLift_class, LinearMap.flip_apply, braidingLift_class]
  rfl

/-- A property of the generators of an algebra of Stendhal diagrams that is closed under scalars,
sums and products holds on the whole algebra. -/
theorem tensorProductAlgebra_induction {P : TensorProductAlgebra Q lam ν → Prop}
    (scalar : ∀ r, P (algebraMap k _ r))
    (gen : ∀ g, P (TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g))))
    (mul : ∀ a b, P a → P b → P (a * b)) (add : ∀ a b, P a → P b → P (a + b))
    (a : TensorProductAlgebra Q lam ν) : P a := by
  obtain ⟨b, rfl⟩ := TensorProductAlgebra.mk_surjective Q lam a
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
  change P (TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam p))
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact scalar r
  | grade1 g => exact gen g
  | mul p q hp hq => rw [map_mul, map_mul]; exact mul _ _ hp hq
  | add p q hp hq => rw [map_add, map_add]; exact add _ _ hp hq

/-- The scalars act at the top as scalars. -/
theorem algebraMap_smul_braiding (r : k) (x : BraidingBimodule Q lam σ ν) :
    algebraMap k (TensorProductAlgebra Q lam ν) r • x = r • x := by
  rw [Algebra.algebraMap_eq_smul_one, BraidingBimodule.smul_top_smul, one_smul]

/-- The scalars act at the bottom as scalars. -/
theorem op_algebraMap_smul_braiding (r : k) (x : BraidingBimodule Q lam σ ν) :
    op (algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν) r) • x = r • x := by
  rw [← BraidingBimodule.central, algebraMap_smul_braiding]

/-- The product commutes with the algebra at the top. -/
theorem composeBraiding_smul (a : TensorProductAlgebra Q lam ν) (x : BraidingBimodule Q lam σ ν)
    (y : BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν) :
    composeBraiding hlen Q (a • x) y = a • composeBraiding hlen Q x y := by
  induction a using tensorProductAlgebra_induction generalizing x with
  | scalar r =>
    rw [algebraMap_smul_braiding, algebraMap_smul_braiding, map_smul, LinearMap.smul_apply]
  | gen g =>
    obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
    obtain ⟨w, rfl⟩ := braidingClass_surjective Q y
    simp only [braidingClass, LinearMap.comp_apply, BraidingBimodule.gen_smul_mk]
    rw [← LinearMap.comp_apply (BraidingBimodule.mk Q lam σ ν) LocalWQuotient.mk,
      ← LinearMap.comp_apply (BraidingBimodule.mk Q (lam ∘ ⇑σ⁻¹) τ ν) LocalWQuotient.mk,
      ← LinearMap.comp_apply (BraidingBimodule.mk Q lam σ ν) LocalWQuotient.mk]
    erw [composeBraiding_class, composeBraiding_class]
    rw [composeSpan_topGen]
    exact (BraidingBimodule.gen_smul_mk g _).symm
  | mul a b ha hb => rw [BraidingBimodule.top_mul_smul, BraidingBimodule.top_mul_smul, ha, hb]
  | add a b ha hb => rw [add_smul, add_smul, map_add, LinearMap.add_apply, ha, hb]

/-- The product commutes with the algebra at the bottom. -/
theorem composeBraiding_op_smul
    (b : TensorProductAlgebra Q ((lam ∘ ⇑σ⁻¹) ∘ ⇑τ⁻¹) ν) (x : BraidingBimodule Q lam σ ν)
    (y : BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν) :
    composeBraiding hlen Q x (op b • y) =
      op (show TensorProductAlgebra Q (lam ∘ ⇑(τ * σ)⁻¹) ν from b) •
        composeBraiding hlen Q x y := by
  induction b using tensorProductAlgebra_induction generalizing y with
  | scalar r =>
    rw [op_algebraMap_smul_braiding, map_smul]
    exact (op_algebraMap_smul_braiding (σ := τ * σ) Q r _).symm
  | gen g =>
    obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
    obtain ⟨w, rfl⟩ := braidingClass_surjective Q y
    erw [BraidingBimodule.op_gen_smul_mk, composeBraiding_class, composeBraiding_class,
      composeSpan_bottomGen, BraidingBimodule.op_gen_smul_mk]
    rfl
  | mul a b ha hb =>
    rw [BraidingBimodule.bottom_mul_smul, hb, ha]
    exact (BraidingBimodule.bottom_mul_smul (w := τ * σ) _ _ _).symm
  | add a b ha hb =>
    rw [op_add, add_smul, map_add, ha, hb]
    exact (add_smul _ _ _).symm

/-- The product is balanced over the algebra between the two factors. -/
theorem composeBraiding_balanced (a : TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)
    (x : BraidingBimodule Q lam σ ν) (y : BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν) :
    composeBraiding hlen Q (op a • x) y = composeBraiding hlen Q x (a • y) := by
  induction a using tensorProductAlgebra_induction generalizing x y with
  | scalar r =>
    rw [algebraMap_smul_braiding, op_algebraMap_smul_braiding, map_smul, map_smul,
      LinearMap.smul_apply]
  | gen g =>
    obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
    obtain ⟨w, rfl⟩ := braidingClass_surjective Q y
    erw [BraidingBimodule.op_gen_smul_mk, BraidingBimodule.gen_smul_mk, composeBraiding_class,
      composeBraiding_class, composeSpan_gen_balanced]
  | mul a b ha hb =>
    rw [BraidingBimodule.bottom_mul_smul, hb, ha, BraidingBimodule.top_mul_smul]
  | add a b ha hb => rw [op_add, add_smul, add_smul, map_add, map_add, LinearMap.add_apply, ha, hb]

/-- The product adds the degrees. -/
theorem composeBraiding_mem_deg {A : Type*} [AddCommGroupWithOne A]
    (C : QuantumGroup.CartanDatum I) (pair : Fin l → Fin l → A) {z z' : A}
    {x : BraidingBimodule Q lam σ ν} {y : BraidingBimodule Q (lam ∘ ⇑σ⁻¹) τ ν}
    (hx : x ∈ BraidingBimodule.degreePiece Q lam σ ν (fun x => pairDegree C pair x.2.2) z)
    (hy : y ∈ BraidingBimodule.degreePiece Q (lam ∘ ⇑σ⁻¹) τ ν
      (fun x => pairDegree C (fun a b => pair (σ⁻¹ a) (σ⁻¹ b)) x.2.2) z') :
    composeBraiding hlen Q x y ∈
      BraidingBimodule.degreePiece Q lam (τ * σ) ν (fun x => pairDegree C pair x.2.2)
        (z + z') := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha
  | mem x h =>
    obtain ⟨i, hi, rfl⟩ := h
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    | mem y h' =>
      obtain ⟨j, hj, rfl⟩ := h'
      show composeBraiding hlen Q (braidingClass Q lam σ ν (WStendhalModule.of i))
        (braidingClass Q (lam ∘ ⇑σ⁻¹) τ ν (WStendhalModule.of j)) ∈ _
      rw [composeBraiding_class]
      rcases composeSpan_of_mem_span (k := k) hlen C pair i j with h0 | ⟨m, hm, hd⟩
      · rw [h0, map_zero]; exact zero_mem _
      · rw [hm]
        exact Submodule.subset_span ⟨m, (hd.trans (congrArg₂ (· + ·) hi hj) :), rfl⟩

end FloerLinks.Webster
