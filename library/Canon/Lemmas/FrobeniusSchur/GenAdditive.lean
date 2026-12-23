/-
The generalized Frobenius–Schur indicators are additive in the object of the centre.
-/
import Canon.FrobeniusSchur.Generalized
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Lemmas.Semisimple.Split
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The generalized indicators are additive in the object of the centre

The rotation operators that define the generalized Frobenius–Schur indicator `ν^X_{m,l}(V)` are
natural in the object `X` of the Drinfeld centre.  Hence the indicator only depends on the
isomorphism class of `X`, and for a finite direct sum decomposition of `X` in the centre the
rotation is block diagonal, so that the indicator is the sum of the indicators of the summands.

## Main results

* `LinearMap.trace_eq_sum_trace_of_retracts`: the trace of an operator that is block diagonal
  for a direct sum decomposition given by projections and inclusions is the sum of the traces
  of its blocks.
* `FrobeniusSchur.genIndicator.rotateInv_precomp`: the reverse rotation is natural in the object
  of the centre, as the rotation is (`FrobeniusSchur.genIndicator.rotate_comp`).
* `FrobeniusSchur.genIndicator.rotationZPow_comp_leftComp`: so are the operators `E^{(m,l)}`.
* `FrobeniusSchur.genIndicator_congr_iso`: isomorphic objects of the centre have the same
  indicators.
* `FrobeniusSchur.genIndicator_eq_sum_of_decomposition`: the indicator of a finite direct sum
  is the sum of the indicators of the summands.
* `FrobeniusSchur.genIndicator_eq_finsum`: in the centre of a spherical fusion category,
  `ν^X_{m,l}(V) = ∑ a, dim Hom(a, X) * ν^a_{m,l}(V)`, the sum over the classes `a` of simple
  objects of the centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep TensorCat

universe w v u

/-- **The trace of a block diagonal operator.** Let the module `H` be the direct sum of modules
`N j`, given by projections `P j : H → N j` and inclusions `Q j : N j → H` with
`P j ∘ Q j = id` and `∑ j, Q j ∘ P j = id`.  An operator `R` on `H` that restricts to the
operator `R' j` on each summand, `R ∘ Q j = Q j ∘ R' j`, has trace `∑ j, Tr (R' j)`. -/
theorem LinearMap.trace_eq_sum_trace_of_retracts {A : Type*} [CommRing A] {J : Type*} [Fintype J]
    {H : Type*} [AddCommGroup H] [Module A H] [Module.Free A H] [Module.Finite A H]
    {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module A (N j)] [∀ j, Module.Free A (N j)]
    [∀ j, Module.Finite A (N j)] (P : ∀ j, H →ₗ[A] N j) (Q : ∀ j, N j →ₗ[A] H)
    (hsum : ∀ f, ∑ j, Q j (P j f) = f) (hPQ : ∀ j g, P j (Q j g) = g) (R : Module.End A H)
    (R' : ∀ j, Module.End A (N j)) (hR : ∀ j g, R (Q j g) = Q j (R' j g)) :
    LinearMap.trace A H R = ∑ j, LinearMap.trace A (N j) (R' j) := by
  have h1 : R = ∑ j, (R ∘ₗ Q j) ∘ₗ P j := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply]
    rw [← map_sum, hsum]
  conv_lhs => rw [h1]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.trace_comp_comm']
  congr 1
  refine LinearMap.ext fun g => ?_
  simp only [LinearMap.comp_apply]
  rw [hR, hPQ]

namespace FrobeniusSchur

namespace genIndicator

section Natural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The reverse rotation is natural in the object of the centre: for a morphism `φ : Y ⟶ X` of
the centre, the reverse rotation around `Y` of `φ ≫ g` is `φ` followed by the reverse rotation
of `g` around `X`. -/
theorem rotateInv_precomp {X Y : Center C} (φ : Y ⟶ X) (V : C) (m : ℕ)
    (g : X.1 ⟶ tensorPow V m) : rotateInv Y V m (φ.f ≫ g) = φ.f ≫ rotateInv X V m g := by
  have h : (Y.2.β V).hom ≫ V ◁ φ.f = φ.f ▷ V ≫ (X.2.β V).hom := (φ.comm V).symm
  unfold rotateInv
  generalize tensorPowShift V m = s
  generalize (PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) = c
  calc
    _ = 𝟙 _ ⊗≫ Y.1 ◁ η_ V (Vᘁ : C) ⊗≫ ((Y.2.β V).hom ≫ V ◁ φ.f) ▷ (Vᘁ : C) ⊗≫
          V ◁ g ▷ (Vᘁ : C) ⊗≫ s.inv ▷ (Vᘁ : C) ⊗≫ tensorPow V m ◁ c ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Y.1 ◁ η_ V (Vᘁ : C) ≫ φ.f ▷ (V ⊗ (Vᘁ : C))) ⊗≫ (X.2.β V).hom ▷ (Vᘁ : C) ⊗≫
          V ◁ g ▷ (Vᘁ : C) ⊗≫ s.inv ▷ (Vᘁ : C) ⊗≫ tensorPow V m ◁ c ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (φ.f ▷ 𝟙_ C ≫ X.1 ◁ η_ V (Vᘁ : C)) ⊗≫ (X.2.β V).hom ▷ (Vᘁ : C) ⊗≫
          V ◁ g ▷ (Vᘁ : C) ⊗≫ s.inv ▷ (Vᘁ : C) ⊗≫ tensorPow V m ◁ c ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

end Natural

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The operators `E^{(m,l)}` on `Hom(X, V^{⊗m})` are natural in the object `X` of the centre:
they commute with composition with a morphism `φ : Y ⟶ X` of the centre. -/
theorem rotationPow_comp_leftComp {X Y : Center C} (φ : Y ⟶ X) (V : C) (m : ℕ) (l : ℤ) :
    rotationPow k Y V m l ∘ₗ Linear.leftComp k (tensorPow V m) φ.f =
      Linear.leftComp k (tensorPow V m) φ.f ∘ₗ rotationPow k X V m l := by
  have h1 : rotation k Y V m ∘ₗ Linear.leftComp k (tensorPow V m) φ.f =
      Linear.leftComp k (tensorPow V m) φ.f ∘ₗ rotation k X V m :=
    LinearMap.ext fun g => rotate_comp φ V m g
  have h2 : rotationInv k Y V m ∘ₗ Linear.leftComp k (tensorPow V m) φ.f =
      Linear.leftComp k (tensorPow V m) φ.f ∘ₗ rotationInv k X V m :=
    LinearMap.ext fun g => rotateInv_precomp φ V m g
  unfold rotationPow
  split_ifs
  · exact Module.End.commute_pow_left_of_commute h1 _
  · exact Module.End.commute_pow_left_of_commute h2 _

/-- The operators `E^{(m,l)}` on `Hom(X, V^m)`, for integers `m` and `l`, are natural in the
object `X` of the centre: they commute with composition with a morphism `φ : Y ⟶ X` of the
centre. -/
theorem rotationZPow_comp_leftComp {X Y : Center C} (φ : Y ⟶ X) (V : C) (m l : ℤ) :
    rotationZPow k Y V m l ∘ₗ Linear.leftComp k (signedTensorPow V m) φ.f =
      Linear.leftComp k (signedTensorPow V m) φ.f ∘ₗ rotationZPow k X V m l := by
  cases m with
  | ofNat m => exact rotationPow_comp_leftComp k φ V m l
  | negSucc m => exact rotationPow_comp_leftComp k φ (Vᘁ : C) (m + 1) (-l)

/-- The operator `E^{(m,l)}` around `Y` of `φ ≫ g`, for a morphism `φ : Y ⟶ X` of the centre,
is `φ` followed by the operator `E^{(m,l)}` around `X` of `g`. -/
theorem rotationZPow_precomp {X Y : Center C} (φ : Y ⟶ X) (V : C) (m l : ℤ)
    (g : X.1 ⟶ signedTensorPow V m) :
    rotationZPow k Y V m l (φ.f ≫ g) = φ.f ≫ rotationZPow k X V m l g :=
  LinearMap.congr_fun (rotationZPow_comp_leftComp k φ V m l) g

end Linear

end genIndicator

section Add

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Isomorphic objects of the centre have the same generalized indicators. -/
theorem genIndicator_congr_iso {X Y : Center C} (e : X ≅ Y) (V : C) (m l : ℤ) :
    genIndicator k X V m l = genIndicator k Y V m l := by
  let E : (X.1 ⟶ genIndicator.signedTensorPow V m) ≃ₗ[k]
      (Y.1 ⟶ genIndicator.signedTensorPow V m) :=
    { Linear.leftComp k (genIndicator.signedTensorPow V m) e.inv.f with
      invFun := fun g => e.hom.f ≫ g
      left_inv := fun f => by
        change e.hom.f ≫ e.inv.f ≫ f = f
        rw [← Category.assoc, ← Center.comp_f, e.hom_inv_id, Center.id_f, Category.id_comp]
      right_inv := fun g => by
        change e.inv.f ≫ e.hom.f ≫ g = g
        rw [← Category.assoc, ← Center.comp_f, e.inv_hom_id, Center.id_f, Category.id_comp] }
  have hconj : E.conj (genIndicator.rotationZPow k X V m l) =
      genIndicator.rotationZPow k Y V m l := by
    refine LinearMap.ext fun g => ?_
    change e.inv.f ≫ genIndicator.rotationZPow k X V m l (e.hom.f ≫ g) = _
    rw [genIndicator.rotationZPow_precomp k e.hom V m l g, ← Category.assoc, ← Center.comp_f,
      e.inv_hom_id, Center.id_f, Category.id_comp]
  unfold genIndicator
  rw [← hconj, LinearMap.trace_conj']

/-- **The indicator of a finite direct sum.** If the morphism spaces of `C` are finite
dimensional and the object `X` of the centre is a finite direct sum, in the centre, of members
of a family `S`, then the indicator of `X` is the sum of the indicators of the summands: the
rotation is natural in the object of the centre, so it is block diagonal for the decomposition
of `Hom(X, V^m)` into the spaces `Hom(S j, V^m)`. -/
theorem genIndicator_eq_sum_of_decomposition (hfin : ∀ A B : C, Module.Finite k (A ⟶ B))
    {I : Type*} {S : I → DrinfeldCenter C} {X : DrinfeldCenter C}
    (D : Semisimple.Decomposition S X) (V : C) (m l : ℤ) :
    genIndicator k (show Center C from X) V m l =
      ∑ j, genIndicator k (show Center C from S (D.idx j)) V m l := by
  have hfin' : ∀ Y : Center C, Module.Finite k (Y.1 ⟶ genIndicator.signedTensorPow V m) :=
    fun Y => hfin _ _
  have hsum : ∀ f : (DrinfeldCenter.forget C).obj X ⟶ genIndicator.signedTensorPow V m,
      ∑ j, (DrinfeldCenter.forget C).map (D.π j) ≫ (DrinfeldCenter.forget C).map (D.ι j) ≫ f
        = f := by
    intro f
    simp only [← Category.assoc, ← Functor.map_comp]
    rw [← Preadditive.sum_comp, ← Functor.map_sum, D.total, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hPQ : ∀ (j : Fin D.n)
      (g : (DrinfeldCenter.forget C).obj (S (D.idx j)) ⟶ genIndicator.signedTensorPow V m),
      (DrinfeldCenter.forget C).map (D.ι j) ≫ (DrinfeldCenter.forget C).map (D.π j) ≫ g = g := by
    intro j g
    rw [← Category.assoc, ← Functor.map_comp, D.ι_π, CategoryTheory.Functor.map_id,
      Category.id_comp]
  exact LinearMap.trace_eq_sum_trace_of_retracts
    (N := fun j => (show Center C from S (D.idx j)).1 ⟶ genIndicator.signedTensorPow V m)
    (fun j => Linear.leftComp k (genIndicator.signedTensorPow V m)
      (show (show Center C from S (D.idx j)) ⟶ (show Center C from X) from D.ι j).f)
    (fun j => Linear.leftComp k (genIndicator.signedTensorPow V m)
      (show (show Center C from X) ⟶ (show Center C from S (D.idx j)) from D.π j).f)
    hsum hPQ _ _ fun j g => genIndicator.rotationZPow_precomp k
      (show (show Center C from X) ⟶ (show Center C from S (D.idx j)) from D.π j) V m l g

variable [IsAlgClosed k] [CharZero k]

/-- **The generalized indicators are additive in the object of the centre.** The indicator of
an object `X` of the centre of a fusion category with a pivotal structure, over an algebraically
closed field of characteristic zero, is the sum over the classes `a` of simple objects of the
centre of the multiplicity of `a` in `X` times the indicator of `a`. -/
theorem genIndicator_eq_finsum (hC : IsFusion k C) (X : DrinfeldCenter C) (V : C) (m l : ℤ) :
    genIndicator k (show Center C from X) V m l =
      ∑ᶠ a : SimpleClass (DrinfeldCenter C), (Module.finrank k (a.out ⟶ X) : k) *
        genIndicator k (show Center C from a.out) V m l := by
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k (DrinfeldCenter C)
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hY := isSplitSemisimple_out k hZ
  obtain ⟨D⟩ := hY.decomp X
  rw [finsum_eq_sum_of_fintype,
    genIndicator_eq_sum_of_decomposition k (fun A B => IsLocallyFinite.finite_hom A B) D V m l,
    D.sum_idx hY.orth hY.scalar (fun a => SimpleClass.id_out_ne_zero a)
      (fun a => genIndicator k (show Center C from a.out) V m l)]
  exact Finset.sum_congr rfl fun a _ => nsmul_eq_mul _ _

end Add

end FrobeniusSchur
