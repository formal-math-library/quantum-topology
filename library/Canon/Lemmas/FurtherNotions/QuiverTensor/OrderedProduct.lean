/-
The braided tensor product of a list of algebras in Rep_q(G).
-/
import Canon.Lemmas.FurtherTheory.AGS.CoendCoproduct
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepAbelian
import Canon.Lemmas.FurtherNotions.QuiverTensor.MatrixEntries

/-!
# The braided tensor product of a list of algebras in `Rep_q(G)`

An algebra `M` that is universal for maps from algebras `A a`, one for every element `a` of a
linear order, which exchange by the braiding is the braided tensor product of the `A a` in
increasing order.

## Main definitions

* `FurtherNotions.QuiverTensor.pureTmul`: the pure tensors.

## Main results

* `FurtherNotions.QuiverTensor.exists_iso_orderedProduct`: this statement.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj TensorProduct QuantumGroup

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {M N A B A' B' : C}
  [MonObj M] [MonObj N] {a : A ⟶ M} {b : B ⟶ M}

/-- Maps that exchange still do so after a map of algebras. -/
theorem Exchanges.comp (h : Exchanges b a) (f : M ⟶ N) [IsMonHom f] :
    Exchanges (b ≫ f) (a ≫ f) := by
  rw [Exchanges, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, ← IsMonHom.mul_hom, ← Category.assoc, h.eq]
  simp only [Category.assoc]

/-- Maps that exchange still do so after maps to their sources. -/
theorem Exchanges.precomp (h : Exchanges b a) (g : B' ⟶ B) (f : A' ⟶ A) :
    Exchanges (g ≫ b) (f ≫ a) := by
  rw [Exchanges, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, h.eq,
    braiding_naturality_assoc]
  simp only [Category.assoc]

end FurtherNotions.ModuliAlgebra

namespace FurtherNotions.QuiverTensor

open ModuliAlgebra

section Factors

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {κ : Type*}

/-- The first factor of a braided tensor product of algebras. -/
def inl (A B : Mon C) : A ⟶ A ⊗ B := (ρ_ A).inv ≫ A ◁ (default : Mon.trivial C ⟶ B)

/-- The second factor of a braided tensor product of algebras. -/
def inr (A B : Mon C) : B ⟶ A ⊗ B := (λ_ B).inv ≫ (default : Mon.trivial C ⟶ A) ▷ B

theorem inl_hom (A B : Mon C) : (inl A B).hom = (ρ_ A.X).inv ≫ A.X ◁ η[B.X] := rfl

theorem inr_hom (A B : Mon C) : (inr A B).hom = (λ_ B.X).inv ≫ η[A.X] ▷ B.X := rfl

/-- The second factor of a braided tensor product of algebras exchanges with the first. -/
theorem exchanges_inr_inl (A B : Mon C) : Exchanges (inr A B).hom (inl A B).hom := by
  have h1 : ((inr A B).hom ⊗ₘ (inl A B).hom) =
      ((λ_ B.X).inv ⊗ₘ (ρ_ A.X).inv) ≫ ((η[A.X] ⊗ₘ 𝟙 B.X) ⊗ₘ (𝟙 A.X ⊗ₘ η[B.X])) := by
    simp [inl_hom, inr_hom]
  have h2 : (η[A.X] ⊗ₘ 𝟙 A.X) ≫ μ = (λ_ A.X).hom := by simp
  have h3 : (𝟙 B.X ⊗ₘ η[B.X]) ≫ μ = (ρ_ B.X).hom := by simp
  have h : ((inl A B).hom ⊗ₘ (inr A B).hom) ≫ μ[A.X ⊗ B.X] = 𝟙 (A.X ⊗ B.X) :=
    FurtherTheory.AGS.inl_inr_mul A.X B.X
  refine Eq.trans ?_ (congrArg ((β_ B.X A.X).hom ≫ ·) h.symm)
  refine (congrArg (· ≫ μ[A.X ⊗ B.X]) h1).trans ?_
  rw [tensorObj.mul_def, Category.assoc, tensorμ_natural_assoc, tensorHom_comp_tensorHom, h2, h3,
    tensorμ]
  monoidal

/-- Two maps of algebras that exchange, as a map from the braided tensor product. -/
def desc {A B M : Mon C} (a : A ⟶ M) (b : B ⟶ M) (h : Exchanges b.hom a.hom) : A ⊗ B ⟶ M where
  hom := (a.hom ⊗ₘ b.hom) ≫ μ
  isMonHom_hom := h.isMonHom

theorem inl_desc {A B M : Mon C} (a : A ⟶ M) (b : B ⟶ M) (h : Exchanges b.hom a.hom) :
    inl A B ≫ desc a b h = a := Mon.Hom.ext' (by
  change ((ρ_ A.X).inv ≫ A.X ◁ η[B.X]) ≫ (a.hom ⊗ₘ b.hom) ≫ μ = a.hom
  rw [Category.assoc, whiskerLeft_comp_tensorHom_assoc, IsMonHom.one_hom,
    MonoidalCategory.tensorHom_def]
  simp)

theorem inr_desc {A B M : Mon C} (a : A ⟶ M) (b : B ⟶ M) (h : Exchanges b.hom a.hom) :
    inr A B ≫ desc a b h = b := Mon.Hom.ext' (by
  change ((λ_ B.X).inv ≫ η[A.X] ▷ B.X) ≫ (a.hom ⊗ₘ b.hom) ≫ μ = b.hom
  rw [Category.assoc, whiskerRight_comp_tensorHom_assoc, IsMonHom.one_hom, tensorHom_def']
  simp)

variable (A : κ → Mon C)

/-- The inclusions of the factors of the braided tensor product of a list of algebras. -/
def factor : ∀ (l : List κ) (i : Fin l.length), A (l.get i) ⟶ (l.map A).foldr (· ⊗ ·) (𝟙_ _)
  | [] => fun i => i.elim0
  | a :: l => Fin.cases (inl (A a) _) fun i => factor l i ≫ inr (A a) _

/-- The factors exchange. -/
theorem exchanges_factor : ∀ (l : List κ) {i j : Fin l.length}, i < j →
    Exchanges (factor A l j).hom (factor A l i).hom
  | [], i, _, _ => i.elim0
  | a :: l, i, j, h => by
    induction j using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero i)
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        have h := (exchanges_inr_inl (A a) ((l.map A).foldr (· ⊗ ·) (𝟙_ _))).precomp
          (factor A l j).hom (𝟙 _)
        rwa [Category.id_comp] at h
      | succ i => exact (exchanges_factor l (Fin.succ_lt_succ_iff.1 h)).comp (inr (A a) _).hom

variable {A} {M : Mon C} (φ : ∀ a, A a ⟶ M)

/-- Maps of algebras that exchange, as a map from the braided tensor product. -/
theorem exists_factor_comp : ∀ l : List κ, l.Pairwise (fun a b => Exchanges (φ b).hom (φ a).hom) →
    ∃ m : (l.map A).foldr (· ⊗ ·) (𝟙_ _) ⟶ M, (∀ i, factor A l i ≫ m = φ (l.get i)) ∧
      ∀ {N} (f : N ⟶ M.X), (∀ a ∈ l, Exchanges (φ a).hom f) → Exchanges m.hom f
  | [], _ => ⟨(default : Mon.trivial _ ⟶ M), fun i => i.elim0, fun f _ => Exchanges.one_left f⟩
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h
    obtain ⟨m, hm, he⟩ := exists_factor_comp l hl
    refine ⟨desc (φ a) m (he _ ha), fun i => ?_, fun f hf =>
      (hf a List.mem_cons_self).mul_left (he f fun b hb => hf b (List.mem_cons_of_mem _ hb))⟩
    induction i using Fin.cases with
    | zero => exact inl_desc _ _ _
    | succ i => exact (Category.assoc _ _ _).trans ((congrArg _ (inr_desc _ _ _)).trans (hm i))

end Factors

section Rep

universe u

variable {I Λ k : Type u} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} [Field k] {q : kˣ}
  [BraidedCategory (LocallyFiniteLusztigRep G k q)] {κ : Type*}
  (A : κ → Mon (LocallyFiniteLusztigRep G k q))

/-- The pure tensor of elements of the algebras of a list. -/
def pureTmul (x : ∀ a, Carrier (A a).X) : ∀ l : List κ,
    Carrier ((l.map A).foldr (· ⊗ ·) (𝟙_ (Mon (LocallyFiniteLusztigRep G k q)))).X
  | [] => (1 : k)
  | a :: l => (x a ⊗ₜ[k] pureTmul x l : (A a).X.obj.V ⊗[k] ((l.map A).foldr (· ⊗ ·)
      (𝟙_ (Mon (LocallyFiniteLusztigRep G k q)))).X.obj.V)

/-- A tensor of two elements is their product. -/
theorem tmul_eq_mul (A B : Mon (LocallyFiniteLusztigRep G k q)) (x : Carrier A.X)
    (y : Carrier B.X) : (x ⊗ₜ[k] y : A.X.obj.V ⊗[k] B.X.obj.V) =
      (carrierMap (inl A B).hom x * carrierMap (inr A B).hom y : Carrier (A ⊗ B).X) :=
  (LinearMap.congr_fun (congrArg lin (FurtherTheory.AGS.inl_inr_mul A.X B.X))
    (x ⊗ₜ[k] y : A.X.obj.V ⊗[k] B.X.obj.V)).symm

/-- A pure tensor is the product of its factors. -/
theorem pureTmul_eq_prod (x : ∀ a, Carrier (A a).X) : ∀ l : List κ, pureTmul A x l =
    (List.ofFn fun i => carrierMap (factor A l i).hom (x (l.get i))).prod
  | [] => rfl
  | a :: l => by
    rw [List.ofFn_succ, List.prod_cons]
    refine (tmul_eq_mul _ _ _ _).trans (congrArg (carrierMap (inl (A a) _).hom (x a) * ·) ?_)
    rw [pureTmul_eq_prod x l, map_list_prod, List.map_ofFn]
    rfl

/-- Homomorphisms from a product are equal if they are on the factors. -/
theorem algHom_ext_tensor {R : Type*} [Ring R] [Algebra k R]
    (A B : Mon (LocallyFiniteLusztigRep G k q)) {f g : Carrier (A ⊗ B).X →ₐ[k] R}
    (h₁ : f.comp (carrierMap (inl A B).hom) = g.comp (carrierMap (inl A B).hom))
    (h₂ : f.comp (carrierMap (inr A B).hom) = g.comp (carrierMap (inr A B).hom)) : f = g := by
  refine AlgHom.toLinearMap_injective (TensorProduct.ext' fun x y => ?_)
  refine (congrArg f (tmul_eq_mul A B x y)).trans (Eq.trans ?_
    (congrArg g (tmul_eq_mul A B x y)).symm)
  rw [map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ y)

/-- Homomorphisms from the product of a list are equal if they are on the factors. -/
theorem algHom_ext_factor {R : Type*} [Ring R] [Algebra k R] : ∀ (l : List κ)
    {f g : Carrier ((l.map A).foldr (· ⊗ ·) (𝟙_ _)).X →ₐ[k] R},
    (∀ i x, f (carrierMap (factor A l i).hom x) = g (carrierMap (factor A l i).hom x)) → f = g
  | [], f, g, _ => AlgHom.ext fun r : k => by
    have h : r = algebraMap k (Carrier (𝟙_ (Mon (LocallyFiniteLusztigRep G k q))).X) r :=
      (_root_.mul_one r).symm
    exact (congrArg f h).trans ((f.commutes r).trans ((g.commutes r).symm.trans
      (congrArg g h.symm)))
  | a :: l, f, g, h =>
    algHom_ext_tensor (A a) ((l.map A).foldr (· ⊗ ·) (𝟙_ _)) (AlgHom.ext (h 0))
      (algHom_ext_factor l fun i => h i.succ)

variable {A} [LinearOrder κ] {M : Mon (LocallyFiniteLusztigRep G k q)} {φ : ∀ a, A a ⟶ M}

/-- **The braided tensor product of a list of algebras** is an algebra that is universal for maps
from them that exchange by the braiding. -/
theorem exists_iso_orderedProduct (hφ : ∀ a b, a < b → Exchanges (φ b).hom (φ a).hom)
    (hu : ∀ (N : Mon (LocallyFiniteLusztigRep G k q)) (ψ : ∀ a, A a ⟶ N),
      (∀ a b, a < b → Exchanges (ψ b).hom (ψ a).hom) → ∃! ν : Carrier M.X →ₐ[k] Carrier N.X,
        ∀ a x, ν (carrierMap (φ a).hom x) = carrierMap (ψ a).hom x)
    {l : List κ} (hl : l.SortedLT) (h : ∀ a, a ∈ l) :
    ∃ Φ : (l.map A).foldr (· ⊗ ·) (𝟙_ _) ≅ M, ∀ x, carrierMap Φ.hom.hom (pureTmul A x l) =
      (l.map fun a => carrierMap (φ a).hom (x a)).prod := by
  let P := (l.map A).foldr (· ⊗ ·) (𝟙_ _)
  obtain ⟨m, hm, -⟩ := exists_factor_comp φ l (hl.pairwise.imp (hφ _ _))
  let e : Fin l.length ≃ κ := .ofBijective l.get ⟨hl.injective, fun a => List.mem_iff_get.1 (h a)⟩
  let i : ∀ a, A a ⟶ P := e.piCongrLeft (fun a => A a ⟶ P) (factor A l)
  have hi : ∀ j, i (l.get j) = factor A l j := e.piCongrLeft_apply_apply _ _
  have hP : ∀ a b, a < b → Exchanges (i b).hom (i a).hom := fun a b hab => by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact (hi a).symm ▸ (hi b).symm ▸ exchanges_factor A l (hl.lt_iff_lt.1 hab)
  obtain ⟨ν, hν, -⟩ := hu P i hP
  have hmi : ∀ a x, carrierMap m.hom (carrierMap (i a).hom x) = carrierMap (φ a).hom x := by
    intro a x
    obtain ⟨a, rfl⟩ := e.surjective a
    exact (congrArg (fun f : A (e a) ⟶ P => carrierMap m.hom (carrierMap f.hom x)) (hi a)).trans
      (LinearMap.congr_fun (congrArg (fun f => lin f.hom) (hm a)) x)
  have h1 : ν.comp (carrierMap m.hom) = AlgHom.id k _ := algHom_ext_factor A l fun j x => by
    have h := congrArg (fun f : A (e j) ⟶ P => carrierMap f.hom x) (hi j)
    refine (congrArg (fun y => ν (carrierMap m.hom y)) h.symm).trans ?_
    exact (congrArg ν (hmi _ x)).trans ((hν _ x).trans h)
  have h2 : (carrierMap m.hom).comp ν = AlgHom.id k _ := (hu M φ hφ).unique
    (fun a x => (congrArg _ (hν a x)).trans (hmi a x)) fun a x => rfl
  have hb : Function.Bijective (lin m.hom) :=
    Function.bijective_iff_has_inverse.2 ⟨ν, DFunLike.congr_fun h1, DFunLike.congr_fun h2⟩
  have : IsIso ((Mon.forget _).map m) := isIso_of_bijective m.hom hb
  have := isIso_of_reflects_iso m (Mon.forget _)
  refine ⟨asIso m, fun x => ?_⟩
  have hx : (l.map fun a => carrierMap (φ a).hom (x a)) =
      List.ofFn fun j => carrierMap (φ (l.get j)).hom (x (l.get j)) := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  rw [hx, asIso_hom, pureTmul_eq_prod, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j =>
    LinearMap.congr_fun (congrArg (fun f => lin f.hom) (hm j)) (x (l.get j)))

end Rep

end FurtherNotions.QuiverTensor
