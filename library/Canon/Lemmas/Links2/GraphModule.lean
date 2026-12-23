/-
Composites of the cup and the cap of the endofunctor of a graph.
-/
import Canon.Published2.GraphModule.CupCap
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Cup and cap of a graph: composites

* `Published2.GraphModule.cup_app_comp_map_cap`, `Published2.GraphModule.map_cup_comp_cap_app`: the
  triangle identities.
* `Published2.GraphModule.cup_app_comp_cap_app`: the cup followed by the cap.
-/

noncomputable section

namespace Published2.GraphModule

open CategoryTheory Limits
open scoped Graph

universe w v u

/-- A row of the identity matrix. -/
theorem sum_one_apply_smul {k J X : Type*} [CommRing k] [Fintype J] [DecidableEq J]
    [AddCommGroup X] [Module k X] (e : J) (f : J → X) :
    ∑ g, (1 : Matrix J J k) e g • f g = f e := by
  simp [Matrix.one_apply]

/-- A sum over a finite disjoint union is the sum of the sums over its parts. -/
theorem sum_sigma_eq_finsum {J M : Type*} {F : J → Type*} [Fintype (Σ j, F j)]
    [∀ j, Fintype (F j)] [AddCommMonoid M] (φ : ∀ j, F j → M) :
    ∑ s : Σ j, F j, φ s.1 s.2 = ∑ᶠ j, ∑ e, φ j e := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image (Sigma.fst : (Σ j, F j) → J)),
    Finset.sum_sigma']
  · refine Finset.sum_congr (Finset.ext fun s => ?_) fun _ _ => rfl
    simp
  · intro j hj
    obtain ⟨e, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    simpa using ⟨e⟩

/-- A map to a finite direct sum, followed by a map from it. -/
theorem lift_comp_desc {C : Type*} [Category C] [Preadditive C] {J : Type*} [Fintype J] {f : J → C}
    [HasBiproduct f] {X Y : C} (g : ∀ j, X ⟶ f j) (h : ∀ j, f j ⟶ Y) :
    biproduct.lift g ≫ biproduct.desc h = ∑ j, g j ≫ h j := by
  have : biproduct.lift g = ∑ j, g j ≫ biproduct.ι f j := by
    classical
    refine biproduct.hom_ext _ _ fun j => ?_
    simp [Preadditive.sum_comp, biproduct.ι_π, comp_dite]
  simp [this, Preadditive.sum_comp]

variable {I E : Type*} {G : Graph I E}

/-- An edge from `i` to `j`, seen as an edge from `j` to `i`. -/
def edgesSymm (i j : V(G)) : Edges G i j ≃ Edges G j i where
  toFun e := ⟨e.1, e.2.symm⟩
  invFun e := ⟨e.1, e.2.symm⟩

variable [∀ i, Finite (Σ j, Edges G i j)] [∀ i j, Fintype (Edges G i j)]
  {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]

/-- The inclusion of the summand of an edge from `i` to `j` into the sum over the edges at `i`. -/
abbrev incl (x : Discrete V(G) ⥤ C) {i j : V(G)} (e : Edges G i j) :
    x.obj ⟨j⟩ ⟶ ⨁ fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩ :=
  biproduct.ι (fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) ⟨j, e⟩

/-- The projection of the sum over the edges at `i` to the summand of an edge from `i` to `j`. -/
abbrev proj (x : Discrete V(G) ⥤ C) {i j : V(G)} (e : Edges G i j) :
    (⨁ fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) ⟶ x.obj ⟨j⟩ :=
  biproduct.π (fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) ⟨j, e⟩

variable (k) in
omit [∀ i j, Fintype (Edges G i j)] in
/-- The inclusion of a summand, followed by a projection to a summand at the same vertex. -/
theorem incl_comp_proj (x : Discrete V(G) ⥤ C) {i j : V(G)} [DecidableEq (Edges G i j)]
    (e g : Edges G i j) : incl x g ≫ proj x e = (1 : Matrix _ _ k) e g • 𝟙 (x.obj ⟨j⟩) := by
  obtain rfl | h := eq_or_ne e g
  · rw [Matrix.one_apply_eq, one_smul, biproduct.ι_π_self]
  · rw [Matrix.one_apply_ne h, zero_smul,
      biproduct.ι_π_ne _ fun h' => h (eq_of_heq (Sigma.mk.inj h').2).symm]

/-- The cup followed by the cap of the neighbours acts on the summands of the edges from `i` to `j`
by the product of the matrix of the cup from `i` to `j` and of the cap from `j` to `i`. -/
theorem cup_app_comp_map_cap_π (a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k)
    (x : Discrete V(G) ⥤ C) {i j : V(G)} (e : Edges G i j) :
    ((cup G a).app ((graphFunctor G).obj x) ≫ (graphFunctor G).map ((cap G b).app x)).app ⟨i⟩ ≫
        proj x e = ∑ g, (a i j * b j i) e g • proj x g := by
  let F (z : Discrete V(G) ⥤ C) (i : V(G)) : C := ⨁ fun t : Σ j, Edges G i j => z.obj ⟨t.1⟩
  change (biproduct.lift (P := F x i)
    (f := fun s : Σ j, Edges G i j => ⨁ fun t : Σ l, Edges G s.1 l => F x t.1)
    (fun s => ∑ᶠ f, a i s.1 s.2 f • biproduct.ι (fun t : Σ l, Edges G s.1 l => F x t.1) ⟨i, f⟩) ≫
      biproduct.map (fun s => biproduct.desc fun t => ∑ᶠ f, b s.1 t.1 t.2 f • proj x f)) ≫
      biproduct.π (fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) ⟨j, e⟩ = _
  rw [biproduct.lift_map, biproduct.lift_π, finsum_eq_sum_of_fintype, Preadditive.sum_comp]
  simp_rw [Linear.smul_comp, biproduct.ι_desc, finsum_eq_sum_of_fintype, Finset.smul_sum,
    smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable [∀ i j, DecidableEq (Edges G i j)]

/-- The first triangle identity of the cup and the cap of a graph. -/
theorem cup_app_comp_map_cap {a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k}
    (h : ∀ i j, a i j * b j i = 1) (x : Discrete V(G) ⥤ C) :
    (cup G a).app ((graphFunctor G).obj x) ≫ (graphFunctor G).map ((cap G b).app x) = 𝟙 _ := by
  ext ⟨i⟩
  refine biproduct.hom_ext (f := fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) _ _ fun ⟨j, e⟩ => ?_
  refine (cup_app_comp_map_cap_π a b x e).trans ?_
  rw [h, sum_one_apply_smul]
  exact (Category.id_comp _).symm

/-- The second triangle identity of the cup and the cap of a graph. -/
theorem map_cup_comp_cap_app {a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k}
    (h : ∀ i j, a i j * b j i = 1) (x : Discrete V(G) ⥤ C) :
    (graphFunctor G).map ((cup G a).app x) ≫ (cap G b).app ((graphFunctor G).obj x) = 𝟙 _ := by
  ext ⟨i⟩
  let F (z : Discrete V(G) ⥤ C) (i : V(G)) : C := ⨁ fun t : Σ j, Edges G i j => z.obj ⟨t.1⟩
  refine biproduct.hom_ext' (f := fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) _ _ fun ⟨j, e⟩ => ?_
  change biproduct.ι (fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) ⟨j, e⟩ ≫ biproduct.map
      (g := fun s : Σ j, Edges G i j => ⨁ fun t : Σ l, Edges G s.1 l => F x t.1)
      (fun s => biproduct.lift fun t : Σ l, Edges G s.1 l => ∑ᶠ f, a s.1 t.1 t.2 f • incl x f) ≫
      biproduct.desc (fun s => ∑ᶠ f, b i s.1 s.2 f •
        biproduct.π (fun t : Σ l, Edges G s.1 l => F x t.1) ⟨i, f⟩) = incl x e ≫ 𝟙 (F x i)
  rw [biproduct.ι_map_assoc, biproduct.ι_desc, Category.comp_id, finsum_eq_sum_of_fintype,
    Preadditive.comp_sum]
  simp_rw [Linear.comp_smul, biproduct.lift_π, finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply,
    (Matrix.mul_eq_one_comm_of_equiv (edgesSymm j i)).1 (h j i)]
  rw [sum_one_apply_smul]

omit [∀ i j, DecidableEq (Edges G i j)] in
/-- The cup followed by the cap is, at the vertex `i`, the sum over all vertices `j` of the traces
of the products of the matrix of the cup and the transposed matrix of the cap. -/
theorem cup_app_comp_cap_app (a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k)
    (x : Discrete V(G) ⥤ C) (i : V(G)) :
    ((cup G a).app x ≫ (cap G b).app x).app ⟨i⟩ =
      (∑ᶠ j, (a i j * (b i j).transpose).trace) • 𝟙 (x.obj ⟨i⟩) := by
  have := Fintype.ofFinite (Σ j, Edges G i j)
  have h (j : V(G)) (e : Edges G i j) :
      (∑ᶠ f, a i j e f • incl x f) ≫ (∑ᶠ f, b i j e f • proj x f) =
        (∑ f, a i j e f * b i j e f) • 𝟙 (x.obj ⟨i⟩) := by
    simp_rw [finsum_eq_sum_of_fintype, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
      Linear.comp_smul, smul_smul, Finset.sum_smul]
    classical
    refine Finset.sum_congr rfl fun f _ => (Finset.sum_eq_single f (fun g _ hg => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · rw [incl_comp_proj k, Matrix.one_apply_ne hg, zero_smul, smul_zero]
    · rw [incl_comp_proj k, Matrix.one_apply_eq, one_smul]
  refine (lift_comp_desc (f := fun s : Σ j, Edges G i j =>
    ⨁ fun t : Σ l, Edges G s.1 l => x.obj ⟨t.1⟩) _ _).trans ?_
  refine (Finset.sum_congr rfl fun s _ => h s.1 s.2).trans ?_
  rw [← Finset.sum_smul, sum_sigma_eq_finsum fun j e => ∑ f, a i j e f * b i j e f]
  rfl

end Published2.GraphModule

end
