/-
Changing the classes over which cohomology is finite.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.FiniteOver
import Canon.Lemmas.RingTheory.RegularQuotientExt.Generators

/-!
# Changing the classes

* `GarsideBaxter.FiniteGeneration.ExtModule.actionBy`: an element of the cohomology algebra acting
  on `Ext^•(k, V)`.
* `GarsideBaxter.FiniteGeneration.IsFiniteOver.mono`: more classes.
* `GarsideBaxter.FiniteGeneration.isFiniteOver_of_extFiniteUnder`: from generation under classes
  of degree two.
-/

noncomputable section

universe u v w

open CategoryTheory Abelian DirectSum
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- Precomposition is anti-multiplicative. -/
theorem precomp_comp {a b : ℕ}
    (f : Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) a)
    (g : Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) b)
    {c : ℕ} (h : a + b = c) (V : ModuleCat.{u} H) :
    precomp (f.comp g h) V = precomp f V * precomp g V := by
  subst h
  refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun x => ?_
  show precomp (f.comp g rfl) V (DirectSum.of _ n x) =
    precomp f V (precomp g V (DirectSum.of _ n x))
  rw [precomp_of, precomp_of, precomp_of,
    Ext.comp_assoc (a₁₂ := a + b) (a₂₃ := b + n) f g x rfl rfl rfl]
  exact of_comp_congr _ _ _ _

/-- The precomposition with a scalar multiple. -/
theorem precomp_smul {d : ℕ} (r : k)
    (a : Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) d)
    (V : ModuleCat.{u} H) : precomp (r • a) V = r • precomp a V := by
  refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun x => ?_
  show precomp (r • a) V (DirectSum.of _ n x) = r • precomp a V (DirectSum.of _ n x)
  rw [precomp_of, precomp_of, Ext.smul_comp]
  exact DirectSum.of_smul k (d + n) r _

/-- The precomposition with a sum. -/
theorem precomp_add {d : ℕ}
    (a b : Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) d)
    (V : ModuleCat.{u} H) : precomp (a + b) V = precomp a V + precomp b V := by
  refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun x => ?_
  show precomp (a + b) V (DirectSum.of _ n x) =
    precomp a V (DirectSum.of _ n x) + precomp b V (DirectSum.of _ n x)
  rw [precomp_of, precomp_of, precomp_of, Ext.add_comp]
  exact map_add _ _ _

namespace ExtModule

/-- The right action of the cohomology algebra on `Ext^•(k, V)` by precomposition, one element at
a time. -/
def actionBy (V : ModuleCat.{u} H) :
    Bialgebra.CohomologyAlgebra k H →+ Module.End k (TotalExt (k := k) V) :=
  yonedaLift fun _ => AddMonoidHom.mk' (fun a => precomp a V) fun a b =>
    precomp_add a b V

/-- The action of a homogeneous element. -/
theorem actionBy_of (V : ModuleCat.{u} H) (d : ℕ)
    (a : Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) d) :
    actionBy V (ExtAlgebra.of d a) = precomp a V := by
  rw [actionBy, yonedaLift_of]
  rfl

/-- The action reverses products. -/
theorem actionBy_mul (V : ModuleCat.{u} H) (x y : Bialgebra.CohomologyAlgebra k H) :
    actionBy V (x * y) = actionBy V y * actionBy V x := by
  induction x using ExtAlgebra.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, mul_add]
  | of' i a =>
    induction y using ExtAlgebra.induction_on with
    | zero => simp
    | add c d hc hd => rw [mul_add, map_add, hc, hd, map_add, add_mul]
    | of' j b => rw [ExtAlgebra.of_mul_of, actionBy_of, actionBy_of, actionBy_of, precomp_comp]

/-- The action of the unit. -/
theorem actionBy_one (V : ModuleCat.{u} H) :
    actionBy V (1 : Bialgebra.CohomologyAlgebra k H) = 1 := by
  rw [ExtAlgebra.one_def, actionBy_of]
  refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun x => ?_
  show precomp _ V (DirectSum.of _ n x) = DirectSum.of _ n x
  rw [precomp_of, of_comp_congr (n' := n) _ _ _ (zero_add n), Ext.mk₀_id_comp]

/-- The action of a scalar multiple. -/
theorem actionBy_smul (V : ModuleCat.{u} H) (r : k) (x : Bialgebra.CohomologyAlgebra k H) :
    actionBy V (r • x) = r • actionBy V x := by
  induction x using ExtAlgebra.induction_on with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | of' i a => rw [← Bialgebra.of_smul, actionBy_of, actionBy_of, precomp_smul]

variable {ι : Type v} {χ : ι → EvenClass k H} {V : ModuleCat.{u} H}

/-- A variable acts as its class. -/
theorem X_smul (i : ι) (x : ExtModule χ V) :
    (MvPolynomial.X i : MvPolynomial ι k) • x = actionBy V (χ i).element x := by
  show polynomialAction χ V (MvPolynomial.X i) x = _
  rw [EvenClass.element, actionBy_of,
    show polynomialAction χ V (MvPolynomial.X i) = precomp (χ i).cls V by
      simp [polynomialAction]]

variable {κ : Type w} (χ' : κ → EvenClass k H)

/-- The identity between the modules over two families of classes. -/
def change (χ : ι → EvenClass k H) (V : ModuleCat.{u} H) :
    ExtModule χ V ≃ₗ[k] ExtModule χ' V :=
  LinearEquiv.refl k (TotalExt (k := k) V)

end ExtModule

variable {ι : Type v} {κ : Type w} {χ : ι → EvenClass k H} {χ' : κ → EvenClass k H}
  {V : ModuleCat.{u} H}

/-- More classes: finiteness over `χ` gives finiteness over any family containing it. -/
theorem IsFiniteOver.mono (hχ : ∀ i, ∃ j, (χ' j).element = (χ i).element)
    (h : IsFiniteOver χ V) : IsFiniteOver χ' V := by
  classical
  obtain ⟨G, hG⟩ := Module.finite_def.1 h
  choose f hf using hχ
  refine Module.finite_def.2 ⟨G.image (ExtModule.change χ' χ V), eq_top_iff.2 fun x hx => ?_⟩
  clear hx
  obtain ⟨y, rfl⟩ := (ExtModule.change χ' χ V).surjective x
  have hy : y ∈ Submodule.span (MvPolynomial ι k) (G : Set (ExtModule χ V)) :=
    hG.symm ▸ Submodule.mem_top
  induction hy using ExtModule.span_induction with
  | mem z hz =>
    refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨z, hz, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r z _ hz => rw [map_smul]; exact Submodule.smul_of_tower_mem _ r hz
  | variable_smul i z _ hz =>
    rw [show ExtModule.change χ' χ V ((MvPolynomial.X i : MvPolynomial ι k) • z) =
        (MvPolynomial.X (f i) : MvPolynomial κ k) • ExtModule.change χ' χ V z by
      rw [ExtModule.X_smul, ExtModule.X_smul, hf]
      rfl]
    exact Submodule.smul_mem _ _ hz

/-- Generation under classes of degree two gives finiteness over them. -/
theorem isFiniteOver_of_extFiniteUnder
    {c : ι → Ext.{u} (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) 2}
    (h : ExtFiniteUnder k c V) :
    IsFiniteOver (fun i => (⟨2, even_two, c i⟩ : EvenClass k H)) V := by
  obtain ⟨m, d, g, hg⟩ := h
  let χ₂ : ι → EvenClass k H := fun i => ⟨2, even_two, c i⟩
  let T : Set (ExtModule χ₂ V) := Set.range fun j => ExtModule.of (d j) (g j)
  refine Module.finite_def.2 ⟨(Set.finite_range _ : T.Finite).toFinset, eq_top_iff.2 fun x _ => ?_⟩
  rw [Set.Finite.coe_toFinset]
  induction x using ExtModule.induction_on with
  | h0 => exact zero_mem _
  | hadd a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | hof n y =>
    refine hg (fun n y => ExtModule.of n y ∈ Submodule.span (MvPolynomial ι k) T)
      (fun j => Submodule.subset_span ⟨j, rfl⟩) (fun n => by simp)
      (fun n a b ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun n s a ha => by rw [map_smul]; exact Submodule.smul_of_tower_mem _ s ha)
      (fun i n a ha => ?_) n y
    have := Submodule.smul_mem _ (MvPolynomial.X i : MvPolynomial ι k) ha
    rw [ExtModule.X_smul_of] at this
    rwa [show ExtModule.of (χ := χ₂) (n + 2) ((c i).comp a (add_comm 2 n)) =
      ExtModule.of (2 + n) ((c i).comp a rfl) from of_comp_congr _ _ _ _]

end GarsideBaxter.FiniteGeneration

end
