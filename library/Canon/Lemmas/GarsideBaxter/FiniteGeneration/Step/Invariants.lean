/-
Finiteness of cohomology passes from a quotient to modules injective over the kernel.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Acyclic
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Comap
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Inflation

/-!
# Finiteness over inflated classes

Let `π : H → Q` be a surjection of Hopf algebras whose kernel comes from `ι : K → H`.  If the
cohomology of `Q` is finite over classes `χ`, then `Ext^•_H(k, M)` is finite over the inflated
classes for every finite-dimensional module `M` which is injective over `K`.

* `GarsideBaxter.FiniteGeneration.isFiniteOver_comap_of_acyclic`: pulled back classes.
* `GarsideBaxter.FiniteGeneration.isFiniteOver_comap_of_injective`: the result.
-/

noncomputable section

universe u v

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k H Q : Type u} [Field k] [Ring H] [HopfAlgebra k H] [Ring Q] [HopfAlgebra k Q]

variable (π : H →ₐc[k] Q)

/-- The coextension of a finite-dimensional module to a finite-dimensional algebra is
finite-dimensional. -/
theorem finiteDimensional_coextendScalars [FiniteDimensional k Q] (M : ModuleCat.{u} H)
    [FiniteDimensional k M] :
    FiniteDimensional k ((ModuleCat.coextendScalars (ringHomOf π)).obj M) := by
  let R := (ModuleCat.coextendScalars (ringHomOf π)).obj M
  let ev : R →ₗ[k] Q →ₗ[k] M :=
    { toFun := fun f =>
        { toFun := fun q => f q
          map_add' := fun a b => (ModuleCat.CoextendScalars.equiv _ _ f).map_add a b
          map_smul' := fun r (q : Q) => by
            show f (r • q) = algebraMap k H r • f q
            refine Eq.trans ?_
              ((ModuleCat.CoextendScalars.equiv _ _ f).map_smul (algebraMap k H r) q)
            exact congrArg (fun c : Q => f c) ((Algebra.smul_def r q).trans
              (congrArg (· * q) ((π : H →ₐ[k] Q).commutes r).symm)) }
      map_add' := fun _ _ => rfl
      map_smul' := fun r f => LinearMap.ext fun (q : Q) => by
        show f (q * algebraMap k Q r) = algebraMap k H r • f q
        refine Eq.trans ?_
          ((ModuleCat.CoextendScalars.equiv _ _ f).map_smul (algebraMap k H r) q)
        exact congrArg (fun c : Q => f c) ((Algebra.commutes r q).symm.trans
          (congrArg (· * q) ((π : H →ₐ[k] Q).commutes r).symm)) }
  exact FiniteDimensional.of_injective ev fun f g hfg =>
    ModuleCat.CoextendScalars.ext (LinearMap.ext fun q => LinearMap.congr_fun hfg q)

variable (M : ModuleCat.{u} H)

/-- The evaluation at one, from the restricted coextension. -/
abbrev evalOne : (ModuleCat.restrictScalars (ringHomOf π)).obj
    ((ModuleCat.coextendScalars (ringHomOf π)).obj M) ⟶ M :=
  (ModuleCat.restrictCoextendScalarsAdj (ringHomOf π)).counit.app M

/-- Inflation of classes out of the trivial module. -/
def inflateTrivial (n : ℕ) :
    Ext.{u} (Bialgebra.trivialModule k Q) ((ModuleCat.coextendScalars (ringHomOf π)).obj M) n
      →ₗ[k] Ext.{u} (Bialgebra.trivialModule k H) M n :=
  (Ext.bilinearCompOfLinear k (Bialgebra.trivialModule k H) _ M 0 n n (zero_add n)
      (Ext.mk₀ (comapTrivialIso π).inv)).comp
    ((Ext.postcompOfLinear (Ext.mk₀ (evalOne π M)) k
        ((ModuleCat.restrictScalars (ringHomOf π)).obj (Bialgebra.trivialModule k Q))
        (add_zero n)).comp
      ((ModuleCat.restrictScalars (ringHomOf π)).mapExtLinearMap k _ _ n))

/-- The value of `inflateTrivial`. -/
theorem inflateTrivial_apply {n : ℕ}
    (y : Ext.{u} (Bialgebra.trivialModule k Q)
      ((ModuleCat.coextendScalars (ringHomOf π)).obj M) n) :
    inflateTrivial π M n y =
      (Ext.mk₀ (comapTrivialIso π).inv).comp (inflate (ringHomOf π) y) (zero_add n) :=
  rfl

/-- Inflation commutes with precomposition with classes. -/
theorem inflateTrivial_comp (c : EvenClass k Q) {n : ℕ}
    (y : Ext.{u} (Bialgebra.trivialModule k Q)
      ((ModuleCat.coextendScalars (ringHomOf π)).obj M) n) :
    inflateTrivial π M (c.degree + n) (c.cls.comp y rfl) =
      (c.comap π).cls.comp (inflateTrivial π M n y) rfl := by
  rw [inflateTrivial_apply, inflateTrivial_apply, inflate_comp]
  show _ = (ExtAlgebra.mapToComponent k (ModuleCat.restrictScalars (ringHomOf π))
    (comapTrivialIso π) c.degree c.cls).comp _ _
  rw [ExtAlgebra.mapToComponent_apply]
  rw [Ext.comp_assoc (Ext.mk₀ (comapTrivialIso π).inv)
      ((c.cls.mapExactFunctor _).comp (Ext.mk₀ (comapTrivialIso π).hom) (add_zero c.degree))
      _ (zero_add _) rfl (by omega),
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]

variable {M}

/-- **Finiteness over the pulled back classes**: for a module acyclic for the coextension, from
finiteness for the coextended module. -/
theorem isFiniteOver_comap_of_acyclic [FiniteDimensional k Q] {ι : Type v}
    (χ : ι → EvenClass k Q)
    (hχ : IsFiniteOver χ ((ModuleCat.coextendScalars (ringHomOf π)).obj M))
    (hacyc : ∀ n (x : Ext.{u} ((ModuleCat.restrictScalars (ringHomOf π)).obj (ModuleCat.of Q Q))
      M (n + 1)), x = 0) :
    IsFiniteOver (fun i => (χ i).comap π) M := by
  have : IsNoetherianRing Q := IsNoetherianRing.of_finite k Q
  have : Module.Finite k (Bialgebra.trivialModule k Q) :=
    (Bialgebra.trivialModuleEquiv k Q).symm.finiteDimensional
  have : Module.Finite Q (Bialgebra.trivialModule k Q) :=
    Module.Finite.of_restrictScalars_finite k Q _
  have := hχ
  let R := (ModuleCat.coextendScalars (ringHomOf π)).obj M
  let χ' := fun i => (χ i).comap π
  let F : ExtModule χ R →ₗ[k] ExtModule χ' M :=
    DirectSum.toModule k ℕ (ExtModule χ' M) fun n =>
      (ExtModule.of (χ := χ') n).comp (inflateTrivial π M n)
  have hF : ∀ n y, F (ExtModule.of n y) = ExtModule.of n (inflateTrivial π M n y) := fun n y =>
    DirectSum.toModule_lof k n y
  have hX : ∀ (i : ι) x, F ((MvPolynomial.X i : MvPolynomial ι k) • x) =
      (MvPolynomial.X i : MvPolynomial ι k) • F x := fun i x => by
    induction x using ExtModule.induction_on with
    | h0 => simp
    | hof n y =>
      rw [ExtModule.X_smul_of, hF, hF, ExtModule.X_smul_of, inflateTrivial_comp]
      rfl
    | hadd a b ha hb => simp only [smul_add, map_add, ha, hb]
  let F' : ExtModule χ R →ₗ[MvPolynomial ι k] ExtModule χ' M :=
    ExtModule.linearMapOfCommute F hX
  refine Module.Finite.of_surjective F' fun x => ?_
  show ∃ y, F y = x
  induction x using ExtModule.induction_on with
  | h0 => exact ⟨0, map_zero F⟩
  | hadd a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add F a b⟩
  | hof n z =>
    obtain ⟨y, hy⟩ := (inflate_bijective (ringHomOf π) hacyc
      (Bialgebra.trivialModule k Q) n).2 ((Ext.mk₀ (comapTrivialIso π).hom).comp z (zero_add n))
    refine ⟨ExtModule.of n y, ?_⟩
    rw [hF, inflateTrivial_apply, hy, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]

/-- **Finiteness over the inflated classes** for modules injective over the kernel. -/
theorem isFiniteOver_comap_of_injective {K : Type u} [Ring K] [HopfAlgebra k K]
    [FiniteDimensional k Q] (hπ : Function.Surjective π) (j : K →ₐc[k] H)
    (hker : ∀ h, π h = 0 → h ∈ Ideal.span (j '' {a | Coalgebra.counit (R := k) a = 0}))
    (hπj : ∀ a, π (j a) = algebraMap k Q (Coalgebra.counit a))
    (hproj : IsRightProjective (j : K →ₐ[k] H)) {ι : Type v} (χ : ι → EvenClass k Q)
    (hχ : ∀ V : ModuleCat.{u} Q, FiniteDimensional k V → IsFiniteOver χ V)
    [FiniteDimensional k M]
    (hM : Injective ((ModuleCat.restrictScalars (ringHomOf j)).obj M)) :
    IsFiniteOver (fun i => (χ i).comap π) M := by
  have hacyc := ext_restrictScalars_self_eq_zero (ι := (j : K →ₐ[k] H)) (π := (π : H →ₐ[k] Q))
    hπ (εK := Bialgebra.counitAlgHom k K) hker hπj hproj hM
  exact isFiniteOver_comap_of_acyclic π χ (hχ _ (finiteDimensional_coextendScalars π M))
    fun n x => hacyc n x

end GarsideBaxter.FiniteGeneration

end
