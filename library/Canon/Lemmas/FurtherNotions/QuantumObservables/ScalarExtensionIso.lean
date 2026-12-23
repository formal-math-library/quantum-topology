/-
Reductions of prefactorization algebras as extensions of scalars.
-/
import Canon.FieldTheory.BV.QuantumObservables.Statements.ScalarExtension
import Canon.FieldTheory.WeissDescent

/-!
# Reductions as extensions of scalars

Let `φ : R → S` be a surjective ring homomorphism and `G` a prefactorization algebra over `S` made
of elements of a module `V`.  If maps `π` from the values of a prefactorization algebra `F` over `R`
onto those elements are linear over `φ`, have as kernels the multiples of the kernel of `φ`, and
respect differentials, products and units, then `S ⊗ F` is isomorphic to `G`, by `1 ⊗ a ↦ π a`.
-/

universe v s u w

open CategoryTheory TopologicalSpace TensorProduct ModuleCat FurtherNotions.PrefactorizationAlgebra
open scoped ChangeOfRings

noncomputable section

namespace FurtherNotions.QuantumObservables

variable {R : Type u} [CommRing R] {S : Type s} [CommRing S] {φ : R →+* S}

section Module

variable {M : ModuleCat.{v} R} {N : ModuleCat.{max v s} S}

/-- The linear map on the extension of scalars that belongs to a map linear over `φ`. -/
def liftScalars (g : M →ₛₗ[φ] N) : (extendScalars φ).obj M →ₗ[S] N :=
  letI := φ.toAlgebra
  letI := Module.compHom N φ
  haveI : IsScalarTower R S N := ⟨fun r s n => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  LinearMap.liftBaseChange S
    ({ toFun := g, map_add' := map_add g, map_smul' := g.map_smulₛₗ } : M →ₗ[R] N)

/-- If `φ` is onto, then each element of the extension of scalars has the form `1 ⊗ a`. -/
theorem exists_tmul_eq (hφ : Function.Surjective φ) (x : (extendScalars φ).obj M) :
    ∃ a : M, (1 : S) ⊗ₜ[R,φ] a = x := by
  let := φ.toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, tmul_zero _ _⟩
  | tmul s a =>
    obtain ⟨r, rfl⟩ := hφ s
    refine ⟨r • a, ?_⟩
    exact (tmul_smul r (1 : S) a).trans ((smul_tmul' r (1 : S) a).trans
      (congrArg (· ⊗ₜ[R] a) ((Algebra.smul_def r (1 : S)).trans (mul_one _))))
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, tmul_add _ _ _⟩

/-- If `φ` and `g` are onto and the kernel of `g` consists of multiples of the kernel of `φ`, the
map on the extension of scalars is bijective. -/
theorem liftScalars_bijective (hφ : Function.Surjective φ) {g : M →ₛₗ[φ] N}
    (hg : Function.Surjective g) (hker : ∀ a, g a = 0 → ∃ r b, φ r = 0 ∧ a = r • b) :
    Function.Bijective (liftScalars g) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_tmul_eq hφ x
    obtain ⟨r, b, hr, rfl⟩ := hker a ((one_smul S _).symm.trans hx)
    let := φ.toAlgebra
    exact (tmul_smul r (1 : S) b).trans ((smul_tmul' r (1 : S) b).trans
      ((congrArg (· ⊗ₜ[R] b) ((Algebra.smul_def r (1 : S)).trans
        ((congrArg (· * (1 : S)) hr).trans (zero_mul _)))).trans (zero_tmul _ _)))
  · obtain ⟨a, rfl⟩ := hg y
    exact ⟨(1 : S) ⊗ₜ[R,φ] a, one_smul S _⟩

end Module

variable {X : Type w} [TopologicalSpace X] {V : Type*} [AddCommGroup V] [Module S V]
  {F : PrefactorizationAlgebra.{v} R X} {G : PrefactorizationAlgebra.{max v s} S X}
  {e : ∀ U p, (G.obj U).X p →ₗ[S] V} {E : Opens X → ℤ → Set V} {one : V} {mul : V → V → V}
  {d : V → V} {π : ∀ U p, (F.obj U).X p →+ V}

/-- The map to the values of `G` that is `π` on elements. -/
theorem exists_semilinear (hG : G.IsAlgebraOfElements e E one mul d)
    (hrange : ∀ U p, Set.range (π U p) = E U p)
    (hsmul : ∀ U p (r : R) a, π U p (r • a) = φ r • π U p a) (U : Opens X) (p : ℤ) :
    ∃ g : (F.obj U).X p →ₛₗ[φ] (G.obj U).X p, ∀ a, e U p (g a) = π U p a := by
  have h : ∀ a, ∃ b, e U p b = π U p a := fun a => by
    have ha : π U p a ∈ E U p := hrange U p ▸ ⟨a, rfl⟩
    rwa [← hG.range_eq] at ha
  choose g hg using h
  refine ⟨{ toFun := g
            map_add' := fun a b => hG.injective U p ?_
            map_smul' := fun r a => hG.injective U p ?_ }, hg⟩
  · rw [hg, map_add, map_add, hg, hg]
  · rw [hg, hsmul, (e U p).map_smul, hg]

/-- **Reduction is extension of scalars**: maps `π` of the values of `F` onto the elements of which
`G` is made, linear over a surjective ring homomorphism `φ` and with the multiples of its kernel as
kernels, which respect differentials, products and units, give an isomorphism of the extension of
scalars of `F` along `φ` with `G`. -/
theorem exists_iso (hφ : Function.Surjective φ) (hG : G.IsAlgebraOfElements e E one mul d)
    (hrange : ∀ U p, Set.range (π U p) = E U p)
    (hsmul : ∀ U p (r : R) a, π U p (r • a) = φ r • π U p a)
    (hker : ∀ U p a, π U p a = 0 → ∃ (r : R) (b : (F.obj U).X p), φ r = 0 ∧ a = r • b)
    (hd : ∀ U p a, π U (p + 1) ((F.obj U).d p (p + 1) a) = d (π U p a))
    (hmul : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r) a b, π W r (F.mul hU hV h hr a b) = mul (π U p a) (π V q b))
    (hone : π ⊥ 0 F.one = one) :
    ∃ ψ : Iso (scalarExtension φ F) G, ∀ U p a,
      e U p ((ψ.app U).hom.f p (toScalarExtension φ F U p a)) = π U p a := by
  choose g hg using exists_semilinear (F := F) (φ := φ) hG hrange hsmul
  have hbij : ∀ U p, Function.Bijective (liftScalars (g U p)) := fun U p =>
    liftScalars_bijective hφ (fun b => by
      have hb : e U p b ∈ Set.range (π U p) := by
        rw [hrange, ← hG.range_eq]
        exact ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := hb
      exact ⟨a, hG.injective U p ((hg U p a).trans ha)⟩) fun a ha =>
        hker U p a (by rw [← hg, ha, map_zero])
  have hone' : ∀ U p a, liftScalars (g U p) ((1 : S) ⊗ₜ[R,φ] a) = g U p a :=
    fun U p a => one_smul S _
  let ι : ∀ U p, ((scalarExtension φ F).obj U).X p ≅ (G.obj U).X p := fun U p =>
    (LinearEquiv.ofBijective (liftScalars (g U p)) (hbij U p)).toModuleIso
  let app : ∀ U, (scalarExtension φ F).obj U ≅ G.obj U := fun U =>
    HomologicalComplex.Hom.isoOfComponents (ι U) fun i j hij => by
      obtain rfl : i + 1 = j := hij
      refine ModuleCat.hom_ext (extendScalars_ext fun a => ?_)
      refine hG.injective U (i + 1) ?_
      refine (congrArg (e U (i + 1)) (congrArg ((G.obj U).d i (i + 1)) (hone' U i a))).trans ?_
      refine Eq.trans ?_ (congrArg (e U (i + 1))
        (hone' U (i + 1) ((F.obj U).d i (i + 1) a))).symm
      rw [hG.map_d, hg, hg, hd]
  refine ⟨Iso.ofMul app (fun {U V W} hU hV h {p q r} hr x y => ?_)
    (hG.injective ⊥ 0 ((congrArg (e ⊥ 0) (hone' ⊥ 0 F.one)).trans
      ((hg ⊥ 0 F.one).trans (hone.trans hG.map_one.symm)))), fun U p a => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_tmul_eq hφ x
    obtain ⟨b, rfl⟩ := exists_tmul_eq hφ y
    have h₁ : (app W).hom.f r ((scalarExtension φ F).mul hU hV h hr
        ((1 : S) ⊗ₜ[R,φ] a) ((1 : S) ⊗ₜ[R,φ] b)) = g W r (F.mul hU hV h hr a b) :=
      (congrArg (· • g W r (F.mul hU hV h hr a b)) (mul_one (1 : S))).trans (one_smul S _)
    refine hG.injective W r ((congrArg (e W r) h₁).trans ?_)
    refine Eq.trans ?_ (congrArg₂ (fun a b => e W r (G.mul hU hV h hr a b)) (hone' U p a)
      (hone' V q b)).symm
    rw [hG.map_mul, hg, hg, hg, hmul]
  · exact (congrArg (e U p) (hone' U p a)).trans (hg U p a)

end FurtherNotions.QuantumObservables
