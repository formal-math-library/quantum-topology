import Canon.ClassicalLanglands.ConnectionAlong
import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong

/-!
# Connections carried along isomorphisms

A connection along `p : Z ⟶ X`, linear over `q : Z ⟶ S`, is carried along an isomorphism of
modules. If all functions on `Z` come from `S`, two isomorphisms of invertible modules carry it to
the same connection, as they differ by a function on `S`.

## Main results

* `ClassicalLanglands.exists_connectionAlong_of_iso`: carrying a connection.
* `ClassicalLanglands.connectionAlong_eq_of_iso`: independence of the isomorphism.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {q : Z ⟶ S} {N N' : Z.left.Modules}

/-- A connection is carried along an isomorphism. -/
theorem exists_connectionAlong_of_iso (ψ : N' ≅ N)
    (C : ConnectionAlong p q N) :
    ∃ C' : ConnectionAlong p q N', ∀ (U : X.left.Opens) (V : Z.left.Opens)
      (h : V ≤ p.left ⁻¹ᵁ U) (P : vectorFields X U) (s : Γ(N', V)),
      (ψ.hom.app V).hom (C'.act h P s) = C.act h P ((ψ.hom.app V).hom s) := by
  let a : ∀ O : Z.left.Opens, Γ(N', O) →+ Γ(N, O) := fun O => (ψ.hom.app O).hom
  let c : ∀ O : Z.left.Opens, Γ(N, O) →+ Γ(N', O) := fun O => (ψ.inv.app O).hom
  have hac : ∀ (O) (w : Γ(N, O)), a O (c O w) = w := fun O w =>
    congrArg (fun q => (Scheme.Modules.Hom.app q O).hom w) ψ.inv_hom_id
  have hca : ∀ (O) (w : Γ(N', O)), c O (a O w) = w := fun O w =>
    congrArg (fun q => (Scheme.Modules.Hom.app q O).hom w) ψ.hom_inv_id
  have has : ∀ (O) (r : Γ(Z.left, O)) (w : Γ(N', O)), a O (r • w) = r • a O w := fun O r w =>
    Scheme.Modules.Hom.app_smul ψ.hom r w
  have hcs : ∀ (O) (r : Γ(Z.left, O)) (w : Γ(N, O)), c O (r • w) = r • c O w := fun O r w =>
    Scheme.Modules.Hom.app_smul ψ.inv r w
  have hres : ∀ {O O' : Z.left.Opens} (i : O' ≤ O) (w : Γ(N', O)),
      a O' (restrictModuleSection N' i w) = restrictModuleSection N i (a O w) := fun i w =>
    ConcreteCategory.congr_hom (ψ.hom.mapPresheaf.naturality (homOfLE i).op) w
  have hres' : ∀ {O O' : Z.left.Opens} (i : O' ≤ O) (w : Γ(N, O)),
      c O' (restrictModuleSection N i w) = restrictModuleSection N' i (c O w) := fun i w =>
    ConcreteCategory.congr_hom (ψ.inv.mapPresheaf.naturality (homOfLE i).op) w
  refine ⟨
    { isPullback := C.isPullback
      act := fun {U V} h =>
        { toFun := fun P => (c V).comp ((C.act h P).comp (a V))
          map_zero' := by ext s; simp
          map_add' := fun P P' => by ext s; simp }
      act_map := fun {U V V'} h i P s => (hres' i _).symm.trans
        (congrArg (c V') ((C.act_map h i P _).trans (congrArg _ (hres i s).symm)))
      act_restrict := fun {U U' V} hU h P s => congrArg (c V) (C.act_restrict hU h P _)
      act_smul := fun {U V} h r P s =>
        (congrArg (c V) (C.act_smul h r P _)).trans (hcs V _ _)
      act_leibniz := fun {U V} h r P s =>
        ((congrArg (c V) ((congrArg (C.act h P) (has V _ _)).trans (C.act_leibniz h r P _))).trans
          (map_add (c V) _ _)).trans (congrArg₂ (· + ·)
            ((hcs V _ _).trans (congrArg _ (hca V s))) (hcs V _ _))
      act_const := fun {U V W} h hW r P s =>
        (congrArg (c V) ((congrArg (C.act h P) (has V _ _)).trans
          (C.act_const h hW r P _))).trans (hcs V _ _)
      act_lie := fun {U V} h P Q s =>
        ((congrArg (c V) (C.act_lie h P Q _)).trans (map_sub (c V) _ _)).trans
          (congrArg₂ (· - ·) (congrArg (fun z => c V (C.act h P z)) (hac V _).symm)
            (congrArg (fun z => c V (C.act h Q z)) (hac V _).symm)) },
    fun U V h P s => hac V _⟩

/-- **Isomorphisms of invertible modules carry a connection to the same connection**, where the
functions on `X × T` come from `T`. -/
theorem connectionAlong_eq_of_iso (hfun : Function.Surjective (q.left.app ⊤))
    (hN' : N'.IsInvertible) {ψ ψ' : N' ≅ N} {C : ConnectionAlong p q N}
    {C₁ C₂ : ConnectionAlong p q N'}
    (h₁ : ∀ (U : X.left.Opens) (V : Z.left.Opens)
      (h : V ≤ p.left ⁻¹ᵁ U) (P : vectorFields X U) (s : Γ(N', V)),
      (ψ.hom.app V).hom (C₁.act h P s) = C.act h P ((ψ.hom.app V).hom s))
    (h₂ : ∀ (U : X.left.Opens) (V : Z.left.Opens)
      (h : V ≤ p.left ⁻¹ᵁ U) (P : vectorFields X U) (s : Γ(N', V)),
      (ψ'.hom.app V).hom (C₂.act h P s) = C.act h P ((ψ'.hom.app V).hom s)) : C₁ = C₂ := by
  let θ : N' ⟶ N' := ψ.hom ≫ ψ'.inv
  obtain ⟨w, hw⟩ := Scheme.Modules.exists_eq_smul_of_linear (a := fun W => (θ.app W).hom) hN'
    (fun i s => (ConcreteCategory.congr_hom (θ.mapPresheaf.naturality (homOfLE i).op) s).symm)
    (fun W r s => Scheme.Modules.Hom.app_smul θ r s)
  obtain ⟨t, ht⟩ := hfun w
  let κ : ∀ O : Z.left.Opens, Γ(Z.left, O) := fun O =>
    pullSection q (U := ⊤) (show O ≤ q.left ⁻¹ᵁ ⊤ from fun _ _ => trivial) t
  have hκ : ∀ (O : Z.left.Opens) (s : Γ(N', O)),
      (ψ.hom.app O).hom s = κ O • (ψ'.hom.app O).hom s := fun O s => by
    have e : (θ.app O).hom s = κ O • s := by
      refine (hw O s).trans (congrArg (fun r : Γ(Z.left, O) => r • s) ?_)
      rw [← ht, Scheme.Hom.app_eq_appLE]
      exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_map q.left _
        (homOfLE (le_top : O ≤ ⊤)).op) t
    have e' : (ψ.hom.app O).hom s = (ψ'.hom.app O).hom ((θ.app O).hom s) :=
      congrArg (fun m => (Scheme.Modules.Hom.app m O).hom s)
        (show ψ.hom = θ ≫ ψ'.hom by simp [θ])
    rw [e', e]
    exact Scheme.Modules.Hom.app_smul ψ'.hom _ _
  cases C₁
  cases C₂
  congr 1
  funext U V h
  refine AddMonoidHom.ext fun P => AddMonoidHom.ext fun s => ?_
  have hinv : Function.LeftInverse (fun z => (ψ.inv.app V).hom z) (ψ.hom.app V).hom := fun z =>
    congrArg (fun m => (Scheme.Modules.Hom.app m V).hom z) ψ.hom_inv_id
  exact hinv.injective ((h₁ U V h P s).trans (((congrArg (C.act h P) (hκ V s)).trans
    ((C.act_const (W := ⊤) h (fun _ _ => trivial) t P _).trans
      (congrArg (fun z : Γ(N, V) => κ V • z) (h₂ U V h P s).symm))).trans (hκ V _).symm))

end ClassicalLanglands

end
