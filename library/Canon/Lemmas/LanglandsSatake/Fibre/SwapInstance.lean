/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FactorUnit
import Canon.Lemmas.LanglandsSatake.Fibre.SwapFibreReadings
import Canon.Lemmas.LanglandsSatake.Fibre.SwapKunneth
import Canon.Lemmas.LanglandsSatake.Fibre.SwapParity
import Canon.Lemmas.LanglandsSatake.Fibre.SwapReadings
import Canon.Lemmas.LanglandsSatake.Fibre.SwapUnits
import Canon.Lemmas.LanglandsSatake.Fibre.WindowBottom

/-!
# The exchange of readings on the windows

Two families on one space have a fibre on the bottom window and one on a space moved by an
automorphism.  When every map of the moved fibres comes with a map of the fibres on the window
that exchanges the classes of the families, and the bottom classes of the products are the
restrictions to the window, some morphism of the products exchanges the readings of the
transports at the moved fibres.

## Main results

* `LanglandsSatake.FactorFibre.exchange_ofUnitIso`: the exchange at isomorphic sources.
* `LanglandsSatake.exists_hom_of_windowBottom`: a map at the origin as one of the objects.
* `LanglandsSatake.exists_exchanged_readings_windows`: the exchange of the readings on windows.
* `LanglandsSatake.exists_exchanged_readings_kunneth`: the same, read by Künneth equivalences up
  to maps periodic in the degree.
-/

noncomputable section

universe u t w' v v₀ v₁ u' u₀ u₁

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped TensorProduct

namespace LanglandsSatake

section Unit

variable {k : Type t} [Field k] {T : Type u'} [Category.{v} T] [Abelian T] [Linear k T]
  [HasExt.{t} T] {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{t} D₀]
  {D₁ : Type u₁} [Category.{v₁} D₁] [Abelian D₁] [Linear k D₁] [HasExt.{t} D₁]
  (ψ : D₀ ⥤ D₀) [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ]
  (S : D₁ ⥤ D₁) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  {OL L L' : T} {O₀ Y₀ N N' : D₀} {O₁ X X' : D₁}
  (L₀ : FactorFibre.{t, t} k OL L O₀ N) (L₁ : FactorFibre.{t, t} k OL L O₁ X)
  (L₀' : FactorFibre.{t, t} k OL L' O₀ N') (L₁' : FactorFibre.{t, t} k OL L' O₁ X')
  (v₀ : O₀ ⟶ ψ.obj O₀) (v₁ : O₁ ⟶ S.obj O₁) (e : O₀ ≅ Y₀)

/-- **The exchange at isomorphic sources** of the fibres on which the maps of objects act. -/
theorem FactorFibre.exchange_ofUnitIso
    (h : ∀ w : X ⟶ S.obj X', ∃ φ₀ : N ⟶ ψ.obj N', ∀ n (x : Ext.{t} OL L n),
      ∃ x' : Ext.{t} OL L' n,
      (∀ (y : Ext.{t} O₀ N n) (y' : Ext.{t} O₀ N' n),
        x.comp L₀.cls rfl = L₀.γ.comp (y.mapExactFunctor L₀.push) (add_comm 1 n) →
          x'.comp L₀'.cls rfl = L₀'.γ.comp (y'.mapExactFunctor L₀'.push) (add_comm 1 n) →
            y.comp (Ext.mk₀ φ₀) (add_zero n) =
              (Ext.mk₀ v₀).comp (y'.mapExactFunctor ψ) (zero_add n)) ∧
      ∀ (y : Ext.{t} O₁ X n) (y' : Ext.{t} O₁ X' n),
        x.comp L₁.cls rfl = L₁.γ.comp (y.mapExactFunctor L₁.push) (add_comm 1 n) →
          x'.comp L₁'.cls rfl = L₁'.γ.comp (y'.mapExactFunctor L₁'.push) (add_comm 1 n) →
            y.comp (Ext.mk₀ w) (add_zero n) =
              (Ext.mk₀ v₁).comp (y'.mapExactFunctor S) (zero_add n))
    (w : X ⟶ S.obj X') :
    ∃ φ₀ : N ⟶ ψ.obj N', ∀ n (x : Ext.{t} OL L n),
      ∃ x' : Ext.{t} OL L' n,
      (∀ (y : Ext.{t} Y₀ N n) (y' : Ext.{t} Y₀ N' n),
        x.comp (L₀.ofUnitIso e).cls rfl =
            (L₀.ofUnitIso e).γ.comp (y.mapExactFunctor (L₀.ofUnitIso e).push) (add_comm 1 n) →
          x'.comp (L₀'.ofUnitIso e).cls rfl =
              (L₀'.ofUnitIso e).γ.comp (y'.mapExactFunctor (L₀'.ofUnitIso e).push)
                (add_comm 1 n) →
            y.comp (Ext.mk₀ φ₀) (add_zero n) =
              (Ext.mk₀ (e.inv ≫ v₀ ≫ ψ.map e.hom)).comp (y'.mapExactFunctor ψ) (zero_add n)) ∧
      ∀ (y : Ext.{t} O₁ X n) (y' : Ext.{t} O₁ X' n),
        x.comp L₁.cls rfl = L₁.γ.comp (y.mapExactFunctor L₁.push) (add_comm 1 n) →
          x'.comp L₁'.cls rfl = L₁'.γ.comp (y'.mapExactFunctor L₁'.push) (add_comm 1 n) →
            y.comp (Ext.mk₀ w) (add_zero n) =
              (Ext.mk₀ v₁).comp (y'.mapExactFunctor S) (zero_add n) := by
  obtain ⟨φ₀, hφ₀⟩ := h w
  refine ⟨φ₀, fun n x => ?_⟩
  obtain ⟨x', h₀, h₁⟩ := hφ₀ n x
  refine ⟨x', fun y y' hy hy' => ?_, h₁⟩
  have hc := h₀ ((Ext.mk₀ e.hom).comp y (zero_add n)) ((Ext.mk₀ e.hom).comp y' (zero_add n))
    (hy.trans (by simp [FactorFibre.ofUnitIso, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero]))
    (hy'.trans (by simp [FactorFibre.ofUnitIso, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero]))
  have hc' := congrArg (fun z => (Ext.mk₀ e.inv).comp z (zero_add n)) hc
  simpa [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] using hc'

end Unit

/-- The classes of a fibre with bijective restriction of a finite-dimensional space of classes are
finite-dimensional. -/
theorem finite_of_restrict_bijective {k : Type t} [Field k] {T : Type u'} [Category.{v} T]
    [Abelian T] [Linear k T] [HasExt.{t} T] {D₁ : Type u₁} [Category.{v₁} D₁] [Abelian D₁]
    [Linear k D₁] [HasExt.{t} D₁] {OL L : T} {O₁ X : D₁} (F : FactorFibre.{t, t} k OL L O₁ X)
    (hF : Function.Bijective F.restrict) {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (e : V ≃ₗ[k] ∀ n, Ext.{t} OL L n) :
    Module.Finite k ((classesFunctor k O₁).obj X) :=
  Module.Finite.equiv (e.trans (LinearEquiv.ofBijective F.restrict hF))

section Source

attribute [local instance] SheafOfModules.hasExt

/-- Classes out of the functions moved along an automorphism and preceded by an isomorphism. -/
theorem bijective_comp_mapExactFunctor_source {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] (t : X ⟶ X) [IsIso t.left]
    [PreservesFiniteLimits (modulePullback t)] [PreservesFiniteColimits (modulePullback t)]
    (v : structureModule X ≅ (modulePullback t).obj (structureModule X))
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (n : ℕ) :
    Function.Bijective fun y : Ext (structureModule X) M n =>
      (Ext.mk₀ v.hom).comp (y.mapExactFunctor (modulePullback t)) (zero_add n) := by
  let f := v ≪≫ transferPullbackEvalIso t
  have hf : Function.Bijective fun z : Ext (structureModule X) ((modulePullback t).obj M) n =>
      (Ext.mk₀ f.hom).comp z (zero_add n) := Function.bijective_iff_has_inverse.2
    ⟨fun z => (Ext.mk₀ f.inv).comp z (zero_add n), fun z => by simp, fun z => by simp⟩
  convert hf.comp (bijective_comp_mapExactFunctor_iso t M n) using 1
  funext y
  simp [f]

end Source

section Windows

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) {B : SmoothSpace k} (t : ∀ b, windowSpace ρ 0 b ⟶ B)
  [MonoidalCategory (ρ.SatakeCategory P)]
  [∀ A, FiniteDimensional k ((ρ.cohomology P γ).obj A)]

variable {A₁ A₂ : ρ.SatakeCategory P} {c : ℕ}
  (hA : StableSystem.start (A₁ ⊗ A₂).obj ≤ c) (hA' : StableSystem.start (A₂ ⊗ A₁).obj ≤ c)
  (hM : supportedModules ρ c (StableSystem.obj (A₁ ⊗ A₂).obj c))
  (hM' : supportedModules ρ c (StableSystem.obj (A₂ ⊗ A₁).obj c))
  (ψ : (windowSpace ρ 0 c).Modules ⥤ (windowSpace ρ 0 c).Modules)
  [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ] (ι : ψ ≅ 𝟭 _)
  (v₀ : ((smoothPullbackSystem k).pull (t c)).obj (structureModule B.toOver) ⟶
    ψ.obj (((smoothPullbackSystem k).pull (t c)).obj (structureModule B.toOver))) [IsIso v₀]

omit [∀ A, FiniteDimensional k ((ρ.cohomology P γ).obj A)] in
include hA hA' hM hM' ι in
/-- **A map at the origin as a map of the objects** on the bottom classes of the windows. -/
theorem exists_hom_of_windowBottom
    (φ₀ : (windowObj ρ P (A₁ ⊗ A₂) 0 c : (windowSpace ρ 0 c).Modules) ⟶
      ψ.obj (windowObj ρ P (A₂ ⊗ A₁) 0 c)) :
    ∃ f : A₁ ⊗ A₂ ⟶ A₂ ⊗ A₁, ∀ x y',
      gradedPost (windowBottom ρ γ hγ t (A₁ ⊗ A₂) c x) φ₀ = gradedPre v₀ (gradedMap ψ y') →
        windowBottom ρ γ hγ t (A₂ ⊗ A₁) c (((ρ.cohomology P γ).map f).hom x) = y' :=
  exists_hom_of_readings_level ρ (bottomTheta ρ) γ hγ hA hA' hM hM' (windowKappa ρ t c).hom ψ ι
    φ₀ v₀

variable {Z X₁ : Over (Spec (CommRingCat.of k))} [Smooth X₁.hom]
  (t₁ : X₁ ⟶ X₁) [IsIso t₁.left] [(modulePullback t₁).Additive] [(modulePullback t₁).Linear k]
  [PreservesFiniteLimits (modulePullback t₁)] [PreservesFiniteColimits (modulePullback t₁)]
  (v₁ : structureModule X₁ ≅ (modulePullback t₁).obj (structureModule X₁))
  {L L' : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {X₂ X₂' : SheafOfModules.{u} (differentialOperatorSheaf X₁)}
  (L₀ : FactorFibre.{u, u} k (structureModule Z) L
    (((smoothPullbackSystem k).pull (t c)).obj (structureModule B.toOver))
    (windowObj ρ P (A₁ ⊗ A₂) 0 c : (windowSpace ρ 0 c).Modules))
  (L₀' : FactorFibre.{u, u} k (structureModule Z) L'
    (((smoothPullbackSystem k).pull (t c)).obj (structureModule B.toOver))
    (windowObj ρ P (A₂ ⊗ A₁) 0 c : (windowSpace ρ 0 c).Modules))
  (L₁ : FactorFibre.{u, u} k (structureModule Z) L (structureModule X₁) X₂)
  (L₁' : FactorFibre.{u, u} k (structureModule Z) L' (structureModule X₁) X₂')
  (hL₁' : Function.Bijective L₁'.restrict)
  (hexchange : ∀ w : X₂ ⟶ (modulePullback t₁).obj X₂', 
      ∃ φ₀ : (windowObj ρ P (A₁ ⊗ A₂) 0 c : (windowSpace ρ 0 c).Modules) ⟶
        ψ.obj (windowObj ρ P (A₂ ⊗ A₁) 0 c), ∀ n (x : Ext (structureModule Z) L n),
    ∃ x' : Ext (structureModule Z) L' n,
    (∀ y y', x.comp L₀.cls rfl = L₀.γ.comp (Ext.mapExactFunctor L₀.push y) (add_comm 1 n) →
      x'.comp L₀'.cls rfl = L₀'.γ.comp (Ext.mapExactFunctor L₀'.push y') (add_comm 1 n) →
        y.comp (Ext.mk₀ φ₀) (add_zero n) =
          (Ext.mk₀ v₀).comp (Ext.mapExactFunctor ψ y') (zero_add n)) ∧
    ∀ y y', x.comp L₁.cls rfl = L₁.γ.comp (Ext.mapExactFunctor L₁.push y) (add_comm 1 n) →
      x'.comp L₁'.cls rfl = L₁'.γ.comp (Ext.mapExactFunctor L₁'.push y') (add_comm 1 n) →
        y.comp (Ext.mk₀ w) (add_zero n) =
          (Ext.mk₀ v₁.hom).comp (Ext.mapExactFunctor (modulePullback t₁) y') (zero_add n))
  (e : (ρ.cohomology P γ).obj (A₁ ⊗ A₂) ≃ₗ[k] ∀ n, Ext (structureModule Z) L n)
  (e' : (ρ.cohomology P γ).obj (A₂ ⊗ A₁) ≃ₗ[k] ∀ n, Ext (structureModule Z) L' n)
  (he : ∀ x, L₀.restrict (e x) = windowBottom ρ γ hγ t (A₁ ⊗ A₂) c x)
  (he' : ∀ x, L₀'.restrict (e' x) = windowBottom ρ γ hγ t (A₂ ⊗ A₁) c x)
  {Q Q' P₂ P₂' : Type*} [AddCommGroup Q] [_root_.Module k Q] [AddCommGroup Q']
  [_root_.Module k Q'] [AddCommGroup P₂] [_root_.Module k P₂] [AddCommGroup P₂']
  [_root_.Module k P₂'] {TA : FactorTransport.{u, w'} k ((ρ.cohomology P γ).obj A₁) Q}
  {TB : FactorTransport.{u, w'} k ((ρ.cohomology P γ).obj A₂) Q'}
  {box : Q ⊗[k] ((ρ.cohomology P γ).obj A₂ : Type u) →ₗ[k] P₂}
  {box' : Q' ⊗[k] ((ρ.cohomology P γ).obj A₁ : Type u) →ₗ[k] P₂'}
  {j : (ρ.cohomology P γ).obj (A₁ ⊗ A₂) →ₗ[k] P₂}
  {j' : (ρ.cohomology P γ).obj (A₂ ⊗ A₁) →ₗ[k] P₂'}
  (S₁ : PairTransport TA box j) (S₂ : PairTransport TB box' j')
  (u₁ : X₂ ⟶ X₂) (u₁' : X₂' ⟶ X₂')
  (hu₁' : Function.Bijective fun z : ∀ n, Ext (structureModule X₁) X₂' n => gradedPost z u₁')
  (φ : (∀ n, Ext (structureModule X₁) X₂ n) →
    ((ρ.cohomology P γ).obj A₁ : Type u) ⊗[k] ((ρ.cohomology P γ).obj A₂ : Type u))
  (φ' : (∀ n, Ext (structureModule X₁) X₂' n) →
    ((ρ.cohomology P γ).obj A₂ : Type u) ⊗[k] ((ρ.cohomology P γ).obj A₁ : Type u))
  (hgen : ∀ x, S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor ((ρ.cohomology P γ).obj A₂)
    (φ (gradedPost (L₁.restrict (e x)) u₁))))
  (hgen' : ∀ x, S₂.res₁ (S₂.family x) = S₂.box₁ (TB.source.rTensor ((ρ.cohomology P γ).obj A₁)
    (φ' (gradedPost (L₁'.restrict (e' x)) u₁'))))
  (w₀ : X₂ ⟶ (modulePullback t₁).obj X₂')
  (hw₀ : ∀ z, φ' (((movedBack k (modulePullback t₁) v₁.hom
      (bijective_comp_mapExactFunctor_source t₁ v₁)).app X₂').hom (gradedPost z w₀)) =
    TensorProduct.comm k _ _ (φ z))

include hA hA' hM hM' ι hL₁' hexchange he he' hu₁' hgen hgen' hw₀ in
/-- **The exchange of the readings on windows.** -/
theorem exists_exchanged_readings_windows :
    ∃ f : A₁ ⊗ A₂ ⟶ A₂ ⊗ A₁, ∀ x, ∃ s,
      S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor ((ρ.cohomology P γ).obj A₂) s) ∧
      S₂.res₁ (S₂.family (((ρ.cohomology P γ).map f).hom x)) =
        S₂.box₁ (TB.source.rTensor ((ρ.cohomology P γ).obj A₁)
          (TensorProduct.comm k _ _ s)) := by
  have := finite_of_restrict_bijective L₁' hL₁' e'
  exact exists_exchanged_readings_of_fibres ψ (modulePullback t₁) L₀ L₁ L₀' L₁' v₀ v₁.hom
    (bijective_comp_mapExactFunctor_source t₁ v₁) hexchange (ρ.cohomology P γ) e e'
    (windowBottom ρ γ hγ t (A₁ ⊗ A₂) c) (windowBottom ρ γ hγ t (A₂ ⊗ A₁) c)
    (bijective_bottomClasses ρ (bottomTheta ρ) (windowKappa ρ t c).hom γ hγ _ hA' hM').1 he he'
    (exists_hom_of_windowBottom ρ γ hγ t hA hA' hM hM' ψ ι v₀)
    S₁ S₂ u₁ u₁' hu₁' φ φ' hgen hgen' w₀ hw₀

variable {π : X₂ ⟶ X₂} (hπ : ∀ (p : ℕ) (a : Ext (structureModule X₁) X₂ p),
    a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
  {π' : X₂' ⟶ X₂'} (hπ' : ∀ (p : ℕ) (a : Ext (structureModule X₁) X₂' p),
    a.comp (Ext.mk₀ π') (add_zero p) = if Odd p then a else 0)
  (p₁ : ℕ → (X₂ ⟶ X₂)) (hp₁ : ∀ l, p₁ (l + 2) = p₁ l)
  (p₁' : ℕ → (X₂' ⟶ X₂')) (hp₁' : ∀ l, p₁' (l + 2) = p₁' l)
  (hbij : ∀ l, Function.Bijective fun a : Ext (structureModule X₁) X₂' l =>
    a.comp (Ext.mk₀ (p₁' l)) (add_zero l))
  (kA : ((ρ.cohomology P γ).obj A₁ : Type u) ⊗[k] ((ρ.cohomology P γ).obj A₂ : Type u) ≃ₗ[k]
    ∀ n, Ext (structureModule X₁) X₂ n)
  (kB : ((ρ.cohomology P γ).obj A₂ : Type u) ⊗[k] ((ρ.cohomology P γ).obj A₁ : Type u) ≃ₗ[k]
    ∀ n, Ext (structureModule X₁) X₂' n)
  (hw : ∃ w₀ : X₂ ⟶ (modulePullback t₁).obj X₂', ∀ z, gradedPost (kA z) w₀ =
    gradedPre v₁.hom (gradedMap (modulePullback t₁) (kB (TensorProduct.comm k _ _ z))))
  (hread : ∀ x, S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor ((ρ.cohomology P γ).obj A₂)
    (kA.symm fun l => (L₁.restrict (e x) l).comp (Ext.mk₀ (p₁ l)) (add_zero l))))
  (hread' : ∀ x, S₂.res₁ (S₂.family x) = S₂.box₁ (TB.source.rTensor ((ρ.cohomology P γ).obj A₁)
    (kB.symm fun l => (L₁'.restrict (e' x) l).comp (Ext.mk₀ (p₁' l)) (add_zero l))))

include hA hA' hM hM' ι hL₁' hexchange he he' hπ hπ' hp₁ hp₁' hbij hw hread hread' in
/-- **The exchange of the readings by Künneth equivalences**, up to maps periodic in the degree. -/
theorem exists_exchanged_readings_kunneth :
    ∃ f : A₁ ⊗ A₂ ⟶ A₂ ⊗ A₁, ∀ x, ∃ s,
      S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor ((ρ.cohomology P γ).obj A₂) s) ∧
      S₂.res₁ (S₂.family (((ρ.cohomology P γ).map f).hom x)) =
        S₂.box₁ (TB.source.rTensor ((ρ.cohomology P γ).obj A₁)
          (TensorProduct.comm k _ _ s)) := by
  obtain ⟨u₁, hu₁⟩ := exists_gradedPost_eq_of_periodic hπ p₁ hp₁
  obtain ⟨u₁', hu₁', hb⟩ := exists_gradedPost_eq_of_periodic_bijective hπ' p₁' hp₁' hbij
  obtain ⟨w₀, hw₀⟩ := hw
  exact exists_exchanged_readings_windows ρ γ hγ t hA hA' hM hM' ψ ι v₀ t₁ v₁ L₀ L₀' L₁ L₁' hL₁'
    hexchange e e' he he' S₁ S₂ u₁ u₁' hb kA.symm kB.symm
    (fun x => (hread x).trans (congrArg
      (fun z => S₁.box₁ (TA.source.rTensor _ (kA.symm z))) (hu₁ (L₁.restrict (e x)))))
    (fun x => (hread' x).trans (congrArg
      (fun z => S₂.box₁ (TB.source.rTensor _ (kB.symm z))) (hu₁' (L₁'.restrict (e' x))))) w₀
    (symm_movedBack_eq (modulePullback t₁) (bijective_comp_mapExactFunctor_source t₁ v₁) hw₀)

end Windows

end LanglandsSatake

end
