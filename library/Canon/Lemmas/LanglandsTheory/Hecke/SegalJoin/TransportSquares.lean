import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.Cylinder
import Canon.Lemmas.LanglandsTheory.Hecke.ValueSquare

/-!
# Squares of transports of parts over animated algebras

Transports of parts over animated algebras whose paths have as chains the maps to the images
compose to transports with the composites as chains.  So on a commuting square of parts whose
operations form a pullback of objects over reduced algebras there is a square of transports whose
cylinder gives a pointwise equivalence to the fibre product by paths.

## Main definitions and results

* `LanglandsTheory.Hecke.IsObjectTransport`: transports of parts from transport of objects.
* `LanglandsTheory.Hecke.exists_isObjectTransport`: they exist.
* `LanglandsTheory.Hecke.exists_transportSquare`: **the square of a pullback of objects**.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap deRhamPoints pointsMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {n : ℕ} {σ : ComposableArrows O n}

/-- The map of prestacks of a transport of parts. -/
def targetMap {x y : SubOperation π σ} {f : x ⟶ y} (T : PartTransport ω a f) :
    operationPrestack ω a hW ((SubOperation.toOperation σ).obj x) ⟶
      operationPrestack ω a hW ((SubOperation.toOperation σ).obj y) :=
  ObjectProperty.homMk (Over.homMk T.target T.target_base)

/-- A transport of parts comes from transport of objects: it has that map of prestacks and the
chains of its paths are the maps to the images. -/
def IsObjectTransport {x y : SubOperation π σ} {f : x ⟶ y} (T : PartTransport ω a f) : Prop :=
  targetMap hW T = transportPoints hlift hfac hc hW ((SubOperation.toOperation σ).map f) ∧
    T.path ≫ c = Prestack.Hom.points (operationFibreIso hlift hfac hc hW _).inv ▷ Δ[1] ≫
      transportPath hlift hfac ((SubOperation.toOperation σ).map f)

/-- Transports from transport of objects exist. -/
theorem exists_isObjectTransport {x y : SubOperation π σ} (f : x ⟶ y) :
    ∃ T : PartTransport ω a f, IsObjectTransport hlift hfac hc hW T := by
  obtain ⟨L, hω, ha, h₀, h₁, hL⟩ := exists_transportPath hlift hfac hc hW
    ((SubOperation.toOperation σ).map f)
  let h := transportPoints hlift hfac hc hW ((SubOperation.toOperation σ).map f)
  exact ⟨{ target := Prestack.Hom.points h
           path := L
           path_toOperation := hω.trans (congrArg (snd _ _ ≫ ·) (partEdge_toOperation f).symm)
           path_base := ha
           ι₀_path := h₀
           ι₁_path := h₁ }, ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl), hL⟩

/-- A transport along an equal map of parts has the same path. -/
theorem castTransport_path {x y : SubOperation π σ} {f f' : x ⟶ y} (e : f = f')
    (T : PartTransport ω a f) : (castTransport e T).path = T.path := by
  subst e
  rfl

/-- The object of the image of a point under a transport of points. -/
theorem pointObject_transportPoints {ρ ρ' : Operation π} (f : ρ ⟶ ρ')
    (z : (operationPrestack ω a hW ρ).points _⦋0⦌) {o : OperationObjects p ρ}
    (ho : (deRhamPoints (operationFibre p hlift hfac ρ)).app _
      ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).inv).app _ z) =
        nerveEquiv.symm o) :
    (deRhamPoints (operationFibre p hlift hfac ρ')).app _
        ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ').inv).app _
          ((Prestack.Hom.points (transportPoints hlift hfac hc hW f)).app _ z)) =
      nerveEquiv.symm (transportObj p hlift f o) := by
  let i := operationFibreIso hlift hfac hc hW
  have e : transportPoints hlift hfac hc hW f ≫ (i ρ').inv =
      (i ρ).inv ≫ deRhamMap (operationTransport p hlift hfac f) := by
    simp [i, transportPoints]
  refine (congrArg (fun m => (deRhamPoints (operationFibre p hlift hfac ρ')).app (op ⦋0⦌)
    ((Prestack.Hom.points m).app _ z)) e).trans ?_
  refine (congrArg (fun m => m.app (op ⦋0⦌) ((Prestack.Hom.points (i ρ).inv).app _ z))
    (ClassicalPrestack.isPullback_deRhamPoints (operationTransport p hlift hfac f)).w.symm).trans
      ((congrArg ((pointsMap (operationTransport p hlift hfac f)).app _) ho).trans ?_)
  exact ComposableArrows.ext₀ rfl

/-- The chains of composites of transports from transport of objects are the composites of the
maps to the images. -/
theorem isComposite_vertical {x y y' : SubOperation π σ} {f : x ⟶ y} {g : y ⟶ y'}
    {T : PartTransport ω a f} {T' : PartTransport ω a g} {T'' : PartTransport ω a (f ≫ g)}
    (hT : IsObjectTransport hlift hfac hc hW T) (hT' : IsObjectTransport hlift hfac hc hW T')
    (hT'' : PartTransport.IsComposite T T' T'')
    (z : (operationPrestack ω a hW ((SubOperation.toOperation σ).obj x)).points _⦋0⦌)
    (o : OperationObjects p ((SubOperation.toOperation σ).obj x))
    (ho : (deRhamPoints (operationFibre p hlift hfac ((SubOperation.toOperation σ).obj x))).app _
      ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW _).inv).app _ z) =
        nerveEquiv.symm o) :
    c.app _ (T''.path.app _
        ((operationPrestack ω a hW ((SubOperation.toOperation σ).obj x)).points.σ 0 z,
          verticalEdge)) =
      ComposableArrows.mk₁ (transportHom p hlift ((SubOperation.toOperation σ).map f) o ≫
        transportHom p hlift ((SubOperation.toOperation σ).map g)
          (transportObj p hlift ((SubOperation.toOperation σ).map f) o)) := by
  obtain ⟨-, L, -, -, hL₂, hL₀, hL₁⟩ := hT''
  rw [← hL₁]
  refine vertical_of_triangle (c := c) L z ?_ ?_
  · rw [hL₂]
    exact transportPath_vertical hlift hfac hc hW _ hT.2 z ho
  · rw [hL₀]
    refine (congrArg (fun w => c.app _ (T'.path.app _ (w, verticalEdge)))
      (σ_naturality_apply T.target 0 z)).trans
        (transportPath_vertical hlift hfac hc hW _ hT'.2 (T.target.app _ z) ?_)
    refine (congrArg (fun m => (deRhamPoints
      (operationFibre p hlift hfac ((SubOperation.toOperation σ).obj y))).app (op ⦋0⦌)
        ((Prestack.Hom.points (operationFibreIso hlift hfac hc hW _).inv).app _
          ((Prestack.Hom.points m).app _ z))) hT.1).trans ?_
    exact pointObject_transportPoints hlift hfac hc hW _ z ho

include hc hW in
/-- **The square of a pullback of objects**: over a transport from transport of objects a
commuting square of parts whose operations form a pullback of objects has a square of transports
from transport of objects, and the map to the fibre product with its cylinder as path is a
pointwise equivalence. -/
theorem exists_transportSquare {x y x' y' : SubOperation π σ} {f : x ⟶ y} (toLeft : x ⟶ x')
    (push : x' ⟶ y') (toRight : y ⟶ y') (comm : toLeft ≫ push = f ≫ toRight)
    (hP : IsObjectPullback p ((SubOperation.toOperation σ).map f)
      ((SubOperation.toOperation σ).map toLeft) ((SubOperation.toOperation σ).map push)
      ((SubOperation.toOperation σ).map toRight))
    {T : PartTransport ω a f} (hT : IsObjectTransport hlift hfac hc hW T) :
    ∃ S : PartSquare T, S.left = x' ∧ S.right = y' ∧
      IsObjectTransport hlift hfac hc hW S.leftTransport ∧
      IsObjectTransport hlift hfac hc hW S.pushTransport ∧
      IsObjectTransport hlift hfac hc hW S.rightTransport ∧
      ∃ φ : operationPrestack ω a hW ((SubOperation.toOperation σ).obj x) ⟶
          Prestack.fibreProduct (targetMap hW S.pushTransport) (targetMap hW S.rightTransport),
        φ ≫ Prestack.fibreProduct.fst _ _ = targetMap hW S.leftTransport ∧
        φ ≫ Prestack.fibreProduct.snd _ _ = targetMap hW T ∧
        Prestack.Hom.points φ ▷ Δ[1] ≫ InfinityCat.pathFibreProduct.homotopy
          (targetMap hW S.pushTransport).hom (targetMap hW S.rightTransport).hom = S.cylinder ∧
        Prestack.IsPointwiseEquivalence φ := by
  obtain ⟨T₁, h₁⟩ := exists_isObjectTransport hlift hfac hc hW toLeft
  obtain ⟨T₂, h₂⟩ := exists_isObjectTransport hlift hfac hc hW push
  obtain ⟨T₃, h₃⟩ := exists_isObjectTransport hlift hfac hc hW toRight
  obtain ⟨V, hV⟩ := PartTransport.exists_isComposite hW T₁ T₂
  obtain ⟨V', hV'⟩ := PartTransport.exists_isComposite hW T T₃
  obtain ⟨r, hr⟩ := PartTransport.exists_cylinder hW (castTransport comm V) V'
  let S : PartSquare T :=
    ⟨x', y', toLeft, push, toRight, T₁, T₂, T₃, V, hV, V', hV', comm, r, hr⟩
  refine ⟨S, rfl, rfl, h₁, h₂, h₃, ?_⟩
  obtain ⟨r₀, r₁, hrb, H, -, -, H₀, H₁, P₀, P₁⟩ := hr
  have r₀' : ι₀ ≫ r = Prestack.Hom.points (targetMap hW T₁ ≫ targetMap hW T₂) :=
    r₀.trans ((castTransport_target _ _).trans hV.1)
  have r₁' : ι₁ ≫ r = Prestack.Hom.points (targetMap hW T ≫ targetMap hW T₃) :=
    r₁.trans hV'.1
  rw [h₁.1, h₂.1] at r₀'
  rw [hT.1, h₃.1] at r₁'
  obtain ⟨φ, hφ₁, hφ₂, hφ₃, hφ⟩ := exists_fibreProduct_of_cylinder hlift hfac hc hW
    (((SubOperation.toOperation σ).map_comp toLeft push).symm.trans
      ((congrArg (SubOperation.toOperation σ).map comm).trans
        ((SubOperation.toOperation σ).map_comp f toRight))) hP r₀' r₁' hrb H H₀ H₁
    (fun z o ho => by
      rw [P₀, castTransport_path]
      exact isComposite_vertical hlift hfac hc hW h₁ h₂ hV z o ho)
    (fun z o ho => by
      rw [P₁]
      exact isComposite_vertical hlift hfac hc hW hT h₃ hV' z o ho)
  change ∃ φ : _ ⟶ Prestack.fibreProduct (targetMap hW T₂) (targetMap hW T₃),
    φ ≫ Prestack.fibreProduct.fst _ _ = targetMap hW T₁ ∧ _
  rw [h₁.1, h₂.1, h₃.1, hT.1]
  exact ⟨φ, hφ₁, hφ₂, hφ₃, hφ⟩

end LanglandsTheory.Hecke

end
