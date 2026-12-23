import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.TotalGroups
import Canon.Lemmas.FloerAnalysis.SURG.HatTriangle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.TotalHat

/-!
# The surgery exact triangle of the total groups

The triangle of the hat homologies of diagrams gives that of the total hat groups, and one exact
triangle of some total plus groups gives one of any: the groups exist and are unique up to
isomorphism by invariance along moves.  So the surgery exact triangle of the total groups follows
from invariance along single moves, the square of the differential of `+`, and the two triangles.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels.exists_exact_triangle_transport`:
  triangles along isomorphisms.
* `FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels.exists_hat_triangle`: the hat half.
* `FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels.surgery_exact_triangle_of_parts`: both
  halves. -/

open Set HeegaardFloer

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels

/-- An exact triangle carried along linear equivalences, over any ring. -/
theorem exists_exact_triangle_transport {R : Type*} [CommRing R] {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
    (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C') {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    {h : C →ₗ[R] A} (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hhf : Function.Exact h f) :
    ∃ (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C') (h' : C' →ₗ[R] A'),
      Function.Exact f' g' ∧ Function.Exact g' h' ∧ Function.Exact h' f' := by
  refine ⟨eB.toLinearMap ∘ₗ f ∘ₗ eA.symm.toLinearMap, eC.toLinearMap ∘ₗ g ∘ₗ eB.symm.toLinearMap,
    eA.toLinearMap ∘ₗ h ∘ₗ eC.symm.toLinearMap, ?_, ?_, ?_⟩
  · exact Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := eA) (e₂ := eB) (e₃ := eC)
      (by ext x; simp) (by ext x; simp) hfg
  · exact Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := eB) (e₂ := eC) (e₃ := eA)
      (by ext x; simp) (by ext x; simp) hgh
  · exact Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := eC) (e₂ := eA) (e₃ := eB)
      (by ext x; simp) (by ext x; simp) hhf

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀] [ConnectedSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [ConnectedSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}

/-- **The exact triangle of the total hat groups**, from that of the diagrams. -/
theorem exists_hat_triangle (I : BP.MoveInputs) (hhat : Surgery.HasHatTriangle oY o₀ o₁)
    {A B C : ModuleCat.{0} (ZMod 2)} (hA : IsTotalHatHomology oY A) (hB : IsTotalHatHomology o₀ B)
    (hC : IsTotalHatHomology o₁ C) :
    ∃ (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (h : C →ₗ[ZMod 2] A),
      Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f := by
  obtain ⟨V, hV, -, hVu⟩ := exists_isTotalHatHomology I oY
  obtain ⟨V₀, hV₀, -, hV₀u⟩ := exists_isTotalHatHomology I o₀
  obtain ⟨V₁, hV₁, -, hV₁u⟩ := exists_isTotalHatHomology I o₁
  obtain ⟨D, hk, hDA, hD, ⟨a⟩⟩ := Diag.exists_isDiagramOf_isAdmissible oY
  obtain ⟨D₀, hk₀, hDA₀, hD₀, ⟨a₀⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o₀
  obtain ⟨D₁, hk₁, hDA₁, hD₁, ⟨a₁⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o₁
  obtain ⟨J, hJ, ⟨e⟩⟩ := INV.exists_and a.toNearlySymmetricData
    (hhat D D₀ D₁ hk hk₀ hk₁ hDA hDA₀ hDA₁ hD hD₀ hD₁ a a₀ a₁) (hV _ D rfl hk hD hDA a)
  obtain ⟨J₀, hJ₀, ⟨e₀⟩⟩ := INV.exists_and a₀.toNearlySymmetricData hJ
    (hV₀ _ D₀ rfl hk₀ hD₀ hDA₀ a₀)
  obtain ⟨J₁, ⟨f, g, h, h₁, h₂, h₃⟩, ⟨e₁⟩⟩ := INV.exists_and a₁.toNearlySymmetricData hJ₀
    (hV₁ _ D₁ rfl hk₁ hD₁ hDA₁ a₁)
  obtain ⟨u⟩ := hVu A hA
  obtain ⟨u₀⟩ := hV₀u B hB
  obtain ⟨u₁⟩ := hV₁u C hC
  exact exists_exact_triangle_transport (e.trans u.symm) (e₀.trans u₀.symm) (e₁.trans u₁.symm)
    h₁ h₂ h₃

/-- **The surgery exact triangle of the total groups, from its parts**: the triangle of the hat
homologies of diagrams and one exact triangle of some total plus groups. -/
theorem surgery_exact_triangle_of_parts (I : BP.MoveInputs) (I' : PlusMoveInputs)
    (hsq : HasPlusSquareZero) (hhat : Surgery.HasHatTriangle oY o₀ o₁)
    (hplus : ∃ (A B C : ModuleCat.{0} (ZMod 2)[X]), IsTotalPlusHomology oY A ∧
      IsTotalPlusHomology o₀ B ∧ IsTotalPlusHomology o₁ C ∧
      ∃ (f : A →ₗ[(ZMod 2)[X]] B) (g : B →ₗ[(ZMod 2)[X]] C) (h : C →ₗ[(ZMod 2)[X]] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f) :
    ((∃ A : ModuleCat.{0} (ZMod 2), IsTotalHatHomology oY A) ∧
      (∃ B : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o₀ B) ∧
      ∃ C : ModuleCat.{0} (ZMod 2), IsTotalHatHomology o₁ C) ∧
    ((∃ A : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology oY A) ∧
      (∃ B : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o₀ B) ∧
      ∃ C : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o₁ C) ∧
    (∀ A B C : ModuleCat.{0} (ZMod 2), IsTotalHatHomology oY A → IsTotalHatHomology o₀ B →
      IsTotalHatHomology o₁ C →
      ∃ (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (h : C →ₗ[ZMod 2] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f) ∧
    ∀ A B C : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology oY A → IsTotalPlusHomology o₀ B →
      IsTotalPlusHomology o₁ C →
      ∃ (f : A →ₗ[(ZMod 2)[X]] B) (g : B →ₗ[(ZMod 2)[X]] C) (h : C →ₗ[(ZMod 2)[X]] A),
        Function.Exact f g ∧ Function.Exact g h ∧ Function.Exact h f := by
  obtain ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁, f, g, h, h₁, h₂, h₃⟩ := hplus
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨_, hA₁⟩, ⟨_, hB₁⟩, ⟨_, hC₁⟩⟩,
    fun A B C hA hB hC => exists_hat_triangle I hhat hA hB hC, fun A B C hA hB hC => ?_⟩
  · obtain ⟨V, -, hV, -⟩ := exists_isTotalHatHomology I oY
    exact ⟨V, hV⟩
  · obtain ⟨V, -, hV, -⟩ := exists_isTotalHatHomology I o₀
    exact ⟨V, hV⟩
  · obtain ⟨V, -, hV, -⟩ := exists_isTotalHatHomology I o₁
    exact ⟨V, hV⟩
  · obtain ⟨u⟩ := nonempty_linearEquiv_totalPlus I' hsq
      (moves_connect_pointed_diagrams_proved oY).2.2 hA₁ hA
    obtain ⟨u₀⟩ := nonempty_linearEquiv_totalPlus I' hsq
      (moves_connect_pointed_diagrams_proved o₀).2.2 hB₁ hB
    obtain ⟨u₁⟩ := nonempty_linearEquiv_totalPlus I' hsq
      (moves_connect_pointed_diagrams_proved o₁).2.2 hC₁ hC
    exact exists_exact_triangle_transport u u₀ u₁ h₁ h₂ h₃

end FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels
