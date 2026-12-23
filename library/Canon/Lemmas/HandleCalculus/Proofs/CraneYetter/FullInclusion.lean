/-
The Crane–Yetter invariant is the dichromatic invariant of a full inclusion in a modular category.
-/
import Canon.Lemmas.TensorCat.BraidedDrinfeldMorphism
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.QuantumInvariant.Dichromatic.Proofs.CraneYetter

/-!
# The Crane–Yetter invariant of a full inclusion

Bärenz and Barrett write `ĈY_C` for the generalised dichromatic invariant of a full pivotal
inclusion of a spherical fusion category `C` in a modular category. It depends only on `C` with the
ribbon structure that it inherits, and it is the Crane–Yetter invariant of `C`.

## Main results

* `HandleCalculus.isCraneYetterInvariant_iff_isInvariant`: the Crane–Yetter invariant of a ribbon
  fusion category is the dichromatic invariant of every full inclusion in a modular category.
* `HandleCalculus.exists_isCraneYetterInvariant_iff_isInvariant`: the same for a spherical fusion
  category, with the braiding and the twist that it inherits.
-/

universe w v v' u u'

namespace HandleCalculus

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] {D : Type u'}
  [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] {θD : 𝟭 D ≅ 𝟭 D}

/-- **The Crane–Yetter invariant is the generalised dichromatic invariant of a full inclusion.** For
every full ribbon functor `F` from a ribbon fusion category to a modular category, the Crane–Yetter
invariant of a closed connected oriented smooth 4-manifold `W` is `I_F(W)`. -/
theorem isCraneYetterInvariant_iff_isInvariant [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsPremodular k θ) (hD : IsModular k θD) (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    [F.Full] (hF : IsRibbonFunctor F θ θD) (W : Type) [TopologicalSpace W] [T2Space W]
    [SecondCountableTopology W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    [CompactSpace W] [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W) (z : k) :
    IsCraneYetterInvariant k θ W o z ↔
      letI : PivotalCategoryB C := twistPivotal θ hC.2.1
      Dichromatic.IsInvariant k θD F W o z := by
  obtain ⟨z₀, h, -, h', -⟩ := Dichromatic.isInvariant_id_iff_stateSum_proved θ hC W o
  exact (h z).trans (h' D θD hD F hF z).symm

/-- **The invariant `ĈY_C` of Bärenz and Barrett.** Let `F` be a full pivotal inclusion of a
spherical fusion category `C` in a modular category. With the braiding and the twist that `C`
inherits, it is a ribbon fusion category, and its Crane–Yetter invariant of a closed connected
oriented smooth 4-manifold `W` is the generalised dichromatic invariant `I_F(W)`. -/
theorem exists_isCraneYetterInvariant_iff_isInvariant [PivotalCategoryB C] [IsSphericalFusion k C]
    [P : PivotalCategoryB D] (hD : IsModular k θD) (hP : P = twistPivotal θD hD.1.2.1) (F : C ⥤ D)
    [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful] (hF : IsPivotalFunctor F) :
    ∃ (B : BraidedCategory C) (θ : 𝟭 C ≅ 𝟭 C), B = .ofFullyFaithful F ∧ IsPremodular k θ ∧
      (∀ X, F.map (θ.hom.app X) = θD.hom.app (F.obj X)) ∧
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
        [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W) (z : k),
        IsCraneYetterInvariant k θ W o z ↔ Dichromatic.IsInvariant k θD F W o z := by
  let B : BraidedCategory C := .ofFullyFaithful F
  let _ : F.Braided := {
    braided X Y := by
      simp +instances [B, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  let θ : 𝟭 C ≅ 𝟭 C := NatIso.ofComponents (fun X => F.preimageIso (θD.app (F.obj X)))
    fun f => F.map_injective (by simpa using θD.hom.naturality (F.map f))
  have hθ : PreservesTwist F θ θD := fun X => by simp [θ]
  have hR : IsRibbon θ := .of_preservesTwist F hθ hD.1.2
  have hC : IsPremodular k θ := ⟨inferInstance, hR⟩
  refine ⟨B, θ, rfl, hC, hθ, fun W _ _ _ _ _ _ _ o z => ?_⟩
  have key := isCraneYetterInvariant_iff_isInvariant hC hD F ⟨hR, hD.1.2, hθ⟩ W o z
  let Q : PivotalCategoryB C := inferInstance
  have h : Q.pivotalIso = (twistPivotal θ hR.1).pivotalIso := funext fun X => by
    have h₂ := isPivotalFunctor_twistPivotal F hR.1 hD.1.2.1 hθ
    rw [← hP] at h₂
    have h₃ := letI : PivotalCategoryB C := twistPivotal θ hR.1; isPivotalFunctor_iff.1 h₂ X
    exact Iso.ext (F.map_injective ((cancel_mono (mapDoubleDualIso F X).hom).1
      ((isPivotalFunctor_iff.1 hF X).trans h₃.symm)))
  have hQ : Q = twistPivotal θ hR.1 := by
    obtain ⟨i, _, _⟩ := Q
    obtain rfl := h
    rfl
  rwa [← hQ] at key

end HandleCalculus
