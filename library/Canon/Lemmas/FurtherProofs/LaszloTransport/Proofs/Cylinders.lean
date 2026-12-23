/-
The operators of diffeomorphisms in the Reshetikhin–Turaev theories do not depend on the theory,
nor on the Lagrangian subspace, up to scalars.
-/
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Projective
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.RootComparison

/-!
# The projective operators of diffeomorphisms

On a surface without marked points the maps of the mapping cylinders of a diffeomorphism are, up to
scalars, the same for all Lagrangian subspaces and for all field theories of one modular category,
for both square roots of its dimension.

## Main results

* `LaszloTransport.exists_surfaceEquiv`: other Lagrangian subspaces.
* `LaszloTransport.nonempty_theory`: theories exist.
* `LaszloTransport.exists_theoryEquiv`: other theories.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.MappingCylinder DGGPR MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace LaszloTransport

section Surface

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- A diffeomorphism between surfaces without marked points gives an isomorphism of their spaces
which intertwines the cylinders of corresponding diffeomorphisms up to scalars, whatever the
Lagrangian subspaces. -/
theorem exists_surfaceEquiv (hZ : IsGraphFunctor obj map μ ε) {S T : DecoratedSurface C}
    (hS : S.marks = ∅) (hT : T.marks = ∅)
    (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hg : S.surface.orientation.Preserves T.surface.orientation g) :
    ∃ Φ : obj S ≃ₗ[k] obj T, ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (f' : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
      (M : DecoratedCobordism S S) (M' : DecoratedCobordism T T),
      S.surface.orientation.Preserves S.surface.orientation f →
      T.surface.orientation.Preserves T.surface.orientation f' → (∀ x, f' (g x) = g (f x)) →
      M.IsMappingCylinder f → M'.IsMappingCylinder f' →
        ∃ a : k, a ≠ 0 ∧ ∀ v, Φ ((map M).hom v) = a • (map M').hom (Φ v) := by
  have hm : ∀ {A B : DecoratedSurface C}, A.marks = ∅ → B.marks = ∅ →
      ∀ h : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.carrier,
        MarkedPoint.map h '' A.marks = B.marks := fun hA hB h => by rw [hA, hB, Set.image_empty]
  obtain ⟨G, hG⟩ := exists_cylinder g hg (hm hS hT g)
  have := isIso_map hZ hg (hm hS hT g) hG
  refine ⟨(asIso (map G)).toLinearEquiv, fun f f' M M' hf hf' hfg hM hM' => ?_⟩
  have e : g.trans f' = f.trans g := Diffeomorph.ext hfg
  obtain ⟨Y, hY⟩ := exists_cylinder (f.trans g) (hf.diffeomorph_trans hg) (hm hS hT _)
  obtain ⟨a, ha⟩ := exists_smul_eq_comp hZ hf hg (hm hS hS f) (hm hS hT g) hM hG hY
  obtain ⟨b, hb⟩ := exists_smul_eq_comp hZ hg hf' (hm hS hT g) (hm hT hT f') hG hM' (e ▸ hY)
  refine ⟨a * b⁻¹, (a * b⁻¹).ne_zero, fun v => ?_⟩
  have h1 : (map G).hom ((map M).hom v) = (a : k) • (map Y).hom v := congrArg (fun φ => φ.hom v) ha
  have h2 : (map M').hom ((map G).hom v) = (b : k) • (map Y).hom v :=
    congrArg (fun φ => φ.hom v) hb
  change (map G).hom ((map M).hom v) = _ • (map M').hom ((map G).hom v)
  rw [h1, h2, smul_smul, Units.inv_mul_cancel_right]

end Surface

section Theory

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D D' : k}

/-- A modular category has a theory for every square root of its dimension. -/
theorem nonempty_theory (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    Nonempty (RTTheory k θ D) := by
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  obtain ⟨obj, map, μ, u, h, -⟩ := RT.exists_isGraphTQFT hθ hD
  exact ⟨⟨obj, map, μ, u, h⟩⟩

/-- **Any two theories of a modular category** have isomorphic spaces on a connected surface, and
the isomorphism intertwines the operators up to scalars. -/
theorem exists_theoryEquiv (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (hD' : D' ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (Z' : RTTheory k θ D')
    (S : DecoratedSurface C) [PreconnectedSpace S.surface.carrier] :
    ∃ Φ : Z.obj S ≃ₗ[k] Z'.obj S, ∀ M : DecoratedCobordism S S, ∃ ε : k, ε ≠ 0 ∧
      ∀ v, Φ ((Z.map M).hom v) = ε • (Z'.map M).hom (Φ v) := by
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hD'.trans hD.symm) with rfl | rfl
  · obtain ⟨Φ, hΦ, -, -⟩ := RT.exists_monoidalIso hθ hD Z Z'
    exact ⟨(Φ S).toLinearEquiv, fun M => ⟨1, one_ne_zero, fun v =>
      (congrArg (fun φ => φ.hom v) (hΦ M)).trans (one_smul k _).symm⟩⟩
  · exact exists_rootEquiv_map hθ hD Z Z' S

end Theory

end LaszloTransport

end
