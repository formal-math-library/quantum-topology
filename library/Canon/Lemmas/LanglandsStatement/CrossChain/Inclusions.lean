import Canon.Lemmas.LanglandsSpectral.HK.DiscToDomain
import Canon.Lemmas.LanglandsStatement.CrossChain.Colours

/-!
# The discs of nodes in a smooth projective curve

For a smooth projective curve the discs of the nodes of a colour that acts map to the parts of the
curve of their nodes there by the inclusions of the discs, compatibly with restriction.

## Main results

* `LanglandsStatement.CrossChainSanity.exists_discInclusions`
-/

noncomputable section

namespace LanglandsStatement.CrossChainSanity

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands InfinityCat


variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}

/-- The discs of the nodes of a colour that acts are included in the curve. -/
theorem exists_discInclusions {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}}
    (f : CrossMap ρ τ) (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    (y : FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ) →
      (testScheme R ⟶ X))
    (hy : IsClusterDisjoint X (FactorisationOperation.colour
      (ColourOperation.toFactorisation.obj τ)) y)
    (hxy : ∀ i, y i = x (f.labelMap i)) :
    ∃ b : ∀ m : ChainNode (ColourOperation.toFactorisation.obj τ),
        testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc y)) ⟶ (f.lift m).domain x,
      (∀ m : ChainNode (ColourOperation.toFactorisation.obj τ),
        IsDiscToCurve (m.disc y) (𝟙 R) (b m ≫ nodeInclusion x (f.lift m))) ∧
      ∀ {m m' : ChainNode (ColourOperation.toFactorisation.obj τ)} (le : m ≤ m')
        (hn : m'.support.Nonempty), functionsTestHom X (ChainNode.discHom hy le) ≫ b m =
          b m' ≫ GlobalNode.restrictDomain x (f.lift_mono le hn) := by
  have hb : ∀ m : ChainNode (ColourOperation.toFactorisation.obj τ), ∃ b :
      testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc y)) ⟶ (f.lift m).domain x,
        IsDiscToCurve (m.disc y) (𝟙 R) (b ≫ nodeInclusion x (f.lift m)) := fun m =>
    LanglandsSpectral.exists_discToDomain x (f.lift m) (m.disc y) (𝟙 R) fun p hp => by
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
      rw [PuncturedDiscData.testHom_id, Category.id_comp, ← hxy]
      exact (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩
  choose b hb using hb
  refine ⟨b, hb, fun {m m'} le hn => graphsComplement.hom_ext ?_⟩
  have h₁ := (hb m).functionsTestHom_comp (ChainNode.discHom hy le)
  obtain ⟨i, hi, e⟩ := LanglandsSpectral.exists_eq_toDisc_comp h₁
  obtain ⟨j, hj, e'⟩ := LanglandsSpectral.exists_eq_toDisc_comp (hb m')
  obtain rfl : i = j := hi.unique hj
  rw [Category.assoc, Category.assoc]
  refine Eq.trans (e.trans ?_) (congrArg (b m' ≫ ·)
    (restrictDomain_inclusion x (f.lift_mono le hn)).symm)
  exact e'.symm

end LanglandsStatement.CrossChainSanity

end
