import Canon.Lemmas.LanglandsTheory.Hecke.CurveFibres
import Canon.Lemmas.LanglandsTheory.Hecke.FirstColour
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TransportCalculus

/-!
# Pushes of the module from single modifications

The push of an operation with the module as output merges all inputs.  It is the composite of the
maps that split off the first Hecke colour that acts, one at a time, and of a push without acting
Hecke colours, and all of these are node extensions.  So transports of chains on the curve along
pushes are universally left adjointable when those along node extensions are.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_curvePush`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- **Transports of chains on the curve along pushes of the module are universally left
adjointable** when those along node extensions are. -/
theorem isUniversallyLeftAdjointable_curvePush
    (hStep : ∀ {ρ ρ' : ModuleOperation.{u + 1}} (o : ρ ⟶ ρ'), IsNodeExtension o →
      ∀ N : GlobalNode ρ', IsLeastOverStart o N → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (curveTransport X G o)))
    {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
    (f : (⟨a, b, h⟩ : ModuleOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b⟩) (h₁ : f.pre = h)
    (h₂ : f.post = 𝟙 b) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (curveTransport X G f)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hid : ModuleOperation.actingInputs (⟨b, b, 𝟙 b⟩ : ModuleOperation.{u + 1}) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hx => Bool.false_ne_true hx.1
  induction n : (ModuleOperation.actingInputs (⟨a, b, h⟩ : ModuleOperation.{u + 1})).ncard
    using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    rcases (ModuleOperation.actingInputs
      (⟨a, b, h⟩ : ModuleOperation.{u + 1})).eq_empty_or_nonempty with he | hne
    · refine hStep f (isNodeExtension_of_no_acting f he hid ?_) _
        (isLeastOverStart_of_no_acting f he hid)
      rw [show ModuleOperation.labelMap f = id by
        rw [ModuleOperation.labelMap, h₂]; rfl]
      exact Function.bijective_id
    · obtain ⟨c, hc, hmin⟩ := exists_first_acting hne
      let rest : later c hc ⟶ (⟨b, b, 𝟙 b⟩ : ModuleOperation.{u + 1}) :=
        ⟨laterHom c hc, 𝟙 b, (congrArg (laterHom c hc ≫ ·) (Category.comp_id _)).trans
          (Category.comp_id _), HeckeActionOperad.positionsMap_id b _⟩
      have e : f = toLater c hc hmin ≫ rest :=
        Operation.Hom.ext (h₁.trans (eraseFirst_laterHom c hc hmin).symm)
          (h₂.trans (Category.id_comp _).symm)
      rw [e]
      exact isUniversallyLeftAdjointable_transport_comp (curveBase X G) curveBase_exists_lift
        curveBase_existsUnique_factor _ _
        (hStep _ (isNodeExtension_toLater c hc hmin) _ (isLeastOverStart_firstNode c hc hmin))
        (ih _ (n ▸ Set.ncard_lt_ncard (actingInputs_later_ssubset c hc)) _ rest rfl rfl rfl)

end LanglandsTheory.Hecke

end
