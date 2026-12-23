import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.Dualisable
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.FamilySheaves.Setup
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgeFinal
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.TensorColimitsDetect

/-!
# Families that behave as the modules over algebras

The hypotheses under which pushforward of sheaves of a family along affine maps is computed
pointwise and commutes with base change: every member is a compactly generated stable symmetric
monoidal infinity-category with dualisable compact objects and a tensor product preserving small
colimits, transports have conservative right adjoints that preserve small colimits, and over
pushout squares of the parameters transport commutes with these right adjoints (Ben-Zvi, Francis
and Nadler, proof of Proposition 3.10, for the modules over derived rings).

## Main definitions and results

* `InfinityCat.FamilySheaves.IsModuleFamily p`: the hypotheses.
* `InfinityCat.FamilySheaves.IsModuleFamily.exists_transport`: transports preserve colimits and
  zero objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

noncomputable section

namespace InfinityCat.FamilySheaves

open MarkedPair SymmetricMonoidalInfinityCategory

variable {M S : SSet.{u + 1}}

/-- A family of symmetric monoidal infinity-categories over `S` behaves as the modules over
algebras: its members are compactly generated and stable, their compact objects dualisable and
their tensor products colimit preserving, transports have conservative colimit preserving right
adjoints, Cartesian lifts exist, and base change holds over pushout squares. -/
structure IsModuleFamily (p : M ⟶ S ⊗ NFin.{u + 1}) : Prop where
  /-- A coCartesian family of symmetric monoidal infinity-categories. -/
  family : IsCoCartesianFamily p
  /-- The members are compactly generated. -/
  compactlyGenerated : ∀ s : S _⦋0⦌,
    InfinityCat.IsCompactlyGenerated.{u} (underlying (familyFibreProj p s) : SSet.{u + 1})
  /-- Their compact objects are dualisable. -/
  dualisable : ∀ (s : S _⦋0⦌) (x : (underlying (familyFibreProj p s) : SSet.{u + 1}) _⦋0⦌),
    SSet.IsCardinalCompact (ℵ₀ : Cardinal.{u}) x → IsDualisable (familyFibreProj p s) x
  /-- The members are stable. -/
  stable : ∀ s : S _⦋0⦌, IsStableCategory (underlying (familyFibreProj p s) : SSet.{u + 1})
  /-- Their tensor products preserve small colimits in each variable. -/
  tensor : ∀ (s : S _⦋0⦌) (K : SSet.{u + 1}), (∀ n, Small.{u} (K.obj n)) →
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (familyFibreProj p s)
  /-- Transports have colimit preserving conservative right adjoints. -/
  adjunction : ∀ {s t : S _⦋0⦌} (f : Edge s t)
    (hs : Quasicategory (InfinityCat.fibre (oneProj p) s : SSet.{u + 1}))
    (ht : Quasicategory (InfinityCat.fibre (oneProj p) t : SSet.{u + 1})),
    ∃ (F : (⟨_, hs⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, ht⟩) (G : (⟨_, ht⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hs⟩),
      IsAssociatedFunctor (oneProj p) f F.hom ∧ Nonempty (InfinityCat.Adjunction F G) ∧
        (∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → PreservesColimitsOfShape L G.hom) ∧
        IsConservative G.hom
  /-- Cartesian lifts of members over `{*, 1}` exist. -/
  cartesian : ∀ (e : S _⦋1⦌)
    (x : (InfinityCat.fibre (p ≫ snd S NFin.{u + 1}) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌),
    (oneProj p).app _ x = S.δ 0 e →
      ∃ g : (InfinityCat.fibre (p ≫ snd S NFin.{u + 1}) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌,
        (oneProj p).app _ g = e ∧
        (InfinityCat.fibre (p ≫ snd S NFin.{u + 1}) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 0 g = x ∧
        SSet.IsCartesianEdge (oneProj p) g
  /-- Squares over pushout squares with coCartesian sides keep Cartesian edges. -/
  baseChange : ∀ zz : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (InfinityCat.fibre (p ≫ snd S NFin.{u + 1}) (NFin.pt.{u + 1} 1) : SSet.{u + 1}),
    IsPushoutSquare ((unitSquareTriangle 0 1).map (zz ≫ oneProj p))
      ((unitSquareTriangle 1 0).map (zz ≫ oneProj p)) →
    (∀ t : Fin 2, IsCoCartesianEdge (oneProj p) (SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ zz))) →
    SSet.IsCartesianEdge (oneProj p) (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ zz)) →
    SSet.IsCartesianEdge (oneProj p) (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz))

variable (p : M ⟶ S ⊗ NFin.{u + 1}) in
/-- The fibres of the members over `{*, 1}` are the underlying members. -/
abbrev oneFibreIso (s : S _⦋0⦌) :
    (InfinityCat.fibre (oneProj p) s : SSet.{u + 1}) ≅
      (underlying (familyFibreProj p s) : SSet.{u + 1}) :=
  fibreFibreIso (p ≫ fst S NFin.{u + 1}) (p ≫ snd S NFin.{u + 1}) s (NFin.pt.{u + 1} 1)

namespace IsModuleFamily

variable {p : M ⟶ S ⊗ NFin.{u + 1}} (hp : IsModuleFamily p)

include hp

/-- The fibres are quasicategories. -/
theorem quasicategory_fibre (s : S _⦋0⦌) :
    Quasicategory (InfinityCat.fibre (oneProj p) s : SSet.{u + 1}) :=
  @quasicategory_of_iso _ _ (oneFibreIso p s).symm (hp.compactlyGenerated s).1

/-- The fibres are presentable. -/
theorem isPresentable_fibre (s : S _⦋0⦌) :
    @IsPresentable.{u} (InfinityCat.fibre (oneProj p) s : SSet.{u + 1})
      (hp.quasicategory_fibre s) := by
  have := (hp.compactlyGenerated s).1
  have := hp.quasicategory_fibre s
  exact (isEquivalence_of_isIso_map (oneFibreIso p s).hom).isPresentable_iff.2
    (hp.compactlyGenerated s).isPresentable

/-- The fibres are stable. -/
theorem isStableCategory_fibre (s : S _⦋0⦌) :
    IsStableCategory (InfinityCat.fibre (oneProj p) s : SSet.{u + 1}) :=
  isStableCategory_of_iso (oneFibreIso p s).symm (hp.stable s)

/-- The fibres have small colimits. -/
theorem hasColimitsOfShape_fibre (s : S _⦋0⦌) {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) :
    HasColimitsOfShape L (InfinityCat.fibre (oneProj p) s : SSet.{u + 1}) :=
  have := hp.quasicategory_fibre s
  (hp.isPresentable_fibre s).hasColimitsOfShape hL

/-- **Transports preserve small colimits and zero objects.** -/
theorem exists_transport {s t : S _⦋0⦌} (f : Edge s t) :
    ∃ F : (InfinityCat.fibre (oneProj p) s : SSet.{u + 1}) ⟶ InfinityCat.fibre (oneProj p) t,
      IsAssociatedFunctor (oneProj p) f F ∧
        (∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → PreservesColimitsOfShape L F) ∧
        ∀ v, IsZeroVertex (InfinityCat.fibre (oneProj p) s : SSet.{u + 1}) v →
          IsZeroVertex (InfinityCat.fibre (oneProj p) t : SSet.{u + 1}) (F.app _ v) := by
  have hs := hp.quasicategory_fibre s
  have ht := hp.quasicategory_fibre t
  obtain ⟨F, G, hF, ⟨adj⟩, -, -⟩ := hp.adjunction f hs ht
  have hcol : ∀ L : SSet.{u + 1}, PreservesColimitsOfShape L F.hom := fun L h x hh =>
    adj.isColimitCocone_comp hh
  refine ⟨F.hom, hF, fun L _ => hcol L, fun v hv => ?_⟩
  let E : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
  have : IsEmpty (E.obj (op ⦋0⦌)) := ⟨fun z => z.2.elim⟩
  have : IsEmpty ((E ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (E _⦋0⦌ × (Δ[1] : SSet.{u + 1}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := E ⊗ Δ[1])
    (InfinityCat.fibre (oneProj p) s : SSet.{u + 1})
  exact isZeroVertex_of_isStronglyInitial (hp.isStableCategory_fibre t).exists_zero
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty (h ≫ F.hom) _).1 (hcol E h v
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty h v).2
        (isStronglyInitial_of_isHomInitial hv.1))))

/-- Some transport preserves colimits of a small shape. -/
theorem exists_transport_colimits {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n))
    {s t : S _⦋0⦌} (f : Edge s t) :
    ∃ F, IsAssociatedFunctor (oneProj p) f F ∧ PreservesColimitsOfShape L F :=
  let ⟨F, hF, hc, _⟩ := hp.exists_transport f
  ⟨F, hF, hc L hL⟩

end IsModuleFamily

end InfinityCat.FamilySheaves

end
