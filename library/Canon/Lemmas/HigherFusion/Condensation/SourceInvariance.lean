import Canon.Lemmas.HigherFusion.Condensation.SourceExtension

/-!
# Homotopy invariance of coherent transformations in their source

Into a diagram of Kan complexes, restriction of homotopy coherent natural transformations along a
levelwise weak homotopy equivalence of sources is a weak homotopy equivalence, and a trivial Kan
fibration when the map is moreover a levelwise monomorphism. A general map is reduced to
monomorphisms by its graph in the product with the cone hull of its source, which is natural and
contractible.

## Main results

* `HigherFusion.coherentNat.rlp_monomorphisms_precomp`
* `HigherFusion.coherentNat.isWeakEquivalence_precomp`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat Limits

universe u

namespace HigherFusion

/-- The map of cone hulls induced by a map of simplicial sets. -/
def coneHullMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    CobordismLow.coneHull X ⟶ CobordismLow.coneHull Y where
  app n := ↾fun g i => (g i).map (f.app n)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun g => funext fun i => ?_
    change ((g (θ.unop.toOrderHom i)).map (X.map θ)).map (f.app m) =
      ((g (θ.unop.toOrderHom i)).map (f.app n)).map (Y.map θ)
    cases g (θ.unop.toOrderHom i) with
    | none => rfl
    | some x => exact congrArg some (NatTrans.naturality_apply f θ x)

/-- The cone hull as a functor of simplicial sets. -/
def coneHullFunctor : SSet.{u} ⥤ SSet.{u} where
  obj := CobordismLow.coneHull
  map := coneHullMap
  map_id X := by
    ext n g
    funext i
    change (g i).map ((𝟙 X : X ⟶ X).app n) = g i
    cases g i <;> rfl
  map_comp f g := by
    ext n h
    funext i
    change (h i).map ((f ≫ g).app n) = ((h i).map (f.app n)).map (g.app n)
    cases h i <;> rfl

/-- The inclusion of a simplicial set in its cone hull, natural in the simplicial set. -/
def coneHullUnit : 𝟭 SSet.{u} ⟶ coneHullFunctor where
  app := CobordismLow.coneHull.incl
  naturality X Y f := by
    ext n x
    rfl

/-- The cone point, natural in the simplicial set. -/
theorem const_point_comp_coneHullMap {K X Y : SSet.{u}} (f : X ⟶ Y) :
    (SSet.const (CobordismLow.coneHull.point X) : K ⟶ _) ≫ coneHullMap f =
      SSet.const (CobordismLow.coneHull.point Y) := by
  rw [SSet.const_comp]
  rfl

namespace coherentNat

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}}

open HigherCat.coherentNat in
/-- Restriction of coherent transformations along a levelwise monomorphism that is a levelwise
weak homotopy equivalence, into a diagram of Kan complexes, lifts against monomorphisms. -/
theorem rlp_monomorphisms_precomp (α : F' ⟶ F) [∀ d, Mono (α.app d)]
    (hα : ∀ d, IsWeakEquivalence (α.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp α G) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨χ, hχ, hφ, hψ⟩ := CoherentFamily.exists_extension_of_isWeakEquivalence
    (L := ∂Δ[n]) hα hG ((universal_isCoherent F' G).comap g)
    ((universal_isCoherent F G).comap f) (by
      rw [CoherentFamily.precomp_comap, universal_precomp, ← CoherentFamily.comap_comp,
        ← CoherentFamily.comap_comp, sq.w])
  let x : (coherentNat F G).obj (op ⦋n⦌) := ⟨χ, hχ⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm x, hom_ext_universal ?_, hom_ext_universal ?_⟩⟩⟩
  · exact (CoherentFamily.comap_comp _ _ _).trans
      ((congrArg (CoherentFamily.comap (∂Δ[n]).ι) (comap_universal_eq x)).trans hψ)
  · refine (CoherentFamily.comap_comp _ _ _).trans ?_
    rw [← universal_precomp, ← CoherentFamily.precomp_comap, comap_universal_eq]
    exact hφ

/-- **Invariance in the source**: restriction of coherent transformations along a levelwise weak
homotopy equivalence of sources, into a diagram of Kan complexes, is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_precomp (α : F' ⟶ F) (hα : ∀ d, IsWeakEquivalence (α.app d))
    (hG : ∀ d, SSet.KanComplex (G.obj d)) : IsWeakEquivalence (coherentNat.precomp α G) := by
  let C : D ⥤ SSet.{u} := F' ⋙ coneHullFunctor
  let M : D ⥤ SSet.{u} := F ⊗ C
  let i : F' ⟶ M :=
    CartesianMonoidalCategory.lift α
      ((Functor.rightUnitor F').inv ≫ Functor.whiskerLeft F' coneHullUnit)
  let p : M ⟶ F := fst _ _
  let s : F ⟶ M :=
    CartesianMonoidalCategory.lift (𝟙 F)
      { app := fun d => SSet.const (CobordismLow.coneHull.point (F'.obj d))
        naturality := fun d d' h =>
          (SSet.comp_const _ _).trans (const_point_comp_coneHullMap (F'.map h)).symm }
  have hp : ∀ d, IsWeakEquivalence (p.app d) := fun d =>
    CobordismLow.coneHull.isWeakEquivalence_fst (F.obj d) (F'.obj d)
  have hsp : s ≫ p = 𝟙 F := lift_fst _ _
  have hip : i ≫ p = α := lift_fst _ _
  have hsd : ∀ d, s.app d ≫ p.app d = 𝟙 _ := fun d => congrArg (fun t : F ⟶ F => t.app d) hsp
  have hs : ∀ d, IsWeakEquivalence (s.app d) := fun d => (hp d).of_comp_right (by
    rw [hsd d]
    exact isWeakEquivalence_id _)
  have hi : ∀ d, IsWeakEquivalence (i.app d) := fun d => (hp d).of_comp_right (by
    rw [show i.app d ≫ p.app d = α.app d from congrArg (fun t : F' ⟶ F => t.app d) hip]
    exact hα d)
  have : ∀ d, Mono (s.app d) := fun d => mono_of_mono_fac (hsd d)
  have : ∀ d, Mono (i.app d) := fun d => by
    have := CobordismLow.coneHull.mono_incl (F'.obj d)
    have e : i.app d ≫ (snd F C).app d = CobordismLow.coneHull.incl (F'.obj d) := by
      ext n x
      rfl
    exact mono_of_mono_fac (h := CobordismLow.coneHull.incl (F'.obj d)) e
  have hpw : IsWeakEquivalence (coherentNat.precomp p G) := by
    refine (CobordismLow.isWeakEquivalence_of_rlp fun j _ => rlp_monomorphisms_precomp s hs hG j
      (MorphismProperty.monomorphisms.infer_property _)).of_comp_right ?_
    rw [← HigherCat.coherentNat.precomp_comp, hsp, HigherCat.coherentNat.precomp_id]
    exact isWeakEquivalence_id _
  rw [← hip, HigherCat.coherentNat.precomp_comp]
  exact hpw.comp (CobordismLow.isWeakEquivalence_of_rlp fun j _ =>
    rlp_monomorphisms_precomp i hi hG j (MorphismProperty.monomorphisms.infer_property _))

end coherentNat

end HigherFusion
