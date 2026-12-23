import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows

/-!
# The transition of the members between two levels

The members of a map of objects at two consecutive levels commute with the transition isomorphisms
of the objects.  So a functor between the windows of the levels `c` and `c + 1` whose lifts are
naturally the inclusion of windows takes the members of level `c`, naturally, to those of level
`c + 1`.

## Main results

* `LanglandsSatake.memberMap_succ`
* `LanglandsSatake.exists_member_transition`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {c : ℕ}

/-- **The members of a map commute with the transition isomorphisms.** -/
theorem memberMap_succ {A B : ρ.SatakeCategory P} (hA : satakeLevel ρ P A ≤ c - 0)
    (hB : satakeLevel ρ P B ≤ c - 0) (hA' : satakeLevel ρ P A ≤ c + 1 - 0)
    (hB' : satakeLevel ρ P B ≤ c + 1 - 0) (f : A ⟶ B) :
    (pushforwardDModule (ρ.ambientInclusion c k)).map (memberMap ρ P hA hB f) ≫
        (B.obj.iso c (start_le_of_satakeLevel_le hB)).hom =
      (A.obj.iso c (start_le_of_satakeLevel_le hA)).hom ≫ memberMap ρ P hA' hB' f := by
  have hsA := start_le_of_satakeLevel_le hA
  have hsB := start_le_of_satakeLevel_le hB
  obtain ⟨g, hg, hgc⟩ := StableSystemCat.exists_germ_extend (R := k) hsA hsB
    (memberMap ρ P hA hB f)
  have h0 : StableSystemCat.germ g = f.hom := by
    rw [StableSystemCat.germ_eq_extendHom hsA hsB hgc, hg]
    exact extendHom_memberMap ρ P hA hB f
  have h1 : g.1 (c + 1) = memberMap ρ P hA' hB' f :=
    (bijective_extendHom_member (start_le_of_satakeLevel_le hA')
      (start_le_of_satakeLevel_le hB')).1
      (((StableSystemCat.germ_eq_extendHom _ _ fun i hi =>
        hgc i ((Nat.le_succ c).trans hi)).symm.trans h0).trans
          (extendHom_memberMap ρ P hA' hB' f).symm)
  have h2 := hgc c le_rfl hsA hsB
  rw [hg, h1] at h2
  exact h2

/-- The objects of level `c` among those of level `c + 1`. -/
abbrev levelInclusion (c : ℕ) :
    ObjectProperty.FullSubcategory
        (fun A => satakeLevel ρ P A ≤ c - 0 : ObjectProperty (ρ.SatakeCategory P)) ⥤
      ObjectProperty.FullSubcategory
        (fun A => satakeLevel ρ P A ≤ c + 1 - 0 : ObjectProperty (ρ.SatakeCategory P)) :=
  ObjectProperty.ιOfLE fun _ hA => Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ c) 0)

variable
  (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
  (l : (windowModules ρ P 0 (c + 1)).ι ⋙ graphLift ρ 0 (c + 1) ≅
    (windowModules ρ P 0 (c + 1)).ι ⋙ modulePullback (graphLattice ρ 0 (c + 1)))
  (ε : T ⋙ moduleWindowLift ρ P 0 (c + 1) ≅ (windowModules ρ P 0 c).ι ⋙
    pushforwardDModule (ρ.ambientInclusion c k) ⋙ modulePullback (graphLattice ρ 0 (c + 1)))

/-- **The transition of the members**: a functor whose lifts are the inclusion of windows takes
the members to the members, with lifts the transition isomorphisms. -/
theorem exists_member_transition :
    ∃ s : memberFunctor ρ P c.zero_le ⋙ T ≅
        levelInclusion ρ P c ⋙ memberFunctor ρ P (c + 1).zero_le,
      ∀ A, (moduleWindowLift ρ P 0 (c + 1)).map (s.hom.app A) =
        ε.hom.app ((memberFunctor ρ P c.zero_le).obj A) ≫
          (modulePullback (graphLattice ρ 0 (c + 1))).map
            (A.obj.obj.iso c (start_le_of_satakeLevel_le A.property)).hom ≫
          l.inv.app ((memberFunctor ρ P (c + 1).zero_le).obj ((levelInclusion ρ P c).obj A)) := by
  let M := memberFunctor ρ P (a := 0) (b := c) c.zero_le
  let M' := memberFunctor ρ P (a := 0) (b := c + 1) (c + 1).zero_le
  let L := moduleWindowLift ρ P 0 (c + 1)
  have hb : ∀ Y Y' : (windowModules ρ P 0 (c + 1)).FullSubcategory,
      Function.Bijective fun f : Y ⟶ Y' => L.map f := fun Y Y' =>
    (bijective_graphLift_zero_map ρ (c + 1) Y.property.2.1.isZeroOn_compl
      Y'.property.2.1.isZeroOn_compl).comp
        (ObjectProperty.fullyFaithfulι _).homEquiv.bijective
  have : L.Faithful := ⟨fun {Y Y'} => (hb Y Y').1⟩
  have : L.Full := ⟨fun {Y Y'} => (hb Y Y').2⟩
  let t : (M ⋙ T) ⋙ L ≅ (levelInclusion ρ P c ⋙ M') ⋙ L :=
    NatIso.ofComponents (fun A => ε.app (M.obj A) ≪≫
      (modulePullback (graphLattice ρ 0 (c + 1))).mapIso
        (A.obj.obj.iso c (start_le_of_satakeLevel_le A.property)) ≪≫
      (l.app (M'.obj ((levelInclusion ρ P c).obj A))).symm) fun {A B} f => by
      have h1 := ε.hom.naturality (M.map f)
      have h2 := congrArg (modulePullback (graphLattice ρ 0 (c + 1))).map
        (memberMap_succ ρ P A.property B.property ((levelInclusion ρ P c).obj A).property
          ((levelInclusion ρ P c).obj B).property f.hom)
      have h3 := l.inv.naturality (M'.map ((levelInclusion ρ P c).map f))
      simp only [Functor.comp_map, Functor.map_comp] at h1 h2 h3 ⊢
      simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
      refine (reassoc_of% h1) _ |>.trans (congrArg (ε.hom.app (M.obj A) ≫ ·) ?_)
      refine (reassoc_of% h2) _ |>.trans (congrArg (_ ≫ ·) h3)
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful L).whiskeringRight _).preimageIso t,
    fun A => ((Functor.FullyFaithful.ofFullyFaithful L).map_preimage _)⟩

end LanglandsSatake

end
