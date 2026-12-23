import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.InverseImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Isogenies

/-!
# The `ℓ`-adic systems on equivalent quotient stacks

The inverse images of Weil systems and of `ℓ`-adic systems under a smooth map of quotient stacks
commute with the restriction to open substacks. They are equivalences if the map is one.

## Main definitions

* `FurtherNotions.WebsterWilliamson.adicRestrictionIso`: the restriction to open substacks.
-/

open CategoryTheory Functor WebsterWilliamson Weil QuotientStack LisseEtale

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Systems

variable {C D : Type*} [Category* C] [Category* D] {P : C ⥤ C} {Q : D ⥤ D} (G : C ⥤ D)
  (α : G ⋙ Q ≅ P ⋙ G)

/-- A faithful functor is faithful on projective systems. -/
instance [G.Faithful] : (mapSystem G α).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun n ↦ G.map_injective congr(($h).hom.f.app n))))

/-- A fully faithful functor is full on projective systems. -/
instance [G.Full] [G.Faithful] : (mapSystem G α).Full where
  map_surjective {V W} f := by
    let g (n : ℕᵒᵖ) : G.obj (V.obj.a.obj n) ⟶ G.obj (W.obj.a.obj n) := f.hom.f.app n
    have hg {m n : ℕᵒᵖ} (i : m ⟶ n) : G.map (V.obj.a.map i) ≫ g n = g m ≫ G.map (W.obj.a.map i) :=
      f.hom.f.naturality i
    have hs (n : ℕᵒᵖ) : Q.map (g n) ≫ α.hom.app (W.obj.a.obj n) ≫ G.map (W.obj.str.app n) =
        (α.hom.app (V.obj.a.obj n) ≫ G.map (V.obj.str.app n)) ≫ g n :=
      congr(($(f.hom.h)).app n)
    refine ⟨ObjectProperty.homMk ⟨⟨fun n ↦ G.preimage (g n), fun m n i ↦ G.map_injective ?_⟩,
      NatTrans.ext (funext fun n ↦ G.map_injective ?_)⟩, ObjectProperty.hom_ext _
        (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun n ↦ G.map_preimage (g n))))⟩
    · rw [G.map_comp, G.map_comp, G.map_preimage, G.map_preimage, hg]
    · have h := α.hom.naturality (G.preimage (g n))
      rw [← cancel_epi (α.hom.app (V.obj.a.obj n))]
      dsimp at h ⊢
      rw [G.map_preimage] at h
      rw [G.map_comp, G.map_comp, G.map_preimage, ← reassoc_of% h, hs, Category.assoc]

/-- An equivalence is an equivalence of the categories of projective systems. -/
instance [G.IsEquivalence] : (mapSystem G α).IsEquivalence where
  essSurj := ⟨fun V ↦ by
    have : IsIso V.obj.str := V.property
    let H := G.inv
    let e (n : ℕᵒᵖ) : G.obj (H.obj (V.obj.a.obj n)) ≅ V.obj.a.obj n :=
      G.asEquivalence.counitIso.app _
    have he {m n : ℕᵒᵖ} (i : m ⟶ n) : G.map (H.map (V.obj.a.map i)) ≫ (e n).hom =
        (e m).hom ≫ V.obj.a.map i := G.asEquivalence.counitIso.hom.naturality _
    let s (n : ℕᵒᵖ) : P.obj (H.obj (V.obj.a.obj n)) ≅ H.obj (V.obj.a.obj n) :=
      G.preimageIso ((α.app _).symm ≪≫ Q.mapIso (e n) ≪≫ asIso (V.obj.str.app n) ≪≫ (e n).symm)
    have hs (n : ℕᵒᵖ) :
        α.hom.app _ ≫ G.map (s n).hom ≫ (e n).hom = Q.map (e n).hom ≫ V.obj.str.app n := by
      simp [s]
    let V' : ObjectProperty.FullSubcategory fun V : Endofunctor.Algebra
        ((whiskeringRight ℕᵒᵖ C C).obj P) ↦ IsIso V.str :=
      ⟨⟨V.obj.a ⋙ H, ⟨fun n ↦ (s n).hom, fun m n i ↦ G.map_injective ?_⟩⟩,
        have (n : ℕᵒᵖ) : IsIso (s n).hom := inferInstance
        NatIso.isIso_of_isIso_app _⟩
    · exact ⟨V', ⟨ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk (NatIso.ofComponents e he)
        (NatTrans.ext (funext fun n ↦ ((Category.assoc _ _ _).trans (hs n)).symm)))⟩⟩
    · have h₁ := α.hom.naturality (H.map (V.obj.a.map i))
      have h₂ := V.obj.str.naturality i
      rw [← cancel_mono (e n).hom, ← cancel_epi (α.hom.app _)]
      dsimp at h₁ h₂ ⊢
      rw [G.map_comp, G.map_comp, Category.assoc, Category.assoc, he, ← reassoc_of% h₁, hs,
        reassoc_of% hs, ← h₂, ← Q.map_comp_assoc, he, Q.map_comp_assoc]⟩

variable {D' E : Type*} [Category* D'] [Category* E] {Q' : D' ⥤ D'} {R : E ⥤ E} {G' : D ⥤ E}
  {K : C ⥤ D'} {K' : D' ⥤ E} {G} {α} {α' : G' ⋙ R ≅ Q ⋙ G'} {β : K ⋙ Q' ≅ P ⋙ K}
  {β' : K' ⋙ R ≅ Q' ⋙ K'}

/-- A square of functors that commutes and is compatible with endofunctors gives a commutative
square of functors of projective systems. -/
def mapSystemSquare (γ : G ⋙ G' ≅ K ⋙ K')
    (h : ∀ X, R.map (γ.hom.app X) ≫ β'.hom.app (K.obj X) ≫ K'.map (β.hom.app X) =
      α'.hom.app (G.obj X) ≫ G'.map (α.hom.app X) ≫ γ.hom.app (P.obj X)) :
    mapSystem G α ⋙ mapSystem G' α' ≅ mapSystem K β ⋙ mapSystem K' β' :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (isoWhiskerLeft V.obj.a γ) (NatTrans.ext (funext fun n ↦ by
      have h₁ := h (V.obj.a.obj n)
      have h₂ := γ.hom.naturality (V.obj.str.app n)
      dsimp [mapSystem] at h₁ h₂ ⊢
      rw [K'.map_comp, reassoc_of% h₁, G'.map_comp, Category.assoc, Category.assoc, h₂]))))
    fun f ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun n ↦
      γ.hom.naturality (f.hom.f.app n))))

end Systems

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
  (F : Type) [Field F] [Algebra k F]

section Weil

variable [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

instance [Fact φ.IsEquivalence] : (Weil.inverseImage F hφ R).IsEquivalence :=
  inferInstanceAs (mapSystem _ _).IsEquivalence

variable (U : OpenPart T)

/-- The inverse image of sheaves commutes with the restriction to open substacks. -/
def sheafRestrictionIso : sheafRestriction F U R ⋙ sheafInverseImage F (hφ.openMap U) R ≅
    sheafInverseImage F hφ R ⋙ sheafRestriction F (openPreimage φ U) R :=
  NatIso.ofComponents fun K ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents fun p ↦ Iso.refl _)

/-- The inverse image of Weil systems commutes with the restriction to open substacks. -/
def systemRestrictionIso : restriction F U R ⋙ Weil.inverseImage F (hφ.openMap U) R ≅
    Weil.inverseImage F hφ R ⋙ restriction F (openPreimage φ U) R :=
  mapSystemSquare (sheafRestrictionIso hφ F R U) fun _ ↦
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext
      (LinearMap.ext fun _ ↦ rfl)))

end Weil

variable [IsAlgClosure k F] {ℓ : ℕ}

/-- A Weil system is `ℓ`-adic if and only if its inverse image under an equivalence is. -/
theorem inverseImage_isModule [Fact φ.IsEquivalence] (R : Type) [CommRing R] :
    (Adic.IsModule ℓ).inverseImage (Weil.inverseImage F hφ R) = Adic.IsModule ℓ :=
  funext fun V ↦ propext (forall_congr' fun m ↦ by
    change ℓ ^ m • 𝟙 ((sheafInverseImage F hφ R).obj (V.obj.a.obj (.op m))) = 0 ↔ _
    rw [← (sheafInverseImage F hφ R).map_id, ← (sheafInverseImage F hφ R).map_nsmul,
      Functor.map_eq_zero_iff])

variable [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

instance [Fact φ.IsEquivalence] : (adicInverseImage F hφ E).IsEquivalence :=
  _root_.WebsterWilliamson.ObjectProperty.isEquivalence_lift
    (Weil.inverseImage F hφ (IntegerRing E)) (inverseImage_isModule hφ F _) _

/-- The inverse image of `ℓ`-adic systems commutes with the restriction to open substacks. -/
def adicRestrictionIso (U : OpenPart T) :
    Adic.restriction F E U ⋙ adicInverseImage F (hφ.openMap U) E ≅
      adicInverseImage F hφ E ⋙ Adic.restriction F E (openPreimage φ U) :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _
    ((systemRestrictionIso hφ F (IntegerRing E) U).app V.obj)) fun f ↦ ObjectProperty.hom_ext _
      ((systemRestrictionIso hφ F (IntegerRing E) U).hom.naturality f.hom)

end FurtherNotions.WebsterWilliamson
