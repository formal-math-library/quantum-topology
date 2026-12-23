/-
The twist of a transform along the map to the underived transform.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.KernelLiftExchange
import Canon.Lemmas.FloerLinks.CautisKamnitzer.TransformTwist

/-!
# The twist of a transform along the map to the underived transform

An exchange on complexes followed by a map out of the first steps of a composite that keeps it
gives the square of twists of the composite.  For the transform of a sheaf the map out of the first
steps is the augmentation to the pullback tensored with the sheaf.

## Main definitions and results

* `FloerLinks.KeepsExchange`, `FloerLinks.AugmentationKeepsTwist`
* `FloerLinks.square_of_keepsExchange`
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace FloerLinks

/-- An exchange of endofunctors followed by a map that keeps them. -/
private theorem square_of_exchange {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {T : C ⥤ C} {T' : D ⥤ D} (σ : L ⋙ T' ≅ T ⋙ L) {z₀ z₁ z₂ : D} {φ φ' g g' : C}
    (a : z₀ ⟶ z₁) (b : z₁ ⟶ T'.obj z₂) (ψ : z₂ ⟶ L.obj φ) (ψ' : z₀ ⟶ L.obj φ')
    (d : φ' ⟶ T.obj φ) (α : φ ⟶ g) (α' : φ' ⟶ g') (t : g' ⟶ T.obj g)
    (h : a ≫ b ≫ T'.map ψ ≫ σ.hom.app φ = ψ' ≫ L.map d) (hB : α' ≫ t = d ≫ T.map α) :
    a ≫ b ≫ T'.map (ψ ≫ L.map α) = (ψ' ≫ L.map (α' ≫ t)) ≫ σ.inv.app g := by
  have hn := σ.inv.naturality α
  dsimp at hn h ⊢
  rw [hB, L.map_comp, T'.map_comp]
  simp only [Category.assoc]
  rw [hn, ← reassoc_of% h]
  simp

section Steps

variable {A W₁ V V' B : Type*} [Category* A] [Category* W₁] [Category* V] [Category* V']
  [Category* B] {q : A ⥤ W₁} {E : W₁ ⥤ W₁ ⥤ V} {Δ : V ⥤ V'} {π : V' ⥤ B} {a : W₁}
  {G₀ : A ⥤ V'} {G : A ⥤ B} (β : q ⋙ E.flip.obj a ⋙ Δ ⟶ G₀) (pre : G₀ ⋙ π ⟶ G)
  {T : A ⥤ A} {T' : B ⥤ B} (t : T ⋙ G ⟶ G ⋙ T')

/-- A map out of the first steps of a composite keeps an exchange at an object. -/
def KeepsExchange (d : ∀ z, (((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj (T.obj z) ⟶
    T'.obj ((((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj z)) (M : A) : Prop :=
  (π.map (β.app (T.obj M)) ≫ pre.app (T.obj M)) ≫ t.app M =
    d M ≫ T'.map (π.map (β.app M) ≫ pre.app M)

variable {A' B' : Type*} [Category* A'] [Category* B'] {L : A ⥤ A'} {L' : B ⥤ B'}
  {Td : A' ⥤ A'} {Td' : B' ⥤ B'} (σ : L ⋙ Td ≅ T ⋙ L) (σ' : L' ⋙ Td' ≅ T' ⋙ L')
  {F : A' ⥤ B'} (η : L ⋙ F ⟶ (Functor.pullPush (𝟭 W₁) q E Δ π).obj a ⋙ L')
  (τ : Td ⋙ F ⟶ F ⋙ Td')

/-- The square of twists of a composite, from an exchange on complexes and a map that keeps it. -/
theorem square_of_keepsExchange {d : ∀ z, (((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj (T.obj z) ⟶
      T'.obj ((((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj z)} {M : A}
    (h : ExchangesAt (G := ((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π) σ σ' η.app d τ M)
    (hB : KeepsExchange β pre t d M) :
    F.map (σ.inv.app M) ≫ τ.app (L.obj M) ≫
        Td'.map (η.app M ≫ L'.map ((pullPushAugment q E Δ π a β ≫ pre).app M)) =
      (η.app (T.obj M) ≫ L'.map ((pullPushAugment q E Δ π a β ≫ pre).app (T.obj M) ≫ t.app M)) ≫
        σ'.inv.app (G.obj M) := by
  have hα (z : A) : (pullPushAugment q E Δ π a β ≫ pre).app z = π.map (β.app z) ≫ pre.app z := by
    simp [pullPushAugment, Functor.pullPushObjIso]
  unfold ExchangesAt at h
  unfold KeepsExchange at hB
  rw [hα, hα]
  exact square_of_exchange σ' (φ := (((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj M)
    (φ' := (((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj (T.obj M)) _ _ _ _ (d M) _ _ _ h hB

end Steps

section Transform

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  (P : (X.prod Y).Modules) (m : ℤ)

/-- The augmentation of the first steps of the transform of a sheaf, pushed forward, carries the
twist of the transform on complexes to that of the underived transform. -/
def AugmentationKeepsTwist : Prop :=
  ∀ M : CochainComplex X.Modules ℤ,
    KeepsExchange (q := pullbackComplex (Map.fst X Y))
      (E := externalTotal (X.prod Y) (X.prod Y)) (Δ := pullbackComplex (Map.diagonal (X.prod Y)))
      (π := pushforwardComplex X Y)
      (a := ((@HomologicalComplex.single (X.prod Y).Modules _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ Abelian.toPreadditive) _ ℤ _ (up ℤ) 0).obj P))
      ((Map.fst X Y).pullTensorAugmentation P) (AlternatingCech.totalOnPrecompIso _ _ _).hom
      (totalTwist X Y P m) (complexTransformTwist Y m X _) M

end Transform

end FloerLinks

end
