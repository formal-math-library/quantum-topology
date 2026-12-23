/-
Obstructions across composites that lift and keep twists.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Commute
import Canon.Lemmas.FloerLinks.CautisKamnitzer.AugmentationSquare

/-!
# Obstructions across composites that lift and keep twists

Let a composite of functors of complexes induce a functor of derived categories, with an exchange
of the twists, and let a map out of its first steps to a functor that lifts to two square-zero
thickenings keep the twists on complexes.  Then the induced functor carries obstructions to
obstructions, at objects of complexes on which the map is a quasi-isomorphism.

## Main results

* `FloerLinks.map_obstruction_of_steps`
-/

universe w₁ w₂ v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

open CategoryTheory Category Limits DerivedCategory SquareZeroThickening

noncomputable section

namespace FloerLinks

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {B' : Type u₂} [Category.{v₂} B'] [Abelian B']
  {C₂ : Type u₃} [Category.{v₃} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C' : Type u₄} [Category.{v₄} C'] [Abelian C']
  {𝔗 : SquareZeroThickening (CochainComplex C₁ ℤ) B'}
  {𝔖 : SquareZeroThickening (CochainComplex C₂ ℤ) C'}
  {W₁ : Type u₅} [Category.{v₅} W₁] {V : Type u₆} [Category.{v₆} V] {V' : Type u₇}
  [Category.{v₇} V'] {q : CochainComplex C₁ ℤ ⥤ W₁} {E : W₁ ⥤ W₁ ⥤ V} {Δ : V ⥤ V'}
  {π : V' ⥤ CochainComplex C₂ ℤ} {a : W₁} {G₀ : CochainComplex C₁ ℤ ⥤ V'}
  {Td : DerivedCategory C₁ ⥤ DerivedCategory C₁} {Td' : DerivedCategory C₂ ⥤ DerivedCategory C₂}
  {F : DerivedCategory C₁ ⥤ DerivedCategory C₂}
  {T : CochainComplex C₁ ℤ ⥤ CochainComplex C₁ ℤ}
  {T' : CochainComplex C₂ ℤ ⥤ CochainComplex C₂ ℤ}
  {G : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ}
  (η : DerivedCategory.Q ⋙ F ⟶ (Functor.pullPush (𝟭 W₁) q E Δ π).obj a ⋙ DerivedCategory.Q)
  (β : q ⋙ E.flip.obj a ⋙ Δ ⟶ G₀) (pre : G₀ ⋙ π ⟶ G) (t : T ⋙ G ⟶ G ⋙ T')
  (σ : DerivedCategory.Q ⋙ Td ≅ T ⋙ DerivedCategory.Q)
  (σ' : DerivedCategory.Q ⋙ Td' ≅ T' ⋙ DerivedCategory.Q) (τ : Td ⋙ F ⟶ F ⋙ Td')

/-- The map out of the composite and its square of twists, for functors equal to the given ones. -/
theorem exists_map_of_steps
    {d : ∀ z, (((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj (T.obj z) ⟶
      T'.obj ((((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj z)} {M : CochainComplex C₁ ℤ}
    (h : ExchangesAt (G := ((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π) σ σ' η.app d τ M)
    (hB : KeepsExchange β pre t d M)
    [IsIso (DerivedCategory.Q.map ((pullPushAugment q E Δ π a β ≫ pre).app M))]
    {S : CochainComplex C₁ ℤ ⥤ CochainComplex C₁ ℤ} (hS : S = T)
    {S' : CochainComplex C₂ ℤ ⥤ CochainComplex C₂ ℤ} (hS' : S' = T')
    {H : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ} (hH : H = G)
    {s : S ⋙ H ⟶ H ⋙ S'} (hs : HEq s t)
    {e : DerivedCategory.Q ⋙ Td ≅ S ⋙ DerivedCategory.Q} (he : HEq e σ)
    {e' : DerivedCategory.Q ⋙ Td' ≅ S' ⋙ DerivedCategory.Q} (he' : HEq e' σ') :
    ∃ α : (Functor.pullPush (𝟭 W₁) q E Δ π).obj a ⟶ H,
      IsIso (DerivedCategory.Q.map (α.app M)) ∧
      F.map (e.inv.app M) ≫ τ.app (DerivedCategory.Q.obj M) ≫
          Td'.map (η.app M ≫ DerivedCategory.Q.map (α.app M)) =
        (η.app (S.obj M) ≫ DerivedCategory.Q.map (α.app (S.obj M) ≫ s.app M)) ≫
          e'.inv.app (H.obj M) := by
  subst hS hS' hH
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq he'
  exact ⟨_, ‹_›, square_of_keepsExchange β pre s e e' η τ h hB⟩

/-- **A composite that lifts and keeps twists carries obstructions to obstructions.** -/
theorem map_obstruction_of_steps [F.CommShift ℤ]
    [((Functor.pullPush (𝟭 W₁) q E Δ π).obj a).PreservesZeroMorphisms]
    [((Functor.pullPush (𝟭 W₁) q E Δ π).obj a).CommShift ℤ]
    (hΦ : CochainComplex.MapsConnectingMaps ((Functor.pullPush (𝟭 W₁) q E Δ π).obj a))
    (hη : NatTrans.CommShift η ℤ)
    (hex : ∀ S : ShortComplex (CochainComplex C₁ ℤ), S.ShortExact →
      (S.map ((Functor.pullPush (𝟭 W₁) q E Δ π).obj a)).ShortExact)
    (L : Lift 𝔗 𝔖) (𝔠 : 𝔗.Cover) (𝔠' : 𝔖.Cover)
    (e : DerivedCategory.Q ⋙ Td ≅ 𝔗.T ⋙ DerivedCategory.Q)
    (e' : DerivedCategory.Q ⋙ Td' ≅ 𝔖.T ⋙ DerivedCategory.Q)
    (hT : 𝔗.T = T) (hT' : 𝔖.T = T') (hG : L.G = G) (ht : HEq L.twist t)
    (he : HEq e σ) (he' : HEq e' σ')
    {d : ∀ z, (((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj (T.obj z) ⟶
      T'.obj ((((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π).obj z)} {M : CochainComplex C₁ ℤ}
    (h : ExchangesAt (G := ((q ⋙ E.flip.obj a) ⋙ Δ) ⋙ π) σ σ' η.app d τ M)
    (hB : KeepsExchange β pre t d M)
    (hη' : IsIso (η.app M))
    (hiso : IsIso (DerivedCategory.Q.map ((pullPushAugment q E Δ π a β ≫ pre).app M)))
    (P : 𝔗.Presentation M) (hW : 𝔖.IsFlat (L.G'.obj P.W))
    {A : DerivedCategory C₁} (i : DerivedCategory.Q.obj M ≅ A) :
    F.map ((𝔠.obstruction Td e).app A) ≫ (F.commShiftIso (2 : ℤ)).hom.app (Td.obj A) ≫
        (τ.app A)⟦(2 : ℤ)⟧' =
      (𝔠'.obstruction Td' e').app (F.obj A) := by
  obtain ⟨α, hα, hτ⟩ := exists_map_of_steps η β pre t σ σ' τ h hB hT hT' hG ht he he'
  exact L.map_obstruction 𝔠 𝔠' hΦ η hex α P hW e e' τ hτ i

end FloerLinks

end
