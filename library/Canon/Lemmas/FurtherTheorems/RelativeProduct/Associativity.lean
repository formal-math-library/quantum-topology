import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.FurtherTheorems.RelativeProduct.InProduct
import Canon.Lemmas.FurtherTheorems.RelativeProduct.SubalgebraPair
import Canon.Lemmas.FurtherTheorems.RelativeProduct.TwoFactors
import Canon.Lemmas.TensorCat.WittGroup.Products

/-!
# The relative product of extensions is associative

Let `E` be a symmetric fusion category over `ℂ`, let `M` be an extension of `C` and let `N` and `N'`
be extensions of `E`.  The two relative products of `M`, `N` and `N'`
over `E` are obtained from the Deligne product `M ⊠ N ⊠ N'` by condensing in two stages: first the
gluing algebra of one pair of neighbours, then that of the other.  In both orders this is the
condensation of the tensor product of the two gluing algebras:

* `FurtherTheorems.RelativeProduct.exists_isCondensation_of_isFreeOn`: the second stage.
* `FurtherTheorems.RelativeProduct.isEquivalentExtension_assoc`: the two products are equivalent
  extensions of `C`.
-/

universe v u₀ u u' u₁ u₂ u₃ u₄ u₅ u₆ u₇

open CategoryTheory MonoidalCategory Limits TensorCat

namespace FurtherTheorems.RelativeProduct

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- Let `A` be a commutative algebra of `R` whose local modules are the Deligne product of `M` and
`N`, by functors `a` and `b`, and let `Z` be a relative product of `M` and `N`.  Suppose that `a` is
free on `t` on the objects that come from `C`, and that on those that come from `E` the functors `a`
and `b` are free on `p` and `q`.  Then `Z` is the category of local modules over a commutative
algebra of `R`, the tensor product of `A` and the gluing algebra of `p` and `q`. -/
theorem exists_isCondensation_of_isFreeOn {η : E ⥤ C} [η.Braided] {θ : E ⥤ D} [θ.Braided]
    {ι : C ⥤ M} [ι.Braided] {κ : D ⥤ N} [κ.Braided] {j : C ⥤ Z} [j.Braided] {l : D ⥤ Z} [l.Braided]
    (h : IsRelativeProduct η θ ι κ j l)
    {R : Type u₄} [Category.{v} R] [Preadditive R] [Linear ℂ R] [MonoidalCategory R]
    [BraidedCategory R] [MonoidalPreadditive R] [MonoidalLinear ℂ R] [HasFiniteBiproducts R]
    [HasCoequalizers R] [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : R, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A : R} [MonObj A] [IsCommMonObj A]
    [IsFusion ℂ (LocalMod A)] (a : M ⥤ LocalMod A) [a.Braided] [a.Additive] [a.Linear ℂ]
    (b : N ⥤ LocalMod A) [b.Braided] [b.Additive] [b.Linear ℂ]
    (hd : FPdimCat ℂ (LocalMod A) = FPdimCat ℂ M * FPdimCat ℂ N)
    (hab : ∀ x y, Centralize (a.obj x) (b.obj y)) {t : C ⥤ R} [t.Monoidal]
    (ht : IsFreeOn t A (ι ⋙ a)) {p q : E ⥤ R} [p.Monoidal] [p.Additive] [p.Linear ℂ]
    [q.Monoidal] [q.Additive] [q.Linear ℂ] (hp : IsFreeOn p A (η ⋙ ι ⋙ a))
    (hq : IsFreeOn q A (θ ⋙ κ ⋙ b)) {A' : R} [MonObj A'] (hA' : IsGlue (p.prod q ⋙ tensor R) A') :
    ∃ (X : R) (_ : MonObj X) (_ : IsCommMonObj X) (x : A ⟶ X) (x' : A' ⟶ X), IsMonHom x ∧
      IsMonHom x' ∧ IsIso ((x' ⊗ₘ x) ≫ MonObj.mul) ∧ IsCondensation t X j := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, hM, _, _, _, _, _⟩,
    ⟨_, hN, _, _, _, _, _⟩, -⟩ := id h
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (LocalMod A)
  have := IsMultitensor.hasCoequalizers ℂ (LocalMod A)
  have := IsMultitensor.preservesColimits_tensorLeft ℂ (C := LocalMod A)
  have := IsMultitensor.preservesColimits_tensorRight ℂ (C := LocalMod A)
  obtain ⟨hT, hb, -⟩ := isDeligneProduct_of_FPdimCat_eq_mul ℂ a b hM hN hab hd
  obtain ⟨B, _, _, h1, h2⟩ := exists_isCondensation h a b hT hb
  let _ := underlyingMonObj B
  have := isCommMonObj_underlying B
  obtain ⟨f, hf, hf'⟩ := hA'.exists_generator h1 (isBilinear_prod_tensor p q)
    (isBilinear_prod_tensor (η ⋙ ι ⋙ a) (θ ⋙ κ ⋙ b)) (hp.tensor hq)
  refine ⟨B.X, _, inferInstance, baseUnit B, f, inferInstance, hf, ?_, h2.stage ht⟩
  rwa [act_eq_baseUnit_mul, ← tensorHom_def_assoc] at hf'

omit [IsFusion ℂ E] [IsFusion ℂ M] [IsFusion ℂ N] in
/-- **The relative product is associative.**  Let `Y` be a relative product of the extension `M` of
`C` and the extension `N` of `E`, and let `K` be one of the extensions `N` and `N'` of `E`.  Then a
relative product `Z` of `Y` and `N'` and a relative product `Z'` of `M` and `K` are equivalent
extensions of `C`. -/
theorem isEquivalentExtension_assoc {N' : Type u₄} [Category.{v} N'] [Preadditive N']
    [Linear ℂ N'] [MonoidalCategory N'] [BraidedCategory N'] {Y : Type u₅} [Category.{v} Y]
    [Preadditive Y] [Linear ℂ Y] [MonoidalCategory Y] [BraidedCategory Y] {K : Type u₆}
    [Category.{v} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K] [BraidedCategory K]
    {Z' : Type u₇} [Category.{v} Z'] [Preadditive Z'] [Linear ℂ Z'] [MonoidalCategory Z']
    [BraidedCategory Z'] {η : E ⥤ C} [η.Braided] {ι : C ⥤ M} [ι.Braided] {κ : E ⥤ N} [κ.Braided]
    {κ' : E ⥤ N'} [κ'.Braided] {jY : C ⥤ Y} [jY.Braided] {jK : E ⥤ K} [jK.Braided]
    {lK : E ⥤ K} [lK.Braided] {jZ : C ⥤ Z} [jZ.Braided] {lZ : E ⥤ Z} [lZ.Braided] {jZ' : C ⥤ Z'}
    [jZ'.Braided] {lZ' : E ⥤ Z'} [lZ'.Braided]
    (hY : IsRelativeProduct η (𝟭 E) ι κ jY (η ⋙ jY)) (hZ : IsRelativeProduct η (𝟭 E) jY κ' jZ lZ)
    (hK : IsRelativeProduct (𝟭 E) (𝟭 E) κ κ' jK lK)
    (hZ' : IsRelativeProduct η (𝟭 E) ι jK jZ' lZ') : IsEquivalentExtension jZ jZ' := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, -, ⟨_, hM, _, _, _, _, _⟩, ⟨_, hN, _, _, _, _, _⟩, -⟩ := id hY
  obtain ⟨-, -, ⟨_, _, _, _, _, _, _⟩, ⟨_, hN', _, _, _, _, _⟩, -⟩ := id hZ
  obtain ⟨-, -, -, ⟨_, _, _, _, _, _, _⟩, -⟩ := id hZ'
  obtain ⟨R, _, _, _, _, _, _, m, _, n, _, n', _, hR, hd, _, _, _, _, _, _, h1, h2, h3⟩ :=
    exists_three_factors hM hN hN'
  have := IsLocallyFinite.hasFiniteBiproducts ℂ R
  have : MonoidalPreadditive R := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ R := IsMultitensor.monoidalLinear
  have := IsMultitensor.hasCoequalizers ℂ R
  have := IsMultitensor.preservesColimits_tensorLeft ℂ (C := R)
  have := IsMultitensor.preservesColimits_tensorRight ℂ (C := R)
  obtain ⟨-, A, _, _, _, a, _, _, _, b, _, _, _, hd₁, hab, hb, ha, ha', hA⟩ :=
    exists_localMod hR hY m n n' h1 h2 h3 hd
  obtain ⟨-, A', _, _, _, c, _, _, _, d, _, _, _, hd₂, hcd, hd', hc, -, hA'⟩ :=
    exists_localMod hR hK n n' m h3 (fun x y => (h1 y x).symm) (fun x y => (h2 y x).symm)
      (by rw [hd, mul_assoc, mul_comm])
  obtain ⟨X, _, _, x, x', _, _, hx, hX⟩ := exists_isCondensation_of_isFreeOn hZ a b hd₁ hab ha
    ((ha'.of_iso_right (Functor.associator η jY a)).of_iso_left (κ ⋙ n).leftUnitor)
    ((hb.comp κ').comp (𝟭 E)) hA'
  obtain ⟨X', _, _, y, y', _, _, hy, hX'⟩ := exists_isCondensation_of_isFreeOn hZ' d c
    (hd₂.trans (mul_comm _ _)) (fun x y => (hcd y x).symm) (hd'.comp ι) ((hd'.comp ι).comp η)
    (hc.comp (𝟭 E)) hA
  obtain ⟨f, _, _⟩ := exists_isMonHom_isIso x' x hx y y' hy
  exact hX.isEquivalentExtension (hX'.of_isIso f)

end FurtherTheorems.RelativeProduct
