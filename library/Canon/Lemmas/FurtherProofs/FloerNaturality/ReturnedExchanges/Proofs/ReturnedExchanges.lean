/-
An exchange of circles followed by the exchange back.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.LoopImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionExchanges

/-!
# Exchanges and back

Let the upper circles be changed twice, so that the product of the two top generators is the image
of a top generator under the action of a loop.  Then the composite of the two triangle maps is, up
to homotopy, the sum of the composites of the map of the whole change with the actions of the loop
on either side.  For an exchange of one circle for a dual one and the exchange back this says that a
two-handle followed by the one turned upside down acts as the attaching circle.

## Main results

* `FurtherProofs.FloerNaturality.comp_upper_of_loopImage`: composites.
* `FurtherProofs.FloerNaturality.IsTorsionExchange.comp_return`: exchanges between torsion pairs.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (convolve restrictCoeff ofBlock)
open FurtherProofs.InvolutiveCobordism
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {i j l o : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o}
  {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o} {P R V : D.PathOn} {ι : Type*} [Fintype ι]
  {q : ι → D.Surface}

/-- **Composites of two changes of the upper circles** whose product is the image of a top generator
under a loop. -/
theorem comp_upper_of_loopImage {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)}
    {S₃ : Set (D.Generator i o)}
    (H₁ : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₂)
    (H₂ : IsProductSetting D m f .minus f S₂ (torsionGenerators D m l o) S₃)
    (H₃ : IsProductSetting D m .minus .minus .minus (torsionGenerators D m j l)
      (torsionGenerators D m l o) (torsionGenerators D m j o))
    (H₄ : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j o) S₃)
    (htors : ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o, ∀ q,
      Nonempty (D.TriClass y z q) → q ∈ torsionGenerators D m j o)
    (hmem : ∀ x ∈ S₁, ∀ p, ∀ v ∈ S₃, ∀ y ∈ torsionGenerators D m j l,
      ∀ z ∈ torsionGenerators D m l o, Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) →
        p ∈ S₂)
    (he : ∀ {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
      {t : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
      {u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2},
      IsRegularQuadruple Δ hij hjl hlo hil hjo hio J K₁ K₂ K₃ K₄ →
      IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) t →
      IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) (J l o) u →
      AreHomotopicCoefficients f (restrictCoeff (discs m (J i j)) S₁ S₁)
        (restrictCoeff (discs m (J i o)) S₃ S₃)
        (restrictCoeff (rightProduct m K₄ (levelMap (rightProduct m K₃ u) (Iic 0) t)) S₁ S₃)
        (restrictCoeff (convolve (rightProduct m K₁ t) (rightProduct m K₂ u)) S₁ S₃))
    (h : HasLoopImage Δ m hjl hlo hjo q) (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e)
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂ × f.levels →₀ ZMod 2)}
    {φ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    {Φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hΦ : IsUpperMap Δ m f hjo P V Φ) :
    AreHomotopicAt m P V (φ' ∘ₗ φ) (Φ ∘ₗ loopMap m f S₁ q P + loopMap m f S₃ q V ∘ₗ Φ) := by
  obtain ⟨Q₁, Q₃, t, w, _, hQ₁, hQ₃, ht, hw, ⟨Q₂, u, -, hQ₂, hu, -⟩, -⟩ := id h
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo P R V Q₁ Q₂ Q₃
  obtain ⟨K₃, hK₃⟩ := exists_regularFamily hQ₁ hQ₂ hQ₃
  obtain ⟨K₁, hK₁⟩ := exists_regularFamily hP hQ₁ hR
  obtain ⟨K₂, hK₂⟩ := exists_regularFamily hR hQ₂ hV
  obtain ⟨K₄, hK₄⟩ := exists_regularFamily hP hQ₃ hV
  have hJ : IsRegularQuadruple Δ hij hjl hlo hil hjo hio J K₁ K₂ K₃ K₄ :=
    ⟨hP, hQ₁, hQ₂, hR, hQ₃, hV, hK₁, hK₂, hK₃, hK₄⟩
  have hw₁ := levelDifferential_torsionPart hjo hw
  have e₁ := comp_upper_product H₁ H₂ H₃ H₄ htors hmem hJ ht hu (he hJ ht hu) hφ hφ'
  have e₂ := areHomotopicAt_rightProduct H₄ hK₄ hP hQ₃ hV
    (levelDifferential_topProduct H₃ hK₃ hQ₁ hQ₂ hQ₃ ht hu)
    (levelDifferential_loopDiscs H₄ hQ₃ hq hw₁)
    (h.rightProduct_sub_mem_range H₃ hq hQ₁ hQ₂ hQ₃ hK₃ ht hu hw)
  have e₃ := areHomotopicAt_rightProduct_loopMap H₄ hK₄ hP hQ₃ hV hq hw₁
  have hψ := isUpperMap_rightProduct (m := m) (f := f) (S₁ := S₁) (S₃ := S₃) hij hjo hK₄ hw hQ₃
  rw [restrictCoeff_rightProduct_ofBlock K₄ (levelMap _ _ (torsionPart m w))] at e₂
  rw [restrictCoeff_rightProduct hjo hw] at hψ
  have e₄ := hψ.areHomotopicAt H₄ hP hV hΦ
  refine e₁.trans (e₂.trans (e₃.trans (.add ?_ ?_)))
  · exact e₄.comp (H₄.fst.isEquivariantChainMap_loopMap H₄.one hP hq).homotopic
  · exact (H₄.top.isEquivariantChainMap_loopMap H₄.one hV hq).homotopic.comp e₄

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The last two of three families may be exchanged. -/
theorem HaveFamilyRelations.swap {hk : D.k = 1} (h : HaveFamilyRelations hk m i j l) :
    HaveFamilyRelations hk m i l j := by
  intro x hx y hy hxy
  obtain ⟨e, he, hxe⟩ := h x hx _ (Submodule.neg_mem _ hxy) (by simpa using Submodule.neg_mem _ hy)
  refine ⟨-(x + e), ⟨Submodule.neg_mem _ (add_mem hx he.1), Submodule.neg_mem _ hxe⟩, ?_⟩
  simpa using Submodule.neg_mem _ he.2

/-- **An exchange that lowers the first Betti number, followed by the exchange back**, is the action
of a loop. -/
theorem IsTorsionExchange.comp_return {T T' T'' : Set (Fin N)} (H : IsTorsionExchange D m T T' T'')
    (hi : i ∈ T) (hj : j ∈ T') (ho : o ∈ T') (hl : l ∈ T'')
    (hle : InvolutiveCobordism.familySpan H.one m i ⊓ InvolutiveCobordism.familySpan H.one m l ≤
      InvolutiveCobordism.familySpan H.one m j)
    (htors : ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o, ∀ v,
      Nonempty (D.TriClass y z v) → v ∈ torsionGenerators D m j o)
    (h : HasLoopImage Δ m hjl hlo hjo q)
    (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (torsionGenerators D m i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    {φ' : (torsionGenerators D m i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i o × f.levels →₀ ZMod 2)}
    {Φ : (torsionGenerators D m i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i o × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hΦ : IsUpperMap Δ m f hjo P V Φ) :
    AreHomotopicAt m P V (φ' ∘ₗ φ) (Φ ∘ₗ loopMap m f (torsionGenerators D m i j) q P +
      loopMap m f (torsionGenerators D m i o) q V ∘ₗ Φ) := by
  have e := familySpan_le_of_areEquivalentFamilies H.one (H.first j hj o ho)
  have e' := familySpan_le_of_areEquivalentFamilies H.one (H.first o ho j hj)
  have r₂ := (H.relations i hi o ho l hl).swap
  have r₃ : HaveFamilyRelations H.one m j l o := .of_last (le_sup_of_le_left (le_inf e' le_rfl))
  have r₄ : HaveFamilyRelations H.one m i j o := .of_middle (le_sup_of_le_right (le_inf le_rfl e))
  have hs := fun {a b c : Fin N} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (r : HaveFamilyRelations H.one m a b c) (f₁ f₂ f₃ : Flavour) =>
      isProductSetting_of_pairRelations H.one m hab hbc hac r H.admissible
        (isClassClosed_torsionGenerators m _) (isClassClosed_torsionGenerators m _)
        (isClassClosed_torsionGenerators m _) subset_rfl subset_rfl subset_rfl f₁ f₂ f₃
  have hmem : ∀ x ∈ torsionGenerators D m i j, ∀ p, ∀ v ∈ torsionGenerators D m i o,
      ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o,
        Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) →
          p ∈ torsionGenerators D m i l := fun x hx p _ _ y hy _ _ ⟨ψ⟩ _ =>
    (isTorsionAt_iff_isTorsionGenerator (E := D.pair i l hil) H.one m p).1
      (isTorsionAt_of_le (D := D.pair i j hij) H.one
        (InvolutiveCobordism.isDiagramFamily_curve hij i)
        (InvolutiveCobordism.isDiagramFamily_curve hij j)
        (InvolutiveCobordism.isDiagramFamily_curve hij l) (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) m (isPointedTriple_curve H.one m hij hjl hil)
        hle ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) H.one m x).2 hx)
        ((isTorsionAt_iff_isTorsionGenerator (E := D.pair j l hjl) H.one m y).2 hy) ψ)
  exact comp_upper_of_loopImage (H.product f hi hj hl) (hs hil hlo hio r₂ f .minus f)
    (hs hjl hlo hjo r₃ .minus .minus .minus) (hs hij hjo hio r₄ f .minus f) htors hmem
    (fun hJ ht hu => areHomotopicCoefficients_right_of_torsion hJ H.one H.admissible
      (H.relations i hi j hj l hl) r₂ r₃ r₄ htors hmem ht hu) h hq hP hR hV hφ hφ' hΦ

end FurtherProofs.FloerNaturality
