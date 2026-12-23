/-
Lemmas only: composites of changes of the upper circles of an admissible multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.TopProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeSetting
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepSettings
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionSettings

/-!
# Composites in flavours without negative levels

A change of the upper circles with a top generator in its corner, followed by a change to related
circles, is the change from the first circles to the last ones, up to homotopy.  In a flavour
without negative levels this needs only an admissible multi-diagram, and no condition on the
windings of the circles.

## Main results

* `FurtherProofs.OpenBook.comp_upper_of_hasTopImage`: two changes of the upper circles.
* `FurtherProofs.OpenBook.comp_upper_of_isAdmissible`: the second one between related families.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherProofs.ContactClass FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {i j l o : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o}
  {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o} {P R V : D.PathOn}

/-- **Composites of two changes of the upper circles** of an admissible multi-diagram whose top
generators have a top generator as their product. -/
theorem comp_upper_of_hasTopImage (hf : (-1 : ℤ) ∉ f.levels) (hk : D.k = 1) (hD : D.IsAdmissible)
    {S : Set (D.Generator i j)} (hS : IsClassClosed (D.pair i j hij) S)
    (H₃ : IsProductSetting D m .minus .minus .minus (torsionGenerators D m j l)
      (torsionGenerators D m l o) (torsionGenerators D m j o))
    (htors : ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o, ∀ q,
      Nonempty (D.TriClass y z q) → q ∈ torsionGenerators D m j o)
    (hunit : HasTopImage Δ m hjl hlo hjo) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (↥(univ : Set (D.Generator i l)) × f.levels →₀ ZMod 2)}
    {φ' : (↥(univ : Set (D.Generator i l)) × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i o)) × f.levels →₀ ZMod 2)}
    {φ'' : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i o)) × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hφ'' : IsUpperMap Δ m f hjo P V φ'') : AreHomotopicAt m P V (φ' ∘ₗ φ) φ'' := by
  have hn : 2 ≤ 4 := by norm_num
  have he := injective_vec hij hjl hlo hil hjo hio
  have hU : IsClassClosed (D.pair i l hil) univ := fun _ _ _ => iff_of_true trivial trivial
  have hU' : IsClassClosed (D.pair i o hio) univ := fun _ _ _ => iff_of_true trivial trivial
  refine comp_upper_of_homotopic (isProductSetting_of_isAdmissible hk hD m hij hjl hil hS hf)
    (isProductSetting_of_isAdmissible hk hD m hil hlo hio hU hf) H₃
    (isProductSetting_of_isAdmissible hk hD m hij hjo hio hS hf) htors
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun {J K₁ K₂ K₃ K₄ t u} hJ ht hu => ?_)
    hunit hP hR hV hφ hφ' hφ''
  obtain ⟨A, hA⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio hJ.ij hJ.il hJ.io hJ.jl
    hJ.jo hJ.lo hJ.ijl hJ.ilo hJ.jlo hJ.ijo
  have mt := mem_torsionGenerators_of_isTopGenerator ht
  have mu := mem_torsionGenerators_of_isTopGenerator hu
  exact areHomotopicCoefficients_product (D := D.face _ he hn) (f := f)
    (Δ := Δ.face _ he hn) (i := 0) (j := 1) (l := 2) (o := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hA hJ.ijl hJ.ilo hJ.jlo hJ.ijo
    (respectsBlock_discs hij hS m (J i j)) (respectsBlock_discs hio hU' m (J i o)) t u
    (sum_discs_of_isTopGenerator H₃.fst hk hJ.jl ht)
    (sum_discs_of_isTopGenerator H₃.snd hk hJ.lo hu)
    (fun y hy q => finite_setOf_cornerSum_ne_zero u (fun y z q n => triangles_of_neg hJ.jlo m y z q)
      fun z hz => finite_triangles_of_isProductSetting H₃ (by simp [Flavour.minus]) hJ.jlo
        (mt y hy) (mu z hz) (htors _ (mt y hy) _ (mu z hz)) q)
    (fun x _ y _ z _ v _ => hasRectangleAntichain_of_isAdmissible (D := D.face _ he hn)
      (i := 0) (j := 1) (l := 2) (o := 3) (isAdmissible_face hD he hn) (by decide) (by decide)
      (by decide) (by decide) x y.1 z.1 v) fun h => absurd h hf

/-- **Composites of two changes of the upper circles** of an admissible multi-diagram, the second
one between related families. -/
theorem comp_upper_of_isAdmissible (hf : (-1 : ℤ) ∉ f.levels) (hk : D.k = 1) (hD : D.IsAdmissible)
    {S : Set (D.Generator i j)} (hS : IsClassClosed (D.pair i j hij) S)
    (hlo' : AreEquivalentFamilies (D.w m) (D.curve l) (D.curve o))
    (hone : HasOneTorsionClass D m j o) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (↥(univ : Set (D.Generator i l)) × f.levels →₀ ZMod 2)}
    {φ' : (↥(univ : Set (D.Generator i l)) × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i o)) × f.levels →₀ ZMod 2)}
    {φ'' : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i o)) × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hφ'' : IsUpperMap Δ m f hjo P V φ'') : AreHomotopicAt m P V (φ' ∘ₗ φ) φ'' := by
  obtain ⟨Q, θ, -, hQ, hθ, -⟩ := id hφ
  have H : IsSideSetting D m .minus {j} {l, o} (torsionGenerators D m) :=
    isSideSetting_torsionGenerators hk hD
      (by rintro _ rfl _ (rfl | rfl); exacts [hjl, hjo])
      (by rintro _ rfl _ rfl; exact .refl)
      (by
        rintro _ (rfl | rfl) _ (rfl | rfl)
        exacts [.refl, hlo', areEquivalentFamilies_curve_symm hlo', .refl])
  have hl : l ∈ ({l, o} : Set (Fin N)) := .inl rfl
  have ho : o ∈ ({l, o} : Set (Fin N)) := .inr rfl
  have H₃ := H.product_upper Δ rfl hl ho hlo
  have htors := fun y hy z hz q ψ => (H.mem_upper j rfl l hl o ho hlo z hz y q ψ).1 hy
  exact comp_upper_of_hasTopImage hf hk hD hS H₃ htors
    (((H.halfUpper rfl).hasTopProduct_upper hl ho hjl hlo hjo hone hQ hθ).hasTopImage H₃ htors)
    hP hR hV hφ hφ' hφ''

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
