/-
Lemmas only: composites of triangle maps for families with different spans.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.CornerComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedRectangles

/-!
# Composites of triangle maps between families with different spans

A change from one system of circles to another one that makes with it a connected sum of copies of
`S¹ × S²` gives a triangle map with a top generator in the corner.  When the product of two such top
generators is one, the composite of their maps is the map of the composite change, and changes of
the lower and of the upper circles commute, up to homotopy.

## Main results

* `FurtherProofs.FloerNaturality.comp_upper_of_span`,
  `FurtherProofs.FloerNaturality.comp_lower_of_span`: composites.
* `FurtherProofs.FloerNaturality.comp_comm_of_span`: lower and upper changes commute.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (restrictCoeff convolve IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {i j l o : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o}
  {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o} {P P' R V : D.PathOn}

/-- **Composites of two changes of the upper circles.** -/
theorem comp_upper_of_span {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)}
    {S₃ : Set (D.Generator i o)}
    (H₁ : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₂)
    (H₂ : IsProductSetting D m f .minus f S₂ (torsionGenerators D m l o) S₃)
    (H₃ : IsProductSetting D m .minus .minus .minus (torsionGenerators D m j l)
      (torsionGenerators D m l o) (torsionGenerators D m j o))
    (H₄ : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j o) S₃)
    (h₁ : familySpan D j ⊓ (familySpan D l ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D l)
    (h₂ : familySpan D l ⊓ (familySpan D i ⊔ familySpan D o) ≤ familySpan D o)
    (hguard : HasDomainGuard D (blockDomains D {j, l} ⊔ blockDomains D {l, o}) (range D.w) S₃)
    (hguard' : (-1 : ℤ) ∈ f.levels →
      HasDomainGuard D (blockDomains D {j, l} ⊔ blockDomains D {l, o}) ∅ S₃)
    (htors : ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o, ∀ q,
      Nonempty (D.TriClass y z q) → q ∈ torsionGenerators D m j o)
    (hmem : ∀ x ∈ S₁, ∀ p, ∀ v ∈ S₃, ∀ y ∈ torsionGenerators D m j l,
      ∀ z ∈ torsionGenerators D m l o, Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) →
        p ∈ S₂)
    (hunit : HasTopImage Δ m hjl hlo hjo) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂ × f.levels →₀ ZMod 2)}
    {φ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    {φ'' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hφ'' : IsUpperMap Δ m f hjo P V φ'') : AreHomotopicAt m P V (φ' ∘ₗ φ) φ'' :=
  comp_upper_of_homotopic H₁ H₂ H₃ H₄ htors hmem (fun hJ ht hu =>
    areHomotopicCoefficients_right_of_span H₁.one m hij hjl hlo hil hjo hio hJ.ij hJ.il hJ.io hJ.jl
      hJ.jo hJ.lo hJ.ijl hJ.ilo hJ.jlo hJ.ijo h₁ h₂ H₁.fst.closed H₂.top.closed hguard hguard'
      (fun y hy z hz q => finite_triangles_of_isProductSetting H₃ (by simp [Flavour.minus]) hJ.jlo
        hy hz (htors y hy z hz) q) _ _ (mem_torsionGenerators_of_isTopGenerator ht)
      (mem_torsionGenerators_of_isTopGenerator hu) (sum_discs_of_isTopGenerator H₁.snd H₁.one hJ.jl
        ht) (sum_discs_of_isTopGenerator H₂.snd H₁.one hJ.lo hu)) hunit hP hR hV hφ hφ' hφ''

/-- **Composites of two changes of the lower circles.** -/
theorem comp_lower_of_span {S₁ : Set (D.Generator l o)} {S₂ : Set (D.Generator j o)}
    {S₃ : Set (D.Generator i o)}
    (H₁ : IsProductSetting D m .minus .minus .minus (torsionGenerators D m i j)
      (torsionGenerators D m j l) (torsionGenerators D m i l))
    (H₂ : IsProductSetting D m .minus f f (torsionGenerators D m i l) S₁ S₃)
    (H₃ : IsProductSetting D m .minus f f (torsionGenerators D m j l) S₁ S₂)
    (H₄ : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂ S₃)
    (h₁ : familySpan D l ⊓ (familySpan D j ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D j)
    (h₂ : familySpan D j ⊓ (familySpan D i ⊔ familySpan D o) ≤ familySpan D i)
    (hguard : HasDomainGuard D (blockDomains D {i, j} ⊔ blockDomains D {j, l}) (range D.w) S₃)
    (hguard' : (-1 : ℤ) ∈ f.levels →
      HasDomainGuard D (blockDomains D {i, j} ⊔ blockDomains D {j, l}) ∅ S₃)
    (htors : ∀ x ∈ torsionGenerators D m i j, ∀ y ∈ torsionGenerators D m j l, ∀ q,
      Nonempty (D.TriClass x y q) → q ∈ torsionGenerators D m i l)
    (hmem : ∀ z ∈ S₁, ∀ p, ∀ v ∈ S₃, ∀ y ∈ torsionGenerators D m j l,
      ∀ x ∈ torsionGenerators D m i j, Nonempty (D.TriClass y z p) → Nonempty (D.TriClass x p v) →
        p ∈ S₂)
    (hunit : HasTopProduct Δ m hij hjl hil) (hR : Δ.IsRegularPath 3 l o hlo R)
    (hP : Δ.IsRegularPath 3 j o hjo P) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂ × f.levels →₀ ZMod 2)}
    {φ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    {φ'' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hjl R P φ) (hφ' : IsLowerMap Δ m f hij P V φ')
    (hφ'' : IsLowerMap Δ m f hil R V φ'') : AreHomotopicAt m R V (φ' ∘ₗ φ) φ'' := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair l o hlo).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  obtain ⟨Q₁, Q₂, Q₃, K₁, t, u, hQ₁, hQ₂, hQ₃, hK₁, ht, hu, htu⟩ := hunit
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo Q₁ Q₃ V Q₂ R P
  replace hK₁ : Δ.IsRegularFamily 3 J i j l K₁ := by
    rwa [MultiAnalyticData.IsRegularFamily, trianglePaths_fst _ _ _ hjl,
      trianglePaths_snd _ _ _ hij, trianglePaths_top] at hK₁
  obtain ⟨K₂, hK₂⟩ := exists_regularFamily hQ₃ hR hV
  obtain ⟨K₃, hK₃⟩ := exists_regularFamily hQ₂ hR hP
  obtain ⟨K₄, hK₄⟩ := exists_regularFamily hQ₁ hP hV
  have hfin : ∀ x ∈ torsionGenerators D m i j, ∀ y ∈ torsionGenerators D m j l, ∀ q,
      {n | triangles m K₁ x y q n ≠ 0}.Finite := fun x hx y hy q =>
    finite_triangles_of_isProductSetting H₁ (by simp [Flavour.minus]) hK₁ hx hy (htors x hx y hy) q
  have e := areHomotopicCoefficients_left_of_span H₂.one m hij hjl hlo hil hjo hio hQ₁ hQ₃ hV hQ₂ hP
    hR hK₁ hK₂ hK₃ hK₄ (f := f) (S := S₁) (S' := S₃) h₁ h₂ H₂.snd.closed H₂.top.closed hguard
    hguard' hfin t u (mem_torsionGenerators_of_isTopGenerator ht)
    (mem_torsionGenerators_of_isTopGenerator hu) (sum_discs_of_isTopGenerator H₄.fst H₂.one hQ₁ ht)
    (sum_discs_of_isTopGenerator H₃.fst H₂.one hQ₂ hu)
  rw [levelMap_cornerSum_swap (c := triangles m K₁) t u fun x hx y hy v =>
    hfin _ (mem_torsionGenerators_of_isTopGenerator ht x hx) _
      (mem_torsionGenerators_of_isTopGenerator hu y hy) v] at e
  have hA := isLowerMap_leftProduct (S₂ := S₁) (S₃ := S₂) (f := f) hjl hlo hK₃ hu hQ₂
  have hB := isLowerMap_leftProduct (S₂ := S₂) (S₃ := S₃) (f := f) hij hjo hK₄ ht hQ₁
  have hC := isLowerMap_leftProduct (S₂ := S₁) (S₃ := S₃) (f := f) hil hlo hK₂ htu hQ₃
  have fA := hasFlavour_leftProduct hK₃ hu H₃
  have fB := hasFlavour_leftProduct hK₄ ht H₄
  have fC := hasFlavour_leftProduct hK₂ htu H₂
  have key : AreHomotopicAt m (J l o) (J i o)
      (levelMap (restrictCoeff (leftProduct m K₄ t) S₂ S₃) f.levels ∘ₗ
        levelMap (restrictCoeff (leftProduct m K₃ u) S₁ S₂) f.levels)
      (levelMap (restrictCoeff (leftProduct m K₂ (levelMap (rightProduct m K₁ u) (Iic 0) t)) S₁ S₃)
        f.levels) := by
    refine ⟨(hB.areHomotopicAt H₄ hP hV hB).1.comp (hA.areHomotopicAt H₃ hR hP hA).1,
      (hC.areHomotopicAt H₂ hR hV hC).1, ?_⟩
    rw [fA.levelMap_comp fB, convolve_restrictCoeff_of_mem fun z hz p v hv _ _ hn hn' => by
      obtain ⟨y, hy, ψ⟩ := exists_class_of_leftProduct_ne_zero
        (mem_torsionGenerators_of_isTopGenerator hu) hn
      obtain ⟨x, hx, ψ'⟩ := exists_class_of_leftProduct_ne_zero
        (mem_torsionGenerators_of_isTopGenerator ht) hn'
      exact hmem z hz p v hv y hy x hx ψ ψ']
    exact e.symm.exists_sub_eq fC (H₃.snd.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top
      H₂.one hR) (H₂.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H₂.one hV)
  exact ((hφ'.areHomotopicAt H₄ hP hV hB).comp (hφ.areHomotopicAt H₃ hR hP hA)).trans
    (key.trans (hC.areHomotopicAt H₂ hR hV hφ''))

/-- **Changes of the lower and of the upper circles commute.** -/
theorem comp_comm_of_span {S₁ : Set (D.Generator j l)} {S₂ : Set (D.Generator i l)}
    {S₂' : Set (D.Generator j o)} {S₃ : Set (D.Generator i o)}
    (H₁ : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₁ S₂)
    (H₂ : IsProductSetting D m f .minus f S₂ (torsionGenerators D m l o) S₃)
    (H₃ : IsProductSetting D m f .minus f S₁ (torsionGenerators D m l o) S₂')
    (H₄ : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂' S₃)
    (h₁ : familySpan D j ⊓ (familySpan D l ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D i)
    (h₂ : familySpan D l ⊓ (familySpan D i ⊔ familySpan D o) ≤ familySpan D o)
    (hguard : HasDomainGuard D (blockDomains D {i, j} ⊔ blockDomains D {l, o}) (range D.w) S₃)
    (hguard' : (-1 : ℤ) ∈ f.levels →
      HasDomainGuard D (blockDomains D {i, j} ⊔ blockDomains D {l, o}) ∅ S₃)
    (hmem : ∀ y ∈ S₁, ∀ p, ∀ v ∈ S₃, ∀ x ∈ torsionGenerators D m i j,
      ∀ z ∈ torsionGenerators D m l o, Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) →
        p ∈ S₂)
    (hmem' : ∀ y ∈ S₁, ∀ p, ∀ v ∈ S₃, ∀ x ∈ torsionGenerators D m i j,
      ∀ z ∈ torsionGenerators D m l o, Nonempty (D.TriClass y z p) → Nonempty (D.TriClass x p v) →
        p ∈ S₂')
    (ht : ∀ {Q}, Δ.IsRegularPath 3 i j hij Q → ∃ θ,
      IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) Q θ)
    (hu : ∀ {Q}, Δ.IsRegularPath 3 l o hlo Q → ∃ θ,
      IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) Q θ)
    (hR : Δ.IsRegularPath 3 j l hjl R) (hP' : Δ.IsRegularPath 3 i l hil P')
    (hP : Δ.IsRegularPath 3 j o hjo P) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂ × f.levels →₀ ZMod 2)}
    {φ' : (S₂' × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    {ψ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂' × f.levels →₀ ZMod 2)}
    {ψ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij R P' φ) (hφ' : IsLowerMap Δ m f hij P V φ')
    (hψ : IsUpperMap Δ m f hlo R P ψ) (hψ' : IsUpperMap Δ m f hlo P' V ψ') :
    AreHomotopicAt m R V (ψ' ∘ₗ φ) (φ' ∘ₗ ψ) :=
  comp_comm_of_homotopic H₁ H₂ H₃ H₄ (fun hJ ht hu =>
    areHomotopicCoefficients_outer_of_span H₁.one m hij hjl hlo hil hjo hio hJ.ij hJ.il hJ.io hJ.jl
      hJ.jo hJ.lo hJ.ijl hJ.ilo hJ.jlo hJ.ijo h₁ h₂ H₁.snd.closed H₂.top.closed hguard hguard' _ _
      (mem_torsionGenerators_of_isTopGenerator ht) (mem_torsionGenerators_of_isTopGenerator hu)
      (sum_discs_of_isTopGenerator H₁.fst H₁.one hJ.ij ht)
      (sum_discs_of_isTopGenerator H₂.snd H₁.one hJ.lo hu)) hmem hmem' ht hu hR hP' hP hV hφ hφ' hψ
      hψ'

end FurtherProofs.FloerNaturality
