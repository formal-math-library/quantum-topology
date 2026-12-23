/-
Lemmas only: composites of triangle maps whose products are associative up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Composition

/-!
# Composites of triangle maps

Let the products with two cycles in the corners of the rectangles of four families of circles be
associative up to homotopy, between given sets of generators.  Then the composite of the triangle
maps of two changes of the upper circles is the product with the product of the two top generators,
and changes of the lower and of the upper circles commute.

## Main definitions

* `FurtherProofs.FloerNaturality.IsRegularQuadruple`: the structures for four families.

## Main results

* `FurtherProofs.FloerNaturality.comp_upper_product`: two changes of the upper circles.
* `FurtherProofs.FloerNaturality.comp_upper_of_homotopic`: when the product is a top generator.
* `FurtherProofs.FloerNaturality.comp_comm_of_homotopic`: lower and upper changes commute.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (restrictCoeff convolve IsClassClosed ofBlock)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {i j l o : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o}
  {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o} {P P' R V : D.PathOn}

/-- Regular paths of structures for the pairs of four families of circles, and regular families of
structures for their triples. -/
structure IsRegularQuadruple (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hil : i ≠ l) (hjo : j ≠ o) (hio : i ≠ o) (J : Fin N → Fin N → D.PathOn)
    (K₁ K₂ K₃ K₄ : D.FamilyOn) : Prop where
  /-- The first side. -/
  ij : Δ.IsRegularPath 3 i j hij (J i j)
  /-- The second side. -/
  jl : Δ.IsRegularPath 3 j l hjl (J j l)
  /-- The third side. -/
  lo : Δ.IsRegularPath 3 l o hlo (J l o)
  /-- The first diagonal. -/
  il : Δ.IsRegularPath 3 i l hil (J i l)
  /-- The second diagonal. -/
  jo : Δ.IsRegularPath 3 j o hjo (J j o)
  /-- The last side. -/
  io : Δ.IsRegularPath 3 i o hio (J i o)
  /-- The triangles without the last family. -/
  ijl : Δ.IsRegularFamily 3 J i j l K₁
  /-- The triangles without the second family. -/
  ilo : Δ.IsRegularFamily 3 J i l o K₂
  /-- The triangles without the first family. -/
  jlo : Δ.IsRegularFamily 3 J j l o K₃
  /-- The triangles without the third family. -/
  ijo : Δ.IsRegularFamily 3 J i j o K₄

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The product of coefficients between parts is that of the restricted ones when all generators in
the middle lie in the middle part. -/
theorem convolve_restrictCoeff_of_mem {R A B C : Type*} [CommRing R] {a : A → B → ℤ → R}
    {b : B → C → ℤ → R} {S₁ : Set A} {S₂ : Set B} {S₃ : Set C}
    (h : ∀ x ∈ S₁, ∀ y, ∀ z ∈ S₃, ∀ n n', a x y n ≠ 0 → b y z n' ≠ 0 → y ∈ S₂) :
    convolve (restrictCoeff a S₁ S₂) (restrictCoeff b S₂ S₃) =
      restrictCoeff (convolve a b) S₁ S₃ :=
  funext₃ fun x z n => (FloerTheory.TriangleEdges.convolve_subtype (G := S₂) (a := a) (b := b) x.1 z.1
    (fun y hy => by
      by_contra! hne
      obtain ⟨⟨n, hn⟩, n', hn'⟩ := hne
      exact hy (h x x.2 y z z.2 n n' hn hn')) n).symm

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A product with a chain at the second vertex that is not zero has a class of triangles. -/
theorem exists_class_of_rightProduct_ne_zero {K : D.FamilyOn}
    {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : ∀ y ∈ θ.support, y.1 ∈ torsionGenerators D m j l) {x : D.Generator i j}
    {v : D.Generator i l} {n : ℤ} (hne : rightProduct m K θ x v n ≠ 0) :
    ∃ y ∈ torsionGenerators D m j l, Nonempty (D.TriClass x y v) := by
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero
    (right_ne_zero_of_mul hne)
  exact ⟨y.1, hθ y hy, ⟨ψ⟩⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A product with a chain at the first vertex that is not zero has a class of triangles. -/
theorem exists_class_of_leftProduct_ne_zero {K : D.FamilyOn}
    {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : ∀ x ∈ θ.support, x.1 ∈ torsionGenerators D m i j) {y : D.Generator j l}
    {v : D.Generator i l} {n : ℤ} (hne : leftProduct m K θ y v n ≠ 0) :
    ∃ x ∈ torsionGenerators D m i j, Nonempty (D.TriClass x y v) := by
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨ψ, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero
    (right_ne_zero_of_mul hne)
  exact ⟨x.1, hθ x hx, ⟨ψ⟩⟩

/-- **Homologous cycles in the corner** give homotopic products. -/
theorem areHomotopicAt_rightProduct {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃)
    {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K)
    (hP : Δ.IsRegularPath 3 i j hij (J i j)) (hQ : Δ.IsRegularPath 3 j l hjl (J j l))
    (hR : Δ.IsRegularPath 3 i l hil (J i l))
    {v v' : torsionGenerators D m j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hv : levelDifferential (restrictCoeff (discs m (J j l)) (torsionGenerators D m j l)
      (torsionGenerators D m j l)) (Iic 0) v = 0)
    (hv' : levelDifferential (restrictCoeff (discs m (J j l)) (torsionGenerators D m j l)
      (torsionGenerators D m j l)) (Iic 0) v' = 0)
    (h : v - v' ∈ LinearMap.range (levelDifferential (restrictCoeff (discs m (J j l))
      (torsionGenerators D m j l) (torsionGenerators D m j l)) (Iic 0))) :
    AreHomotopicAt m (J i j) (J i l)
      (levelMap (restrictCoeff (rightProduct m K (ofBlock _ _ v)) S₁ S₃) f.levels)
      (levelMap (restrictCoeff (rightProduct m K (ofBlock _ _ v')) S₁ S₃) f.levels) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have hc := isTriangleCount_triangles (m := m) (S₁ := S₁) (S₂ := torsionGenerators D m j l)
    (S₃ := S₃) hij hjl hK
  have ha := H.fst.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top H.one hP
  have hb := H.snd.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top H.one hQ
  have hd := H.top.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top H.one hR
  have ht := hc.hasProductFlavour H
  have e₁ := trianglePaths_fst (i := i) (J i j) (J j l) (J i l) hjl
  have e₂ := trianglePaths_snd (l := l) (J i j) (J j l) (J i l) hij
  have e₃ := trianglePaths_top (i := i) (l := l) (J i j) (J j l) (J i l)
  have e := hc.productBoundary_eq_zero H (by norm_num) ENNReal.ofNat_ne_top (by rwa [e₁])
    (by rwa [e₂]) (by rwa [e₃])
  rw [e₁, e₂, e₃] at e
  rw [restrictCoeff_rightProduct_ofBlock, restrictCoeff_rightProduct_ofBlock]
  exact (areHomotopicCoefficients_cornerSum_sub ha.neg hb hd.neg ht e h).areEquivariantlyHomotopic
    ha hd (ht.cornerSum _) (ht.cornerSum _) (convolve_cornerSum_comm hb ht e hv)
    (convolve_cornerSum_comm hb ht e hv')

/-- The product of two top generators is a cycle. -/
theorem levelDifferential_topProduct
    (H : IsProductSetting D m .minus .minus .minus (torsionGenerators D m i j)
      (torsionGenerators D m j l) (torsionGenerators D m i l))
    {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K)
    (hP : Δ.IsRegularPath 3 i j hij (J i j)) (hQ : Δ.IsRegularPath 3 j l hjl (J j l))
    (hR : Δ.IsRegularPath 3 i l hil (J i l)) {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t)
    (hu : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) u) :
    levelDifferential (restrictCoeff (discs m (J i l)) (torsionGenerators D m i l)
      (torsionGenerators D m i l)) (Iic 0) (levelMap (restrictCoeff (rightProduct m K u)
        (torsionGenerators D m i j) (torsionGenerators D m i l)) (Iic 0)
          (torsionPart m t)) = 0 := by
  have := (D.pair i l hil).finite_generator
  have hF := hasFlavour_rightProduct hK hu H
  have hφ := isUpperMap_rightProduct (m := m) (f := .minus) (S₁ := torsionGenerators D m i j)
    (S₃ := torsionGenerators D m i l) hij hjl hK hu hQ
  refine (shiftDown (ZMod 2) _).injective ?_
  rw [shiftDown_levelDifferential (H.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H.one
    hR), shiftDown_levelMap (hF.finite (by simp [Flavour.minus])) hF.neg, map_zero]
  refine (LinearMap.congr_fun (hφ.areHomotopicAt H hP hR hφ).1.2 _).symm.trans ?_
  rw [LinearMap.comp_apply, pathDifferential_lowTop H.one H.fst hP ht, map_zero]

section Upper

variable {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator i l)} {S₃ : Set (D.Generator i o)}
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
  {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂ × f.levels →₀ ZMod 2)}
  {φ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
include H₁ H₂ H₃ H₄ htors hmem

/-- **Composites of two changes of the upper circles** are the products with the product of the two
top generators. -/
theorem comp_upper_product {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
    (hJ : IsRegularQuadruple Δ hij hjl hlo hil hjo hio J K₁ K₂ K₃ K₄)
    {t : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) t)
    (hu : IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) (J l o) u)
    (e : AreHomotopicCoefficients f (restrictCoeff (discs m (J i j)) S₁ S₁)
      (restrictCoeff (discs m (J i o)) S₃ S₃)
      (restrictCoeff (rightProduct m K₄ (levelMap (rightProduct m K₃ u) (Iic 0) t)) S₁ S₃)
      (restrictCoeff (convolve (rightProduct m K₁ t) (rightProduct m K₂ u)) S₁ S₃))
    (hφ : IsUpperMap Δ m f hjl (J i j) (J i l) φ) (hφ' : IsUpperMap Δ m f hlo (J i l) (J i o) φ') :
    AreHomotopicAt m (J i j) (J i o) (φ' ∘ₗ φ) (levelMap (restrictCoeff (rightProduct m K₄
      (ofBlock _ _ (levelMap (restrictCoeff (rightProduct m K₃ u) (torsionGenerators D m j l)
        (torsionGenerators D m j o)) (Iic 0) (torsionPart m t)))) S₁ S₃) f.levels) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair i o hio).finite_generator
  have hA := isUpperMap_rightProduct (S₁ := S₁) (S₃ := S₂) (f := f) hij hjl hJ.ijl ht hJ.jl
  have hB := isUpperMap_rightProduct (S₁ := S₂) (S₃ := S₃) (f := f) hil hlo hJ.ilo hu hJ.lo
  have fA := hasFlavour_rightProduct hJ.ijl ht H₁
  have fB := hasFlavour_rightProduct hJ.ilo hu H₂
  have hv := levelDifferential_topProduct H₃ hJ.jlo hJ.jl hJ.lo hJ.jo ht hu
  have hC := (areHomotopicAt_rightProduct H₄ hJ.ijo hJ.ij hJ.jo hJ.io hv hv (by simp)).1
  refine ((hφ'.areHomotopicAt H₂ hJ.il hJ.io hB).comp (hφ.areHomotopicAt H₁ hJ.ij hJ.il hA)).trans
    ⟨(hB.areHomotopicAt H₂ hJ.il hJ.io hB).1.comp (hA.areHomotopicAt H₁ hJ.ij hJ.il hA).1, hC, ?_⟩
  rw [levelMap_rightProduct_eq H₃ htors hJ.jlo ht hu] at e
  rw [fA.levelMap_comp fB, convolve_restrictCoeff_of_mem fun x hx p v hv _ _ hn hn' => by
    obtain ⟨y, hy, ψ⟩ := exists_class_of_rightProduct_ne_zero
      (mem_torsionGenerators_of_isTopGenerator ht) hn
    obtain ⟨z, hz, ψ'⟩ := exists_class_of_rightProduct_ne_zero
      (mem_torsionGenerators_of_isTopGenerator hu) hn'
    exact hmem x hx p v hv y hy z hz ψ ψ']
  exact e.symm.exists_sub_eq (hasFlavour_rightProduct_ofBlock H₄ hJ.ijo)
    (H₁.fst.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H₁.one hJ.ij)
    (H₂.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H₁.one hJ.io)

/-- **Composites of two changes of the upper circles** whose product is a top generator. -/
theorem comp_upper_of_homotopic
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
    (hunit : HasTopImage Δ m hjl hlo hjo) (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ'' : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hφ'' : IsUpperMap Δ m f hjo P V φ'') : AreHomotopicAt m P V (φ' ∘ₗ φ) φ'' := by
  obtain ⟨Q₁, Q₃, t, w, _, hQ₁, hQ₃, ht, hw, ⟨Q₂, u, -, hQ₂, hu, -⟩, -⟩ := id hunit
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo P R V Q₁ Q₂ Q₃
  obtain ⟨K₃, hK₃⟩ := exists_regularFamily hQ₁ hQ₂ hQ₃
  obtain ⟨K₁, hK₁⟩ := exists_regularFamily hP hQ₁ hR
  obtain ⟨K₂, hK₂⟩ := exists_regularFamily hR hQ₂ hV
  obtain ⟨K₄, hK₄⟩ := exists_regularFamily hP hQ₃ hV
  have hJ : IsRegularQuadruple Δ hij hjl hlo hil hjo hio J K₁ K₂ K₃ K₄ :=
    ⟨hP, hQ₁, hQ₂, hR, hQ₃, hV, hK₁, hK₂, hK₃, hK₄⟩
  obtain ⟨hv, hvw⟩ := hunit.rightProduct_sub_mem_range H₃ hQ₁ hQ₂ hQ₃ hK₃ ht hu hw
  exact (comp_upper_product H₁ H₂ H₃ H₄ htors hmem hJ ht hu (he hJ ht hu) hφ hφ').trans
    (IsUpperMap.areHomotopicAt_of_sub_mem_range H₄ hK₄ hP hQ₃ hV hw hv hvw hφ'')

end Upper

/-- **Changes of the lower and of the upper circles commute.** -/
theorem comp_comm_of_homotopic {S₁ : Set (D.Generator j l)} {S₂ : Set (D.Generator i l)}
    {S₂' : Set (D.Generator j o)} {S₃ : Set (D.Generator i o)}
    (H₁ : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₁ S₂)
    (H₂ : IsProductSetting D m f .minus f S₂ (torsionGenerators D m l o) S₃)
    (H₃ : IsProductSetting D m f .minus f S₁ (torsionGenerators D m l o) S₂')
    (H₄ : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂' S₃)
    (he : ∀ {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
      {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
      {u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2},
      IsRegularQuadruple Δ hij hjl hlo hil hjo hio J K₁ K₂ K₃ K₄ →
      IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t →
      IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) (J l o) u →
      AreHomotopicCoefficients f (restrictCoeff (discs m (J j l)) S₁ S₁)
        (restrictCoeff (discs m (J i o)) S₃ S₃)
        (restrictCoeff (convolve (leftProduct m K₁ t) (rightProduct m K₂ u)) S₁ S₃)
        (restrictCoeff (convolve (rightProduct m K₃ u) (leftProduct m K₄ t)) S₁ S₃))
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
    AreHomotopicAt m R V (ψ' ∘ₗ φ) (φ' ∘ₗ ψ) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair l o hlo).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  obtain ⟨Q₁, hQ₁⟩ := exists_regularPath Δ hij
  obtain ⟨Q₂, hQ₂⟩ := exists_regularPath Δ hlo
  obtain ⟨t, ht⟩ := ht hQ₁
  obtain ⟨u, hu⟩ := hu hQ₂
  obtain ⟨J, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    exists_quadruplePaths hij hjl hlo hil hjo Q₁ P' V R Q₂ P
  obtain ⟨K₁, hK₁⟩ := exists_regularFamily hQ₁ hR hP'
  obtain ⟨K₂, hK₂⟩ := exists_regularFamily hP' hQ₂ hV
  obtain ⟨K₃, hK₃⟩ := exists_regularFamily hR hQ₂ hP
  obtain ⟨K₄, hK₄⟩ := exists_regularFamily hQ₁ hP hV
  have mt := mem_torsionGenerators_of_isTopGenerator ht
  have mu := mem_torsionGenerators_of_isTopGenerator hu
  have e := he ⟨hQ₁, hR, hQ₂, hP', hP, hV, hK₁, hK₂, hK₃, hK₄⟩ ht hu
  have hA := isLowerMap_leftProduct (S₂ := S₁) (S₃ := S₂) (f := f) hij hjl hK₁ ht hQ₁
  have hB := isUpperMap_rightProduct (S₁ := S₂) (S₃ := S₃) (f := f) hil hlo hK₂ hu hQ₂
  have hA' := isUpperMap_rightProduct (S₁ := S₁) (S₃ := S₂') (f := f) hjl hlo hK₃ hu hQ₂
  have hB' := isLowerMap_leftProduct (S₂ := S₂') (S₃ := S₃) (f := f) hij hjo hK₄ ht hQ₁
  have fA := hasFlavour_leftProduct hK₁ ht H₁
  have fB := hasFlavour_rightProduct hK₂ hu H₂
  have fA' := hasFlavour_rightProduct hK₃ hu H₃
  have fB' := hasFlavour_leftProduct hK₄ ht H₄
  have key : AreHomotopicAt m (J j l) (J i o)
      (levelMap (restrictCoeff (rightProduct m K₂ u) S₂ S₃) f.levels ∘ₗ
        levelMap (restrictCoeff (leftProduct m K₁ t) S₁ S₂) f.levels)
      (levelMap (restrictCoeff (leftProduct m K₄ t) S₂' S₃) f.levels ∘ₗ
        levelMap (restrictCoeff (rightProduct m K₃ u) S₁ S₂') f.levels) := by
    refine ⟨(hB.areHomotopicAt H₂ hP' hV hB).1.comp (hA.areHomotopicAt H₁ hR hP' hA).1,
      (hB'.areHomotopicAt H₄ hP hV hB').1.comp (hA'.areHomotopicAt H₃ hR hP hA').1, ?_⟩
    have r : convolve (restrictCoeff (rightProduct m K₃ u) S₁ S₂')
        (restrictCoeff (leftProduct m K₄ t) S₂' S₃) =
          restrictCoeff (convolve (rightProduct m K₃ u) (leftProduct m K₄ t)) S₁ S₃ :=
      convolve_restrictCoeff_of_mem fun y hy p v hv _ _ hn hn' => by
        obtain ⟨z, hz, ψ⟩ := exists_class_of_rightProduct_ne_zero mu hn
        obtain ⟨x, hx, ψ'⟩ := exists_class_of_leftProduct_ne_zero mt hn'
        exact hmem' y hy p v hv x hx z hz ψ ψ'
    have fC := fA'.convolve fB'
    rw [r] at fC
    rw [fA.levelMap_comp fB, fA'.levelMap_comp fB', r,
      convolve_restrictCoeff_of_mem fun y hy p v hv _ _ hn hn' => by
        obtain ⟨x, hx, ψ⟩ := exists_class_of_leftProduct_ne_zero mt hn
        obtain ⟨z, hz, ψ'⟩ := exists_class_of_rightProduct_ne_zero mu hn'
        exact hmem y hy p v hv x hx z hz ψ ψ']
    exact e.exists_sub_eq fC (H₁.snd.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H₁.one hR)
      (H₂.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top H₁.one hV)
  exact ((hψ'.areHomotopicAt H₂ hP' hV hB).comp (hφ.areHomotopicAt H₁ hR hP' hA)).trans
    (key.trans ((hB'.areHomotopicAt H₄ hP hV hφ').comp (hA'.areHomotopicAt H₃ hR hP hψ)))

end FurtherProofs.FloerNaturality
