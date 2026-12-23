/-
Associativity of products in torsion corners of an admissible multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.HomogeneousHomotopies
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionProducts

/-!
# Rectangles with torsion corners

Let four families of circles of an admissible multi-diagram be given, of which each three have only
rational relations that come from pairs.  Then the products of torsion generators with top
generators in two corners are associative up to homotopy, in every flavour (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.16).
Admissibility gives a homotopy in one flavour, and its part of degree one acts in each.

## Main results

* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_right_of_torsion`: the last corners.
* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_outer_of_torsion`: the outer corners.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality.Associativity
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.FlavourLevels (convolve restrictCoeff IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {i j l o : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o}
  {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o} {J : Fin N → Fin N → D.PathOn}
  {K₁ K₂ K₃ K₄ : D.FamilyOn} (hJ : IsRegularQuadruple Δ hij hjl hlo hil hjo hio J K₁ K₂ K₃ K₄)
  (hk : D.k = 1) (hD : D.IsAdmissible) (r₁ : HaveFamilyRelations hk m i j l)
  (r₂ : HaveFamilyRelations hk m i l o) (r₃ : HaveFamilyRelations hk m j l o)
  (r₄ : HaveFamilyRelations hk m i j o)
include hJ hD r₁ r₂ r₃ r₄

/-- **Top generators in the last corners.** -/
theorem areHomotopicCoefficients_right_of_torsion
    (hjo' : ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o, ∀ q,
      Nonempty (D.TriClass y z q) → q ∈ torsionGenerators D m j o)
    (hil' : ∀ x ∈ torsionGenerators D m i j, ∀ p, ∀ v ∈ torsionGenerators D m i o,
      ∀ y ∈ torsionGenerators D m j l, ∀ z ∈ torsionGenerators D m l o,
        Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) → p ∈ torsionGenerators D m i l)
    {t : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) t)
    (hu : IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) (J l o) u) :
    AreHomotopicCoefficients f
      (restrictCoeff (discs m (J i j)) (torsionGenerators D m i j) (torsionGenerators D m i j))
      (restrictCoeff (discs m (J i o)) (torsionGenerators D m i o) (torsionGenerators D m i o))
      (restrictCoeff (rightProduct m K₄ (levelMap (rightProduct m K₃ u) (Iic 0) t))
        (torsionGenerators D m i j) (torsionGenerators D m i o))
      (restrictCoeff (convolve (rightProduct m K₁ t) (rightProduct m K₂ u))
        (torsionGenerators D m i j) (torsionGenerators D m i o)) := by
  obtain ⟨Ms, h⟩ := exists_isGradingFamily
  obtain ⟨g, hg⟩ := exists_hasTorsionDegree h hk hjl ht
  obtain ⟨g', hg'⟩ := exists_hasTorsionDegree h hk hlo hu
  have he := injective_vec hij hjl hlo hil hjo hio
  obtain ⟨H, hH⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio hJ.ij hJ.il hJ.io hJ.jl
    hJ.jo hJ.lo hJ.ijl hJ.ilo hJ.jlo hJ.ijo
  have hn : 2 ≤ 4 := by norm_num
  have mt := mem_torsionGenerators_of_isTopGenerator ht
  have mu := mem_torsionGenerators_of_isTopGenerator hu
  have hC := fun {a b : Fin N} (hab : a ≠ b) => isClassClosed_torsionGenerators m hab
  have H₃ := isProductSetting_of_pairRelations hk m hjl hlo hjo r₃ hD (hC hjl) (hC hlo) (hC hjo)
    subset_rfl subset_rfl subset_rfl .minus .minus .minus
  have e := areHomotopicCoefficients_product (D := D.face _ he hn) (f := .plus)
    (Δ := Δ.face _ he hn) (i := 0) (j := 1) (l := 2) (o := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hH hJ.ijl hJ.ilo hJ.jlo hJ.ijo
    (respectsBlock_discs hij (hC hij) m (J i j)) (respectsBlock_discs hio (hC hio) m (J i o)) t u
    (sum_discs_of_isTopGenerator H₃.fst hk hJ.jl ht)
    (sum_discs_of_isTopGenerator H₃.snd hk hJ.lo hu)
    (fun y hy q => finite_setOf_cornerSum_ne_zero u (fun y z q n => triangles_of_neg hJ.jlo m y z q)
      fun z hz => finite_triangles_of_isProductSetting H₃ (by simp [Flavour.minus]) hJ.jlo
        (mt y hy) (mu z hz) (hjo' _ (mt y hy) _ (mu z hz)) q)
    (fun x _ y _ z _ v _ => hasRectangleAntichain_of_isAdmissible (D := D.face _ he hn)
      (i := 0) (j := 1) (l := 2) (o := 3) (isAdmissible_face hD he hn) (by decide) (by decide)
      (by decide) (by decide) x y.1 z.1 v) (by simp [Flavour.plus])
  refine e.of_shiftsDegrees (δ := fun x => modelDegree Ms (D.pair i j hij) x.1 +
      (g + (g' - D.d / 2) - D.d / 2)) (δ' := fun v => modelDegree Ms (D.pair i o hio) v.1 + 0)
    (shiftsDegrees_discs h hk hij subset_rfl _ _) (shiftsDegrees_discs h hk hio subset_rfl _ _)
    (shiftsDegrees_rightProduct h hk hij hjo hio r₄ (hasTorsionDegree_product h hk hjl hlo hjo r₃ hg
      hg' hjo' K₃) subset_rfl subset_rfl K₄ (zero_add _).symm) ?_
  rw [← convolve_restrictCoeff_of_mem (S₂ := torsionGenerators D m i l)]
  · exact (shiftsDegrees_rightProduct h hk hij hjl hil r₁ hg subset_rfl subset_rfl K₁
      (c' := g' - D.d / 2) (by ring)).convolve (shiftsDegrees_rightProduct h hk hil hlo hio r₂ hg'
        subset_rfl subset_rfl K₂ (zero_add _).symm)
  · exact fun x hx p v hv _ _ hn hn' => by
      obtain ⟨y, hy, ψ⟩ := exists_class_of_rightProduct_ne_zero mt hn
      obtain ⟨z, hz, ψ'⟩ := exists_class_of_rightProduct_ne_zero mu hn'
      exact hil' x hx p v hv y hy z hz ψ ψ'

/-- **Top generators in the first and in the last corner.** -/
theorem areHomotopicCoefficients_outer_of_torsion
    (hil' : ∀ y ∈ torsionGenerators D m j l, ∀ p, ∀ v ∈ torsionGenerators D m i o,
      ∀ x ∈ torsionGenerators D m i j, ∀ z ∈ torsionGenerators D m l o,
        Nonempty (D.TriClass x y p) → Nonempty (D.TriClass p z v) → p ∈ torsionGenerators D m i l)
    (hjo' : ∀ y ∈ torsionGenerators D m j l, ∀ p, ∀ v ∈ torsionGenerators D m i o,
      ∀ x ∈ torsionGenerators D m i j, ∀ z ∈ torsionGenerators D m l o,
        Nonempty (D.TriClass y z p) → Nonempty (D.TriClass x p v) → p ∈ torsionGenerators D m j o)
    {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t)
    (hu : IsTopGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) (J l o) u) :
    AreHomotopicCoefficients f
      (restrictCoeff (discs m (J j l)) (torsionGenerators D m j l) (torsionGenerators D m j l))
      (restrictCoeff (discs m (J i o)) (torsionGenerators D m i o) (torsionGenerators D m i o))
      (restrictCoeff (convolve (leftProduct m K₁ t) (rightProduct m K₂ u))
        (torsionGenerators D m j l) (torsionGenerators D m i o))
      (restrictCoeff (convolve (rightProduct m K₃ u) (leftProduct m K₄ t))
        (torsionGenerators D m j l) (torsionGenerators D m i o)) := by
  obtain ⟨Ms, h⟩ := exists_isGradingFamily
  obtain ⟨g, hg⟩ := exists_hasTorsionDegree h hk hij ht
  obtain ⟨g', hg'⟩ := exists_hasTorsionDegree h hk hlo hu
  have he := injective_vec hij hjl hlo hil hjo hio
  obtain ⟨H, hH⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio hJ.ij hJ.il hJ.io hJ.jl
    hJ.jo hJ.lo hJ.ijl hJ.ilo hJ.jlo hJ.ijo
  have hn : 2 ≤ 4 := by norm_num
  have hC := fun {a b : Fin N} (hab : a ≠ b) => isClassClosed_torsionGenerators m hab
  have H₁ := isProductSetting_of_pairRelations hk m hij hjl hil r₁ hD (hC hij) (hC hjl) (hC hil)
    subset_rfl subset_rfl subset_rfl .minus .minus .minus
  have H₂ := isProductSetting_of_pairRelations hk m hil hlo hio r₂ hD (hC hil) (hC hlo) (hC hio)
    subset_rfl subset_rfl subset_rfl .minus .minus .minus
  have mt := mem_torsionGenerators_of_isTopGenerator ht
  have mu := mem_torsionGenerators_of_isTopGenerator hu
  have e := areHomotopicCoefficients_outer (D := D.face _ he hn) (f := .plus)
    (Δ := Δ.face _ he hn) (i := 0) (j := 1) (l := 2) (o := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hH hJ.ijl hJ.ilo hJ.jlo hJ.ijo
    (respectsBlock_discs hjl (hC hjl) m (J j l)) (respectsBlock_discs hio (hC hio) m (J i o)) t u
    (sum_discs_of_isTopGenerator H₁.fst hk hJ.ij ht)
    (sum_discs_of_isTopGenerator H₂.snd hk hJ.lo hu)
    (fun y _ x _ z _ v _ => hasRectangleAntichain_of_isAdmissible (D := D.face _ he hn)
      (i := 0) (j := 1) (l := 2) (o := 3) (isAdmissible_face hD he hn) (by decide) (by decide)
      (by decide) (by decide) x.1 y z.1 v) (by simp [Flavour.plus])
  refine e.of_shiftsDegrees (δ := fun y => modelDegree Ms (D.pair j l hjl) y.1 +
      (g + g' - D.d)) (δ' := fun v => modelDegree Ms (D.pair i o hio) v.1 + 0)
    (shiftsDegrees_discs h hk hjl subset_rfl _ _) (shiftsDegrees_discs h hk hio subset_rfl _ _)
    ?_ ?_
  · rw [← convolve_restrictCoeff_of_mem (S₂ := torsionGenerators D m i l)]
    · exact (shiftsDegrees_leftProduct h hk hij hjl hil r₁ hg subset_rfl subset_rfl K₁
        (c' := g' - D.d / 2) (by ring)).convolve (shiftsDegrees_rightProduct h hk hil hlo hio r₂ hg'
          subset_rfl subset_rfl K₂ (zero_add _).symm)
    · exact fun y hy p v hv _ _ hn hn' => by
        obtain ⟨x, hx, ψ⟩ := exists_class_of_leftProduct_ne_zero mt hn
        obtain ⟨z, hz, ψ'⟩ := exists_class_of_rightProduct_ne_zero mu hn'
        exact hil' y hy p v hv x hx z hz ψ ψ'
  · rw [← convolve_restrictCoeff_of_mem (S₂ := torsionGenerators D m j o)]
    · exact (shiftsDegrees_rightProduct h hk hjl hlo hjo r₃ hg' subset_rfl subset_rfl K₃
        (c' := g - D.d / 2) (by ring)).convolve (shiftsDegrees_leftProduct h hk hij hjo hio r₄ hg
          subset_rfl subset_rfl K₄ (zero_add _).symm)
    · exact fun y hy p v hv _ _ hn hn' => by
        obtain ⟨z, hz, ψ⟩ := exists_class_of_rightProduct_ne_zero mu hn
        obtain ⟨x, hx, ψ'⟩ := exists_class_of_leftProduct_ne_zero mt hn'
        exact hjo' y hy p v hv x hx z hz ψ ψ'

end FurtherProofs.FloerNaturality
