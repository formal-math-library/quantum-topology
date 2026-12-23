/-
Associativity of products in the first torsion corners of an admissible multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.HomogeneousHomotopies
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionProducts

/-!
# Rectangles with torsion corners, from the left

Let four families of circles of an admissible multi-diagram be given, of which each three have only
rational relations that come from pairs.  Then the products of torsion generators with top
generators in the first two corners are associative up to homotopy, in every flavour (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.16).

## Main results

* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_left_of_torsion`: the first corners.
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
  {K₁ K₂ K₃ K₄ : D.FamilyOn}

/-- **Top generators in the first corners.** -/
theorem areHomotopicCoefficients_left_of_torsion
    (hJ : IsRegularQuadruple Δ hij hjl hlo hil hjo hio J K₁ K₂ K₃ K₄)
    (hk : D.k = 1) (hD : D.IsAdmissible) (r₁ : HaveFamilyRelations hk m i j l)
    (r₂ : HaveFamilyRelations hk m i l o) (r₃ : HaveFamilyRelations hk m j l o)
    (r₄ : HaveFamilyRelations hk m i j o)
    (hil' : ∀ x ∈ torsionGenerators D m i j, ∀ y ∈ torsionGenerators D m j l, ∀ q,
      Nonempty (D.TriClass x y q) → q ∈ torsionGenerators D m i l)
    (hjo' : ∀ z ∈ torsionGenerators D m l o, ∀ p, ∀ v ∈ torsionGenerators D m i o,
      ∀ y ∈ torsionGenerators D m j l, ∀ x ∈ torsionGenerators D m i j,
        Nonempty (D.TriClass y z p) → Nonempty (D.TriClass x p v) → p ∈ torsionGenerators D m j o)
    {t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    {u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (ht : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) (J i j) t)
    (hu : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) u) :
    AreHomotopicCoefficients f
      (restrictCoeff (discs m (J l o)) (torsionGenerators D m l o) (torsionGenerators D m l o))
      (restrictCoeff (discs m (J i o)) (torsionGenerators D m i o) (torsionGenerators D m i o))
      (restrictCoeff (leftProduct m K₂ (levelMap (rightProduct m K₁ u) (Iic 0) t))
        (torsionGenerators D m l o) (torsionGenerators D m i o))
      (restrictCoeff (convolve (leftProduct m K₃ u) (leftProduct m K₄ t))
        (torsionGenerators D m l o) (torsionGenerators D m i o)) := by
  obtain ⟨Ms, h⟩ := exists_isGradingFamily
  obtain ⟨g, hg⟩ := exists_hasTorsionDegree h hk hij ht
  obtain ⟨g', hg'⟩ := exists_hasTorsionDegree h hk hjl hu
  have he := injective_vec hij hjl hlo hil hjo hio
  obtain ⟨H, hH⟩ := exists_isAssociator_face hk m hij hjl hlo hil hjo hio hJ.ij hJ.il hJ.io hJ.jl
    hJ.jo hJ.lo hJ.ijl hJ.ilo hJ.jlo hJ.ijo
  have hn : 2 ≤ 4 := by norm_num
  have mt := mem_torsionGenerators_of_isTopGenerator ht
  have mu := mem_torsionGenerators_of_isTopGenerator hu
  have hC := fun {a b : Fin N} (hab : a ≠ b) => isClassClosed_torsionGenerators m hab
  have H₁ := isProductSetting_of_pairRelations hk m hij hjl hil r₁ hD (hC hij) (hC hjl) (hC hil)
    subset_rfl subset_rfl subset_rfl .minus .minus .minus
  have hfin : ∀ x ∈ t.support, ∀ y ∈ u.support, ∀ q,
      {n | triangles m K₁ x.1 y.1 q n ≠ 0}.Finite := fun x hx y hy q =>
    finite_triangles_of_isProductSetting H₁ (by simp [Flavour.minus]) hJ.ijl (mt x hx) (mu y hy)
      (hil' _ (mt x hx) _ (mu y hy)) q
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have e := areHomotopicCoefficients_product_left (D := D.face _ he hn) (f := .plus)
    (Δ := Δ.face _ he hn) (i := 0) (j := 1) (l := 2) (o := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hH hJ.ijl hJ.ilo hJ.jlo hJ.ijo
    (respectsBlock_discs hlo (hC hlo) m (J l o)) (respectsBlock_discs hio (hC hio) m (J i o)) t u
    (sum_discs_of_isTopGenerator H₁.fst hk hJ.ij ht)
    (sum_discs_of_isTopGenerator H₁.snd hk hJ.jl hu)
    (fun y hy q => finite_setOf_cornerSum_ne_zero t (fun y x q n => triangles_of_neg hJ.ijl m x y q)
      fun x hx => hfin x hx y hy q)
    (fun z _ x _ y _ v _ => hasRectangleAntichain_of_isAdmissible (D := D.face _ he hn)
      (i := 0) (j := 1) (l := 2) (o := 3) (isAdmissible_face hD he hn) (by decide) (by decide)
      (by decide) (by decide) x.1 y.1 z v) (by simp [Flavour.plus])
  refine AreHomotopicCoefficients.of_shiftsDegrees
    (levelMap_cornerSum_swap (c := triangles m K₁) t u hfin ▸ e)
    (δ := fun z => modelDegree Ms (D.pair l o hlo) z.1 + (g + (g' - D.d / 2) - D.d / 2))
    (δ' := fun v => modelDegree Ms (D.pair i o hio) v.1 + 0)
    (shiftsDegrees_discs h hk hlo subset_rfl _ _) (shiftsDegrees_discs h hk hio subset_rfl _ _)
    (shiftsDegrees_leftProduct h hk hil hlo hio r₂ (hasTorsionDegree_product h hk hij hjl hil r₁ hg
      hg' hil' K₁) subset_rfl subset_rfl K₂ (zero_add _).symm) ?_
  rw [← convolve_restrictCoeff_of_mem (S₂ := torsionGenerators D m j o)]
  · exact (shiftsDegrees_leftProduct h hk hjl hlo hjo r₃ hg' subset_rfl subset_rfl K₃
      (c' := g - D.d / 2) (by ring)).convolve (shiftsDegrees_leftProduct h hk hij hjo hio r₄ hg
        subset_rfl subset_rfl K₄ (zero_add _).symm)
  · exact fun z hz p v hv _ _ hn hn' => by
      obtain ⟨y, hy, ψ⟩ := exists_class_of_leftProduct_ne_zero mu hn
      obtain ⟨x, hx, ψ'⟩ := exists_class_of_leftProduct_ne_zero mt hn'
      exact hjo' z hz p v hv y hy x hx ψ ψ'

end FurtherProofs.FloerNaturality
