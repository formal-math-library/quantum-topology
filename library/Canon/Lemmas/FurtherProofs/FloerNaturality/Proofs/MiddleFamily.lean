/-
The map of a product of two cycles in the corner is the composite of two maps.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.CornerMaps
import Canon.Lemmas.FloerAnalysis.Flavours.SpinBlocks
import Canon.Lemmas.FurtherProofs.FloerNaturality.HomotopicCoefficients

/-!
# A family of circles in the middle

For four families of circles let `t` and `u` be cycles of the second and the third pair.  The map
`x ↦ x · (t · u)` is homotopic to `x ↦ (x · t) · u`, on sets of generators that are closed under
classes, in every flavour in which the associator acts.  The composite does not involve the path and
the family of structures that belong to the product `t · u`.  So maps with homologous cycles of this
form in the corner do not depend on these choices (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 8.16).

## Main results

* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_product`: a product in the corner.
-/

open Set HeegaardFloer FloerAnalysis FloerTheory.TriangleEdges
open FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (convolve IsSummable RespectsBlock restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l o : Fin N} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {m : Fin D.k} {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {H : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ → ZMod 2}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l) (hjo : j ≠ o) (hio : i ≠ o)
  (hH : IsAssociator m J K₁ K₂ K₃ K₄ H) (hK₁ : Δ.IsRegularFamily p J i j l K₁)
  (hK₂ : Δ.IsRegularFamily p J i l o K₂) (hK₃ : Δ.IsRegularFamily p J j l o K₃)
  (hK₄ : Δ.IsRegularFamily p J i j o K₄) {f : Flavour} {S : Set (D.Generator i j)}
  {S' : Set (D.Generator i o)}

include hij hjl hlo hil hjo hio hH hK₁ hK₂ hK₃ hK₄

/-- **A product of two cycles in the corner** gives the composite of the maps of the two, up to
homotopy. -/
theorem areHomotopicCoefficients_product (hS : RespectsBlock (discs m (J i j)) S S)
    (hS' : RespectsBlock (discs m (J i o)) S' S') (t : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (u : D.Generator l o × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (ht : ∀ y' (k : ℤ), k ≤ 0 → t.sum (fun y r => r * discs m (J j l) y.1 y' ((y.2 : ℤ) - k)) = 0)
    (hu : ∀ z' (k : ℤ), k ≤ 0 → u.sum (fun z r => r * discs m (J l o) z.1 z' ((z.2 : ℤ) - k)) = 0)
    (hs : ∀ y ∈ t.support, ∀ q, {n | rightProduct m K₃ u y.1 q n ≠ 0}.Finite)
    (hanti : ∀ x ∈ S, ∀ y ∈ t.support, ∀ z ∈ u.support, ∀ v ∈ S',
      HasRectangleAntichain x y.1 z.1 v)
    (hfin : (-1 : ℤ) ∈ f.levels → ∀ x ∈ S, ∀ y ∈ t.support, ∀ z ∈ u.support, ∀ v ∈ S',
      {n | H x y.1 z.1 v n ≠ 0}.Finite) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J i j)) S S)
      (restrictCoeff (discs m (J i o)) S' S')
      (restrictCoeff (rightProduct m K₄ (levelMap (rightProduct m K₃ u) (Iic 0) t)) S S')
      (restrictCoeff (convolve (rightProduct m K₁ t) (rightProduct m K₂ u)) S S') := by
  classical
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair l o hlo).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  refine areHomotopicCoefficients_restrict (h := cornersSum t u H) hS hS' ?_ fun x hx v hv n => ?_
  · refine HasFlavour.cornerSum (t := fun (x : S) y (v : S') => cornerSum
      (fun (x : S) z (v : S') => H x y z v) u x v) t (fun x y v n hn => cornerSum_of_neg
        (fun x z v n hn => hH.of_neg x.1 y z v.1 hn) u x v hn) fun hm x v y hy => ?_
    exact (HasFlavour.cornerSum (f := f) (t := fun (x : S) z (v : S') => H x y.1 z v) u
      (fun x z v n hn => hH.of_neg x.1 y.1 z v.1 hn)
      fun hm x v z hz => hfin hm x x.2 y hy z hz v v.2).finite hm x v
  · let c : D.Generator j l → D.Generator l o → D.Generator j o → ℤ → ZMod 2 := fun y z q =>
      if ∃ k, (y, k) ∈ t.support then triangles m K₃ y z q else 0
    have hc : ∀ y ∈ t.support, ∀ z q, c y.1 z q = triangles m K₃ y.1 z q := fun y hy z q =>
      if_pos ⟨y.2, hy⟩
    have hcs : ∀ y ∈ t.support, cornerSum c u y.1 = rightProduct m K₃ u y.1 := fun y hy => by
      funext q n
      simp only [cornerSum, hc y hy]
    have h := convolve_corners_assoc (c₁ := fun x y p => triangles m K₁ x y p)
      (c₂ := fun p z v => triangles m K₂ p z v) (c₃ := c) (c₄ := fun x q v => triangles m K₄ x q v)
      (H := H) (dA := discs m (J i j)) (dB := discs m (J j l)) (dC := discs m (J l o))
      (dV := discs m (J i o)) t u (fun x y v n => triangles_of_neg hK₁ m x y v)
      (fun x y v n => triangles_of_neg hK₂ m x y v) (fun y z q n hn => ?_)
      (fun x y v n => triangles_of_neg hK₄ m x y v) (fun x y z v n => hH.of_neg x y z v)
      (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
      (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
      (FlavourLevels.isSummable_of_finite (fun y q => ?_) _) ht hu (x := x) (v := v)
      (fun y hy z hz n => ?_) n
    · rw [levelMap_congr hcs] at h
      rw [← h]
      ring
    · simp only [c]
      split_ifs
      exacts [triangles_of_neg hK₃ m y z q hn, rfl]
    · by_cases hy : ∃ k, (y, k) ∈ t.support
      · obtain ⟨k, hk⟩ := hy
        rw [hcs (y, k) hk]
        exact hs (y, k) hk q
      · have h0 : ∀ z, c y z q = 0 := fun z => if_neg hy
        simp [cornerSum, h0]
    · refine Eq.trans ?_ (hH.assoc x y.1 z.1 v (hanti x hx y hy z hz v hv) n)
      simp only [convolve, hc y hy]

end FurtherProofs.FloerNaturality
