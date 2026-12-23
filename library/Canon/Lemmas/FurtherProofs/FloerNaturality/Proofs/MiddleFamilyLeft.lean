/-
The map of a product of two cycles in the first corner is the composite of two maps.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.MiddleFamily

/-!
# A family of circles in the middle, from the left

For four families of circles let `t` and `u` be cycles of the first and the second pair.  The map
`z ↦ (t · u) · z` is homotopic to `z ↦ t · (u · z)`, on sets of generators that are closed under
classes, in every flavour in which the associator acts (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 8.16).

## Main results

* `FurtherProofs.FloerNaturality.areHomotopicCoefficients_product_left`: a product in the corner.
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
  (hK₄ : Δ.IsRegularFamily p J i j o K₄) {f : Flavour} {S : Set (D.Generator l o)}
  {S' : Set (D.Generator i o)}

include hij hjl hlo hil hjo hio hH hK₁ hK₂ hK₃ hK₄

/-- **A product of two cycles in the first corner** gives the composite of the maps of the two, up
to homotopy. -/
theorem areHomotopicCoefficients_product_left (hS : RespectsBlock (discs m (J l o)) S S)
    (hS' : RespectsBlock (discs m (J i o)) S' S') (t : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (u : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (ht : ∀ x' (k : ℤ), k ≤ 0 → t.sum (fun x r => r * discs m (J i j) x.1 x' ((x.2 : ℤ) - k)) = 0)
    (hu : ∀ y' (k : ℤ), k ≤ 0 → u.sum (fun y r => r * discs m (J j l) y.1 y' ((y.2 : ℤ) - k)) = 0)
    (hs : ∀ y ∈ u.support, ∀ q, {n | leftProduct m K₁ t y.1 q n ≠ 0}.Finite)
    (hanti : ∀ z ∈ S, ∀ x ∈ t.support, ∀ y ∈ u.support, ∀ v ∈ S',
      HasRectangleAntichain x.1 y.1 z v)
    (hfin : (-1 : ℤ) ∈ f.levels → ∀ z ∈ S, ∀ x ∈ t.support, ∀ y ∈ u.support, ∀ v ∈ S',
      {n | H x.1 y.1 z v n ≠ 0}.Finite) :
    AreHomotopicCoefficients f (restrictCoeff (discs m (J l o)) S S)
      (restrictCoeff (discs m (J i o)) S' S')
      (restrictCoeff (leftProduct m K₂ (levelMap (leftProduct m K₁ t) (Iic 0) u)) S S')
      (restrictCoeff (convolve (leftProduct m K₃ u) (leftProduct m K₄ t)) S S') := by
  classical
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair l o hlo).finite_generator
  have := (D.pair i l hil).finite_generator
  have := (D.pair j o hjo).finite_generator
  have := (D.pair i o hio).finite_generator
  refine areHomotopicCoefficients_restrict (h := cornersSum u t fun z y x v => H x y z v) hS hS' ?_
    fun z hz v hv n => ?_
  · refine HasFlavour.cornerSum (t := fun (z : S) y (v : S') => cornerSum
      (fun (z : S) x (v : S') => H x y z v) t z v) u (fun z y v n hn => cornerSum_of_neg
        (fun z x v n hn => hH.of_neg x y z v.1 hn) t z v hn) fun hm z v y hy => ?_
    exact (HasFlavour.cornerSum (f := f) (t := fun (z : S) x (v : S') => H x y.1 z v) t
      (fun z x v n hn => hH.of_neg x y.1 z v.1 hn)
      fun hm z v x hx => hfin hm z z.2 x hx y hy v v.2).finite hm z v
  · let c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2 := fun x y q =>
      if ∃ k, (y, k) ∈ u.support then triangles m K₁ x y q else 0
    have hc : ∀ y ∈ u.support, ∀ x q, c x y.1 q = triangles m K₁ x y.1 q := fun y hy x q =>
      if_pos ⟨y.2, hy⟩
    have hcs : ∀ y ∈ u.support,
        cornerSum (fun y x q => c x y q) t y.1 = leftProduct m K₁ t y.1 := fun y hy => by
      funext q n
      simp only [cornerSum, hc y hy]
    have h := convolve_first_corners_assoc (c₁ := c) (c₂ := fun p z v => triangles m K₂ p z v)
      (c₃ := fun y z q => triangles m K₃ y z q) (c₄ := fun x q v => triangles m K₄ x q v)
      (H := H) (dA := discs m (J i j)) (dB := discs m (J j l)) (dC := discs m (J l o))
      (dV := discs m (J i o)) u t (fun x y q n hn => ?_)
      (fun x y v n => triangles_of_neg hK₂ m x y v) (fun x y v n => triangles_of_neg hK₃ m x y v)
      (fun x y v n => triangles_of_neg hK₄ m x y v) (fun x y z v n => hH.of_neg x y z v)
      (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
      (fun x x' n => DiscLevels.count_of_neg x x') (fun x x' n => DiscLevels.count_of_neg x x')
      (FlavourLevels.isSummable_of_finite (fun y q => ?_) _) ht hu (z := z) (v := v)
      (fun x hx y hy n => ?_) n
    · rw [levelMap_congr hcs] at h
      rw [← h]
      ring
    · simp only [c]
      split_ifs
      exacts [triangles_of_neg hK₁ m x y q hn, rfl]
    · by_cases hy : ∃ k, (y, k) ∈ u.support
      · obtain ⟨k, hk⟩ := hy
        rw [hcs (y, k) hk]
        exact hs (y, k) hk q
      · have h0 : ∀ x, c x y q = 0 := fun x => if_neg hy
        simp [cornerSum, h0]
    · refine Eq.trans ?_ (hH.assoc x.1 y.1 z v (hanti z hz x hx y hy v hv) n)
      simp only [convolve, hc y hy]

end FurtherProofs.FloerNaturality
