import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# Independence of the path on one diagram

For a `Spin^c` structure for which a diagram is admissible, as the flavour requires, generic
paths have isomorphic homology over the field with two elements.  Over the integers the same map,
with each solution of the continuation equation weighted by a sign, gives the isomorphism for one
system of orientations as soon as the signed broken pairs over each class balance.  So the diagram
is matched with itself by the identity (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 4.1, p.52 and p.40).

## Main definitions

* `HeegaardFloer.HasBalancedContinuationSigns D hd or G`: the signs of the solutions.
-/

open scoped Manifold ContDiff Polynomial ENNReal

open Set FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Continuation

open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)

variable {D}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The levels of hat and `+` are bounded below. -/
theorem bddBelow_levels_of_neg_one_notMem {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) :
    BddBelow f.levels := by
  rcases f.levels_eq with h | h | h | h
  · exact h ▸ bddBelow_singleton
  · exact h ▸ bddBelow_Ici
  · exact absurd (show (-1 : ℤ) ∈ f.levels by rw [h]; exact mem_Iio.2 (by norm_num)) hf
  · exact absurd (show (-1 : ℤ) ∈ f.levels by rw [h]; trivial) hf

variable {f : Flavour}

omit [CompactSpace Y] in
/-- The signed count of disks at a drop of levels is the weighted count of discs. -/
theorem integralHomology_count_eq_weightCount (or : D.Orientations) (J : D.StructurePath)
    (hnn : ∀ (x y : D.Generator) (t : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 n → 0 ≤ n)
    (hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {x y : D.Generator} {n : ℤ}
    (hfin : Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n)) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J x.1 y.1
        (fun φ O => CoherentOrientation.diskSign or J φ O) n =
      DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun a b (t : Disc D.lower D.upper J a b) =>
          CoherentOrientation.diskSign or J t.1.1 t.2.1) D.basepoint x y n := by
  classical
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  rcases lt_or_ge n 0 with hn | hn
  · rw [DiscLevels.weightCount_of_neg hnn x y hn]
    exact if_pos hn
  unfold AnalyticDiagram.integralHomology.count
  rw [if_neg (not_lt.2 hn)]
  have hiff : ∀ φ : Cls D.lower D.upper x y,
      AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint φ n ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n := fun φ =>
    ⟨fun h => ⟨(h.1 1).2 rfl, (h.2 n).2 rfl⟩, fun h =>
      ⟨fun μ => ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique h'
        h.1, fun e => e ▸ h.1⟩,
        fun k => ⟨fun h' => (existsUnique_mult φ hz).unique h' h.2, fun e => e ▸ h.2⟩⟩⟩
  let e : (Σ φ : {φ : Cls D.lower D.upper x y //
        AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint φ n}, ↥(Orbits D.lower D.upper J φ.1)) ≃
      DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n :=
    { toFun := fun t => ⟨⟨⟨t.1.1, ((hiff _).1 t.1.2).1⟩, t.2⟩, ((hiff _).1 t.1.2).2⟩
      invFun := fun t => ⟨⟨t.1.1.1, (hiff _).2 ⟨t.1.1.2, t.2⟩⟩, t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := hfin
  have := Finite.of_equiv _ e.symm
  have := Fintype.ofFinite (Σ φ : {φ : Cls D.lower D.upper x y //
        AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint φ n}, ↥(Orbits D.lower D.upper J φ.1))
  unfold DiscLevels.weightCount DiscLevels.Counted
  rw [← finsum_comp_equiv e]
  conv_rhs => rw [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Σ φ : {φ : Cls D.lower D.upper
        x y // AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n},
            ↥(Orbits D.lower D.upper J φ.1))).image fun t => t.1.1)
      (g := fun t => t.1.1) fun t ht => Finset.mem_image_of_mem _ ht,
    finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun φ hφ => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hφ
    rw [if_pos t.1.2, ← finsum_set_coe_eq_finsum_mem,
      Finset.sum_subtype (p := fun t' => t'.1.1 = t.1.1) _ (by simp), ← finsum_eq_sum_of_fintype]
    let e' : ↥(Orbits D.lower D.upper J t.1.1) ≃ {t' : Σ φ : {φ : Cls D.lower D.upper x y //
        AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint φ n}, ↥(Orbits D.lower D.upper J φ.1) // t'.1.1 = t.1.1} :=
      Equiv.ofBijective (fun O => ⟨⟨t.1, O⟩, rfl⟩) ⟨fun O O' h => by simpa using h, by
        obtain ⟨⟨φ', hφ'⟩, O'⟩ := t
        rintro ⟨⟨⟨φ, hφ⟩, O⟩, h⟩
        obtain rfl : φ = φ' := h
        exact ⟨O, rfl⟩⟩
    rw [← finsum_comp_equiv e']
    exact finsum_congr fun O => rfl
  · intro φ hne
    rw [Function.mem_support] at hne
    split_ifs at hne with hφ
    · obtain ⟨O, hO, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hne
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨⟨φ, hφ⟩, O, hO⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd rfl hne

end FurtherProofs.DInvariant.HeegaardFloer
