/-
The coefficients of the differential of the Floer complex at a vertex.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex

/-!
# The differential at a vertex counts discs

The path of a vertex is generic and its diagram is admissible.  So there are finitely many
holomorphic discs of index one with a given multiplicity at the base point, and their number modulo
two is the coefficient of the differential (Ozsváth and Szabó, Section 4.1).

## Main result

* `FloerTheory.GenericPaths.exists_chainDifferential_single_eq_card`: the coefficients.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory.GenericPaths

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {J : D.StructurePath}
  {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- At a generic path finitely many discs of index one have a given multiplicity at the base point,
and the count is their number. -/
theorem finite_levelDisc_and_count_eq (hadm : D.IsAdmissibleFor f s)
    (hJ : J ∈ FloerAnalysis.GenericPaths D) (x y : D.spinGenerators s) (k : ℤ) :
    Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 k) ∧
      AnalyticBridge.count D J (D.spinGenerators s) x y k =
        (Nat.card (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 k) : ZMod 2) := by
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  by_cases hd : 0 < D.genus + 1 - 1
  · have h := levelInputs_of_mem hd hadm hJ
    refine ⟨h.finite _ x.2 _ y.2 k, ?_⟩
    rcases lt_or_ge k 0 with hk | hk
    · have : IsEmpty (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 k) :=
        ⟨fun t => hk.not_ge (h.nonneg _ _ _ ⟨_, t.1.2.2⟩ k t.2)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
      exact DiscLevels.count_of_neg _ _ hk
    · exact DiscLevels.levelCount_eq_natCard ha hb hab h.off hk (h.finite _ x.2 _ y.2 k)
  · have hsub : Subsingleton D.SymProduct := by
      have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
      exact SymmetricProductSpace.isQuotientMap_mk.surjective.subsingleton
    have : IsEmpty (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x.1 y.1 k) := ⟨fun t => by
      obtain ⟨u, ⟨-, hw, hφ, -⟩, -⟩ := t.1.2.2
      obtain ⟨c, c', hne⟩ :=
        GLUA.exists_ne_of_isMaslovIndex ha hb hab x.1.2 t.1.1.2 one_ne_zero hw hφ
      exact hne (Subsingleton.elim _ _)⟩
    exact ⟨inferInstance, by
      rw [Nat.card_of_isEmpty, Nat.cast_zero, count_eq_zero_of_genus_eq_zero hd]⟩

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **The differential at a vertex** sends `[x, i]` to the sum of the `#(M(φ) / ℝ) [y, i - n(φ)]`
over the classes `φ` of index one, where `n(φ)` is the multiplicity at the base point: the
coefficient of `[y, j]` is the number modulo two of the discs up to translation in the classes `φ`
from `x` to `y` with `n(φ) = i - j`, and there are finitely many of these. -/
theorem exists_chainDifferential_single_eq_card (n : FloerVertex X f s)
    (x y : n.diagram.spinGenerators s) (i j : f.levels) :
    ∃ F : Finset (Σ φ : WhitneyClass (torus (range ∘ n.diagram.lower))
        (torus (range ∘ n.diagram.upper)) (x.1.1 : n.diagram.SymProduct) y.1.1,
        ↥(unparametrizedModuli 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.path
          (torus (range ∘ n.diagram.lower)) (torus (range ∘ n.diagram.upper)) x.1.1 y.1.1 φ)),
      (∀ t, t ∈ F ↔ IsMaslovIndex (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) t.1 1 ∧
        IsClassMultiplicity (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
          n.diagram.basepoint t.1 (i - j)) ∧
      @Finsupp.lapply _ _ (ZMod 2) _ _ _ (y, j) (n.chainDifferential (Finsupp.single (x, i) 1)) =
        F.card := by
  classical
  have := AnalyticBridge.finite_generator n.diagram
  obtain ⟨hfin, hc⟩ := finite_levelDisc_and_count_eq n.isAdmissible n.mem_generic x y (i - j)
  have := Fintype.ofFinite (DiscLevels.LevelDisc n.diagram.lower n.diagram.upper
    n.diagram.basepoint n.path x.1 y.1 (i - j))
  have hinj : Function.Injective fun t : DiscLevels.LevelDisc n.diagram.lower n.diagram.upper
      n.diagram.basepoint n.path x.1 y.1 (i - j) => (⟨t.1.1.1, t.1.2⟩ : Σ φ : WhitneyClass _ _ _ _,
        ↥(unparametrizedModuli 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.path
          (torus (range ∘ n.diagram.lower)) (torus (range ∘ n.diagram.upper)) x.1.1 y.1.1 φ)) := by
    rintro ⟨⟨⟨φ, hφ⟩, u⟩, hu⟩ ⟨⟨⟨ψ, hψ⟩, v⟩, hv⟩ h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    cases eq_of_heq h
    rfl
  refine ⟨Finset.univ.map ⟨_, hinj⟩, fun t => ?_, ?_⟩
  · rw [Finset.mem_map]
    exact ⟨fun ⟨u, _, h⟩ => h ▸ ⟨u.1.1.2, u.2⟩,
      fun h => ⟨⟨⟨⟨t.1, h.1⟩, t.2⟩, h.2⟩, Finset.mem_univ _, rfl⟩⟩
  · rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card, ← hc]
    exact (levelMap_single_apply (isSummable_count n.isAdmissible n.mem_generic) x i 1 y j).trans
      (one_mul _)

end FloerTheory.GenericPaths
