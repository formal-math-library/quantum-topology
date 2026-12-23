/-
The family of connections that belongs to a universal bundle.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ConnectionFamily

/-!
# The family of connections of a universal bundle

Connections over the sets of an open cover of `N` and gauge transformations between them form a
smooth map to the space of irreducible connections modulo gauge transformations as soon as the gauge
transformations are the changes of frames of a smooth bundle over `N × M`.  This is then the
universal bundle of the family.

## Main definitions

* `InstantonFloer.Admissible.ConnectionFamily.ofBundle`: the family.

## Main results

* `InstantonFloer.Admissible.ConnectionFamily.baseSet_universalBundle_ofBundle`,
  `InstantonFloer.Admissible.ConnectionFamily.coordChange_universalBundle_ofBundle`: its universal
  bundle has the frames of the given one.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis.ConvexCharts GaugeAnalysis.Marking
open FurtherProofs.InstantonKnot.Official

noncomputable section

namespace InstantonFloer.Admissible.ConnectionFamily

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {ι : Type} {s : ι → Set N} (hs : ∀ a, IsOpen (s a)) (hN : ⋃ a, s a = univ)
  {B : ι → N → FrameOneForm A} (hB : ∀ a, ∀ t ∈ s a, P.IsIrreducible (B a t))
  (hB' : ∀ a i μ, ContMDiffOn (J.prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, End3) ∞
    (fun q : N × Coord 3 => B a q.1 i q.2 μ) (s a ×ˢ A.domain i))
  {u : ι → ι → N → FrameZeroForm A} (hu : ∀ a b, ∀ t ∈ s a ∩ s b,
    P.IsBundleIso P (u a b t) ∧ Carries (u a b t) (B a t) (B b t))
  (Z : VectorBundleCore ℝ (N × M) (EuclideanSpace ℝ (Fin 3)) (ι × A.Index))
  [Z.IsContMDiff (J.prod I) ∞] (hZ : ∀ a i, Z.baseSet (a, i) = s a ×ˢ (A.chart i '' A.domain i))
  (hZ' : ∀ a b, ∀ t ∈ s a ∩ s b, ∀ i j, ∀ x ∈ A.domain i, ∀ y ∈ A.domain j,
    A.chart i x = A.chart j y →
      Z.coordChange (a, i) (b, j) (t, A.chart i x) = P.transition i j x y * u a b t i x)

/-- The family of connections whose universal bundle is `Z`. -/
def ofBundle : ConnectionFamily J N P :=
  have hZ'' {a b t i x} (ht : t ∈ s a ∩ s b) (hx : x ∈ A.domain i) :
      u a b t i x = Z.coordChange (a, i) (b, i) (t, A.chart i x) := by
    rw [hZ' a b t ht i i x hx x hx rfl, P.transition_self i x (isRegularPoint_of_mem_domain hx),
      one_mul]
  have hmem {a t i x} (ht : t ∈ s a) (hx : x ∈ A.domain i) :
      (t, A.chart i x) ∈ Z.baseSet (a, i) := by
    rw [hZ]
    exact ⟨ht, mem_image_of_mem _ hx⟩
  { Index := ι
    baseSet := s
    isOpen_baseSet := hs
    indexAt := fun t => (mem_iUnion.1 (hN.ge (mem_univ t))).choose
    mem_baseSet_at := fun t => (mem_iUnion.1 (hN.ge (mem_univ t))).choose_spec
    connection := B
    isIrreducible := hB
    contMDiffOn_connection := hB'
    change := u
    isBundleIso_change := fun a b t ht => (hu a b t ht).1
    carries_change := fun a b t ht => (hu a b t ht).2
    contMDiffOn_change := fun a b i => by
      have h1 : ContMDiffOn (J.prod 𝓘(ℝ, Coord 3)) (J.prod I) ∞
          (fun q : N × Coord 3 => (q.1, A.chart i q.2)) ((s a ∩ s b) ×ˢ A.domain i) := fun q hq =>
        (contMDiffAt_fst.prodMk ((A.contMDiffAt_chart i q.2 hq.2
          (isRegularPoint_of_mem_domain hq.2).2).comp q contMDiffAt_snd)).contMDiffWithinAt
      refine ((Z.contMDiffOn_coordChange (J.prod I) (a, i) (b, i)).comp h1 fun q hq =>
        ⟨hmem hq.1.1 hq.2, hmem hq.1.2 hq.2⟩).congr fun q hq => hZ'' hq.1 hq.2
    change_self := fun a t ht i x hx => ContinuousLinearMap.ext fun v => by
      rw [hZ'' ⟨ht, ht⟩ hx]
      exact Z.coordChange_self _ _ (hmem ht hx) v
    change_comp := fun a b c t ht i x hx => ContinuousLinearMap.ext fun v => by
      rw [hZ'' ht.1 hx, hZ'' ⟨ht.1.2, ht.2⟩ hx, hZ'' ⟨ht.1.1, ht.2⟩ hx]
      exact Z.coordChange_comp _ _ _ _ ⟨⟨hmem ht.1.1 hx, hmem ht.1.2 hx⟩, hmem ht.2 hx⟩ v }

variable [IsManifold I ∞ M] (hA : ∀ i, Convex ℝ (A.domain i)) (k l : ι × A.Index)

/-- Its universal bundle has frames over the same sets as `Z`. -/
theorem baseSet_universalBundle_ofBundle :
    ((ofBundle hs hN hB hB' hu Z hZ hZ').universalBundle hA).baseSet k = Z.baseSet k :=
  (hZ k.1 k.2).symm

/-- Its universal bundle has the changes of frames of `Z`. -/
theorem coordChange_universalBundle_ofBundle {q : N × M} (hq : q ∈ Z.baseSet k ∩ Z.baseSet l) :
    ((ofBundle hs hN hB hB' hu Z hZ hZ').universalBundle hA).coordChange k l q =
      Z.coordChange k l q := by
  have hk := (hZ k.1 k.2).subset hq.1
  have hl := (hZ l.1 l.2).subset hq.2
  have h := hZ' k.1 l.1 q.1 ⟨hk.1, hl.1⟩ k.2 l.2 _ (inv_spec hk.2).1 _ (inv_spec hl.2).1
    ((inv_spec hk.2).2.trans (inv_spec hl.2).2.symm)
  rw [(inv_spec hk.2).2] at h
  exact h.symm

end InstantonFloer.Admissible.ConnectionFamily
