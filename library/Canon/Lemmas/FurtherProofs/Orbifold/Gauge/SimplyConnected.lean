/-
Flat bundles over quotients of simply connected manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PrimitiveAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Mean
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stabilizer

/-!
# Flat bundles over quotients of simply connected manifolds

Let an orbifold be the quotient of a simply connected manifold by finitely many moves.  Closed
one-forms with values in a flat bundle have primitives on the manifold, and their means are
primitives over the orbifold.  If the moves have a common fixed point, all flat connections of a
bundle of quaternion algebras are gauge equivalent.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_gradient_eq_of_simplyConnected`: primitives.
* `FurtherProofs.Orbifold.QuaternionBundle.isGaugeEquivalent_of_curvature_eq_zero`: flat
  connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [SimplyConnectedSpace (Cover I X)] {n : ℕ}
  {T : MetricFrame I X n} {s : Finset (Move I X)}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {a : X → PiLp 2 fun _ : Fin n => V}

/-- Primitives on the manifold over the orbifold. -/
private theorem exists_gradient_eq_comp_proj (hF : ∀ i j x, F.curvatureMap i j x = 0)
    (ha : F.forms.IsSmooth a) (hd : ∀ i j x, F.extDeriv a i j x = 0) (y : Cover I X) (v : V) :
    ∃ w, F.cover.IsSmooth w ∧ F.cover.gradient w = a ∘ proj ∧ w y = v := by
  have : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H (Cover I X)
  obtain ⟨u, hu, huy⟩ := InstantonKnot.MetricBundle.exists_isPrimitiveAlong (F := F.cover)
    (a := a ∘ proj) ha continuous_id
    (fun x => .of_forall fun z i j => (F.curvatureMap_proj i j z).symm.trans (hF i j _))
    (fun x => .of_forall fun z i j =>
      (congrFun (extDeriv_comp_proj ha i j) z).symm.trans (hd i j _)) y v
  obtain ⟨w, hw, hwu⟩ := hu.exists_section IsOpenMap.id fun x z h => congrArg u h
  exact ⟨w, InstantonKnot.MetricBundle.isSmooth_iff.2 fun z => (hw z).1, funext fun z => (hw z).2,
    (hwu y).trans huy⟩

omit [I.Boundaryless] [SimplyConnectedSpace (Cover I X)] in
private theorem card_ne_zero (hs : IsUniformized (univ : Set (Cover I X)) s) (y : Cover I X) :
    (s.card : ℝ) ≠ 0 := by
  obtain ⟨m, hm, -⟩ := hs.surjOn (mem_univ y) ⟨mem_univ y, rfl⟩
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)

/-- **Closed one-forms have primitives.** -/
theorem exists_gradient_eq_of_simplyConnected (hs : IsUniformized (univ : Set (Cover I X)) s)
    (hF : ∀ i j x, F.curvatureMap i j x = 0) (ha : F.forms.IsSmooth a)
    (hd : ∀ i j x, F.extDeriv a i j x = 0) : ∃ f, F.IsSmooth f ∧ F.gradient f = a := by
  have y : Cover I X := Nonempty.some inferInstance
  obtain ⟨w, hw, hwa, -⟩ := exists_gradient_eq_comp_proj hF ha hd y 0
  refine ⟨F.mean s w, isSmooth_mean hs hw, ?_⟩
  rw [gradient_mean hs hw, hwa]
  refine (eq_mean (F := F.forms) hs ha ha fun u _ => ?_).symm
  have h {m} (hm : m ∈ s) : (a ∘ proj) (move m u) = a (proj u) :=
    congrArg a (proj_move m (hs.subset_source hm (mem_univ u)))
  rw [Finset.sum_congr rfl fun _ => h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (card_ne_zero hs u)]

end MetricBundle

/-- **Flat connections** over a quotient with a fixed point are gauge equivalent. -/
theorem QuaternionBundle.isGaugeEquivalent_of_curvature_eq_zero [ConnectedSpace X]
    (hs : IsUniformized (univ : Set (Cover I X)) s) {x : X} (hx : ∀ m ∈ s, move m (lift x) = lift x)
    {F : QuaternionBundle T} {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hA' : ∀ i j x, F.curvature A i j x = 0)
    (hB' : ∀ i j x, F.curvature B i j x = 0) : F.IsGaugeEquivalent A B := by
  set D := F.between hA hB
  obtain ⟨w, hw, hw0, hw1⟩ := MetricBundle.exists_gradient_eq_comp_proj (F := D) (a := 0)
    (fun i j x => ContinuousLinearMap.ext fun p => by simp [D, curvatureMap_between, hA', hB'])
    MetricBundle.isSmooth_zero (fun i j x => by
      have h (i : Fin n) : D.forms.deriv i 0 x = 0 :=
        MetricBundle.deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport])
      simp [MetricBundle.extDeriv, h]) (lift x) 1
  have h1 := MetricBundle.isSmooth_mean hs hw
  have h2 : D.gradient (D.mean s w) = 0 := by
    rw [MetricBundle.gradient_mean hs hw, hw0]
    exact map_zero _
  have h3 : D.mean s w x = 1 := by
    have h4 {m} (hm : m ∈ s) : D.along m w (lift x) = 1 := by
      have h5 (k) (y : Cover I X) : D.cover.turn k y 1 = 1 := F.onCover.turn_one k y
      rw [MetricBundle.along, hx m hm, hw1, h5, LinearIsometryEquiv.symm_apply_eq, h5]
    rw [MetricBundle.mean_apply, Finset.sum_congr rfl fun _ => h4, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (MetricBundle.card_ne_zero hs (lift x))]
  have h4 (z : X) : ‖D.mean s w z‖ = 1 := by
    rw [MetricBundle.norm_eq_of_deriv_eq_zero (F := D) isOpen_univ isPreconnected_univ
      (fun z _ => h1.isDiffAt z) (fun z _ i => congrArg (· i) (congrFun h2 z)) (mem_univ z)
        (mem_univ x), h3, norm_one]
  refine ⟨D.mean s w, ⟨h1, h4⟩, funext fun z => PiLp.ext fun i => sub_eq_zero.1 ?_⟩
  rw [gaugeTransform_sub_apply (norm_ne_zero_iff.1 (by simp [h4])), ← gradient_between hA hB, h2]
  exact mul_zero _

end FurtherProofs.Orbifold
