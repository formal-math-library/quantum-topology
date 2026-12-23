/-
Regularity and index of paths of connections over some charts of a bifold atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.CriticalPoints
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.DecayingSections

/-!
# Regularity, index and the charts of an atlas

The linearised operator along a path of connections over some charts which cover is the restriction
of that over all charts.  So the one is onto exactly if the other is, and both have the same index.

## Main results

* `InstantonWeb.isRegular_part_iff`: regularity.
* `InstantonWeb.hasIndex_part_iff`: the index.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.WebProductCylinder FurtherProofs.Orbifold.Official

noncomputable section

/-- A linear map which is bijective on two subspaces and respects relations on them. -/
def GaugeAnalysis.RelationIso.ofBijOn {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {p : Submodule ℝ V} {q : Submodule ℝ V'} {R : V → V → Prop} {R' : V' → V' → Prop}
    (f : V →ₗ[ℝ] V') (hf : BijOn f p q) (h : ∀ u ∈ p, ∀ v ∈ p, R u v ↔ R' (f u) (f v)) :
    RelationIso (p : Set V) p R (q : Set V') q R' := by
  let e : p ≃ₗ[ℝ] q := LinearEquiv.ofBijective (f.restrict hf.mapsTo)
    ⟨fun u v e => Subtype.ext (hf.injOn u.2 v.2 (congrArg Subtype.val e)), fun v => by
      obtain ⟨u, hu, e⟩ := hf.surjOn v.2
      exact ⟨⟨u, hu⟩, Subtype.ext e⟩⟩
  have hg := (p.subtype ∘ₗ e.symm.toLinearMap).exists_extend
  have h1 : ∀ v (hv : v ∈ q), hg.choose v = e.symm ⟨v, hv⟩ := fun v hv =>
    LinearMap.congr_fun hg.choose_spec ⟨v, hv⟩
  have h2 : (∀ u ∈ p, f u ∈ q) ∧ ∀ v ∈ q, hg.choose v ∈ p :=
    ⟨hf.mapsTo, fun v hv => h1 v hv ▸ (e.symm ⟨v, hv⟩).2⟩
  have h3 : (∀ u ∈ p, hg.choose (f u) = u) ∧ ∀ v ∈ q, f (hg.choose v) = v :=
    ⟨fun u hu => (h1 _ (hf.mapsTo hu)).trans
      (congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)), fun v hv => (congrArg f (h1 v hv)).trans
        (congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩))⟩
  exact ⟨f, hg.choose, f, hg.choose, h2, h2, h3, h3, fun u hu v hv =>
    h u hu v (by rwa [Submodule.span_eq] at hv)⟩

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S} {ι : Type}
  {κ : ι → A.Index} {hκ : A.Covers κ} {hi : κ.Injective} {Q : BifoldBundle A}
  {B : ℝ → FrameOneForm A} (hB : ∀ t, Q.IsConnection (B t)) {L : SpinLift Q (U \ (S ∪ w))}
  {L' : SpinLift (Q.part hκ) (U \ (S ∪ w))}
  (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1) (π : Perturbation A U w)
  (g : BifoldMetric A) (ho : A.IsOriented)

include hB hL in
/-- The linearised operator restricts. -/
theorem linearizedOperator_part {u : ℝ → FramePair A}
    (hu : ∀ t, Q.IsZeroForm (u t).1 ∧ Q.IsOneForm (u t).2) :
    linearizedOperator (g.part hκ) (π.onAtlas (A.part hκ)) L' (fun t => B t ∘ κ) (partPath hκ u) =
      partPath hκ (linearizedOperator g π L B u) :=
  funext fun t => congrArg (_ + ·) (extendedHessian_part (hB t) hL π g (hu t).2 (u t).1)

include hB ho in
/-- The linearised operator maps decaying sections to paths of forms on the charts. -/
theorem exists_linearizedOperator_eq {u : ℝ → FramePair A} (hu : u ∈ cylinderSections Q) (t : ℝ) :
    ∃ v : FramePair A, Q.IsZeroForm v.1 ∧ Q.IsOneForm v.2 ∧ ∀ i, ∀ x ∈ A.domain i,
      v.1 i x = (linearizedOperator g π L B u t).1 i x ∧
        v.2 i x = (linearizedOperator g π L B u t).2 i x := by
  obtain ⟨v, hv, hv', h⟩ := exists_extendedHessian_eq (L := L) (hB t) π g ho (hu.1 t).2 (hu.1 t).1
  obtain ⟨h1, h2⟩ := (pairForms Q).add_mem (x := (fun i x => deriv (fun s => (u s).1 i x) t,
    fun i x μ => deriv (fun s => (u s).2 i x μ) t))
      ⟨isZeroForm_deriv (fun s => (hu.1 s).1) (fun i => (hu.2.1 i).1) t,
        isOneForm_deriv (fun s => (hu.1 s).2) (fun i => (hu.2.1 i).2) t⟩ ⟨hv, hv'⟩
  exact ⟨_, h1, h2, fun i x hx => ⟨congrArg (_ + ·) (h i x hx).1, congrArg (_ + ·) (h i x hx).2⟩⟩

include hB hL ho in
/-- Solutions of the linearised equation restrict to solutions and come from solutions. -/
theorem agreeOnCharts_part_iff {u v : ℝ → FramePair A} (hu : u ∈ cylinderSections Q)
    (hv : v ∈ cylinderSections Q) : AgreeOnCharts (linearizedOperator g π L B u) v ↔
      AgreeOnCharts (linearizedOperator (g.part hκ) (π.onAtlas (A.part hκ)) L' (fun t => B t ∘ κ)
        (partPath hκ u)) (partPath hκ v) := by
  rw [linearizedOperator_part hB hL π g hu.1]
  refine ⟨fun h t j x hx => h t (κ j) x hx, fun h t i x hx => ?_⟩
  obtain ⟨z, h1, h2, h3⟩ := exists_linearizedOperator_eq (L := L) hB π g ho hu t
  obtain ⟨h4, h5⟩ := (pairForms Q).sub_mem (x := z) ⟨h1, h2⟩ (hv.1 t)
  rw [← (h3 i x hx).1, ← (h3 i x hx).2]
  exact ⟨sub_eq_zero.1 (h4.eq_zero_of_part hκ fun j y hy _ => sub_eq_zero.2
    ((h3 _ y hy).1.trans (h t j y hy).1)), sub_eq_zero.1 (h5.eq_zero_of_part hκ fun j y hy _ =>
      sub_eq_zero.2 ((h3 _ y hy).2.trans (h t j y hy).2))⟩

include hB hL ho in
/-- Restriction is an isomorphism of the linearised equations. -/
def partIso : RelationIso (cylinderSections Q) (cylinderSections Q)
    (fun u v => AgreeOnCharts (linearizedOperator g π L B u) v)
    (cylinderSections (Q.part hκ)) (cylinderSections (Q.part hκ)) fun u v => AgreeOnCharts
      (linearizedOperator (g.part hκ) (π.onAtlas (A.part hκ)) L' (fun t => B t ∘ κ) u) v :=
  .ofBijOn (p := decayingSections Q) (q := decayingSections (Q.part hκ)) (partPath hκ)
    (bijOn_partPath hi (hB 0)) fun _ hu _ hv => agreeOnCharts_part_iff hB hL π g ho hu hv

include hB hL ho in
/-- **A path of connections is regular exactly if its restriction is.** -/
theorem isRegular_part_iff :
    IsRegular (g.part hκ) (π.onAtlas (A.part hκ)) L' (fun t => B t ∘ κ) ↔ IsRegular g π L B :=
  (partIso hB hL π g ho).onto_iff.symm

include hB hL ho in
/-- **A path of connections has the index of its restriction.** -/
theorem hasIndex_part_iff {d : ℤ} :
    HasIndex (g.part hκ) (π.onAtlas (A.part hκ)) L' (fun t => B t ∘ κ) d ↔ HasIndex g π L B d := by
  rw [hasIndex_path_iff, hasIndex_path_iff]
  exact (partIso hB hL π g ho).hasRelationIndex_iff.symm

end InstantonWeb
