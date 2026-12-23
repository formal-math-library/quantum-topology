/-
Metrics and connections over orbifolds which are prescribed along whole disjoint pieces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed

/-!
# Metrics and connections which are prescribed along whole pieces

Let a bundle over an orbifold agree with others along disjoint open pieces, and let its metric and
its connection already be theirs near the edges of the pieces.  Then there are a metric and a
connection on it which are those of the others on the whole pieces, and which do not change near
their edges and off the pieces.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_isIdentification_of_restrOpen`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {n : ℕ}

/-- A bundle may be replaced by another one which is the same on the image of an identification. -/
theorem MetricBundle.IsIdentification.trans_ofSet {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {T T₁ : MetricFrame I X n}
    {F' : MetricBundle T' V} {F : MetricBundle T V} {F₁ : MetricBundle T₁ V}
    {j : OpenPartialHomeomorph X' X} (h : F'.IsIdentification F j) {D : Set X} {hD : IsOpen D}
    (h' : F.IsIdentification F₁ (.ofSet D hD)) (hj : j.target ⊆ D) : F'.IsIdentification F₁ j :=
  (h.trans h').of_eqOnSource
    ⟨Subset.antisymm (fun _ hx => ⟨hx, hj (j.map_source hx)⟩) fun _ hx => hx.1, fun _ _ => rfl⟩

variable [I.Boundaryless] [T2Space X] [I'.Boundaryless] {T : MetricFrame I X n}
  {F : QuaternionBundle T}

/-- **Metrics and connections which are prescribed along whole disjoint pieces.**  They are already
so near the edges of the pieces. -/
theorem QuaternionBundle.exists_forall_isIdentification_of_restrOpen {κ : Type*} [Finite κ]
    {Y : κ → Type*} [∀ k, TopologicalSpace (Y k)] [∀ k, OrbifoldSpace I' (Y k)]
    {T' : ∀ k, MetricFrame I' (Y k) n} {F' : ∀ k, QuaternionBundle (T' k)}
    {j : ∀ k, OpenPartialHomeomorph (Y k) X}
    (hj : ∀ k, (F' k).AgreesAlong F.toMetricBundle (j k))
    (hd : Pairwise (onFun Disjoint fun k => (j k).target)) {D : κ → Set X}
    (hD : ∀ k, IsOpen (D k)) (hjD : ∀ k, (j k).target ∪ D k = univ) {s : ∀ k, Set (Y k)}
    (hs : ∀ k, IsOpen (s k)) (h : ∀ k, (F' k).toMetricBundle.IsIdentification F.toMetricBundle
      ((j k).restrOpen (s k) (hs k))) (hsD : ∀ k, ∀ x ∈ (j k).source, j k x ∈ D k → x ∈ s k) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁),
      (∀ k, (F' k).toMetricBundle.IsIdentification F₁.toMetricBundle (j k)) ∧
        F.toMetricBundle.IsIdentification F₁.toMetricBundle
          (.ofSet (⋂ k, D k) (isOpen_iInter_of_finite hD)) := by
  classical
  have := Fintype.ofFinite κ
  have hjk {k l : κ} (hkl : k ≠ l) : (j k).target ⊆ D l := fun y hy =>
    ((hjD l).ge (mem_univ y)).resolve_left (disjoint_left.1 (hd hkl) hy)
  suffices H : ∀ A : Finset κ, ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁),
      F.AgreesAlong F₁.toMetricBundle (.refl X) ∧
        (∀ k ∈ A, (F' k).toMetricBundle.IsIdentification F₁.toMetricBundle (j k)) ∧
          F.toMetricBundle.IsIdentification F₁.toMetricBundle
            (.ofSet (⋂ k ∈ A, D k) (isOpen_biInter_finset fun k _ => hD k)) by
    obtain ⟨T₁, F₁, -, h1, h2⟩ := H Finset.univ
    exact ⟨T₁, F₁, fun k => h1 k (Finset.mem_univ k),
      h2.of_eqOnSource ⟨by simp, fun _ _ => rfl⟩⟩
  intro A
  induction A using Finset.cons_induction with
  | empty => exact ⟨T, F, .refl _, fun k hk => absurd hk (Finset.notMem_empty k),
      F.toMetricBundle.isIdentification_ofSet _⟩
  | cons l A hl ih =>
    obtain ⟨T₀, F₀, h0, hA, h1⟩ := ih
    have hkl {k : κ} (hk : k ∈ A) : k ≠ l := fun h => hl (h ▸ hk)
    have h2 := (hj l).trans h0
    rw [OpenPartialHomeomorph.trans_refl] at h2
    obtain ⟨T₁, F₁, h3, h4, h5⟩ := exists_isIdentification_of_restrOpen h2.isPositive h2.isCovered
      (hD l) (hjD l) (hs l) ((h l).trans_ofSet h1 fun y hy =>
        mem_iInter₂.2 fun k hk => hjk (hkl hk).symm hy.1) (hsD l)
    refine ⟨T₁, F₁, ?_, fun k hk => ?_, (h1.trans h5).of_eqOnSource ?_⟩
    · simpa only [OpenPartialHomeomorph.trans_refl] using
        h0.trans (j := .refl X) ⟨h3.1.symm, h3.2⟩
    · rcases Finset.mem_cons.1 hk with rfl | hk
      · exact h4
      · exact (hA k hk).trans_ofSet h5 (hjk (hkl hk))
    · rw [OpenPartialHomeomorph.ofSet_trans_ofSet]
      exact ⟨by simp [inter_comm], fun _ _ => rfl⟩

end FurtherProofs.Orbifold
