import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.Lasagna.Decomposition.ImmersionComparison
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HomeomorphPullbackMFDeriv
import Canon.Manifold.ModelChange

/-!
# The image of an embedded submanifold

A submanifold can be given by an embedding of a manifold or by its image, a subset that has a smooth
structure for which the inclusion is an embedding.  The tangent spaces of the subset do not depend
on this structure.

## Main results

* `Published3.exists_isEmbeddedSubmanifold_range`: the image is a submanifold.
* `Published3.exists_isEmbeddedSubmanifold_model`: the model may be changed.
* `Published3.range_mfderiv_le`: the tangent spaces depend on the image only.
* `Published3.finrank_eq_of_range_eq`, `Published3.transverse_of_range_eq`: so do the dimension and
  transversality.
-/

open Function Set Topology
open scoped Manifold ContDiff

namespace Published3

variable {E EA EB H HA HB : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace H] [TopologicalSpace HA] [TopologicalSpace HB] {IA : ModelWithCorners ℝ EA HA}
  {IB : ModelWithCorners ℝ EB HB} {I : ModelWithCorners ℝ E H} {M A B : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace A] [ChartedSpace HA A]
  [IsManifold IA ∞ A] [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- A smooth embedding in Mathlib's sense is an embedded submanifold. -/
theorem isEmbeddedSubmanifold_of_isSmoothEmbedding {a : A → M}
    (ha : Manifold.IsSmoothEmbedding IA I ∞ a) : Manifold.IsEmbeddedSubmanifold IA I a :=
  ⟨ha.isEmbedding, ha.isImmersion.contMDiff,
    fun x => (ha.isImmersion.isImmersionAt x).mfderiv_injective (by simp)⟩

/-- A manifold is a submanifold of itself. -/
theorem isEmbeddedSubmanifold_id : Manifold.IsEmbeddedSubmanifold I I (id : M → M) :=
  ⟨.id, contMDiff_id, fun _ => mfderiv_id (I := I) (M := M) ▸ injective_id⟩

/-- A point is a submanifold of dimension zero. -/
theorem isEmbeddedSubmanifold_point (p : M) :
    Manifold.IsEmbeddedSubmanifold (𝓡 0) I fun _ : EuclideanSpace ℝ (Fin 0) => p :=
  ⟨.of_subsingleton _, contMDiff_const,
    fun _ => injective_of_subsingleton (α := EuclideanSpace ℝ (Fin 0)) _⟩

/-- The first factor of a product, at a point of the second one, is a submanifold. -/
theorem isEmbeddedSubmanifold_prodMkLeft (y : B) :
    Manifold.IsEmbeddedSubmanifold IA (IA.prod IB) fun x : A => (x, y) :=
  ⟨isEmbedding_prodMkLeft y, contMDiff_id.prodMk contMDiff_const, fun _ => by
    rw [mfderiv_prod_left]
    exact LinearMap.inl_injective⟩

/-- The second factor of a product, at a point of the first one, is a submanifold. -/
theorem isEmbeddedSubmanifold_prodMkRight (x : A) :
    Manifold.IsEmbeddedSubmanifold IB (IA.prod IB) fun y : B => (x, y) :=
  ⟨isEmbedding_prodMkRight x, contMDiff_const.prodMk contMDiff_id, fun _ => by
    rw [mfderiv_prod_right]
    exact LinearMap.inr_injective⟩

omit [IsManifold I ∞ M] [IsManifold IA ∞ A] [IsManifold IB ∞ B] in
/-- Transversality is symmetric. -/
theorem transverse_symm {a : A → M} {b : B → M} (h : Manifold.Transverse IA IB I a b) :
    Manifold.Transverse IB IA I b a := by
  rw [FurtherTheory.transverse_iff_range_sup_eq_top] at h ⊢
  exact fun y x hyx => (sup_comm _ _).trans (h x y hyx.symm)

omit [IsManifold IB ∞ B] in
/-- A submanifold of full dimension is transverse to every map. -/
theorem transverse_of_finrank_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ EA] {a : A → M}
    (ha : Manifold.IsEmbeddedSubmanifold IA I a) (h : Module.finrank ℝ EA = Module.finrank ℝ E)
    (b : B → M) : Manifold.Transverse IA IB I a b := by
  rw [FurtherTheory.transverse_iff_range_sup_eq_top]
  intro x y _
  rw [LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1
    (ha.injective_mfderiv x)), top_sup_eq]

/-- **The image of an embedded submanifold** has a smooth structure for which its inclusion is an
embedding; corresponding points have the same differential and are boundary points together. -/
theorem exists_isEmbeddedSubmanifold_range {a : A → M}
    (ha : Manifold.IsEmbeddedSubmanifold IA I a) :
    ∃ (_ : ChartedSpace HA (range a)) (_ : IsManifold IA ∞ (range a)),
      Manifold.IsEmbeddedSubmanifold IA I (Subtype.val : range a → M) ∧
        ∀ x : A, (IA.IsBoundaryPoint (rangeFactorization a x) ↔ IA.IsBoundaryPoint x) ∧
          (mfderiv IA I (Subtype.val : range a → M) (rangeFactorization a x) : EA →L[ℝ] E) =
            mfderiv IA I a x := by
  let e : range a ≃ₜ A := ha.isEmbedding.toHomeomorph.symm
  have he (x : A) : e (rangeFactorization a x) = x := ha.isEmbedding.toHomeomorph.symm_apply_apply x
  let _ := e.chartedSpacePullback (H := HA)
  have := e.isManifold_pullback IA ∞
  have hd (p : range a) : (mfderiv IA I (Subtype.val : range a → M) p : EA →L[ℝ] E) =
      mfderiv IA I a (e p) :=
    e.mfderiv_comp_pullback IA I Subtype.val p
      ((ha.contMDiff (e p)).mdifferentiableAt (by simp) : MDifferentiableAt IA I a (e p))
  refine ⟨_, this, ⟨IsEmbedding.subtypeVal, ?_, fun p => ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · have h : (Subtype.val : range a → M) = a ∘ e :=
      funext fun p => congrArg Subtype.val (e.symm_apply_apply p).symm
    rw [h]
    exact ha.contMDiff.comp (e.contMDiff_pullback IA ∞)
  · have h := ha.injective_mfderiv (e p)
    rw [← hd] at h
    exact h
  · have h : IA.IsBoundaryPoint (rangeFactorization a x) ↔
      IA.IsBoundaryPoint (e (rangeFactorization a x)) := Iff.rfl
    rw [h, he]
  · rw [hd, he]

/-- **Change of the model.** An embedded submanifold without boundary has a smooth structure with
any other model without boundary of the same dimension, and it is still embedded. -/
theorem exists_isEmbeddedSubmanifold_model [IA.Boundaryless] [IB.Boundaryless] (L : EA ≃L[ℝ] EB)
    {a : A → M} (ha : Manifold.IsEmbeddedSubmanifold IA I a) :
    ∃ (_ : ChartedSpace HB A) (_ : IsManifold IB ∞ A), Manifold.IsEmbeddedSubmanifold IB I a := by
  let ψ :=
    ((IA.toHomeomorph.trans L.toHomeomorph).trans IB.toHomeomorph.symm).toOpenPartialHomeomorph
  have hψ : ContMDiffOn IA IB ∞ ψ ψ.source :=
    Manifold.contMDiffOn_of_model_eq ψ.continuousOn L.contDiff.contDiffOn (subset_univ _)
      fun _ _ => IB.right_inv (by simp [IB.range_eq_univ])
  have hψ' : ContMDiffOn IB IA ∞ ψ.symm ψ.target :=
    Manifold.contMDiffOn_of_model_eq ψ.continuousOn_symm L.symm.contDiff.contDiffOn (subset_univ _)
      fun _ _ => IA.right_inv (by simp [IA.range_eq_univ])
  have h (x : A) : chartAt HA x x ∈ ψ.source := mem_univ _
  have := Manifold.ModelChange.isManifold IA IB hψ hψ' A h
  let e := Manifold.ModelChange.homeomorph ψ A h
  obtain ⟨h₁, h₂⟩ := Manifold.ModelChange.contMDiff_equiv IA IB hψ hψ' A h
  let c : ChartedSpace HB A := e.chartedSpacePullback
  have hc : IsManifold IB ∞ A := e.isManifold_pullback IB ∞
  have h₃ : ContMDiff IB IA ∞ (id : A → A) := (h₂.comp (e.contMDiff_pullback IB ∞) :)
  have h₄ : ContMDiff IA IB ∞ (id : A → A) := ((e.contMDiff_pullback_symm IB ∞).comp h₁ :)
  refine ⟨c, hc, ha.isEmbedding, ha.contMDiff.comp h₃, fun x => ?_⟩
  have hd₃ : MDifferentiableAt IB IA (id : A → A) x := (h₃ x).mdifferentiableAt (by simp)
  have hd₄ : MDifferentiableAt IA IB (id : A → A) x := (h₄ x).mdifferentiableAt (by simp)
  have h₅ : mfderiv IB I a x = (mfderiv IA I a x).comp (mfderiv IB IA id x) :=
    mfderiv_comp x ((ha.contMDiff x).mdifferentiableAt (by simp)) hd₃
  have h₆ : (mfderiv IA IB id x).comp (mfderiv IB IA id x) = .id ℝ _ :=
    (mfderiv_comp x hd₄ hd₃).symm.trans (mfderiv_id (I := IB))
  rw [h₅]
  exact (ha.injective_mfderiv x).comp (LeftInverse.injective fun v => congr($h₆ v))

/-- **Tangent spaces depend on the image only.** If the image of one embedded submanifold lies in
that of another one, then its tangent space at a point lies in that of the other one. -/
theorem range_mfderiv_le [FiniteDimensional ℝ E] [FiniteDimensional ℝ EB] {a : A → M} {b : B → M}
    (ha : Manifold.IsEmbeddedSubmanifold IA I a) (hb : Manifold.IsEmbeddedSubmanifold IB I b)
    (h : range a ⊆ range b) {x : A} {y : B} (hxy : a x = b y) :
    LinearMap.range (show EA →L[ℝ] E from mfderiv IA I a x).toLinearMap ≤
      LinearMap.range (show EB →L[ℝ] E from mfderiv IB I b y).toLinearMap := by
  choose φ hφ using fun x => h (mem_range_self x)
  obtain rfl : φ x = y := hb.isEmbedding.injective ((hφ x).trans hxy)
  have hc : Continuous φ := hb.isEmbedding.continuous_iff.2 (by
    rw [show b ∘ φ = a from funext hφ]
    exact ha.isEmbedding.continuous)
  have hd := (Manifold.mdifferentiableAt_of_comp_eventuallyEq hc.continuousAt
    ((hb.contMDiff _).mdifferentiableAt (by simp)) ((ha.contMDiff x).mdifferentiableAt (by simp))
    (hb.injective_mfderiv _) (.of_forall hφ)).2
  rintro _ ⟨v, rfl⟩
  exact ⟨_, hd v⟩

/-- **The dimension is determined by the image**: two embedded submanifolds with the same nonempty
image have the same dimension. -/
theorem finrank_eq_of_range_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ EA]
    [FiniteDimensional ℝ EB] [Nonempty A] {a : A → M} {b : B → M}
    (ha : Manifold.IsEmbeddedSubmanifold IA I a) (hb : Manifold.IsEmbeddedSubmanifold IB I b)
    (h : range a = range b) : Module.finrank ℝ EA = Module.finrank ℝ EB := by
  obtain ⟨x⟩ := ‹Nonempty A›
  obtain ⟨y, hy⟩ := h.le (mem_range_self x)
  have h1 := (range_mfderiv_le ha hb h.le hy.symm).antisymm (range_mfderiv_le hb ha h.ge hy)
  exact (LinearMap.finrank_range_of_inj (ha.injective_mfderiv x)).symm.trans
    (congr(Module.finrank ℝ $h1).trans (LinearMap.finrank_range_of_inj (hb.injective_mfderiv y)))

/-- **Transversality depends on the images only.** Embedded submanifolds with the images of two
transverse ones are transverse. -/
theorem transverse_of_range_eq {EA' EB' HA' HB' A' B' : Type*} [NormedAddCommGroup EA']
    [NormedSpace ℝ EA'] [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HA']
    [TopologicalSpace HB'] {IA' : ModelWithCorners ℝ EA' HA'} {IB' : ModelWithCorners ℝ EB' HB'}
    [TopologicalSpace A'] [ChartedSpace HA' A'] [IsManifold IA' ∞ A'] [TopologicalSpace B']
    [ChartedSpace HB' B'] [IsManifold IB' ∞ B'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ EA']
    [FiniteDimensional ℝ EB'] {a : A → M} {b : B → M} {a' : A' → M} {b' : B' → M}
    (ha : Manifold.IsEmbeddedSubmanifold IA I a) (hb : Manifold.IsEmbeddedSubmanifold IB I b)
    (ha' : Manifold.IsEmbeddedSubmanifold IA' I a') (hb' : Manifold.IsEmbeddedSubmanifold IB' I b')
    (hA : range a = range a') (hB : range b = range b') (h : Manifold.Transverse IA IB I a b) :
    Manifold.Transverse IA' IB' I a' b' := by
  rw [FurtherTheory.transverse_iff_range_sup_eq_top] at h ⊢
  intro x' y' hxy
  obtain ⟨x, hx⟩ := hA.ge (mem_range_self x')
  obtain ⟨y, hy⟩ := hB.ge (mem_range_self y')
  rw [eq_top_iff, ← h x y (hx.trans (hxy.trans hy.symm))]
  exact sup_le_sup (range_mfderiv_le ha ha' hA.le hx) (range_mfderiv_le hb hb' hB.le hy)

/-- The images of two transverse submanifolds, the first of which is properly embedded and the
second of which is closed, have smooth structures with the same properties for the inclusions. -/
theorem exists_structures_range {a : A → M} {b : B → M} (ha : Manifold.IsEmbeddedSubmanifold IA I a)
    (ha' : a ⁻¹' I.boundary M = IA.boundary A) (hb : Manifold.IsEmbeddedSubmanifold IB I b)
    (hb' : IB.boundary B = ∅) (h : Manifold.Transverse IA IB I a b) :
    ∃ (_ : ChartedSpace HA (range a)) (_ : IsManifold IA ∞ (range a))
      (_ : ChartedSpace HB (range b)) (_ : IsManifold IB ∞ (range b)),
      Manifold.IsEmbeddedSubmanifold IA I (Subtype.val : range a → M) ∧
        Manifold.IsEmbeddedSubmanifold IB I (Subtype.val : range b → M) ∧
          Subtype.val ⁻¹' I.boundary M = IA.boundary (range a) ∧ IB.boundary (range b) = ∅ ∧
            Manifold.Transverse IA IB I (Subtype.val : range a → M)
              (Subtype.val : range b → M) := by
  obtain ⟨_, _, hA, hA'⟩ := exists_isEmbeddedSubmanifold_range ha
  obtain ⟨_, _, hB, hB'⟩ := exists_isEmbeddedSubmanifold_range hb
  refine ⟨‹_›, ‹_›, ‹_›, ‹_›, hA, hB, ?_, eq_empty_of_forall_notMem ?_, ?_⟩
  · refine Set.ext (rangeFactorization_surjective.forall.2 fun x => ?_)
    exact (Set.ext_iff.1 ha' x).trans (hA' x).1.symm
  · exact rangeFactorization_surjective.forall.2 fun y hy => hb'.subset ((hB' y).1.1 hy)
  · rw [FurtherTheory.transverse_iff_range_sup_eq_top] at h ⊢
    refine rangeFactorization_surjective.forall.2 fun x =>
      rangeFactorization_surjective.forall.2 fun y hxy => ?_
    have h1 := h x y hxy
    rw [← (hA' x).2, ← (hB' y).2] at h1
    exact h1

end Published3
