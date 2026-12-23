/-
A multi-diagram and its data with another complex structure on the surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Pushforward
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedDiagram

/-!
# Multi-diagrams on marked surfaces

A multi-diagram can be read with every complex structure on its surface.  The marked points, the
open set and the area form of its data are carried along.

## Main definitions

* `FurtherProofs.FloerNaturality.markedMulti M X`: the multi-diagram on the marked surface `X`.
* `FurtherProofs.FloerNaturality.markedMultiData X Δ`: its data.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

section Tuples

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] (h : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {d : ℕ}

/-- A tuple lies in the image of a set when its preimage lies in the set. -/
theorem mk_mem_image_symmetricHomeomorph {V : Set (SymmetricProductSpace S d)} (q : Fin d → S') :
    SymmetricProductSpace.mk q ∈ symmetricHomeomorph h '' V ↔
      SymmetricProductSpace.mk (fun k => h.symm (q k)) ∈ V := by
  have hq : SymmetricProductSpace.mk q =
      symmetricHomeomorph h (SymmetricProductSpace.mk fun k => h.symm (q k)) :=
    (congrArg SymmetricProductSpace.mk (funext fun k => (h.apply_symm_apply (q k)).symm)).trans
      (symmetricMap_mk h _).symm
  rw [hq, (symmetricHomeomorph h).injective.mem_set_image]

/-- The torus of the image circles is the image of the torus. -/
theorem torus_image_symmetricHomeomorph (c : Fin d → Circle → S) :
    torus (range ∘ fun k => h ∘ c k) = symmetricHomeomorph h '' torus (range ∘ c) := by
  ext y
  obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
  rw [mk_mem_image_symmetricHomeomorph]
  constructor
  · rintro ⟨p, hp, hpq⟩
    refine ⟨fun k => h.symm (p k), fun k => ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hp k
      exact ⟨s, (h.symm_apply_apply _).symm.trans (congrArg h.symm hs)⟩
    · have h1 := congrArg (symmetricHomeomorph h).symm hpq
      exact (symmetricMap_mk h.symm p).symm.trans (h1.trans (symmetricMap_mk h.symm q))
  · rintro ⟨p, hp, hpq⟩
    refine ⟨fun k => h (p k), fun k => ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hp k
      exact ⟨s, congrArg h hs⟩
    · have h1 := congrArg (symmetricHomeomorph h) hpq
      refine (symmetricMap_mk h p).symm.trans (h1.trans ((symmetricMap_mk h _).trans ?_))
      exact congrArg SymmetricProductSpace.mk (funext fun k => h.apply_symm_apply (q k))

end Tuples

variable {N : ℕ} (M : MultiDiagram N) (X : MarkedSurface M.Surface)

/-- The multi-diagram `M` with the complex structure of the marked surface `X`. -/
abbrev markedMulti : MultiDiagram N :=
  imageDiagram M X.map X.isOrientationPreservingOn

/-- The first two families differ. -/
theorem zero_ne_one_index :
    (⟨0, zero_lt_two.trans_le M.two_le⟩ : Fin N) ≠ ⟨1, one_lt_two.trans_le M.two_le⟩ := by
  simp

variable {M} (Δ : MultiAnalyticData M)

/-- The Hermitian metric on the marked surface with the area form of the data. -/
def markedMetric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : X.Carrier => TangentSpace 𝓘(ℝ, ℂ) x :=
  (markedData (D := M.pair _ _ (zero_ne_one_index M)) X (Δ.pairData _ _ _)).metric

/-- It is Hermitian. -/
theorem isInvariantI_markedMetric : IsInvariantI (markedMetric X Δ) :=
  (markedData (D := M.pair _ _ (zero_ne_one_index M)) X
    (Δ.pairData _ _ _)).toNearlySymmetricData.metric_mul_I

/-- The conditions on the carried data, for two families. -/
theorem isNearlySymmetric_markedMulti (i j : Fin N)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : X.Carrier => TangentSpace 𝓘(ℝ, ℂ) x} (hg : IsInvariantI g) :
    IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ (markedMulti M X).curve i)
      (range ∘ (markedMulti M X).curve j) (X.map '' Δ.marked)
      (symmetricHomeomorph X.map '' Δ.nearDiagonal) g := by
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨hfin, hoff, hVo, hdiag, hB, -, -⟩ := (hJ i j).1
  have hdisj : ∀ i, Disjoint (symmetricHomeomorph X.map '' Δ.nearDiagonal)
      (torus (range ∘ (markedMulti M X).curve i)) := fun i => by
    rw [show torus (range ∘ (markedMulti M X).curve i) = _ from
      torus_image_symmetricHomeomorph X.map (M.curve i)]
    exact (disjoint_image_iff (symmetricHomeomorph X.map).injective).2
      ((Δ.disjoint_closure i).mono_left subset_closure)
  refine ⟨hfin.image _, ?_, (symmetricHomeomorph X.map).isOpenMap _ hVo, ?_, ?_,
    disjoint_union_right.2 ⟨hdisj i, hdisj j⟩, hg⟩
  · show Disjoint (X.map '' Δ.marked)
      (⋃ k, range (X.map ∘ M.curve i k) ∪ range (X.map ∘ M.curve j k))
    simp only [range_comp, ← image_union, ← image_iUnion]
    exact (disjoint_image_iff X.map.injective).2 hoff
  · rintro _ ⟨q, hq, rfl⟩
    exact (mk_mem_image_symmetricHomeomorph X.map q).2
      (hdiag ⟨_, fun hi => hq fun k l e => hi (congrArg X.map.symm e), rfl⟩)
  · rintro _ ⟨q, ⟨k, x, hx, hxk⟩, rfl⟩
    refine (mk_mem_image_symmetricHomeomorph X.map q).2 (hB ⟨_, ⟨k, ?_⟩, rfl⟩)
    rw [← hxk]
    exact (X.map.symm_apply_apply x).symm ▸ hx

/-- The data of the multi-diagram with the complex structure of the marked surface `X`: the same
marked points, open set and area form. -/
def markedMultiData : MultiAnalyticData (markedMulti M X) where
  marked := X.map '' Δ.marked
  nearDiagonal := symmetricHomeomorph X.map '' Δ.nearDiagonal
  metric := markedMetric X Δ
  exists_isNearlySymmetric :=
    ⟨complexStructure (SymmetricProductSpace X.Carrier M.d), fun i j =>
      have h := isNearlySymmetric_markedMulti X Δ i j (isInvariantI_markedMetric X Δ)
      ⟨h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 _⟩⟩
  meetsEveryRegion q hq := by
    obtain ⟨x, rfl⟩ := X.map.surjective q
    have hcurves : (⋃ i, ⋃ c, range (X.map ∘ M.curve i c)) =
        X.map '' ⋃ i, ⋃ c, range (M.curve i c) := by
      simp only [range_comp, ← image_iUnion]
    change X.map x ∉ ⋃ i, ⋃ c, range (X.map ∘ M.curve i c) at hq
    rw [hcurves, (show Injective ⇑X.map from X.map.injective).mem_set_image] at hq
    obtain ⟨z, hz, hzx⟩ := Δ.meetsEveryRegion x hq
    refine ⟨X.map z, mem_image_of_mem _ hz, ?_⟩
    show X.map z ∈ connectedComponentIn (⋃ i, ⋃ c, range (X.map ∘ M.curve i c))ᶜ (X.map x)
    rw [hcurves, ← image_compl_eq (f := ⇑X.map) X.map.bijective,
      ← BordismB.image_connectedComponentIn_of_isEmbedding (Φ := ⇑X.map)
        X.map.toHomeomorph.isEmbedding (by rfl)]
    exact mem_image_of_mem _ hzx
  w_mem m := mem_image_of_mem _ (Δ.w_mem m)
  disjoint_closure i := by
    rw [show torus (range ∘ (markedMulti M X).curve i) = _ from
      torus_image_symmetricHomeomorph X.map (M.curve i),
      ← (symmetricHomeomorph X.map).image_closure]
    exact (disjoint_image_iff (symmetricHomeomorph X.map).injective).2 (Δ.disjoint_closure i)

/-- **The metric is determined by the area form.** -/
theorem eq_metric_markedData {D : PointedDiagram} {Y : MarkedSurface D.Surface} {A : AnalyticData D}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : Y.Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
    (harea : ∀ (x : D.Surface) (v w : ℂ), g.inner (Y.map x)
        (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map x w) = A.metric.inner x (Complex.I * v) w) :
    g = (markedData Y A).metric := by
  have hinner : g.inner = (markedData Y A).metric.inner := by
    funext q
    obtain ⟨x, rfl⟩ := Y.map.surjective q
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, hv⟩ := (Y.map.mfderivToContinuousLinearEquiv (by simp) x).surjective
      (show ℂ from -(Complex.I * (show ℂ from u)))
    obtain ⟨w, rfl⟩ := (Y.map.mfderivToContinuousLinearEquiv (by simp) x).surjective w
    have hu : u = Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map x v) := by
      rw [show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map x v) = _ from hv, mul_neg, ← mul_assoc,
        Complex.I_mul_I, neg_one_mul, neg_neg]
    rw [hu]
    exact (harea x v w).trans (metric_markedData Y A x v w).symm
  generalize (markedData Y A).metric = g' at hinner
  obtain ⟨i, _, _, _, _⟩ := g
  obtain ⟨i', _, _, _, _⟩ := g'
  obtain rfl : i = i' := hinner
  rfl

variable {J : EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace X.Carrier M.d)}

/-- The metric of the carried data is that of the carried data of every pair. -/
theorem markedMetric_eq {i j : Fin N} (hij : i ≠ j) :
    markedMetric X Δ = (markedData (D := M.pair i j hij) X (Δ.pairData i j hij)).metric :=
  eq_metric_markedData (D := M.pair i j hij) (Y := X) (A := Δ.pairData i j hij)
    (metric_markedData (D := M.pair _ _ (zero_ne_one_index M)) X (Δ.pairData _ _ _))

/-- **The paths of a pair** of families on the marked surface. -/
theorem isNearlySymmetricPathFor_markedMultiData {i j : Fin N} (hij : i ≠ j) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ).nearDiagonal
        (markedMultiData X Δ).metric J ↔
      (markedData (D := M.pair i j hij) X (Δ.pairData i j hij)).IsPath J := by
  show IsNearlySymmetricPathFor _ (symmetricHomeomorph X.map '' Δ.nearDiagonal)
    (markedMetric X Δ) J ↔ _
  rw [markedMetric_eq X Δ hij]
  show _ ↔ IsNearlySymmetricPathFor _ (markedData (D := M.pair i j hij) X
    (Δ.pairData i j hij)).nearDiagonal _ J
  rw [nearDiagonal_markedData]
  rfl

end FurtherProofs.FloerNaturality
