/-
Paths of pairs of forms of a bifold bundle as paths of smooth sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.BundlePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Hessian

/-!
# Paths of pairs of forms

The components in the charts of a path of pairs of forms of a bifold bundle over a closed
three-manifold are bounded with all derivatives by a weight of the time exactly when the readings of
the path of smooth sections are.

## Main result

* `FurtherProofs.InstantonKnot.Official.isReadingPath_pairEquiv_iff`: the two bounds.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) {w : ℝ → ℝ} {u : ℝ → pairForms P}

/-- The section of a pair of forms in a chart. -/
theorem isWeightedOn_fst (hw : ∀ t, 0 ≤ w t) (h : IsReadingPath
      (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings w
        fun t => pairEquiv g ho hA hB (u t)) (i : A.Index) :
    IsWeightedOn w (A.domain i) fun z : ℝ × Coord 3 => (u z.1).1.1 i z.2 := by
  let C : Coord 3 → pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ] End3 := fun y =>
    skewOf.toLinearMap ∘ₗ
      (chartTurn (I := I) g ho hA P i (A.chart i y)).toLinearEquiv.toLinearMap ∘ₗ
        (WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).toLinearMap ∘ₗ Submodule.subtype _
  have hC (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) (y : Coord 3)
      (hy : y ∈ A.domain i) :
      ((pairEquiv g ho hA hB).symm v).1.1 i y = C y (v (A.chart i y)) := if_pos hy
  refine (h.isWeightedOn hw (A.isOpen_domain i) (φ := A.chart i) (C := C) ?_ fun v => ?_).congr
    (A.isOpen_domain i) fun t y hy => ?_
  · exact fun y hy => (A.contMDiffAt_chart i y hy (isFree_of_mem_domain hy)).contMDiffWithinAt
  · exact (((pairEquiv g ho hA hB).symm v).2.1.1 i).congr fun y hy => (hC v y hy).symm
  · rw [← hC _ y hy]
    exact congrArg (fun v : pairForms P => v.1.1 i y)
      ((pairEquiv g ho hA hB).symm_apply_apply (u t)).symm

/-- The one-form of a pair of forms in a chart. -/
theorem isWeightedOn_snd (hw : ∀ t, 0 ≤ w t) (h : IsReadingPath
      (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings w
        fun t => pairEquiv g ho hA hB (u t)) (i : A.Index) (μ : Fin 3) :
    IsWeightedOn w (A.domain i) fun z : ℝ × Coord 3 => (u z.1).1.2 i z.2 μ := by
  let C : Coord 3 → pairsIn imaginary (valuesIn 3 imaginary) →ₗ[ℝ] End3 := fun y =>
    { toFun := fun p => skewOf (chartTurn (I := I) g ho hA P i (A.chart i y)
        (vectorValue (I := I) g ho hA p.1.snd (A.chart i y) (coordField A i μ (A.chart i y))))
      map_add' := fun p q => by
        rw [← map_add, ← map_add]
        congr 2
        simp [vectorValue, Finset.sum_add_distrib]
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← map_smul, ← map_smul]
        congr 2
        simp [vectorValue, Finset.smul_sum, smul_comm c] }
  have hC (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) (y : Coord 3)
      (hy : y ∈ A.domain i) :
      ((pairEquiv g ho hA hB).symm v).1.2 i y μ = C y (v (A.chart i y)) := if_pos hy
  refine (h.isWeightedOn hw (A.isOpen_domain i) (φ := A.chart i) (C := C) ?_ fun v => ?_).congr
    (A.isOpen_domain i) fun t y hy => ?_
  · exact fun y hy => (A.contMDiffAt_chart i y hy (isFree_of_mem_domain hy)).contMDiffWithinAt
  · exact (((pairEquiv g ho hA hB).symm v).2.2.1 i μ).congr fun y hy => (hC v y hy).symm
  · rw [← hC _ y hy]
    exact congrArg (fun v : pairForms P => v.1.2 i y μ)
      ((pairEquiv g ho hA hB).symm_apply_apply (u t)).symm

/-- **The bounds of the components and of the readings.** -/
theorem isReadingPath_pairEquiv_iff (hw : ∀ t, 0 ≤ w t) : IsReadingPath
      (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings w
        (fun t => pairEquiv g ho hA hB (u t)) ↔
      ∀ i, IsWeightedOn w (A.domain i) (fun z : ℝ × Coord 3 => (u z.1).1.1 i z.2) ∧
        ∀ μ, IsWeightedOn w (A.domain i) fun z : ℝ × Coord 3 => (u z.1).1.2 i z.2 μ := by
  refine ⟨fun h i => ⟨isWeightedOn_fst g ho hA hB hw h i, isWeightedOn_snd g ho hA hB hw h i⟩,
    fun h => ?_⟩
  let W := WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
  let J₀ : End3 →L[ℝ] W := (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 =>
    ℍ[ℝ])).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℝ _ _ ∘L spinCLM
  let K : Fin 3 → End3 →L[ℝ] W := fun i => (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] (PiLp 2
    fun _ : Fin 3 => ℍ[ℝ])).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ _ _ ∘L
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℝ _ i ∘L spinCLM
  have hid (i : A.Index) : ContDiffOn ℝ ∞ (fun y : Coord 3 => y) (A.domain i) := contDiffOn_id
  have h2 (i : A.Index) : IsWeightedOn w (A.domain i) fun z : ℝ × Coord 3 =>
      (pairsIn imaginary (valuesIn 3 imaginary)).orthogonalProjectionOnto
        (J₀ ((u z.1).1.1 i z.2) +
          ∑ μ, (∑ j, column g i j z.2 μ • K j) ((u z.1).1.2 i z.2 μ)) :=
    (((h i).1.transfer (A.isOpen_domain _) hw (A.isOpen_domain _) (hid i) (mapsTo_id _)
      (L := fun _ => J₀) contDiffOn_const).add (A.isOpen_domain _) (.sum (s := Finset.univ)
        (A.isOpen_domain _) fun μ _ => ((h i).2 μ).transfer (A.isOpen_domain _) hw
          (A.isOpen_domain _) (hid i) (mapsTo_id _) (L := fun y => ∑ j, column g i j y μ • K j)
            (ContDiffOn.sum fun j _ => ((contDiffOn_euclidean.1 (contDiffOn_column g i j)) μ).smul
              contDiffOn_const))).transfer (A.isOpen_domain _) hw (A.isOpen_domain _) (hid i)
                (mapsTo_id _) (L := fun _ => Submodule.orthogonalProjectionOnto _) contDiffOn_const
  refine isReadingPath_of_forall hw (O := fun k => A.domain k.1) (ψ := fun k => inv A k.1)
    (fun k => A.isOpen_domain _) (fun k => (wholeSection (hA k.1)).contMDiffOn_toFun)
    (fun k x hx => (inv_spec hx).1) (fun k => h2 k.1) fun k t x hx => ?_
  have h3 := (read_toSection (I := I) g ho hA hB (u t).2.1 hx).self_of_nhds
  have h4 (j : Fin 3) := read_toForm (I := I) g ho hA hB (u t).2.2 hx j
  have e : ((quaternionBundle (I := I) g ho hA hB).imaginaryPairs.read k
      (pairEquiv g ho hA hB (u t)) x).1 = J₀ ((u t).1.1 k.1 (inv A k.1 x)) +
        ∑ μ, (∑ j, column g k.1 j (inv A k.1 x) μ • K j) ((u t).1.2 k.1 (inv A k.1 x) μ) := by
    let π₁ : W →L[ℝ] ℍ[ℝ] := WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    let π₂ (j : Fin 3) : W →L[ℝ] ℍ[ℝ] :=
      (PiLp.proj 2 fun _ : Fin 3 => ℍ[ℝ]) j ∘L WithLp.sndL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    have k1 (a : End3) : π₁ (J₀ a) = spinCLM a := rfl
    have k2 (j : Fin 3) (a : End3) : π₁ (K j a) = 0 := rfl
    have k3 (j : Fin 3) (a : End3) : π₂ j (J₀ a) = 0 := rfl
    have k4 (j l : Fin 3) (a : End3) : π₂ j (K l a) = if j = l then spinCLM a else 0 :=
      Pi.single_apply l (spinCLM a) j
    refine WithLp.ofLp_injective 2 (Prod.ext (h3.trans ?_) (PiLp.ext fun j => (h4 j).trans ?_))
    · change _ = π₁ (J₀ _ + _)
      simp [k1, k2]
    · change _ = π₂ j (J₀ _ + _)
      simp [k3, k4, ← spinCLM_apply]
  rw [← e]
  exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

end FurtherProofs.InstantonKnot.Official
