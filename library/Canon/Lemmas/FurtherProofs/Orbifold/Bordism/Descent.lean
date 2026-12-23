/-
Identifications of bundles over orbifolds from isomorphisms over the manifolds above them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FrameDet
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Descent
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed

/-!
# Identifications from isomorphisms over the manifolds

Let bundles of quaternion algebras over two orbifolds be isomorphic over a partial diffeomorphism of
the manifolds over them which respects the fibres.  Then they are isomorphic over the image in the
orbifold.  Near a given point the metric and the bundle over the second orbifold can be changed such
that they are those over the first one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_cover`
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCovered_of_cover`: near a point.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_of_isCovered`
-/

open scoped ContDiff Quaternion
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace J Y] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame J Y n}

omit [J.Boundaryless] in
/-- **Isomorphisms of bundles over the manifolds above two orbifolds** are isomorphisms of the
bundles over the orbifolds, with the same matrices between the frames. -/
theorem QuaternionBundle.exists_isBundleMap_of_cover (F : QuaternionBundle T)
    (F' : QuaternionBundle T') (hX : IsSharp I X) (hY : IsSharp J Y)
    {φ : OpenPartialHomeomorph (Cover I X) (Cover J Y)} (hφ : ContMDiffOn I J ∞ φ φ.source)
    (hφ' : ContMDiffOn J I ∞ φ.symm φ.target)
    (h : ∀ u ∈ φ.source, ∀ v ∈ φ.source, proj (φ u) = proj (φ v) ↔ proj u = proj v) {x : X}
    (hx : lift x ∈ φ.source) (hφx : φ (lift x) = lift (proj (φ (lift x))))
    (hd : ∀ u ∈ φ.source, 0 < (T.cover.derivMatrix T'.cover φ u).det)
    {W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : F.cover.IsCovered F'.cover φ W)
    (hm : ∀ u p q, W u (p * q) = W u p * W u q)
    (hr : ∀ u ∈ φ.source, ∀ v ∈ φ.source, u ∈ regular → proj u = proj v → W u = W v) :
    ∃ (j : OpenPartialHomeomorph X Y) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (B : X → Matrix (Fin n) (Fin n) ℝ) (b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      j.source = proj '' φ.source ∧ (∀ u ∈ φ.source, j (proj u) = proj (φ u)) ∧
        T.IsPositive T' j ∧ F.IsBundleMap F' j U B b ∧ ∀ x ∈ j.source, ∃ u ∈ φ.source,
          proj u = x ∧ U x = W u ∧ B x = T.cover.derivMatrix T'.cover φ u := by
  classical
  obtain ⟨j, hj, hjp, -⟩ := hX.exists_openPartialHomeomorph hY hφ hφ' h
  -- points over those of the orbifold
  obtain ⟨c, hcx, hc⟩ : ∃ c : X → Cover I X, c x = lift x ∧
      ∀ x' ∈ j.source, c x' ∈ φ.source ∧ proj (c x') = x' := by
    have : Nonempty (Cover I X) := ⟨lift x⟩
    choose! c hc using fun x' (hx' : x' ∈ proj '' φ.source) => hx'
    refine ⟨Function.update c x (lift x), Function.update_self .., fun x' hx' => ?_⟩
    by_cases h1 : x' = x
    · subst h1
      rw [Function.update_self]
      exact ⟨hx, proj_lift x'⟩
    · rw [Function.update_of_ne h1]
      exact hc x' (hj ▸ hx')
  have hl : F.toMetricBundle.IsCoveredLift F'.toMetricBundle j (fun x' => W (c x')) x φ W := by
    refine ⟨hX.isLift hY hφ hφ' hx ?_ fun u hu => ⟨hj ▸ mem_image_of_mem _ hu, (hjp u hu).symm⟩,
      hW, fun {u} hu hu' => ?_⟩
    · have h1 := hjp _ hx
      rw [proj_lift] at h1
      rw [h1]
      exact hφx
    · obtain rfl | hu' := hu'
      · rw [proj_lift, hcx]
      · obtain ⟨h1, h2⟩ := hc _ (hj ▸ mem_image_of_mem _ hu)
        exact hr u hu _ h1 hu' h2.symm
  have key (x' : X) (hx' : x' ∈ j.source) :
      ∃ e V, F.toMetricBundle.IsCoveredLift F'.toMetricBundle j (fun x' => W (c x')) x' e V ∧
        T.cover.derivMatrix T'.cover e (lift x') = T.cover.derivMatrix T'.cover φ (c x') := by
    obtain ⟨h1, h2⟩ := hc x' hx'
    obtain ⟨e, V, he, h3⟩ := hl.exists_isCoveredLift h1 (U₁ := fun x' => W (c x'))
      (fun _ _ _ => rfl) (by rw [h2])
    have h4 := hl.derivMatrix_eq_of_eventuallyEq T T' h1 he.toIsLift h3
    rw [h2] at he h4
    exact ⟨e, V, he, h4.symm⟩
  have hpos : T.IsPositive T' j := MetricFrame.isPositive_of_det_pos fun x' hx' => by
    obtain ⟨e, V, he, h1⟩ := key x' hx'
    exact ⟨e, he.toIsLift, h1 ▸ hd _ (hc x' hx').1⟩
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix (F := F') (F' := F) hpos
    (fun x' => hm (c x')) key
  exact ⟨j, _, _, b, hj, hjp, hpos, hb,
    fun x' hx' => ⟨c x', (hc x' hx').1, (hc x' hx').2, rfl, rfl⟩⟩

omit [J.Boundaryless] in
/-- **Isomorphisms of bundles over the manifolds above two orbifolds** are isomorphisms of the
bundles over the orbifolds near a given point. -/
theorem QuaternionBundle.exists_isCovered_of_cover (F : QuaternionBundle T)
    (F' : QuaternionBundle T') (hX : IsSharp I X) (hY : IsSharp J Y)
    {φ : OpenPartialHomeomorph (Cover I X) (Cover J Y)} (hφ : ContMDiffOn I J ∞ φ φ.source)
    (hφ' : ContMDiffOn J I ∞ φ.symm φ.target)
    (h : ∀ u ∈ φ.source, ∀ v ∈ φ.source, proj (φ u) = proj (φ v) ↔ proj u = proj v) {x : X}
    (hx : lift x ∈ φ.source) (hφx : φ (lift x) = lift (proj (φ (lift x))))
    (hd : 0 < (T.cover.derivMatrix T'.cover φ (lift x)).det)
    {W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : F.cover.IsCovered F'.cover φ W)
    (hm : ∀ u p q, W u (p * q) = W u p * W u q)
    (hr : ∀ u ∈ φ.source, ∀ v ∈ φ.source, u ∈ regular → proj u = proj v → W u = W v) :
    ∃ (j : OpenPartialHomeomorph X Y) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), x ∈ j.source ∧
      T.IsPositive T' j ∧ F.IsCovered F'.toMetricBundle j U ∧
        ∀ x p q, U x (p * q) = U x p * U x q := by
  -- the orientation is kept near the point
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1
    ((InstantonKnot.MetricFrame.continuousAt_det_derivMatrix hφ hφ' hx).eventually_const_lt hd)
  obtain ⟨j, U, B, b, hj, -, hj', hb, -⟩ := F.exists_isBundleMap_of_cover F' hX hY
    (φ := φ.restrOpen s hso) (hφ.mono inter_subset_left) (hφ'.mono inter_subset_left)
    (fun u hu v hv => h u hu.1 v hv.1) ⟨hx, hxs⟩ hφx (fun u hu => hs u hu.2)
    (fun k l u hu hk hl => hW k l u hu.1 hk hl) hm fun u hu v hv => hr u hu.1 v hv.1
  exact ⟨j, U, hj ▸ ⟨_, ⟨hx, hxs⟩, proj_lift x⟩, hj', hb.isCovered, hb.map_mul⟩

/-- **Isomorphisms of bundles over the manifolds above two orbifolds** are identifications near a
given point for another metric and another connection over the second orbifold. -/
theorem QuaternionBundle.exists_isIdentification_of_isCovered [T2Space Y] (F : QuaternionBundle T)
    (F' : QuaternionBundle T') (hX : IsSharp I X) (hY : IsSharp J Y)
    {φ : OpenPartialHomeomorph (Cover I X) (Cover J Y)} (hφ : ContMDiffOn I J ∞ φ φ.source)
    (hφ' : ContMDiffOn J I ∞ φ.symm φ.target)
    (h : ∀ u ∈ φ.source, ∀ v ∈ φ.source, proj (φ u) = proj (φ v) ↔ proj u = proj v) {x : X}
    (hx : lift x ∈ φ.source) (hφx : φ (lift x) = lift (proj (φ (lift x))))
    (hd : 0 < (T.cover.derivMatrix T'.cover φ (lift x)).det)
    {W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : F.cover.IsCovered F'.cover φ W)
    (hm : ∀ u p q, W u (p * q) = W u p * W u q)
    (hr : ∀ u ∈ φ.source, ∀ v ∈ φ.source, u ∈ regular → proj u = proj v → W u = W v) :
    ∃ (T₁ : MetricFrame J Y n) (F₁ : QuaternionBundle T₁) (j : OpenPartialHomeomorph X Y),
      x ∈ j.source ∧ F.toMetricBundle.IsIdentification F₁.toMetricBundle j := by
  obtain ⟨j, U, hjx, hj, hU, hUm⟩ :=
    F.exists_isCovered_of_cover F' hX hY hφ hφ' h hx hφx hd hW hm hr
  obtain ⟨F₁, R, -, -, h1⟩ := F'.exists_withFibres (η := Unit) (Z := fun _ => X)
    (S := fun _ => T) (fun _ => F) (c := fun _ => j) (m := fun _ => U) (fun _ => hj) (fun _ => hUm)
    (fun _ => hU) (fun _ _ h => absurd rfl h)
  obtain ⟨T₂, F₂, t, ht, -, -, -, h2, -, h3, -⟩ := QuaternionBundle.exists_isIdentification
    (F := F₁) (F' := F) (h1 ()).1.isPositive (h1 ()).1.isCovered isClosed_singleton
    (singleton_subset_iff.2 (j.map_source hjx))
  refine ⟨T₂, F₂, j.restrOpen t ht, ?_, h3⟩
  have h4 := (j.restrOpen t ht).map_target (h2 rfl)
  rwa [show (j.restrOpen t ht).symm (j x) = x from j.left_inv hjx] at h4

end FurtherProofs.Orbifold
