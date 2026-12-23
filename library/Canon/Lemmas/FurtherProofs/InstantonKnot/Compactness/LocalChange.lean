/-
Connections which are changed near a point, in a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.OuterExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece

/-!
# Changes near a point

A connection is changed near a point, in a gauge, so that the new form is a gauge transform of the
old one outside of a small set.  If gauge transformations extend from small holes at the point, then
the new form in the gauge comes from a connection of the whole bundle, which is a transform of the
old one outside of the small set.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasOuterExtension.piece`: extension within the
  domain of a gauge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasOuterExtension.exists_isConnection`: changes in
  a gauge come from changes of the connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {k : T.Index}

/-- Gauge transformations extend from small holes within the domain of a gauge. -/
theorem HasOuterExtension.piece {x : T.piece k} (hx : F.HasOuterExtension (x : M)) :
    PropertyP.HasOuterExtension I (1 : TrivialGroup (T.piece k) → ℍ[ℝ]) x := by
  have ho : Topology.IsOpenEmbedding (Subtype.val : T.piece k → M) := (T.piece k).isOpenEmbedding'
  intro N hN
  obtain ⟨B, hB, hBN, h⟩ := hx (Subtype.val '' N) (ho.image_mem_nhds.2 hN)
  refine ⟨Subtype.val ⁻¹' B, continuous_subtype_val.continuousAt.preimage_mem_nhds hB, ?_, ?_⟩
  · intro y hy
    exact Subtype.val_injective.mem_set_image.1 (hBN hy)
  · intro K hK v hv
    obtain ⟨V, hV, hVv⟩ := h (Subtype.val '' K) (image_subset_iff.2 hK) (F.ofPiece k v) (by
      rintro _ ⟨⟨y, hy, rfl⟩, hyK⟩
      obtain ⟨h1, h2⟩ := hv y ⟨hy, fun h => hyK (mem_image_of_mem _ h)⟩
      refine ⟨(MetricBundle.isSmoothAt_iff y.2).2 (contMDiffAt_subtype_iff.1 ?_), ?_⟩
      · exact h1.congr_of_eventuallyEq (Eventually.of_forall (F.read_ofPiece v))
      · rw [F.norm_ofPiece, h2])
    refine ⟨fun y => F.read k V y, 1, norm_one, isTwisted_trivialGroup _, fun y hy => ?_,
      fun y hy => ?_⟩
    · have h1 : (y : M) ∉ Subtype.val '' K := fun h => by
        simpa [smul_trivialGroup, Subtype.val_injective.mem_set_image.1 h] using hy 1
      refine ⟨contMDiffAt_subtype_iff.2 ((MetricBundle.isSmoothAt_iff y.2).1 (hV _ h1).1), ?_⟩
      exact ((F.turn k y).norm_map _).trans (hV _ h1).2
    · have h1 := hVv y ⟨hy.1, fun h => hy.2 (Subtype.val_injective.mem_set_image.1 h)⟩
      rw [mul_one, ← F.read_ofPiece v y]
      exact congrArg (F.turn k y) h1

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]

/-- **A connection which is changed near a point.**  A connection in a gauge which is a transform of
a given one outside of a small set `D` comes from a connection which is a transform of the given one
outside of `D`. -/
theorem HasOuterExtension.exists_isConnection {x : M} (hx : F.HasOuterExtension x) {N : Set M}
    (hN : N ∈ 𝓝 x) (hNk : N ⊆ T.source k) : ∃ B ⊆ N, IsOpen B ∧ x ∈ B ∧
      ∀ {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {D : Set M} {C : Fin n → T.piece k → ℍ[ℝ]}
        {u : T.piece k → ℍ[ℝ]}, F.IsConnection A → IsClosed D → D ⊆ B →
        PropertyP.IsConnection I (1 : TrivialGroup (T.piece k) → ℍ[ℝ]) C →
        (∀ y : T.piece k, (y : M) ∉ D → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u y ∧ ‖u y‖ = 1 ∧
          ∀ i, C i y = PropertyP.gaugeTransform (T.gaugeFrame k) u (F.localForm k A) i y) →
        ∃ (A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (V : M → ℍ[ℝ]), F.IsConnection A' ∧
          (∀ y : T.piece k, (y : M) ∈ B → ∀ i, F.localForm k A' i y = C i y) ∧
          ∀ y ∉ D, (F.IsSmoothAt V y ∧ ‖V y‖ = 1) ∧ A' y = F.gaugeTransform V A y := by
  classical
  obtain ⟨B, hB, hBN, hext⟩ := hx N hN
  refine ⟨interior B, interior_subset.trans hBN, isOpen_interior, mem_interior_iff_mem_nhds.2 hB,
    fun {A D C u} hA hD hDB hC hu => ?_⟩
  set v := F.ofPiece k u with hv
  have hvu (y : T.piece k) : F.read k v y = u y := F.read_ofPiece u y
  have hvs (y : M) (hy : y ∈ N \ D) : F.IsSmoothAt v y ∧ ‖v y‖ = 1 := by
    obtain ⟨h1, h2, -⟩ := hu ⟨y, hNk hy.1⟩ hy.2
    refine ⟨(MetricBundle.isSmoothAt_iff (hNk hy.1)).2 ((contMDiffAt_subtype_iff
      (x := (⟨y, hNk hy.1⟩ : T.piece k))).1 (h1.congr_of_eventuallyEq (Eventually.of_forall hvu))),
      (F.norm_ofPiece u ⟨y, hNk hy.1⟩).trans h2⟩
  obtain ⟨V, hV, hVv⟩ := hext D (hDB.trans interior_subset) v hvs
  -- the two descriptions of the new connection agree
  have heq (y : M) (hy : y ∈ interior B) (hyD : y ∉ D) :
      F.ofLocalForm k C y = F.gaugeTransform V A y := by
    have h1 : V =ᶠ[𝓝 y] v := by
      filter_upwards [isOpen_interior.mem_nhds hy, hD.isOpen_compl.mem_nhds hyD] with z hz hzD
      exact hVv z ⟨interior_subset hz, hzD⟩
    have h2 : F.gaugeTransform V A y = F.gaugeTransform v A y := by
      ext i : 1
      rw [gaugeTransform_apply, gaugeTransform_apply, h1.eq_of_nhds,
        MetricBundle.deriv_congr_of_eventuallyEq h1]
    have hyN : y ∈ N := hBN (interior_subset hy)
    obtain ⟨h3, h4⟩ := hvs y ⟨hyN, hyD⟩
    have h5 (i) : C i ⟨y, hNk hyN⟩ = F.localForm k (F.gaugeTransform v A) i ⟨y, hNk hyN⟩ := by
      rw [(hu ⟨y, hNk hyN⟩ hyD).2.2 i, localForm_gaugeTransform h3.isDiffAt
        (norm_ne_zero_iff.1 (by simp [h4]))]
      simp only [hvu]
    rw [h2]
    refine Eq.trans ?_ (ofLocalForm_localForm (F := F) (⟨y, hNk hyN⟩ : T.piece k))
    simp only [ofLocalForm, h5]
  set A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun y =>
    if y ∈ interior B then F.ofLocalForm k C y else F.gaugeTransform V A y with hA'
  have hA'B (y : M) (hy : y ∈ interior B) : A' y = F.ofLocalForm k C y := if_pos hy
  have hA'D (y : M) (hy : y ∉ D) : A' y = F.gaugeTransform V A y := by
    by_cases h : y ∈ interior B
    · rw [hA'B y h, heq y h hy]
    · exact if_neg h
  have hA'C (y : T.piece k) (hy : (y : M) ∈ interior B) (i) : F.localForm k A' i y = C i y := by
    rw [localForm, hA'B y hy, ← localForm, localForm_ofLocalForm]
  have h (y : M) : F.forms.IsSmoothAt A' y ∧ ∀ i, (A' y i).re = 0 := by
    by_cases hy : y ∈ interior B
    · have hyk : y ∈ T.source k := hNk (hBN (interior_subset hy))
      refine ⟨(isSmoothAt_forms_iff (x := (⟨y, hyk⟩ : T.piece k))).2 fun i => ?_,
        (forall_re_localForm_iff (F := F) (x := (⟨y, hyk⟩ : T.piece k))).1 fun i => ?_⟩
      · refine ((hC i).1 _).congr_of_eventuallyEq ?_
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hy)] with z hz using hA'C z hz i
      · rw [hA'C _ hy]
        exact (hC i).2.1 _
    · have hyD : Dᶜ ∈ 𝓝 y := hD.isOpen_compl.mem_nhds fun h => hy (hDB h)
      obtain ⟨h1, h2⟩ := hA.isSmoothAt_gaugeTransform (eventually_of_mem hyD hV)
      refine ⟨h1.congr_of_eventuallyEq (eventually_of_mem hyD hA'D), fun i => ?_⟩
      rw [hA'D y fun h => hy (hDB h), h2]
  exact ⟨A', V, ⟨MetricBundle.isSmooth_iff.2 fun y => (h y).1, fun y => (h y).2⟩, hA'C,
    fun y hy => ⟨hV y hy, hA'D y hy⟩⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
