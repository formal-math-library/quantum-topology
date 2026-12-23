/-
Functions of the time and a point with weighted bounds for all derivatives.
-/
import Canon.Lemmas.Analysis.DerivBound

/-!
# Weighted functions of the time and a point

A smooth function of the time and of a point of an open set is weighted, if on each compact subset
all its derivatives are bounded by a multiple of a weight of the time.  This depends only on the
function near each point and passes to other coordinates and to images under smooth fields of linear
maps.

## Main definition

* `FurtherProofs.InstantonKnot.IsWeightedOn w U f`: weighted functions.

## Main results

* `FurtherProofs.InstantonKnot.IsWeightedOn.of_forall_exists`: the notion is local.
* `FurtherProofs.InstantonKnot.IsWeightedOn.transfer`: other coordinates and linear images.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E E' F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The function is smooth, and on each compact subset of `U` all its derivatives are bounded by a
multiple of the weight of the time. -/
def IsWeightedOn (w : ℝ → ℝ) (U : Set E) (f : ℝ × E → F) : Prop :=
  ContDiffOn ℝ ∞ f (univ ×ˢ U) ∧
    ∀ K, IsCompact K → K ⊆ U → ∀ N, DerivBoundOn N (fun z => w z.1) f (univ ×ˢ K)

namespace IsWeightedOn

variable {w w' : ℝ → ℝ} {U V : Set E} {f g : ℝ × E → F}

theorem mono (h : IsWeightedOn w U f) (hVU : V ⊆ U) : IsWeightedOn w V f :=
  ⟨h.1.mono (prod_mono subset_rfl hVU), fun K hK hKV => h.2 K hK (hKV.trans hVU)⟩

/-- Only the values on the set matter. -/
theorem congr (hU : IsOpen U) (h : IsWeightedOn w U f) (e : ∀ t, ∀ x ∈ U, g (t, x) = f (t, x)) :
    IsWeightedOn w U g :=
  ⟨h.1.congr fun z hz => e z.1 z.2 hz.2, fun K hK hKU N => (h.2 K hK hKU N).congr_eventuallyEq
    fun z hz => by
      filter_upwards [(isOpen_univ.prod hU).mem_nhds (⟨mem_univ _, hKU hz.2⟩ : z ∈ univ ×ˢ U)]
        with y hy using e y.1 y.2 hy.2⟩

/-- A larger weight. -/
theorem mono_weight (h : IsWeightedOn w U f) (hw : ∀ t, 0 ≤ w t) {C : ℝ}
    (hC : ∀ t, w t ≤ C * w' t) : IsWeightedOn w' U f :=
  ⟨h.1, fun K hK hKU N => (h.2 K hK hKU N).mono_weight (fun z _ => hw z.1) fun z _ => hC z.1⟩

theorem add (hU : IsOpen U) (hf : IsWeightedOn w U f) (hg : IsWeightedOn w U g) :
    IsWeightedOn w U fun z => f z + g z :=
  ⟨hf.1.add hg.1, fun K hK hKU N => DerivBoundOn.add (isOpen_univ.prod hU)
    (prod_mono subset_rfl hKU) hf.1 hg.1 (hf.2 K hK hKU N) (hg.2 K hK hKU N)⟩

theorem zero : IsWeightedOn w U fun _ => (0 : F) :=
  ⟨contDiffOn_const, fun _ _ _ _ => DerivBoundOn.zero _⟩

theorem sum {ι : Type*} {s : Finset ι} (hU : IsOpen U) {f : ι → ℝ × E → F}
    (h : ∀ i ∈ s, IsWeightedOn w U (f i)) : IsWeightedOn w U fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hU
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **The notion is local.** -/
theorem of_forall_exists (hw : ∀ t, 0 ≤ w t)
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ IsWeightedOn w V f) : IsWeightedOn w U f := by
  refine ⟨fun z hz => ?_, fun K hK hKU N => ?_⟩
  · obtain ⟨V, hV, hx, hf⟩ := h z.2 hz.2
    exact (hf.1.contDiffAt ((isOpen_univ.prod hV).mem_nhds ⟨mem_univ _, hx⟩)).contDiffWithinAt
  · refine hK.induction_on (p := fun s => DerivBoundOn N (fun z => w z.1) f (univ ×ˢ s)) ?_
      (fun s t hst ht => ht.mono_set (prod_mono subset_rfl hst)) (fun s t hs ht => ?_)
      fun x hx => ?_
    · exact ⟨fun k _ => ⟨0, fun z hz => (notMem_empty _ hz.2).elim⟩⟩
    · refine ⟨fun k hk => ?_⟩
      obtain ⟨C, hC⟩ := hs.exists_bound k hk
      obtain ⟨D, hD⟩ := ht.exists_bound k hk
      refine ⟨max C D, fun z hz => ?_⟩
      rcases hz.2 with hz' | hz'
      · exact (hC z ⟨mem_univ _, hz'⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw z.1))
      · exact (hD z ⟨mem_univ _, hz'⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw z.1))
    · obtain ⟨V, hV, hxV, hf⟩ := h x (hKU hx)
      obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hxV)
      exact ⟨K ∩ Metric.closedBall x r, inter_mem_nhdsWithin K (Metric.closedBall_mem_nhds x hr),
        hf.2 _ (hK.inter_right Metric.isClosed_closedBall) (inter_subset_right.trans hrV) N⟩

/-- **Other coordinates and linear images.** -/
theorem transfer (hU : IsOpen U) (h : IsWeightedOn w U f) (hw : ∀ t, 0 ≤ w t) {U' : Set E'}
    (hU' : IsOpen U') {ψ : E' → E} (hψ : ContDiffOn ℝ ∞ ψ U') (hm : MapsTo ψ U' U)
    {L : E' → F →L[ℝ] G} (hL : ContDiffOn ℝ ∞ L U') :
    IsWeightedOn w U' fun z => L z.2 (f (z.1, ψ z.2)) := by
  have hO := isOpen_univ (X := ℝ).prod hU
  have hO' := isOpen_univ (X := ℝ).prod hU'
  set φ : ℝ × E' → ℝ × E := fun z => (z.1, ψ z.2)
  have hφ : ContDiffOn ℝ ∞ φ (univ ×ˢ U') :=
    contDiffOn_fst.prodMk (hψ.comp contDiffOn_snd fun z hz => hz.2)
  have hmap : MapsTo φ (univ ×ˢ U') (univ ×ˢ U) := fun z hz => ⟨mem_univ _, hm hz.2⟩
  have hL' : ContDiffOn ℝ ∞ (fun z : ℝ × E' => L z.2) (univ ×ˢ U') :=
    hL.comp contDiffOn_snd fun z hz => hz.2
  refine ⟨hL'.clm_apply (h.1.comp hφ hmap), fun K hK hKU N => ?_⟩
  have hS : (univ ×ˢ K : Set (ℝ × E')) ⊆ univ ×ˢ U' := prod_mono subset_rfl hKU
  have hK0 : IsCompact ({0} ×ˢ K : Set (ℝ × E')) := isCompact_singleton.prod hK
  have hK0U : ({0} ×ˢ K : Set (ℝ × E')) ⊆ univ ×ˢ U' := prod_mono (subset_univ _) hKU
  have hcover {X : Type} {q : ℝ × E' → X} (hq : ∀ (t : ℝ) (z : ℝ × E'), q (z + (t, 0)) = q z) :
      ∀ z ∈ (univ ×ˢ K : Set (ℝ × E')), ∃ τ, z - τ ∈ ({0} ×ˢ K : Set (ℝ × E')) ∧
        ∀ y, q (y + τ) = q y := fun z hz =>
    ⟨(z.1, 0), ⟨by simp, by simpa using hz.2⟩, hq z.1⟩
  have h1 : DerivBoundOn N (fun _ => 1) (fderiv ℝ φ) (univ ×ˢ K) :=
    DerivBoundOn.of_invariant hO' (hφ.fderiv_of_isOpen hO' (by simp)) hK0 hK0U <|
      hcover fun t z => by
        rw [← fderiv_comp_add_right]
        have e : (fun y : ℝ × E' => φ (y + (t, 0))) = fun y => φ y + (t, 0) := funext fun y => by
          simp [φ]
        rw [e, fderiv_add_const]
  have h2 : DerivBoundOn N (fun z : ℝ × E' => w z.1) (fun z => f (φ z)) (univ ×ˢ K) :=
    DerivBoundOn.comp hO' hS hO (prod_mono subset_rfl (image_subset_iff.2 fun y hy => hm (hKU hy)))
      h.1 hφ hmap (fun z hz => ⟨mem_univ _, mem_image_of_mem ψ hz.2⟩) (fun z _ => hw z.1) (K := 1)
      (fun z _ => (one_mul _).ge) (h.2 _ (hK.image_of_continuousOn (hψ.continuousOn.mono hKU))
        (image_subset_iff.2 fun y hy => hm (hKU hy)) N) h1
  have h3 : DerivBoundOn N (fun _ => 1) (fun z : ℝ × E' => L z.2) (univ ×ˢ K) :=
    DerivBoundOn.of_invariant hO' hL' hK0 hK0U <|
      hcover (q := fun z : ℝ × E' => L z.2) fun t z => by simp
  have h4 := h3.bilinear hO' hS (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hL' (h.1.comp hφ hmap)
    (fun _ _ => zero_le_one) (fun z _ => hw z.1) h2
  simpa using h4

end IsWeightedOn

end FurtherProofs.InstantonKnot
