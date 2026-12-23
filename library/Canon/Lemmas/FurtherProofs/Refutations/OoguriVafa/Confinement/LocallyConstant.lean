/-
Smooth functions that are locally constant near a closed set.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth functions that are locally constant near a closed set

When a continuous function on a compact manifold varies little on the components of a closed set,
it is close to a smooth function that is locally constant near this set.  On a second closed set the
values of the smooth function are in a set that contains those of the continuous one.

## Main results

* `FurtherProofs.OoguriVafa.exists_isLocallyConstant_near`
-/

open Filter Set
open scoped ContDiff Manifold Topology

namespace FurtherProofs.OoguriVafa

/-- A continuous function on a compact Hausdorff space that varies little on the components is
close to a locally constant function, with values in the same set on a closed set. -/
theorem exists_isLocallyConstant_norm_sub_lt {K V : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [SeminormedAddCommGroup V] {f : K → V} (hf : Continuous f) {d δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ p, ∀ q ∈ connectedComponent p, ‖f q - f p‖ ≤ d) {B : Set K} (hB : IsClosed B)
    {F : Set V} (hF : MapsTo f B F) :
    ∃ g : K → V, IsLocallyConstant g ∧ (∀ q, ‖f q - g q‖ < d + δ) ∧ MapsTo g B F := by
  classical
  have h1 : ∀ p, ∃ (A : Set K) (v : V), IsClopen A ∧ p ∈ A ∧ ∀ q ∈ A, ‖f q - v‖ < d + δ ∧
      (q ∈ B → v ∈ F) := fun p => by
    obtain ⟨p', hp', hB'⟩ : ∃ p' ∈ connectedComponent p,
        ∀ q ∈ connectedComponent p, q ∈ B → p' ∈ B := by
      by_cases h : ∃ q ∈ connectedComponent p, q ∈ B
      · exact h.imp fun q hq => ⟨hq.1, fun _ _ _ => hq.2⟩
      · exact ⟨p, mem_connectedComponent, fun q hq hqB => absurd ⟨q, hq, hqB⟩ h⟩
    have : Nonempty {s : Set K // IsClopen s ∧ p ∈ s} := ⟨univ, isClopen_univ, mem_univ p⟩
    obtain ⟨A, hA⟩ := exists_subset_nhds_of_compactSpace
      (V := fun s : {s : Set K // IsClopen s ∧ p ∈ s} => s.1)
      (fun s t => ⟨⟨s.1 ∩ t.1, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left,
        inter_subset_right⟩) (fun s => s.2.1.1) (U := {q | ‖f q - f p'‖ < d + δ ∧ (q ∈ B → p' ∈ B)})
        fun q hq => by
        have hq' : q ∈ connectedComponent p := by rwa [connectedComponent_eq_iInter_isClopen]
        have h2 : ‖f q - f p'‖ < d + δ :=
          (hd p' q (by rwa [← connectedComponent_eq hp'])).trans_lt (by linarith)
        have h3 : ∀ᶠ x in 𝓝 q, x ∈ B → p' ∈ B := by
          by_cases hqB : q ∈ B
          · exact .of_forall fun _ _ => hB' q hq' hqB
          · filter_upwards [hB.isOpen_compl.mem_nhds hqB] with x hx h using absurd h hx
        have h4 : ContinuousAt (fun x => ‖f x - f p'‖) q := by fun_prop
        exact (h4.eventually_lt continuousAt_const h2).and h3
    exact ⟨A.1, f p', A.2.1, A.2.2, fun q hq => ⟨(hA hq).1, fun h => hF ((hA hq).2 h)⟩⟩
  choose A v hA hpA hAd using h1
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover A fun p _ => (hA p).2.mem_nhds (hpA p)
  -- which members of the cover contain a point is locally constant
  let χ : K → T → Prop := fun q p => q ∈ A p
  have hχ : IsLocallyConstant χ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    have : ∀ᶠ y in 𝓝 q, ∀ p : T, (y ∈ A p ↔ q ∈ A p) := eventually_all.2 fun p => by
      by_cases hq : q ∈ A p
      · filter_upwards [(hA p).2.mem_nhds hq] with y hy using iff_of_true hy hq
      · filter_upwards [(hA p).1.isOpen_compl.mem_nhds hq] with y hy using iff_of_false hy hq
    filter_upwards [this] with y hy using funext fun p => propext (hy p)
  have h2 : ∀ q, ‖f q - (if h : ∃ p, χ q p then v h.choose else 0)‖ < d + δ ∧
      (q ∈ B → (if h : ∃ p, χ q p then v h.choose else 0) ∈ F) := fun q => by
    have hq : ∃ p, χ q p := by simpa [χ] using hT (mem_univ q)
    rw [dif_pos hq]
    exact hAd _ q hq.choose_spec
  exact ⟨_, hχ.comp fun b => if h : ∃ p, b p then v h.choose else 0, fun q => (h2 q).1,
    fun q hq => (h2 q).2 hq⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- When a continuous function varies little on the components of a closed set `Γ`, it is close to a
smooth function that is locally constant near this set.  On the closed set `B` near `Γ` the smooth
function has values in `F`, if the continuous one has on `B ∩ Γ`. -/
theorem exists_isLocallyConstant_near {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} (hf : Continuous f) {Γ : Set M} (hΓ : IsClosed Γ) {d δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ p ∈ Γ, ∀ q ∈ connectedComponentIn Γ p, ‖f q - f p‖ ≤ d) {B : Set M} (hB : IsClosed B)
    {F : Set V} (hF : MapsTo f (B ∩ Γ) F) :
    ∃ c : M → V, ContMDiff I 𝓘(ℝ, V) ∞ c ∧ ∃ U : Set M, IsOpen U ∧ Γ ⊆ U ∧
      ∀ p ∈ U, mfderiv I 𝓘(ℝ, V) c p = 0 ∧ ‖f p - c p‖ ≤ d + δ ∧ (p ∈ B → c p ∈ F) := by
  classical
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hΓ.isCompact
  obtain ⟨g, hg, hgd, hgF⟩ := exists_isLocallyConstant_norm_sub_lt (K := Γ)
    (f := fun q => f q) (by fun_prop) hδ (fun p q hq => hd p p.2 q (by
      rw [connectedComponentIn_eq_image p.2]
      exact ⟨q, hq, rfl⟩)) (B := Subtype.val ⁻¹' B) (hB.preimage continuous_subtype_val)
      (F := F) fun p hp => hF ⟨hp, p.2⟩
  have hcl : ∀ A : Set V, IsClosed (Subtype.val '' (g ⁻¹' A)) := fun A =>
    hΓ.isClosedEmbedding_subtypeVal.isClosedMap _ ⟨hg Aᶜ⟩
  -- functions that are one near a fibre and zero near the others
  have hφ : ∀ v : V, ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
      ∀ q : Γ, ∀ᶠ x in 𝓝 (q : M), φ x = if g q = v then 1 else 0 := fun v => by
    obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
      (hcl {v}ᶜ) (hcl {v}) (by
        rw [disjoint_image_iff Subtype.val_injective]
        exact disjoint_compl_left.preimage g)
    refine ⟨φ, φ.contMDiff, fun q => ?_⟩
    split_ifs with hq
    · exact (eventually_nhdsSet_iff_forall.1 h1) q ⟨q, hq, rfl⟩
    · exact (eventually_nhdsSet_iff_forall.1 h0) q ⟨q, hq, rfl⟩
  choose φ hφs hφ using hφ
  let c : M → V := fun x => ∑ v ∈ hg.range_finite.toFinset, φ v x • v
  have hc : ∀ q : Γ, ∀ᶠ x in 𝓝 (q : M), c x = g q := fun q => by
    have h : ∀ᶠ x in 𝓝 (q : M), ∀ v ∈ hg.range_finite.toFinset, φ v x = if g q = v then 1 else 0 :=
      (eventually_all_finset _).2 fun v _ => hφ v q
    filter_upwards [h] with x hx
    simp only [c]
    rw [Finset.sum_congr rfl fun v hv => by rw [hx v hv]]
    simp
  refine ⟨c, ContMDiff.sum fun v _ => (hφs v).smul contMDiff_const,
    {x | ∀ᶠ y in 𝓝 x, c y = c x ∧ ‖f y - c y‖ < d + δ ∧ (y ∈ B → c y ∈ F)},
    isOpen_iff_mem_nhds.2 fun x hx => ?_, fun x hx => ?_, fun p hp => ⟨?_, ?_⟩⟩
  · filter_upwards [hx, eventually_eventually_nhds.2 hx] with y h1 h2
    exact h1.1 ▸ h2
  · have h := hc ⟨x, hx⟩
    have h1 : c x = g ⟨x, hx⟩ := h.self_of_nhds
    have h2 : ∀ᶠ y in 𝓝 x, ‖f y - g ⟨x, hx⟩‖ < d + δ :=
      (show ContinuousAt (fun y => ‖f y - g ⟨x, hx⟩‖) x by fun_prop).eventually_lt
        continuousAt_const (hgd ⟨x, hx⟩)
    have h3 : ∀ᶠ y in 𝓝 x, y ∈ B → g ⟨x, hx⟩ ∈ F := by
      by_cases hxB : x ∈ B
      · exact .of_forall fun _ _ => hgF hxB
      · filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hy h using absurd h hy
    filter_upwards [h, h2, h3] with y h4 h5 h6
    rw [h4, h1]
    exact ⟨rfl, h5, h6⟩
  · rw [Filter.EventuallyEq.mfderiv_eq (hp.mono fun y hy => hy.1), mfderiv_const]
  · exact ⟨hp.self_of_nhds.2.1.le, hp.self_of_nhds.2.2⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
