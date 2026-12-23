/-
Surgery on the edges which are left aside when a node of a clasper is split into leaves.
-/
import Canon.Lemmas.Clasper.ExchangeFamily
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Clasper.RootedSlab.ExchangeTurn
import Canon.Lemmas.Clasper.RootedSlab.NodeChart
import Canon.Lemmas.Clasper.TreeSurgery.EdgeModel
import Canon.Lemmas.Clasper.TreeSurgery.NodeShear
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.SplitClasper

/-!
# Removing edges at a node

At a node `v` two of the three leaves in Borromean position may be pulled apart once the third one
is disregarded.  So each edge with an end at `v` has a leaf there which bounds a disc away from the
other edges at `v`, except for one of them, and surgery on this edge does not change the manifold.

When `v` is split into leaves some edge at `v` is kept.  Disregarding it, the surgeries on all edges
which are not kept are realised inside the manifold, one after the other.

## Main results

* `FurtherTheory.HomologyCylinders.exists_edgeExchange`: surgery on one edge at a node.
* `FurtherTheory.HomologyCylinders.exists_exchange_notKept`: surgery on the edges not kept.
-/

open Set Function Clasper Clasper.TreeSurgery TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **A surgery in the model, seen in a manifold.**  A surgery realised within a compact subset of
the domain of a chart is realised within the image of this subset, by the same map seen in the
chart. -/
theorem exists_supportedExchange_comp [T2Space M] [CompleteSpace E] {ι : Type*}
    {κ ν : ι → ℝ × ℂ → ℝ × ℂ} {f : ℝ × ℂ → ℝ × ℂ} {S : Set (ℝ × ℂ)}
    (h : IsSupportedExchange stdOr κ ν f S) {D : Set (ℝ × ℂ)} (hD : IsOpen D) (hne : D.Nonempty)
    (hS : S ⊆ D) {j : ℝ × ℂ → M} (hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ j D) (hinj : InjOn j D)
    (hor : ∀ p ∈ D, stdOr.PreservesAt o j p) :
    ∃ (ν' : ι → ℝ × ℂ → M) (f' : M → M),
      IsSupportedExchange o (fun x => j ∘ κ x) ν' f' (j '' S) ∧
      ∀ p ∈ D, f p ∈ D → f' (j p) = j (f p) := by
  let U : Opens (ℝ × ℂ) := ⟨D, hD⟩
  have hU : ∀ {q}, q ∈ S → q ∈ U := fun hq => hS hq
  have : Nonempty U := ⟨⟨_, hne.some_mem⟩⟩
  have hκU : ∀ x (t : ℝ) (w : ℂ), ‖w‖ < 1 → κ x (t, w) ∈ U := fun x t w hw =>
    hU (h.tube_mem x t w hw)
  have h1 := IsTubeExchange.restrictOpens (U := U) h.exchange h.isClosed_cores (fun _ => hU)
    h.apply_of_notMem hκU fun z q hq => hU (h.nu_mem z (mem_ball_zero_iff.1 hq.2))
  have hc := tubeCores_opensLift (U := U) fun z t => hκU z t 0 (by simp)
  have hK : IsCompact ((Subtype.val : U → ℝ × ℂ) ⁻¹' S) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      show (Subtype.val : U → ℝ × ℂ) '' (Subtype.val ⁻¹' S) = S from
        Subset.antisymm (image_preimage_subset _ _) fun q hq => ⟨⟨q, hU hq⟩, hq, rfl⟩]
    exact h.isCompact
  have hC : IsClosed (GraphClasper.tubeCores fun z => opensLift U (κ z)) := by
    rw [hc]
    exact h.isClosed_cores.preimage continuous_subtype_val
  have hid : ∀ p : U, p ∉ (Subtype.val : U → ℝ × ℂ) ⁻¹' S →
      opensLift U (f ∘ Subtype.val) p = p := fun p hp => by
    have hp' : f p = p := h.apply_of_notMem p hp
    exact (opensLift_eq_iff (g := f ∘ Subtype.val) (by show f p ∈ U; rw [hp']; exact p.2) p).2 hp'
  let i : U → M := fun p => j p
  have hi : Injective i := fun p q e => Subtype.ext (hinj p.2 q.2 e)
  have h2 := IsTubeExchange.map h1 hC hK hid (j := i) (o' := o)
    (hj.comp_contMDiff contMDiff_subtype_val fun p => p.2) hi fun p =>
      Manifold.Orientation.PreservesAt.comp (hor p p.2) (stdOr.restrictOpens_preserves U p)
        ((hj.contMDiffAt (hD.mem_nhds p.2)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have htube : ∀ x t (w : ℂ), ‖w‖ < 1 → (j ∘ κ x) (t, w) = (i ∘ opensLift U (κ x)) (t, w) :=
    fun x t w hw => congrArg j (coe_opensLift (hκU x t w hw)).symm
  have hcores : GraphClasper.tubeCores (fun x => j ∘ κ x) = j '' GraphClasper.tubeCores κ :=
    GraphClasper.tubeCores_comp κ j
  refine ⟨_, _, ⟨h2.congr_tube htube, h.isCompact.image_of_continuousOn (hj.continuousOn.mono hS),
    ?_, fun p hp => ?_, fun x t w hw => ⟨_, h.tube_mem x t w hw, rfl⟩, fun x t w hw h0 => ?_⟩,
    fun p hp hfp => (hi.extend_apply _ _ (⟨p, hp⟩ : U)).trans
      (congrArg j (coe_opensLift (g := f ∘ Subtype.val) (p := ⟨p, hp⟩) hfp))⟩
  · rw [hcores]
    exact ((h.isCompact.of_isClosed_subset h.isClosed_cores h.cores_subset).image_of_continuousOn
      (hj.continuousOn.mono (h.cores_subset.trans hS))).isClosed
  · by_cases hr : p ∈ range i
    · obtain ⟨q, rfl⟩ := hr
      rw [hi.extend_apply, comp_apply, hid q fun hq => hp ⟨q, hq, rfl⟩]
    · exact extend_apply' _ _ _ hr
  · rw [hcores]
    rintro ⟨p, hp, e⟩
    exact h.tube_notMem_cores x t w hw h0
      (hinj (hS (h.cores_subset hp)) (hS (h.tube_mem x t w hw)) e ▸ hp)

variable {nl nd nn ne : ℕ} {γ : Set M} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The chart of a place: that of its constituent, seen from its slot. -/
def placeChart (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ℝ × ℂ → M :=
  χ (endConstituent x) ∘ slotRot (endSlot x)

/-- The domain of the chart of a place. -/
def placeDomain (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : Set (ℝ × ℂ) :=
  slotRot (endSlot x) ⁻¹' chartDomain (endConstituent x)

/-- The cylinder of an end, away from the vertical axis, lies in the domain of its place. -/
theorem mem_placeDomain (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ endCylinder)
    (h : 2 / 5 < ‖q.2‖) : q ∈ placeDomain x := by
  have hd := endCylinder_subset_diskLeafDomain hq
  rcases x with l | d | ⟨u, k⟩
  · show slotRot 0 q ∈ leafDomain
    rw [slotRot_zero]
    exact ⟨hd, h⟩
  · show slotRot 0 q ∈ diskLeafDomain
    rwa [slotRot_zero]
  · exact slotRot_mem_nodeDomain k hd

/-- The domain of a place is open. -/
theorem isOpen_placeDomain (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : IsOpen (placeDomain x) :=
  (isOpen_chartDomain _).preimage (continuous_iff_continuousAt.2 fun q =>
    (smoothPosAt_slotRot (endSlot x) q).continuousAt)

/-- The chart of a place is smooth and positive. -/
theorem placeChart_spec (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {q : ℝ × ℂ} (hq : q ∈ placeDomain x) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (placeChart χ x) q ∧ stdOr.PreservesAt o (placeChart χ x) q := by
  have hs := smoothPosAt_slotRot (endSlot x) q
  have hc := (hA.1 (endConstituent x)).contMDiffAt ((isOpen_chartDomain _).mem_nhds hq)
  exact ⟨hc.comp q hs.contMDiffAt, (hA.2.1 _ _ hq).2.comp hs.preservesAt
    (hc.mdifferentiableAt (by simp)) (hs.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- The cylinders of two ends meet only at one constituent, or in the band of an edge. -/
theorem eq_or_stdFlip_of_placeChart_eq (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {p q : ℝ × ℂ} (hp : p ∈ endCylinder)
    (hq : q ∈ endCylinder) (hpx : p ∈ placeDomain x) (hqy : q ∈ placeDomain y)
    (h : placeChart χ x p = placeChart χ y q) :
    (endConstituent x = endConstituent y ∧ slotRot (endSlot x) p = slotRot (endSlot y) q) ∨
      (x ≠ y ∧ (ends x).1 = (ends y).1 ∧ p ∈ stdOverlap ∧ q = stdFlip (twist (ends x).1) p) := by
  rcases (hA.2.2.2.2.2.2.1 _ _ _ _ hpx hqy).1 h with h | ⟨x', y', hne, he, hx, hy, r, hr, e1, e2⟩
  · exact .inl h
  · obtain rfl : x = x' := eq_of_endConstituent_eq_of_endSlot_eq hx.symm
      (PlaceSystem.slot_eq_of_endCylinder hp hr e1)
    obtain rfl : y = y' := eq_of_endConstituent_eq_of_endSlot_eq hy.symm
      (PlaceSystem.slot_eq_of_endCylinder hq (stdOverlap_stdFlip_mem _ hr) e2)
    obtain rfl := slotRot_injective _ e1
    exact .inr ⟨hne, he, hr, slotRot_injective _ e2⟩

/-- The charts of the two ends of an edge agree on its band. -/
theorem placeChart_stdFlip (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hne : x ≠ y) (he : (ends x).1 = (ends y).1)
    {q : ℝ × ℂ} (hq : q ∈ stdOverlap) (hx : q ∈ placeDomain x)
    (hy : stdFlip (twist (ends x).1) q ∈ placeDomain y) :
    placeChart χ y (stdFlip (twist (ends x).1) q) = placeChart χ x q :=
  ((hA.2.2.2.2.2.2.1 _ _ _ _ hx hy).2 (.inr ⟨x, y, hne, he, rfl, rfl, q, hq, rfl, rfl⟩)).symm

/-- A flip, twisted or not, maps into the same cylinders. -/
theorem stdFlip_mem_cylinder (b : Bool) {h r : ℝ} {q : ℝ × ℂ}
    (hq : stdFlip false q ∈ cylinder h r) : stdFlip b q ∈ cylinder h r := by
  rw [stdFlip_eq_turn, ← turn_flip_comm]
  exact turn_mem_cylinder b hq

/-- The twisted flip is injective. -/
theorem stdFlip_injective (b : Bool) : Injective (stdFlip b) := fun p p' e => by
  rw [stdFlip_eq_turn, stdFlip_eq_turn b p'] at e
  exact turn_injective _ (LeftInverse.injective stdFlip_false_involutive e)

/-- The twisted flip is smooth and positive. -/
theorem smoothPosAt_stdFlip' (b : Bool) (q : ℝ × ℂ) : SmoothPosAt (stdFlip b) q := by
  rw [show stdFlip b = stdFlip false ∘ turn b from funext (stdFlip_eq_turn _)]
  exact SmoothPosAt.comp (smoothPosAt_stdFlip _) (smoothPosAt_turn b q)

/-- A diffeomorphism of the model which fixes the flipped inner cylinder preserves the
orientation. -/
theorem preservesAt_of_eq_self (Ψ : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ))
    (h : ∀ p ∈ stdFlip false '' innerCylinder, Ψ p = p) (p : ℝ × ℂ) :
    stdOr.PreservesAt stdOr Ψ p := by
  have hn : innerCylinder ∈ nhds ((0 : ℝ), (1 : ℂ)) := by
    have h1 : ContinuousAt (fun q : ℝ × ℂ => |q.1|) (0, 1) := continuous_fst.abs.continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℂ => ‖q.2 - 1‖) (0, 1) :=
      (continuous_snd.sub continuous_const).norm.continuousAt
    filter_upwards [h1.eventually_lt continuousAt_const (by norm_num : |(0 : ℝ)| < 92 / 100),
      h2.eventually_lt continuousAt_const (by norm_num : ‖(1 : ℂ) - 1‖ < 208 / 100)]
      with q h1 h2 using ⟨h1.le, h2.le⟩
  have hev : id =ᶠ[nhds (stdFlip false (0, 1))] Ψ := by
    have := continuous_stdFlip_false.continuousAt.preimage_mem_nhds
      (x := stdFlip false (0, 1)) (by rwa [stdFlip_false_involutive])
    filter_upwards [this] with q hq
    exact (h q (mem_flip_image.2 hq)).symm
  exact ((stdOr.preservesAt_id _).congr_of_eventuallyEq
    hev).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun y _ => Ψ.isLocalDiffeomorph y) (mem_univ _) (mem_univ p)

/-- **The chart of an edge at a node.**  For an edge with an end at slot `s` of a node there is an
embedding of a neighbourhood of the support of the surgery on the edge.  The image of the support
avoids the solid tori of all other edges, except for the one at a given other slot `a`. -/
theorem exists_edgeChart (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {v : Fin nn}
    {a s : Fin 3} (ha : a ≠ s) {y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hy : y ≠ .inr (.inr (v, s))) (hya : y ≠ .inr (.inr (v, a)))
    (he : (ends y).1 = (ends (.inr (.inr (v, s)))).1) :
    ∃ (D : Set (ℝ × ℂ)) (j : ℝ × ℂ → M), IsOpen D ∧ edgeSupport ⊆ D ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ j D ∧ InjOn j D ∧ (∀ p ∈ D, stdOr.PreservesAt o j p) ∧
      (∀ q ∈ tubeRegion, j q = placeChart χ y q) ∧
      (∀ q ∈ tubeRegion, j (stdFlip false q) =
        placeChart χ (.inr (.inr (v, s))) (turn (twist (ends y).1) q)) ∧
      ∀ z, z ≠ .inr (.inr (v, a)) → (ends z).1 ≠ (ends y).1 → ∀ q ∈ tubeRegion,
        placeChart χ z q ∉ j '' edgeSupport := by
  classical
  set x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 := .inr (.inr (v, s)) with hx
  set b := twist (ends y).1 with hb
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := exists_nodeShear (σ := s - a) (sub_ne_zero.2 ha.symm)
  -- the third slot
  have hslot : ∀ a s k : Fin 3, a ≠ s → k ≠ s → k ≠ a → k - s = s - a := by decide
  let D₁ : Set (ℝ × ℂ) := {q | |q.1| < 92 / 100 ∧ ‖q.2 - 1‖ < 208 / 100 ∧ 2 / 5 < ‖q.2‖ ∧
    91 / 100 < |(Ψ (slotRot (s - a) q)).1|}
  let D₂ : Set (ℝ × ℂ) := {q | |q.1| < 91 / 100 ∧ ‖(stdFlip false q).2 - 1‖ < 208 / 100}
  let X : ℝ × ℂ → M := fun q => placeChart χ x (Ψ.symm (stdFlip b q))
  let j : ℝ × ℂ → M := fun q => if q ∈ D₁ then placeChart χ y q else X q
  have hD₁ : IsOpen D₁ := by
    have hc : Continuous (slotRot (s - a)) := continuous_iff_continuousAt.2 fun q =>
      (smoothPosAt_slotRot _ q).continuousAt
    exact (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd.norm).inter
          (isOpen_lt continuous_const (continuous_fst.comp (Ψ.continuous.comp hc)).abs)))
  have hD₂ : IsOpen D₂ := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt ((continuous_snd.comp continuous_stdFlip_false).sub continuous_const).norm
      continuous_const)
  have hin₁ : ∀ q ∈ D₁, q ∈ innerCylinder := fun q hq => ⟨hq.1.le, hq.2.1.le⟩
  have hpl₁ : ∀ q ∈ D₁, q ∈ placeDomain y := fun q hq =>
    mem_placeDomain y (innerCylinder_subset (hin₁ q hq)) hq.2.2.1
  have hplx : ∀ q ∈ endCylinder, q ∈ placeDomain x := fun q hq =>
    slotRot_mem_nodeDomain s (endCylinder_subset_diskLeafDomain hq)
  have hflip₂ : ∀ q ∈ D₂, stdFlip b q ∈ cylinder (91 / 100) (208 / 100) := fun q hq =>
    stdFlip_mem_cylinder b ⟨by simpa [stdFlip_false_apply] using hq.1.le, hq.2.le⟩
  have hin₂ : ∀ q ∈ D₂, Ψ.symm (stdFlip b q) ∈ innerCylinder := fun q hq => by
    have e : Ψ (Ψ.symm (stdFlip b q)) = stdFlip b q := Ψ.apply_symm_apply _
    obtain ⟨f1, f2⟩ := hflip₂ q hq
    refine ⟨h4 _ (by rwa [e]), ?_⟩
    rw [← h1, e]
    exact f2
  have hfix : ∀ q ∈ innerCylinder, Ψ (stdFlip b q) = stdFlip b q := fun q hq =>
    h2 _ (.inr ⟨_, turn_mem_cylinder b hq, (stdFlip_eq_turn b q).symm⟩)
  have hfix' : ∀ p, Ψ p = p → Ψ.symm p = p := fun p hp => by
    conv_lhs => rw [← hp]
    exact Ψ.symm_apply_apply p
  have hj₁ : ∀ q ∈ D₁, j q = placeChart χ y q := fun q hq => if_pos hq
  have hj₂ : ∀ q ∈ D₂, j q = X q := fun q hq => by
    by_cases hq₁ : q ∈ D₁
    · have hi := innerCylinder_subset (hin₁ q hq₁)
      have hf : stdFlip false q ∈ endCylinder :=
        cylinder_mono (h := 91 / 100) (r := 208 / 100) (by norm_num) (by norm_num)
          ⟨by simpa [stdFlip_false_apply] using hq.1.le, hq.2.le⟩
      have hov : q ∈ stdOverlap := diskLeafDomain_inter_flip.subset
        ⟨endCylinder_subset_diskLeafDomain hi,
          mem_flip_image.2 (endCylinder_subset_diskLeafDomain hf)⟩
      rw [hj₁ q hq₁]
      show _ = placeChart χ x (Ψ.symm (stdFlip b q))
      rw [hfix' _ (hfix q (hin₁ q hq₁))]
      exact (placeChart_stdFlip hA hy he hov (hpl₁ q hq₁)
        (hplx _ (stdFlip_mem_cylinder b hf))).symm
    · exact if_neg hq₁
  have ht₁ : ∀ q ∈ tubeRegion, q ∈ D₁ := fun q hq => by
    obtain ⟨b1, b2, b3⟩ := tubeRegion_bounds hq
    have h := norm_sub_le q.2 1
    rw [norm_one] at h
    exact ⟨by linarith, by linarith, by linarith, h3 q hq⟩
  have ht₂ : ∀ q ∈ cylinder (9 / 10) (206 / 100), stdFlip false q ∈ D₂ := fun q ⟨b1, b2⟩ =>
    ⟨by rw [stdFlip_false_apply]; linarith, by rw [stdFlip_false_involutive]; linarith⟩
  have hX₂ : ∀ q, X (stdFlip false q) = placeChart χ x (Ψ.symm (turn b q)) := fun q => by
    show placeChart χ x (Ψ.symm (stdFlip b (stdFlip false q))) = _
    rw [stdFlip_eq_turn, turn_flip_comm, stdFlip_false_involutive]
  -- the far end is smooth, positive
  have hX : ∀ q ∈ D₂, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ X q ∧ stdOr.PreservesAt o X q := fun q hq => by
    obtain ⟨c1, c2⟩ := placeChart_spec hA (hplx _ (innerCylinder_subset (hin₂ q hq)))
    have hs := smoothPosAt_stdFlip' b q
    have c3 : stdOr.PreservesAt stdOr (Ψ.symm ∘ stdFlip b) q :=
      (preservesAt_of_eq_self Ψ.symm (fun p hp => hfix' p (h2 p (.inr hp))) _).comp hs.preservesAt
        (Ψ.symm.contMDiff.mdifferentiable (by simp) _) (hs.contMDiffAt.mdifferentiableAt (by simp))
    have c4 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Ψ.symm ∘ stdFlip b) q :=
      (Ψ.symm.contMDiff _).comp q hs.contMDiffAt
    exact ⟨ContMDiffAt.comp (g := placeChart χ x) (f := Ψ.symm ∘ stdFlip b) q c1 c4,
      Manifold.Orientation.PreservesAt.comp (f := Ψ.symm ∘ stdFlip b) c2 c3
        (c1.mdifferentiableAt (by simp)) (c4.mdifferentiableAt (by simp))⟩
  have hj : ∀ q ∈ D₁ ∪ D₂, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ j q ∧ stdOr.PreservesAt o j q := by
    rintro q (hq | hq)
    · have hev : j =ᶠ[nhds q] placeChart χ y := Filter.eventually_of_mem (hD₁.mem_nhds hq) hj₁
      obtain ⟨c1, c2⟩ := placeChart_spec hA (hpl₁ q hq)
      exact ⟨c1.congr_of_eventuallyEq hev, c2.congr_of_eventuallyEq hev.symm⟩
    · have hev : j =ᶠ[nhds q] X := Filter.eventually_of_mem (hD₂.mem_nhds hq) hj₂
      obtain ⟨c1, c2⟩ := hX q hq
      exact ⟨c1.congr_of_eventuallyEq hev, c2.congr_of_eventuallyEq hev.symm⟩
  -- a point at another slot of the node, except for `a`, is not seen from the far end
  have hoff : ∀ z, z ≠ x → z ≠ .inr (.inr (v, a)) → endConstituent z = endConstituent x →
      ∀ q p, 91 / 100 < |(Ψ (slotRot (s - a) q)).1| →
        slotRot (endSlot z) q = slotRot (endSlot x) p → 91 / 100 < |(Ψ p).1| := by
    rintro (l | d | ⟨u, k⟩) hz hza hc q p hq e
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd (Sum.inr_injective hc) Sum.inl_ne_inr
    · obtain rfl : u = v := Sum.inr_injective (Sum.inr_injective hc)
      have hp : p = slotRot (s - a) q := by
        refine slotRot_injective s ?_
        rw [slotRot_add, ← hslot a s k ha (fun h => hz (by rw [h])) fun h => hza (by rw [h]),
          add_sub_cancel]
        exact e.symm
      rwa [hp]
  have hcross : ∀ q ∈ D₁, ∀ q' ∈ D₂, j q = j q' → q = q' := fun q hq q' hq' e => by
    rw [hj₁ q hq, hj₂ q' hq'] at e
    have hq₂ := innerCylinder_subset (hin₂ q' hq')
    rcases eq_or_stdFlip_of_placeChart_eq hA (innerCylinder_subset (hin₁ q hq)) hq₂ (hpl₁ q hq)
      (hplx _ hq₂) e with ⟨hc, e'⟩ | ⟨-, -, -, e'⟩
    · have := hoff y hy hya hc q _ hq.2.2.2 e'
      rw [show Ψ (Ψ.symm (stdFlip b q')) = stdFlip b q' from Ψ.apply_symm_apply _] at this
      exact absurd (hflip₂ q' hq').1 (not_le.2 this)
    · refine (stdFlip_injective b ?_).symm
      rw [← hfix q (hin₁ q hq), hb, ← e']
      exact (Ψ.apply_symm_apply _).symm
  refine ⟨D₁ ∪ D₂, j, hD₁.union hD₂, ?_, fun q hq => (hj q hq).1.contMDiffWithinAt, ?_,
    fun q hq => (hj q hq).2, fun q hq => hj₁ q (ht₁ q hq), fun q hq => ?_, ?_⟩
  · rintro _ (hq | ⟨q, hq, rfl⟩)
    · exact .inl (ht₁ _ hq)
    · exact .inr (ht₂ q hq)
  · rintro q (hq | hq) q' (hq' | hq') e
    · rw [hj₁ q hq, hj₁ q' hq'] at e
      rcases eq_or_stdFlip_of_placeChart_eq hA (innerCylinder_subset (hin₁ q hq))
        (innerCylinder_subset (hin₁ q' hq')) (hpl₁ q hq) (hpl₁ q' hq') e with h | h
      · exact slotRot_injective _ h.2
      · exact absurd rfl h.1
    · exact hcross q hq q' hq' e
    · exact (hcross q' hq' q hq e.symm).symm
    · rw [hj₂ q hq, hj₂ q' hq'] at e
      have h := innerCylinder_subset (hin₂ q hq)
      have h' := innerCylinder_subset (hin₂ q' hq')
      rcases eq_or_stdFlip_of_placeChart_eq hA h h' (hplx _ h) (hplx _ h') e with h | h
      · exact stdFlip_injective b (Ψ.symm.injective (slotRot_injective _ h.2))
      · exact absurd rfl h.1
  · have hb' := tubeRegion_bounds hq
    rw [hj₂ _ (ht₂ q ⟨by linarith, by linarith⟩), hX₂,
      hfix' _ (h2 _ (.inl (turn_mem_tubeRegion b hq)))]
  · rintro z hza hzy q hq ⟨r, hr | ⟨r, hr, rfl⟩, e⟩
    · rw [hj₁ r (ht₁ r hr)] at e
      rcases eq_or_stdFlip_of_placeChart_eq hA (innerCylinder_subset (hin₁ r (ht₁ r hr)))
        (innerCylinder_subset (hin₁ q (ht₁ q hq))) (hpl₁ r (ht₁ r hr))
        (mem_placeDomain z (innerCylinder_subset (hin₁ q (ht₁ q hq))) (ht₁ q hq).2.2.1) e
        with ⟨hc, e'⟩ | h
      · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hq
        obtain ⟨⟨t', w'⟩, ⟨-, hw'⟩, rfl⟩ := hr
        refine slotRot_stdTube_ne_of_ne (fun hs => hzy ?_) t' t
          ((mem_closedBall_zero_iff.1 hw').trans (by norm_num))
          ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) e'
        rw [eq_of_endConstituent_eq_of_endSlot_eq hc hs]
      · exact hzy h.2.1.symm
    · rw [hj₂ _ (ht₂ r hr)] at e
      have hp := innerCylinder_subset (hin₂ _ (ht₂ r hr))
      rcases eq_or_stdFlip_of_placeChart_eq hA (innerCylinder_subset (hin₁ q (ht₁ q hq))) hp
        (mem_placeDomain z (innerCylinder_subset (hin₁ q (ht₁ q hq))) (ht₁ q hq).2.2.1)
        (hplx _ hp) e.symm with ⟨hc, e'⟩ | h
      · have h := hoff z (fun h => hzy (by rw [h, he])) hza hc q _ (h3 q hq) e'
        rw [show Ψ (Ψ.symm (stdFlip b (stdFlip false r))) = _ from Ψ.apply_symm_apply _] at h
        exact absurd (hflip₂ _ (ht₂ r hr)).1 (not_le.2 h)
      · exact hzy (h.2.1.trans he.symm)

/-- **Surgery on an edge at a node** is realised inside the manifold, away from the solid tori of
all other edges except for the one at a given other slot of the node. -/
theorem exists_edgeExchange [T2Space M] [CompleteSpace E]
    (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {κ : Fin ne × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 → κ (ends x) (t, w) = placeChart χ x (stdTube (t, w))) {v : Fin nn}
    {a s : Fin 3} (ha : a ≠ s) {y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hy : y ≠ .inr (.inr (v, s))) (hya : y ≠ .inr (.inr (v, a)))
    (he : (ends y).1 = (ends (.inr (.inr (v, s)))).1) :
    ∃ (ν : Bool → ℝ × ℂ → M) (f : M → M) (S : Set M),
      IsSupportedExchange o (fun c => κ ((ends y).1, c)) ν f S ∧
        ∀ z, z ≠ .inr (.inr (v, a)) → (ends z).1 ≠ (ends y).1 → ∀ t (w : ℂ), ‖w‖ < 1 →
          κ (ends z) (t, w) ∉ S := by
  obtain ⟨D, j, hD, hS, hj, hinj, hor, hjy, hjx, hav⟩ := exists_edgeChart hA ha hy hya he
  have htube : ∀ t (w : ℂ), ‖w‖ < 1 → stdTube (t, w) ∈ tubeRegion := fun t w hw =>
    stdTube_mem_tubeRegion t (hw.le.trans (by norm_num))
  obtain ⟨ν, f, h, -⟩ := exists_supportedExchange_comp isSupportedExchange_edge hD
    ⟨_, hS (.inl (htube 0 0 (by simp)))⟩ hS hj hinj hor
  let i : Bool ≃ Fin 1 × Bool :=
    { toFun c := (0, xor c (ends y).2)
      invFun z := xor z.2 (ends y).2
      left_inv c := by simp
      right_inv z := by simp [Prod.ext_iff, Fin.eq_zero] }
  refine ⟨_, f, _, (h.reindex i).turn_congr (fun c => xor c (ends y).2 && twist (ends y).1)
    fun c t w hw => ?_, fun z hz hzy t w hw => ?_⟩
  · by_cases hc : c = (ends y).2
    · subst hc
      show κ (ends y) (t, w) = _
      simp only [hκ y t w hw.le, i, Equiv.coe_fn_mk, Bool.xor_self, Bool.false_and]
      exact (hjy _ (htube t w hw)).symm
    · have hxor : xor c (ends y).2 = true := by simpa [bne_iff_ne] using hc
      have hx : ends (.inr (.inr (v, s))) = ((ends y).1, c) := by
        refine Prod.ext he.symm ?_
        by_contra h
        refine hy (ends.injective (Prod.ext he ?_))
        revert h hc
        cases c <;> cases (ends y).2 <;> cases (ends (.inr (.inr (v, s)))).2 <;> simp
      rw [← hx, hκ _ t w hw.le]
      show _ = j (edgeTubes (0, xor c (ends y).2) (turn (xor c (ends y).2 && _) (t, w)))
      rw [hxor, Bool.true_and]
      refine ((hjx (stdTube (turn _ (t, w))) (htube _ _ ((norm_turn_snd _ _).trans_lt hw))).trans
        ?_).symm
      rw [turn_stdTube, turn_turn]
  · rw [hκ z t w hw.le]
    exact hav z hz hzy _ (htube t w hw)

/-- A node of a connected clasper with at least two nodes lies on an edge to another node. -/
theorem exists_isKept_slot [IsEmpty (Fin nd)] (hc : (incidenceGraph ends).Connected) (hn : 2 ≤ nn)
    (v : Fin nn) : ∃ a, IsKept ends v (ends (.inr (.inr (v, a)))).1 := by
  have : Nontrivial (Fin nn) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨u, hu, h⟩ := (nodeGraph_connected hc (by omega)).preconnected.exists_adj_of_nontrivial v
  obtain ⟨k, k', e⟩ : ∃ k k', (ends (.inr (.inr (v, k)))).1 = (ends (.inr (.inr (u, k')))).1 := by
    rcases h with ⟨k, k', e⟩ | ⟨k, k', e⟩
    exacts [⟨k, k', e⟩, ⟨k', k, e.symm⟩]
  exact ⟨k, fun _ _ => ⟨u, k', hu.symm, e.symm⟩⟩

/-- **Surgery on the edges which are not kept** is realised inside the manifold. -/
theorem exists_exchange_notKept [T2Space M] [CompleteSpace E] [IsEmpty (Fin nd)]
    (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hc : (incidenceGraph ends).Connected)
    (hn : 2 ≤ nn) {κ : Fin ne × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 → κ (ends x) (t, w) = placeChart χ x (stdTube (t, w))) {v : Fin nn}
    [Nonempty {e // ¬ IsKept ends v e}] :
    ∃ (ν : {e // ¬ IsKept ends v e} × Bool → ℝ × ℂ → M) (f : M → M) (S : Set M),
      IsSupportedExchange o (fun z : {e // ¬ IsKept ends v e} × Bool => κ (z.1, z.2)) ν f S := by
  classical
  obtain ⟨a, ha⟩ := exists_isKept_slot hc hn v
  have key : ∀ e : {e // ¬ IsKept ends v e}, ∃ (ν : Bool → ℝ × ℂ → M) (f : M → M) (S : Set M),
      IsSupportedExchange o (fun c => κ (e, c)) ν f S ∧ ∀ e' : {e // ¬ IsKept ends v e}, e' ≠ e →
        ∀ c t (w : ℂ), ‖w‖ < 1 → κ (e', c) (t, w) ∉ S := by
    rintro ⟨e, he⟩
    obtain ⟨s, hs, -⟩ : ∃ s, (ends (.inr (.inr (v, s)))).1 = e ∧ _ := by
      simpa only [IsKept, not_forall, exists_prop] using he
    obtain ⟨y, hy⟩ := ends.surjective (e, !(ends (.inr (.inr (v, s)))).2)
    have hy1 : (ends y).1 = e := by rw [hy]
    obtain ⟨ν, f, S, h, hS⟩ := exists_edgeExchange hA hκ (a := a) (s := s) (v := v) (y := y)
      (fun h => he (by rw [← hs, ← h]; exact ha))
      (fun h => by rw [h] at hy; exact Bool.self_ne_not _ (congrArg Prod.snd hy))
      (fun h => he (by rw [← hy1, h]; exact ha)) (hy1.trans hs.symm)
    rw [hy1] at h hS
    refine ⟨ν, f, S, h, fun e' he' c t w hw => ?_⟩
    obtain ⟨z, hz⟩ := ends.surjective (e'.1, c)
    have hz1 : (ends z).1 = e'.1 := by rw [hz]
    rw [← hz]
    exact hS z (fun h => e'.2 (by rw [← hz1, h]; exact ha))
      (fun h => he' (Subtype.ext (hz1.symm.trans h))) t w hw
  choose ν f S h hS using key
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := {e // ¬ IsKept ends v e}))
  let i : {e // ¬ IsKept ends v e} ≃ Fin (n + 1) := (Fintype.equivFin _).trans (finCongr hn')
  obtain ⟨ν', f', h', -⟩ := IsSupportedExchange.exists_of_fin (fun m => h (i.symm m))
    (fun m => (h (i.symm m)).apply_of_notMem) fun m m' hm c t w hw =>
      hS _ _ (fun e => hm.ne' (i.symm.injective e)) c t w hw
  have := h'.reindex (i.prodCongr (Equiv.refl Bool))
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Equiv.symm_apply_apply, Prod.map_snd,
    Equiv.coe_refl, id_eq] at this
  exact ⟨_, _, _, this⟩

end FurtherTheory.HomologyCylinders

end
