/-
Nearly flat connections over a closed orbifold of dimension three.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapForms
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Functions
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FiniteBundles
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.IrreducibleParts
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Map
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Global

/-!
# Nearly flat connections

Over a closed orbifold of dimension three whose singular points have codimension two, a connection
with small curvature is irreducible over a region if the flat connections on its bundle are.  The
bound on the curvature is the same for all bundles.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_eventually_isBundleMap`
* `FurtherProofs.Orbifold.exists_forall_isIrreducibleOver`
-/

open scoped Manifold Quaternion Topology
open Set Filter TopologicalSpace
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [T2Space X] [CompactSpace X]
  {T : MetricFrame (𝓡 3) X 3}

/-- **Finitely many bundles** have connections with bounded curvature: along an ultrafilter they are
isomorphic to a fixed one of them. -/
theorem MetricFrame.exists_eventually_isBundleMap {κ : Type*} (l : Ultrafilter κ)
    {F : κ → QuaternionBundle T} {a : κ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : ∀ k, (F k).IsConnection (a k)) {C : ℝ} (hC : ∀ k x, ‖(F k).curvatureForm (a k) x‖ ≤ C) :
    ∃ k₀, ∀ᶠ k in l, ∃ Φ c, (F k).IsBundleMap (F k₀) (.refl X) Φ 1 c := by
  by_contra! h
  obtain ⟨k, -, hk⟩ := exists_seq_of_forall_finset_exists (fun _ => True)
    (fun i j => ∀ Φ c, ¬(F j).IsBundleMap (F i) (.refl X) Φ 1 c) fun s _ => by
      have h1 : ∀ᶠ j in l, ∀ i ∈ s, ∀ Φ c, ¬(F j).IsBundleMap (F i) (.refl X) Φ 1 c :=
        (Finset.eventually_all s).2 fun i _ => h i
      exact h1.exists.imp fun _ h => ⟨trivial, h⟩
  obtain ⟨m, hm⟩ := T.exists_isBundleMap_of_norm_curvatureForm_le C
  obtain ⟨i, j, Φ, c, hij, h1⟩ := hm (fun i => F (k i)) (fun i => a (k i)) (fun i => ha _)
    fun i x => hC _ x
  rcases lt_or_gt_of_ne hij with h2 | h2
  · have h3 := h1.symm (F (k i)).toMetricBundle.isIdentification_refl.toIsIdentification.isPositive
    simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq,
      Pi.one_apply, inv_one] at h3
    exact hk i j h2 _ _ h3
  · exact hk j i h2 _ _ h1

variable [MeasurableSpace X] [BorelSpace X] {R : Set X}

omit [T2Space X] [CompactSpace X] in
/-- The curvature of nearly critical connections of the Chern-Simons function. -/
private theorem norm_curvatureForm_le {F : QuaternionBundle T}
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) {r : ℝ}
    (h : ∀ x, ‖(0 : SliceTerm F).gradient a x‖ ≤ r) (x : X) : ‖F.curvatureForm a x‖ ≤ 3 * r := by
  have h1 (i j : Fin 3) : ‖F.curvature a i j x‖ ≤ r := by
    refine ((0 : SliceTerm F).norm_curvature_le ha i j x).trans ?_
    rw [show (0 : SliceTerm F).bound = 0 from add_zero _, NNReal.coe_zero, add_zero]
    exact h x
  have h2 (i j : Fin 3) : ‖F.curvature a i j x‖ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h1 i j) 2
  refine abs_le_of_sq_le_sq' ?_ ((norm_nonneg _).trans (h1 0 0) |>.trans ?_) |>.2
  · simp only [PiLp.norm_sq_eq_of_L2, QuaternionBundle.curvatureForm, Fin.sum_univ_three]
    linarith [h2 0 0, h2 0 1, h2 0 2, h2 1 0, h2 1 1, h2 1 2, h2 2 0, h2 2 1, h2 2 2]
  · linarith [(norm_nonneg _).trans (h1 0 0)]

/-- **Nearly flat connections** over a connected orbifold. -/
private theorem exists_forall_of_connectedSpace [ConnectedSpace X]
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ) (hR : IsOpen R) (hR' : IsPreconnected R)
    (hR0 : R.Nonempty) : ∃ r > 0, ∀ (F : QuaternionBundle T) (a), F.IsConnection a →
      (∀ x, ‖(0 : SliceTerm F).gradient a x‖ ≤ r) → ∃ b, (0 : SliceTerm F).IsCritical b ∧
        (F.IsIrreducibleOver R b → F.IsIrreducibleOver R a) := by
  by_contra! hcon
  choose F a ha hg hirr using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let l : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨k₀, hk₀⟩ := T.exists_eventually_isBundleMap l ha (C := 3) fun n x =>
    (norm_curvatureForm_le (ha n) (hg n) x).trans (by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [n.cast_nonneg (α := ℝ)]
      linarith)
  -- the connections on a fixed bundle
  have hA (n : ℕ) : ∃ A, (F k₀).IsConnection A ∧
      ((∃ Φ c, (F n).IsBundleMap (F k₀) (.refl X) Φ 1 c) →
        (∀ x, ‖(0 : SliceTerm (F k₀)).gradient A x‖ ≤ 1 / ((n : ℝ) + 1)) ∧
          ∀ B, (0 : SliceTerm (F k₀)).IsCritical B →
            (F k₀).IsIrreducibleOver R B ∧ ¬(F k₀).IsIrreducibleOver R A) := by
    by_cases h1 : ∃ Φ c, (F n).IsBundleMap (F k₀) (.refl X) Φ 1 c
    · obtain ⟨Φ, c, h1⟩ := h1
      obtain ⟨G, hG, hG', hGc, -⟩ := h1.exists_carry (S := 0) (S' := 0) fun _ _ _ _ _ => rfl
      refine ⟨G (a n), (hG' _).2 (ha n), fun _ => ⟨fun x => ?_, fun B hB => ?_⟩⟩
      · have h2 := h1.gradient_eq (S := 0) (S' := 0) (fun _ _ _ _ _ => rfl) ((hG' _).2 (ha n))
          ((hG _ _).1 rfl) x
        rw [← FurtherProofs.InstantonKnot.norm_formMap_one (Φ x).symm, ← h2]
        exact hg n x
      · have h2 := (hG _ B).2 fun _ => rfl
        obtain ⟨h3, h4⟩ := hirr n _ ((hGc _).1 (h2.symm ▸ hB))
        exact ⟨(h1.isIrreducibleOver_iff fun _ => rfl).1 h3, fun h5 =>
          h4 ((h1.isIrreducibleOver_iff ((hG _ _).1 rfl)).2 h5)⟩
    · exact ⟨a k₀, ha k₀, fun h2 => (h1 h2).elim⟩
  choose A hA hAi using hA
  obtain ⟨b, hb, hlim⟩ := (0 : SliceTerm (F k₀)).exists_isCritical (l := l) hA fun ε hε => by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε
    exact (hk₀.and (h0.filter_mono Nat.hyperfilter_le_atTop)).mono fun n hn x =>
      ((hAi n hn.1).1 x).trans hn.2
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => F k₀
  obtain ⟨V⟩ := hV ()
  obtain ⟨_, hx, x, rfl⟩ := hU.dense.inter_open_nonempty R hR hR0
  obtain ⟨n₀, hn₀⟩ := hk₀.exists
  obtain ⟨Λ, -, hΛ, r, hr, h1⟩ := V.exists_finite_span_eq_top hb.1
    (V.span_loopTransports_eq_top hU hR hR' hb.1 ((hAi n₀ hn₀).2 b hb).1 hx)
  obtain ⟨n, ⟨u, hu, hub⟩, hn⟩ := ((hlim r hr).and hk₀).exists
  have hB := (hA n).gaugeTransform hu
  refine ((hAi n hn).2 b hb).2 (.of_gaugeTransform hu (V.isIrreducibleOver_of_span hU hR hR' hB hx
    (top_le_iff.1 ((h1 _ hB hub).ge.trans (Submodule.span_mono ?_)))))
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨c, (hΛ c hc).1, (hΛ c hc).2, rfl⟩

/-- Nearly flat connections over an orbifold with finitely many connected parts. -/
private theorem exists_forall_of_parts (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ)
    (hR : IsOpen R) {κ : Type*} [Finite κ] {P : κ → Opens X} (hP : ∀ k, IsClosed (P k : Set X))
    (hPc : ∀ k, IsConnected (P k : Set X)) (hu : ∀ x, ∃! k, x ∈ P k)
    (hR' : ∀ k, IsPreconnected (R ∩ P k)) (hR0 : ∀ k, (R ∩ P k).Nonempty) :
    ∃ r > 0, ∀ (F : QuaternionBundle T) (a), F.IsConnection a →
      (∀ x, ‖(0 : SliceTerm F).gradient a x‖ ≤ r) →
        (∀ b, (0 : SliceTerm F).IsCritical b → F.IsIrreducibleOver R b) →
          F.IsIrreducibleOver R a := by
  have := Fintype.ofFinite κ
  have (k : κ) : Nonempty (P k) := (hPc k).nonempty.to_subtype
  have (k : κ) : CompactSpace (P k) := isCompact_iff_compactSpace.1 (hP k).isCompact
  have (k : κ) : ConnectedSpace (P k) := isConnected_iff_connectedSpace.1 (hPc k)
  have hv (k : κ) : IsPreconnected (Subtype.val ⁻¹' R : Set (P k)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    exact ((Subtype.image_preimage_coe _ R).trans (Set.inter_comm _ _)).symm ▸ hR' _
  choose r hr h using fun k => exists_forall_of_connectedSpace (T := T.onPart (P k))
    (hX.preimage_val (coverOver (𝓡 3) (P k))) (hR.preimage continuous_subtype_val) (hv k)
      ((hR0 k).elim fun y hy => ⟨⟨y, hy.2⟩, hy.1⟩)
  obtain ⟨δ, hδr, hδ⟩ : ∃ δ : ℝ, (∀ k, δ ≤ r k) ∧ 0 < δ := by
    have hle {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ r :=
      mem_of_superset (Ioc_mem_nhdsGT hr) fun _ h => h.2
    exact ((eventually_all.2 fun k => hle (hr k)).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun F a ha hg hirr => ?_⟩
  -- the restrictions to the parts
  let j (k : κ) := (P k).openPartialHomeomorphSubtypeCoe inferInstance
  have hj (k : κ) : F.toMetricBundle.IsClopenPart (F.onPart (P k)).toMetricBundle (j k) :=
    F.toMetricBundle.isClopenPart_onPart (hP k) inferInstance
  have hr0 : SliceTerm.AreRestrictions (fun k => (0 : SliceTerm (F.onPart (P k))))
      (0 : SliceTerm F) j :=
    ⟨⟨fun k => (hj k).isIdentification.toIsIdentification, fun k => (hj k).source_eq, fun x => by
      simpa [j] using hu x⟩, fun k => (hj k).isIdentification, fun _ _ _ => rfl⟩
  choose b hb hba using fun k => h k (F.onPart (P k)) (a ∘ j k) ((hj k).isConnection_comp ha)
    fun x => ((congrArg norm (congrFun (hr0.gradient_comp ha) x)).trans_le (hg _)).trans (hδr k)
  obtain ⟨B, hB, hBb⟩ := hr0.exists_isCritical hb
  exact QuaternionBundle.isIrreducibleOver_of_parts hj (fun x => (hu x).exists.imp fun k hk =>
    ⟨⟨x, hk⟩, rfl⟩) fun k => hba k (hBb k ▸ (hirr B hB).comp (hj k))

/-- **Nearly flat connections** are irreducible over a region if the flat connections on their
bundle are.  The region is connected in each component. -/
theorem exists_forall_isIrreducibleOver (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ)
    (hR : IsOpen R) (hR' : ∀ x, IsPreconnected (R ∩ connectedComponent x))
    (hR0 : ∀ x, (R ∩ connectedComponent x).Nonempty) : ∃ r > 0, ∀ (F : QuaternionBundle T) (a),
      F.IsConnection a → (∀ x, ‖(0 : SliceTerm F).gradient a x‖ ≤ r) →
        (∀ b, (0 : SliceTerm F).IsCritical b → F.IsIrreducibleOver R b) →
          F.IsIrreducibleOver R a := by
  have := locallyConnectedSpace_quotient (𝓡 3) X
  have : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have := finite_of_compact_of_discrete (X := ConnectedComponents X)
  let P (c : ConnectedComponents X) : Opens X :=
    ⟨connectedComponent c.out, isOpen_connectedComponent⟩
  exact exists_forall_of_parts hX hR (P := P) (fun _ => isClosed_connectedComponent)
    (fun _ => isConnected_connectedComponent) (fun x => ⟨x,
      ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq _).symm, fun c hc =>
        (Quotient.out_eq c).symm.trans (ConnectedComponents.coe_eq_coe'.2 hc).symm⟩)
    (fun _ => hR' _) fun _ => hR0 _

end FurtherProofs.Orbifold
