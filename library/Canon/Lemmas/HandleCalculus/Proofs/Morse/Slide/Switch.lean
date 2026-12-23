/-
Ordered pairs of pseudo-gradients have joined nodes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Segment
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Sweep
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Switching between two pseudo-gradients of one ordered function

Two pseudo-gradients of a function with ordered values which agree near its critical points have,
at the zeros of index two, common boxes in increasing order of the values.  Narrowed enough they
give nodes of both fields on the level below these values, which the sweep joins.

## Main results

* `HandleCalculus.Cerf.exists_sortedBoxes`: boxes in given neighbourhoods, sorted by the value;
* `HandleCalculus.Cerf.isFieldNode_sideTube`: the node of good boxes;
* `HandleCalculus.Rechart.IsOrderedPair.eqvGen_isKeptMove_of_limits`: ordered pairs whose segment
  has flows with limits have nodes joined by moves which are no births;
* `HandleCalculus.Rechart.IsOrderedPair.eqvGen_isMove`: ordered pairs have joined nodes;
* `HandleCalculus.Rechart.areNodesJoined_self`: the nodes of one function are joined.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Rechart
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {g : M → ℝ} {a : ℝ}

/-- The zeros of index two have disjoint boxes in given neighbourhoods, in increasing order of
distinct values. -/
theorem exists_sortedBoxes
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) (hfin : {p | IsLinearZero X p 2}.Finite)
    (hg : InjOn g {p | IsLinearZero X p 2}) (V : M → Set M)
    (hV : ∀ p, IsLinearZero X p 2 → V p ∈ 𝓝 p) :
    ∃ (m : ℕ) (c : Fin m → ℂ × ℂ → M), (∀ i, IsFlowBox φ (c i)) ∧
      (Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)) ∧
      (∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p) ∧ (∀ i, c i '' boxDomain ⊆ V (c i 0)) ∧
      StrictMono fun i => g (c i 0) := by
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  obtain ⟨m, e⟩ := Finite.exists_equiv_fin {p | IsLinearZero X p 2} (h := hfin.to_subtype)
  obtain ⟨e⟩ := e
  set σ := Tuple.sort fun i => g (e.symm i : M)
  set p : Fin m → M := fun i => (e.symm (σ i) : M)
  have hp : ∀ i, IsLinearZero X (p i) 2 := fun i => (e.symm (σ i)).2
  have hinj : Injective p := fun i j h => σ.injective (e.symm.injective (Subtype.ext h))
  choose c hc hc0 hcU using fun i => exists_isFlowBox hX hφ (hp i)
    (inter_mem ((hU (p i)).2.mem_nhds (hU (p i)).1) (hV (p i) (hp i)))
  refine ⟨m, c, hc, fun i j hij => (hdis (hp i) (hp j) (hinj.ne hij)).mono
    ((hcU i).trans inter_subset_left) ((hcU j).trans inter_subset_left), fun q => ?_,
    fun i => hc0 i ▸ (hcU i).trans inter_subset_right, ?_⟩
  · refine ⟨fun hq => ⟨σ.symm (e ⟨q, hq⟩), by simp [hc0, p]⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact hc0 i ▸ hp i
  · refine Monotone.strictMono_of_injective ?_ fun i j h => ?_
    · simp only [hc0]
      exact Tuple.monotone_sort fun i => g (e.symm i : M)
    · simp only [hc0] at h
      exact hinj (hg (hp i) (hp j) h)

omit [T2Space M] in
/-- Good boxes at all zeros of index two give a node on the cut. -/
theorem isFieldNode_sideTube {N : Node M} (hN : IsFieldNode X φ N) {h : M → ℝ}
    (hcut : N.cut = h) {m : ℕ} {c : Fin m → ℂ × ℂ → M} (hc : ∀ i, IsFlowBox φ (c i))
    (hdis : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain))
    (hcen : ∀ p, IsLinearZero X p 2 ↔ ∃ i, c i 0 = p) (hs : ∀ i, IsCrossedSide φ h (c i))
    (honce : ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
      ∀ t, φ t (c i q) = c j q' → i = j ∧ q = q') :
    IsFieldNode X φ ⟨h, m, fun i => sideTube φ h (c i)⟩ := by
  subst hcut
  exact ⟨hN.contMDiff_field, hN.isFlow, hN.isLinearZero, hN.isFlowCut, hN.neg_iff,
    hN.noConnection, isTubeSystem_sideTube hN.isFlowCut hN.isFlow hc hs honce,
    c, hc, hdis, hcen, fun i s w => ⟨_, rfl⟩⟩

end HandleCalculus.Cerf

namespace HandleCalculus.Rechart

open HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {h : M → ℝ} {a b : ℝ}
  {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ ψ : ℝ → M → M} {N N' : Node M}

/-- Nodes of an ordered pair on the level below the values of index two are joined by moves which
are no births, if the critical points are finitely many and the segment of the fields has jointly
smooth flows whose orbits leave every strip or end at critical points. -/
theorem IsOrderedPair.eqvGen_isKeptMove_of_limits (H : IsOrderedPair h a b X Y)
    (hfin : {p | IsCriticalPoint (𝓡 4) h p}.Finite)
    (hflow : ∃ Φ : ℝ → ℝ → M → M, (∀ u, IsFlowOf (Φ u) (segmentField X Y u)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 4))) (𝓡 4) ∞
        fun q : ℝ × ℝ × M => Φ q.1 q.2.1 q.2.2)
    (hlim : ∀ u χ, IsFlowOf χ (segmentField X Y u) → HasOrbitLimits h χ)
    (hN : IsFieldNode X φ N) (hN' : IsFieldNode Y ψ N')
    (hcut : N.cut = fun x => h x - a) (hcut' : N'.cut = fun x => h x - a) :
    Relation.EqvGen Node.IsKeptMove N N' := by
  obtain ⟨i, hi, hv⟩ := H.exists_index
  have hg := H.isMorse
  have hlX : HasOrbitLimits h φ := hlim 0 φ (by rw [segmentField_zero]; exact hN.isFlow)
  have hlY : HasOrbitLimits h ψ := hlim 1 ψ (by rw [segmentField_one]; exact hN'.isFlow)
  have hcrit : ∀ p k, IsLinearZero X p k → IsCriticalPoint (𝓡 4) h p := fun p k hp =>
    H.left.eq_zero_iff.1 hp.field_eq_zero
  have hXY : ∀ p, IsLinearZero Y p 2 ↔ IsLinearZero X p 2 := fun p =>
    ⟨fun hp => hp.congr (H.eventuallyEq p (H.right.eq_zero_iff.1 hp.field_eq_zero)).symm,
      fun hp => hp.congr (H.eventuallyEq p (hcrit p 2 hp))⟩
  have hreg : ∀ p, IsCriticalPoint (𝓡 4) h p → h p ≠ a := fun p hp => by
    rcases Nat.lt_trichotomy (i ⟨p, hp⟩) 2 with h2 | h2 | h2
    · exact (hv.low ⟨p, hp⟩ (by omega)).ne
    · exact (hv.middle ⟨p, hp⟩ h2).1.ne'
    · exact (hv.lt.trans (hv.high ⟨p, hp⟩ h2)).ne'
  -- common boxes
  obtain ⟨m, c, hc, hdis, hcen, hsub, hmono⟩ := exists_sortedBoxes (g := h) hN.contMDiff_field
    hN.isFlow (hfin.subset fun p hp => hcrit p 2 hp)
    (fun p hp q hq e => congrArg Subtype.val
      (hv.injective (a₁ := ⟨p, hcrit p 2 hp⟩) (a₂ := ⟨q, hcrit q 2 hq⟩) e))
    (fun _ => {x | Y x = X x}) fun p hp => H.eventuallyEq p (hcrit p 2 hp)
  have hcY : ∀ j, IsFlowBox ψ (c j) := fun j => isFlowBox_of_eqOn (hc j) hN.isFlow hN'.isFlow
    hN'.contMDiff_field fun x hx => hsub j hx
  have hc2 : ∀ j, IsLinearZero X (c j 0) 2 := fun j => (hcen _).2 ⟨j, rfl⟩
  have hcenY : ∀ p, IsLinearZero Y p 2 ↔ ∃ j, c j 0 = p := fun p => (hXY p).trans (hcen p)
  -- their cores cross the level under both fields
  have hcore : ∀ {Z : M → EuclideanSpace ℝ (Fin 4)} {χ : ℝ → M → M} {Q : Node M},
      IsPseudoGradient h Z → HasOrbitLimits h χ → IsFieldNode Z χ Q →
      Q.cut = (fun x => h x - a) → (∀ j, IsFlowBox χ (c j)) → (∀ j, IsLinearZero Z (c j 0) 2) →
      ∀ (j : Fin m) (u : ℂ), ‖u‖ = 1 → c j (u, 0) ∈ IsFlowCut.crossed χ fun x => h x - a := by
    intro Z χ Q hZ hl hQ hQc hcZ hc2 j u hu
    have htop := (hcZ j).tendsto_fst (hu.trans_lt one_lt_two)
    refine (hl.mem_crossed_iff hg.1 hZ hQ.isFlow hreg).2 ⟨fun p hp hbot => ?_, fun q _ hq => ?_⟩
    · obtain ⟨k, hk⟩ := hQ.isLinearZero p (hZ.eq_zero_iff.2 hp)
      refine sub_neg.1 (((congrFun hQc p).symm.trans_lt ((hQ.neg_iff p k hk).2 ?_)))
      by_contra hlt
      have e := hQ.noConnection _ p _ k hk (by omega) (hc2 j) hbot htop
      have := congrArg Prod.fst ((hcZ j).injOn
        (show ((u, 0) : ℂ × ℂ) ∈ boxDomain from ⟨hu.trans_lt one_lt_two, by simp⟩)
        (show (0 : ℂ × ℂ) ∈ boxDomain from ⟨by simp, by simp⟩) e)
      simp only [Prod.fst_zero] at this
      simp [this] at hu
    · rw [tendsto_nhds_unique hq htop]
      exact sub_pos.1 ((hZ.eq_zero_iff.1 (hc2 j).field_eq_zero |> fun hp =>
        (sub_ne_zero.2 (hreg _ hp))).lt_or_gt.resolve_left fun hlt =>
          absurd ((hQ.neg_iff _ 2 (hc2 j)).1 ((congrFun hQc _).trans_lt hlt)) (by norm_num))
  have hcoreX := hcore H.left hlX hN hcut hc hc2
  have hcoreY := hcore H.right hlY hN' hcut' hcY fun j => (hXY _).2 (hc2 j)
  obtain ⟨δ₀, hδ₀, hδ₀1, hcrX, honceX⟩ :=
    exists_good_scale (hcut ▸ hN.isFlowCut) hN.isFlow hc hdis hcoreX
  obtain ⟨δ₁, hδ₁, -, hcrY, honceY⟩ :=
    exists_good_scale (hcut' ▸ hN'.isFlowCut) hN'.isFlow hcY hdis hcoreY
  set δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans hδ₀1
  set c' : Fin m → ℂ × ℂ → M := fun j q => c j (q.1, δ • q.2)
  have hz : ∀ j, c' j 0 = c j 0 := fun j => by simp [c', Prod.mk_zero_zero]
  have hlt : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖δ • q.2‖ < δ₀ ∧ ‖δ • q.2‖ < δ₁ := fun q hq => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    have := mul_lt_of_lt_one_right hδ hq
    exact ⟨this.trans_le (min_le_left _ _), this.trans_le (min_le_right _ _)⟩
  have honce : ∀ {χ : ℝ → M → M} {r : ℝ}, (∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖δ • q.2‖ < r) →
      (∀ j l, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < r → ‖q'.1‖ = 1 → ‖q'.2‖ < r →
        ∀ t, χ t (c j q) = c l q' → j = l ∧ q = q') →
      ∀ j l, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
        ∀ t, χ t (c' j q) = c' l q' → j = l ∧ q = q' :=
    fun {χ r} hr ho j l q q' h1 h2 h1' h2' t ht => by
      obtain ⟨hjl, e⟩ := ho j l (q.1, δ • q.2) (q'.1, δ • q'.2) h1 (hr q h2) h1' (hr q' h2') t ht
      simp only [Prod.mk.injEq] at e
      exact ⟨hjl, Prod.ext e.1 (smul_right_injective ℂ hδ.ne' e.2)⟩
  have hmid : ∀ j, a < h (c j 0) ∧ h (c j 0) < b := fun j =>
    hv.middle ⟨c j 0, hcrit _ 2 (hc2 j)⟩ ((hi _).unique (hc2 j))
  have DX : IsSweepData h a X φ c' := ⟨hg.1, hfin, hlX, H.left, hN.isFlow, hreg,
    fun j => isFlowBox_scale (hc j) hδ hδ1, fun j => hz j ▸ hcrit _ 2 (hc2 j),
    by simpa only [hz] using hmono, fun j => hz j ▸ (hmid j).1,
    fun j q h1 h2 => hcrX j (q.1, δ • q.2) h1 (hlt q h2).1,
    honce (fun q hq => (hlt q hq).1) honceX⟩
  have DY : IsSweepData h a Y ψ c' := ⟨hg.1, hfin, hlY, H.right, hN'.isFlow, hreg,
    fun j => isFlowBox_scale (hcY j) hδ hδ1, DX.critical, DX.strictMono, DX.lt,
    fun j q h1 h2 => hcrY j (q.1, δ • q.2) h1 (hlt q h2).2,
    honce (fun q hq => (hlt q hq).2) honceY⟩
  have himg : ∀ j, c' j '' boxDomain ⊆ c j '' boxDomain := fun j => by
    rintro _ ⟨q, hq, rfl⟩
    refine mem_image_of_mem (c j) ⟨hq.1, ?_⟩
    show ‖δ • q.2‖ < 2
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ1).trans_lt hq.2
  obtain ⟨Φ, hΦ, hΦs⟩ := hflow
  have F := isSweepFamily_of_flows DX DY (fun j x hx => hsub j (himg j hx)) hΦ hΦs
    fun u => hlim u _ (hΦ u)
  have hdis' : Pairwise fun j l => Disjoint (c' j '' boxDomain) (c' l '' boxDomain) :=
    fun j l hjl => (hdis hjl).mono (himg j) (himg l)
  refine (eqvGen_isKeptMove_of_boxes hN (isFieldNode_sideTube hN hcut DX.isFlowBox
    hdis' (fun p => by simpa only [hz] using hcen p) DX.side DX.once) hcut.symm).trans _ _ _
    (.trans _ _ _ (F.eqvGen_isKeptMove (b := b) (fun j => hz j ▸ (hmid j).2) fun p hp hI => ?_)
      (eqvGen_isKeptMove_of_boxes (isFieldNode_sideTube hN' hcut' DY.isFlowBox
        hdis' (fun p => by simpa only [hz] using hcenY p) DY.side DY.once) hN' hcut'))
  obtain ⟨j, hj⟩ : ∃ j, c j 0 = p := by
    refine (hcen p).1 ?_
    rcases Nat.lt_trichotomy (i ⟨p, hp⟩) 2 with h2 | h2 | h2
    · exact absurd (hv.low ⟨p, hp⟩ (by omega)) hI.1.not_gt
    · exact h2 ▸ hi ⟨p, hp⟩
    · exact absurd (hv.high ⟨p, hp⟩ h2) hI.2.not_gt
  exact ⟨j, (hz j).trans hj⟩

variable [CompactSpace M]

/-- Nodes of an ordered pair on a closed manifold on the level below the values of index two are
joined by moves which are no births. -/
theorem IsOrderedPair.eqvGen_isKeptMove (H : IsOrderedPair h a b X Y) (hN : IsFieldNode X φ N)
    (hN' : IsFieldNode Y ψ N') (hcut : N.cut = fun x => h x - a)
    (hcut' : N'.cut = fun x => h x - a) : Relation.EqvGen Node.IsKeptMove N N' :=
  H.eqvGen_isKeptMove_of_limits H.isMorse.finite_setOf_isCriticalPoint
    (exists_joint_flow (isSmoothFieldFamily_segmentField H.left.contMDiff_field
      H.right.contMDiff_field))
    (fun u _ hχ => hasOrbitLimits H.isMorse (isPseudoGradient_segmentField H.left H.right u) hχ)
    hN hN' hcut hcut'

/-- **Slides suffice for one ordered function**: nodes of an ordered pair on the level below the
values of index two are joined. -/
theorem IsOrderedPair.eqvGen_isMove (H : IsOrderedPair h a b X Y) (hN : IsFieldNode X φ N)
    (hN' : IsFieldNode Y ψ N') (hcut : N.cut = fun x => h x - a)
    (hcut' : N'.cut = fun x => h x - a) : Relation.EqvGen Node.IsMove N N' :=
  Node.eqvGen_isMove_of_isKeptMove (H.eqvGen_isKeptMove hN hN' hcut hcut')

/-- **The nodes of one Morse function are joined.** -/
theorem areNodesJoined_self {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) : AreNodesJoined f f :=
  areNodesJoined_of_orderedPairs
    (fun _ _ _ _ _ _ _ _ _ H hN hN' hcut hcut' => H.eqvGen_isKeptMove hN hN' hcut hcut') hf

end HandleCalculus.Rechart

end
