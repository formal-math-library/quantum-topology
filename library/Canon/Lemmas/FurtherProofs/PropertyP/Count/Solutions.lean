/-
Solutions exist if their number is not zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Move
import Canon.Lemmas.FurtherProofs.PropertyP.End.Law

/-!
# Existence of solutions

If the number of solutions at given places is not zero, then every perturbed equation has solutions
up to small errors, for which given sums of transports are small at points near the surfaces.

## Main results

* `FurtherProofs.PropertyP.nonempty_insertionsNear`: a number which is not zero.
* `FurtherProofs.PropertyP.exists_base_mem`: sums of transports with a base point in a given set.
* `FurtherProofs.PropertyP.exists_isSolutionUpTo`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Function MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace}

/-- If the number is not zero there are solutions. -/
theorem nonempty_insertionsNear {ι κ : Type} [Fintype ι] [Fintype κ]
    {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {C : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ}
    {A₀ : Fin 4 → X → ℍ[ℝ]} (h : insertionCount P C A₀ X.isTwist X.isComplexField ≠ 0) :
    (insertionsNear X.isLocalFrameOn P C A₀).Nonempty := by
  by_contra h0
  have h1 : IsEmpty (Quotient (insertionSetoid X.isLocalFrameOn P C A₀)) :=
    ⟨fun c => h0 ⟨c.out.1, c.out.2⟩⟩
  exact h (finsum_of_isEmpty _)

/-- A base point in a given set for a sum of transports. -/
theorem exists_base_mem {κ : Type} [Fintype κ] {O : Set X} (hO : IsOpen O) (hne : O.Nonempty)
    {b : X} {γ : κ → PathSystem X.frame (Fin 2 → ℤˣ) b} {w : κ → X → ℝ}
    (hw : IsTransportWeight γ w) (hb : ∀ k, ∀ x ∈ tsupport (w k), b ∈ O) :
    ∃ (b' : X) (γ' : κ → PathSystem X.frame (Fin 2 → ℤˣ) b') (w' : κ → X → ℝ), b' ∈ O ∧
      IsTransportWeight γ' w' ∧ (∀ k, ∀ x ∈ tsupport (w' k), x ∈ tsupport (w k) ∧
        ∀ s, (γ' k).point (s, x) = (γ k).point (s, x)) ∧
          ∀ A, transportSum pairTwist γ' w' A = transportSum pairTwist γ w A := by
  by_cases h : ∃ k, (tsupport (w k)).Nonempty
  · obtain ⟨k, x, hx⟩ := h
    exact ⟨b, γ, w, hb k x hx, hw, fun k x hx => ⟨hx, fun s => rfl⟩, fun A => rfl⟩
  · obtain ⟨b', hb'⟩ := hne
    obtain ⟨γ'⟩ : Nonempty (PathSystem X.frame (Fin 2 → ℤˣ) b') := by
      have h1 := inv_mem_transportsIn X.isLocalFrameOn X.isTwist hO (g := 1) (x := b')
        (by rwa [one_smul]) 0
      rw [one_smul] at h1
      exact ⟨h1.choose⟩
    refine ⟨b', fun _ => γ', 0, hb', ⟨fun k => contMDiff_const, fun k => by simp⟩,
      fun k x hx => by simp at hx, fun A => funext fun x => ?_⟩
    have h1 : ∀ k, w k x = 0 := fun k => image_eq_zero_of_notMem_tsupport fun hx => h ⟨k, x, hx⟩
    simp [transportSum, h1]

/-- The surfaces of places at rest. -/
theorem isMotion_toFun {l : List (Place X.toPiece)} {N : Fin l.length → Set X}
    (hN : ∀ i, IsOpen (N i)) (hGN : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ N i, g • x ∈ N i)
    (hl : ∀ i, (l.get i).zeros ⊆ N i) (hNl : ∀ i, N i ⊆ (l.get i).region) :
    IsMotion X N (fun i z => (l.get i).toFun z.2) (fun i => (l.get i).toFun) fun _ _ => 1 where
  isOpen := hN
  smul_mem i g x := hGN i g x
  contMDiffOn i := ((l.get i).contMDiffOn.mono (hNl i)).comp contMDiffOn_snd fun _ hz => hz.2
  contMDiffOn_factor i := contMDiffOn_const
  apply_one i x _ := ⟨one_ne_zero, (one_mul _).symm⟩
  isCompact i := by
    have h1 : {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ N i ∧ (l.get i).toFun z.2 = 0} =
        Icc 0 1 ×ˢ {x | x ∈ (l.get i).region ∧ (l.get i).toFun x = 0} :=
      Set.ext fun z => and_congr_right fun _ => ⟨fun hz => ⟨hNl i hz.1, hz.2⟩,
        fun hz => ⟨hl i hz, hz.2⟩⟩
    exact h1 ▸ isCompact_Icc.prod (l.get i).isCompact

/-- **Solutions behind the number.** -/
theorem exists_isSolutionUpTo (hX : X.IsConnected) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hn : number X l ≠ 0) {P : Perturbation (I := 𝓡 4) X.frame pairTwist}
    (hdom : P.HasCompactDomain) {r : ℝ} {S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r}
    (hS : P.IsSlicedBy S) {W : Set X} (hW : IsFreePart X P W) {U Q : Fin l.length → Set X}
    (hU : ∀ i, IsOpen (U i) ∧ (l.get i).zeros ⊆ U i ∧ U i ⊆ W)
    (hQ : ∀ i, IsOpen (Q i) ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ Q i, g • x ∈ Q i) ∧ Q i ⊆ W)
    (hQd : Pairwise fun i i' => Disjoint (Q i) (Q i')) {κ : Type} [Fintype κ] {b : Fin l.length → X}
    {γ : ∀ i, κ → PathSystem X.frame (Fin 2 → ℤˣ) (b i)} {w : Fin l.length → κ → X → ℝ}
    (hw : ∀ i, IsTransportWeight (γ i) (w i) ∧ ∀ k, HasCompactSupport (w i k) ∧
      tsupport (w i k) ⊆ Q i ∧ ∀ x ∈ tsupport (w i k), ∀ s, (γ i k).point (s, x) ∈ Q i)
    {ε : ℝ} (hε : 0 < ε) (T : ℝ) : ∃ (A A₀ : Fin 4 → X → ℍ[ℝ]) (x : Fin l.length → X),
      IsSolutionUpTo X P ε T A ∧ (IsNear X.frame A A₀ ∧ IsTrivialFarOut X A₀ ∧
        ∃ D, IsLinearization X.isLocalFrameOn
          (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧
            D.toLinearMap.index = 2 * l.length) ∧
        ∀ i, x i ∈ U i ∧ ‖transportSum pairTwist (γ i) (w i) A (x i)‖ ≤ ε := by
  obtain ⟨A₀, hA₀, hind⟩ : ∃ A₀, IsTrivialFarOut X A₀ ∧ ∃ D, IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧
        D.toLinearMap.index = 2 * l.length := by
    by_contra! h
    exact hn (number_eq_zero fun A₀ hA₀ ⟨D, hD, hi⟩ => h A₀ hA₀ D hD hi)
  obtain ⟨B₀, hB₀⟩ := Perturbation.exists_isNearTo_zero hS.le_of_mem
  set B := max B₀ 0
  have hB : P.IsNearTo 0 B := hB₀.mono (le_max_left _ _)
  -- neighbourhoods of the surfaces
  obtain ⟨N, hN, hNd⟩ := hl.exists_nhds
    (N := fun i => (⋂ g : Fin 2 → ℤˣ, (g • · : X → X) ⁻¹' U i) ∩ (l.get i).region)
    (fun i => (isOpen_iInter_of_finite fun g =>
      (hU i).1.preimage (X.isTwist.contMDiff_smul g).continuous).inter (l.get i).isOpen_region)
    (fun i g x hx => ⟨mem_iInter.2 fun g' => by
      show g' • g • x ∈ U i
      rw [← mul_smul]
      exact mem_iInter.1 hx.1 (g' * g), (l.get i).smul_mem g hx.2⟩)
    (fun i x hx => ⟨mem_iInter.2 fun g => (hU i).2.1 ⟨(l.get i).smul_mem g hx.1,
      ((l.get i).apply_smul g hx.1).trans hx.2⟩, hx.1⟩)
  have hNU : ∀ i, N i ⊆ U i := fun i x hx => by
    have h1 : (1 : Fin 2 → ℤˣ) • x ∈ U i :=
      mem_iInter.1 ((hN i).2.2.2.2 (subset_closure hx)).1 1
    rwa [one_smul] at h1
  have hNl : ∀ i, N i ⊆ (l.get i).region := fun i x hx => ((hN i).2.2.2.2 (subset_closure hx)).2
  obtain ⟨E₀, hE₀⟩ := exists_comparison hX (1 + B) l.length
  obtain ⟨V, L, δ, hδ, hV, key⟩ := hE₀ (Fintype.card_fin _)
    (isMotion_toFun (fun i => (hN i).1) (fun i => (hN i).2.2.1) (fun i => (hN i).2.1) hNl)
  obtain ⟨E₁, hE₁⟩ := exists_isThin_number hX hl hA₀ hind
  obtain ⟨E₂, hE₂⟩ := exists_isInGeneralPosition_near X hX B l.length
  have hlV : ∀ i, (l.get i).zeros ⊆ V i := fun i x hx =>
    (hV i).2.2 0 (by simp) x ((hN i).2.1 hx) hx.2
  have hVN : ∀ i, closure (V i) ⊆ N i := fun i => (hV i).1.2.2.2
  -- the paths are bounded
  have hpath : ∀ i k, ∃ R, ∀ x ∈ tsupport (w i k), ∀ s ∈ Icc (0 : ℝ) 1,
      X.time ((γ i k).point (s, x)) ≤ R := fun i k => by
    obtain ⟨R, hR⟩ := ((isCompact_Icc.prod ((hw i).2 k).1.isCompact).image_of_continuousOn
      (X.isEndSystem.contMDiff.continuous.comp_continuousOn
        ((γ i k).contMDiffOn_point.continuousOn.mono (prod_mono (subset_univ _)
          ((hw i).1.tsupport_subset k))))).bddAbove
    exact ⟨R, fun x hx s hs => hR ⟨(s, x), ⟨hs, hx⟩, rfl⟩⟩
  choose R₀ hR₀ using hpath
  obtain ⟨R₁, hR₁⟩ := (finite_range fun p : Fin l.length × κ => R₀ p.1 p.2).bddAbove
  set T₀ := max (max T r) (max R₁ 0) + 1
  -- regions with loops
  obtain ⟨O, R, T', hT', hO, hR, hOR⟩ := hW.exists_isTubeSystem hX
    (L := fun i => closure (V i) ∪ ({b i} ∩ Q i)) (D := fun i => N i ∪ Q i)
    (L' := fun i => (l.get i).zeros) (U := N)
    (fun i => (hV i).1.2.2.1.union ((finite_singleton (b i)).inter_of_left (Q i)).isCompact)
    (fun i => union_subset_union (hVN i) inter_subset_right)
    (fun i => (hN i).1.union (hQ i).1) (fun i => union_subset ((hNU i).trans (hU i).2.2) (hQ i).2.2)
    (fun i g x => .imp ((hN i).2.2.1 g x) ((hQ i).2.1 g x)) (fun i => (l.get i).isCompact)
    (fun i => (hN i).2.1) (fun i => (hN i).1) (fun i => subset_union_left) (fun i => (hN i).2.2.1)
    (max E₀ (max E₁ E₂)) T₀
  have hVO : ∀ i, V i ⊆ O i := fun i x hx => hO.subset i (.inl (subset_closure hx))
  choose b' γ' w' hb' hw' hww' hsum using fun i => exists_base_mem (hO.isOpen i)
    (hO.isConnected i).nonempty (hw i).1 fun k x hx => hO.subset i (.inr ⟨rfl, by
      have h1 := ((hw i).2 k).2.2 x hx 0
      rwa [(γ i k).point_zero ((hw i).1.tsupport_subset k hx)] at h1⟩)
  have hT₀ : r < T₀ ∧ T < T₀ ∧ R₁ < T₀ ∧ 0 < T₀ :=
    ⟨(le_max_of_le_left (le_max_right _ _)).trans_lt (lt_add_one _),
      (le_max_of_le_left (le_max_left _ _)).trans_lt (lt_add_one _),
      (le_max_of_le_right (le_max_left _ _)).trans_lt (lt_add_one _),
      (le_max_of_le_right (le_max_right _ _)).trans_lt (lt_add_one _)⟩
  -- the given sums of transports
  have hQT : ∀ i k, ∀ x ∈ tsupport (w' i k), (∀ s ∈ Icc (0 : ℝ) 1,
      (γ' i k).point (s, x) ∈ Q i ∩ {x | X.time x < T₀}) ∧ x ∈ Q i ∩ {x | X.time x < T₀} :=
    fun i k x hx => by
      obtain ⟨h1, h2⟩ := hww' i k x hx
      have h3 : ∀ s ∈ Icc (0 : ℝ) 1, X.time ((γ i k).point (s, x)) < T₀ := fun s hs =>
        ((hR₀ i k x h1 s hs).trans (hR₁ (mem_range_self (i, k)))).trans_lt hT₀.2.2.1
      refine ⟨fun s hs => h2 s ▸ ⟨((hw i).2 k).2.2 x h1 s, h3 s hs⟩, ((hw i).2 k).2.1 h1, ?_⟩
      have h4 := h3 1 (by simp)
      rwa [(γ i k).point_one ((hw i).1.tsupport_subset k h1), X.isEndSystem.smul] at h4
  choose F hF hFl using fun i => exists_contMDiff_eq_of_mem (Z := ℝ) (l.get i).isOpen_region
    (hV i).1.2.2.1 ((hVN i).trans (hNl i)) (f := fun y : ℝ × X => (l.get i).toFun y.2)
    ((l.get i).contMDiffOn.comp contMDiffOn_snd fun y hy => hy.2)
  set C₀ : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ :=
    { base := b'
      path := γ'
      region := fun i => Q i ∩ {x | X.time x < T₀} ∪ O i
      domain := V
      weight := w'
      place := fun i x => F i (0, x) }
  have hτ := X.isEndSystem.contMDiff.continuous
  have hOW : ∀ i, O i ⊆ W := fun i => subset_closure.trans (hO.closure_subset i)
  have hC₀ : C₀.IsAdmissible P :=
    { isOpen_region := fun i => ((hQ i).1.inter (isOpen_lt hτ continuous_const)).union (hO.isOpen i)
      isOpen_domain := fun i => (hV i).1.1
      domain_subset := fun i x hx => .inr (hVO i hx)
      disjoint_support := fun i => hW.disjoint.mono_left
        (union_subset (inter_subset_left.trans (hQ i).2.2) (hOW i))
      isTransportWeight := hw'
      point_mem := fun i k x _ hx s hs => .inl ((hQT i k x hx).1 s hs)
      contMDiff_place := fun i => (hF i).comp (contMDiff_const.prodMk contMDiff_id) }
  have hcard : ∀ x, {i | x ∈ Q i ∪ (O i ∪ R i)}.ncard ≤ 3 := fun x => by
    have h1 : {i | x ∈ Q i ∪ (O i ∪ R i)} ⊆
        ({i | x ∈ N i} ∪ {i | x ∈ Q i}) ∪ {i | x ∈ (O i ∪ R i) \ (N i ∪ Q i)} := fun i hi => by
      by_cases h : x ∈ N i ∪ Q i
      exacts [.inl h, .inr ⟨hi.resolve_left fun h' => h (.inr h'), h⟩]
    exact (ncard_le_ncard h1 (toFinite _)).trans ((ncard_union_le _ _).trans
      (add_le_add ((ncard_union_le _ _).trans (add_le_add (ncard_setOf_mem_le_one hNd x)
        (ncard_setOf_mem_le_one hQd x))) (ncard_setOf_mem_le_one hOR x)))
  have hCG : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ C₀.region i, g • x ∈ C₀.region i := fun i g x =>
    .imp (.imp ((hQ i).2.1 g x) fun h => (X.isEndSystem.smul g x).trans_lt h) (hO.smul_mem i g)
  have hCT : ∀ i, ∀ x ∈ C₀.region i, X.time x < T' := fun i x hx =>
    hx.elim (fun h => h.2.trans_le hT') (hO.lt i)
  obtain ⟨ν, _, P', γ₁, v, p, hPP', hP', hadm, hgen, hγ₁⟩ := hE₂ (T := T₀) (T' := T') (C := C₀)
    (O := O) (L := fun i => (l.get i).zeros) hdom hB hS
    (fun x hx hx' => ((hS.le_of_mem x hx).trans_lt hT₀.1).not_ge hx'.1) (Fintype.card_fin _) hC₀
    { smul_mem_region := fun i g x => hCG i g x
      smul_mem_domain := fun i g x => (hV i).1.2.1 g x
      ncard_le := fun x => (ncard_le_ncard (fun i hi => hi.imp And.left .inl) (toFinite _)).trans
        (hcard x)
      lt := fun i x => hCT i x
      isOpen := hO.isOpen
      isConnected := hO.isConnected
      smul_mem := hO.smul_mem
      subset := fun i => subset_union_right
      base_mem := hb'
      hasLoops := fun i => (hO.hasLoops i).mono
        (quietConnections_mono ((le_max_right _ _).trans (le_max_right _ _)) le_rfl le_rfl)
      isCompact := fun i => (l.get i).isCompact
      subset_inter := fun i => subset_inter ((hlV i).trans (hVO i)) (hlV i) }
    (fun i x hx h0 => ⟨hNl i (hVN i (subset_closure hx)),
      (hFl i 0 x (subset_closure hx)).symm.trans h0⟩)
    (T' + 1) (min ε (min 1 (δ / 2))) (by positivity) ⟨0, hX.1⟩
  set C' := (C₀.addPaths γ₁).vary (fun i => Sum.elim (C₀.weight i) (v i)) p
  have hT₁ : 0 < T' + 1 := by linarith
  have hrT : max r 0 < T' + 1 := max_lt (by linarith) hT₁
  have hP'T : ∀ x ∈ P'.support, x ∈ P.support ∨ T' + 1 ≤ X.time x := fun x =>
    hPP'.mem_or_le_time hT₁
  have hpair : IsTimedPair P' C' (1 + B) T₀ T' :=
    { hasCompactDomain := hPP'.hasCompactDomain hdom
      isNearTo := (hP'.mono ((min_le_right _ _).trans (min_le_left _ _))).trans hB zero_le_one
        (le_max_right _ _)
      notMem_Icc := fun {x} hx hx' => (hP'T x hx).elim
        (fun h => ((hS.le_of_mem x h).trans_lt hT₀.1).not_ge hx'.1) fun h => by linarith [hx'.2]
      isAdmissible := hadm
      isInGeneralPosition := hgen
      smul_mem_region := fun i g x => hCG i g x
      tsupport_subset := by
        rintro i (k | k) x hx
        · exact .inl (hQT i k x hx).2
        · have h1 := (hadm.isTransportWeight i).tsupport_subset (.inr k) hx
          have h2 := hCG i (γ₁ i k).element⁻¹ _ ((γ₁ i k).point_one h1 ▸ (hγ₁ i).1 k x h1 1)
          rwa [inv_smul_smul] at h2
      lt := fun i x => hCT i x }
  -- thin insertions for the number
  obtain ⟨κ₂, _, P₂, C₂, hP₂, hCR, hC₂, hCn, hcount⟩ := hE₁ hR
    ((le_max_left _ _).trans (le_max_right _ _)) (by linarith)
    (fun i => ⟨(hN i).1, (hN i).2.2.1⟩) hNd (fun i => subset_inter subset_rfl (hN i).2.1) hNl
    (fun i => (hV i).1) hlV δ hδ
  have hS' := hS.later (le_max_left r 0)
  obtain ⟨c, hc⟩ := hPP'.exists_forall_isSlicedBy (le_max_right r 0) hrT hS'
  obtain ⟨c', hc'⟩ := hP₂.exists_forall_isSlicedBy (S := S.later (le_max_left r 0))
    (le_max_right r 0) hrT .zero
  have hne : insertionCount P' C' A₀ X.isTwist X.isComplexField ≠ 0 := by
    rw [key hpair (hC₂.mono (le_add_of_nonneg_right (le_max_right _ _)))
      ⟨_, _, hc _ (le_max_left c c'), hc' _ (le_max_right c c')⟩
      ⟨fun i x hx => ?_, fun i x _ => .rfl⟩ hCn hO (le_max_left _ _)
      (fun i => (hV i).2.1.2.trans (subset_closure.trans subset_union_left))
      (fun i => (hVO i).trans subset_union_right) (fun i => ?_) (fun x => ?_) hA₀ hind, hcount]
    · exact hn
    · have h1 := (hγ₁ i).2.2.1 x
      rw [show C₀.place i x = (l.get i).toFun x from hFl i 0 x (subset_closure hx)] at h1
      exact (h1.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hδ)
    · have h1 : C'.region i ∪ C₂.region i ∪ O i ⊆ W ∩ {x | X.time x < T'} := by
        rw [hCR]
        rintro x ((hx | hx) | hx)
        exacts [⟨hx.elim (fun h => (hQ i).2.2 h.1) fun h => hOW i h, hCT i x hx⟩,
          ⟨hR.closure_subset i (subset_closure hx), hR.lt i hx⟩, ⟨hOW i hx, hO.lt i hx⟩]
      refine disjoint_left.2 fun x hx hx' => ?_
      have h2 : X.time x < T' := (h1 hx).2
      rcases hx' with hx' | hx'
      · exact (hP'T x hx').elim (disjoint_left.1 hW.disjoint (h1 hx).1) fun h => by linarith
      · linarith [(hP₂.mem_or_le_time hT₁ hx').resolve_left id]
    · rw [hCR]
      refine (ncard_le_ncard (fun i hi => ?_) (toFinite _)).trans (hcard x)
      rcases hi with ((hi | hi) | hi) | hi
      exacts [.inl hi.1, .inr (.inl hi), .inr (.inr hi), .inr (.inl hi)]
  obtain ⟨⟨A, x⟩, ⟨hA, hnear⟩, hx, hval⟩ := nonempty_insertionsNear hne
  have hsub : ∀ i y, selfDualCurvature X.isLocalFrameOn A i y + P.toFun A i y =
      -(P'.toFun A i y - P.toFun A i y) := fun i y => by
    rw [eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i y)]
    abel
  refine ⟨A, A₀, x,
    ⟨hA.isConnection, hA.integrable, fun i y => ?_, fun i q hq => ?_, fun i y hy => ?_⟩,
    ⟨hnear, hA₀, hind⟩, fun i => ⟨hNU i (hVN i (subset_closure (hx i))), ?_⟩⟩
  · rw [hsub, norm_neg]
    exact ((hP' A hA.isConnection i).1 y).trans (min_le_left _ _)
  · simp only [hsub]
    refine (eLpNorm_neg (fun y => P'.toFun A i y - P.toFun A i y) q _).trans_le ?_
    exact ((hP' A hA.isConnection i).2 q hq).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · rw [hsub, hPP'.toFun_eq hT₁ (by linarith), sub_self, neg_zero]
  · have h1 : transportSum pairTwist (γ' i) (w' i) A (x i) +
        transportSum pairTwist (γ₁ i) (v i) A (x i) = 0 :=
      (Fintype.sum_sum_type _).symm.trans (congrArg Prod.fst (congrFun hval i))
    rw [← hsum i A, eq_neg_of_add_eq_zero_left h1, norm_neg]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_)
      (((hγ₁ i).2.1 (x i)).trans (min_le_left _ _)))
    rw [norm_smul, PathSystem.norm_holonomy (X.isTwist.norm_eq_one _) fun i y =>
      (hA.isConnection i).2.1 y, mul_one, Real.norm_eq_abs]

end FurtherProofs.PropertyP
