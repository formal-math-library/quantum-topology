/-
The number of solutions for a surface which moves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Independence

/-!
# Surfaces which move

The number of solutions does not change if the surface of a place moves.  Only at the beginning and
at the end must it be disjoint from the other surfaces.

## Main results

* `FurtherProofs.PropertyP.exists_isThin_number`: thin insertions which compute the number.
* `FurtherProofs.PropertyP.number_move`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {l : List (Place X.toPiece)}

/-- Thin insertions near given surfaces compute the number. -/
theorem exists_isThin_number (hX : X.IsConnected) {q : List (Place X.toPiece)} (hq : IsSeparated q)
    {A₀ : Fin 4 → X → ℍ[ℝ]} (hA₀ : IsTrivialFarOut X A₀)
    (hind : ∃ D, IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * q.length) :
    ∃ E₀, ∀ {W : Set X} {L N R D V : Fin q.length → Set X} {E T T' : ℝ},
      IsTubeSystem X W L N R E T T' → E₀ ≤ E → 0 ≤ T' →
      (∀ i, IsOpen (N i) ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ N i, g • x ∈ N i) →
      (Pairwise fun i j => Disjoint (N i) (N j)) → (∀ i, (q.get i).zeros ⊆ L i ∩ N i) →
      (∀ i, D i ⊆ (q.get i).region) → (∀ i, IsOpen (V i) ∧
        (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V i, g • x ∈ V i) ∧ IsCompact (closure (V i)) ∧
          closure (V i) ⊆ D i) → (∀ i, (q.get i).zeros ⊆ V i) → ∀ δ > 0,
      ∃ (κ : Type) (_ : Fintype κ) (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
        (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin q.length) κ ℂ),
          Perturbation.IsExtended 0 ⟨0, hX.1⟩ (T' + 1) P ∧ C.region = R ∧ IsTimedPair P C 1 T T' ∧
          C.IsNear V (fun i => (q.get i).toFun) δ ∧
            insertionCount P C A₀ X.isTwist X.isComplexField = number X q := by
  obtain ⟨E₀, hE₀⟩ := exists_isThin hX q.length
  refine ⟨E₀, fun {W L N R D V E T T'} hR hE hT hN hNd hqN hD hV hqV δ hδ => ?_⟩
  have hVq : ∀ i, closure (V i) ⊆ (q.get i).region := fun i => (hV i).2.2.2.trans (hD i)
  obtain ⟨κ, _, C, P, hCR, hCD, hC⟩ := hE₀ (Fintype.card_fin _) hR hE hNd
    (G := fun i => (q.get i).region) (K := fun i => closure (V i)) (D := fun i => V i ∩ N i ∩ R i)
    (p := fun i => (q.get i).toFun) (fun i => (q.get i).isOpen_region)
    (fun i => (q.get i).contMDiffOn) (fun i g x => (q.get i).apply_smul g)
    (fun i => (hV i).2.2.1) hVq
    (fun i => ((hV i).1.inter (hN i).1).inter (hR.isOpen i))
    (fun i g x hx => ⟨⟨(hV i).2.1 g x hx.1.1, (hN i).2 g x hx.1.2⟩, hR.smul_mem i g hx.2⟩)
    (fun i x hx => ⟨subset_closure hx.1.1, hx.2⟩)
    (fun i x hx hx0 => ⟨⟨hqV i ⟨hVq i hx, hx0⟩, (hqN i ⟨hVq i hx, hx0⟩).2⟩,
      hR.subset i (hqN i ⟨hVq i hx, hx0⟩).1⟩) ⟨0, hX.1⟩ (T' + 1) (min 1 (δ / 2)) (by positivity)
  subst hCR
  have hDi : ∀ i, C.domain i = V i ∩ N i ∩ C.region i := congrFun hCD
  have hT₁ : 0 < T' + 1 := by linarith
  have hCT : ∀ i, C.region i ⊆ {x | X.time x < T' + 1} := fun i x hx =>
    (hR.lt i hx).trans (lt_add_one T')
  obtain ⟨W', hW', hCW'⟩ := hC.exists_isFreePart hT₁ hCT hX
  refine ⟨κ, inferInstance, P, C, hC.isExtended, rfl,
    hC.isTimedPair hR (lt_add_one T') hT₁ (min_le_left _ _), hC.isNear (fun i => subset_closure)
      (fun i => ?_) ((min_le_right _ _).trans_lt (half_lt_self hδ)),
    insertionCount_eq_number hX hq hC.hasCompactDomain
      (hC.exists_isSlicedBy hT₁) hC.isAdmissible (D := N)
      ⟨hR.smul_mem, fun i g x hx => ?_, fun i => ?_, fun i x hx => ?_, hC.isCompact, fun i => ?_,
        fun hij => hNd hij, hR.disjoint⟩ hW' hCW' hC.isInGeneralPosition hA₀ hind⟩
  · rw [hDi i]
    exact inter_subset_left.trans inter_subset_left
  · rw [hDi i] at hx ⊢
    exact ⟨⟨(hV i).2.1 g x hx.1.1, (hN i).2 g x hx.1.2⟩, hR.smul_mem i g hx.2⟩
  · rw [hDi i]
    exact fun x hx => hVq i (subset_closure hx.1.1)
  · rw [hDi i]
    exact ⟨⟨hqV i hx, (hqN i hx).2⟩, hR.subset i (hqN i hx).1⟩
  · rw [hDi i]
    exact inter_subset_left.trans inter_subset_right

/-- **The number does not change if a surface is moved.** -/
theorem number_move (hX : X.IsConnected) {p p' : Place X.toPiece} (hl : IsSeparated (p :: l))
    (hl' : IsSeparated (p' :: l)) (hp : p.IsMove p') : number X (p :: l) = number X (p' :: l) := by
  by_cases hA : ∃ A₀, IsTrivialFarOut X A₀ ∧ ∃ D, IsLinearization X.isLocalFrameOn
    (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧
      D.toLinearMap.index = 2 * (l.length + 1 : ℕ)
  swap
  · push Not at hA
    rw [number_eq_zero, number_eq_zero]
    all_goals
      rintro A₀ hA₀ ⟨D, hD, hind⟩
      exact hA A₀ hA₀ D hD hind
  obtain ⟨A₀, hA₀, hind⟩ := hA
  obtain ⟨U, h, u, hU, hGU, ⟨hUp, hzU⟩, hh, hu, -, hpu, hcpt⟩ := hp
  -- disjoint neighbourhoods of the surfaces
  have hN₀ : ∀ i, IsOpen ((Fin.cons U fun i => (l.get i).region : Fin (l.length + 1) → Set X) i) :=
    Fin.cases hU fun i => (l.get i).isOpen_region
  have hN₁ : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ (Fin.cons U fun i => (l.get i).region :
      Fin (l.length + 1) → Set X) i, g • x ∈ (Fin.cons U fun i => (l.get i).region :
        Fin (l.length + 1) → Set X) i :=
    Fin.cases hGU fun i g x => (l.get i).smul_mem g
  obtain ⟨U₁, hU₁, hd₁⟩ := hl.exists_nhds hN₀ hN₁
    (Fin.cases (subset_union_left.trans hzU) fun i x hx => hx.1)
  obtain ⟨U₂, hU₂, hd₂⟩ := hl'.exists_nhds hN₀ hN₁
    (Fin.cases (subset_union_right.trans hzU) fun i x hx => hx.1)
  set N : Fin (l.length + 1) → Set X := Fin.cons (U₁ 0 ∪ U₂ 0) fun i => U₁ i.succ ∩ U₂ i.succ
  set D : Fin (l.length + 1) → Set X := Fin.cons U fun i => U₁ i.succ ∩ U₂ i.succ
  have hN : ∀ i, IsOpen (N i) ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ N i, g • x ∈ N i :=
    Fin.cases ⟨(hU₁ 0).1.union (hU₂ 0).1, fun g x => .imp ((hU₁ 0).2.2.1 g x) ((hU₂ 0).2.2.1 g x)⟩
      fun i => ⟨(hU₁ i.succ).1.inter (hU₂ i.succ).1, fun g x => .imp ((hU₁ i.succ).2.2.1 g x)
        ((hU₂ i.succ).2.2.1 g x)⟩
  have hND : ∀ i, N i ⊆ D i := Fin.cases (union_subset (subset_closure.trans (hU₁ 0).2.2.2.2)
    (subset_closure.trans (hU₂ 0).2.2.2.2)) fun i => subset_rfl
  have hNd : Pairwise fun i j => Disjoint (N i) (N j) := by
    have h1 : ∀ i : Fin l.length, Disjoint (N 0) (N i.succ) := fun i => disjoint_union_left.2
      ⟨(hd₁ (Fin.succ_ne_zero i).symm).mono_right inter_subset_left,
        (hd₂ (Fin.succ_ne_zero i).symm).mono_right inter_subset_right⟩
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => h1 j) fun i =>
      Fin.cases (fun _ => (h1 i).symm) fun j hij => ?_
    exact (hd₁ hij).mono inter_subset_left inter_subset_left
  set pa : Fin (l.length + 1) → Place X.toPiece := (p :: l).get
  set pb : Fin (l.length + 1) → Place X.toPiece := (p' :: l).get
  have hDpa : ∀ i, D i ⊆ (pa i).region := Fin.cases (hUp.trans inter_subset_left) fun i =>
    (inter_subset_left.trans subset_closure).trans (hU₁ i.succ).2.2.2.2
  have hDpb : ∀ i, D i ⊆ (pb i).region := Fin.cases (hUp.trans inter_subset_right) fun i =>
    (inter_subset_left.trans subset_closure).trans (hU₁ i.succ).2.2.2.2
  have hpaN : ∀ i, (pa i).zeros ⊆ N i := Fin.cases ((hU₁ 0).2.1.trans subset_union_left) fun i =>
    subset_inter (hU₁ i.succ).2.1 (hU₂ i.succ).2.1
  have hpbN : ∀ i, (pb i).zeros ⊆ N i := Fin.cases ((hU₂ 0).2.1.trans subset_union_right) fun i =>
    subset_inter (hU₁ i.succ).2.1 (hU₂ i.succ).2.1
  -- the homotopies
  set H : Fin (l.length + 1) → ℝ × X → ℂ := Fin.cons h fun i z => (l.get i).toFun z.2
  have hH0 : ∀ i, ∀ x ∈ D i, H i (0, x) = (pa i).toFun x :=
    Fin.cases (fun x hx => (hpu x hx).1) fun i x _ => rfl
  have hmot : IsMotion X D H (fun i => (pb i).toFun) (Fin.cons u fun _ _ => 1) :=
    { isOpen := Fin.cases hU fun i => (hN i.succ).1
      smul_mem := Fin.cases (fun g x => hGU g x) fun i g x => (hN i.succ).2 g x
      contMDiffOn := Fin.cases hh fun i => ((pb i.succ).contMDiffOn.mono (hDpb i.succ)).comp
        contMDiffOn_snd fun z hz => hz.2
      contMDiffOn_factor := Fin.cases hu fun i => contMDiffOn_const
      apply_one := Fin.cases (fun {x} hx => (hpu x hx).2) fun i {x} _ =>
        ⟨one_ne_zero, (one_mul _).symm⟩
      isCompact := Fin.cases hcpt fun i => by
        have h1 : {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ D i.succ ∧ H i.succ z = 0} =
            Icc 0 1 ×ˢ {x | x ∈ (pb i.succ).region ∧ (pb i.succ).toFun x = 0} :=
          Set.ext fun z => and_congr_right fun _ => ⟨fun hz => ⟨hDpb i.succ hz.1, hz.2⟩,
            fun hz => ⟨hpbN i.succ hz, hz.2⟩⟩
        exact h1 ▸ isCompact_Icc.prod (pb i.succ).isCompact }
  obtain ⟨E₀, hE₀⟩ := exists_comparison hX 1 (l.length + 1)
  obtain ⟨V, L, δ, hδ, hV, key⟩ := hE₀ (Fintype.card_fin _) hmot
  obtain ⟨E₁, hE₁⟩ := exists_isThin_number hX hl hA₀ hind
  obtain ⟨E₂, hE₂⟩ := exists_isThin_number hX hl' hA₀ hind
  have hVD : ∀ i, V i ⊆ D i := fun i => subset_closure.trans (hV i).1.2.2.2
  have hpaV : ∀ i, (pa i).zeros ⊆ V i := fun i x hx => (hV i).2.2 0 (by simp) x (hND i (hpaN i hx))
    ((hH0 i x (hND i (hpaN i hx))).trans hx.2)
  have hpbV : ∀ i, (pb i).zeros ⊆ V i := fun i x hx => (hV i).2.2 1 (by simp) x (hND i (hpbN i hx))
    (by rw [(hmot.apply_one i (hND i (hpbN i hx))).2, hx.2, mul_zero])
  -- regions for the paths
  obtain ⟨O, R, T, hT, hO, hR, hOR⟩ := hX.isFreePart.exists_isTubeSystem hX
    (L := fun i => closure (V i)) (D := D) (L' := fun i => (pa i).zeros ∪ (pb i).zeros) (U := N)
    (fun i => (hV i).1.2.2.1) (fun i => (hV i).1.2.2.2) hmot.isOpen (fun i => subset_univ _)
    (fun i g x => hmot.smul_mem i g) (fun i => (pa i).isCompact.union (pb i).isCompact)
    (fun i => union_subset (hpaN i) (hpbN i)) (fun i => (hN i).1) hND (fun i => (hN i).2)
    (max E₀ (max E₁ E₂)) 0
  obtain ⟨κ, _, P, C, hP, hCR, hC, hCn, hcount⟩ := hE₁ hR
    ((le_max_left _ _).trans (le_max_right _ _)) hT hN hNd
    (fun i => subset_inter subset_union_left (hpaN i)) hDpa (fun i => (hV i).1) hpaV δ hδ
  obtain ⟨κ', _, P', C', hP', hCR', hC', hCn', hcount'⟩ := hE₂ hR
    ((le_max_right _ _).trans (le_max_right _ _)) hT hN hNd
    (fun i => subset_inter subset_union_right (hpbN i)) hDpb (fun i => (hV i).1) hpbV δ hδ
  have hT₁ : 0 < T + 1 := by linarith
  obtain ⟨b, hb⟩ := hP.exists_forall_isSlicedBy (r := 0) (S := default) le_rfl hT₁ .zero
  obtain ⟨b', hb'⟩ := hP'.exists_forall_isSlicedBy (r := 0) (S := default) le_rfl hT₁ .zero
  rw [← hcount, ← hcount']
  refine key hC hC' ⟨_, _, hb _ (le_max_left b b'), hb' _ (le_max_right b b')⟩
    ⟨fun i x hx => by
      rw [hH0 i x (hVD i hx)]
      exact hCn.norm_place_sub_lt i hx, hCn.mem_iff⟩ hCn' hO (le_max_left _ _)
    (fun i => (hV i).2.1.2.trans subset_closure)
    (fun i => (subset_closure.trans (hO.subset i)).trans subset_union_right) (fun i => ?_)
    (fun x => ?_) hA₀ hind
  · refine disjoint_left.2 fun x hx hx' => ?_
    have h1 : X.time x < T := hx.elim (Or.rec (hC.lt i) (hC'.lt i)) (hO.lt i)
    have h2 : T + 1 ≤ X.time x := hx'.elim (fun h => (hP.mem_or_le_time hT₁ h).resolve_left id)
      fun h => (hP'.mem_or_le_time hT₁ h).resolve_left id
    linarith
  · have h1 : {i | x ∈ C.region i ∪ C'.region i ∪ O i} ⊆
        ({0} ∪ {i | x ∈ N i}) ∪ {i | x ∈ (O i ∪ R i) \ D i} := fun i hi => by
      by_cases h : x ∈ D i
      · induction i using Fin.cases with
        | zero => exact .inl (.inl rfl)
        | succ i => exact .inl (.inr h)
      · rw [hCR, hCR'] at hi
        exact .inr ⟨hi.elim (fun h => .inr (h.elim id id)) .inl, h⟩
    exact (ncard_le_ncard h1 (toFinite _)).trans ((ncard_union_le _ _).trans
      (add_le_add ((ncard_union_le _ _).trans (add_le_add (ncard_singleton 0).le
        (ncard_setOf_mem_le_one hNd x))) (ncard_setOf_mem_le_one hOR x)))

end FurtherProofs.PropertyP
