/-
Lemmas only: the Euler bound of a set covered along a graph with loops in every part.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.EulerBound
import Canon.Bridge.Proofs.Topology.GraphCoverEuler
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The Euler bound of a set covered along a graph

A set is covered by relatively open contractible pieces which meet only in disjoint contractible
bands, one for each edge of a finite graph on the pieces.  If over each part of the graph closed
under the edges some map to the circle has no real lift, then such a part has at least as many
edges as vertices: otherwise it contains a tree, over which lifts on the pieces can be shifted to
agree on the bands.  So the set has as Euler bound the number of bands less the number of pieces.

## Main results

* `FloerLinks.GrigsbyNi.eulerBound_of_pieces`
-/

noncomputable section

open Set Topology

namespace FloerLinks.GrigsbyNi

variable {N : Type} [TopologicalSpace N] {K I : Type}

/-- In a graph with fewer edges than vertices some part closed under the edges is a tree, so every
assignment of integers to its edges is that of the differences of some integers at its vertices. -/
theorem exists_closed_part_forall_exists_sub_eq {u v : I → K} (huv : ∀ e, u e ≠ v e)
    (F : Finset I) (G : Finset K) (hFG : ∀ e ∈ F, u e ∈ G ∧ v e ∈ G) (hlt : F.card < G.card) :
    ∃ H ⊆ G, H.Nonempty ∧ (∀ e ∈ F, (u e ∈ H ↔ v e ∈ H)) ∧
      ∀ d : I → ℤ, ∃ c : K → ℤ, ∀ e ∈ F, u e ∈ H → c (v e) - c (u e) = d e := by
  classical
  induction hn : F.card generalizing F G with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    obtain ⟨s, hs⟩ := Finset.card_pos.1 (show 0 < G.card by omega)
    exact ⟨{s}, Finset.singleton_subset_iff.2 hs, Finset.singleton_nonempty s, by simp,
      fun _ => ⟨0, by simp⟩⟩
  | succ n ih =>
    -- some vertex lies on at most one edge
    obtain ⟨s, hs, hdeg⟩ : ∃ s ∈ G, (F.filter fun e => u e = s ∨ v e = s).card ≤ 1 := by
      by_contra! hall
      have h := Finset.card_mul_le_card_mul (fun s e => u e = s ∨ v e = s) (s := G) (t := F)
        (m := 2) (n := 2) hall fun e _ => by
          refine (Finset.card_le_card (fun r hr => ?_)).trans
            (Finset.card_le_two (a := u e) (b := v e))
          simpa [eq_comm] using (Finset.mem_bipartiteBelow _).1 hr |>.2
      omega
    rcases Finset.eq_empty_or_nonempty (F.filter fun e => u e = s ∨ v e = s) with h0 | ⟨a, ha⟩
    · -- a vertex on no edge is a part by itself
      have hno : ∀ e ∈ F, u e ≠ s ∧ v e ≠ s := fun e he =>
        not_or.1 (Finset.filter_eq_empty_iff.1 h0 he)
      exact ⟨{s}, Finset.singleton_subset_iff.2 hs, Finset.singleton_nonempty s,
        fun e he => by simp [hno e he],
        fun _ => ⟨0, fun e he hu => ((hno e he).1 (Finset.mem_singleton.1 hu)).elim⟩⟩
    · -- a leaf is taken off and put back
      obtain ⟨haF, has⟩ := Finset.mem_filter.1 ha
      have honly : ∀ e ∈ F.erase a, u e ≠ s ∧ v e ≠ s := fun e he => not_or.1 fun h =>
        Finset.ne_of_mem_erase he (Finset.card_le_one.1 hdeg e
          (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase he, h⟩) a ha)
      have hc₁ := Finset.card_erase_of_mem haF
      have hc₂ := Finset.card_erase_of_mem hs
      obtain ⟨H, hHG, hH, hcl, hd⟩ := ih (F.erase a) (G.erase s)
        (fun e he => ⟨Finset.mem_erase.2 ⟨(honly e he).1, (hFG e (Finset.mem_of_mem_erase he)).1⟩,
          Finset.mem_erase.2 ⟨(honly e he).2, (hFG e (Finset.mem_of_mem_erase he)).2⟩⟩)
        (by omega) (by omega)
      have hsH : s ∉ H := fun h => Finset.ne_of_mem_erase (hHG h) rfl
      have hHG' : H ⊆ G := hHG.trans (Finset.erase_subset _ _)
      by_cases hta : u a ∈ H ∨ v a ∈ H
      · refine ⟨insert s H, Finset.insert_subset hs hHG', Finset.insert_nonempty s H, ?_, ?_⟩
        · intro e he
          rcases eq_or_ne e a with rfl | hne
          · rcases has with h | h <;> subst h <;> grind
          · have := honly e (Finset.mem_erase.2 ⟨hne, he⟩)
            simpa [this] using hcl e (Finset.mem_erase.2 ⟨hne, he⟩)
        · intro d
          obtain ⟨c, hc⟩ := hd d
          rcases has with h | h
          · refine ⟨Function.update c s (c (v a) - d a), fun e he hu => ?_⟩
            rcases eq_or_ne e a with rfl | hne
            · subst h
              simp [Function.update_of_ne (huv e).symm]
            · have hon := honly e (Finset.mem_erase.2 ⟨hne, he⟩)
              rw [Function.update_of_ne hon.1, Function.update_of_ne hon.2]
              exact hc e (Finset.mem_erase.2 ⟨hne, he⟩)
                ((Finset.mem_insert.1 hu).resolve_left hon.1)
          · refine ⟨Function.update c s (c (u a) + d a), fun e he hu => ?_⟩
            rcases eq_or_ne e a with rfl | hne
            · subst h
              simp [Function.update_of_ne (huv e)]
            · have hon := honly e (Finset.mem_erase.2 ⟨hne, he⟩)
              rw [Function.update_of_ne hon.1, Function.update_of_ne hon.2]
              exact hc e (Finset.mem_erase.2 ⟨hne, he⟩)
                ((Finset.mem_insert.1 hu).resolve_left hon.1)
      · obtain ⟨h₁, h₂⟩ := not_or.1 hta
        refine ⟨H, hHG', hH, fun e he => ?_, fun d => ?_⟩
        · rcases eq_or_ne e a with rfl | hne
          · simp [h₁, h₂]
          · exact hcl e (Finset.mem_erase.2 ⟨hne, he⟩)
        · obtain ⟨c, hc⟩ := hd d
          refine ⟨c, fun e he hu => hc e (Finset.mem_erase.2 ⟨?_, he⟩) hu⟩
          rintro rfl
          exact h₁ hu

/-- A map from a contractible space to the circle has a real lift. -/
theorem exists_circleLift {U : Type*} [TopologicalSpace U] [ContractibleSpace U]
    (f : C(U, Circle)) : ∃ θ : C(U, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic U
  obtain ⟨r, hr⟩ := Circle.isAddQuotientCoveringMap_exp.surjective (f x₀)
  let L : C(unitInterval × U, Circle) := f.comp H.symm.toContinuousMap
  have h₀ : ∀ x, L (0, x) = Circle.exp ((ContinuousMap.const U r) x) := fun x => by simp [L, hr]
  refine ⟨(Circle.isCoveringMap_exp.liftHomotopy L (.const U r) h₀).comp
    ((ContinuousMap.const U (1 : unitInterval)).prodMk (ContinuousMap.id U)), fun x => ?_⟩
  refine (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts L (.const U r) h₀) (1, x)).trans ?_
  simp [L]

/-- Two real lifts of one map from a connected space differ by a whole number of turns. -/
theorem exists_int_circleLift_sub_eq {U : Type*} [TopologicalSpace U] [ConnectedSpace U]
    (a b : C(U, ℝ)) (h : ∀ x, Circle.exp (a x) = Circle.exp (b x)) :
    ∃ n : ℤ, ∀ x, a x - b x = n * (2 * Real.pi) := by
  let x₀ : U := Classical.arbitrary U
  have hone : ∀ x, Circle.exp (a x - b x) = 1 := fun x => by rw [Circle.exp_sub, h x, div_self']
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (hone x₀)
  have h₁ : (⇑(a - b) : U → ℝ) = fun _ => a x₀ - b x₀ :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (a - b).continuous continuous_const
      (funext fun x => by simp only [Function.comp_apply, ContinuousMap.sub_apply, hone]) x₀
      (ContinuousMap.sub_apply a b x₀)
  exact ⟨n, fun x => (congrFun h₁ x).trans hn⟩

/-- Over a part closed under the edges there are at least as many edges as pieces, if on every
such part some map to the circle has no real lift. -/
theorem card_le_card_of_no_lift [DecidableEq K] [Fintype I] (X : Set N) (O : K → Set N)
    (M : I → Set N) (u v : I → K) (hOX : ∀ s, ∃ W, IsOpen W ∧ O s = X ∩ W)
    (hOc : ∀ s, ContractibleSpace (O s)) (hMc : ∀ e, ContractibleSpace (M e))
    (huv : ∀ e, u e ≠ v e) (hsub : ∀ e, M e ⊆ O (u e) ∩ O (v e))
    (hmeet : ∀ i j x, i ≠ j → x ∈ O i → x ∈ O j →
      ∃ e, x ∈ M e ∧ (u e = i ∧ v e = j ∨ u e = j ∧ v e = i))
    (hloop : ∀ G : Set K, G.Nonempty → (∀ e, u e ∈ G ↔ v e ∈ G) →
      ∃ f : C(↥(⋃ s ∈ G, O s), Circle),
        ¬ ∃ θ : C(↥(⋃ s ∈ G, O s), ℝ), ∀ x, Circle.exp (θ x) = f x)
    (G : Finset K) (hG : ∀ e, u e ∈ G ↔ v e ∈ G) :
    G.card ≤ (Finset.univ.filter fun e => u e ∈ G).card := by
  by_contra! hlt
  obtain ⟨H, hHG, hH, hcl, hd⟩ := exists_closed_part_forall_exists_sub_eq huv
    (Finset.univ.filter fun e => u e ∈ G) G
    (fun e he => ⟨(Finset.mem_filter.1 he).2, (hG e).1 (Finset.mem_filter.1 he).2⟩) hlt
  have hmem : ∀ e, u e ∈ H ∨ v e ∈ H → e ∈ Finset.univ.filter fun e => u e ∈ G := fun e he =>
    Finset.mem_filter.2 ⟨Finset.mem_univ e,
      he.elim (fun h => hHG h) fun h => (hG e).2 (hHG h)⟩
  have hcl' : ∀ e, u e ∈ H ↔ v e ∈ H := fun e =>
    ⟨fun h => (hcl e (hmem e (Or.inl h))).1 h, fun h => (hcl e (hmem e (Or.inr h))).2 h⟩
  set U := ⋃ s ∈ (H : Set K), O s with hU
  obtain ⟨f, hf⟩ : ∃ f : C(U, Circle), ¬ ∃ θ : C(U, ℝ), ∀ x, Circle.exp (θ x) = f x :=
    hloop H hH hcl'
  have hOU : ∀ s : H, O s ⊆ U := fun s => subset_biUnion_of_mem (u := O) s.2
  -- a lift on each piece
  have hθ : ∀ s : H, ∃ θ : C(O s, ℝ), ∀ x : O s, Circle.exp (θ x) = f ⟨x.1, hOU s x.2⟩ := fun s =>
    haveI := hOc s
    exists_circleLift (f.comp ⟨Set.inclusion (hOU s), continuous_inclusion (hOU s)⟩)
  choose θ hθ using hθ
  -- their whole differences on the bands
  have hn : ∀ e, ∃ n : ℤ, ∀ (hu : u e ∈ H) (x : N) (hx : x ∈ M e),
      θ ⟨v e, (hcl' e).1 hu⟩ ⟨x, (hsub e hx).2⟩ - θ ⟨u e, hu⟩ ⟨x, (hsub e hx).1⟩ =
        n * (2 * Real.pi) := by
    intro e
    by_cases hu : u e ∈ H
    · have := hMc e
      obtain ⟨n, hn⟩ := exists_int_circleLift_sub_eq
        ((θ ⟨v e, (hcl' e).1 hu⟩).comp ⟨Set.inclusion fun _ h => (hsub e h).2,
          continuous_inclusion _⟩)
        ((θ ⟨u e, hu⟩).comp ⟨Set.inclusion fun _ h => (hsub e h).1, continuous_inclusion _⟩)
        fun x => by
          simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hθ]
      exact ⟨n, fun _ x hx => hn ⟨x, hx⟩⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose d hd' using hn
  obtain ⟨c, hc⟩ := hd d
  -- the shifted lifts agree, so make one lift
  let S : H → Set U := fun s => Subtype.val ⁻¹' O s
  let φ : ∀ s, C(S s, ℝ) := fun s =>
    ⟨fun x => θ s ⟨x.1.1, x.2⟩ - c s * (2 * Real.pi), by fun_prop⟩
  have hcov : ∀ x : U, ∃ s, x ∈ S s := fun x => by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
    exact ⟨⟨s, hs⟩, hxs⟩
  have hnhds : ∀ x : U, ∃ s, S s ∈ 𝓝 x := fun x => by
    obtain ⟨s, hs⟩ := hcov x
    obtain ⟨W, hW, hWs⟩ := hOX s
    have hUX : U ⊆ X := iUnion₂_subset fun r _ => by
      obtain ⟨V, -, hV⟩ := hOX r
      exact hV.trans_subset inter_subset_left
    refine ⟨s, Filter.mem_of_superset ((hW.preimage continuous_subtype_val).mem_nhds
      (show x.1 ∈ W from (hWs.subset hs).2)) fun y hy => ?_⟩
    exact hWs.symm.subset ⟨hUX y.2, hy⟩
  have hagree : ∀ i j (x : U) (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩ := by
    intro i j x hi hj
    rcases eq_or_ne i j with rfl | hij
    · rfl
    obtain ⟨e, hxe, he⟩ := hmeet i j x.1 (fun h => hij (Subtype.ext h)) hi hj
    have hu : u e ∈ H := by
      rcases he with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      exacts [i.2, j.2]
    have h₁ := hd' e hu x.1 hxe
    have h₂ : (c (v e) : ℝ) - c (u e) = d e := by
      exact_mod_cast hc e (hmem e (Or.inl hu)) hu
    obtain ⟨i, hi'⟩ := i
    obtain ⟨j, hj'⟩ := j
    simp only at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [φ, ContinuousMap.coe_mk]
    · linear_combination (2 * Real.pi) * h₂ - h₁
    · linear_combination h₁ - (2 * Real.pi) * h₂
  refine hf ⟨ContinuousMap.liftCover S φ hagree hnhds, fun x => ?_⟩
  obtain ⟨s, hs⟩ := hcov x
  rw [show x = ((⟨x, hs⟩ : S s) : U) from rfl, ContinuousMap.liftCover_coe]
  simp only [φ, ContinuousMap.coe_mk]
  rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  exact hθ s ⟨x.1, hs⟩

/-- **The Euler bound of pieces and bands.**  A set covered by contractible pieces which meet in
disjoint contractible bands, such that over every part closed under the bands some map to the
circle has no real lift, has as Euler bound the bands less the pieces, which are not more. -/
theorem eulerBound_of_pieces [Fintype K] [Fintype I] (X : Set N) (O : K → Set N)
    (M : I → Set N) (u v : I → K) (hOX : ∀ s, ∃ W, IsOpen W ∧ O s = X ∩ W)
    (hcov : ∀ x ∈ X, ∃ s, x ∈ O s) (hOc : ∀ s, ContractibleSpace (O s))
    (hMX : ∀ e, ∃ W, IsOpen W ∧ M e = X ∩ W) (hdisj : Pairwise fun e e' => Disjoint (M e) (M e'))
    (hMc : ∀ e, ContractibleSpace (M e)) (huv : ∀ e, u e ≠ v e)
    (hsub : ∀ e, M e ⊆ O (u e) ∩ O (v e))
    (hmeet : ∀ i j x, i ≠ j → x ∈ O i → x ∈ O j →
      ∃ e, x ∈ M e ∧ (u e = i ∧ v e = j ∨ u e = j ∧ v e = i))
    (hloop : ∀ G : Set K, G.Nonempty → (∀ e, u e ∈ G ↔ v e ∈ G) →
      ∃ f : C(↥(⋃ s ∈ G, O s), Circle),
        ¬ ∃ θ : C(↥(⋃ s ∈ G, O s), ℝ), ∀ x, Circle.exp (θ x) = f x) :
    Manifold3.DoubleSum.EulerBound X (Fintype.card I - Fintype.card K) ∧
      Fintype.card K ≤ Fintype.card I := by
  classical
  have key := card_le_card_of_no_lift X O M u v hOX hOc hMc huv hsub hmeet hloop
  refine ⟨fun Z hZ ⟨W, hW, hZW⟩ => ?_, by simpa using key Finset.univ (by simp)⟩
  have hOsub : ∀ s, O s ⊆ X := fun s => by
    obtain ⟨V, -, hV⟩ := hOX s
    exact hV.trans_subset inter_subset_left
  -- each piece lies in the part or misses it
  have hpart : ∀ s x, x ∈ O s → x ∈ Z → O s ⊆ Z := fun s x hx hxZ => by
    have := hOc s
    have hc : IsPreconnected (O s) := isPreconnected_iff_preconnectedSpace.2 inferInstance
    have hsW : O s ⊆ W := by
      refine (isPreconnected_iff_subset_of_disjoint.1 hc W Zᶜ hW hZ.isOpen_compl
        ?_ ?_).resolve_right fun h => h hx hxZ
      · intro y hy
        by_cases hyZ : y ∈ Z
        exacts [Or.inl (hZW.subset hyZ).2, Or.inr hyZ]
      · rw [eq_empty_iff_forall_notMem]
        exact fun y hy => hy.2.2 (hZW.symm.subset ⟨hOsub s hy.1, hy.2.1⟩)
    exact fun y hy => hZW.symm.subset ⟨hOsub s hy, hsW hy⟩
  set G := Finset.univ.filter fun s => O s ⊆ Z
  have hmemG : ∀ s, s ∈ G ↔ O s ⊆ Z := fun s => by simp [G]
  have hG : ∀ e, u e ∈ G ↔ v e ∈ G := fun e => by
    have := hMc e
    obtain ⟨⟨x, hx⟩⟩ : Nonempty (M e) := inferInstance
    simp only [hmemG]
    exact ⟨fun h => hpart _ x (hsub e hx).2 (h (hsub e hx).1),
      fun h => hpart _ x (hsub e hx).1 (h (hsub e hx).2)⟩
  set F := Finset.univ.filter fun e => u e ∈ G
  have hopen : ∀ {A : Set N}, (∃ V, IsOpen V ∧ A = X ∩ V) →
      IsOpen (Subtype.val ⁻¹' A : Set Z) := fun {A} ⟨V, hV, hA⟩ => by
    convert hV.preimage continuous_subtype_val using 1
    ext x
    have hxX : x.1 ∈ X := (hZW.subset x.2).1
    simp [hA, hxX]
  have hMZ : ∀ e, u e ∈ G → M e ⊆ Z := fun e he _ hx => (hmemG _).1 he (hsub e hx).1
  refine ⟨_, Canon.HasEulerChar.of_contractibleGraphCover (X := Z)
    (piece := fun s : G => Subtype.val ⁻¹' O s) (gate := fun e : F => Subtype.val ⁻¹' M e)
    (src := fun e : F => ⟨u e, (Finset.mem_filter.1 e.2).2⟩)
    (tgt := fun e : F => ⟨v e, (hG e).1 (Finset.mem_filter.1 e.2).2⟩)
    (fun s => hopen (hOX s)) (fun e => hopen (hMX e)) ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro s
    have := hOc s
    exact (Canon.preimageSubsetHomeomorph ((hmemG s).1 s.2)).contractibleSpace
  · intro e
    have := hMc e
    exact (Canon.preimageSubsetHomeomorph (hMZ e (Finset.mem_filter.1 e.2).2)).contractibleSpace
  · intro x
    obtain ⟨s, hs⟩ := hcov x.1 (hZW.subset x.2).1
    exact ⟨⟨s, (hmemG s).2 (hpart s x.1 hs x.2)⟩, hs⟩
  · exact fun e he => huv e (congrArg Subtype.val he)
  · exact fun e x hx => hsub e hx
  · exact fun e e' hne => (hdisj (Subtype.coe_injective.ne hne)).preimage _
  · rintro i j x hij hi hj
    obtain ⟨e, hxe, he⟩ := hmeet i j x.1 (fun h => hij (Subtype.ext h)) hi hj
    have heF : e ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ e,
      (hmemG _).2 (hpart _ x.1 (hsub e hxe).1 x.2)⟩
    exact ⟨⟨e, heF⟩, hxe, by simpa [Subtype.ext_iff] using he⟩
  · have h₁ := key G hG
    have h₂ := key Gᶜ fun e => by simpa only [Finset.mem_compl, not_iff_not] using hG e
    have h₃ : (Finset.univ.filter fun e => u e ∈ Gᶜ) = Fᶜ := by ext e; simp [F]
    rw [h₃, Finset.card_compl, Finset.card_compl] at h₂
    rw [Fintype.card_coe, Fintype.card_coe]
    have := Finset.card_le_univ G
    have := Finset.card_le_univ F
    omega

end FloerLinks.GrigsbyNi

end
