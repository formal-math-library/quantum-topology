/-
The two sides of a bar across a strip.
-/
import Canon.Lemmas.Manifold3.Pattern.LevelLines
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The two sides of a bar across a strip

In a connected, locally connected space let a closed set meet an open connected set in a connected
set at each point of which it has just two sides.  Then each component of what it leaves of the
open set is beside all of it and holds one of the two sides at any point.  So a bar across a strip
cuts the open strip, and an open connected part of it around the bar, into a left and a right.

## Main results

* `Jordan.subset_closure_component_sdiff`: each component is beside all of the closed set.
* `Jordan.component_sdiff_inter_side_nonempty`: it holds one of the two sides.
* `Jordan.exists_strip_sides`: left and right of a bar.
-/

open Set Topology

namespace Jordan

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {U K : Set X}
  (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsClosed K) (hKc : IsPreconnected (U ∩ K))
  (hside : ∀ x ∈ U ∩ K, ∃ N ∈ 𝓝 x, N ⊆ U ∧ ∃ M M' : Set X, IsPreconnected M ∧ IsPreconnected M' ∧
    N \ K = M ∪ M' ∧ N ∩ K ⊆ closure M ∧ N ∩ K ⊆ closure M')

include hU hUc hK hKc hside in
/-- **A component is beside all of the closed set.** -/
theorem subset_closure_component_sdiff {a : X} (ha : a ∈ U \ K) :
    U ∩ K ⊆ closure (connectedComponentIn (U \ K) a) := by
  set O := connectedComponentIn (U \ K) a
  have hOo : IsOpen O := (hU.sdiff hK).connectedComponentIn
  have haO : a ∈ O := mem_connectedComponentIn ha
  have hOsub : O ⊆ U \ K := connectedComponentIn_subset _ _
  intro y hy
  by_contra hycl
  -- some point of the set is in the closure
  obtain ⟨x, hx, hxcl⟩ : ∃ x ∈ U ∩ K, x ∈ closure O := by
    by_contra! hno
    have hcover : U ⊆ O ∪ (closure O)ᶜ := fun z hz => by
      by_cases hzcl : z ∈ closure O
      · have hzK : z ∉ K := fun h => hno z ⟨hz, h⟩ hzcl
        obtain ⟨w, hwz, hwO⟩ := mem_closure_iff.1 hzcl _ (hU.sdiff hK).connectedComponentIn
          (mem_connectedComponentIn (x := z) (⟨hz, hzK⟩ : z ∈ U \ K))
        refine .inl ?_
        show z ∈ connectedComponentIn (U \ K) a
        rw [connectedComponentIn_eq hwO, ← connectedComponentIn_eq hwz]
        exact mem_connectedComponentIn ⟨hz, hzK⟩
      · exact .inr hzcl
    obtain ⟨z, -, hz, hz'⟩ := hUc O (closure O)ᶜ hOo isClosed_closure.isOpen_compl hcover
      ⟨a, ha.1, haO⟩ ⟨y, hy.1, hycl⟩
    exact hz' (subset_closure hz)
  -- next to it as well
  have hnext : ∀ z ∈ U ∩ K, z ∈ closure O → ∃ N ∈ 𝓝 z, N ∩ (U ∩ K) ⊆ closure O := by
    intro z hz hzcl
    obtain ⟨N, hN, hNU, M, M', hM, hM', hNK, hcM, hcM'⟩ := hside z hz
    obtain ⟨w, hwN, hwO⟩ := mem_closure_iff_nhds.1 hzcl N hN
    have hsub : ∀ V : Set X, IsPreconnected V → V ⊆ N \ K → w ∈ V → V ⊆ O := fun V hV hVN hwV => by
      refine (hV.subset_connectedComponentIn hwV (hVN.trans (sdiff_subset_sdiff_left hNU))).trans ?_
      rw [← connectedComponentIn_eq hwO]
    refine ⟨N, hN, fun u hu => ?_⟩
    rcases hNK.le ⟨hwN, (hOsub hwO).2⟩ with h | h
    · exact closure_mono (hsub M hM (subset_union_left.trans hNK.ge) h) (hcM ⟨hu.1, hu.2.2⟩)
    · exact closure_mono (hsub M' hM' (subset_union_right.trans hNK.ge) h) (hcM' ⟨hu.1, hu.2.2⟩)
  choose N hN hNsub using hnext
  obtain ⟨z, hz, hz1, hz2⟩ := hKc (⋃ u : {u // u ∈ U ∩ K ∧ u ∈ closure O},
      interior (N u.1 u.2.1 u.2.2)) (closure O)ᶜ (isOpen_iUnion fun _ => isOpen_interior)
    isClosed_closure.isOpen_compl (fun u hu => by
      by_cases hucl : u ∈ closure O
      · exact .inl (mem_iUnion.2 ⟨⟨u, hu, hucl⟩,
          mem_interior_iff_mem_nhds.2 (hN u hu hucl)⟩)
      · exact .inr hucl)
    ⟨x, hx, mem_iUnion.2 ⟨⟨x, hx, hxcl⟩, mem_interior_iff_mem_nhds.2 (hN x hx hxcl)⟩⟩
    ⟨y, hy, hycl⟩
  obtain ⟨u, hu⟩ := mem_iUnion.1 hz1
  exact hz2 (hNsub u.1 u.2.1 u.2.2 ⟨interior_subset hu, hz⟩)

include hU hUc hK hKc hside in
/-- **A component holds one of the two sides** at each point of the closed set. -/
theorem component_sdiff_inter_side_nonempty {a x : X} (ha : a ∈ U \ K) (hx : x ∈ U ∩ K)
    {N M M' : Set X} (hN : N ∈ 𝓝 x) (hNK : N \ K = M ∪ M') :
    (connectedComponentIn (U \ K) a ∩ M).Nonempty ∨
      (connectedComponentIn (U \ K) a ∩ M').Nonempty := by
  obtain ⟨w, hwN, hwO⟩ := mem_closure_iff_nhds.1
    (subset_closure_component_sdiff hU hUc hK hKc hside ha hx) N hN
  exact (hNK.le ⟨hwN, (connectedComponentIn_subset _ _ hwO).2⟩).imp (fun h => ⟨w, hwO, h⟩)
    fun h => ⟨w, hwO, h⟩

/-- **Left and right of a bar.**  A closed connected set across a strip that has two sides at each
of its inner points cuts the open strip, and an open connected part of it around the inner points,
into two connected sets, one on the left and one on the right. -/
theorem exists_strip_sides {K U : Set (ℝ × ℝ)} {a b : ℝ} (hK : IsClosed K)
    (hKc : IsPreconnected K) (hKi : IsPreconnected (univ ×ˢ Ioo (-1) 1 ∩ K)) {p q : ℝ × ℝ}
    (hp : p ∈ K) (hp2 : p.2 = -1) (hq : q ∈ K) (hq2 : q.2 = 1)
    (hab : ∀ z ∈ K, z.1 ∈ Icc a b) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ univ ×ˢ Ioo (-1) 1) (hKU : univ ×ˢ Ioo (-1) 1 ∩ K ⊆ U)
    (hside : ∀ x ∈ U ∩ K, ∃ N ∈ 𝓝 x, N ⊆ U ∧ ∃ M M' : Set (ℝ × ℝ), IsPreconnected M ∧
      IsPreconnected M' ∧ N \ K = M ∪ M' ∧ N ∩ K ⊆ closure M ∧ N ∩ K ⊆ closure M') :
    ∃ l r : Set (ℝ × ℝ), IsOpen l ∧ IsOpen r ∧ IsPreconnected l ∧ IsPreconnected r ∧
      Disjoint l r ∧ l ∪ r = univ ×ˢ Ioo (-1) 1 \ K ∧ Iio a ×ˢ Ioo (-1) 1 ⊆ l ∧
      Ioi b ×ˢ Ioo (-1) 1 ⊆ r ∧ univ ×ˢ Ioo (-1) 1 ∩ K ⊆ closure l ∧
      univ ×ˢ Ioo (-1) 1 ∩ K ⊆ closure r ∧ IsPreconnected (U ∩ l) ∧ IsPreconnected (U ∩ r) := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Ioo (-1) 1
  have hS : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hSc : IsPreconnected S := isPreconnected_univ.prod isPreconnected_Ioo
  have hsideS : ∀ x ∈ S ∩ K, ∃ N ∈ 𝓝 x, N ⊆ S ∧ ∃ M M' : Set (ℝ × ℝ), IsPreconnected M ∧
      IsPreconnected M' ∧ N \ K = M ∪ M' ∧ N ∩ K ⊆ closure M ∧ N ∩ K ⊆ closure M' := fun x hx =>
    let ⟨N, hN, hNU, h⟩ := hside x ⟨hKU hx, hx.2⟩
    ⟨N, hN, hNU.trans hUs, h⟩
  obtain ⟨x₀, hx₀⟩ : (S ∩ K).Nonempty := by
    obtain ⟨z, hz, hz0⟩ := hKc.intermediate_value hp hq continuous_snd.continuousOn
      (show (0 : ℝ) ∈ Icc p.2 q.2 by rw [hp2, hq2]; norm_num)
    exact ⟨z, ⟨trivial, by rw [hz0]; norm_num⟩, hz⟩
  have hfar : ∀ {J : Set ℝ}, (∀ u ∈ J, u < a ∨ b < u) → J ×ˢ Ioo (-1) 1 ⊆ S \ K :=
    fun hJ z hz => ⟨⟨trivial, hz.2⟩, fun hzK => by
      have h1 := hab z hzK
      rcases hJ _ hz.1 with h | h <;> linarith [h1.1, h1.2]⟩
  set A : ℝ × ℝ := (a - 1, 0)
  set B : ℝ × ℝ := (b + 1, 0)
  have hA : A ∈ Iio a ×ˢ Ioo (-1 : ℝ) 1 :=
    ⟨by simp only [A, mem_Iio]; linarith, by norm_num [A]⟩
  have hB : B ∈ Ioi b ×ˢ Ioo (-1 : ℝ) 1 :=
    ⟨by simp only [B, mem_Ioi]; linarith, by norm_num [B]⟩
  set l := connectedComponentIn (S \ K) A
  set r := connectedComponentIn (S \ K) B
  have hAS : A ∈ S \ K := hfar (J := Iio a) (fun u hu => .inl hu) hA
  have hBS : B ∈ S \ K := hfar (J := Ioi b) (fun u hu => .inr hu) hB
  have hl : Iio a ×ˢ Ioo (-1) 1 ⊆ l := (isPreconnected_Iio.prod isPreconnected_Ioo
    ).subset_connectedComponentIn hA (hfar fun u hu => .inl hu)
  have hr : Ioi b ×ˢ Ioo (-1) 1 ⊆ r := (isPreconnected_Ioi.prod isPreconnected_Ioo
    ).subset_connectedComponentIn hB (hfar fun u hu => .inr hu)
  have hBl : B ∉ l := fun hBl => by
    refine Manifold3.Pattern.not_isPreconnected_across hK hKc hp hp2 hq hq2
      (U := l) ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans
        (prod_mono subset_rfl Ioo_subset_Icc_self)))
      (disjoint_left.2 fun z hz => (connectedComponentIn_subset _ _ hz).2) hab
      (mem_connectedComponentIn hAS) hBl (sub_one_lt a) (lt_add_one b)
      isPreconnected_connectedComponentIn
  have hlr : Disjoint l r := disjoint_left.2 fun z hzl hzr => hBl (by
    show B ∈ connectedComponentIn (S \ K) A
    rw [connectedComponentIn_eq hzl, ← connectedComponentIn_eq hzr]
    exact mem_connectedComponentIn hBS)
  -- the sides at one point
  obtain ⟨N, hN, hNU, M, M', hM, hM', hNK, hcM, hcM'⟩ := hside x₀ ⟨hKU hx₀, hx₀.2⟩
  have hNS : N \ K ⊆ S \ K := sdiff_subset_sdiff_left (hNU.trans hUs)
  have hfill : ∀ {V : Set (ℝ × ℝ)} {c}, IsPreconnected V → V ⊆ S \ K →
      (connectedComponentIn (S \ K) c ∩ V).Nonempty → V ⊆ connectedComponentIn (S \ K) c :=
    fun hV hVS ⟨w, hwc, hwV⟩ => (hV.subset_connectedComponentIn hwV hVS).trans_eq
      (connectedComponentIn_eq hwc).symm
  have hMS : M ⊆ S \ K := (subset_union_left.trans hNK.ge).trans hNS
  have hMS' : M' ⊆ S \ K := (subset_union_right.trans hNK.ge).trans hNS
  have hMne : M.Nonempty := closure_nonempty_iff.1 ⟨x₀, hcM ⟨mem_of_mem_nhds hN, hx₀.2⟩⟩
  have hMne' : M'.Nonempty := closure_nonempty_iff.1 ⟨x₀, hcM' ⟨mem_of_mem_nhds hN, hx₀.2⟩⟩
  have hmeet : ∀ c ∈ S \ K, M ⊆ connectedComponentIn (S \ K) c ∨
      M' ⊆ connectedComponentIn (S \ K) c := fun c hc =>
    (component_sdiff_inter_side_nonempty hS hSc hK hKi hsideS hc hx₀ hN hNK).imp (hfill hM hMS)
      (hfill hM' hMS')
  -- one of them is left, the other right
  obtain ⟨Ml, Mr, hMlc, hMrc, hMl, hMr, hMln, hMrn, hunion⟩ : ∃ Ml Mr : Set (ℝ × ℝ),
      IsPreconnected Ml ∧ IsPreconnected Mr ∧ Ml ⊆ l ∧ Mr ⊆ r ∧ Ml.Nonempty ∧ Mr.Nonempty ∧
      M ∪ M' = Ml ∪ Mr := by
    have hboth : ∀ {V : Set (ℝ × ℝ)}, V.Nonempty → V ⊆ l → ¬ V ⊆ r := fun ⟨v, hv⟩ h h' =>
      disjoint_left.1 hlr (h hv) (h' hv)
    rcases hmeet A hAS with h | h <;> rcases hmeet B hBS with h' | h'
    · exact absurd h' (hboth hMne h)
    · exact ⟨M, M', hM, hM', h, h', hMne, hMne', rfl⟩
    · exact ⟨M', M, hM', hM, h, h', hMne', hMne, union_comm _ _⟩
    · exact absurd h' (hboth hMne' h)
  rw [hunion] at hNK
  have hcov : l ∪ r = S \ K := by
    refine (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
      ).antisymm fun c hc => ?_
    rcases component_sdiff_inter_side_nonempty hS hSc hK hKi hsideS hc hx₀ hN hNK with
      ⟨w, hwc, hwM⟩ | ⟨w, hwc, hwM⟩
    · refine .inl ?_
      show c ∈ connectedComponentIn (S \ K) A
      rw [connectedComponentIn_eq (hMl hwM), ← connectedComponentIn_eq hwc]
      exact mem_connectedComponentIn hc
    · refine .inr ?_
      show c ∈ connectedComponentIn (S \ K) B
      rw [connectedComponentIn_eq (hMr hwM), ← connectedComponentIn_eq hwc]
      exact mem_connectedComponentIn hc
  -- one component of the part in each
  have hpart : ∀ (P Q : Set (ℝ × ℝ)) (c : ℝ × ℝ), IsPreconnected P → P.Nonempty →
      P ⊆ connectedComponentIn (S \ K) c → Disjoint (connectedComponentIn (S \ K) c) Q →
      N \ K = P ∪ Q → IsPreconnected (U ∩ connectedComponentIn (S \ K) c) := by
    intro P Q c hP ⟨m, hm⟩ hPc hdQ hPQ
    have hPU : P ⊆ U \ K :=
      (subset_union_left.trans hPQ.ge).trans (sdiff_subset_sdiff_left hNU)
    suffices U ∩ connectedComponentIn (S \ K) c = connectedComponentIn (U \ K) m by
      rw [this]; exact isPreconnected_connectedComponentIn
    refine Subset.antisymm (fun z ⟨hzU, hzc⟩ => ?_) fun z hz =>
      ⟨(connectedComponentIn_subset _ _ hz).1, connectedComponentIn_eq (hPc hm) ▸
        connectedComponentIn_mono m (sdiff_subset_sdiff_left hUs) hz⟩
    have hzUK : z ∈ U \ K := ⟨hzU, (connectedComponentIn_subset _ _ hzc).2⟩
    rcases component_sdiff_inter_side_nonempty hU hUc hK
      (by rwa [inter_comm U K, show K ∩ U = S ∩ K from Subset.antisymm
        (fun u hu => ⟨hUs hu.2, hu.1⟩) fun u hu => ⟨hu.2, hKU hu⟩]) hside hzUK
      ⟨hKU hx₀, hx₀.2⟩ hN hPQ with ⟨w, hwc, hwP⟩ | ⟨w, hwc, hwQ⟩
    · rw [connectedComponentIn_eq (hP.subset_connectedComponentIn hm hPU hwP),
        ← connectedComponentIn_eq hwc]
      exact mem_connectedComponentIn hzUK
    · exact absurd hwQ (disjoint_left.1 hdQ (connectedComponentIn_eq hzc ▸
        connectedComponentIn_mono z (sdiff_subset_sdiff_left hUs) hwc))
  exact ⟨l, r, (hS.sdiff hK).connectedComponentIn, (hS.sdiff hK).connectedComponentIn,
    isPreconnected_connectedComponentIn, isPreconnected_connectedComponentIn, hlr, hcov, hl, hr,
    subset_closure_component_sdiff hS hSc hK hKi hsideS hAS,
    subset_closure_component_sdiff hS hSc hK hKi hsideS hBS,
    hpart Ml Mr A hMlc hMln hMl (hlr.mono_right hMr) hNK,
    hpart Mr Ml B hMrc hMrn hMr (hlr.symm.mono_right hMl) (hNK.trans (union_comm _ _))⟩

end Jordan
