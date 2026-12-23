/-
Crossings with the same ends are isotopic.
-/
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Positions
import Canon.Lemmas.FieldTheoryResults.FramedCurves.RisingStrands
import Canon.Lemmas.FieldTheoryResults.FramedCurves.StrandPairs
import Mathlib.Topology.Separation.Connected

/-!
# Crossings are unique

The definition of a crossing leaves the shape of its two strands open.  All crossings with the same
ends are isotopic.

## Main results

* `FurtherTheorems.FramedCurves.IsCrossing.isIsotopic`
-/

open Set Filter Topology Function Module
open FieldTheoryResults.FramedCurves HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b w : List Bool} {M N : FramedCurves k a b}

section Ends

variable {S : Set (EuclideanSpace ℝ (Fin (k + 2)))} {s : Set ℝ}
  {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
  {p q : ℝ → EuclideanSpace ℝ (Fin (k + 2))}

/-- Where curves are standard, a continuous curve among them is a vertical line. -/
theorem IsStandard.exists_eq_place (h : IsStandard S g s w) (hs : IsPreconnected s)
    (hp : Continuous p) (hh : ∀ t, p t height = t) (hS : ∀ t ∈ s, p t ∈ S) :
    ∃ r, ∀ t ∈ s, p t = place r t := by
  obtain ⟨l, -, -, hl⟩ := h
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun t ht => ht.elim⟩
  have hc : Continuous fun t => p t row :=
    (EuclideanSpace.proj row : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).continuous.comp hp
  have h1 : ∀ t ∈ s, ∃ r ∈ l.map Prod.fst, p t = place r t := fun t ht => by
    obtain ⟨q, hq, e⟩ := (hl (p t) (by rwa [hh])).1.1 (hS t ht)
    rw [hh] at e
    exact ⟨q.1, List.mem_map_of_mem hq, e⟩
  have h2 : ((fun t => p t row) '' s).Subsingleton := by
    refine not_nontrivial_iff.1 fun h3 =>
      IsPreconnected.infinite_of_nontrivial (hs.image _ hc.continuousOn) h3 ?_
    refine (l.map Prod.fst).finite_toSet.subset ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, e⟩ := h1 t ht
    simpa [e] using hr
  refine ⟨p t₀ row, fun t ht => ?_⟩
  obtain ⟨r, -, e⟩ := h1 t ht
  have h3 := h2 (mem_image_of_mem _ ht) (mem_image_of_mem _ ht₀)
  simp only [e, place_row] at h3
  rw [e, h3]

/-- Standard curves that meet a height in two points are two curves. -/
theorem IsStandard.length_eq_two (h : IsStandard S g s w) {t r r' : ℝ} (ht : t ∈ s) (hr : r ≠ r')
    (hS : ∀ x, x height = t → (x ∈ S ↔ x = place r t ∨ x = place r' t)) : w.length = 2 := by
  obtain ⟨l, rfl, hp, hl⟩ := h
  have h1 : (l.map Prod.fst).Nodup := (List.pairwise_map.2 hp).imp fun h => ne_of_lt h
  have h2 : (l.map Prod.fst).toFinset = {r, r'} := by
    ext x
    have h3 := (hl (place x t) (by rwa [place_height])).1.symm.trans
      (hS (place x t) (place_height _ _))
    have h4 : ∀ {x y : ℝ}, (place x t : EuclideanSpace ℝ (Fin (k + 2))) = place y t ↔ x = y :=
      ⟨fun h => by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) h,
        fun h => by rw [h]⟩
    rw [place_height] at h3
    simp only [h4] at h3
    rw [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, ← h3, List.mem_map]
    exact exists_congr fun q => and_congr_right fun _ => eq_comm
  rw [List.length_map, ← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup h1, h2,
    Finset.card_pair hr]

end Ends

section Strands

variable {j : Fin k} {P : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2))}

/-- The strands of a crossing; the strand `false` starts on the left. -/
structure IsStrands (M : FramedCurves k a b) (j : Fin k)
    (P : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  isBlackboard : M.IsBlackboard
  carrier_eq : M.carrier = range (P false) ∪ range (P true)
  continuous i : Continuous (P i)
  height_eq i t : P i t height = t
  bottom : P false 0 row < P true 0 row
  top : P true 1 row < P false 1 row
  depth_lt t : P false t row = P true t row → P true t (depth j) < P false t (depth j)

theorem IsCrossing.exists_isStrands (h : M.IsCrossing) : ∃ j P, IsStrands M j P := by
  obtain ⟨h1, p, q, j, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨j, fun i => bif i then q else p, h1, h2, by rintro (_ | _); exacts [h3, h4], by
    rintro (_ | _) t; exacts [(h5 t).1, (h5 t).2], h6, h7, h8⟩

namespace IsStrands

variable (h : IsStrands M j P)
include h

theorem mem (i : Bool) (t : ℝ) : P i t ∈ M.carrier := by
  rw [h.carrier_eq]
  cases i
  · exact .inl (mem_range_self t)
  · exact .inr (mem_range_self t)

theorem ne {i i' : Bool} (hi : i ≠ i') (t t' : ℝ) : P i t ≠ P i' t' := by
  have key : ∀ t t', P false t ≠ P true t' := fun t t' heq => by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) heq
    simp only [h.height_eq] at h1
    subst h1
    exact (h.depth_lt t (congrArg (fun x => x row) heq)).ne'
      (congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x (depth j)) heq)
  cases i <;> cases i'
  · exact absurd rfl hi
  · exact key t t'
  · exact (key t' t).symm
  · exact absurd rfl hi

/-- The strands are rising curves. -/
theorem isRising (i : Bool) : IsRising M.carrier (P i) where
  continuous := h.continuous i
  height_eq := h.height_eq i
  mem := h.mem i
  exists_localEquation t := M.framing.isSubmanifold _ (h.mem i t)
  eventually_eq t := by
    have h1 : IsClosed {x | x = P (!i) (x height)} := isClosed_eq continuous_id
      ((h.continuous _).comp (EuclideanSpace.proj height :
        EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).continuous)
    have h2 : P i t ∉ {x | x = P (!i) (x height)} := h.ne (by cases i <;> simp) _ _
    filter_upwards [h1.isOpen_compl.mem_nhds h2] with y hy hyM
    have h3 : ∀ i', y ∈ range (P i') → y = P i' (y height) := by
      rintro i' ⟨r, rfl⟩
      rw [h.height_eq]
    rw [h.carrier_eq] at hyM
    cases i
    · exact h3 _ (hyM.resolve_right fun h4 => hy (h3 _ h4))
    · exact h3 _ (hyM.resolve_left fun h4 => hy (h3 _ h4))
  turned_ne t e he he0 h1 := by
    refine (isFlat_of_tangentSpace_eq h.isBlackboard (h.mem i t) he0
      (tangentSpace_eq_span (h.mem i t) he he0)).inner_ne_zero ?_
    rw [h1, inner_zero_right]
  row_mem t := M.mem_Ioo _ (h.mem i t) (Fin.last k)
  upright t ht e he he0 := by
    obtain ⟨p, q, hP⟩ := exists_hasPositions M
    obtain ⟨s, hs⟩ := hP.exists_signFrame (h.mem i t) (by rwa [h.height_eq])
    have h1 := eq_smul_up (e := e) (s := s) fun j' => by
      rw [← hs, real_inner_comm]
      exact inner_frameAt (h.mem i t) he j'
    rw [h1, he0, zero_smul]

theorem exists_bottom : ∃ r : Bool → ℝ, r false < r true ∧ ∀ i, ∀ t ≤ 0, P i t = place (r i) t := by
  choose r hr using fun i => (M.isFamily_still.bottom 0).exists_eq_place isPreconnected_Iic
    (h.continuous i) (h.height_eq i) fun t _ => h.mem i t
  refine ⟨r, ?_, hr⟩
  simpa [hr _ 0 self_mem_Iic] using h.bottom

theorem exists_top : ∃ r : Bool → ℝ, r true < r false ∧ ∀ i, ∀ t ≥ 1, P i t = place (r i) t := by
  choose r hr using fun i => (M.isFamily_still.top 0).exists_eq_place isPreconnected_Ici
    (h.continuous i) (h.height_eq i) fun t _ => h.mem i t
  refine ⟨r, ?_, hr⟩
  simpa [hr _ 1 self_mem_Ici] using h.top

/-- There are two ends at the bottom and two at the top. -/
theorem length_eq_two : a.length = 2 ∧ b.length = 2 := by
  have key : ∀ x, x ∈ M.carrier ↔ x = P false (x height) ∨ x = P true (x height) := fun x => by
    rw [h.carrier_eq]
    refine or_congr ⟨?_, fun h1 => ⟨_, h1.symm⟩⟩ ⟨?_, fun h1 => ⟨_, h1.symm⟩⟩
    all_goals
      rintro ⟨t, rfl⟩
      rw [h.height_eq]
  obtain ⟨r, hr, h1⟩ := h.exists_bottom
  obtain ⟨q, hq, h2⟩ := h.exists_top
  refine ⟨(M.isFamily_still.bottom 0).length_eq_two (t := 0) self_mem_Iic hr.ne fun x hx => ?_,
    (M.isFamily_still.top 0).length_eq_two (t := 1) self_mem_Ici hq.ne' fun x hx => ?_⟩
  · rw [← h1 false 0 le_rfl, ← h1 true 0 le_rfl, ← hx]
    exact key x
  · rw [← h2 false 1 le_rfl, ← h2 true 1 le_rfl, ← hx]
    exact key x

/-- The strands keep their order if they are shifted a little. -/
theorem exists_margin : ∃ ε > 0, ∀ t t', |t - t'| ≤ ε → P false t row = P true t' row →
    P true t' (depth j) < P false t (depth j) := by
  obtain ⟨r, hr, h1⟩ := h.exists_bottom
  obtain ⟨q, hq, h2⟩ := h.exists_top
  have hc : ∀ i (l : Fin (k + 2)), Continuous fun t => P i t l := fun i l =>
    (EuclideanSpace.proj l :
      EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).continuous.comp (h.continuous i)
  let B : Set (ℝ × ℝ) := (Icc (-1) 2 ×ˢ Icc (-1) 2) ∩ {x | P false x.1 row = P true x.2 row ∧
    P false x.1 (depth j) ≤ P true x.2 (depth j)}
  have hB : IsCompact B := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_eq ((hc _ _).comp continuous_fst) ((hc _ _).comp continuous_snd)).inter
      (isClosed_le ((hc _ _).comp continuous_fst) ((hc _ _).comp continuous_snd)))
  obtain ⟨δ, hδ, h3⟩ := hB.exists_forall_le' (f := fun x => |x.1 - x.2|) (a := 0) (by fun_prop)
    fun x hx => abs_pos.2 fun h0 => by
      obtain ⟨-, h4, h5⟩ := hx
      rw [sub_eq_zero.1 h0] at h4 h5
      exact (h.depth_lt _ h4).not_ge h5
  refine ⟨min (δ / 2) 1, by positivity, fun t t' htt heq => ?_⟩
  by_contra hle
  have h4 := abs_le.1 (htt.trans (min_le_right _ _))
  by_cases ht : t ∈ Icc (-1 : ℝ) 2 ∧ t' ∈ Icc (-1 : ℝ) 2
  · have := (h3 (t, t') ⟨ht, heq, not_lt.1 hle⟩).trans (htt.trans (min_le_left _ _))
    linarith
  · have h5 : (t ≤ 0 ∧ t' ≤ 0) ∨ (1 ≤ t ∧ 1 ≤ t') := by
      by_contra h6
      push Not at h6
      refine ht ⟨⟨?_, ?_⟩, ?_, ?_⟩
      all_goals
        by_contra h7
        push Not at h7
        have := h6.1
        have := h6.2
        grind
    rcases h5 with h5 | h5
    · rw [h1 _ _ h5.1, h1 _ _ h5.2, place_row, place_row] at heq
      exact hr.ne heq
    · rw [h2 _ _ h5.1, h2 _ _ h5.2, place_row, place_row] at heq
      exact hq.ne' heq

omit h in
/-- The strands of a crossing can be made smooth graphs over the height. -/
theorem exists_smooth {s₁ s₂ t₁ t₂ : Bool} {M : FramedCurves k [s₁, s₂] [t₁, t₂]}
    (h : IsStrands M j P) : ∃ (N : FramedCurves k [s₁, s₂] [t₁, t₂])
      (c : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2))),
      IsStrands N j c ∧ IsStrandPair c ∧ M.IsIsotopic N := by
  obtain ⟨ε, hε, hmar⟩ := h.exists_margin
  obtain ⟨r, hr, hrP⟩ := h.exists_bottom
  obtain ⟨q, hq, hqP⟩ := h.exists_top
  choose γ τ hγ hτ hτs hγτ hτε hτ0 hd using fun i => (h.isRising i).exists_param (half_pos hε)
  have hγh : ∀ i t, γ i t height = τ i t := fun i t => by rw [hγτ, h.height_eq]
  let c : Bool → ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun i t => γ i t + (t - γ i t height) • up k
  have hch : ∀ i t, c i t height = t := fun i t => by simp [c, up]
  have hcl : ∀ i t (l : Fin (k + 1)), c i t l.castSucc = P i (τ i t) l.castSucc := fun i t l => by
    simp [c, up, hγτ, height, Fin.castSucc_ne_last]
  have hout : ∀ i, ∀ t ∉ Ioo (0 : ℝ) 1, γ i t = P i t ∧ c i t = P i t := fun i t ht => by
    simp only [c, hγτ, hτ0 i t ht, h.height_eq, sub_self, zero_smul, add_zero, and_self]
  have hpγ : IsStrandPair γ :=
    { contDiff := hγ
      strictMono := fun i => by simpa only [hγh] using hτ i
      mem_Ioo := fun i t => M.mem_Ioo _ (hγτ i t ▸ h.mem i _)
      bottom := ⟨r, hr, fun i t ht => ((hout i t fun h => h.1.not_ge ht).1).trans (hrP i t ht)⟩
      top := ⟨q, hq, fun i t ht => ((hout i t fun h => h.2.not_ge ht).1).trans (hqP i t ht)⟩ }
  have hpc : IsStrandPair c :=
    { contDiff := fun i => by
        have h1 : ContDiff ℝ ∞ fun t => γ i t height := (EuclideanSpace.proj height :
          EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).contDiff.comp (hγ i)
        exact (hγ i).add ((contDiff_id.sub h1).smul contDiff_const)
      strictMono := fun i => by
        simp only [hch]
        exact strictMono_id
      mem_Ioo := fun i t l => by
        rw [hcl]
        exact M.mem_Ioo _ (h.mem i _) l
      bottom := ⟨r, hr, fun i t ht => ((hout i t fun h => h.1.not_ge ht).2).trans (hrP i t ht)⟩
      top := ⟨q, hq, fun i t ht => ((hout i t fun h => h.2.not_ge ht).2).trans (hqP i t ht)⟩ }
  have hdir : IsDirect (arcs γ) (arcs c) := by
    refine hpγ.isDirect hpc (fun i t => (h.isRising i).turned_ne (τ i t) _ ?_ (hd i t)) hch
      fun t t' s hs heq => ?_
    · rw [← hγτ]
      exact deriv_mem_tangentSpace ((hγ i).differentiable (by simp))
        (fun t => hγτ i t ▸ h.mem i _) t
    · have key : ∀ l : Fin (k + 1),
          P false (τ false t) l.castSucc = P true (τ true t') l.castSucc := fun l => by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x l.castSucc) heq
        simpa [hcl, hγτ] using this
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hγh, hch] at h1
      have h2 := abs_le.1 (hτε false t)
      have h3 := abs_le.1 (hτε true t')
      refine absurd (key j.castSucc) (hmar _ _ ?_ (key (Fin.last k))).ne'
      rw [abs_le]
      constructor <;> nlinarith [hs.1, hs.2]
  have hγP : ∀ i, range (γ i) = range (P i) := fun i => by
    rw [show γ i = P i ∘ τ i from funext (hγτ i), (hτs i).range_comp]
  obtain ⟨N, hNB, hNc, hMN⟩ := hpγ.exists_isBlackboard hpc hdir
    (by rw [hγP, hγP]; exact h.carrier_eq) h.isBlackboard
  refine ⟨N, c, ⟨hNB, hNc, fun i => (hpc.contDiff i).continuous, hch, ?_, ?_, fun t heq => ?_⟩,
    hpc, hMN⟩
  · rw [(hout _ _ (by simp)).2, (hout _ _ (by simp)).2]
    exact h.bottom
  · rw [(hout _ _ (by simp)).2, (hout _ _ (by simp)).2]
    exact h.top
  · have h1 : c false t (Fin.last k).castSucc = c true t (Fin.last k).castSucc := heq
    have h2 := abs_le.1 (hτε false t)
    have h3 := abs_le.1 (hτε true t)
    have h4 := hmar _ _ (abs_le.2 ⟨by linarith, by linarith⟩) ((hcl _ _ _).symm.trans
      (h1.trans (hcl _ _ _)))
    exact (hcl _ _ _).trans_lt (h4.trans_eq (hcl _ _ _).symm)

end IsStrands

/-- **Crossings with the same ends are isotopic.** -/
theorem IsCrossing.isIsotopic (hM : M.IsCrossing) (hN : N.IsCrossing) : M.IsIsotopic N := by
  obtain ⟨i, P, hP⟩ := hM.exists_isStrands
  obtain ⟨j, Q, hQ⟩ := hN.exists_isStrands
  obtain ⟨s₁, s₂, rfl⟩ := List.length_eq_two.1 hP.length_eq_two.1
  obtain ⟨t₁, t₂, rfl⟩ := List.length_eq_two.1 hP.length_eq_two.2
  obtain ⟨M₁, c, hc, hc', h1⟩ := hP.exists_smooth
  obtain ⟨N₁, d, hd, hd', h2⟩ := hQ.exists_smooth
  obtain ⟨M₂, hM₂, hMc, h3⟩ := hc'.exists_isBlackboard (hc'.sides i)
    (hc'.isDirect_sides i hc.height_eq hc.depth_lt) hc.carrier_eq hc.isBlackboard
  obtain ⟨N₂, hN₂, hNd, h4⟩ := hd'.exists_isBlackboard (hd'.sides j)
    (hd'.isDirect_sides j hd.height_eq hd.depth_lt) hd.carrier_eq hd.isBlackboard
  exact (h1.trans h3).trans (((hc'.sides i).isIsotopic (hd'.sides j)
    (hc'.isDirect_sides_sides i j hd') hMc hM₂ hNd hN₂).trans (h2.trans h4).symm)

end Strands

end FurtherTheorems.FramedCurves
