/-
A further family with tips keeps a multi-diagram admissible.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamily
import Canon.Lemmas.FloerAnalysis.HS.IndicatorValues
import Canon.Lemmas.FloerAnalysis.HS.SlideLower
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.ForgetFamily

/-!
# Further families with tips

Let a further family of a multi-diagram have tips: for every circle and each sign a path from a
basepoint misses the families of the multi-diagram and crosses this circle alone, with that sign.
A non-negative multi-periodic domain has no jump along the further family, so it is a domain of the
multi-diagram, and the larger multi-diagram is admissible as soon as the smaller one is.

## Main definitions

* `FurtherProofs.FloerNaturality.HasTips`: the tips of a family.

## Main results

* `FurtherProofs.FloerNaturality.HasTips.exists_isMultiPeriodicDomain`: domains without jump.
* `FurtherProofs.FloerNaturality.HasTips.isAdmissible`: the larger multi-diagram is admissible.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The circles `a` have *tips* in the complement of `C`: for every circle and each sign a path from
a point of `w` to a point off the circles misses `C`, crosses this circle once with that sign and
the other circles zero times. -/
def HasTips {S : Type*} [TopologicalSpace S] {d : ℕ} (w C : Set S) (a : Fin d → Circle → S) :
    Prop :=
  ∃ F : CutFamily S (Fin d), F.union = circleSet a ∧
    ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ w, ∃ y ∉ F.union, ∃ γ : Path x y, (∀ t, γ t ∉ C) ∧
      crossing (F.isCut i) γ = e ∧ ∀ l, l ≠ i → crossing (F.isCut l) γ = 0

/-- Tips in the complement of a set are tips in the complement of a smaller one. -/
theorem HasTips.mono {S : Type*} [TopologicalSpace S] {d : ℕ} {w C C' : Set S}
    {a : Fin d → Circle → S} (h : HasTips w C a) (hC : C' ⊆ C) : HasTips w C' a := by
  obtain ⟨F, hF, htips⟩ := h
  refine ⟨F, hF, fun i e he => ?_⟩
  obtain ⟨x, hx, y, hy, γ, hγ, h⟩ := htips i e he
  exact ⟨x, hx, y, hy, γ, fun t ht => hγ t (hC ht), h⟩

variable {n : ℕ} {M : MultiDiagram n} {φ : M.Surface → ℤ}

/-- The lift of a multi-periodic domain for given cut functions of the families. -/
theorem exists_lift_of_isMultiPeriodicDomain (hφ : M.IsMultiPeriodicDomain φ)
    {F : Fin n → CutFamily M.Surface (Fin M.d)} (hF : ∀ i, (F i).union = circleSet (M.curve i)) :
    ∃ (N : Fin n → Fin M.d → ℤ) (L : C(M.Surface, ℝ)),
      ∀ x ∉ ⋃ i, (F i).union, L x = φ x + ∑ i, (F i).combo (N i) x := by
  have : LocallyConnectedSpace M.Surface := ChartedSpace.locallyConnectedSpace ℂ M.Surface
  have : NeZero n := ⟨by have := M.two_le; omega⟩
  have hother : ∀ i, otherCuts F i = ⋃ j ∈ {j | j ≠ i}, ⋃ c, range (M.curve j c) := fun i => by
    simp only [otherCuts, hF, circleSet]
  refine exists_multiLift (b := range M.w) (fun i j hij x hx => ?_) fun i => ?_
  · rw [hF, hF] at hx
    refine ⟨?_, fun l hl hl' hxl => ?_⟩
    · rw [hF, hother]
      exact M.exists_isCrossingChart i ⟨hx.1, mem_iUnion₂.2 ⟨j, hij.symm, hx.2⟩⟩
    · rw [hF] at hxl
      obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hx.1
      obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hx.2
      obtain ⟨c₃, h₃⟩ := mem_iUnion.1 hxl
      exact (M.no_triple_point i j l hij hl'.symm hl.symm c₁ c₂ c₃).le ⟨⟨h₁, h₂⟩, h₃⟩
  · rw [hF, hother]
    exact hφ i

/-- A multi-diagram is admissible when its multi-periodic domains without negative values vanish. -/
theorem isAdmissible_of_nonneg (h : ∀ φ, M.IsMultiPeriodicDomain φ →
    (∀ x ∉ ⋃ i, ⋃ c, range (M.curve i c), 0 ≤ φ x) →
      ∀ x ∉ ⋃ i, ⋃ c, range (M.curve i c), φ x = 0) : M.IsAdmissible := by
  intro φ hφ ⟨p, hp, hne⟩
  by_contra hcon
  rcases not_and_or.1 hcon with hle | hge
  · exact hne (neg_eq_zero.1 (h (-φ) hφ.neg
      (fun x hx => neg_nonneg.2 (not_lt.1 fun h' => hle ⟨x, hx, h'⟩)) p hp))
  · exact hne (h φ hφ (fun x hx => not_lt.1 fun h' => hge ⟨x, hx, h'⟩) p hp)

variable {a : Fin M.d → Circle → M.Surface} {h : M.IsFurtherFamily a}

/-- The circles of the larger multi-diagram. -/
theorem iUnion_circleSet_addFamily :
    ⋃ i, ⋃ c, range ((M.addFamily h).curve i c) =
      (⋃ i, ⋃ c, range (M.curve i c)) ∪ circleSet a := by
  ext x
  simp [Fin.exists_fin_succ', circleSet]

/-- **Domains without jump.**  A non-negative domain of the larger multi-diagram is, off the
circles, one of the smaller multi-diagram. -/
theorem HasTips.exists_isMultiPeriodicDomain
    (ht : HasTips (range M.w) (⋃ i, ⋃ c, range (M.curve i c)) a)
    {φ : M.Surface → ℤ} (hφ : (M.addFamily h).IsMultiPeriodicDomain φ)
    (hpos : ∀ x ∉ (⋃ i, ⋃ c, range (M.curve i c)) ∪ circleSet a, 0 ≤ φ x) :
    ∃ φ' : M.Surface → ℤ, M.IsMultiPeriodicDomain φ' ∧
      ∀ x ∉ (⋃ i, ⋃ c, range (M.curve i c)) ∪ circleSet a, φ' x = φ x := by
  classical
  obtain ⟨F₀, hF₀, htips⟩ := ht
  choose C hC using fun i => exists_cutFamily_of_circles (M.curve_isSmoothEmbedding i)
    (M.curve_disjoint i)
  set F : Fin (n + 1) → CutFamily M.Surface (Fin M.d) := Fin.snoc C F₀ with hFdef
  have hlast : F (Fin.last n) = F₀ := Fin.snoc_last ..
  have hcast : ∀ i : Fin n, (F i.castSucc).union = circleSet (M.curve i) := fun i => by
    rw [hFdef, Fin.snoc_castSucc]
    exact iUnion_congr (hC i)
  have hF : ∀ i, (F i).union = circleSet ((M.addFamily h).curve i) := fun i => by
    cases i using Fin.lastCases with
    | last => rw [hlast, hF₀]; simp [circleSet]
    | cast i => rw [hcast]; simp [circleSet]
  obtain ⟨N, L, hL⟩ := exists_lift_of_isMultiPeriodicDomain hφ hF
  have hall : ⋃ i, (F i).union = (⋃ i, ⋃ c, range (M.curve i c)) ∪ circleSet a := by
    rw [← iUnion_circleSet_addFamily (h := h)]
    exact iUnion_congr hF
  have hother : otherCuts F (Fin.last n) = ⋃ i, ⋃ c, range (M.curve i c) := by
    ext x
    simp only [mem_otherCuts, Fin.exists_fin_succ', hcast, ne_eq, Fin.castSucc_ne_last,
      not_false_eq_true, true_and, not_true_eq_false, false_and, or_false, mem_iUnion, circleSet]
  have hw : ∀ x ∈ range M.w, x ∉ ⋃ i, (F i).union := by
    rintro _ ⟨m, rfl⟩ hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rw [hF i] at hi
    exact (M.addFamily h).w_notMem m i hi
  have hN : N (Fin.last n) = 0 := coeff_eq_zero_of_tips hL fun i e he => by
    obtain ⟨x, hx, y, hy, γ, hγ, hi, hl⟩ := htips i e he
    have hyo : y ∉ (⋃ i, ⋃ c, range (M.curve i c)) ∪ circleSet a := by
      rintro (hm | hm)
      · exact hγ 1 (by rwa [γ.target])
      · exact hy (hF₀ ▸ hm)
    refine ⟨x, y, hw x hx, hall ▸ hyo, (hφ 0).2.1 x hx, hpos y hyo, γ, fun t => hother ▸ hγ t, ?_,
      fun l hli => ?_⟩
    · rwa [hlast]
    · rw [hlast]; exact hl l hli
  obtain ⟨φ', hφ', hsplit⟩ := exists_forget hL (R := {i | i ≠ Fin.last n}) fun i hi => by
    rw [not_not.1 hi, hN]
  refine ⟨φ', fun i => ?_, fun x hx => hφ' x (hall ▸ hx)⟩
  have hs := hsplit i.castSucc (Fin.castSucc_ne_last i)
  have hrest : (⋃ b ∈ {b | b ∈ {i | i ≠ Fin.last n} ∧ b ≠ i.castSucc}, (F b).union) =
      ⋃ j ∈ {j | j ≠ i}, ⋃ c, range (M.curve j c) := by
    ext x
    simp only [mem_iUnion₂]
    constructor
    · rintro ⟨b, ⟨hb, hbi⟩, hx⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hb
      exact ⟨j, fun e => hbi (congrArg _ e), (hcast j).le hx⟩
    · rintro ⟨j, hj, hx⟩
      exact ⟨j.castSucc, ⟨Fin.castSucc_ne_last j, fun e => hj (Fin.castSucc_injective n e)⟩,
        (hcast j).ge hx⟩
  rw [hcast, hrest] at hs
  exact isPeriodicDomain_of_isSplit hs fun y hy => (hφ' y (hw y hy)).trans ((hφ 0).2.1 y hy)

/-- **A further family with tips keeps the multi-diagram admissible.** -/
theorem HasTips.isAdmissible
    (ht : HasTips (range M.w) (⋃ i, ⋃ c, range (M.curve i c)) a) (hM : M.IsAdmissible) :
    (M.addFamily h).IsAdmissible := by
  refine isAdmissible_of_nonneg fun φ hφ hpos => ?_
  rw [iUnion_circleSet_addFamily] at hpos ⊢
  obtain ⟨φ', hφ', heq⟩ := ht.exists_isMultiPeriodicDomain hφ hpos
  have hpos' : ∀ x ∉ ⋃ i, ⋃ c, range (M.curve i c), 0 ≤ φ' x := fun x hx => by
    let i₀ : Fin n := ⟨0, two_pos.trans_le M.two_le⟩
    have hsub : (circleSet (M.curve i₀) ∪ ⋃ j ∈ {j | j ≠ i₀}, ⋃ c, range (M.curve j c)) ⊆
        ⋃ i, ⋃ c, range (M.curve i c) :=
      union_subset (subset_iUnion (fun i => ⋃ c, range (M.curve i c)) i₀)
        (iUnion₂_subset fun j _ => subset_iUnion (fun i => ⋃ c, range (M.curve i c)) j)
    have hcl : IsClosed (⋃ i, ⋃ c, range (M.curve i c)) := isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun c =>
        (isCompact_range (M.curve_isSmoothEmbedding i c).isEmbedding.continuous).isClosed
    have hcont := ((hφ'.isSplit i₀).continuousOn.mono (compl_subset_compl.2 hsub)).continuousAt
      (hcl.isOpen_compl.mem_nhds hx)
    obtain ⟨y, hy, hya⟩ := ((M.addFamily h).dense_compl_curves.inter_open_nonempty _
      (isOpen_interior) (⟨x, mem_interior_iff_mem_nhds.2 (hcont.preimage_mem_nhds
        ((isOpen_discrete {φ' x}).mem_nhds rfl))⟩))
    rw [iUnion_circleSet_addFamily] at hya
    have e : φ' y = φ' x := mem_singleton_iff.1 (mem_preimage.1 (interior_subset hy))
    rw [← e, heq y hya]
    exact hpos y hya
  intro x hx
  rw [← heq x hx]
  by_contra hne
  obtain ⟨-, y, hy, hlt⟩ := hM φ' hφ' ⟨x, fun h => hx (Or.inl h), hne⟩
  exact hlt.not_ge (hpos' y hy)

end FurtherProofs.FloerNaturality
