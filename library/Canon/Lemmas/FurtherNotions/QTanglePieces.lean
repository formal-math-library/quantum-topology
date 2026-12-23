import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.EndPlaces
import Canon.Lemmas.Tangle.ProductWords

/-!
# The pieces of one framed tangle above another

If a diagram consists of a diagram of one framed tangle above a diagram of another one, its
components are made up of the components of the two as those of the framed tangles are.

## Main definitions and results

* `Supplements.stackPiece`: the components of the two framed tangles, one above the other.
* `Supplements.isChain_inter_nonempty_of_isLinkedStack`: consecutive pieces of a component meet.
* `Supplements.exists_component_eq_of_isLinkedStack`: the pieces of a component make it up.
-/

open Set TangleB FiniteTypeFoundations
open FiniteTypeFoundations.QTangleDecomposition

noncomputable section

namespace Supplements

variable {X Y Z : Type} {a c a₁ c₁ a₂ c₂ : ℕ}

/-! ### The end points on a line, from the left to the right -/

/-- The end points of a tangle at the height of one of them, from their abscissas. -/
theorem endPoint_eq_of_isTopEnd_iff (T : TangleB a c) {d d' : Fin a × Bool}
    (h : T.IsTopEnd d' ↔ T.IsTopEnd d) :
    T.endPoint d' = ((T.endPoint d').1, 0, (T.endPoint d).2.2) := by
  refine Prod.ext rfl (Prod.ext (T.endPoint_mem_endLines d').2.2.1 ?_)
  by_cases hd : T.IsTopEnd d
  · exact (h.2 hd).trans hd.symm
  · exact ((T.not_isTopEnd_iff d').1 fun h' => hd (h.1 h')).trans ((T.not_isTopEnd_iff d).1 hd).symm

/-- The number of end points on the left of one of them, counted by their abscissas. -/
theorem endRank_eq_ncard (T : TangleB a c) (d : Fin a × Bool) :
    endRank T d = {x | (∃ d', T.endPoint d' = (x, 0, (T.endPoint d).2.2)) ∧
      x < (T.endPoint d).1}.ncard := by
  rw [endRank, ← InjOn.ncard_image (f := fun d' => (T.endPoint d').1)]
  · congr 1
    ext x
    constructor
    · rintro ⟨d', ⟨h, hx⟩, rfl⟩
      exact ⟨⟨d', endPoint_eq_of_isTopEnd_iff T h⟩, hx⟩
    · rintro ⟨⟨d', h⟩, hx⟩
      exact ⟨d', ⟨by rw [IsTopEnd, IsTopEnd, h], by rwa [h]⟩, by simp only [h]⟩
  · rintro d' ⟨h, -⟩ d'' ⟨h', -⟩ hx
    refine T.endPoint_injective ?_
    rw [endPoint_eq_of_isTopEnd_iff T h, endPoint_eq_of_isTopEnd_iff T h',
      show (T.endPoint d').1 = (T.endPoint d'').1 from hx]

/-- The end points at a place are the beginnings and the ends of the arcs there. -/
theorem exists_endPoint_eq_iff {T : TangleB a c} {p : ℝ × ℝ × ℝ} :
    (∃ d, T.endPoint d = p) ↔ (∃ i, T.arc i 0 = p) ∨ ∃ i, T.arc i 1 = p := by
  constructor
  · rintro ⟨⟨i, _ | _⟩, hi⟩
    exacts [Or.inl ⟨i, hi⟩, Or.inr ⟨i, hi⟩]
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    exacts [⟨(i, false), hi⟩, ⟨(i, true), hi⟩]

/-- If the end points of one tangle on a line are over those of another one on a line, end points
there with as many others on their left are over each other. -/
theorem endPoint_add_eq {T : TangleB a c} {T' : TangleB a₁ c₁} {d : Fin a × Bool}
    {d' : Fin a₁ × Bool} {s z z' : ℝ} (hz : (T.endPoint d).2.2 = z)
    (hz' : (T'.endPoint d').2.2 = z') (hs : z + s = z')
    (hE : ∀ x, (∃ i, T.endPoint i = (x, 0, z)) ↔ ∃ i, T'.endPoint i = (x, 0, z'))
    (hr : endRank T d = endRank T' d') : T.endPoint d + (0, 0, s) = T'.endPoint d' := by
  have e := endPoint_eq_of_isTopEnd_iff T (Iff.refl (T.IsTopEnd d))
  have e' := endPoint_eq_of_isTopEnd_iff T' (Iff.refl (T'.IsTopEnd d'))
  rw [hz] at e
  rw [hz'] at e'
  rw [endRank_eq_ncard, endRank_eq_ncard, hz, hz'] at hr
  simp only [← hE] at hr
  have hlt : ∀ x y, (∃ i, T.endPoint i = (x, 0, z)) → x < y →
      {u | (∃ i, T.endPoint i = (u, 0, z)) ∧ u < x}.ncard <
        {u | (∃ i, T.endPoint i = (u, 0, z)) ∧ u < y}.ncard := fun x y hx hxy =>
    ncard_lt_ncard ⟨fun u hu => ⟨hu.1, hu.2.trans hxy⟩, fun h => lt_irrefl x (h ⟨hx, hxy⟩).2⟩
      ((finite_range fun i => (T.endPoint i).1).subset fun u ⟨⟨i, hi⟩, _⟩ => ⟨i, by simp only [hi]⟩)
  have hx : (T.endPoint d).1 = (T'.endPoint d').1 := by
    rcases lt_trichotomy (T.endPoint d).1 (T'.endPoint d').1 with hx | hx | hx
    · exact absurd hr (hlt _ _ ⟨d, e⟩ hx).ne
    · exact hx
    · exact absurd hr (hlt _ _ ((hE _).2 ⟨d', e'⟩) hx).ne'
  rw [e, e', hx, ← hs]
  simp

/-! ### The pieces of the components of one framed tangle above another -/

variable {L : FramedTangleB a c} {L₁ : FramedTangleB a₁ c₁} {L₂ : FramedTangleB a₂ c₂}
  {e : X ≃ Fin a ⊕ Fin c} {e₁ : Y ≃ Fin a₁ ⊕ Fin c₁} {e₂ : Z ≃ Fin a₂ ⊕ Fin c₂}
  {D : QTangleDecomposition X} {D₁ : QTangleDecomposition Y} {D₂ : QTangleDecomposition Z}
  {p : X → List (Y ⊕ Z)}

/-- The components of a framed tangle, moved up by the height of another one, and those of the
latter. -/
def stackPiece (L₁ : FramedTangleB a₁ c₁) (L₂ : FramedTangleB a₂ c₂) (e₁ : Y ≃ Fin a₁ ⊕ Fin c₁)
    (e₂ : Z ≃ Fin a₂ ⊕ Fin c₂) : Y ⊕ Z → Set (ℝ × ℝ × ℝ) :=
  Sum.elim (fun y => (· + (0, 0, L₂.height)) '' L₁.toTangleB.component (e₁ y))
    fun z => L₂.toTangleB.component (e₂ z)

/-- The end points of an arc are on its component. -/
theorem endPoint_mem_component (T : TangleB a c) {m : Fin a ⊕ Fin c} {i : Fin a}
    (h : m = Sum.inl i) (b : Bool) : T.endPoint (i, b) ∈ T.component m := by
  subst h
  cases b
  exacts [⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩]

/-- The arcs of a presented tangle are the components that do not close up in the diagram. -/
theorem closed_eq_false_iff_of_presents (hD : D.Presents e L) {x : X} :
    D.closed x = false ↔ ∃ i, e x = Sum.inl i := by
  obtain ⟨T, z, hT, -⟩ := hD.exists_endsMatch
  simp [← Sum.isLeft_iff, hT.closed]

/-- An end point of the upper factor of a product on the middle line and one of the lower factor
there that have as many end points on their left are one point. -/
theorem endPoint_add_eq_of_isProduct {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}
    (h : T₁.IsProduct T₂ T) {d₁ : Fin a₁ × Bool} {d₂ : Fin a₂ × Bool} (h₁ : ¬ T₁.IsTopEnd d₁)
    (h₂ : T₂.IsTopEnd d₂) (hr : endRank T₁ d₁ = endRank T₂ d₂) :
    T₁.endPoint d₁ + (0, 0, T₂.height) = T₂.endPoint d₂ :=
  endPoint_add_eq ((T₁.not_isTopEnd_iff d₁).1 h₁) h₂ (zero_add _) (fun x => by
    rw [exists_endPoint_eq_iff, exists_endPoint_eq_iff, h.exists_arc_zero_iff,
      h.exists_arc_one_iff, or_comm]) hr

/-- Pieces of a diagram above another that link meet. -/
theorem inter_nonempty_of_link (hP : L₁.toTangleB.IsProduct L₂.toTangleB L.toTangleB)
    (hD₁ : D₁.Presents e₁ L₁) (hD₂ : D₂.Presents e₂ L₂) {t t' : Y ⊕ Z} (h : Link D₁ D₂ t t') :
    (stackPiece L₁ L₂ e₁ e₂ t ∩ stackPiece L₁ L₂ e₁ e₂ t').Nonempty := by
  rcases t with y | z <;> rcases t' with y' | z'
  · exact h.elim
  · obtain ⟨hy, hz, k, hk, hk'⟩ := h
    obtain ⟨i, hi⟩ := (closed_eq_false_iff_of_presents hD₁).1 hy
    obtain ⟨j, hj⟩ := (closed_eq_false_iff_of_presents hD₂).1 hz
    obtain ⟨h1, h2⟩ := hD₁.exitPlace_eq hi
    obtain ⟨h3, h4⟩ := hD₂.entryPlace_eq hj
    rw [hk] at h1 h2
    rw [hk'] at h3 h4
    exact ⟨_, ⟨_, endPoint_mem_component _ hi _, endPoint_add_eq_of_isProduct hP (by simpa using h1)
      (h3.1 rfl) (h2.symm.trans h4)⟩, endPoint_mem_component _ hj _⟩
  · obtain ⟨hy, hz, k, hk, hk'⟩ := h
    obtain ⟨i, hi⟩ := (closed_eq_false_iff_of_presents hD₁).1 hy
    obtain ⟨j, hj⟩ := (closed_eq_false_iff_of_presents hD₂).1 hz
    obtain ⟨h1, h2⟩ := hD₁.entryPlace_eq hi
    obtain ⟨h3, h4⟩ := hD₂.exitPlace_eq hj
    rw [hk'] at h1 h2
    rw [hk] at h3 h4
    exact ⟨_, endPoint_mem_component _ hj _, _, endPoint_mem_component _ hi _,
      endPoint_add_eq_of_isProduct hP (by simpa using h1) (h3.1 rfl) (h2.symm.trans h4)⟩
  · exact h.elim

/-- **Consecutive pieces of a component meet.** -/
theorem isChain_inter_nonempty_of_isLinkedStack
    (hP : L₁.toTangleB.IsProduct L₂.toTangleB L.toTangleB) (hD₁ : D₁.Presents e₁ L₁)
    (hD₂ : D₂.Presents e₂ L₂) (h : D.IsLinkedStack D₁ D₂ p) (x : X) :
    (p x).IsChain fun t t' =>
      (stackPiece L₁ L₂ e₁ e₂ t ∩ stackPiece L₁ L₂ e₁ e₂ t').Nonempty :=
  (h.linkage.chain x).imp fun _ _ => inter_nonempty_of_link hP hD₁ hD₂

/-- An arc begins in its first piece. -/
theorem endPoint_mem_stackPiece (hP : L₁.toTangleB.IsProduct L₂.toTangleB L.toTangleB)
    (hD₁ : D₁.Presents e₁ L₁) (hD₂ : D₂.Presents e₂ L₂) (hD : D.Presents e L)
    (h : D.IsLinkedStack D₁ D₂ p) {x : X} {i : Fin a} (hi : e x = Sum.inl i) :
    L.toTangleB.endPoint (i, false) ∈
      stackPiece L₁ L₂ e₁ e₂ ((p x).head (h.linkage.ne_nil x)) := by
  have hx : D.closed x = false := (closed_eq_false_iff_of_presents hD).2 ⟨i, hi⟩
  obtain ⟨hs, -⟩ := h.linkage.arc x hx
  have he := h.entry x hx
  generalize (p x).head (h.linkage.ne_nil x) = t at hs he ⊢
  obtain ⟨h1, h2⟩ := hD.entryPlace_eq hi
  rcases t with y | z
  · obtain ⟨hy, hy'⟩ := hs
    obtain ⟨j, hj⟩ := (closed_eq_false_iff_of_presents hD₁).1 hy
    obtain ⟨h3, h4⟩ := hD₁.entryPlace_eq hj
    have he' : D.entryPlace x = D₁.entryPlace y := he
    rw [he'] at h1 h2
    refine ⟨_, endPoint_mem_component _ hj _, endPoint_add_eq (h3.1 hy') (h1.1 hy')
      hP.height_eq.symm (fun x => ?_) (h4.symm.trans h2)⟩
    rw [exists_endPoint_eq_iff, exists_endPoint_eq_iff, hP.exists_arc_top_iff x (Or.inl rfl),
      hP.exists_arc_top_iff x (Or.inr rfl)]
  · obtain ⟨hz, hz'⟩ := hs
    obtain ⟨j, hj⟩ := (closed_eq_false_iff_of_presents hD₂).1 hz
    obtain ⟨h3, h4⟩ := hD₂.entryPlace_eq hj
    have he' : D.entryPlace x = D₂.entryPlace z := he
    rw [he', hz'] at h1
    rw [hz'] at h3
    rw [he'] at h2
    have := endPoint_add_eq (s := 0) ((TangleB.not_isTopEnd_iff _ _).1 (by simpa using h3))
      ((TangleB.not_isTopEnd_iff _ _).1 (by simpa using h1)) (add_zero 0) (fun x => by
        rw [exists_endPoint_eq_iff, exists_endPoint_eq_iff, hP.exists_arc_bot_iff x (Or.inl rfl),
          hP.exists_arc_bot_iff x (Or.inr rfl)]) (h4.symm.trans h2)
    rw [← this, Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero]
    exact endPoint_mem_component _ hj _

/-- **The pieces of a component make it up**: a component consists of the components of the upper
and of the lower framed tangle in its list. -/
theorem exists_component_eq_of_isLinkedStack
    (hP : L₁.toTangleB.IsProduct L₂.toTangleB L.toTangleB) (hD₁ : D₁.Presents e₁ L₁)
    (hD₂ : D₂.Presents e₂ L₂) (hD : D.Presents e L) (h : D.IsLinkedStack D₁ D₂ p) :
    ∃ κ : X ≃ Fin a ⊕ Fin c, (∀ x, D.closed x = false → κ x = e x) ∧
      ∀ x, L.toTangleB.component (κ x) = ⋃ t ∈ p x, stackPiece L₁ L₂ e₁ e₂ t := by
  have hcov : ⋃ t, stackPiece L₁ L₂ e₁ e₂ t = L.toTangleB.carrier := by
    rw [hP.carrier_eq, iUnion_sum, union_comm, carrier_eq_iUnion_component,
      carrier_eq_iUnion_component, image_iUnion]
    congr 1
    · exact e₂.surjective.iUnion_comp L₂.toTangleB.component
    · exact e₁.surjective.iUnion_comp fun m =>
        (· + (0, 0, L₂.height)) '' L₁.toTangleB.component m
  have hne : ∀ t, (stackPiece L₁ L₂ e₁ e₂ t).Nonempty := by
    rintro (y | z)
    exacts [(L₁.toTangleB.component_nonempty _).image _, L₂.toTangleB.component_nonempty _]
  have hpre : ∀ t, IsPreconnected (stackPiece L₁ L₂ e₁ e₂ t) := by
    rintro (y | z)
    exacts [(L₁.toTangleB.isPreconnected_component _).image _ (by fun_prop),
      L₂.toTangleB.isPreconnected_component _]
  -- the component of each piece
  have hsub : ∀ t, ∃ m, stackPiece L₁ L₂ e₁ e₂ t ⊆ L.toTangleB.component m := fun t => by
    have ht : stackPiece L₁ L₂ e₁ e₂ t ⊆ ⋃ m, L.toTangleB.component m := by
      rw [← carrier_eq_iUnion_component, ← hcov]
      exact subset_iUnion _ t
    obtain ⟨q, hq⟩ := hne t
    obtain ⟨m, hm⟩ := mem_iUnion.1 (ht hq)
    exact ⟨m, subset_of_isPreconnected_of_subset_iUnion L.toTangleB.isClosed_component
      (fun _ _ => L.toTangleB.eq_of_component_inter_nonempty) (hpre t) ht ⟨q, hq, hm⟩⟩
  choose m hm using hsub
  have hmm : ∀ {t k q}, q ∈ stackPiece L₁ L₂ e₁ e₂ t → q ∈ L.toTangleB.component k → m t = k :=
    fun hq hk => L.toTangleB.eq_of_component_inter_nonempty ⟨_, hm _ hq, hk⟩
  set κ : X → Fin a ⊕ Fin c := fun x => m ((p x).head (h.linkage.ne_nil x)) with hκ
  have hκm : ∀ x, ∀ t ∈ p x, m t = κ x := fun x t ht => by
    have hc : (p x).Pairwise fun t t' => m t = m t' := by
      have : IsTrans (Y ⊕ Z) fun t t' => m t = m t' := ⟨fun _ _ _ => Eq.trans⟩
      exact List.isChain_iff_pairwise.1 ((isChain_inter_nonempty_of_isLinkedStack hP hD₁ hD₂ h
        x).imp fun t t' ⟨q, hq, hq'⟩ => hmm hq (hm t' hq'))
    obtain ⟨t₀, l, hl⟩ := List.exists_cons_of_ne_nil (h.linkage.ne_nil x)
    simp only [hκ, hl, List.head_cons]
    rw [hl] at hc ht
    rcases List.mem_cons.1 ht with rfl | ht
    exacts [rfl, ((List.pairwise_cons.1 hc).1 t ht).symm]
  have hκs : Function.Surjective κ := fun k => by
    obtain ⟨q, hq⟩ := L.toTangleB.component_nonempty k
    obtain ⟨t, ht⟩ := mem_iUnion.1 (hcov.symm ▸ carrier_eq_iUnion_component L.toTangleB ▸
      mem_iUnion.2 ⟨k, hq⟩ : q ∈ ⋃ t, stackPiece L₁ L₂ e₁ e₂ t)
    obtain ⟨x, hx⟩ := h.joining.toIsCutting.cover t
    exact ⟨x, (hκm x t hx).symm.trans (hmm ht hq)⟩
  have : Finite X := Finite.of_equiv _ e.symm
  have hκi := hκs.injective_of_finite e
  refine ⟨Equiv.ofBijective κ ⟨hκi, hκs⟩, fun x hx => ?_, fun x => Subset.antisymm (fun q hq => ?_)
    (iUnion₂_subset fun t ht => ?_)⟩
  · obtain ⟨i, hi⟩ := (closed_eq_false_iff_of_presents hD).1 hx
    exact hmm (endPoint_mem_stackPiece hP hD₁ hD₂ hD h hi) (endPoint_mem_component _ hi _)
  · obtain ⟨t, ht⟩ := mem_iUnion.1 (hcov.symm ▸ carrier_eq_iUnion_component L.toTangleB ▸
      mem_iUnion.2 ⟨_, hq⟩ : q ∈ ⋃ t, stackPiece L₁ L₂ e₁ e₂ t)
    obtain ⟨x', hx'⟩ := h.joining.toIsCutting.cover t
    obtain rfl : x' = x := hκi ((hκm x' t hx').symm.trans (hmm ht hq))
    exact mem_iUnion₂.2 ⟨t, hx', ht⟩
  · exact (hm t).trans (congrArg L.toTangleB.component (hκm x t ht)).subset

end Supplements

end
