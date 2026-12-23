/-
A fixed stable map with standard discs is a closed stable map with discs joined to it.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DiscParts
import Canon.Lemmas.GromovWitten.FixedMaps.JoinIso
import Canon.Lemmas.RiemannSurface.FibreCount

/-!
# Fixed maps with standard discs

The components with boundary of a fixed map are the discs `t ↦ (t^(Q μ_j), t^(P μ_j), 0)`, with
nodes and marked points at their centres only.  If there are components without boundary, then the
map is a closed stable map with these discs joined to it.

## Main definitions

* `GromovWitten.FixedMaps.BorderedMap.IsDiscPart`: the components with boundary are standard discs.

## Main results

* `GromovWitten.FixedMaps.BorderedMap.exists_isDiscPart`
* `GromovWitten.FixedMaps.BorderedMap.IsDiscPart.exists_join`
-/

open BorderedRiemannSurface Canon.Models CayleyDisc Filter FloerTheory.BorderedNice Set
open SkeinsOnBranes StableMappingClass.Moduli Topology
open scoped ContDiff Manifold

attribute [local instance] RiemannSphereOnePoint.sphereChartedSpace
  RiemannSphereOnePoint.sphere_isManifold RiemannSphereOnePoint.sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q : ℕ} {g n d h : ℕ} {μ : Fin h → ℕ} {ε : ℝ}

/-- The components with boundary are the discs `t ↦ (t^(Q μ_j), t^(P μ_j), 0)`, and the nodes and
marked points on them are at their centres. -/
structure BorderedMap.IsDiscPart (u : BorderedMap P Q ε g n d μ)
    (E : DiscFamily (Fin h) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.curve.bordered) : Prop where
  isBiholomorphism : IsBiholomorphism E
  image_loop : ∀ j, E '' range (discLoop j) = range (u.curve.loop j)
  coord : ∀ p, u.coord (.inr (E p)) = discCoord P Q μ p
  base : ∀ p, u.base (.inr (E p)) = ((0 : ℂ) : OnePoint ℂ)
  exists_centre : ∀ p, .inr (E p) ∈ u.curve.specialSet → ∃ j, p = discCentre j

/-- **The discs of a fixed map.**  If the windings are positive, the components with boundary of a
fixed map are standard discs. -/
theorem BorderedMap.exists_isDiscPart (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
    (hμ : ∀ j, 0 < μ j) {u : BorderedMap P Q ε g n d μ}
    (hu : u.toModuli ∈ BorderedMap.fixedLocus P Q ε g n d μ) : ∃ E, u.IsDiscPart E := by
  obtain ⟨e, he, h1, h2⟩ := BorderedMap.exists_discFamily hP hQ hPQ hμ hu
  have h3 (p) : u.coord (.inr (e.symm p)) = discCoord P Q μ p := by
    rw [h2, e.apply_symm_apply]
  refine ⟨e.symm, he.symm, fun j => ?_, h3, fun p => BorderedMap.base_eq_zero hP hQ hμ hu _,
    fun p hp => ⟨p.1, BorderedMap.eq_discCentre hP hQ hμ hu hp (h3 p)⟩⟩
  rw [← h1, ← image_comp]
  exact (image_congr fun p _ => e.symm_apply_apply p).trans (image_id _)

variable {u : BorderedMap P Q ε g n d μ}
    {E : DiscFamily (Fin h) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.curve.bordered}

/-- The branch at an end of a node. -/
def BorderedCurve.branch (C : BorderedCurve h n) (p : Fin C.nodes × Bool) : C.carrier :=
  if p.2 then (C.node p.1).2 else (C.node p.1).1

theorem BorderedCurve.injective_branch (C : BorderedCurve h n) : Function.Injective C.branch :=
  C.injective_special.comp Sum.inl_injective

theorem BorderedCurve.branch_mem (C : BorderedCurve h n) (p) : C.branch p ∈ C.specialSet :=
  ⟨.inl p, rfl⟩

theorem BorderedCurve.mark_mem (C : BorderedCurve h n) (i) : C.mark i ∈ C.specialSet :=
  ⟨.inr i, rfl⟩

/-- Each disc is joined to the closed part if there is one. -/
theorem BorderedMap.IsDiscPart.exists_node (hE : u.IsDiscPart E) (x₀ : u.curve.closed) (j : Fin h) :
    ∃ k b x, u.curve.branch (k, b) = .inr (E (discCentre j)) ∧ u.curve.branch (k, !b) = .inl x := by
  classical
  by_contra! hj
  have := u.connected
  let A (i : Fin h) : Prop := ∃ k b x,
    u.curve.branch (k, b) = .inr (E (discCentre i)) ∧ u.curve.branch (k, !b) = .inl x
  let ψ : u.curve.carrier → Bool := Sum.elim (fun _ => true) fun p => decide (A (E.symm p).1)
  have hA : Continuous fun p : DiscFamily (Fin h) => decide (A p.1) :=
    DiscFamily.continuous_iff.2 fun i =>
      (continuous_const : Continuous fun _ : Surface => decide (A i))
  have hψ : Continuous ψ := continuous_const.sumElim (hA.comp E.symm.continuous)
  have h1 {k b q} (hq : u.curve.branch (k, b) = .inr q) :
      ψ (.inr q) = true ↔ ∃ x, u.curve.branch (k, !b) = .inl x := by
    have h2 : Sum.inr (E (E.symm q)) ∈ u.curve.specialSet := by
      rw [E.apply_symm_apply, ← hq]
      exact u.curve.branch_mem _
    obtain ⟨i, hi⟩ := hE.exists_centre _ h2
    have h3 : u.curve.branch (k, b) = .inr (E (discCentre i)) := by
      rw [hq, ← hi, E.apply_symm_apply]
    show decide (A (E.symm q).1) = true ↔ _
    rw [hi, decide_eq_true_iff]
    refine ⟨fun ⟨l, c, x, h4, h5⟩ => ⟨x, ?_⟩, fun ⟨x, h4⟩ => ⟨k, b, x, h3, h4⟩⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (u.curve.injective_branch (h4.trans h3.symm))
    exact h5
  have h2 (k) : ψ (u.curve.node k).1 = ψ (u.curve.node k).2 := by
    have h3 : u.curve.branch (k, false) = (u.curve.node k).1 := rfl
    have h4 : u.curve.branch (k, true) = (u.curve.node k).2 := rfl
    rcases h5 : (u.curve.node k).1 with x | q <;> rcases h6 : (u.curve.node k).2 with y | r
    · rfl
    · exact ((h1 (h4.trans h6)).2 ⟨x, h3.trans h5⟩).symm
    · exact (h1 (h3.trans h5)).2 ⟨y, h4.trans h6⟩
    · rw [Bool.eq_iff_iff, h1 (h3.trans h5), h1 (h4.trans h6)]
      exact ⟨fun ⟨x, hx⟩ => (Sum.inl_ne_inr (hx.symm.trans (h4.trans h6))).elim,
        fun ⟨x, hx⟩ => (Sum.inl_ne_inr (hx.symm.trans (h3.trans h5))).elim⟩
  have h3 : Continuous (Quot.lift ψ (by
      rintro x y ⟨k, hk⟩
      simpa [hk] using h2 k) : u.curve.Glued → Bool) := continuous_quot_lift _ hψ
  have h4 : ψ (.inr (E (discCentre j))) = true :=
    PreconnectedSpace.constant inferInstance h3 (x := Quot.mk _ (.inr (E (discCentre j))))
      (y := Quot.mk _ (.inl x₀))
  have h5 : A (E.symm (E (discCentre j))).1 := of_decide_eq_true h4
  rw [E.symm_apply_apply] at h5
  obtain ⟨k, b, x, h6, h7⟩ := h5
  exact hj k b x h6 h7

/-- The closed part of a map with standard discs, as a curve with marked points. -/
theorem BorderedMap.IsDiscPart.exists_curve (hE : u.IsDiscPart E) (x₀ : u.curve.closed) :
    ∃ (N : ℕ) (node : Fin N → u.curve.closed × u.curve.closed)
      (mark : Fin (h + n) → u.curve.closed)
      (s : (Fin N × Bool) ⊕ Fin (h + n) → (Fin u.curve.nodes × Bool) ⊕ Fin n),
      N + h = u.curve.nodes ∧ Function.Injective s ∧
      (∀ p, Sum.elim u.curve.branch u.curve.mark (s p) = .inl (Sum.elim (fun p : Fin N × Bool =>
        if p.2 then (node p.1).2 else (node p.1).1) mark p)) ∧
      (∀ x, .inl x ∈ u.curve.specialSet → x ∈ range (Sum.elim (fun p : Fin N × Bool =>
        if p.2 then (node p.1).2 else (node p.1).1) mark)) ∧
      (∀ i, u.curve.mark i = .inl (mark (i.natAdd h))) ∧
      u.curve.nodePairs = Sym2.map Sum.inl '' range (fun k => s((node k).1, (node k).2)) ∪
        range fun j : Fin h => s(Sum.inl (mark (j.castAdd n)), Sum.inr (E (discCentre j))) := by
  classical
  choose k b x hk hx using hE.exists_node x₀
  have hspecial {q} (hq : .inr q ∈ u.curve.specialSet) : ∃ j, q = E (discCentre j) := by
    obtain ⟨j, hj⟩ := hE.exists_centre (E.symm q) (by rwa [E.apply_symm_apply])
    exact ⟨j, by rw [← hj, E.apply_symm_apply]⟩
  have hkinj : Function.Injective k := fun i j hij => by
    have h1 : b i = b j := by
      by_contra h2
      have h3 := hx j
      rw [← hij, ← Bool.eq_not.2 h2, hk] at h3
      exact Sum.inr_ne_inl h3
    have h2 := hk i
    rw [hij, h1, hk] at h2
    exact (DiscFamily.mk_eq_mk.1 (E.injective (Sum.inr_injective h2))).1.symm
  let e := (Fintype.equivFin {l // l ∉ range k}).symm
  have he (i c) : ∃ y, u.curve.branch ((e i).1, c) = .inl y := by
    rcases h1 : u.curve.branch ((e i).1, c) with y | q
    · exact ⟨y, rfl⟩
    · obtain ⟨j, rfl⟩ := hspecial (h1 ▸ u.curve.branch_mem _)
      exact ((e i).2 ⟨j, congrArg Prod.fst (u.curve.injective_branch ((hk j).trans h1.symm))⟩).elim
  choose y hy using he
  have hmark (i) : ∃ z, u.curve.mark i = .inl z := by
    rcases h1 : u.curve.mark i with z | q
    · exact ⟨z, rfl⟩
    · obtain ⟨j, rfl⟩ := hspecial (h1 ▸ u.curve.mark_mem i)
      exact (Sum.inl_ne_inr (u.curve.injective_special
        (a₁ := .inl (k j, b j)) (a₂ := .inr i) ((hk j).trans h1.symm))).elim
  choose z hz using hmark
  have hτ : Function.Bijective (Sum.elim (fun i => (e i).1) k) := by
    refine ⟨(Subtype.val_injective.comp e.injective).sumElim hkinj fun i j hij =>
      (e i).2 ⟨j, hij.symm⟩, fun l => ?_⟩
    by_cases hl : l ∈ range k
    · obtain ⟨j, rfl⟩ := hl
      exact ⟨.inr j, rfl⟩
    · exact ⟨.inl (e.symm ⟨l, hl⟩), by simp⟩
  refine ⟨_, fun i => (y i false, y i true), Fin.addCases x z,
    Sum.elim (fun p => .inl ((e p.1).1, p.2)) (Fin.addCases (fun j => .inl (k j, !b j)) Sum.inr),
    ?_, ?_, ?_, ?_, fun i => by simpa using hz i, ?_⟩
  · simpa using Fintype.card_congr (Equiv.ofBijective _ hτ)
  · refine Function.Injective.sumElim (fun p q hpq => ?_) (fun i j hij => ?_) fun p i hpi => ?_
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl_injective hpq)
      exact Prod.ext (e.injective (Subtype.ext h1)) h2
    · induction i using Fin.addCases <;> induction j using Fin.addCases
      · simp only [Fin.addCases_left, Sum.inl.injEq, Prod.mk.injEq] at hij
        rw [hkinj hij.1]
      · simp at hij
      · simp at hij
      · simpa using hij
    · induction i using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Sum.inl.injEq, Prod.mk.injEq] at hpi
        exact (e p.1).2 ⟨j, hpi.1.symm⟩
      | right i => simp at hpi
  · rintro (⟨i, _ | _⟩ | i)
    · exact hy i false
    · exact hy i true
    · induction i using Fin.addCases with
      | left j => simpa using hx j
      | right i => simpa using hz i
  · rintro v ⟨⟨l, c⟩ | i, hv⟩
    · obtain ⟨i | j, rfl⟩ := hτ.2 l
      · refine ⟨.inl (i, c), Sum.inl_injective (Eq.trans ?_ ((hy i c).symm.trans hv))⟩
        cases c <;> rfl
      · have hc : c = !b j := Bool.eq_not.2 fun hc => by
          rw [hc] at hv
          exact Sum.inr_ne_inl ((hk j).symm.trans hv)
        rw [hc] at hv
        exact ⟨.inr (j.castAdd n), by simpa using Sum.inl_injective ((hx j).symm.trans hv)⟩
    · exact ⟨.inr (i.natAdd h), by simpa using Sum.inl_injective ((hz i).symm.trans hv)⟩
  · refine (hτ.2.range_comp _).symm.trans ?_
    rw [Sum.comp_elim, Sum.elim_range, ← range_comp]
    refine congrArg₂ (· ∪ ·) (congrArg range (funext fun i => ?_))
      (congrArg range (funext fun j => ?_))
    · exact congrArg₂ (fun a b => s(a, b)) (hy i false) (hy i true)
    · have h1 := hk j
      have h2 := hx j
      beta_reduce
      rw [Fin.addCases_left]
      cases hb : b j <;> rw [hb] at h1 h2
      · exact (congrArg₂ (fun a b => s(a, b)) h1 h2).trans Sym2.eq_swap
      · exact congrArg₂ (fun a b => s(a, b)) h2 h1

/-- The map has the same value on the branches of a node. -/
theorem BorderedMap.base_eq_of_mem {a b : u.curve.carrier} (hab : s(a, b) ∈ u.curve.nodePairs) :
    u.base a = u.base b := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hk
  exacts [(u.node_eq k).2, (u.node_eq k).2.symm]

/-- **A fixed map with standard discs** and a closed part is a closed stable map with discs joined
to it. -/
theorem BorderedMap.IsDiscPart.exists_join (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)
    (hu : u.toModuli ∈ BorderedMap.fixedLocus P Q ε g n d μ) (hE : u.IsDiscPart E)
    (x₀ : u.curve.closed) : ∃ F : StableMap g (h + n) d,
      ∃ hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ),
        (join ε hP hQ hμ F hF).toModuli = u.toModuli := by
  obtain ⟨N, node, mark, s, hN, hs, hbranch, hspecial, hmark, hpairs⟩ := hE.exists_curve x₀
  have hinj : Function.Injective (Sum.elim (fun p : Fin N × Bool =>
      if p.2 then (node p.1).2 else (node p.1).1) mark) := by
    refine Function.Injective.of_comp (f := (Sum.inl : _ → u.curve.carrier)) ?_
    rw [show Sum.inl ∘ _ = Sum.elim u.curve.branch u.curve.mark ∘ s from
      funext fun p => (hbranch p).symm]
    exact u.curve.injective_special.comp hs
  let C : NodalCurve (h + n) :=
    { carrier := u.curve.closed
      nodes := N
      node := node
      mark := mark
      injective_branch := hinj.comp Sum.inl_injective
      injective_mark := hinj.comp Sum.inr_injective
      mark_ne_branch := fun i p hip => Sum.inr_ne_inl (hinj (a₁ := .inr i) (a₂ := .inl p) hip) }
  have h0 (x : u.curve.closed) : u.coord (.inl x) = 0 :=
    BorderedMap.coord_eq_zero hP hQ hu (.inl ⟨x, rfl⟩)
  let F : StableMap g (h + n) d :=
    { curve := C
      toFun := u.base ∘ Sum.inl
      connected := by
        have := u.connected
        let r : u.curve.carrier → C.Glued := Sum.elim (Quot.mk _) fun q =>
          Quot.mk _ (mark ((E.symm q).1.castAdd n))
        have hr : Continuous r := by
          have h1 : Continuous fun p : DiscFamily (Fin h) =>
              (Quot.mk _ (mark (p.1.castAdd n)) : C.Glued) := DiscFamily.continuous_iff.2 fun j =>
            (continuous_const : Continuous fun _ : Surface =>
              (Quot.mk _ (mark (j.castAdd n)) : C.Glued))
          exact continuous_quot_mk.sumElim (h1.comp E.symm.continuous)
        have hr' : ∀ z ∈ u.curve.nodePairs, (Sym2.map r z).IsDiag := by
          rw [hpairs]
          rintro _ (⟨_, ⟨k, rfl⟩, rfl⟩ | ⟨j, rfl⟩)
          · exact Quot.sound ⟨k, rfl⟩
          · show Quot.mk _ (mark (j.castAdd n)) =
              Quot.mk _ (mark ((E.symm (E (discCentre j))).1.castAdd n))
            rw [E.symm_apply_apply]
            rfl
        refine Function.Surjective.connectedSpace (f := (Quot.lift r fun x y ⟨k, hk⟩ => by
          have h1 : r (u.curve.node k).1 = r (u.curve.node k).2 := hr' _ ⟨k, rfl⟩
          rwa [hk] at h1 : u.curve.Glued → C.Glued)) ?_ (continuous_quot_lift _ hr)
        rintro ⟨x⟩
        exact ⟨Quot.mk _ (.inl x), rfl⟩
      genus_eq := by
        have := ChartedSpace.locallyConnectedSpace ℂ u.curve.closed
        obtain ⟨h1, h2⟩ := finsum_genus_sum_discFamily
          ((Homeomorph.refl u.curve.closed).sumCongr E.toHomeomorph)
        have h3 := u.genus_eq
        rw [h1, h2, ← hN] at h3
        have h4 : (∑ᶠ K : ConnectedComponents u.curve.closed,
            Surface.genus {x // ConnectedComponents.mk x = K}) + N + 1 =
              g + Nat.card (ConnectedComponents u.curve.closed) := by
          omega
        exact h4
      mdifferentiable := u.base_closed
      toFun_node := fun k => BorderedMap.base_eq_of_mem
        (hpairs.ge (.inl (mem_image_of_mem _ (mem_range_self k))))
      finite_ncard_ne := by
        obtain ⟨B, hB, hB'⟩ : ∃ B : Set (OnePoint ℂ), B.Finite ∧ ∀ q ∉ B, ∀ x : u.curve.closed,
            (u.base ∘ Sum.inl) x = q → ∃ U ∈ 𝓝 x, InjOn (u.base ∘ Sum.inl) U :=
          ⟨_, RiemannSurfaceFibre.finite_not_simple_value u.base_closed, fun q hq x hx => by
            by_contra! h1
            exact hq ⟨x, hx, h1⟩⟩
        have h2 : ∀ᶠ q in 𝓝[≠] OnePoint.infty, q ∉ B \ {OnePoint.infty} := nhdsWithin_le_nhds
          ((hB.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
        have h3 : ∀ᶠ q in 𝓝[≠] OnePoint.infty, q ≠ ((0 : ℂ) : OnePoint ℂ) :=
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds (OnePoint.infty_ne_coe (0 : ℂ)))
        obtain ⟨q, ⟨hq, hqB⟩, hq0, hq1⟩ :=
          ((u.degree.and h2).and (h3.and eventually_mem_nhdsWithin)).exists
        have h4 : u.base ⁻¹' {q} = Sum.inl '' ((u.base ∘ Sum.inl) ⁻¹' {q}) := by
          ext (x | r)
          · simp
          · have h5 := hE.base (E.symm r)
            rw [E.apply_symm_apply] at h5
            simp [h5, hq0.symm]
        rw [h4, ncard_image_of_injective _ Sum.inl_injective] at hq
        have h5 := RiemannSurfaceFibre.finite_ncard_preimage_ne u.base_closed
          (hB' q fun h5 => hqB ⟨h5, hq1⟩)
        rwa [hq] at h5
      stable := fun x hx => by
        have h1 : Sum.inl '' connectedComponent x =
            connectedComponent (Sum.inl x : u.curve.carrier) :=
          image_connectedComponent_eq .inl isClosed_range_inl x
        have h2 := u.stable (.inl x) (by
          rw [← h1]
          rintro _ ⟨y, hy, rfl⟩
          exact ⟨(h0 y).trans (h0 x).symm, hx y hy⟩)
        have h3 : {j | Sum.inr (u.curve.loop j 0) ∈
            connectedComponent (Sum.inl x : u.curve.carrier)} = ∅ := by
          rw [← h1]
          exact eq_empty_of_forall_notMem fun j ⟨y, _, hy⟩ => Sum.inl_ne_inr hy
        rw [h3, ncard_empty, add_zero] at h2
        refine h2.trans_le (Nat.add_le_add (le_of_eq ?_) ?_)
        · exact congrArg (2 * ·) (genus_eq_of_homeomorph
            ((Topology.IsEmbedding.inl.homeomorphImage _).trans (Homeomorph.setCongr h1))).symm
        · rw [← h1]
          refine (ncard_le_ncard (t := Sum.inl '' (C.specialSet ∩ connectedComponent x)) ?_
            ((C.finite_specialSet.inter_of_left _).image _)).trans
              (ncard_image_of_injective _ Sum.inl_injective).le
          rintro _ ⟨hp, y, hy, rfl⟩
          exact ⟨y, ⟨(Sum.elim_range _ _).le (hspecial y hp), hy⟩, rfl⟩ }
  have hF (j : Fin h) : F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ) :=
    (BorderedMap.base_eq_of_mem (hpairs.ge (.inr ⟨j, rfl⟩))).trans (hE.base _)
  have hσ : Sym2.map (Sum.map id E) '' (joinCurve C).nodePairs = u.curve.nodePairs := by
    refine (congrArg (Sym2.map (Sum.map id E) '' ·) (nodePairs_joinCurve C)).trans
      ((image_union _ _ _).trans (Eq.trans ?_ hpairs.symm))
    exact congrArg₂ (· ∪ ·) ((image_comp _ _ _).symm.trans (congrArg (· '' C.nodePairs)
      (funext fun z => Sym2.map_map ..))) (range_comp _ _).symm
  refine ⟨F, hF, BorderedMap.toModuli_eq_iff.2 ⟨biholRefl u.curve.closed, E, hE.isBiholomorphism,
    hσ, fun i => (hmark i).symm, hE.image_loop, ?_⟩⟩
  rintro (x | p)
  · exact ⟨h0 x, rfl⟩
  · exact ⟨hE.coord p, hE.base p⟩

end GromovWitten.FixedMaps
