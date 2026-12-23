/-
Two collapsing vertices without an edge.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.VertexLoop

/-!
# Two vertices without an edge

The sum over the joinings of two vertices without an edge is one over pairs of monomials with their
fields spread over the places of the external word.  For a unimodular interaction it vanishes when
the word has a conjugate pair at one vertex, summed over its components.

## Main results

* `FurtherTheorems.BVBFVGluing.graphSum_noEdges`: the sum over pairs of monomials.
* `FurtherTheorems.BVBFVGluing.sum_graphSum_noEdges_eq_zero`: **a conjugate pair at one vertex.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {N : ℕ}

/-- Without edges nothing is joined. -/
theorem IsPlaced.eq_none {k : ℕ} {τ : Fin k → V.Monomial} {w : Fin N → ι ⊕ ι}
    {place : Fin N → Fin k}
    {q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) × (Fin N → BulkInsertion V G τ)}
    (hq : IsPlaced w place 0 q) : q.1 = fun _ => none := by
  obtain ⟨Q, x⟩ := q
  obtain ⟨hl, -, hE⟩ := hq
  have key : ∀ a b, Q a = some b → a.field.isLeft → False := fun a b hab ha => by
    have h := edgeMatrix_cutPair hl.1 hab ha (insertionVertex a) (insertionVertex b)
    rw [if_pos ⟨rfl, rfl⟩, show edgeMatrix Q = 0 from hE] at h
    exact absurd h (by simp)
  funext a
  by_contra hne
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
  have h := hl.1 a b hb
  rcases h.2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
  · exact key a b hb (by rw [h1]; rfl)
  · exact key b a h.1 (by rw [h2]; rfl)

/-- The places at a vertex. -/
def placesAt {k : ℕ} (place : Fin N → Fin k) (u : Fin k) : Finset (Fin N) :=
  Finset.univ.filter fun c => place c = u

/-- The sign of two vertices without an edge. -/
def blocksSign (α : Spread V N × Spread V N) : ℤˣ :=
  sortingSign (V.termList α.1.1 0 (fun p => 2 + (α.1.2 p).1) ++
    V.termList α.2.1 1 (fun p => 2 + (α.2.2 p).1))

/-- The sign of a joining without an edge. -/
theorem joiningSign_none {τ : Fin (0 + 2) → V.Monomial} (x : Fin N → BulkInsertion V G τ)
    (r : BulkInsertion V G τ → Fin N) (hr : ∀ c, r (x c) = c) (hx : Surjective x) :
    joiningSign (fun _ => none) x = blocksSign
      ((⟨τ 0, fun p => r (Sum.inl ⟨0, p⟩)⟩, ⟨τ 1, fun p => r (Sum.inl ⟨1, p⟩)⟩) :
        Spread V N × Spread V N) := by
  have hinj : Injective x := fun c c' h => (hr c).symm.trans ((congrArg r h).trans (hr c'))
  have h2 := QuantisationTheory.BVBFV.actionOrder_eq_keyed (G := G) (τ := τ) fun h => 2 + (r h).1
  rw [actionOrder_two] at h2
  rw [joiningSign, QuantisationTheory.BVBFV.actionOrder_eq_keyed, blocksSign]
  refine (sortingSign_congr_key _ _ fun a _ b _ => ?_).trans (congrArg sortingSign h2.symm)
  have hrank : ∀ h : BulkInsertion V G τ, collapsedRank V G τ [] (fun _ => none)
      (extend x (fun c => c.1) 0) h = 2 + (2 * (∑ v, V.arity (τ v) +
          ∑ b : Fin (boundaryCount G ([] : List (G.variables ι).Point)),
            (blockAt G [] b).2.length) + (r h).1) := fun h => by
    obtain ⟨c, rfl⟩ := hx h
    rw [collapsedRank_eq, hr, Option.elim_none, hinj.extend_apply]
    rfl
  rcases a with d | h <;> rcases b with d' | h' <;>
    simp only [Sum.elim_inl, Sum.elim_inr, hrank]
  · have := d.2
    omega
  · have := d'.2
    omega
  · omega

/-- The fields at one vertex of a joining without an edge. -/
theorem isSpread_of_isPlaced {τ : Fin (0 + 2) → V.Monomial} {w : Fin N → ι ⊕ ι}
    {place : Fin N → Fin (0 + 2)} (e : Fin N ≃ BulkInsertion V G τ)
    (hw : ∀ c, (e c).field = w c) (hp : ∀ c, insertionVertex (e c) = place c) (u : Fin (0 + 2)) :
    IsSpread w (placesAt place u) (⟨τ u, fun p => e.symm (Sum.inl ⟨u, p⟩)⟩ : Spread V N) := by
  refine ⟨⟨fun p p' h => ?_, fun d => ?_⟩, fun p => ?_⟩
  · have h := Sum.inl.inj (e.symm.injective h)
    exact eq_of_heq (Sigma.mk.inj h).2
  · refine Finset.mem_filter.trans ⟨?_, ?_⟩
    · rintro ⟨-, rfl⟩
      rw [← hp]
      rcases hd : e d with ⟨u, p⟩ | g
      · exact ⟨p, (Equiv.symm_apply_eq _).2 hd.symm⟩
      · exact g.1.elim0
    · rintro ⟨p, rfl⟩
      refine ⟨Finset.mem_univ _, (hp _).symm.trans ?_⟩
      rw [Equiv.apply_symm_apply]
      rfl
  · rw [← hw, Equiv.apply_symm_apply]
    rfl

open Classical in
/-- The joinings of two monomials without an edge. -/
theorem sum_placed_noEdges (w : Fin N → ι ⊕ ι) (place : Fin N → Fin (0 + 2))
    (τ : Fin (0 + 2) → V.Monomial) (C : ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
      (Fin N → BulkInsertion V G τ) => IsPlaced w place 0 q), signValue (joiningSign q.1 q.2) * C =
    ∑ f : Fin (V.arity (τ 0)) → Fin N, ∑ g : Fin (V.arity (τ 1)) → Fin N,
      if IsSpread w (placesAt place 0) (⟨τ 0, f⟩ : Spread V N) ∧
          IsSpread w (placesAt place 1) (⟨τ 1, g⟩ : Spread V N) then
        signValue (blocksSign ((⟨τ 0, f⟩, ⟨τ 1, g⟩) : Spread V N × Spread V N)) * C else 0 := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  have hbij : ∀ q ∈ Finset.univ.filter (fun q :
      (BulkInsertion V G τ → Option (BulkInsertion V G τ)) × (Fin N → BulkInsertion V G τ) =>
        IsPlaced w place 0 q), Bijective q.2 := fun q hq => by
    have hq := (Finset.mem_filter.1 hq).2
    refine ⟨hq.1.2.1.1, fun h => (hq.1.2.1.2 h).1 ?_⟩
    rw [hq.eq_none]
  refine Finset.sum_bij (fun q hq =>
    (fun p => (Equiv.ofBijective q.2 (hbij q hq)).symm (Sum.inl ⟨0, p⟩),
      fun p => (Equiv.ofBijective q.2 (hbij q hq)).symm (Sum.inl ⟨1, p⟩)))
    (fun q hq => ?_) (fun q hq q' hq' he => ?_) (fun fg hfg => ?_) fun q hq => ?_
  · have hq1 := (Finset.mem_filter.1 hq).2
    have h := isSpread_of_isPlaced (Equiv.ofBijective q.2 (hbij q hq)) hq1.1.2.2 hq1.2.1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h 0, h 1⟩
  · have h0 : q.1 = q'.1 := (Finset.mem_filter.1 hq).2.eq_none.trans
      (Finset.mem_filter.1 hq').2.eq_none.symm
    refine Prod.ext h0 ?_
    have h1 : ∀ h, (Equiv.ofBijective q.2 (hbij q hq)).symm h =
        (Equiv.ofBijective q'.2 (hbij q' hq')).symm h :=
      forall_pairSlot (fun p => congrFun (congrArg Prod.fst he) p)
        fun p => congrFun (congrArg Prod.snd he) p
    have h2 : Equiv.ofBijective q.2 (hbij q hq) = Equiv.ofBijective q'.2 (hbij q' hq') :=
      Equiv.symm_bijective.injective (Equiv.ext h1)
    exact congrArg DFunLike.coe h2
  · obtain ⟨f, g⟩ := fg
    obtain ⟨hf, hg⟩ := (Finset.mem_filter.1 hfg).2
    let r : BulkInsertion V G τ → Fin N := fun h => Sum.elim f g ((slotSplit G τ).symm h)
    have hr0 : ∀ p, r (Sum.inl ⟨0, p⟩) = f p := fun p =>
      congrArg (Sum.elim f g) (slotSplit_symm_zero p)
    have hr1 : ∀ p, r (Sum.inl ⟨1, p⟩) = g p := fun p =>
      congrArg (Sum.elim f g) (slotSplit_symm_one p)
    have hplace : ∀ h, place (r h) = insertionVertex h :=
      forall_pairSlot (fun p => by
        rw [hr0]
        exact (Finset.mem_filter.1 ((hf.1.2 _).2 ⟨p, rfl⟩)).2) fun p => by
        rw [hr1]
        exact (Finset.mem_filter.1 ((hg.1.2 _).2 ⟨p, rfl⟩)).2
    have hr : Bijective r := by
      refine Bijective.comp ⟨hf.1.1.sumElim hg.1.1 fun p p' h => ?_, fun c => ?_⟩
        (slotSplit G τ).symm.bijective
      · have h0 := (Finset.mem_filter.1 ((hf.1.2 _).2 ⟨p, rfl⟩)).2
        have h1 := (Finset.mem_filter.1 ((hg.1.2 _).2 ⟨p', rfl⟩)).2
        exact Fin.zero_ne_one (h0.symm.trans ((congrArg place h).trans h1))
      · have hc : place c = 0 ∨ place c = 1 := by
          generalize place c = u
          fin_cases u <;> simp
        rcases hc with hc | hc
        · obtain ⟨p, hp⟩ := (hf.1.2 c).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
          exact ⟨Sum.inl p, hp⟩
        · obtain ⟨p, hp⟩ := (hg.1.2 c).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
          exact ⟨Sum.inr p, hp⟩
    have hw : ∀ h : BulkInsertion V G τ, h.field = w (r h) :=
      forall_pairSlot (fun p => by rw [hr0]; exact hf.2 p) fun p => by rw [hr1]; exact hg.2 p
    let e := Equiv.ofBijective r hr
    have he : ∀ c, r (e.symm c) = c := fun c => e.apply_symm_apply c
    have hmem : ((fun _ => none, e.symm) : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
        (Fin N → BulkInsertion V G τ)) ∈ Finset.univ.filter fun q => IsPlaced w place 0 q := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(fun h h' hh => by cases hh),
        ⟨e.symm.injective, fun h => iff_of_true rfl (e.symm.surjective h)⟩, fun c => ?_⟩,
        fun c => ?_, ?_⟩
      · rw [hw, he]
      · rw [← hplace, he]
      · funext u u'
        simp [edgeMatrix]
    refine ⟨_, hmem, ?_⟩
    have hsymm : ∀ h, (Equiv.ofBijective _ (hbij _ hmem)).symm h = r h := fun h =>
      (Equiv.symm_apply_eq _).2 (e.symm_apply_apply h).symm
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · exact (hsymm _).trans (hr0 p)
    · exact (hsymm _).trans (hr1 p)
  · have hq0 := (Finset.mem_filter.1 hq).2.eq_none
    obtain ⟨Q, x⟩ := q
    obtain rfl : Q = fun _ => none := hq0
    simp only
    rw [joiningSign_none x (Equiv.ofBijective x (hbij _ hq)).symm (fun c =>
      Equiv.ofBijective_symm_apply_apply _ _ c) (hbij _ hq).2]

/-- The sum over the joinings of a graph with two vertices and no edge. -/
theorem graphSum_noEdges [Fintype ι] [DecidableEq ι] (w : Fin N → ι ⊕ ι)
    (place : Fin N → Fin (0 + 2))
    (F : (Fin (0 + 2) → V.Monomial) → List (Fin (0 + 2) × Fin (0 + 2)) → ℝ) :
    graphSum V G w place 0 F = ∑ α : Spread V N × Spread V N, open Classical in
      if IsSpread w (placesAt place 0) α.1 ∧ IsSpread w (placesAt place 1) α.2 then
        signValue (blocksSign α) * F ![α.1.1, α.2.1] [] else 0 := by
  classical
  have h1 : ∀ τ : Fin (0 + 2) → V.Monomial, ∑ q ∈ Finset.univ.filter (fun q :
      (BulkInsertion V G τ → Option (BulkInsertion V G τ)) × (Fin N → BulkInsertion V G τ) =>
        IsPlaced w place 0 q), ((joiningSign q.1 q.2 : ℤ) : ℝ) * F τ (joinEdges τ q.1) =
      ∑ q ∈ Finset.univ.filter (fun q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
        (Fin N → BulkInsertion V G τ) => IsPlaced w place 0 q),
          signValue (joiningSign q.1 q.2) * F τ [] := fun τ => Finset.sum_congr rfl fun q hq => by
    rw [(Finset.mem_filter.1 hq).2.eq_none]
    have : joinEdges τ (fun _ : BulkInsertion V G τ => none) = [] := by
      rw [joinEdges_eq]
      simp [edgeAt]
    rw [this]
    rfl
  simp only [graphSum, h1, sum_placed_noEdges]
  rw [← (finTwoArrowEquiv V.Monomial).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  rfl

/-- Places without the pair. -/
theorem isSpread_withPair_iff (w : Fin N → ι ⊕ ι) {L : Finset (Fin N)} {c c' : Fin N} (hc : c ∉ L)
    (hc' : c' ∉ L) (i : ι) (a : Spread V N) :
    IsSpread (withPair w c c' i) L a ↔ IsSpread w L a := by
  refine and_congr_right fun ha => forall_congr' fun p => ?_
  have hp : a.2 p ∈ L := (ha.2 _).2 ⟨p, rfl⟩
  have h1 : a.2 p ≠ c := fun h => hc (h ▸ hp)
  have h2 : a.2 p ≠ c' := fun h => hc' (h ▸ hp)
  rw [withPair, update_of_ne h2, update_of_ne h1]

variable [Fintype ι] [DecidableEq ι]

/-- A conjugate pair at one of two vertices without an edge. -/
theorem sum_graphSum_noEdges_eq_zero (hV : V.IsUnimodular) (w : Fin N → ι ⊕ ι)
    (place : Fin N → Fin (0 + 2)) {c c' : Fin N} (hne : c ≠ c') (hp : place c = place c') (x : P.M)
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i, graphSum V G (withPair w c c' i) place 0
      (fun τ _ => wedgeValue [V.coeffAt (τ 0) x, V.coeffAt (τ 1) x] v) = 0 := by
  classical
  have hK : Injective fun d : Fin N => 2 + d.1 := fun d e h => Fin.ext (by simpa using h)
  have hmem : ∀ (d : Fin N) u, d ∈ placesAt place u ↔ place d = u := fun d u => by simp [placesAt]
  simp only [graphSum_noEdges, Fintype.sum_prod_type]
  have hu : place c = 0 ∨ place c = 1 := by
    generalize place c = u
    fin_cases u <;> simp
  rcases hu with hu | hu
  · have h1 : ∀ i (a : Spread V N), IsSpread (withPair w c c' i) (placesAt place 1) a ↔
        IsSpread w (placesAt place 1) a := fun i a => isSpread_withPair_iff w
      (by rw [hmem, hu]; exact Fin.zero_ne_one) (by rw [hmem, ← hp, hu]; exact Fin.zero_ne_one) i a
    simp only [h1]
    rw [← Fintype.sum_prod_type' (f := fun i (a : Spread V N) => _), Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : IsSpread w (placesAt place 1) b
    · simp only [hb, and_true]
      rw [← Finset.sum_filter]
      exact (sum_blockSign_eq_zero hV w ((hmem _ _).2 hu) ((hmem _ _).2 (hp ▸ hu)) hne x v hK
        (fun d => by omega) (V.termList b.1 1 fun p => 2 + (b.2 p).1) (V.coeffAt b.1 x)).1
    · simp [hb]
  · have h1 : ∀ i (a : Spread V N), IsSpread (withPair w c c' i) (placesAt place 0) a ↔
        IsSpread w (placesAt place 0) a := fun i a => isSpread_withPair_iff w
      (by rw [hmem, hu]; exact Fin.zero_ne_one.symm)
      (by rw [hmem, ← hp, hu]; exact Fin.zero_ne_one.symm) i a
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : IsSpread w (placesAt place 0) b
    · simp only [hb, true_and]
      rw [← Fintype.sum_prod_type' (f := fun i (a : Spread V N) => _), ← Finset.sum_filter]
      exact (sum_blockSign_eq_zero hV w ((hmem _ _).2 hu) ((hmem _ _).2 (hp ▸ hu)) hne x v hK
        (fun d => by omega) (V.termList b.1 0 fun p => 2 + (b.2 p).1) (V.coeffAt b.1 x)).2
    · simp [hb]

end FurtherTheorems.BVBFVGluing

end
