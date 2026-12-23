/-
Every stable map that the circle fixes is put together along a numbered graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DissectionGraph
import Canon.Lemmas.GromovWitten.FixedMaps.GluingMap
import Canon.Lemmas.GromovWitten.FixedMaps.PiecesGenus
import Canon.Lemmas.Homfly.FangZong.FixedPointSum

/-!
# Fixed maps are put together from stable curves and covers

Every stable map that the circle fixes is put together along a graph from stable curves and covers
`z ↦ z ^ d` of the sphere, and it is so for every numbering of its vertices and covers.

## Main results

* `GromovWitten.FixedMaps.Dissection.exists_isCurve`: the stable curve at a vertex.
* `GromovWitten.FixedMaps.exists_isAssembly_hasNumbering`
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open GromovWitten.TorusKnotBrane
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A vertex without contracted components has genus `0`. -/
theorem StableMap.Numbering.genus_eq_zero {g n d a b e : ℕ} {f : StableMap g n d}
    (ν : f.Numbering a b e) {v : Fin a ⊕ Fin b} [IsEmpty (ν.piece v)] : ν.genus v = 0 := by
  have h : ν.inner v = ∅ := eq_empty_of_forall_notMem fun z _ => by
    induction z using Sym2.ind with
    | h x y => exact isEmptyElim x
  have : IsEmpty (ConnectedComponents (ν.piece v)) := Quot.instIsEmpty
  rw [genus, h, ncard_empty, if_neg (not_nonempty_iff.2 ‹_›), finsum_of_isEmpty, Nat.zero_sub]

namespace Dissection

section

variable {g n d a b e : ℕ} {f : StableMap g n d} {ν : f.Numbering a b e} (D : Dissection ν)
  {v : Fin a ⊕ Fin b}

/-- No node is at a marked point. -/
theorem mark_notMem_nodePairs (y : Fin n) (u : f.curve.carrier) :
    s(f.curve.mark y, u) ∉ f.curve.nodePairs := fun h => by
  obtain ⟨p, hp⟩ := f.curve.mem_branchSet_iff_exists_pair.2 ⟨_, h, Sym2.mem_mk_left _ u⟩
  exact f.curve.mark_ne_branch y p hp.symm

/-- The end of a cover or the marked point `x` is at the point `u` of another component: a node
joins them, or `u` is the marked point. -/
def Meets (x : Fin e × Bool ⊕ Fin n) (u : f.curve.carrier) : Prop :=
  x.elim (fun s => s(D.pole s, u) ∈ f.curve.nodePairs) (f.curve.mark · = u)

variable {D} in
theorem Meets.eq {x y : Fin e × Bool ⊕ Fin n} {u : f.curve.carrier} (h : D.Meets x u)
    (h' : D.Meets y u) : x = y := by
  rcases x with s | x <;> rcases y with t | y
  · exact congrArg _ (D.injective_pole
      (eq_of_mem_nodePairs_of_mem (Sym2.eq_swap ▸ h : s(u, D.pole s) ∈ _) (Sym2.eq_swap ▸ h')))
  · obtain rfl : f.curve.mark y = u := h'
    exact absurd (Sym2.eq_swap ▸ h) (mark_notMem_nodePairs y (D.pole s))
  · obtain rfl : f.curve.mark x = u := h
    exact absurd (Sym2.eq_swap ▸ h') (mark_notMem_nodePairs x (D.pole t))
  · exact congrArg _ (f.curve.injective_mark (h.trans h'.symm))

/-- At a vertex with contracted components the covers and the marked points are at these. -/
theorem exists_meets [hne : Nonempty (ν.piece v)] {x : Fin e × Bool ⊕ Fin n}
    (hx : f.LiesAt (x.elim D.pole f.curve.mark) (ν.vertex v)) :
    ∃ u : ν.piece v, D.Meets x u := by
  obtain ⟨w⟩ := hne
  rcases x with s | y
  · obtain ⟨u, hu, hsu⟩ := D.exists_mem_contracted hx w.2.2 w.2.1
    exact ⟨⟨u, hu, hx.of_mem_nodePairs hsu⟩, hsu⟩
  · refine ⟨⟨f.curve.mark y, by_contra fun hy => ?_, hx⟩, rfl⟩
    obtain ⟨k, hk⟩ := D.exists_pole hy hx.1
    have hs : f.LiesAt (D.pole (k, v.isRight)) (ν.vertex v) := by rwa [hk]
    obtain ⟨u, -, hu⟩ := D.exists_mem_contracted hs w.2.2 w.2.1
    exact mark_notMem_nodePairs y u (hk ▸ hu)

/-- The contracted components at the vertex `v` are the stable curve `C`, by the map `i`.  The
marked points of `C` are where the ends of covers and the marked points are that `L` lists. -/
structure IsCurve (v : Fin a ⊕ Fin b) (L : List (Fin e × Bool ⊕ Fin n)) {G N : ℕ}
    (C : StableNodalCurve G N) (i : C.carrier → f.curve.carrier) : Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i
  isOpenEmbedding : IsOpenEmbedding i
  range_eq : range i = ν.piece v
  map_nodePairs : Sym2.map i '' C.nodePairs = Sym2.map Subtype.val '' ν.inner v
  meets : ∀ (k : Fin N) x, L[(k : ℕ)]? = some x → D.Meets x (i (C.mark k))

/-- **The stable curve at a vertex with contracted components.** -/
theorem exists_isCurve [Nonempty (ν.piece v)] {L : List (Fin e × Bool ⊕ Fin n)} (hL : L.Nodup)
    (hv : ∀ x, x ∈ L ↔ f.LiesAt (x.elim D.pole f.curve.mark) (ν.vertex v)) {G N : ℕ}
    (hG : G = ν.genus v) (hN : N = L.length) :
    ∃ (C : StableNodalCurve G N) (i : C.carrier → f.curve.carrier), D.IsCurve v L C i := by
  subst hG hN
  choose p hp using fun k : Fin L.length => D.exists_meets ((hv _).1 (L.get_mem k))
  have hp' {x : Fin e × Bool ⊕ Fin n} (hx : f.LiesAt (x.elim D.pole f.curve.mark) (ν.vertex v)) :
      ∃ k, D.Meets x (p k) := by
    obtain ⟨k, rfl⟩ := List.get_of_mem ((hv x).2 hx)
    exact ⟨k, hp k⟩
  have hP (k) (z) (hz : z ∈ ν.inner v) (hk : p k ∈ z) : False := by
    obtain ⟨w, rfl⟩ := hk
    have h := hp k
    generalize L.get k = x at h
    rcases x with s | y
    · have := eq_of_mem_nodePairs_of_mem (Sym2.eq_swap ▸ h : s((p k).1, D.pole s) ∈ _) hz
      exact D.cover_notMem_contracted _ _ (this ▸ w.2.1)
    · exact mark_notMem_nodePairs y w.1 ((h : f.curve.mark y = p k) ▸ hz)
  have hS (x : ν.piece v) (hx : x.1 ∈ f.curve.specialSet) :
      x ∈ range p ∨ ∃ z ∈ ν.inner v, x ∈ z := by
    rcases hx with hx | ⟨y, hy⟩
    · obtain ⟨z, hz, w, rfl⟩ := f.curve.mem_branchSet_iff_exists_pair.1 hx
      have hw := x.2.2.of_mem_nodePairs hz
      by_cases hwc : w ∈ f.contracted
      · exact .inr ⟨s(x, ⟨w, hwc, hw⟩), hz, Sym2.mem_mk_left _ _⟩
      · obtain ⟨l, rfl⟩ := D.exists_pole hwc hw.1
        obtain ⟨k, hk⟩ := hp' (x := .inl (l, v.isRight)) hw
        exact .inl ⟨k, Subtype.ext (eq_of_mem_nodePairs_of_mem hk (Sym2.eq_swap ▸ hz))⟩
    · have h := x.2.2
      rw [← hy] at h
      obtain ⟨k, hk⟩ := hp' (x := .inr y) h
      exact .inl ⟨k, Subtype.ext (hk.symm.trans hy)⟩
  obtain ⟨C, E, hE, hm⟩ := D.exists_stableNodalCurve (mark := p)
    (fun k l hkl => List.nodup_iff_injective_get.1 hL ((hp k).eq (hkl ▸ hp l))) hP hS
  have hi : Subtype.val ∘ E.toEquiv.symm ∘ E.toEquiv = (Subtype.val : ν.piece v → _) :=
    funext fun x => congrArg _ (E.toEquiv.symm_apply_apply x)
  refine ⟨C, Subtype.val ∘ E.toEquiv.symm,
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero).comp E.mdifferentiable_invFun,
    (ν.isOpenEmbedding_piece v).comp (Homeomorph.isOpenEmbedding
      { E.toEquiv.symm with
        continuous_toFun := E.mdifferentiable_invFun.continuous
        continuous_invFun := E.mdifferentiable_toFun.continuous }), ?_, ?_, fun k x hx => ?_⟩
  · rw [E.toEquiv.symm.surjective.range_comp, Subtype.range_val]
  · rw [← hE, image_image]
    refine image_congr fun z _ => ?_
    rw [Sym2.map_map, comp_assoc, hi]
  · obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    rw [hm, comp_apply, E.toEquiv.symm_apply_apply]
    exact hp k

/-- At a vertex without contracted components lies an end of a cover, and nothing else but the end
of a cover that a node joins to it or a marked point there. -/
theorem exists_pole_of_isEmpty [IsEmpty (ν.piece v)] : ∃ s, ∀ x : Fin e × Bool ⊕ Fin n,
    f.LiesAt (x.elim D.pole f.curve.mark) (ν.vertex v) → x ≠ .inl s →
      x.elim (fun t => s(D.pole s, D.pole t) ∈ f.curve.nodePairs) (f.curve.mark · = D.pole s) := by
  have hV (x) (hx : f.LiesAt x (ν.vertex v)) : x ∉ f.contracted := fun hc =>
    isEmptyElim (⟨x, hc, hx⟩ : ν.piece v)
  obtain ⟨x, hx⟩ := StableMap.exists_liesAt (ν.vertex v)
  obtain ⟨k, rfl⟩ := D.exists_pole (hV x hx) hx.1
  refine ⟨(k, v.isRight), fun y hy hne => ?_⟩
  have h := (D.liesAt_iff hx fun x hx' => hV x (hx.of_mem_nodePairs hx')).1 hy
  rcases y with t | y
  · exact h.resolve_left fun h => hne (congrArg _ (D.injective_pole h))
  · exact h.resolve_right fun h => mark_notMem_nodePairs y _ (Sym2.eq_swap ▸ h)

/-- A vertex without contracted components has genus `0` and at most two special points. -/
theorem two_mul_genus_add_length_le_two [IsEmpty (ν.piece v)] {L : List (Fin e × Bool ⊕ Fin n)}
    (hL : L.Nodup) (hv : ∀ x ∈ L, f.LiesAt (x.elim D.pole f.curve.mark) (ν.vertex v)) :
    2 * ν.genus v + L.length ≤ 2 := by
  classical
  rw [ν.genus_eq_zero, mul_zero, zero_add]
  obtain ⟨s, hs⟩ := D.exists_pole_of_isEmpty (v := v)
  have hcard := (List.Nodup.map_on (f := fun x => decide (x = .inl s)) (fun x hx y hy hxy => ?_)
    hL).length_le_card
  · rwa [List.length_map, Fintype.card_bool] at hcard
  · rw [decide_eq_decide] at hxy
    by_cases hxs : x = .inl s
    · exact hxs.trans (hxy.1 hxs).symm
    · have h := hs x (hv x hx) hxs
      have h' := hs y (hv y hy) (mt hxy.2 hxs)
      rcases x with t | x <;> rcases y with u | y
      · exact congrArg _ (D.injective_pole (eq_of_mem_nodePairs_of_mem h h'))
      · exact absurd h ((h' : f.curve.mark y = _) ▸ mark_notMem_nodePairs y _)
      · exact absurd h' ((h : f.curve.mark x = _) ▸ mark_notMem_nodePairs x _)
      · exact congrArg _ (f.curve.injective_mark (h.trans h'.symm))

end

variable {g d h n a b e : ℕ} {f : StableMap g (h + n) d} {ν : f.Numbering a b e}
  (D : Dissection ν)

/-- The numbered graph of a fixed map whose first marked points lie over `0`. -/
theorem exists_fixedGraph (hf : f.toModuli ∈ fixedLocus g (h + n) d)
    (hh : ∀ i : Fin h, f.toFun (f.curve.mark (i.castAdd n)) = ((0 : ℂ) : OnePoint ℂ)) :
    ∃ Γ : FixedGraph g d h a b e, Γ.ends = D.ends ∧ (∀ v, (Γ.genus v : ℕ) = ν.genus v) ∧
      (∀ k, (Γ.degree k : ℕ) = D.degree k) ∧
        ∀ i, f.LiesAt (f.curve.mark (i.castAdd n)) (ν.vertex (.inl (Γ.leg i))) := by
  have hle := card_le_of_connected D.ends (D.connected_ends hf)
  have hg := D.genus_eq hf
  have hd := D.sum_degree hf
  refine ⟨{ genus := fun v => ⟨ν.genus v, ?_⟩
            ends := D.ends
            degree := fun k => ⟨D.degree k, ?_⟩
            leg := fun i => ν.1.symm (Quot.mk _ ⟨_, hh i⟩)
            connected := D.connected_ends hf
            degree_pos := D.degree_pos
            degree_sum := hd
            genus_eq := hg }, rfl, fun v => rfl, fun k => rfl,
    fun i => ⟨hh i, (ν.1.apply_symm_apply _).symm⟩⟩
  · have := Finset.single_le_sum (f := ν.genus) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    omega
  · have := Finset.single_le_sum (f := D.degree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega

end Dissection

variable {g d h n a b e : ℕ} {f : StableMap g (h + n) d}

/-- **Every fixed map is put together along a numbered graph**, for every numbering of its vertices
and covers, if the first marked points lie over `0`. -/
theorem exists_isAssembly_hasNumbering (hf : f.toModuli ∈ fixedLocus g (h + n) d)
    (hh : ∀ i : Fin h, f.toFun (f.curve.mark (i.castAdd n)) = ((0 : ℂ) : OnePoint ℂ))
    (ν : f.Numbering a b e) :
    ∃ (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)
      (C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v))
      (i : ∀ v, (C v).carrier → f.curve.carrier) (j : Fin e → OnePoint ℂ → f.curve.carrier),
      IsAssembly Γ m C f i j ∧ HasNumbering ν Γ m C i j := by
  classical
  obtain ⟨D⟩ := nonempty_dissection hf ν
  obtain ⟨Γ, hends, hgenus, hdeg, hleg⟩ := D.exists_fixedGraph hf hh
  have hm (i : Fin n) : ∃ v, f.LiesAt (f.curve.mark (i.natAdd h)) (ν.vertex v) := by
    obtain ⟨s, hs⟩ := Dissection.exists_toFun_eq_endPoint hf (.inl (.inr (mem_range_self _)))
    obtain ⟨v, -, hv⟩ := ν.exists_liesAt_vertex hs
    exact ⟨v, hv⟩
  choose m hm using hm
  have hslot (x) : f.LiesAt (x.elim D.pole f.curve.mark) (ν.vertex (slotVertex Γ m x)) := by
    rcases x with s | y
    · have := D.liesAt_pole s
      rwa [← hends] at this
    · induction y using Fin.addCases with
      | left i =>
        rw [show slotVertex Γ m (.inr (i.castAdd n)) = .inl (Γ.leg i) by simp [slotVertex]]
        exact hleg i
      | right i =>
        rw [show slotVertex Γ m (.inr (i.natAdd h)) = m i by simp [slotVertex]]
        exact hm i
  have hmem {v x} : x ∈ slots Γ m v ↔ f.LiesAt (x.elim D.pole f.curve.mark) (ν.vertex v) := by
    rw [mem_slots]
    refine ⟨?_, fun h => ν.eq_of_liesAt_vertex (hslot x) h⟩
    rintro rfl
    exact hslot x
  have hpoint {v} : IsPoint Γ m v ↔ IsEmpty (ν.piece v) := by
    refine ⟨fun h => not_nonempty_iff.1 fun hv => ?_, fun h => ?_⟩
    · obtain ⟨C, -⟩ := D.exists_isCurve nodup_slots (fun _ => hmem) (hgenus v) rfl
      have := card_components_le C
      rw [IsPoint] at h
      omega
    · rw [IsPoint, hgenus]
      exact D.two_mul_genus_add_length_le_two nodup_slots fun _ => hmem.1
  have hiff {s} (hs : IsPoint Γ m (slotVertex Γ m (.inl s))) {x} :=
    D.liesAt_iff (x := x) (hslot (.inl s)) fun x hx hxc => (hpoint.1 hs).elim
      ⟨x, hxc, (hslot (.inl s)).of_mem_nodePairs hx⟩
  have hC (v) : ∃ (C : StableNodalCurve (Γ.genus v) (numPoints Γ m v))
      (i : C.carrier → f.curve.carrier), ¬ IsPoint Γ m v → D.IsCurve v (slots Γ m v) C i := by
    by_cases hv : IsPoint Γ m v
    · have := hpoint.1 hv
      have hg : (Γ.genus v : ℕ) = 0 := (hgenus v).trans ν.genus_eq_zero
      have hN : numPoints Γ m v = 3 := if_pos hv
      obtain ⟨x, -⟩ := StableMap.exists_liesAt (ν.vertex v)
      rw [hg, hN]
      obtain ⟨B, -⟩ := exists_markedSphere le_rfl (t := fun i : Fin 3 => ((i : ℕ) : ℂ))
        (OnePoint.coe_injective.comp (Nat.cast_injective.comp Fin.val_injective))
      exact ⟨B, fun _ => x, fun h => absurd hv h⟩
    · have := not_isEmpty_iff.1 (mt hpoint.2 hv)
      obtain ⟨C, i, h⟩ := D.exists_isCurve nodup_slots (fun _ => hmem) (hgenus v) (if_neg hv)
      exact ⟨C, i, fun _ => h⟩
  choose C i hC using hC
  refine ⟨Γ, m, C, i, D.cover, ⟨fun v hv => (if_neg hv).symm, fun v hv => ?_, fun k => ?_, ?_,
    fun z => ?_, fun v x y hv hx => ?_, fun y s hys hs => ?_⟩, D.component, fun s => hslot (.inl s),
    fun v hv x => ?_⟩
  · have h := hC v hv
    exact ⟨h.mdifferentiable, h.isOpenEmbedding, fun x => (h.range_eq.subset ⟨x, rfl⟩).2.1⟩
  · rw [hdeg]
    exact D.cover_spec k
  · refine ⟨?_, fun x => ?_⟩
    · rintro (⟨⟨v, hv⟩, x⟩ | ⟨k, z⟩) (⟨⟨w, hw⟩, y⟩ | ⟨l, u⟩) h
      · replace h : i v x = i w y := h
        have hy := ((hC w hw).range_eq.subset ⟨y, rfl⟩).2
        rw [← h] at hy
        obtain rfl := ν.eq_of_liesAt_vertex ((hC v hv).range_eq.subset ⟨x, rfl⟩).2 hy
        rw [(hC v hv).isOpenEmbedding.injective h]
      · replace h : i v x = D.cover l u := h
        have hx := ((hC v hv).range_eq.subset ⟨x, rfl⟩).1
        exact absurd (h ▸ hx) (D.cover_notMem_contracted l u)
      · replace h : D.cover k z = i w y := h
        have hy := ((hC w hw).range_eq.subset ⟨y, rfl⟩).1
        exact absurd (h ▸ hy) (D.cover_notMem_contracted k z)
      · exact congrArg _ (D.injective_cover h)
    · by_cases hx : x ∈ f.contracted
      · obtain ⟨s, hs⟩ := Dissection.exists_toFun_eq_endPoint hf (.inr hx)
        obtain ⟨v, -, hv⟩ := ν.exists_liesAt_vertex hs
        have hv' : ¬ IsPoint Γ m v := fun h => (hpoint.1 h).elim ⟨x, hx, hv⟩
        obtain ⟨y, rfl⟩ := (hC v hv').range_eq.superset ⟨hx, hv⟩
        exact ⟨.inl ⟨⟨v, hv'⟩, y⟩, rfl⟩
      · obtain ⟨k, z, rfl⟩ := D.exists_cover hx
        exact ⟨.inr (k, z), rfl⟩
  · refine ⟨fun hz => ?_, ?_⟩
    · by_cases hc : ∀ x ∈ z, x ∈ f.contracted
      · induction z using Sym2.ind with
        | h x y =>
          have hx := hc x (Sym2.mem_mk_left x y)
          obtain ⟨s, hs⟩ := Dissection.exists_toFun_eq_endPoint hf (.inr hx)
          obtain ⟨v, -, hv⟩ := ν.exists_liesAt_vertex hs
          have hv' : ¬ IsPoint Γ m v := fun h => (hpoint.1 h).elim ⟨x, hx, hv⟩
          exact .inl ⟨v, hv', (hC v hv').map_nodePairs.superset ⟨s(⟨x, hx, hv⟩,
            ⟨y, hc y (Sym2.mem_mk_right x y), hv.of_mem_nodePairs hz⟩), hz, rfl⟩⟩
      · push Not at hc
        obtain ⟨x, ⟨w, rfl⟩, hx⟩ := hc
        obtain ⟨r, hr⟩ := Dissection.exists_toFun_eq_endPoint hf (.inl (.inl
          (f.curve.mem_branchSet_iff_exists_pair.2 ⟨_, hz, Sym2.mem_mk_left x w⟩)))
        obtain ⟨k, rfl⟩ := D.exists_pole hx hr
        have hw := (hslot (.inl (k, r))).of_mem_nodePairs hz
        by_cases hwc : w ∈ f.contracted
        · have hv : ¬ IsPoint Γ m (slotVertex Γ m (.inl (k, r))) := fun h =>
            (hpoint.1 h).elim ⟨w, hwc, hw⟩
          obtain ⟨y, hy, hys⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inl (k, r))
          replace hy : y < numPoints Γ m _ := hy.trans_eq (if_neg hv).symm
          refine .inr (.inl ⟨_, ⟨y, hy⟩, _, hv, hys, ?_⟩)
          rw [eq_of_mem_nodePairs_of_mem hz ((hC _ hv).meets ⟨y, hy⟩ _ hys), Sym2.eq_swap]
          rfl
        · obtain ⟨l, rfl⟩ := D.exists_pole hwc hw.1
          refine .inr (.inr ⟨_, _, fun h => ne_of_mem_nodePairs hz (congrArg D.pole h),
            ν.eq_of_liesAt_vertex hw (hslot (.inl _)), hpoint.2 ⟨fun u => ?_⟩, rfl⟩)
          obtain ⟨y, hy, hy'⟩ := D.exists_mem_contracted (hslot (.inl (k, r))) u.2.2 u.2.1
          exact hwc (eq_of_mem_nodePairs_of_mem hz hy' ▸ hy)
    · rintro (⟨v, hv, hz⟩ | ⟨v, x, s, hv, hx, rfl⟩ | ⟨s, t, hst, hv, hp, rfl⟩)
      · rw [(hC v hv).map_nodePairs] at hz
        obtain ⟨z, hz, rfl⟩ := hz
        exact hz
      · exact Sym2.eq_swap ▸ (hC v hv).meets x _ hx
      · exact ((hiff hp).1 (hv ▸ hslot (.inl t))).resolve_left fun h =>
          hst (D.injective_pole h.symm)
  · exact (hC v hv).meets x _ hx
  · exact ((hiff hs).1 (hys ▸ hslot (.inr y))).resolve_right fun h =>
      Dissection.mark_notMem_nodePairs y _ (Sym2.eq_swap ▸ h)
  · exact ((hC v hv).range_eq.subset ⟨x, rfl⟩).2

end GromovWitten.FixedMaps
