/-
A curve with a map that contracts its components or has two ends on them is put together along a
graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Assembly
import Canon.Lemmas.GromovWitten.CurveGraph.PiecesGenus
import Canon.Lemmas.GromovWitten.FixedMaps.Existence

/-!
# The graph of a map with contracted parts and covers

A stable map that a torus fixes contracts the components of its domain, or they are spheres on which
two points lie over fixed points of the torus.  So its domain is put together along a graph from
stable curves and spheres, and it is so for every numbering of its vertices.

## Main results

* `GromovWitten.NodalMap.IsDissection.exists_isJoined`
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open GromovWitten.FixedMaps
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.NodalMap

variable {n : ℕ} {A : NodalCurve n}

/-- No node is at a marked point. -/
theorem mark_notMem_nodePairs (y : Fin n) (u : A.carrier) : s(A.mark y, u) ∉ A.nodePairs :=
  fun h => by
    obtain ⟨p, hp⟩ := A.mem_branchSet_iff_exists_pair.2 ⟨_, h, Sym2.mem_mk_left _ u⟩
    exact A.mark_ne_branch y p hp.symm

variable {T : Type*} {f : A.carrier → T} {P : Set T} {E : Type*} {j : E → OnePoint ℂ → A.carrier}

variable (j) in
/-- The ends of the covers and the marked points. -/
def slotPoint : E × Bool ⊕ Fin n → A.carrier :=
  Sum.elim (fun s => j s.1 (endPoint s.2)) A.mark

variable (j) in
/-- The end of a cover or the marked point `x` is at the point `u` of another component: a node
joins them, or `u` is the marked point. -/
def Meets (x : E × Bool ⊕ Fin n) (u : A.carrier) : Prop :=
  x.elim (fun s => s(j s.1 (endPoint s.2), u) ∈ A.nodePairs) (A.mark · = u)

namespace IsDissection

variable (hD : IsDissection f P j) {V : Vertex f P}

include hD

theorem slotPoint_mem (x : E × Bool ⊕ Fin n) : f (slotPoint j x) ∈ P := by
  rcases x with s | y
  exacts [hD.end_mem s, hD.mem_of_special _ (.inr ⟨y, rfl⟩)]

theorem eq_of_meets {x y : E × Bool ⊕ Fin n} {u : A.carrier} (h : Meets j x u)
    (h' : Meets j y u) : x = y := by
  rcases x with s | x <;> rcases y with t | y
  · exact congrArg _ (hD.injective_ends (eq_of_mem_nodePairs_of_mem
      (Sym2.eq_swap ▸ h : s(u, j s.1 (endPoint s.2)) ∈ _) (Sym2.eq_swap ▸ h')))
  · obtain rfl : A.mark y = u := h'
    exact absurd (Sym2.eq_swap ▸ h) (mark_notMem_nodePairs y (j s.1 (endPoint s.2)))
  · obtain rfl : A.mark x = u := h
    exact absurd (Sym2.eq_swap ▸ h') (mark_notMem_nodePairs x (j t.1 (endPoint t.2)))
  · exact congrArg _ (A.injective_mark (h.trans h'.symm))

/-- At a vertex with contracted components the covers and the marked points are at these. -/
theorem exists_meets [hne : Nonempty V.piece] {x : E × Bool ⊕ Fin n}
    (hx : LiesAt f P (slotPoint j x) V) : ∃ u : V.piece, Meets j x u := by
  obtain ⟨w⟩ := hne
  rcases x with s | y
  · obtain ⟨u, hu, hsu⟩ := hD.exists_mem_contracted hx w.2.2 w.2.1
    exact ⟨⟨u, hu, hD.liesAt_of_mem_nodePairs hx hsu⟩, hsu⟩
  · refine ⟨⟨A.mark y, by_contra fun hy => ?_, hx⟩, rfl⟩
    obtain ⟨s, hs⟩ := hD.exists_end hy hx.1
    have hs' : LiesAt f P (j s.1 (endPoint s.2)) V := by rwa [hs]
    obtain ⟨u, -, hu⟩ := hD.exists_mem_contracted hs' w.2.2 w.2.1
    exact mark_notMem_nodePairs y u (hs ▸ hu)

end IsDissection

variable (j) in
/-- The contracted components at the vertex `V` are the stable curve `C`, by the map `i`.  The
marked points of `C` are where the ends of covers and the marked points are that `L` lists. -/
structure IsCurve (V : Vertex f P) (L : List (E × Bool ⊕ Fin n)) {G N : ℕ}
    (C : StableNodalCurve G N) (i : C.carrier → A.carrier) : Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i
  isOpenEmbedding : IsOpenEmbedding i
  range_eq : range i = V.piece
  map_nodePairs : Sym2.map i '' C.nodePairs = Sym2.map Subtype.val '' V.inner
  meets : ∀ (k : Fin N) x, L[(k : ℕ)]? = some x → Meets j x (i (C.mark k))

namespace IsDissection

variable (hD : IsDissection f P j) {V : Vertex f P}

include hD

/-- **The stable curve at a vertex with contracted components.** -/
theorem exists_isCurve [Nonempty V.piece]
    (hs : ∀ x ∈ contracted f, 2 < 2 * Surface.genus (connectedComponent x) +
      (A.specialSet ∩ connectedComponent x).ncard) {L : List (E × Bool ⊕ Fin n)} (hL : L.Nodup)
    (hv : ∀ x, x ∈ L ↔ LiesAt f P (slotPoint j x) V) {G N : ℕ} (hG : G = V.genus)
    (hN : N = L.length) :
    ∃ (C : StableNodalCurve G N) (i : C.carrier → A.carrier), IsCurve j V L C i := by
  subst hG hN
  choose p hp using fun k : Fin L.length => hD.exists_meets ((hv _).1 (L.get_mem k))
  have hp' {x : E × Bool ⊕ Fin n} (hx : LiesAt f P (slotPoint j x) V) : ∃ k, Meets j x (p k) := by
    obtain ⟨k, rfl⟩ := List.get_of_mem ((hv x).2 hx)
    exact ⟨k, hp k⟩
  have hP (k) (z) (hz : z ∈ V.inner) (hk : p k ∈ z) : False := by
    obtain ⟨w, rfl⟩ := hk
    have h := hp k
    generalize L.get k = x at h
    rcases x with s | y
    · have := eq_of_mem_nodePairs_of_mem
        (Sym2.eq_swap ▸ h : s((p k).1, j s.1 (endPoint s.2)) ∈ _) hz
      exact hD.cover_notMem_contracted _ _ (this ▸ w.2.1)
    · exact mark_notMem_nodePairs y w.1 ((h : A.mark y = p k) ▸ hz)
  have hS (x : V.piece) (hx : x.1 ∈ A.specialSet) :
      x ∈ range p ∨ ∃ z ∈ V.inner, x ∈ z := by
    rcases hx with hx | ⟨y, hy⟩
    · obtain ⟨z, hz, w, rfl⟩ := A.mem_branchSet_iff_exists_pair.1 hx
      have hw := hD.liesAt_of_mem_nodePairs x.2.2 hz
      by_cases hwc : w ∈ contracted f
      · exact .inr ⟨s(x, ⟨w, hwc, hw⟩), hz, Sym2.mem_mk_left _ _⟩
      · obtain ⟨s, rfl⟩ := hD.exists_end hwc hw.1
        obtain ⟨k, hk⟩ := hp' (x := .inl s) hw
        exact .inl ⟨k, Subtype.ext (eq_of_mem_nodePairs_of_mem hk (Sym2.eq_swap ▸ hz))⟩
    · have h := x.2.2
      rw [← hy] at h
      obtain ⟨k, hk⟩ := hp' (x := .inr y) h
      exact .inl ⟨k, Subtype.ext (hk.symm.trans hy)⟩
  obtain ⟨C, E, hE, hm⟩ := hD.exists_stableNodalCurve hs (mark := p)
    (fun k l hkl => List.nodup_iff_injective_get.1 hL (hD.eq_of_meets (hp k) (hkl ▸ hp l))) hP hS
  have hi : Subtype.val ∘ E.toEquiv.symm ∘ E.toEquiv = (Subtype.val : V.piece → _) :=
    funext fun x => congrArg _ (E.toEquiv.symm_apply_apply x)
  refine ⟨C, Subtype.val ∘ E.toEquiv.symm,
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero).comp E.mdifferentiable_invFun,
    V.isOpenEmbedding_piece.comp (Homeomorph.isOpenEmbedding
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
theorem exists_end_of_isEmpty [IsEmpty V.piece] : ∃ s, ∀ x : E × Bool ⊕ Fin n,
    LiesAt f P (slotPoint j x) V → x ≠ .inl s →
      x.elim (fun t => s(j s.1 (endPoint s.2), j t.1 (endPoint t.2)) ∈ A.nodePairs)
        (A.mark · = j s.1 (endPoint s.2)) := by
  have hV (x) (hx : LiesAt f P x V) : x ∉ contracted f := fun hc =>
    isEmptyElim (⟨x, hc, hx⟩ : V.piece)
  obtain ⟨x, hx⟩ := exists_liesAt V
  obtain ⟨s, rfl⟩ := hD.exists_end (hV x hx) hx.1
  refine ⟨s, fun y hy hne => ?_⟩
  have h := (hD.liesAt_iff hx fun x hx' => hV x (hD.liesAt_of_mem_nodePairs hx hx')).1 hy
  rcases y with t | y
  · exact h.resolve_left fun h => hne (congrArg _ (hD.injective_ends h))
  · exact h.resolve_right fun h => mark_notMem_nodePairs y _ (Sym2.eq_swap ▸ h)

/-- A vertex without contracted components has genus `0` and at most two special points. -/
theorem two_mul_genus_add_length_le_two [IsEmpty V.piece] {L : List (E × Bool ⊕ Fin n)}
    (hL : L.Nodup) (hv : ∀ x ∈ L, LiesAt f P (slotPoint j x) V) :
    2 * V.genus + L.length ≤ 2 := by
  classical
  rw [V.genus_eq_zero, mul_zero, zero_add]
  obtain ⟨s, hs⟩ := hD.exists_end_of_isEmpty (V := V)
  have hcard := (List.Nodup.map_on (f := fun x => decide (x = .inl s)) (fun x hx y hy hxy => ?_)
    hL).length_le_card
  · rwa [List.length_map, Fintype.card_bool] at hcard
  · rw [decide_eq_decide] at hxy
    by_cases hxs : x = .inl s
    · exact hxs.trans (hxy.1 hxs).symm
    · have h := hs x (hv x hx) hxs
      have h' := hs y (hv y hy) (mt hxy.2 hxs)
      rcases x with t | x <;> rcases y with u | y
      · exact congrArg _ (hD.injective_ends (eq_of_mem_nodePairs_of_mem h h'))
      · exact absurd h ((h' : A.mark y = _) ▸ mark_notMem_nodePairs y _)
      · exact absurd h' ((h : A.mark x = _) ▸ mark_notMem_nodePairs x _)
      · exact congrArg _ (A.injective_mark (h.trans h'.symm))

end IsDissection

/-! ### The graph -/

/-- A function of the components of a connected nodal curve is constant if it agrees on the branches
of every node. -/
theorem apply_eq_of_forall_node [ConnectedSpace A.Glued] {S : Type*}
    {c : ConnectedComponents A.carrier → S}
    (hc : ∀ k, c (ConnectedComponents.mk (A.node k).1) = c (ConnectedComponents.mk (A.node k).2))
    (K L : ConnectedComponents A.carrier) : c K = c L := by
  have := ChartedSpace.locallyConnectedSpace ℂ A.carrier
  have hl : IsLocallyConstant (Quot.lift (fun x => c (ConnectedComponents.mk x))
      (by rintro x y ⟨k, hk⟩; simpa [hk] using hc k) : A.Glued → S) := fun s =>
    isQuotientMap_quot_mk.isOpen_preimage.1
      ((isOpen_discrete (c ⁻¹' s)).preimage ConnectedComponents.continuous_coe)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
  exact hl.apply_eq_of_preconnectedSpace (Quot.mk _ x) (Quot.mk _ y)

namespace IsDissection

variable (hD : IsDissection f P j) {V : Type} {ν : V ≃ Vertex f P} {ends : E × Bool → V}

include hD

/-- The vertices at which one component has points are joined. -/
theorem eqvGen_ends (he : ∀ s, LiesAt f P (j s.1 (endPoint s.2)) (ν (ends s))) {x y : A.carrier}
    {v w : V} (hx : LiesAt f P x (ν v)) (hy : LiesAt f P y (ν w)) (h : y ∈ connectedComponent x) :
    Relation.EqvGen (fun a b => ∃ k, ends (k, false) = a ∧ ends (k, true) = b) v w := by
  by_cases hc : x ∈ contracted f
  · rw [ν.injective ((hx.of_mem_connectedComponent h (hc y h)).eq hy)]
    exact .refl _
  · obtain ⟨⟨k, s⟩, rfl⟩ := hD.exists_end hc hx.1
    obtain ⟨z, rfl⟩ : y ∈ range (j k) := hD.range_cover k _ ▸ h
    obtain ⟨t, rfl⟩ := (hD.mem_iff k z).1 hy.1
    rw [ν.injective (hx.eq (he (k, s))), ν.injective (hy.eq (he (k, t)))]
    cases s <;> cases t
    exacts [.refl _, .rel _ _ ⟨k, rfl, rfl⟩, .symm _ _ (.rel _ _ ⟨k, rfl, rfl⟩), .refl _]

/-- **The graph of the vertices and covers is connected.** -/
theorem connected_ends [ConnectedSpace A.Glued]
    (he : ∀ s, LiesAt f P (j s.1 (endPoint s.2)) (ν (ends s))) (v w : V) :
    Relation.EqvGen (fun a b => ∃ k, ends (k, false) = a ∧ ends (k, true) = b) v w := by
  have hv {x : A.carrier} (hx : f x ∈ P) : ∃ v, LiesAt f P x (ν v) :=
    (ν.surjective (Quot.mk _ ⟨x, hx⟩)).imp fun v hv => ⟨hx, hv.symm⟩
  -- the components at a vertex that can be reached from `v`
  let c (K : ConnectedComponents A.carrier) : Prop :=
    ∃ x u, ConnectedComponents.mk x = K ∧ LiesAt f P x (ν u) ∧
      Relation.EqvGen (fun a b => ∃ k, ends (k, false) = a ∧ ends (k, true) = b) v u
  have hc {x y : A.carrier} (h : s(x, y) ∈ A.nodePairs) (hx : x ∈ A.branchSet) :
      c (ConnectedComponents.mk x) → c (ConnectedComponents.mk y) := by
    rintro ⟨z, u, hz, hu, hvu⟩
    obtain ⟨u', hu'⟩ := hv (hD.mem_of_special x (.inl hx))
    exact ⟨y, u', rfl, hD.liesAt_of_mem_nodePairs hu' h,
      hvu.trans _ _ _ (hD.eqvGen_ends he hu hu' (ConnectedComponents.coe_eq_coe'.1 hz.symm))⟩
  obtain ⟨x, hx⟩ := exists_liesAt (ν v)
  obtain ⟨y, hy⟩ := exists_liesAt (ν w)
  obtain ⟨z, u, hz, hu, hvu⟩ : c (ConnectedComponents.mk y) :=
    (apply_eq_of_forall_node (c := c) (fun k => propext
      ⟨hc ⟨k, rfl⟩ ⟨(k, false), rfl⟩, hc ⟨k, Sym2.eq_swap⟩ ⟨(k, true), rfl⟩⟩) _ _).mp
        ⟨x, v, rfl, hx, .refl _⟩
  exact hvu.trans _ _ _ (hD.eqvGen_ends he hu hy (ConnectedComponents.coe_eq_coe'.1 hz.symm))

end IsDissection

variable {E : Type} {j : E → OnePoint ℂ → A.carrier} {L : List (E × Bool ⊕ Fin n)}

/-- The graph of a map with contracted parts and covers. -/
theorem IsDissection.exists_curveGraph [ConnectedSpace A.Glued] (hD : IsDissection f P j)
    {V : Type} (ν : V ≃ Vertex f P) (hL : L.Nodup) (hL' : ∀ x, x ∈ L) :
    ∃ Γ : CurveGraph V E n, Γ.order = L ∧ Γ.IsConnected ∧ (∀ v, Γ.genus v = (ν v).genus) ∧
      ∀ x, LiesAt f P (slotPoint j x) (ν (Γ.slotVertex x)) := by
  choose w hw using fun x : E × Bool ⊕ Fin n =>
    (ν.surjective (Quot.mk _ ⟨slotPoint j x, hD.slotPoint_mem x⟩)).imp fun v hv =>
      (⟨hD.slotPoint_mem x, hv.symm⟩ : LiesAt f P (slotPoint j x) (ν v))
  refine ⟨⟨fun v => (ν v).genus, fun k s => w (.inl (k, s)), fun y => w (.inr y), L, hL, hL'⟩, rfl,
    hD.connected_ends (ends := fun s => w (.inl s)) fun s => hw (.inl s), fun v => rfl, fun x => ?_⟩
  rcases x with s | y
  exacts [hw _, hw _]

/-- **A curve with a map that contracts its components or has two ends on them is put together along
a graph** from stable curves and the covers, for every numbering of its vertices. -/
theorem IsDissection.exists_isJoined [ConnectedSpace A.Glued] (hD : IsDissection f P j)
    (hs : ∀ x ∈ contracted f, 2 < 2 * Surface.genus (connectedComponent x) +
      (A.specialSet ∩ connectedComponent x).ncard) {V : Type} [DecidableEq V]
    (ν : V ≃ Vertex f P) (hL : L.Nodup) (hL' : ∀ x, x ∈ L) :
    ∃ (Γ : CurveGraph V E n) (C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v))
      (i : ∀ v, (C v).carrier → A.carrier), Γ.order = L ∧ Γ.IsConnected ∧ Γ.IsJoined C A i j ∧
        (∀ v, Γ.genus v = (ν v).genus) ∧
        (∀ x, LiesAt f P (slotPoint j x) (ν (Γ.slotVertex x))) ∧
          ∀ v, ¬ Γ.IsPoint v → ∀ x, i v x ∈ (ν v).piece := by
  obtain ⟨Γ, horder, hconn, hgenus, hslot⟩ := hD.exists_curveGraph ν hL hL'
  have hmem {v x} : x ∈ Γ.slots v ↔ LiesAt f P (slotPoint j x) (ν v) := by
    rw [CurveGraph.mem_slots]
    refine ⟨?_, fun h => ν.injective ((hslot x).eq h)⟩
    rintro rfl
    exact hslot x
  have hpoint {v} : Γ.IsPoint v ↔ IsEmpty (ν v).piece := by
    refine ⟨fun h => not_nonempty_iff.1 fun hv => ?_, fun h => ?_⟩
    · obtain ⟨C, -⟩ := hD.exists_isCurve hs CurveGraph.nodup_slots (fun _ => hmem) (hgenus v) rfl
      have := card_components_le C
      rw [CurveGraph.IsPoint] at h
      omega
    · rw [CurveGraph.IsPoint, hgenus]
      exact hD.two_mul_genus_add_length_le_two CurveGraph.nodup_slots fun _ => hmem.1
  have hiff {s} (hs : Γ.IsPoint (Γ.slotVertex (.inl s))) {x} :=
    hD.liesAt_iff (x := x) (hslot (.inl s)) fun x hx hxc => (hpoint.1 hs).elim
      ⟨x, hxc, hD.liesAt_of_mem_nodePairs (hslot (.inl s)) hx⟩
  have hC (v) : ∃ (C : StableNodalCurve (Γ.genus v) (Γ.numPoints v))
      (i : C.carrier → A.carrier), ¬ Γ.IsPoint v → IsCurve j (ν v) (Γ.slots v) C i := by
    by_cases hv : Γ.IsPoint v
    · have := hpoint.1 hv
      have hg : Γ.genus v = 0 := (hgenus v).trans (ν v).genus_eq_zero
      have hN : Γ.numPoints v = 3 := if_pos hv
      obtain ⟨x, -⟩ := exists_liesAt (ν v)
      rw [hg, hN]
      obtain ⟨B, -⟩ := exists_markedSphere le_rfl (t := fun i : Fin 3 => ((i : ℕ) : ℂ))
        (OnePoint.coe_injective.comp (Nat.cast_injective.comp Fin.val_injective))
      exact ⟨B, fun _ => x, fun h => absurd hv h⟩
    · have := not_isEmpty_iff.1 (mt hpoint.2 hv)
      obtain ⟨C, i, h⟩ := hD.exists_isCurve hs CurveGraph.nodup_slots (fun _ => hmem) (hgenus v)
        (if_neg hv)
      exact ⟨C, i, fun _ => h⟩
  choose C i hC using hC
  refine ⟨Γ, C, i, horder, hconn,
    ⟨fun v hv => ⟨(hC v hv).mdifferentiable, (hC v hv).isOpenEmbedding⟩,
      fun k => ⟨hD.mdifferentiable k, hD.isOpenEmbedding k⟩, ?_, fun z => ?_,
      fun v x y hv hx => ?_, fun y s hys hs => ?_⟩,
    hgenus, hslot, fun v hv x => (hC v hv).range_eq.subset ⟨x, rfl⟩⟩
  · refine ⟨?_, fun x => ?_⟩
    · rintro (⟨⟨v, hv⟩, x⟩ | ⟨k, z⟩) (⟨⟨w, hw⟩, y⟩ | ⟨l, u⟩) h
      · replace h : i v x = i w y := h
        have hy := ((hC w hw).range_eq.subset ⟨y, rfl⟩).2
        rw [← h] at hy
        obtain rfl := ν.injective (((hC v hv).range_eq.subset ⟨x, rfl⟩).2.eq hy)
        rw [(hC v hv).isOpenEmbedding.injective h]
      · replace h : i v x = j l u := h
        have hx := ((hC v hv).range_eq.subset ⟨x, rfl⟩).1
        exact absurd (h ▸ hx) (hD.cover_notMem_contracted l u)
      · replace h : j k z = i w y := h
        have hy := ((hC w hw).range_eq.subset ⟨y, rfl⟩).1
        exact absurd (h ▸ hy) (hD.cover_notMem_contracted k z)
      · exact congrArg _ (hD.injective h)
    · by_cases hx : x ∈ contracted f
      · obtain ⟨v, hv⟩ := ν.surjective (Quot.mk _ ⟨x, hD.mem_of_contracted x hx⟩)
        replace hv : LiesAt f P x (ν v) := ⟨hD.mem_of_contracted x hx, hv.symm⟩
        have hv' : ¬ Γ.IsPoint v := fun h => (hpoint.1 h).elim ⟨x, hx, hv⟩
        obtain ⟨y, rfl⟩ := (hC v hv').range_eq.superset ⟨hx, hv⟩
        exact ⟨.inl ⟨⟨v, hv'⟩, y⟩, rfl⟩
      · obtain ⟨k, z, rfl⟩ := hD.exists_cover x hx
        exact ⟨.inr (k, z), rfl⟩
  · refine ⟨fun hz => ?_, ?_⟩
    · by_cases hc : ∀ x ∈ z, x ∈ contracted f
      · induction z using Sym2.ind with
        | h x y =>
          have hx := hc x (Sym2.mem_mk_left x y)
          obtain ⟨v, hv⟩ := ν.surjective (Quot.mk _ ⟨x, hD.mem_of_contracted x hx⟩)
          replace hv : LiesAt f P x (ν v) := ⟨hD.mem_of_contracted x hx, hv.symm⟩
          have hv' : ¬ Γ.IsPoint v := fun h => (hpoint.1 h).elim ⟨x, hx, hv⟩
          exact .inl ⟨v, hv', (hC v hv').map_nodePairs.superset ⟨s(⟨x, hx, hv⟩,
            ⟨y, hc y (Sym2.mem_mk_right x y), hD.liesAt_of_mem_nodePairs hv hz⟩), hz, rfl⟩⟩
      · push Not at hc
        obtain ⟨x, ⟨w, rfl⟩, hx⟩ := hc
        obtain ⟨s, rfl⟩ := hD.exists_end hx (hD.mem_of_special _ (.inl
          (A.mem_branchSet_iff_exists_pair.2 ⟨_, hz, Sym2.mem_mk_left x w⟩)))
        have hw := hD.liesAt_of_mem_nodePairs (hslot (.inl s)) hz
        by_cases hwc : w ∈ contracted f
        · have hv : ¬ Γ.IsPoint (Γ.slotVertex (.inl s)) := fun h =>
            (hpoint.1 h).elim ⟨w, hwc, hw⟩
          obtain ⟨y, hy, hys⟩ := CurveGraph.exists_getElem?_slots (Γ := Γ) (.inl s)
          replace hy : y < Γ.numPoints _ :=
            hy.trans_eq (CurveGraph.numPoints_of_not_isPoint hv).symm
          refine .inr (.inl ⟨_, ⟨y, hy⟩, _, hv, hys, ?_⟩)
          rw [eq_of_mem_nodePairs_of_mem hz ((hC _ hv).meets ⟨y, hy⟩ _ hys), Sym2.eq_swap]
        · obtain ⟨t, rfl⟩ := hD.exists_end hwc hw.1
          refine .inr (.inr ⟨s, t, fun h => ne_of_mem_nodePairs hz (by rw [h]),
            ν.injective (hw.eq (hslot (.inl _))), hpoint.2 ⟨fun u => ?_⟩, rfl⟩)
          obtain ⟨y, hy, hy'⟩ := hD.exists_mem_contracted (hslot (.inl s)) u.2.2 u.2.1
          exact hwc (eq_of_mem_nodePairs_of_mem hz hy' ▸ hy)
    · rintro (⟨v, hv, hz⟩ | ⟨v, x, s, hv, hx, rfl⟩ | ⟨s, t, hst, hv, hp, rfl⟩)
      · rw [(hC v hv).map_nodePairs] at hz
        obtain ⟨z, hz, rfl⟩ := hz
        exact hz
      · exact Sym2.eq_swap ▸ (hC v hv).meets x _ hx
      · exact ((hiff hp).1 (hv ▸ hslot (.inl t))).resolve_left fun h =>
          hst (hD.injective_ends h.symm)
  · exact (hC v hv).meets x _ hx
  · exact ((hiff hs).1 (hys ▸ hslot (.inr y))).resolve_right fun h =>
      mark_notMem_nodePairs y _ (Sym2.eq_swap ▸ h)

end GromovWitten.NodalMap
