/-
A curve that is put together along two graphs.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Assembly
import Canon.Lemmas.GromovWitten.CurveGraph.Renumber
import Canon.Lemmas.GromovWitten.FixedMaps.NumberedParts

/-!
# A curve put together in two ways

A curve with nodes is put together along two graphs, and the ends of the spheres are the same points
in both cases.  Then the graphs differ by a renumbering, and the curves at their vertices are
isomorphic.

## Main results

* `GromovWitten.CurveGraph.IsJoined.exists_isRenumbering`
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (endPoint endPoint_injective)

/-- Two maps onto sets that identify the same points differ by a bijection of these sets. -/
theorem exists_equiv_of_surjective {X A B : Type*} {f : X → A} {g : X → B} (hf : Surjective f)
    (hg : Surjective g) (h : ∀ x y, f x = f y ↔ g x = g y) : ∃ e : A ≃ B, ∀ x, e (f x) = g x := by
  have key (x) : g (surjInv hf (f x)) = g x := (h _ _).1 (surjInv_eq hf _)
  refine ⟨.ofBijective (fun a => g (surjInv hf a)) ⟨fun a b hab => ?_, fun b => ?_⟩, key⟩
  · rw [← surjInv_eq hf a, ← surjInv_eq hf b]
    exact (h _ _).2 hab
  · obtain ⟨x, rfl⟩ := hg b
    exact ⟨f x, key x⟩

variable {V E V' E' : Type}

/-- A bijection of the ends of edges that keeps the ends of an edge together comes from new edges,
some of them turned round. -/
theorem Renumbering.exists_newEnd_eq (e : V ≃ V') (κ : E × Bool ≃ E' × Bool)
    (h : ∀ k, (κ (k, true)).1 = (κ (k, false)).1) :
    ∃ ρ : Renumbering V E V' E', ρ.vertex = e ∧ ρ.newEnd = κ := by
  have h₁ (s : E × Bool) : (κ s).1 = (κ (s.1, false)).1 := by
    obtain ⟨k, _ | _⟩ := s
    exacts [rfl, h k]
  have h₂ (k) : (κ (k, true)).2 = !(κ (k, false)).2 := Bool.eq_not_of_ne fun h' => by
    simpa using κ.injective (Prod.ext (h k) h')
  refine ⟨⟨e, .ofBijective (fun k => (κ (k, false)).1) ⟨fun k l hkl => ?_, fun k => ?_⟩,
    fun k => (κ (k, false)).2⟩, rfl, Equiv.ext fun ⟨k, s⟩ => ?_⟩
  · by_cases hs : (κ (k, false)).2 = (κ (l, false)).2
    · exact congrArg Prod.fst (κ.injective (Prod.ext hkl hs))
    · exact congrArg Prod.fst (κ.injective (a₁ := (k, false)) (a₂ := (l, true))
        (Prod.ext (hkl.trans (h l).symm) ((Bool.eq_not_of_ne hs).trans (h₂ l).symm)))
  · obtain ⟨s, hs⟩ := κ.surjective (k, false)
    exact ⟨s.1, (h₁ s).symm.trans (congrArg Prod.fst hs)⟩
  · cases s
    · exact Prod.ext rfl (Bool.false_xor _)
    · exact Prod.ext (h k).symm ((Bool.true_xor _).trans (h₂ k).symm)

variable [DecidableEq V] [DecidableEq V'] {n : ℕ} {Γ : CurveGraph V E n}
  {Γ' : CurveGraph V' E' n} {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)}
  {C' : ∀ v, StableNodalCurve (Γ'.genus v) (Γ'.numPoints v)} {D : NodalCurve n}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}
  {i' : ∀ v, (C' v).carrier → D.carrier} {j' : E' → OnePoint ℂ → D.carrier}

namespace IsJoined

/-- A sphere is a component. -/
theorem connectedComponent_cover (hA : Γ.IsJoined C D i j) (k : E) (z : OnePoint ℂ) :
    connectedComponent (j k z) = range (j k) := by
  have h := (hA.cover k).2
  exact (IsClopen.connectedComponent_subset ⟨(isCompact_range h.continuous).isClosed,
    h.isOpen_range⟩ (mem_range_self z)).antisymm
    ((isPreconnected_range h.continuous).subset_connectedComponent (mem_range_self z))

/-- The components of the curve of a vertex lie in it. -/
theorem connectedComponent_curve_subset (hA : Γ.IsJoined C D i j) {v : V} (hv : ¬ Γ.IsPoint v)
    (x : (C v).carrier) : connectedComponent (i v x) ⊆ range (i v) := by
  have h := (hA.curve v hv).2
  have := (C v).compactSpace
  exact IsClopen.connectedComponent_subset ⟨(isCompact_range h.continuous).isClosed,
    h.isOpen_range⟩ (mem_range_self x)

/-- Spheres with a common point are equal. -/
theorem eq_of_mem_range_cover (hA : Γ.IsJoined C D i j) {k l : E} {x : D.carrier}
    (hk : x ∈ range (j k)) (hl : x ∈ range (j l)) : k = l := by
  obtain ⟨z, rfl⟩ := hk
  obtain ⟨w, hw⟩ := hl
  exact congrArg Prod.fst (Sum.inr_injective
    (hA.bijective.1 (a₁ := .inr (k, z)) (a₂ := .inr (l, w)) hw.symm))

/-- Different ends are different points. -/
theorem injective_end (hA : Γ.IsJoined C D i j) :
    Injective fun s : E × Bool => j s.1 (endPoint s.2) := fun s t h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inr_injective
    (hA.bijective.1 (a₁ := .inr (s.1, endPoint s.2)) (a₂ := .inr (t.1, endPoint t.2)) h))
  exact Prod.ext h₁ (endPoint_injective h₂)

/-- A point is a point of the curve of a vertex or of a sphere. -/
theorem exists_part (hA : Γ.IsJoined C D i j) (x : D.carrier) :
    (∃ v, ¬ Γ.IsPoint v ∧ x ∈ range (i v)) ∨ ∃ k, x ∈ range (j k) := by
  obtain ⟨⟨v, y⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 x
  exacts [.inl ⟨v, v.2, y, rfl⟩, .inr ⟨k, z, rfl⟩]

/-- The curves of the vertices and the spheres are disjoint. -/
theorem curve_notMem_range_cover (hA : Γ.IsJoined C D i j) {v : V} (hv : ¬ Γ.IsPoint v)
    (x : (C v).carrier) : i v x ∉ ⋃ k, range (j k) := fun h => by
  obtain ⟨k, z, hz⟩ := mem_iUnion.1 h
  cases hA.bijective.1 (a₁ := .inr (k, z)) (a₂ := .inl ⟨⟨v, hv⟩, x⟩) hz

end IsJoined

/-- Points of a curve that do not lie on the spheres `S` are **linked** if they lie on one
component, and the two branches of a node are linked. -/
def IsLinked (D : NodalCurve n) (S : Set D.carrier) (x y : D.carrier) : Prop :=
  (x ∉ S ∧ ConnectedComponents.mk x = ConnectedComponents.mk y) ∨ s(x, y) ∈ D.nodePairs

namespace IsJoined

/-- The points of the curve of a vertex are joined by links. -/
theorem eqvGen_curve (hA : Γ.IsJoined C D i j) {v : V} (hv : ¬ Γ.IsPoint v) (x y : (C v).carrier) :
    Relation.EqvGen (IsLinked D (⋃ k, range (j k))) (i v x) (i v y) := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ (C v).carrier
  have hF : Continuous fun u => decide
      (Relation.EqvGen (IsLinked D (⋃ k, range (j k))) (i v x) (i v u)) := by
    refine ((IsLocallyConstant.iff_exists_open _).2 fun u => ⟨connectedComponent u,
      isOpen_connectedComponent, mem_connectedComponent, fun w hw => ?_⟩).continuous
    have h : Relation.EqvGen (IsLinked D (⋃ k, range (j k))) (i v u) (i v w) :=
      .rel _ _ (.inl ⟨hA.curve_notMem_range_cover hv u,
        (congrArg (hA.curve v hv).2.continuous.connectedComponentsMap
          (ConnectedComponents.coe_eq_coe'.2 hw)).symm⟩)
    rw [decide_eq_decide]
    exact ⟨fun h' => h'.trans _ _ _ h.symm, fun h' => h'.trans _ _ _ h⟩
  have h := constant_of_eq_on_nodePairs (C v) hF (fun z hz u hu w hw => ?_) x y
  · simpa [Relation.EqvGen.refl] using h
  · by_cases huw : u = w
    · subst huw; rfl
    have h : Relation.EqvGen (IsLinked D (⋃ k, range (j k))) (i v u) (i v w) :=
      .rel _ _ (.inr ((hA.mem_nodePairs _).2 (.inl ⟨v, hv, z, hz, by
        rw [(Sym2.mem_and_mem_iff huw).1 ⟨hu, hw⟩, Sym2.map_mk]⟩)))
    rw [decide_eq_decide]
    exact ⟨fun h' => h'.trans _ _ _ h, fun h' => h'.trans _ _ _ h.symm⟩

/-- **The vertices of a curve that is put together**: every point lies at a vertex, and apart from
the inner points of the spheres two points lie at the same vertex when they are joined by links. -/
theorem exists_vertexMap (hA : Γ.IsJoined C D i j) : ∃ W : D.carrier → V,
    (∀ v, ¬ Γ.IsPoint v → ∀ x, W (i v x) = v) ∧
    (∀ s : E × Bool, W (j s.1 (endPoint s.2)) = Γ.ends s.1 s.2) ∧
    ∀ x y, (x ∈ ⋃ k, range (j k) → x ∈ range fun s : E × Bool => j s.1 (endPoint s.2)) →
      (y ∈ ⋃ k, range (j k) → y ∈ range fun s : E × Bool => j s.1 (endPoint s.2)) →
      (W x = W y ↔ Relation.EqvGen (IsLinked D (⋃ k, range (j k))) x y) := by
  classical
  choose p hp using hA.bijective.2
  let W : D.carrier → V := fun x => Sum.elim (fun p => p.1.1)
    (fun p => Γ.ends p.1 (decide (p.2 = ∞))) (p x)
  have h₁ (v) (hv : ¬ Γ.IsPoint v) (x) : W (i v x) = v := by
    have : p (i v x) = .inl ⟨⟨v, hv⟩, x⟩ := hA.bijective.1 (hp _)
    simp [W, this]
  have h₂ (s : E × Bool) : W (j s.1 (endPoint s.2)) = Γ.ends s.1 s.2 := by
    have : p (j s.1 (endPoint s.2)) = .inr (s.1, endPoint s.2) := hA.bijective.1 (hp _)
    change Sum.elim _ _ (p _) = _
    rw [this]
    obtain ⟨k, _ | _⟩ := s <;> simp [endPoint]
  have h₃ {x y} (hxy : IsLinked D (⋃ k, range (j k)) x y) : W x = W y := by
    rcases hxy with ⟨hx, hxy⟩ | hxy
    · obtain ⟨v, hv, x, rfl⟩ | ⟨k, hk⟩ := hA.exists_part x
      · obtain ⟨y, rfl⟩ := hA.connectedComponent_curve_subset hv x
          (ConnectedComponents.coe_eq_coe'.1 hxy.symm)
        exact (h₁ v hv x).trans (h₁ v hv y).symm
      · exact absurd (mem_iUnion.2 ⟨k, hk⟩) hx
    · obtain ⟨v, hv⟩ : ∃ v, ∀ w ∈ s(x, y), W w = v := by
        obtain ⟨v, hv, z, -, hz⟩ | ⟨v, t, s, hv, ht, hz⟩ | ⟨s, t, -, hst, -, hz⟩ :=
          (hA.mem_nodePairs _).1 hxy
        · refine ⟨v, fun w hw => ?_⟩
          rw [← hz] at hw
          obtain ⟨u, -, rfl⟩ := Sym2.mem_map.1 hw
          exact h₁ v hv u
        · refine ⟨v, fun w hw => ?_⟩
          rw [hz] at hw
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          exacts [h₁ v hv _, (h₂ s).trans (slotVertex_of_getElem? ht)]
        · refine ⟨Γ.slotVertex (.inl s), fun w hw => ?_⟩
          rw [hz] at hw
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          exacts [h₂ s, (h₂ t).trans hst.symm]
      exact (hv _ (Sym2.mem_mk_left _ _)).trans (hv _ (Sym2.mem_mk_right _ _)).symm
  refine ⟨W, h₁, h₂, fun x y hx hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have key (v) (hv : ¬ Γ.IsPoint v) (u : (C v).carrier) (w)
        (hw : w ∈ ⋃ k, range (j k) → w ∈ range fun s : E × Bool => j s.1 (endPoint s.2))
        (hwv : W w = v) : Relation.EqvGen (IsLinked D (⋃ k, range (j k))) w (i v u) := by
      obtain ⟨v', hv', w, rfl⟩ | ⟨k, hk⟩ := hA.exists_part w
      · obtain rfl : v' = v := (h₁ v' hv' w).symm.trans hwv
        exact hA.eqvGen_curve hv w u
      · obtain ⟨s, rfl⟩ := hw (mem_iUnion.2 ⟨k, hk⟩)
        have hs := (h₂ s).symm.trans hwv
        obtain ⟨t, ht, hst⟩ := exists_getElem?_slots (Γ := Γ) (.inl s)
        rw [slotVertex_inl, hs] at ht hst
        rw [← numPoints_of_not_isPoint hv] at ht
        exact ((hA.eqvGen_curve hv u ((C v).mark ⟨t, ht⟩)).trans _ _ _ (.rel _ _ (.inr
          ((hA.mem_nodePairs _).2 (.inr (.inl ⟨v, ⟨t, ht⟩, s, hv, hst, rfl⟩)))))).symm
    by_cases hv : Γ.IsPoint (W x)
    · obtain ⟨v, hv', x, rfl⟩ | ⟨k, hk⟩ := hA.exists_part x
      · exact absurd hv (by rwa [h₁ v hv'])
      obtain ⟨v, hv', y, rfl⟩ | ⟨l, hl⟩ := hA.exists_part y
      · exact absurd hv (by rwa [h, h₁ v hv'])
      obtain ⟨s, rfl⟩ := hx (mem_iUnion.2 ⟨k, hk⟩)
      obtain ⟨t, rfl⟩ := hy (mem_iUnion.2 ⟨l, hl⟩)
      by_cases hst : s = t
      · subst hst; exact .refl _
      rw [h₂, h₂] at h
      rw [h₂] at hv
      exact .rel _ _ (.inr ((hA.mem_nodePairs _).2 (.inr (.inr ⟨s, t, hst, h, hv, rfl⟩))))
    · obtain ⟨u⟩ := nonempty_carrier (C (W x))
      exact (key _ hv u x hx rfl).trans _ _ _ (key _ hv u y hy h.symm).symm
  · clear hx hy
    induction h with
    | rel _ _ hxy => exact h₃ hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- What lies at a vertex, but not on a sphere, is the curve of this vertex. -/
theorem mem_range_curve_iff (hA : Γ.IsJoined C D i j) {W : D.carrier → V}
    (hW : ∀ v, ¬ Γ.IsPoint v → ∀ x, W (i v x) = v) {v : V} {x : D.carrier} :
    (¬ Γ.IsPoint v ∧ x ∈ range (i v)) ↔ x ∉ (⋃ k, range (j k)) ∧ W x = v := by
  constructor
  · rintro ⟨hv, x, rfl⟩
    exact ⟨hA.curve_notMem_range_cover hv x, hW v hv x⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨v, hv, x, rfl⟩ | ⟨k, hk⟩ := hA.exists_part x
    · rw [hW v hv]
      exact ⟨hv, x, rfl⟩
    · exact absurd (mem_iUnion.2 ⟨k, hk⟩) hx

/-- The nodes of the curve of a vertex are those nodes that lie on it. -/
theorem mem_nodePairs_curve (hA : Γ.IsJoined C D i j) {v : V} (hv : ¬ Γ.IsPoint v)
    {z : Sym2 (C v).carrier} : Sym2.map (i v) z ∈ D.nodePairs ↔ z ∈ (C v).nodePairs := by
  have hj (s : E × Bool) : j s.1 (endPoint s.2) ∉ Sym2.map (i v) z := fun h => by
    obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 h
    exact hA.curve_notMem_range_cover hv x (mem_iUnion.2 ⟨s.1, _, hx.symm⟩)
  refine ⟨fun h => ?_, fun h => (hA.mem_nodePairs _).2 (.inl ⟨v, hv, z, h, rfl⟩)⟩
  obtain ⟨w, hw, z', hz', h⟩ | ⟨w, x, s, hw, -, h⟩ | ⟨s, t, -, -, -, h⟩ := (hA.mem_nodePairs _).1 h
  · obtain rfl : w = v := by
      induction z' using Sym2.ind with | _ x y
      obtain ⟨u, -, hu⟩ : ∃ u ∈ z, i v u = i w x := by
        rw [← Sym2.mem_map, ← h, Sym2.map_mk]
        exact Sym2.mem_mk_left _ _
      exact (congrArg (fun p : {v // ¬ Γ.IsPoint v} => p.1) (congrArg Sigma.fst (Sum.inl_injective
        (hA.bijective.1 (a₁ := .inl ⟨⟨v, hv⟩, u⟩) (a₂ := .inl ⟨⟨w, hw⟩, x⟩) hu)))).symm
    rwa [← Sym2.map.injective (hA.curve w hv).2.injective h]
  · exact absurd (h ▸ Sym2.mem_mk_right _ _) (hj s)
  · exact absurd (h ▸ Sym2.mem_mk_left _ _) (hj s)

/-- The marked points lie at their vertices. -/
theorem vertexMap_mark (hA : Γ.IsJoined C D i j)
    (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
    {W : D.carrier → V} (hW : ∀ v, ¬ Γ.IsPoint v → ∀ x, W (i v x) = v)
    (hW' : ∀ s : E × Bool, W (j s.1 (endPoint s.2)) = Γ.ends s.1 s.2) (y : Fin n) :
    W (D.mark y) = Γ.mark y ∧ (D.mark y ∈ ⋃ k, range (j k) →
      D.mark y ∈ range fun s : E × Bool => j s.1 (endPoint s.2)) := by
  by_cases hv : Γ.IsPoint (Γ.mark y)
  · obtain ⟨s, hs⟩ := hpt _ hv
    rw [hA.mark_cover y s hs.symm (hs ▸ hv), hW' s]
    exact ⟨hs, fun _ => ⟨s, rfl⟩⟩
  · obtain ⟨x, hx, hy⟩ := exists_getElem?_slots (Γ := Γ) (.inr y)
    rw [slotVertex_inr, ← numPoints_of_not_isPoint hv] at hx
    have h := hA.mark_curve _ ⟨x, hx⟩ y hv hy
    rw [h, hW _ hv]
    exact ⟨rfl, fun h' => absurd h' (hA.curve_notMem_range_cover hv _)⟩

/-- The spheres are the components of their ends. -/
theorem iUnion_range_cover (hA : Γ.IsJoined C D i j) : ⋃ k, range (j k) =
    ⋃ x ∈ range fun s : E × Bool => j s.1 (endPoint s.2), connectedComponent x := by
  ext x
  simp only [mem_iUnion, biUnion_range]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k, false), by rwa [hA.connectedComponent_cover]⟩
  · rintro ⟨s, hs⟩
    exact ⟨s.1, by rwa [hA.connectedComponent_cover] at hs⟩

end IsJoined

namespace IsJoined

/-- **A curve that is put together in two ways.**  If the ends of the spheres are the same points in
both cases, then the graphs differ by a renumbering, and the curves at the vertices are
isomorphic. -/
theorem exists_isRenumbering (hA : Γ.IsJoined C D i j) (hA' : Γ'.IsJoined C' D i' j')
    (hpt : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
    (hpt' : ∀ v, Γ'.IsPoint v → ∃ s, Γ'.slotVertex (.inl s) = v)
    (h : (range fun s : E × Bool => j s.1 (endPoint s.2)) =
      range fun s : E' × Bool => j' s.1 (endPoint s.2)) :
    ∃ (ρ : Renumbering V E V' E') (hρ : IsRenumbering ρ Γ Γ'),
      (∀ s, j' (ρ.newEnd s).1 (endPoint (ρ.newEnd s).2) = j s.1 (endPoint s.2)) ∧
      ∀ v, ¬ Γ.IsPoint v → ∃ φ : RiemannSurface.Biholomorph (C v).carrier (C' (ρ.vertex v)).carrier,
        (∀ x, i' _ (φ.toEquiv x) = i v x) ∧
        Sym2.map φ.toEquiv '' (C v).nodePairs = (C' (ρ.vertex v)).nodePairs ∧
        ∀ x, (C' (ρ.vertex v)).mark (hρ.label v x) = φ.toEquiv ((C v).mark x) := by
  have hS : ⋃ k, range (j k) = ⋃ k, range (j' k) := by
    rw [hA.iUnion_range_cover, hA'.iUnion_range_cover, h]
  obtain ⟨W, hW, hWe, hWl⟩ := hA.exists_vertexMap
  obtain ⟨W', hW', hWe', hWl'⟩ := hA'.exists_vertexMap
  rw [← hS, ← h] at hWl'
  -- the ends
  let κ : E × Bool ≃ E' × Bool := (Equiv.ofInjective _ hA.injective_end).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective _ hA'.injective_end).symm)
  have hκ (s) : j' (κ s).1 (endPoint (κ s).2) = j s.1 (endPoint s.2) :=
    Equiv.apply_ofInjective_symm hA'.injective_end _
  -- the vertices
  obtain ⟨e, he⟩ : ∃ e : V ≃ V', ∀ x, (x ∈ ⋃ k, range (j k) → x ∈ range fun s : E × Bool =>
      j s.1 (endPoint s.2)) → e (W x) = W' x := by
    let X := {x : D.carrier // x ∈ ⋃ k, range (j k) → x ∈ range fun s : E × Bool =>
      j s.1 (endPoint s.2)}
    have h₁ : Surjective fun x : X => W x := fun v => by
      by_cases hv : Γ.IsPoint v
      · obtain ⟨s, rfl⟩ := hpt v hv
        exact ⟨⟨_, fun _ => ⟨s, rfl⟩⟩, hWe s⟩
      · obtain ⟨u⟩ := nonempty_carrier (C v)
        exact ⟨⟨i v u, fun h => absurd h (hA.curve_notMem_range_cover hv u)⟩, hW v hv u⟩
    have h₂ : Surjective fun x : X => W' x := fun v => by
      by_cases hv : Γ'.IsPoint v
      · obtain ⟨s, rfl⟩ := hpt' v hv
        exact ⟨⟨_, fun _ => h.ge ⟨s, rfl⟩⟩, hWe' s⟩
      · obtain ⟨u⟩ := nonempty_carrier (C' v)
        exact ⟨⟨i' v u, fun h => absurd (hS.subset h) (hA'.curve_notMem_range_cover hv u)⟩,
          hW' v hv u⟩
    obtain ⟨e, he⟩ := exists_equiv_of_surjective h₁ h₂ fun x y =>
      (hWl x y x.2 y.2).trans (hWl' x y x.2 y.2).symm
    exact ⟨e, fun x hx => he ⟨x, hx⟩⟩
  obtain ⟨ρ, rfl, hρ⟩ := Renumbering.exists_newEnd_eq e κ fun k => by
    refine hA'.eq_of_mem_range_cover (x := j' (κ (k, true)).1 (endPoint (κ (k, true)).2))
      (mem_range_self _) ?_
    rw [← hA'.connectedComponent_cover _ (endPoint (κ (k, false)).2), hκ, hκ,
      hA.connectedComponent_cover]
    exact mem_range_self _
  replace hκ (s) : j' (ρ.newEnd s).1 (endPoint (ρ.newEnd s).2) = j s.1 (endPoint s.2) :=
    hρ ▸ hκ s
  -- the curves
  have hcurve {v x} : (¬ Γ.IsPoint v ∧ x ∈ range (i v)) ↔
      ¬ Γ'.IsPoint (ρ.vertex v) ∧ x ∈ range (i' (ρ.vertex v)) := by
    rw [hA.mem_range_curve_iff hW, hA'.mem_range_curve_iff hW', ← hS]
    exact and_congr_right fun hx => by
      rw [← he x fun h => absurd h hx, ρ.vertex.apply_eq_iff_eq]
  have hpoint {v} : Γ'.IsPoint (ρ.vertex v) ↔ Γ.IsPoint v := by
    obtain ⟨u⟩ := nonempty_carrier (C v)
    obtain ⟨u'⟩ := nonempty_carrier (C' (ρ.vertex v))
    exact not_iff_not.1 ⟨fun hv => (hcurve.2 ⟨hv, mem_range_self u'⟩).1,
      fun hv => (hcurve.1 ⟨hv, mem_range_self u⟩).1⟩
  have hφ (v) (hv : ¬ Γ.IsPoint v) :
      ∃ φ : RiemannSurface.Biholomorph (C v).carrier (C' (ρ.vertex v)).carrier,
        (∀ x, i' _ (φ.toEquiv x) = i v x) ∧
          Sym2.map φ.toEquiv '' (C v).nodePairs = (C' (ρ.vertex v)).nodePairs := by
    have hv' := mt hpoint.1 hv
    have := nonempty_carrier (C' (ρ.vertex v))
    obtain ⟨φ, hφ⟩ := exists_biholomorph_of_range_eq (hA.curve v hv).1 (hA.curve v hv).2
      (hA'.curve _ hv').1 (hA'.curve _ hv').2 (ext fun x => by
        simpa [hv, hv'] using hcurve (v := v) (x := x))
    refine ⟨φ, hφ, ext fun z => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, Sym2.map φ.toEquiv w = z := ⟨Sym2.map φ.toEquiv.symm z, by
      rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩
    rw [(Sym2.map.injective φ.toEquiv.injective).mem_set_image, ← hA.mem_nodePairs_curve hv,
      ← hA'.mem_nodePairs_curve hv', Sym2.map_map, show i' _ ∘ φ.toEquiv = i v from funext hφ]
  have hgenus {U F : Type} [DecidableEq U] {G : CurveGraph U F n} (h : ∀ v, G.IsPoint v →
      ∃ s, G.slotVertex (.inl s) = v) {v} (hv : G.IsPoint v) : G.genus v = 0 := by
    obtain ⟨s, hs⟩ := h v hv
    have := List.length_pos_of_mem (mem_slots.2 hs)
    rw [IsPoint] at hv
    omega
  have hρ' : IsRenumbering ρ Γ Γ' := by
    refine ⟨fun v => ?_, fun x => ?_⟩
    · by_cases hv : Γ.IsPoint v
      · rw [hgenus hpt hv, hgenus hpt' (hpoint.2 hv)]
      · obtain ⟨φ, -, hφ⟩ := hφ v hv
        exact (FixedMaps.genus_eq_of_biholomorph φ hφ).symm
    · rcases x with s | y
      · rw [Renumbering.slot_inl, slotVertex_inl, slotVertex_inl, ← hWe', ← hWe, hκ,
          he _ fun _ => ⟨s, rfl⟩]
      · obtain ⟨h₁, h₂⟩ := hA.vertexMap_mark hpt hW hWe y
        rw [Renumbering.slot_inr, slotVertex_inr, slotVertex_inr, ← h₁, he _ h₂,
          (hA'.vertexMap_mark hpt' hW' hWe' y).1]
  refine ⟨ρ, hρ', hκ, fun v hv => ?_⟩
  obtain ⟨φ, hφ, hn⟩ := hφ v hv
  have hv' := mt hpoint.1 hv
  refine ⟨φ, hφ, hn, fun x => (hA'.curve _ hv').2.injective ?_⟩
  have hx : (x : ℕ) < (Γ.slots v).length := numPoints_of_not_isPoint hv ▸ x.2
  have hs := List.getElem?_eq_getElem hx
  have hs' := (hρ'.getElem?_slots_label hv x _).2 hs
  rw [hφ]
  cases h : (Γ.slots v)[(x : ℕ)] with
  | inr y =>
    rw [h] at hs hs'
    rw [← hA.mark_curve v x y hv hs, ← hA'.mark_curve _ _ y hv' hs']
  | inl s =>
    rw [h] at hs hs'
    have hz := (hA.mem_nodePairs _).2 (.inr (.inl ⟨v, x, s, hv, hs, rfl⟩))
    have hz' := (hA'.mem_nodePairs _).2 (.inr (.inl ⟨_, _, ρ.newEnd s, hv', hs', rfl⟩))
    rw [hκ] at hz'
    exact Sym2.congr_left.1 (FixedMaps.eq_of_mem_nodePairs hz' hz (Sym2.mem_mk_right _ _)
      (Sym2.mem_mk_right _ _))

end IsJoined

end GromovWitten.CurveGraph
