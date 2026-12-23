/-
Stable maps glued along a graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.PlaceDegree
import Canon.Lemmas.GromovWitten.VirtualClass.Glue
import Canon.Lemmas.GromovWitten.VirtualClass.GluedConnected
import Canon.Lemmas.GromovWitten.VirtualClass.GluedDegree
import Canon.Lemmas.GromovWitten.VirtualClass.GluedGenus
import Canon.Lemmas.GromovWitten.VirtualClass.GluedStable
import Canon.Lemmas.GromovWitten.VirtualClass.PolarParts
import Canon.Lemmas.GromovWitten.VirtualClass.PolarSumGenus

/-!
# Stable maps glued along a graph

A stable map to the sphere that is unramified over the circle `|z| = 1` falls into parts over
`|z| < 1` and over `|z| > 1`.  They are the vertices of a graph whose edges are the annuli over the
circle.  Conversely stable polar maps at the vertices of a graph are glued to a stable map.

## Main definitions

* `GromovWitten.slotEdge`: the edges at a vertex.
* `GromovWitten.IsGraphGlued`: a stable map is glued from polar maps at the vertices of a graph.

## Main results

* `GromovWitten.exists_isGraphGlued_of_isStable`
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane GromovWitten.FixedMaps
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e)

/-- The edge at a slot of a vertex. -/
def slotEdge (v : Fin a ⊕ Fin b) (x : Fin (slots Γ ![] v).length) : Fin e :=
  Sum.elim (fun s => s.1) (fun y => y.elim0) ((slots Γ ![] v)[x])

variable {Γ}

/-- A slot of a vertex is an end of its edge. -/
theorem getElem_slots (v : Fin a ⊕ Fin b) (x : Fin (slots Γ ![] v).length) :
    (slots Γ ![] v)[x] = .inl (slotEdge Γ v x, v.isRight) := by
  rcases h : (slots Γ ![] v)[x] with s | y
  · have hs : slotVertex Γ ![] (.inl s) = v := mem_slots.1 (h ▸ List.getElem_mem _)
    rw [slotEdge, h, ← hs, isRight_slotVertex]
    rfl
  · exact y.elim0

theorem degree_slotEdge (v : Fin a ⊕ Fin b) (x : Fin (slots Γ ![] v).length) :
    (Γ.degree (slotEdge Γ v x) : ℕ) = placeDegree Γ v x := by
  have h := List.getElem?_eq_getElem x.2
  rw [← Fin.getElem_fin, getElem_slots] at h
  rw [placeDegree, h]

/-- A slot is determined by its vertex, up to the side, and its edge. -/
theorem slotEdge_injective {v w : Fin a ⊕ Fin b} (h : v.isRight = w.isRight)
    {x : Fin (slots Γ ![] v).length} {y : Fin (slots Γ ![] w).length}
    (hxy : slotEdge Γ v x = slotEdge Γ w y) :
    (⟨v, x⟩ : Σ v, Fin (slots Γ ![] v).length) = ⟨w, y⟩ := by
  have h1 : (slots Γ ![] v)[x] = (slots Γ ![] w)[y] := by rw [getElem_slots, getElem_slots, hxy, h]
  obtain rfl : v = w := by
    rw [← mem_slots.1 (List.getElem_mem x.2), ← mem_slots.1 (List.getElem_mem y.2)]
    exact congrArg _ h1
  exact congrArg _ (Fin.ext ((nodup_slots.getElem_inj_iff).1 h1))

/-- Every edge has a slot on either side. -/
theorem exists_slotEdge_eq (k : Fin e) (s : Bool) :
    ∃ x, slotEdge Γ (slotVertex Γ ![] (.inl (k, s))) x = k := by
  obtain ⟨y, hy, h⟩ := exists_getElem?_slots (Γ := Γ) (m := ![]) (.inl (k, s))
  refine ⟨⟨y, hy⟩, ?_⟩
  rw [slotEdge, Fin.getElem_fin, (List.getElem?_eq_some_iff.1 h).2]
  rfl

variable (Γ)

/-- The slots of the vertices over `0` are the edges. -/
def leftSlots : (Σ v : Fin a, Fin (slots Γ ![] (.inl v)).length) ≃ Fin e :=
  .ofBijective (fun p => slotEdge Γ (.inl p.1) p.2) ⟨fun p q h => by
    obtain ⟨v, x⟩ := p
    obtain ⟨w, y⟩ := q
    have := slotEdge_injective (v := .inl v) (w := .inl w) rfl h
    obtain rfl := Sum.inl_injective (congrArg Sigma.fst this)
    exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.1 this).2), fun k => by
      obtain ⟨x, hx⟩ := exists_slotEdge_eq (Γ := Γ) k false
      exact ⟨⟨_, x⟩, hx⟩⟩

/-- The slots of the vertices over `∞` are the edges. -/
def rightSlots : (Σ v : Fin b, Fin (slots Γ ![] (.inr v)).length) ≃ Fin e :=
  .ofBijective (fun p => slotEdge Γ (.inr p.1) p.2) ⟨fun p q h => by
    obtain ⟨v, x⟩ := p
    obtain ⟨w, y⟩ := q
    have := slotEdge_injective (v := .inr v) (w := .inr w) rfl h
    obtain rfl := Sum.inr_injective (congrArg Sigma.fst this)
    exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.1 this).2), fun k => by
      obtain ⟨x, hx⟩ := exists_slotEdge_eq (Γ := Γ) k true
      exact ⟨⟨_, x⟩, hx⟩⟩

theorem degree_leftSlots (v : Fin a) (i : Fin (slots Γ ![] (.inl v)).length) :
    (Γ.degree (leftSlots Γ ⟨v, i⟩) : ℕ) = placeDegree Γ (.inl v) i :=
  degree_slotEdge (.inl v) i

theorem degree_rightSlots (v : Fin b) (i : Fin (slots Γ ![] (.inr v)).length) :
    (Γ.degree (rightSlots Γ ⟨v, i⟩) : ℕ) = placeDegree Γ (.inr v) i :=
  degree_slotEdge (.inr v) i

/-- A stable map `f` is **glued along the graph** `Γ` from the polar maps `P v` at its vertices,
with the roots `D v`, by the maps `j v`: the roots at the two ends of an edge are identified. -/
def IsGraphGlued (f : StableMap g 0 d)
    (P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i) (R : ℝ)
    (D : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier)
    (j : ∀ v, (P v).curve.carrier → f.curve.carrier) : Prop :=
  IsGlued (μ := fun k => (Γ.degree k : ℕ)) f.toFun
    (.sum (fun v => P (.inl v)) (leftSlots Γ) (degree_leftSlots Γ))
    (.sum (fun v => P (.inr v)) (rightSlots Γ) (degree_rightSlots Γ)) R
    (PolarMap.sumRoots _ _ fun v => D (.inl v)) (PolarMap.sumRoots _ _ fun v => D (.inr v))
    (fun p => j (.inl p.1) p.2) fun p => j (.inr p.1) p.2

section Sides

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

/-- The branches on a glued curve. -/
theorem IsGlued.branchSet_eq (h : IsGlued f P Q R D E j k) :
    C.branchSet = j '' P.curve.branchSet ∪ k '' Q.curve.branchSet := by
  ext y
  simp only [NodalCurve.mem_branchSet_iff_exists_pair, h.nodePairs_eq, mem_union, mem_image,
    or_and_right, exists_or]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hy
    exact ⟨x, ⟨z, hz, hx⟩, rfl⟩
  · rintro ⟨x, ⟨z, hz, hx⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hy
    exact ⟨x, ⟨z, hz, hx⟩, rfl⟩
  · rintro ⟨x, ⟨z, hz, hx⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- **The nodes of a glued curve** are those of the two sides. -/
theorem IsGlued.nodes_eq (h : IsGlued f P Q R D E j k) (hR : 1 < R) (hD : P.IsRoots R D)
    (hE : Q.IsRoots R E) : C.nodes = P.curve.nodes + Q.curve.nodes := by
  have hc {n : ℕ} (C : NodalCurve n) : C.branchSet.ncard = C.nodes * 2 := by
    refine (ncard_range_of_injective C.injective_branch).trans ?_
    simp
  have hP : P.curve.branchSet ⊆ {x | P.toFun x ∈ sphereDisc R} := by
    rintro _ ⟨p, rfl⟩
    exact (mem_sphereDisc_or hR _).resolve_right (hD.toFun_branch p)
  have hQ : Q.curve.branchSet ⊆ {x | Q.toFun x ∈ sphereDisc R} := by
    rintro _ ⟨p, rfl⟩
    exact (mem_sphereDisc_or hR _).resolve_right (hE.toFun_branch p)
  have hd : Disjoint (j '' P.curve.branchSet) (k '' Q.curve.branchSet) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 := h.apply_right y (hQ hy)
    rw [hxy, h.apply_left x (hP hx)] at h1
    obtain ⟨p, rfl⟩ := hx
    refine hD.toFun_branch p ?_
    rw [h1, sphereInv_sphereInv]
    exact hQ hy
  have h2 := hc C
  rw [h.branchSet_eq, ncard_union_eq hd ((finite_range _).image _) ((finite_range _).image _),
    (h.bijOn_left.injOn.mono hP).ncard_image, (h.bijOn_right.injOn.mono hQ).ncard_image, hc,
    hc] at h2
  omega

/-- The map of a glued curve has the same value at the two branches of a node. -/
theorem IsGlued.toFun_node (h : IsGlued f P Q R D E j k) (hR : 1 < R) (hD : P.IsRoots R D)
    (hE : Q.IsRoots R E) (l : Fin C.nodes) : f (C.node l).1 = f (C.node l).2 := by
  have hl : s((C.node l).1, (C.node l).2) ∈ C.nodePairs := ⟨l, rfl⟩
  rw [h.nodePairs_eq] at hl
  rcases hl with ⟨z, hz, hl⟩ | ⟨z, hz, hl⟩
  · have hmem := fun x => hD.mem_sphereDisc_of_mem hR hz (x := x)
    obtain ⟨i, rfl⟩ := hz
    have h1 := h.apply_left _ (hmem _ (Sym2.mem_mk_left _ _))
    have h2 := h.apply_left _ (hmem _ (Sym2.mem_mk_right _ _))
    rcases Sym2.eq_iff.1 hl with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [← h3, ← h4, h1, h2, P.toFun_node]
  · have hmem := fun x => hE.mem_sphereDisc_of_mem hR hz (x := x)
    obtain ⟨i, rfl⟩ := hz
    have h1 := h.apply_right _ (hmem _ (Sym2.mem_mk_left _ _))
    have h2 := h.apply_right _ (hmem _ (Sym2.mem_mk_right _ _))
    rcases Sym2.eq_iff.1 hl with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [← h3, ← h4, h1, h2, Q.toFun_node]

end Sides

/-- A function on the vertices that is equal at the two ends of every edge is constant. -/
theorem eq_of_ends {α : Type*} {F : Fin a ⊕ Fin b → α}
    (hF : ∀ k, F (.inl (Γ.ends k).1) = F (.inr (Γ.ends k).2)) (v w : Fin a ⊕ Fin b) :
    F v = F w := by
  obtain ⟨p⟩ := Γ.connected.preconnected v w
  induction p with
  | nil => rfl
  | cons h p ih =>
    refine Eq.trans ?_ ih
    obtain ⟨-, ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
    exacts [hF k, (hF k).symm]

/-- An edge at a vertex over `0` has this end. -/
theorem ends_leftSlots (p : Σ v : Fin a, Fin (slots Γ ![] (.inl v)).length) :
    (Γ.ends (leftSlots Γ p)).1 = p.1 := by
  obtain ⟨v, x⟩ := p
  have h : slotVertex Γ ![] (slots Γ ![] (.inl v))[x] = .inl v := mem_slots.1 (List.getElem_mem _)
  rw [getElem_slots] at h
  exact Sum.inl_injective h

/-- An edge at a vertex over `∞` has this end. -/
theorem ends_rightSlots (p : Σ v : Fin b, Fin (slots Γ ![] (.inr v)).length) :
    (Γ.ends (rightSlots Γ p)).2 = p.1 := by
  obtain ⟨v, x⟩ := p
  have h : slotVertex Γ ![] (slots Γ ![] (.inr v))[x] = .inr v := mem_slots.1 (List.getElem_mem _)
  rw [getElem_slots] at h
  exact Sum.inr_injective h

/-- A locally constant function on a disjoint union of connected curves is a function of the
part. -/
theorem exists_eq_of_connected {a N : ℕ} {n : Fin a → ℕ} {μ : ∀ v, Fin (n v) → ℕ}
    {P : ∀ v, PolarMap (μ v)} {σ : (Σ v, Fin (n v)) ≃ Fin N}
    (hP : ∀ v, ConnectedSpace (P v).curve.Glued) {A : (PolarMap.sumCurve P σ).carrier → Bool}
    (hA : Continuous A)
    (hAn : ∀ z ∈ (PolarMap.sumCurve P σ).nodePairs, ∀ x ∈ z, ∀ y ∈ z, A x = A y) :
    ∃ G : Fin a → Bool, ∀ v x, A (PolarMap.inSum P σ v x) = G v := by
  choose hne hc using fun v => (connectedSpace_glued_iff _).1 (hP v)
  refine ⟨fun v => A (PolarMap.inSum P σ v (hne v).some), fun v x =>
    hc v (fun x => A (PolarMap.inSum P σ v x))
      (hA.comp (PolarMap.isOpenEmbedding_inSum P σ v).continuous) (fun z hz x hx y hy => ?_) _ _⟩
  refine hAn (Sym2.map (PolarMap.inSum P σ v) z) ?_ _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩) _
    (Sym2.mem_map.2 ⟨y, hy, rfl⟩)
  rw [PolarMap.nodePairs_sumCurve]
  exact mem_iUnion.2 ⟨v, z, hz, rfl⟩

/-- **Gluing along a graph.**  Stable polar maps at the vertices of a graph, of the genera of the
vertices, are glued to a stable map. -/
theorem exists_isGraphGlued_of_isStable (hd : 0 < d)
    {P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i} {R : ℝ} (hR : 1 < R)
    {D : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier}
    (hD : ∀ v, (P v).IsRoots R (D v)) (hP : ∀ v, (P v).IsStable (Γ.genus v)) :
    ∃ f j, IsGraphGlued Γ f P R D j := by
  have he : NeZero e := ⟨by
    rintro rfl
    exact hd.ne (by simpa using Γ.degree_sum)⟩
  have hD₀ := PolarMap.isRoots_sum (ν := fun k => (Γ.degree k : ℕ)) (degree_leftSlots Γ)
    fun v => hD (.inl v)
  have hD₁ := PolarMap.isRoots_sum (ν := fun k => (Γ.degree k : ℕ)) (degree_rightSlots Γ)
    fun v => hD (.inr v)
  obtain ⟨C, f, j, k, h⟩ := exists_isGlued_of_isRoots hR hD₀ hD₁
  have hc : ConnectedSpace C.Glued := by
    refine (connectedSpace_glued_iff C).2 ⟨?_, fun F hF hFn => ?_⟩
    · exact ⟨j (PolarMap.sumRoots _ _ (fun v => D (.inl v)) 0 0)⟩
    · obtain ⟨A, B, hA, hB, hAn, hBn, hAj, hBk, hAB⟩ := h.exists_sides hR hD₀ hD₁ hF hFn
      obtain ⟨G, hG⟩ := exists_eq_of_connected (fun v => (hP (.inl v)).connected) hA hAn
      obtain ⟨H, hH⟩ := exists_eq_of_connected (fun v => (hP (.inr v)).connected) hB hBn
      have hl (i) : A ((PolarMap.sumCurve _ _).mark i) = G (Γ.ends i).1 := by
        obtain ⟨⟨v, x⟩, rfl⟩ := (leftSlots Γ).surjective i
        rw [PolarMap.mark_sumCurve, hG, ends_leftSlots]
      have hr (i) : B ((PolarMap.sumCurve _ _).mark i) = H (Γ.ends i).2 := by
        obtain ⟨⟨v, x⟩, rfl⟩ := (rightSlots Γ).surjective i
        rw [PolarMap.mark_sumCurve, hH, ends_rightSlots]
      have hGH (i) : Sum.elim G H (.inl (Γ.ends i).1) = Sum.elim G H (.inr (Γ.ends i).2) :=
        (hl i).symm.trans ((hAB i).trans (hr i))
      have hF' (x) : ∃ v, F x = Sum.elim G H v := by
        rcases mem_sphereDisc_or hR (f x) with hx | hx
        · obtain ⟨⟨v, x⟩, hx', rfl⟩ := h.bijOn_left.surjOn hx
          exact ⟨.inl v, (hAj _ hx').symm.trans (hG v x)⟩
        · obtain ⟨⟨v, x⟩, hx', rfl⟩ := h.bijOn_right.surjOn hx
          exact ⟨.inr v, (hBk _ hx').symm.trans (hH v x)⟩
      intro x y
      obtain ⟨v, hv⟩ := hF' x
      obtain ⟨w, hw⟩ := hF' y
      rw [hv, hw, eq_of_ends Γ hGH v w]
  have hg : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier) := by
    have h1 := h.sum_genus_add_card hR hD₀ hD₁
    have h2 := h.nodes_eq hR hD₀ hD₁
    have h3 := PolarMap.sum_genus_sumCurve (fun v => P (.inl v)) (leftSlots Γ)
      fun v => (hP (.inl v)).genus_eq
    have h4 := PolarMap.sum_genus_sumCurve (fun v => P (.inr v)) (rightSlots Γ)
      fun v => (hP (.inr v)).genus_eq
    have h5 := Γ.genus_eq
    rw [Fintype.sum_sum_type] at h5
    dsimp only [PolarMap.sum] at h1 h2
    omega
  let J (v) : (P v).curve.carrier → C.carrier := match v with
    | .inl v => fun x => j ⟨v, x⟩
    | .inr v => fun x => k ⟨v, x⟩
  exact ⟨{
    curve := C
    toFun := f
    connected := hc
    genus_eq := hg
    mdifferentiable := h.mdifferentiable hR
    toFun_node := h.toFun_node hR hD₀ hD₁
    finite_ncard_ne := Γ.degree_sum ▸ h.finite_ncard_ne hR hD₀
    stable := (h.stable_iff hR hD₀ hD₁).2 ⟨(PolarMap.stable_sum_iff _ _ _).2 fun v =>
      (hP (.inl v)).stable, (PolarMap.stable_sum_iff _ _ _).2 fun v => (hP (.inr v)).stable⟩ },
    J, h⟩

end GromovWitten
