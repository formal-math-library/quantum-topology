/-
The evaluation of a closed foam does not depend on its triangulation.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleSpace

/-!
# The evaluation depends on the foam only

A foam is glued from its facets, and the triangles only describe them.  Two triangulated foams are
the same foam if a homeomorphism of their polyhedra takes facets to facets of the same thickness and
keeps the cyclic orders at the bindings.  Closed foams of this kind with the same decorations have
the same evaluation: their colourings correspond, with homeomorphic surfaces and circles.

## Main definitions

* `GlFoam.Foam.facetSpace`: the part of the polyhedron that a facet fills.
* `GlFoam.Foam.Homeo`: the homeomorphisms of foams.

## Main results

* `GlFoam.DecoratedFoam.evaluation_eq_of_homeo`: homeomorphic decorated foams have the same
  evaluation.
-/

open Set GlFoam.Triangulation Checks.FoamSurfaces

namespace GlFoam

variable {α β : Type} [DecidableEq α] [DecidableEq β]

namespace Foam

/-- The part of the polyhedron that a facet fills. -/
def facetSpace (F : Foam α) (f : Facet F.vertex) : Set (α → ℝ) :=
  ⋃ (t) (_ : F.facet t = f), convexHull ℝ (range fun k => Pi.single (F.vertex t k) 1)

section Facets

variable {F : Foam α} {x : α → ℝ}

/-- A point of the polyhedron vanishes off the vertices. -/
theorem mem_points_of_ne_zero (hx : x ∈ F.polyhedron) {v : α} (hv : x v ≠ 0) :
    v ∈ points F.vertex := by
  obtain ⟨v', hv'⟩ := mem_iUnion.1 hx
  obtain ⟨t, -, ht⟩ := (mem_space_iff_support hx (A := {v'})).1 (by simpa [space])
  exact range_vertex_subset t (ht v hv)

/-- The points of a facet. -/
theorem mem_facetSpace_iff (hx : x ∈ F.polyhedron) {f : Facet F.vertex} :
    x ∈ F.facetSpace f ↔ ∃ t, F.facet t = f ∧ ∀ v, x v ≠ 0 → v ∈ range (F.vertex t) := by
  have h : ∀ t, x ∈ convexHull ℝ (range fun k => Pi.single (F.vertex t k) (1 : ℝ)) ↔
      ∀ v, x v ≠ 0 → v ∈ range (F.vertex t) := fun t => by
    simpa [space] using mem_space_iff_support hx (A := {t})
  simp only [facetSpace, mem_iUnion, h, exists_prop]

/-- The facets at a point inside a binding. -/
theorem mem_facetSpace_iff_of_openEdge (hx : x ∈ F.polyhedron) {s : F.Side}
    (hs : IsBinding F.vertex s) (h : x ∈ F.openEdge s) {f : Facet F.vertex} :
    x ∈ F.facetSpace f ↔ f = F.facet s.1 ∨ f = F.facet (F.prev s).1 ∨
      f = F.facet (F.prev (F.prev s)).1 := by
  rw [mem_facetSpace_iff hx]
  constructor
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨r, rfl, hr⟩ := exists_side_of_openEdge hx h ht
    have := mem_sidesAlong.2 hr
    rw [(sidesAlong_of_binding hs).2.2.2] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    obtain rfl | rfl | rfl := this <;> simp
  · have key : ∀ r : F.Side, edge F.vertex r = edge F.vertex s →
        ∀ v, x v ≠ 0 → v ∈ range (F.vertex r.1) := fun r hr v hv => by
      obtain rfl | rfl := Sym2.mem_iff.1 (hr ▸ ((mem_openEdge_iff hx).1 h v).1 hv)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    have h1 := edge_prev hs
    have h2 := (edge_prev (isBinding_prev hs)).trans h1
    rintro (rfl | rfl | rfl)
    exacts [⟨_, rfl, key _ rfl⟩, ⟨_, rfl, key _ h1⟩, ⟨_, rfl, key _ h2⟩]

/-- Where two facets meet away from the vertices, there is a binding. -/
theorem exists_thick_of_facets (hF : F.IsClosed) (hx : x ∈ F.polyhedron)
    (hv : ∀ v, x ≠ Pi.single v 1) {f g : Facet F.vertex} (hfg : f ≠ g) (hf : x ∈ F.facetSpace f)
    (hg : x ∈ F.facetSpace g) : ∃ s, IsThick F.vertex F.prev s ∧ x ∈ F.openEdge s := by
  obtain ⟨t, rfl, ht⟩ := (mem_facetSpace_iff hx).1 hf
  obtain ⟨t', rfl, ht'⟩ := (mem_facetSpace_iff hx).1 hg
  obtain ⟨v, h⟩ | ⟨s, rfl, hs⟩ := eq_single_or_openEdge hx (fun e => hfg (congrArg _ e)) ht ht'
  · exact absurd h (hv v)
  obtain ⟨r, rfl, hr⟩ := exists_side_of_openEdge hx hs ht'
  obtain ⟨d, ⟨hd, he⟩, -⟩ := existsUnique_thick
    ((hF.regular_or_binding s).resolve_left fun h => hfg (facet_eq_of_regular h hr).symm)
  exact ⟨d, hd, (mem_openEdge_iff hx).2 fun v => by rw [he]; exact (mem_openEdge_iff hx).1 hs v⟩

/-- Inside a side there are points away from any finite set. -/
theorem infinite_openEdge (s : F.Side) : (F.openEdge s).Infinite := by
  rw [openEdge, openSegment_eq_image_lineMap]
  refine (Ioo_infinite one_pos).image fun a _ b _ h => ?_
  have := congrFun h (head F.vertex s)
  simpa [AffineMap.lineMap_apply, Pi.single_eq_of_ne (tail_ne_head s).symm] using this

end Facets

/-- A homeomorphism of foams: it takes facets to facets of the same thickness and keeps the cyclic
orders of the facets at the bindings.  The triangles of the two foams need not correspond. -/
structure Homeo (F : Foam α) (G : Foam β) where
  /-- The homeomorphism of the polyhedra. -/
  map : F.polyhedron ≃ₜ G.polyhedron
  /-- The bijection of the facets. -/
  facetEquiv : Facet F.vertex ≃ Facet G.vertex
  /-- Every facet is taken onto the corresponding one. -/
  mem_facetSpace : ∀ f x, (map x).1 ∈ G.facetSpace (facetEquiv f) ↔ x.1 ∈ F.facetSpace f
  /-- The thicknesses are kept. -/
  thickness_eq : ∀ f, G.thickness (facetEquiv f) = F.thickness f
  /-- At every binding the facet before the thick one goes to the facet before the thick one. -/
  facet_prev : ∀ s r, IsThick F.vertex F.prev s → IsThick G.vertex G.prev r →
    ∀ x : F.polyhedron, x.1 ∈ F.openEdge s → (map x).1 ∈ G.openEdge r →
      facetEquiv (F.facet (F.prev s).1) = G.facet (G.prev r).1

namespace Homeo

variable {F : Foam α} {G : Foam β} (e : F.Homeo G)

/-- The inverse homeomorphism. -/
def symm : G.Homeo F where
  map := e.map.symm
  facetEquiv := e.facetEquiv.symm
  mem_facetSpace f x := by
    rw [← e.mem_facetSpace, Homeomorph.apply_symm_apply, Equiv.apply_symm_apply]
  thickness_eq f := by rw [← e.thickness_eq, Equiv.apply_symm_apply]
  facet_prev r s hr hs x hx hx' := by
    rw [Equiv.symm_apply_eq]
    exact (e.facet_prev s r hs hr (e.map.symm x) hx' (by rwa [Homeomorph.apply_symm_apply])).symm

/-- Away from the vertices the bindings correspond, with the facets around them in order. -/
theorem exists_binding (hF : F.IsClosed) {r : G.Side} (hr : IsThick G.vertex G.prev r)
    {x : F.polyhedron} (hx : (e.map x).1 ∈ G.openEdge r) (hv : ∀ v, x.1 ≠ Pi.single v 1) :
    ∃ s, IsThick F.vertex F.prev s ∧ x.1 ∈ F.openEdge s ∧
      e.facetEquiv (F.facet s.1) = G.facet r.1 ∧
      e.facetEquiv (F.facet (F.prev s).1) = G.facet (G.prev r).1 ∧
      e.facetEquiv (F.facet (F.prev (F.prev s)).1) = G.facet (G.prev (G.prev r)).1 := by
  have hG := fun g => mem_facetSpace_iff_of_openEdge (f := g) (e.map x).2 hr.1 hx
  have hr0 : G.thickness (G.facet r.1) = G.thickness (G.facet (G.prev r).1) +
    G.thickness (G.facet (G.prev (G.prev r)).1) := G.flow r hr
  have hr1 := G.thickness_pos (G.facet (G.prev r).1)
  have hr2 := G.thickness_pos (G.facet (G.prev (G.prev r)).1)
  have hfac : ∀ g, x.1 ∈ F.facetSpace (e.facetEquiv.symm g) ↔ (e.map x).1 ∈ G.facetSpace g :=
    fun g => by rw [← e.mem_facetSpace, Equiv.apply_symm_apply]
  obtain ⟨s, hs, hxs⟩ := exists_thick_of_facets hF x.2 hv
    (f := e.facetEquiv.symm (G.facet r.1)) (g := e.facetEquiv.symm (G.facet (G.prev r).1))
    (fun h => by
      have := congrArg G.thickness (e.facetEquiv.symm.injective h)
      omega)
    ((hfac _).2 ((hG _).2 (Or.inl rfl))) ((hfac _).2 ((hG _).2 (Or.inr (Or.inl rfl))))
  have hs0 : F.thickness (F.facet s.1) = F.thickness (F.facet (F.prev s).1) +
    F.thickness (F.facet (F.prev (F.prev s)).1) := F.flow s hs
  have hs1 := F.thickness_pos (F.facet (F.prev s).1)
  have hs2 := F.thickness_pos (F.facet (F.prev (F.prev s)).1)
  have key := fun f => (hG (e.facetEquiv f)).symm.trans ((e.mem_facetSpace f x).trans
    (mem_facetSpace_iff_of_openEdge x.2 hs.1 hxs))
  have h3 : e.facetEquiv (F.facet s.1) = G.facet r.1 := by
    obtain h | h | h := (key (e.facetEquiv.symm (G.facet r.1))).1 (by simp)
    · rw [← h, Equiv.apply_symm_apply]
    all_goals
      have h1 := e.thickness_eq (e.facetEquiv.symm (G.facet r.1))
      rw [Equiv.apply_symm_apply, h] at h1
      have h2 := e.thickness_eq (F.facet s.1)
      obtain h' | h' | h' := (key (F.facet s.1)).2 (Or.inl rfl) <;> rw [h'] at h2 <;> omega
  have h2 := e.facet_prev s r hs hr x hxs hx
  refine ⟨s, hs, hxs, h3, h2, ?_⟩
  obtain h | h | h := (key (F.facet (F.prev (F.prev s)).1)).2 (by simp)
  · have := congrArg F.thickness (e.facetEquiv.injective (h.trans h3.symm))
    omega
  · obtain h' | h' | h' := (key (e.facetEquiv.symm (G.facet (G.prev (G.prev r)).1))).1 (by simp)
    · have := congrArg G.thickness (((Equiv.symm_apply_eq _).1 h').trans h3)
      omega
    · rw [h, (Equiv.symm_apply_eq _).1 h', h2]
    · exact ((Equiv.symm_apply_eq _).1 h').symm
  · exact h

/-- Inside every side there is a point that comes from no vertex. -/
theorem exists_point_of_openEdge (r : G.Side) :
    ∃ x : F.polyhedron, (e.map x).1 ∈ G.openEdge r ∧ ∀ v, x.1 ≠ Pi.single v 1 := by
  have h1 : {x : F.polyhedron | (e.map x).1 ∈ G.openEdge r}.Infinite :=
    (infinite_openEdge r).preimage fun y hy => ⟨e.map.symm ⟨y, segment_subset_polyhedron r
      (openSegment_subset_segment ℝ _ _ hy)⟩, by simp⟩
  have h2 : {x : F.polyhedron | ∃ v, x.1 = Pi.single v 1}.Finite := by
    refine (((points F.vertex).finite_toSet.image fun v => (Pi.single v 1 : α → ℝ)).preimage
      Subtype.val_injective.injOn).subset ?_
    rintro x ⟨v, hv⟩
    exact ⟨v, mem_points_of_ne_zero x.2 (by simp [hv]), hv.symm⟩
  obtain ⟨x, hx, h⟩ := h1.exists_notMem_finite h2
  exact ⟨x, hx, fun v hv => h ⟨v, hv⟩⟩

variable {N : ℕ}

/-- The colouring of the second foam that a colouring of the first one gives. -/
def colouring (hF : F.IsClosed) (c : Colouring N F) : Colouring N G :=
  ⟨fun g => c.1 (e.facetEquiv.symm g),
    fun g => by rw [c.2.1, ← e.thickness_eq, Equiv.apply_symm_apply], fun r hr => by
      obtain ⟨x, hx, hv⟩ := e.exists_point_of_openEdge r
      obtain ⟨s, hs, -, h1, h2, h3⟩ := e.exists_binding hF hr hx hv
      rw [← h1, ← h2, ← h3]
      simpa using c.2.2 s hs⟩

/-- The colourings of the two foams correspond. -/
def colouringEquiv (hF : F.IsClosed) (hG : G.IsClosed) : Colouring N F ≃ Colouring N G where
  toFun := e.colouring hF
  invFun := e.symm.colouring hG
  left_inv c := Subtype.ext (funext fun f => congrArg c.1 (e.facetEquiv.symm_apply_apply f))
  right_inv d := Subtype.ext (funext fun g => congrArg d.1 (e.facetEquiv.apply_symm_apply g))

/-- The homeomorphism between corresponding parts of the polyhedra. -/
def restrict {S : Set (α → ℝ)} {S' : Set (β → ℝ)} (hS : S ⊆ F.polyhedron) (hS' : S' ⊆ G.polyhedron)
    (h : ∀ x, (e.map x).1 ∈ S' ↔ x.1 ∈ S) : S ≃ₜ S' where
  toFun x := ⟨(e.map ⟨x.1, hS x.2⟩).1, (h _).2 x.2⟩
  invFun y := ⟨(e.map.symm ⟨y.1, hS' y.2⟩).1, (h _).1 (by simp)⟩
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {c : Colouring N F} {d : Colouring N G} (hcd : ∀ f, d.1 (e.facetEquiv f) = c.1 f)
include hcd

/-- The facets whose pigments have a property correspond. -/
theorem mem_space_iff (P : Finset (Fin N) → Prop) [DecidablePred P] (x : F.polyhedron) :
    (e.map x).1 ∈ space G (Finset.univ.filter fun t => P (d.pigments t)) ↔
      x.1 ∈ space F (Finset.univ.filter fun t => P (c.pigments t)) := by
  have h : ∀ {γ : Type} [DecidableEq γ] {H : Foam γ} (b : Colouring N H) {y : γ → ℝ},
      y ∈ H.polyhedron → (y ∈ space H (Finset.univ.filter fun t => P (b.pigments t)) ↔
        ∃ f, P (b.1 f) ∧ y ∈ H.facetSpace f) := by
    intro γ _ H b y hy
    rw [mem_space_iff_support hy]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_facetSpace_iff hy]
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨_, ht, t, rfl, h⟩
    · rintro ⟨_, ht, t, rfl, h⟩
      exact ⟨t, ht, h⟩
  rw [h d (e.map x).2, h c x.2, ← e.facetEquiv.exists_congr_right]
  simp only [hcd, e.mem_facetSpace]

/-- The monochrome surfaces have the same Euler characteristic. -/
theorem eulerChar_monochrome (hF : F.IsClosed) (hG : G.IsClosed) (i : Fin N) :
    eulerChar G.vertex (d.monochrome i) = eulerChar F.vertex (c.monochrome i) := by
  rw [← (monochrome_surface d hG i).2.2, ← (monochrome_surface c hF i).2.2]
  exact (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    (e.restrict (space_subset_polyhedron _) (space_subset_polyhedron _)
      (e.mem_space_iff hcd fun A => i ∈ A))).symm

/-- The bichrome surfaces have the same Euler characteristic. -/
theorem eulerChar_bichrome (hF : F.IsClosed) (hG : G.IsClosed) (i j : Fin N) :
    eulerChar G.vertex (d.bichrome i j) = eulerChar F.vertex (c.bichrome i j) := by
  rw [← (bichrome_surface d hG i j).2.2, ← (bichrome_surface c hF i j).2.2]
  exact (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    (e.restrict (space_subset_polyhedron _) (space_subset_polyhedron _)
      (e.mem_space_iff hcd fun A => ¬ (i ∈ A ↔ j ∈ A)))).symm

/-- The circles correspond. -/
theorem mem_circleSpace_iff (i j : Fin N) (x : F.polyhedron) :
    (e.map x).1 ∈ d.circleSpace i j ↔ x.1 ∈ c.circleSpace i j :=
  and_congr (and_congr (e.mem_space_iff hcd (fun A => i ∈ A) x)
    (e.mem_space_iff hcd (fun A => j ∈ A) x)) (e.mem_space_iff hcd (fun A => ¬ (i ∈ A ↔ j ∈ A)) x)

/-- The homeomorphism of the circles. -/
def circleHomeomorph (i j : Fin N) : c.circleSpace i j ≃ₜ d.circleSpace i j :=
  e.restrict c.circleSpace_subset d.circleSpace_subset (e.mem_circleSpace_iff hcd i j)

/-- Positive circles are taken to positive circles. -/
theorem isPositive (hF : F.IsClosed) (hG : G.IsClosed) {i j : Fin N} {x : c.circleSpace i j}
    (hx : ∀ z : c.circleSpace i j, (z : ConnectedComponents (c.circleSpace i j)) = x →
      ∀ s, IsThick F.vertex F.prev s → z.1 ∈ F.openEdge s → c.IsPositiveSide i j s)
    {z : d.circleSpace i j}
    (hz : (z : ConnectedComponents (d.circleSpace i j)) = e.circleHomeomorph hcd i j x)
    {r : G.Side} (hr : IsThick G.vertex G.prev r) (h : z.1 ∈ G.openEdge r) :
    d.IsPositiveSide i j r := by
  obtain ⟨y, hy, hv⟩ := e.exists_point_of_openEdge r
  obtain ⟨s, hs, hys, -, h2, h3⟩ := e.exists_binding hF hr hy hv
  have hy' : (e.map y).1 ∈ d.circleSpace i j := (d.mem_circleSpace_iff hG).2
    ⟨r, d.isCircleSide_of_openEdge hG z.2 hr h, openSegment_subset_segment ℝ _ _ hy⟩
  have hyz : ((⟨_, hy'⟩ : d.circleSpace i j) : ConnectedComponents (d.circleSpace i j)) = z := by
    refine (d.component_eq_iff hG (v := tail G.vertex r) (w := tail G.vertex r) ?_ ?_).2 (.refl _)
    exacts [((mem_openEdge_iff (e.map y).2).1 hy _).2 (Sym2.mem_mk_left _ _),
      ((mem_openEdge_iff (d.circleSpace_subset z.2)).1 h _).2 (Sym2.mem_mk_left _ _)]
  have := hx ⟨y, (e.mem_circleSpace_iff hcd i j y).1 hy'⟩ ?_ s hs hys
  · have hp : ∀ (a : F.Side) (b : G.Side), e.facetEquiv (F.facet a.1) = G.facet b.1 →
        d.pigments b.1 = c.pigments a.1 := fun a b hab => by
      rw [Colouring.pigments, ← hab, hcd, Colouring.pigments]
    rw [Colouring.IsPositiveSide, hp _ _ h2, hp _ _ h3]
    exact this
  · have := congrArg (e.circleHomeomorph hcd i j).symm.continuous.connectedComponentsMap
      (hyz.trans hz)
    simp only [Continuous.connectedComponentsMap_mk, Homeomorph.symm_apply_apply] at this
    rw [← this]
    congr 1
    exact Subtype.ext (by simp [circleHomeomorph, restrict])

/-- The numbers of positive circles agree. -/
theorem positiveCircleCount_eq (hF : F.IsClosed) (hG : G.IsClosed) (i j : Fin N) :
    d.positiveCircleCount i j = c.positiveCircleCount i j := by
  have hdc : ∀ g, c.1 (e.symm.facetEquiv g) = d.1 g := fun g => by
    rw [← hcd]
    exact congrArg d.1 (e.facetEquiv.apply_symm_apply g)
  let E := e.circleHomeomorph hcd i j
  have hE : Function.Injective E.continuous.connectedComponentsMap := fun a b h => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    simpa using congrArg E.symm.continuous.connectedComponentsMap h
  rw [d.positiveCircleCount_eq_ncard_components hG, c.positiveCircleCount_eq_ncard_components hF,
    ← ncard_image_of_injective _ hE]
  congr 1
  ext K
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
  constructor
  · exact fun hy => ⟨E.symm y, fun z hz s hs h => e.symm.isPositive hdc hG hF hy hz hs h, by simp⟩
  · rintro ⟨K, hK, h⟩ z hz r hr hzr
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    exact e.isPositive hcd hF hG hK (hz.trans h.symm) hr hzr

/-- The signs agree. -/
theorem sign_eq (hF : F.IsClosed) (hG : G.IsClosed) : d.sign = c.sign := by
  simp only [Colouring.sign, e.eulerChar_monochrome hcd hF hG,
    e.positiveCircleCount_eq hcd hF hG]

/-- The denominators agree. -/
theorem denominator_eq (hF : F.IsClosed) (hG : G.IsClosed) : d.denominator = c.denominator := by
  simp only [Colouring.denominator, e.eulerChar_bichrome hcd hF hG]

end Homeo

end Foam

/-- **The evaluation depends on the foam only, not on its triangulation.** -/
theorem DecoratedFoam.evaluation_eq_of_homeo {F : DecoratedFoam α} {G : DecoratedFoam β}
    (hF : F.IsClosed) (hG : G.IsClosed) (e : F.toFoam.Homeo G.toFoam)
    (hdec : ∀ f, (G.decoration (e.facetEquiv f)).1 =
      MvPolynomial.rename (Fin.cast (e.thickness_eq f).symm) (F.decoration f).1) (N : ℕ) :
    F.evaluation N = G.evaluation N := by
  have key : ∀ {A B : Finset (Fin N)} {l m : ℕ} (hA : A.card = l) (hB : B.card = m) (h : l = m),
      B = A → B.orderEmbOfFin hB ∘ Fin.cast h = A.orderEmbOfFin hA := by
    rintro A _ l _ rfl rfl h rfl
    rfl
  unfold evaluation
  rw [← (e.colouringEquiv hF hG).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcd : ∀ f, (e.colouringEquiv hF hG c).1 (e.facetEquiv f) = c.1 f := fun f =>
    congrArg c.1 (e.facetEquiv.symm_apply_apply f)
  have hnum : G.numerator (e.colouringEquiv hF hG c) = F.numerator c := by
    let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
    let _ : Fintype (Facet G.vertex) := Fintype.ofFinite _
    refine (e.facetEquiv.prod_comp _).symm.trans (Finset.prod_congr rfl fun f _ => ?_)
    rw [hdec f, MvPolynomial.rename_rename, key _ _ _ (hcd f)]
  rw [colourValue, colourValue, hnum, e.sign_eq hcd hF hG, e.denominator_eq hcd hF hG]

end GlFoam
