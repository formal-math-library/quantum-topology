import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Generation.CoherentRestriction
import Canon.Lemmas.InfinityCat.Straightening.Systems

/-!
# The transports of a point of the span of straightening

A functor `q` from `S` to coCartesian systems over a point and a coCartesian system `r` over `S`
of dimension `0` with the same families give equivalences from the values of the functor to the
∞-category of ∞-categories to the fibres of the fibration of `r`, and over each edge of `S` the
transport of `q` along the edge is a coCartesian transformation between them.

## Main results

* `InfinityCat.Straightening.exists_transport_data`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityFoundations SimplicialCategory MonoidalClosed
open CoherentNerve (Chains)

namespace InfinityCat.Straightening

open LeftStraighten

variable {S : SSet.{u}} {r : SystemSimplex S ⦋0⦌}

/-- Every simplex of a family over `S ⊗ Δ[0]` lies over the vertex. -/
theorem snd_eq_const {d : SimplexCategoryᵒᵖ} (t : r.family.total.obj d) :
    t.1.2 = stdSimplex.const 0 0 d :=
  out.stdSimplex_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

variable (r) in
/-- The map to the object of a system over a point of the simplex direction. -/
noncomputable def objMap : r.family.total ⟶ (r.obj 0).left where
  app _ := ↾fun t ↦ r.system.point 0 t (snd_eq_const t)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun t ↦
    (r.system.map_point_map 0 t (snd_eq_const t) θ (snd_eq_const _)).symm

/-- The map to the object lies over the base. -/
theorem hom_objMap {d : SimplexCategoryᵒᵖ} (t : r.family.total.obj d) :
    (r.obj 0).hom.app d ((objMap r).app d t) = t.1.1 :=
  r.system.hom_point 0 t (snd_eq_const t)

variable {m n : SimplexCategory} {e : Family ((Δ[0] : SSet.{u}) ⊗ Δ[n.len])}
  {X : Fin (n.len + 1) → Over (Δ[0] : SSet.{u})} (σ : System e X)
  (g : (Δ[0] : SSet.{u}) ⊗ Δ[n.len] ⟶ S ⊗ Δ[0]) (h : e = r.family.pull g)

/-- The transport of a system over a point, read in a fibration that has the same families. -/
noncomputable def transportMap (c : Fin (n.len + 1)) :
    (X c).left ⊗ out.{u} c ⟶ (r.obj 0).left :=
  σ.map c ≫ eqToHom (congrArg Family.total h) ≫ r.family.pullMap g ≫ objMap r

/-- An object of a system over a point, read in a fibration that has the same families. -/
noncomputable def partMap (c : Fin (n.len + 1)) : (X c).left ⟶ (r.obj 0).left :=
  singleMap (X c).left c ≫ transportMap σ g h c

/-- The transport lies over the largest elements. -/
theorem hom_transportMap (c : Fin (n.len + 1)) {d : SimplexCategoryᵒᵖ}
    (x : (X c).left.obj d) (I : (out.{u} c).obj d) :
    (r.obj 0).hom.app d ((transportMap σ g h c).app d (x, I)) =
      (g.app d ((X c).hom.app d x, (out.maxMap c).app d I)).1 := by
  subst h
  refine (hom_objMap _).trans ?_
  exact congrArg (fun b ↦ (g.app d b).1) (σ.proj_app c x I)

/-- The part of a restricted system is the part of the system. -/
theorem partMap_restrict (θ : m ⟶ n)
    (g' : (Δ[0] : SSet.{u}) ⊗ Δ[m.len] ⟶ S ⊗ Δ[0]) (hg : g' = _ ◁ SSet.stdSimplex.map θ ≫ g)
    (h' : e.pull (_ ◁ SSet.stdSimplex.map θ) = r.family.pull g') (a : Fin (m.len + 1)) :
    partMap (σ.restrict θ) g' h' a = partMap σ g h (θ.toOrderHom a) := by
  subst h hg
  refine NatTrans.ext <| funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact congrArg (fun t ↦ (objMap r).app d ((r.family.pullMap g).app d t))
    ((σ.restrictMap_pullMap θ a x (out.single a d)).trans
      (congrArg (fun I ↦ (σ.map (θ.toOrderHom a)).app d (x, I))
        (out.image_single θ.toOrderHom a)))

/-- An edge with coCartesian component is transported to a coCartesian edge. -/
theorem isCoCartesianEdge_transportMap (hr : IsCoCartesianSimplex ⦋0⦌ r)
    (hσ : SystemPreserves σ) (c : Fin (n.len + 1))
    (z : ((X c).left ⊗ out.{u} c) _⦋1⦌) (hz : IsCoCartesianEdge (X c).hom z.1) :
    IsCoCartesianEdge (r.obj 0).hom ((transportMap σ g h c).app _ z) := by
  subst h
  exact (isCoCartesianEdge_point hr.family r.system 0 _ (snd_eq_const _)).2
    ((isCoCartesianEdge_app_iff_of_isPullback hr.family (isPullback_pullMap r.family g) _).2
      (hσ c z hz))

/-- The part at a vertex is bijective onto the simplices over the image of the vertex. -/
theorem existsUnique_partMap (c : Fin (n.len + 1)) {d : SimplexCategoryᵒᵖ}
    (y : (r.obj 0).left.obj d)
    (hy : (r.obj 0).hom.app d y =
      (g.app d (stdSimplex.const 0 0 d, stdSimplex.const n.len c d)).1) :
    ∃! x, (partMap σ g h c).app d x = y := by
  subst h
  let b : ((Δ[0] : SSet.{u}) ⊗ Δ[n.len]).obj d :=
    (stdSimplex.const 0 0 d, stdSimplex.const n.len c d)
  let t₀ : r.family.total.obj d := (r.system.map 0).app d (y, out.single 0 d)
  have ht₀ : t₀.1 = g.app d b := by
    refine (r.system.proj_app 0 y _).trans (Prod.ext hy ?_)
    exact out.stdSimplex_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨t, ⟨ht, htb⟩, htu⟩ : ∃! t : (r.family.pull g).total.obj d,
      (r.family.pullMap g).app d t = t₀ ∧ t.1 = b := by
    refine ⟨⟨b, r.family.ofTotal t₀ ht₀⟩, ⟨?_, rfl⟩, fun t' ht' ↦ ?_⟩
    · exact r.family.mk_transport ht₀ t₀.2
    · exact r.family.pull_total_ext g ht'.2
        (ht'.1.trans (r.family.mk_transport ht₀ t₀.2).symm)
  obtain ⟨x, hx, hxu⟩ := σ.existsUnique c t (congrArg Prod.snd htb)
  refine ⟨x, ?_, fun x' hx' ↦ hxu x' (htu _ ⟨?_, ?_⟩)⟩
  · change r.system.point 0 ((r.family.pullMap g).app d ((σ.map c).app d (x, out.single c d)))
      (snd_eq_const _) = y
    refine r.system.point_eq 0 _ _ ?_
    rw [hx, ht]
  · refine (r.system.map_point 0 _ (snd_eq_const _)).symm.trans ?_
    exact congrArg (fun w ↦ (r.system.map 0).app d (w, out.single 0 d)) hx'
  · refine (σ.proj_app c x' _).trans (Prod.ext ?_ (out.maxMap_single c))
    exact out.stdSimplex_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- The transports of systems over a point, as functors. -/
noncomputable def systemsToCatInfty : coCartesianSystems (Δ[0] : SSet.{u}) ⟶ CatInfty.{u} :=
  coCartesianSystemsToNerve _ ≫ pointCoCartesianFibrationsToCatInfty

/-- The chain of subsets of `Fin 2` out of `0` of a simplex of the interval. -/
def intervalChain : (Δ[1] : SSet.{u}) ⟶ out.{u} (0 : Fin 2) where
  app d := ↾fun t ↦ out.mk (fun j ↦ if stdSimplex.asOrderHom t j = 0 then {0} else {0, 1})
    (fun j j' hj ↦ by
      have := (stdSimplex.asOrderHom t).monotone hj
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact subset_rfl
      · simp
      · rw [h₂] at this
        exact absurd (le_antisymm this (Fin.zero_le _)) h₁
      · exact subset_rfl)
    (fun j ↦ by split_ifs <;> simp) fun _ k _ ↦ Fin.zero_le k
  naturality _ _ _ := rfl

/-- The interval lies over itself by largest elements. -/
theorem intervalChain_maxMap {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d) :
    (out.maxMap (0 : Fin 2)).app d (intervalChain.app d t) = t := by
  refine out.stdSimplex_ext fun j ↦ out.maxHom_eq _ ?_ ?_
  · change stdSimplex.asOrderHom t j ∈ if stdSimplex.asOrderHom t j = 0 then _ else _
    generalize stdSimplex.asOrderHom t j = k
    fin_cases k <;> decide
  · change ∀ l ∈ (if stdSimplex.asOrderHom t j = 0 then _ else _), l ≤ stdSimplex.asOrderHom t j
    generalize stdSimplex.asOrderHom t j = k
    fin_cases k <;> decide

/-- The chain of paths constant at the path from `0` to `1`. -/
noncomputable def pathChain (d : SimplexCategoryᵒᵖ) :
    (Chains (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩).obj d :=
  (Chains _ _).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
    (homEquiv' _ _ (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
      (Fin.zero_le (1 : Fin 2))))

/-- The map underlying the edge of a system over a point is transport along the path. -/
theorem mapOf_systemsToCatInfty (q : (coCartesianSystems (Δ[0] : SSet.{u})) _⦋1⦌)
    {d : SimplexCategoryᵒᵖ} (x : (q.1.obj 0).left.obj d) :
    (CatInfty.mapOf (systemsToCatInfty.app _ q)).hom.app d x =
      q.1.system.along (pathChain d) x := by
  have h := CoherentNerve.underlying_map (systemsToCatInfty.app _ q)
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  refine (congrArg (fun f ↦ f.app d x) h).trans ?_
  exact Generation.homEquiv'_symm_app _ d (SimplexCategory.const d.unop ⦋0⦌ 0).op x

/-- The functor of an edge is the map of the edge, up to the names of its ends. -/
theorem functor_hom_heq {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y) :
    HEq (CatInfty.functor e).hom (CatInfty.mapOf e.edge).hom := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact heq_of_eq (congrArg InducedCategory.Hom.hom
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- The functor of the edge of a system over a point is transport along the path. -/
theorem functor_systemsToCatInfty (Q : (coCartesianSystems (Δ[0] : SSet.{u})) _⦋1⦌)
    {d : SimplexCategoryᵒᵖ} (x : (Q.1.obj 0).left.obj d)
    (f : (Q.1.obj 0).left ⟶ (Q.1.obj 1).left)
    (hf : f = (CatInfty.functor ((Edge.mk Q rfl rfl).map systemsToCatInfty)).hom) :
    f.app d x = Q.1.system.along (a := ⟨0⟩) (b := ⟨1⟩) (pathChain d) x := by
  obtain ⟨g, hg⟩ : ∃ g : (Q.1.obj 0).left ⟶ (Q.1.obj 1).left,
      g = (CatInfty.mapOf (systemsToCatInfty.app _ Q)).hom := ⟨_, rfl⟩
  obtain rfl : f = g := eq_of_heq (((heq_of_eq hf).trans
    (functor_hom_heq ((Edge.mk Q rfl rfl).map systemsToCatInfty))).trans (heq_of_eq hg).symm)
  refine Eq.trans ?_ (mapOf_systemsToCatInfty Q x)
  subst hg
  rfl

/-- A map to a subcomplex that takes each of its simplices once is an isomorphism. -/
theorem isIso_lift_of_existsUnique {A Y : SSet.{u}} {Z : Y.Subcomplex} (f : A ⟶ Y)
    (hf : Subcomplex.range f ≤ Z) (h : ∀ d, ∀ y ∈ Z.obj d, ∃! x, f.app d x = y) :
    IsIso (Subcomplex.lift f hf) := by
  have : ∀ d, IsIso ((Subcomplex.lift f hf).app d) := fun d ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun x x' hx ↦ (h d _ (hf _ ⟨x', rfl⟩)).unique (congrArg Subtype.val hx) rfl, fun y ↦ ?_⟩
    obtain ⟨x, hx, -⟩ := h d y.1 y.2
    exact ⟨x, Subtype.ext hx⟩
  exact NatIso.isIso_of_isIso_app _

/-- The map of bases that takes the simplex direction to a simplex of the base. -/
noncomputable def baseMap {n : SimplexCategoryᵒᵖ} (b : S.obj n) :
    (Δ[0] : SSet.{u}) ⊗ SSet.stdSimplex.obj n.unop ⟶ S ⊗ Δ[0] :=
  snd _ _ ≫ lift (SSet.yonedaEquiv.symm b) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The map of bases of a face is the restriction along the face. -/
theorem baseMap_δ (e : S _⦋1⦌) (i : Fin 2) :
    baseMap (S.δ i e) = _ ◁ SSet.stdSimplex.map (SimplexCategory.δ i) ≫ baseMap e := by
  refine NatTrans.ext <| funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine Prod.ext ?_ (out.stdSimplex_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  exact (Functor.map_comp_apply S (SimplexCategory.δ i).op (stdSimplex.objEquiv z.2).op e).symm

/-- The map of bases of a vertex is constant. -/
theorem baseMap_vertex (s : S _⦋0⦌) {d : SimplexCategoryᵒᵖ}
    (z : ((Δ[0] : SSet.{u}) ⊗ Δ[0]).obj d) :
    ((baseMap s).app d z).1 = S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op s :=
  congrArg (fun f : d.unop ⟶ ⦋0⦌ ↦ S.map f.op s) (Subsingleton.elim _ _)

section Vertex

variable {X : Fin 1 → Over (Δ[0] : SSet.{u})} {e : Family ((Δ[0] : SSet.{u}) ⊗ Δ[0])}
  (σ : System e X) (s : S _⦋0⦌) (h : e = r.family.pull (baseMap s))

/-- The part at a vertex lies over the vertex. -/
theorem partMap_hom : partMap (n := ⦋0⦌) σ (baseMap s) h 0 ≫ (r.obj 0).hom = SSet.const s :=
  NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    (hom_transportMap (n := ⦋0⦌) σ (baseMap s) h 0 x _).trans (baseMap_vertex s _)

/-- An object of a system over a point, as a map to the fibre. -/
noncomputable def toFibre : (X 0).left ⟶ (fibre (r.obj 0).hom s : SSet.{u}) :=
  Subcomplex.lift (partMap (n := ⦋0⦌) σ (baseMap s) h 0)
    (range_le_fibre _ s _ (partMap_hom σ s h))

/-- The map to the fibre, in the whole object. -/
theorem toFibre_ι : toFibre σ s h ≫ (fibre (r.obj 0).hom s).ι =
    partMap (n := ⦋0⦌) σ (baseMap s) h 0 :=
  Subcomplex.lift_ι _ _

/-- An object of a system over a point is the fibre. -/
theorem isIso_toFibre : IsIso (toFibre σ s h) :=
  isIso_lift_of_existsUnique _ _ fun d y hy ↦
    existsUnique_partMap (n := ⦋0⦌) σ (baseMap s) h 0 y
      ((ConcreteCategory.congr_hom (congr_app (fibre_ι_comp (r.obj 0).hom s) d)
        (⟨y, hy⟩ : (fibre (r.obj 0).hom s : SSet.{u}).obj d)).trans (baseMap_vertex s _).symm)

end Vertex

section Edge

variable {X : Fin 2 → Over (Δ[0] : SSet.{u})} {e : Family ((Δ[0] : SSet.{u}) ⊗ Δ[1])}
  (σ : System e X) (a : S _⦋1⦌) (h : e = r.family.pull (baseMap a))

/-- The transport of a system over a point along an edge, as a homotopy. -/
noncomputable def edgeTransport : (X 0).left ⊗ Δ[1] ⟶ (r.obj 0).left :=
  (X 0).left ◁ intervalChain ≫ transportMap (n := ⦋1⦌) σ (baseMap a) h 0

/-- The transport along an edge lies over the edge. -/
theorem edgeTransport_hom :
    edgeTransport σ a h ≫ (r.obj 0).hom = snd _ _ ≫ SSet.yonedaEquiv.symm a :=
  NatTrans.ext <| funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    obtain ⟨x, t⟩ := z
    refine (hom_transportMap (n := ⦋1⦌) σ (baseMap a) h 0 x (intervalChain.app d t)).trans ?_
    change (SSet.yonedaEquiv.symm a).app d
        ((out.maxMap (0 : Fin 2)).app d (intervalChain.app d t)) =
      (SSet.yonedaEquiv.symm a).app d t
    rw [intervalChain_maxMap]

/-- The components of the transport along an edge are coCartesian. -/
theorem isCoCartesianEdge_edgeTransport (hr : IsCoCartesianSimplex ⦋0⦌ r)
    (hσ : SystemPreserves σ) (hX : IsCoCartesianFibration (X 0).hom) (k : (X 0).left _⦋0⦌) :
    IsCoCartesianEdge (r.obj 0).hom
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ edgeTransport σ a h)) := by
  rw [component_eq]
  refine isCoCartesianEdge_transportMap (n := ⦋1⦌) σ (baseMap a) h hr hσ 0 _ ?_
  have e₁ : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = SimplexCategory.σ 0 := Subsingleton.elim _ _
  change IsCoCartesianEdge _ ((X 0).left.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k)
  rw [e₁]
  exact isCoCartesianEdge_degenerateEdge hX k

/-- The transport along an edge starts at the part at the first vertex. -/
theorem ι₀_edgeTransport :
    ι₀ ≫ edgeTransport σ a h = partMap (n := ⦋1⦌) σ (baseMap a) h 0 := by
  refine NatTrans.ext <| funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine congrArg (fun I ↦ (transportMap (n := ⦋1⦌) σ (baseMap a) h 0).app d (x, I))
    (out.ext fun j ↦ ?_)
  rfl

/-- The transport along an edge ends at the transport along the path. -/
theorem ι₁_edgeTransport {d : SimplexCategoryᵒᵖ} (x : (X 0).left.obj d) :
    (ι₁ ≫ edgeTransport σ a h).app d x =
      (partMap (n := ⦋1⦌) σ (baseMap a) h 1).app d
        (σ.along (a := ⟨0⟩) (b := ⟨1⟩) (pathChain d) x) := by
  refine congrArg ((eqToHom (congrArg Family.total h) ≫ r.family.pullMap (baseMap a) ≫
    objMap r).app d) (Eq.trans ?_ (σ.map_point 1 _ _).symm)
  refine congrArg (fun I ↦ (σ.map 0).app d (x, I)) (out.ext fun j ↦ Finset.ext fun k ↦ ?_)
  rw [out.mem_ofPath]
  change k ∈ (if (1 : Fin 2) = 0 then {0} else {0, 1} : Finset (Fin 2)) ↔
    ULift.up k ∈ ({ULift.up 0, ULift.up 1} : Set (ULift.{u} (Fin 2)))
  fin_cases k <;> simp

/-- The transport along an edge ends at a map that is transport along the path. -/
theorem ι₁_edgeTransport_eq (f : (X 0).left ⟶ (X 1).left)
    (hf : ∀ (d : SimplexCategoryᵒᵖ) (x : (X 0).left.obj d),
      f.app d x = σ.along (a := ⟨0⟩) (b := ⟨1⟩) (pathChain d) x) :
    ι₁ ≫ edgeTransport σ a h = f ≫ partMap (n := ⦋1⦌) σ (baseMap a) h 1 :=
  NatTrans.ext <| funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    rw [NatTrans.comp_app_apply f]
    rw [hf]
    exact ι₁_edgeTransport σ a h x

end Edge

section Families

/-- The tautological simplex of a simplex. -/
abbrev idSimplex (n : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.{u}.obj n.unop).obj n :=
  stdSimplex.objEquiv.symm (𝟙 n.unop)

/-- A curried map evaluated at a simplex is the map at the tautological simplex. -/
theorem ev_yonedaEquiv_curry {K U : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (H : K ⊗ SSet.stdSimplex.{u}.obj n.unop ⟶ U) (k : K.obj n) :
    ((ihom.ev K).app U).app n (k, SSet.yonedaEquiv (curry H)) =
      H.app n ((k, idSimplex n) : (K ⊗ SSet.stdSimplex.{u}.obj n.unop).obj n) :=
  ConcreteCategory.congr_hom (congr_app (whiskerLeft_curry_ihom_ev_app K _ H) n)
    ((k, idSimplex n) : (K ⊗ SSet.stdSimplex.{u}.obj n.unop).obj n)

/-- A curried map out of the unit evaluated at a simplex is the map. -/
theorem ev_curry' {K U : SSet.{u + 1}} (G : K ⟶ U) {n : SimplexCategoryᵒᵖ} (k : K.obj n) :
    ((ihom.ev K).app U).app n (k, ((ihom K).obj U).map
      (SimplexCategory.const n.unop ⦋0⦌ 0).op (SSet.unitHomEquiv _ (curry' G))) = G.app n k := by
  have hn : ((ihom K).obj U).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (SSet.unitHomEquiv _ (curry' G)) = (curry' G).app n PUnit.unit :=
    (NatTrans.naturality_apply (curry' G) (SimplexCategory.const n.unop ⦋0⦌ 0).op
      PUnit.unit).symm
  rw [hn]
  exact ConcreteCategory.congr_hom (congr_app
    (whiskerLeft_curry_ihom_ev_app K _ ((ρ_ K).hom ≫ G)) n)
      ((k, PUnit.unit) : (K ⊗ 𝟙_ SSet.{u + 1}).obj n)

section Value

variable {P : ∀ n : SimplexCategory, Family (SSet.stdSimplex.{u}.obj n) → Prop}
  {hP : ∀ {m n : SimplexCategory} (f : m ⟶ n) (e : Family (SSet.stdSimplex.{u}.obj n)),
    P n e → P m (e.pull (SSet.stdSimplex.map f))}

/-- The value at a simplex of the functor into the universe of a family over a product. -/
theorem ev_familyCategoryIso (n : SimplexCategoryᵒᵖ)
    (k : (SSet.uliftFunctor.{u + 1, u}.obj S).obj n) (e : (Family.familyCategory P S).obj n) :
    (((ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj S)).app (Family.universeOf P hP)).app n
      (k, (Family.familyCategoryIso (hP := hP) S).hom.app n e)).1 =
      e.1.pull (SSet.yonedaEquiv.symm
        ((k.down, idSimplex n) : (S ⊗ SSet.stdSimplex.obj n.unop).obj n)) :=
  congrArg Subtype.val (ev_yonedaEquiv_curry
    ((Family.uliftTensorIso S n.unop).hom ≫ Family.classify hP e.1 e.2) k)

/-- The value at a simplex of the functor of a family of dimension `0`, as a family. -/
theorem ev_familyCategoryIso_const (e : (Family.familyCategory P S) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (b : S.obj n) :
    (((ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj S)).app (Family.universeOf P hP)).app n
      (ULift.up b, ((ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj (Family.universeOf P hP)).map
        (SimplexCategory.const n.unop ⦋0⦌ 0).op
        ((Family.familyCategoryIso (hP := hP) S).hom.app _ e))).1 =
      e.1.pull (lift (SSet.yonedaEquiv.symm b)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) := by
  have hn := NatTrans.naturality_apply (Family.familyCategoryIso (hP := hP) S).hom
    (SimplexCategory.const n.unop ⦋0⦌ 0).op e
  rw [← hn]
  refine (ev_familyCategoryIso n (ULift.up b) _).trans ?_
  refine (Family.pull_pull e.1 _ _).trans ?_
  refine congrArg e.1.pull (CartesianMonoidalCategory.hom_ext _ _ ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _))
  ext d z
  rfl

end Value

/-- The value at a simplex of the functor of a system over a point is the family cut out at the
point. -/
theorem ev_point_coCartesianSystemsToFunctors (n : SimplexCategoryᵒᵖ)
    (p : (coCartesianSystems (Δ[0] : SSet.{u})).obj n) :
    ((lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
      (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))).app
        coCartesianUniverse.{u}).app n
      ((coCartesianSystemsToFunctors (Δ[0] : SSet.{u})).app n p)).1 =
      p.1.family.pull (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) := by
  refine (ev_familyCategoryIso (hP := IsCoCartesianFamily.property) n
    (ULift.up ((Δ[0] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm 0)))
    ((coCartesianSystemsToFamilies (Δ[0] : SSet.{u})).app n p)).trans ?_
  refine congrArg p.1.family.pull (CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  refine NatTrans.ext <| funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact stdSimplex.objEquiv.injective (Category.comp_id (X := d.unop) (Y := n.unop) _)

/-- The value at a simplex of the functor of a system of dimension `0`, as a family. -/
theorem ev_coCartesianSystemsToFunctors (r : (coCartesianSystems S) _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) (b : S.obj n) :
    (((ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj S)).app coCartesianUniverse.{u}).app n
      (ULift.up b, ((ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj coCartesianUniverse.{u}).map
        (SimplexCategory.const n.unop ⦋0⦌ 0).op
        ((coCartesianSystemsToFunctors S).app _ r))).1 =
      r.1.family.pull (lift (SSet.yonedaEquiv.symm b)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) :=
  ev_familyCategoryIso_const (hP := IsCoCartesianFamily.property)
    ((coCartesianSystemsToFamilies S).app _ r) n b

/-- Functors given by an element of a hom object take the value of the element. -/
theorem ev_of_eq_curry' {K U : SSet.{u + 1}} {G : K ⟶ U} {φ : ((ihom K).obj U) _⦋0⦌}
    (h : φ = SSet.unitHomEquiv _ (curry' G)) {n : SimplexCategoryᵒᵖ} (k : K.obj n) :
    ((ihom.ev K).app U).app n (k, ((ihom K).obj U).map
      (SimplexCategory.const n.unop ⦋0⦌ 0).op φ) = G.app n k := by
  subst h
  exact ev_curry' G k

/-- A system over `S` of dimension `0` and a functor to systems over a point with the same image
in functors into the universe have the same families. -/
theorem family_eq_pull_baseMap
    (q : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ coCartesianSystems (Δ[0] : SSet.{u}))
    (r : (coCartesianSystems S) _⦋0⦌)
    (h : (coCartesianSystemsToFunctors S).app _ r = SSet.unitHomEquiv _ (curry'
      (q ≫ coCartesianSystemsToFunctors (Δ[0] : SSet.{u}) ≫
        lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
          (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))).app _)))
    (n : SimplexCategoryᵒᵖ) (b : S.obj n) :
    (q.app n (ULift.up b)).1.family = r.1.family.pull (baseMap b) := by
  have key : r.1.family.pull (lift (SSet.yonedaEquiv.symm b)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))) = (q.app n (ULift.up b)).1.family.pull
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)) := by
    have h₁ := congrArg Subtype.val (ev_of_eq_curry' h (ULift.up b))
    refine ((ev_coCartesianSystemsToFunctors r n b).symm.trans h₁).trans ?_
    exact ev_point_coCartesianSystemsToFunctors n (q.app n (ULift.up b))
  have e : snd (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj n.unop) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
  have key' := congrArg (fun F : Family (SSet.stdSimplex.{u}.obj n.unop) ↦
    F.pull (snd (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj n.unop))) key
  simp only [Family.pull_pull, e, Family.pull_id] at key'
  exact key'.symm

end Families

private theorem functor_map_comp {A B : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ CatInfty.{u})
    (a : A _⦋1⦌) {s t : A _⦋0⦌} (hs : A.δ 1 a = s) (ht : A.δ 0 a = t) (hs' : B.δ 1 (f.app _ a) = f.app _ s)
    (ht' : B.δ 0 (f.app _ a) = f.app _ t) :
    (CatInfty.functor ((Edge.mk (f.app _ a) hs' ht').map g)).hom =
      (CatInfty.functor ((Edge.mk a hs ht).map (f ≫ g))).hom :=
  rfl

/-- **The data of the transports of a point of the span.** -/
theorem exists_transport_data
    (q : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ coCartesianSystems (Δ[0] : SSet.{u}))
    (r : (coCartesianSystems S) _⦋0⦌)
    (hqr : (coCartesianSystemsToFunctors S).app _ r = SSet.unitHomEquiv _ (curry'
      (q ≫ coCartesianSystemsToFunctors (Δ[0] : SSet.{u}) ≫
        lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
          (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))).app _))) :
    ∃ β : ∀ s : S _⦋0⦌, (CatInfty.obj ((q ≫ systemsToCatInfty).app _ (ULift.up s))).obj ⟶
        coCartesianFibrationCategory.fibreAt ((coCartesianSystemsToNerve S).app _ r) s,
      (∀ s, IsEquivalence (β s)) ∧
      ∀ (s t : S _⦋0⦌) (a : Edge s t),
        ∃ h : (CatInfty.obj ((q ≫ systemsToCatInfty).app _ (ULift.up s))).obj ⊗ Δ[1] ⟶
            (coCartesianFibrationCategory.toOver ((coCartesianSystemsToNerve S).app _ r)).left,
          IsCoCartesianTransformation (coCartesianFibrationCategory.toOver
              ((coCartesianSystemsToNerve S).app _ r)).hom a.edge h ∧
            ι₀ ≫ h = β s ≫ (fibre (coCartesianFibrationCategory.toOver
              ((coCartesianSystemsToNerve S).app _ r)).hom s).ι ∧
            ι₁ ≫ h = ((CatInfty.functor
                ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up a.edge)
                  (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map
                    (q ≫ systemsToCatInfty))).hom ≫ β t) ≫
              (fibre (coCartesianFibrationCategory.toOver
                ((coCartesianSystemsToNerve S).app _ r)).hom t).ι := by
  have h := family_eq_pull_baseMap q r hqr
  refine ⟨fun s ↦ toFibre (q.app _ (ULift.up s)).1.system s (h _ s), fun s ↦ ?_, ?_⟩
  · have := isIso_toFibre (q.app _ (ULift.up s)).1.system s (h _ s)
    have : Quasicategory ((q.app _ (ULift.up s)).1.obj 0).left :=
      (CatInfty.obj ((q ≫ systemsToCatInfty).app _ (ULift.up s))).property
    change IsEquivalence (toFibre (q.app _ (ULift.up s)).1.system s (h _ s))
    exact isEquivalence_of_isIso _
  intro s t a
  obtain ⟨e, rfl, rfl⟩ := a
  suffices key : ∀ (Q : (coCartesianSystems (Δ[0] : SSet.{u})) _⦋1⦌)
      (v w : (coCartesianSystems (Δ[0] : SSet.{u})) _⦋0⦌)
      (hv : (coCartesianSystems (Δ[0] : SSet.{u})).δ 1 Q = v)
      (hw : (coCartesianSystems (Δ[0] : SSet.{u})).δ 0 Q = w)
      (hQ : Q.1.family = r.1.family.pull (baseMap e))
      (hv' : v.1.family = r.1.family.pull (baseMap (S.δ 1 e)))
      (hw' : w.1.family = r.1.family.pull (baseMap (S.δ 0 e))),
      ∃ H : (v.1.obj 0).left ⊗ Δ[1] ⟶ (r.1.obj 0).left,
        IsCoCartesianTransformation (r.1.obj 0).hom e H ∧
          ι₀ ≫ H = partMap (n := ⦋0⦌) v.1.system _ hv' 0 ∧
          ι₁ ≫ H = (CatInfty.functor ((Edge.mk Q hv hw).map systemsToCatInfty)).hom ≫
            partMap (n := ⦋0⦌) w.1.system _ hw' 0 by
    obtain ⟨H, hH, h₀, h₁⟩ := key (q.app _ (ULift.up e)) (q.app _ (ULift.up (S.δ 1 e)))
      (q.app _ (ULift.up (S.δ 0 e))) (SSet.δ_naturality_apply q 1 (ULift.up e)).symm
      (SSet.δ_naturality_apply q 0 (ULift.up e)).symm (h _ e) (h _ _) (h _ _)
    exact ⟨H, hH, h₀.trans (toFibre_ι _ _ _).symm, h₁.trans
      ((congrArg₂ (· ≫ ·) (functor_map_comp q systemsToCatInfty (ULift.up e) rfl rfl _ _)
        (toFibre_ι _ _ _).symm).trans (Category.assoc _ _ _).symm)⟩
  rintro Q _ _ rfl rfl hQ hv' hw'
  refine ⟨edgeTransport Q.1.system e hQ, ⟨edgeTransport_hom _ e hQ,
    isCoCartesianEdge_edgeTransport _ e hQ r.2 Q.2.preserves (Q.2.obj 0)⟩, ?_, ?_⟩
  · exact (ι₀_edgeTransport _ e hQ).trans
      (partMap_restrict Q.1.system _ hQ (SimplexCategory.δ 1) _ (baseMap_δ e 1) hv' 0).symm
  · have e₁ : partMap (n := ⦋0⦌) ((coCartesianSystems (Δ[0] : SSet.{u})).δ 0 Q).1.system _ hw' 0 =
        partMap Q.1.system _ hQ 1 :=
      partMap_restrict Q.1.system _ hQ (SimplexCategory.δ 0) _ (baseMap_δ e 0) hw' 0
    rw [e₁]
    obtain ⟨f, hf⟩ : ∃ f : (Q.1.obj 0).left ⟶ (Q.1.obj 1).left,
        f = (CatInfty.functor ((Edge.mk Q rfl rfl).map systemsToCatInfty)).hom := ⟨_, rfl⟩
    have key : ι₁ ≫ edgeTransport Q.1.system e hQ = f ≫ partMap Q.1.system (baseMap e) hQ 1 :=
      ι₁_edgeTransport_eq Q.1.system e hQ f fun d x ↦ functor_systemsToCatInfty Q x f hf
    subst hf
    exact key

end InfinityCat.Straightening
