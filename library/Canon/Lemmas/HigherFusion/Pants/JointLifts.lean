/-
Morphisms of homotopy categories that are lifted in pairs.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Morphisms that are lifted in pairs

Let `p : K ⟶ L` and `q : K ⟶ M` be maps of simplicial sets such that certain edges of `L`, together
with a vertex of `M`, come from an edge of `K`, in one way up to edges over constant ones. If these
edges are enough for a functor `v` on the homotopy category of `L`, then every morphism of `L`,
together with an identity of `M`, comes from a morphism of `K`, as far as `v` is concerned.

* `HigherFusion.Pants.hoVertex x`, `HigherFusion.Pants.hoHom e`: objects and morphisms of homotopy
  categories.
* `HigherFusion.Pants.full_of_lifts`: functors that lift pairs of morphisms.
-/

universe u v w v' w'

open CategoryTheory Simplicial Opposite

noncomputable section

namespace HigherFusion.Pants

variable {K L M : SSet.{u}}

/-- The object of a vertex. -/
def hoVertex (x : K _⦋0⦌) : SSet.hoFunctor.obj K :=
  SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj K) x

/-- The morphism of an edge. -/
def hoHom {x y : K _⦋0⦌} (e : SSet.Edge x y) : hoVertex x ⟶ hoVertex y :=
  SSet.Truncated.HomotopyCategory.homMk e.toTruncated

/-- The map of homotopy categories. -/
abbrev hoMap (p : K ⟶ L) : SSet.hoFunctor.obj K ⥤ SSet.hoFunctor.obj L :=
  (SSet.hoFunctor.map p).toFunctor

theorem hoVertex_injective : Function.Injective (hoVertex : K _⦋0⦌ → _) := fun _ _ h =>
  congrArg (fun z : ((SSet.truncation 2).obj K).HomotopyCategory => z.as.as) h

theorem hoVertex_surjective : Function.Surjective (hoVertex : K _⦋0⦌ → _) :=
  SSet.Truncated.HomotopyCategory.mk_surjective

theorem hoMap_hoHom (p : K ⟶ L) {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    (hoMap p).map (hoHom e) = hoHom (e.map p) :=
  SSet.Truncated.mapHomotopyCategory_homMk _ _

theorem eq_of_edge {x y : K _⦋0⦌} {e : SSet.Edge x y} (h : e.edge = K.σ 0 x) : x = y :=
  ((congrArg (K.δ 0) h).trans (SSet.Edge.id x).tgt_eq).symm.trans e.tgt_eq

/-- Constant edges are identities. -/
theorem hoHom_eq_eqToHom {x y : K _⦋0⦌} {e : SSet.Edge x y} (h : e.edge = K.σ 0 x) :
    hoHom e = eqToHom (congrArg hoVertex (eq_of_edge h)) := by
  obtain rfl := eq_of_edge h
  obtain rfl : e = .id x := SSet.Edge.ext h
  exact SSet.Truncated.HomotopyCategory.homMk_id _

/-- Edges that differ by constant ones are the same morphism. -/
theorem hoHom_comp_comp {x y x' y' : K _⦋0⦌} {a : SSet.Edge x x'} {t : SSet.Edge x' y'}
    {b : SSet.Edge y' y} {e : SSet.Edge x y} (ha : a.edge = K.σ 0 x) (hb : b.edge = K.σ 0 y')
    (h : t.edge = e.edge) : hoHom a ≫ hoHom t ≫ hoHom b = hoHom e := by
  rw [hoHom_eq_eqToHom ha, hoHom_eq_eqToHom hb]
  obtain rfl := eq_of_edge ha
  obtain rfl := eq_of_edge hb
  obtain rfl : t = e := SSet.Edge.ext h
  simp

/-- Isomorphisms of functors on a homotopy category, from their values at the vertices. -/
def hoIso {C : Type w} [Category.{v} C] {F G : SSet.hoFunctor.obj K ⥤ C}
    (i : ∀ x, F.obj (hoVertex x) ≅ G.obj (hoVertex x))
    (h : ∀ {x y : K _⦋0⦌} (e : SSet.Edge x y),
      F.map (hoHom e) ≫ (i y).hom = (i x).hom ≫ G.map (hoHom e)) : F ≅ G :=
  SSet.Truncated.HomotopyCategory.mkNatIso i fun _ _ e => h (SSet.Edge.ofTruncated e)

variable (p : K ⟶ L) (q : K ⟶ M) (S : Set (L _⦋1⦌))

/-- The edges in `S` are lifted together with the vertices of `M`, in one way up to constant edges.
-/
structure LiftsEdges : Prop where
  exists_edge {s : L _⦋1⦌} (hs : s ∈ S) (y : M _⦋0⦌) :
    ∃ t : K _⦋1⦌, p.app _ t = s ∧ q.app _ t = M.σ 0 y
  exists_constant {x y : K _⦋0⦌} (hp : p.app _ x = p.app _ y) (hq : q.app _ x = q.app _ y) :
    ∃ e : SSet.Edge x y, p.app _ e.edge = L.σ 0 (p.app _ x) ∧ q.app _ e.edge = M.σ 0 (q.app _ x)
  σ_mem x : L.σ 0 x ∈ S

namespace LiftsEdges

variable {p q S} (h : LiftsEdges p q S)

include h

theorem exists_vertex (x : L _⦋0⦌) (y : M _⦋0⦌) : ∃ z : K _⦋0⦌, p.app _ z = x ∧ q.app _ z = y := by
  obtain ⟨t, ht, ht'⟩ := h.exists_edge (h.σ_mem x) y
  refine ⟨K.δ 1 t, ?_, ?_⟩
  · exact (NatTrans.naturality_apply p _ t).trans
      ((congrArg (L.δ 1) ht).trans (SSet.Edge.id x).src_eq)
  · exact (NatTrans.naturality_apply q _ t).trans
      ((congrArg (M.δ 1) ht').trans (SSet.Edge.id y).src_eq)

/-- Edges in `S` are lifted as morphisms with given ends. -/
theorem exists_hom {x y : K _⦋0⦌} {e : SSet.Edge (p.app _ x) (p.app _ y)} (he : e.edge ∈ S)
    (hq : q.app _ x = q.app _ y) : ∃ t : hoVertex x ⟶ hoVertex y, (hoMap p).map t = hoHom e ∧
      (hoMap q).map t = eqToHom (congrArg hoVertex hq) := by
  obtain ⟨t, ht, ht'⟩ := h.exists_edge he (q.app _ x)
  have h₁ : p.app _ x = p.app _ (K.δ 1 t) :=
    e.src_eq.symm.trans ((congrArg (L.δ 1) ht.symm).trans (NatTrans.naturality_apply p _ t).symm)
  have h₀ : p.app _ (K.δ 0 t) = p.app _ y :=
    (NatTrans.naturality_apply p _ t).trans ((congrArg (L.δ 0) ht).trans e.tgt_eq)
  have h₁' : q.app _ x = q.app _ (K.δ 1 t) := (SSet.Edge.id (q.app _ x)).src_eq.symm.trans
    ((congrArg (M.δ 1) ht'.symm).trans (NatTrans.naturality_apply q _ t).symm)
  have h₀' : q.app _ (K.δ 0 t) = q.app _ y := (NatTrans.naturality_apply q _ t).trans
    ((congrArg (M.δ 0) ht').trans ((SSet.Edge.id (q.app _ x)).tgt_eq.trans hq))
  obtain ⟨a, ha, ha'⟩ := h.exists_constant h₁ h₁'
  obtain ⟨b, hb, hb'⟩ := h.exists_constant h₀ h₀'
  refine ⟨hoHom a ≫ hoHom (SSet.Edge.mk' t) ≫ hoHom b, ?_, ?_⟩
  · exact ((hoMap p).map_comp _ _).trans ((congrArg _ ((hoMap p).map_comp _ _)).trans
      (hoHom_comp_comp (a := a.map p) (t := (SSet.Edge.mk' t).map p) (b := b.map p) ha hb ht))
  · refine ((hoMap q).map_comp _ _).trans ((congrArg _ ((hoMap q).map_comp _ _)).trans
      ((hoHom_comp_comp (a := a.map q) (t := (SSet.Edge.mk' t).map q) (b := b.map q)
        (e := (SSet.Edge.id (q.app _ x)).ofEq rfl hq) ha' hb' ht').trans (hoHom_eq_eqToHom rfl)))

variable {B : Type w} [Category.{v} B] (V : SSet.hoFunctor.obj L ⥤ B)
  (hV : ∀ {x y : L _⦋0⦌} (e : SSet.Edge x y),
    ∃ (z : L _⦋0⦌) (g : SSet.Edge x z) (g' : SSet.Edge z y),
    g.edge ∈ S ∧ g'.edge ∈ S ∧ V.map (hoHom g) ≫ V.map (hoHom g') = V.map (hoHom e))

include hV

/-- **Morphisms are lifted together with identities**, if the edges in `S` suffice. -/
theorem exists_map {x y : K _⦋0⦌} (hq : q.app _ x = q.app _ y)
    (u : hoVertex (p.app _ x) ⟶ hoVertex (p.app _ y)) : ∃ t : hoVertex x ⟶ hoVertex y,
      V.map ((hoMap p).map t) = V.map u ∧ (hoMap q).map t = eqToHom (congrArg hoVertex hq) := by
  let W : MorphismProperty ((SSet.truncation 2).obj L).HomotopyCategory := fun X Y u =>
    ∀ (x y : K _⦋0⦌) (hX : hoVertex (p.app _ x) = X) (hY : hoVertex (p.app _ y) = Y)
      (hq : q.app _ x = q.app _ y), ∃ t : hoVertex x ⟶ hoVertex y,
        V.map ((hoMap p).map t) = V.map (eqToHom hX ≫ u ≫ eqToHom hY.symm) ∧
          (hoMap q).map t = eqToHom (congrArg hoVertex hq)
  have : W.IsMultiplicative :=
    { id_mem := fun X x y hX hY hq => by
        subst hX
        obtain ⟨t, ht, ht'⟩ := h.exists_hom (e := (SSet.Edge.id (p.app _ x)).ofEq rfl
          (hoVertex_injective hY).symm) (h.σ_mem _) hq
        refine ⟨t, congrArg V.map (ht.trans ((hoHom_eq_eqToHom rfl).trans ?_)), ht'⟩
        exact ((Category.id_comp _).trans (Category.id_comp _)).symm
      comp_mem := fun {X Y Z} u u' hu hu' x y hX hZ hq => by
        obtain ⟨y', rfl⟩ := hoVertex_surjective Y
        obtain ⟨z, rfl, hz⟩ := h.exists_vertex y' (q.app _ x)
        obtain ⟨t, ht, ht'⟩ := hu x z hX rfl hz.symm
        obtain ⟨r, hr, hr'⟩ := hu' z y rfl hZ (hz.trans hq)
        refine ⟨t ≫ r, (congrArg V.map ((hoMap p).map_comp t r)).trans ((V.map_comp _ _).trans
          ((congrArg₂ (· ≫ ·) ht hr).trans ((V.map_comp _ _).symm.trans (congrArg V.map ?_)))),
          ((hoMap q).map_comp t r).trans ((congrArg₂ (· ≫ ·) ht' hr').trans (eqToHom_trans _ _))⟩
        have {a b c d e : SSet.hoFunctor.obj L} (i : a ⟶ b) (v : b ⟶ c) (v' : c ⟶ d) (j : d ⟶ e) :
            (i ≫ v ≫ 𝟙 c) ≫ 𝟙 c ≫ v' ≫ j = i ≫ (v ≫ v') ≫ j := by simp
        exact this _ _ _ _ }
  have hW : W = ⊤ := SSet.Truncated.HomotopyCategory.morphismProperty_eq_top fun {x' y'} e x y
    hx hy hq => by
    obtain rfl := hoVertex_injective (K := L) hx
    obtain rfl := hoVertex_injective (K := L) hy
    obtain ⟨z', g, g', hg, hg', H⟩ := hV (SSet.Edge.ofTruncated e)
    obtain ⟨z, rfl, hz⟩ := h.exists_vertex z' (q.app _ x)
    obtain ⟨t, ht, ht'⟩ := h.exists_hom hg hz.symm
    obtain ⟨r, hr, hr'⟩ := h.exists_hom hg' (hz.trans hq)
    refine ⟨t ≫ r, (congrArg V.map ((hoMap p).map_comp t r)).trans ((V.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (congrArg V.map ht) (congrArg V.map hr)).trans
        (H.trans (congrArg V.map ?_)))),
      ((hoMap q).map_comp t r).trans ((congrArg₂ (· ≫ ·) ht' hr').trans (eqToHom_trans _ _))⟩
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h' : W u := by
    rw [hW]
    trivial
  obtain ⟨t, ht, ht'⟩ := h' x y rfl rfl hq
  exact ⟨t, ht.trans (congrArg _ ((Category.id_comp _).trans (Category.comp_id _))), ht'⟩

end LiftsEdges

variable {p q S} {T : Set (M _⦋1⦌)} {B : Type w} [Category.{v} B] {B' : Type w'} [Category.{v'} B']
  (V : SSet.hoFunctor.obj L ⥤ B) (V' : SSet.hoFunctor.obj M ⥤ B')

/-- **Pairs of morphisms are lifted**: labels of two parts are pairs of labels. -/
theorem full_of_lifts [V.Full] [V'.Full] (h : LiftsEdges p q S) (h' : LiftsEdges q p T)
    (hV : ∀ {x y : L _⦋0⦌} (e : SSet.Edge x y),
      ∃ (z : L _⦋0⦌) (g : SSet.Edge x z) (g' : SSet.Edge z y),
      g.edge ∈ S ∧ g'.edge ∈ S ∧ V.map (hoHom g) ≫ V.map (hoHom g') = V.map (hoHom e))
    (hV' : ∀ {x y : M _⦋0⦌} (e : SSet.Edge x y),
      ∃ (z : M _⦋0⦌) (g : SSet.Edge x z) (g' : SSet.Edge z y),
      g.edge ∈ T ∧ g'.edge ∈ T ∧ V'.map (hoHom g) ≫ V'.map (hoHom g') = V'.map (hoHom e)) :
    ((hoMap p ⋙ V).prod' (hoMap q ⋙ V')).Full where
  map_surjective {X Y} g := by
    obtain ⟨x, rfl⟩ := hoVertex_surjective X
    obtain ⟨y, rfl⟩ := hoVertex_surjective Y
    obtain ⟨z, hz, hz'⟩ := h.exists_vertex (p.app _ y) (q.app _ x)
    obtain ⟨u, hu⟩ := V.map_surjective (X := hoVertex (p.app _ x)) (Y := hoVertex (p.app _ y)) g.1
    obtain ⟨u', hu'⟩ := V'.map_surjective (X := hoVertex (q.app _ x))
      (Y := hoVertex (q.app _ y)) g.2
    obtain ⟨t, ht, ht'⟩ := h.exists_map V hV hz'.symm (u ≫ eqToHom (congrArg hoVertex hz.symm))
    obtain ⟨r, hr, hr'⟩ := h'.exists_map V' hV' hz (eqToHom (congrArg hoVertex hz') ≫ u')
    refine ⟨t ≫ r, Prod.ext ?_ ?_⟩
    · refine ((hoMap p ⋙ V).map_comp t r).trans ((congrArg₂ (· ≫ ·) ht (congrArg V.map hr')).trans
        ((V.map_comp _ _).symm.trans ((congrArg V.map ?_).trans hu)))
      have {a b c : SSet.hoFunctor.obj L} (u : a ⟶ b) (i : b = c) (j : c = b) :
          (u ≫ eqToHom i) ≫ eqToHom j = u := by simp
      exact this _ _ _
    · refine ((hoMap q ⋙ V').map_comp t r).trans ((congrArg₂ (· ≫ ·) (congrArg V'.map ht') hr).trans
        ((V'.map_comp _ _).symm.trans ((congrArg V'.map ?_).trans hu')))
      have {a b c : SSet.hoFunctor.obj M} (u : a ⟶ b) (i : a = c) (j : c = a) :
          eqToHom i ≫ eqToHom j ≫ u = u := by simp
      exact this _ _ _

/-- Pairs of objects are lifted. -/
theorem essSurj_of_lifts [V.EssSurj] [V'.EssSurj] (h : LiftsEdges p q S) :
    ((hoMap p ⋙ V).prod' (hoMap q ⋙ V')).EssSurj where
  mem_essImage b := by
    obtain ⟨x, hx⟩ := hoVertex_surjective (V.objPreimage b.1)
    obtain ⟨y, hy⟩ := hoVertex_surjective (V'.objPreimage b.2)
    obtain ⟨z, rfl, rfl⟩ := h.exists_vertex x y
    exact ⟨hoVertex z, ⟨Iso.prod (V.mapIso (eqToIso hx) ≪≫ V.objObjPreimageIso b.1)
      (V'.mapIso (eqToIso hy) ≪≫ V'.objObjPreimageIso b.2)⟩⟩

end HigherFusion.Pants

end
