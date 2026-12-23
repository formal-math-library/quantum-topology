import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceVertices

/-!
# Mapping spaces of subcategories of an infinity-category

Let `W` be a set of morphisms of the homotopy category of a quasicategory `X`, closed under
composition.  The simplices of `X` whose edges have their classes in `W` form a quasicategory `X'`.
Its objects are those whose identity is in `W`, and its mapping space from `x` to `y` is the fibre
product of `X(x, y)` with the morphisms from `x` to `y` in `W` over all morphisms from `x` to `y`
in the homotopy category.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Volume I, Chapter 1,
1.2.6; Lurie, *Higher topos theory*, 1.2.11.

## Main definitions

* `InfinityCat.mapSpaceClass x y`: the map from `X(x, y)` to the set of morphisms from `x` to `y` in
  the homotopy category.
* `InfinityCat.edgesIn W`: the edges with class in `W`.

## Main results

* `InfinityCat.quasicategory_edgesIn`
* `InfinityCat.mem_edgeSubcomplex_edgesIn_iff`: the objects.
* `InfinityCat.exists_isPullback_mapSpaceMap`: the mapping spaces.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite SSet
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {X : SSet.{u}}

/-! ### Edges over a set of morphisms of the homotopy category -/

/-- The edges of a simplicial set whose class belongs to the set `W` of morphisms of its homotopy
category. -/
def edgesIn (W : MorphismProperty ((truncation 2).obj X).HomotopyCategory) : Set (X _⦋1⦌) :=
  {e | W (edgeClass (Edge.mk' e))}

variable {W : MorphismProperty ((truncation 2).obj X).HomotopyCategory}

theorem edge_mem_edgesIn_iff {x y : X _⦋0⦌} (e : Edge x y) :
    e.edge ∈ edgesIn W ↔ W (edgeClass e) :=
  Iff.of_eq (congrArg (· ∈ W.toSet) (HomotopyCategory.congr_arrowMk_homMk
    (Edge.mk' e.edge).toTruncated e.toTruncated rfl))

/-- The edges over a set of morphisms closed under composition are closed under composition. -/
theorem mem_edgesIn_of_triangle [W.IsStableUnderComposition] (t : X _⦋2⦌)
    (h₂ : X.δ 2 t ∈ edgesIn W) (h₀ : X.δ 0 t ∈ edgesIn W) : X.δ 1 t ∈ edgesIn W := by
  obtain ⟨a, b, c, e, f, g, τ, rfl⟩ := Edge.CompStruct.exists_of_simplex t
  rw [τ.d₂, edge_mem_edgesIn_iff] at h₂
  rw [τ.d₀, edge_mem_edgesIn_iff] at h₀
  rw [τ.d₁, edge_mem_edgesIn_iff]
  have h : edgeClass e ≫ edgeClass f = edgeClass g :=
    HomotopyCategory.homMk_comp_homMk τ.toTruncated
  rw [← h]
  exact W.comp_mem _ _ h₂ h₀

/-- A set of morphisms closed under composition cuts out a quasicategory. -/
theorem quasicategory_edgesIn [Quasicategory X] [W.IsStableUnderComposition] :
    Quasicategory (edgeSubcomplex X (edgesIn W) : SSet.{u}) :=
  quasicategory_edgeSubcomplex _ mem_edgesIn_of_triangle

/-- Its objects are those with identity in the set. -/
theorem mem_edgeSubcomplex_edgesIn_iff (x : X _⦋0⦌) :
    x ∈ (edgeSubcomplex X (edgesIn W)).obj (op ⦋0⦌) ↔ W (𝟙 (HomotopyCategory.mk x)) := by
  have h : edgeClass (Edge.id x) = 𝟙 _ := HomotopyCategory.homMk_id _
  rw [← h]
  refine Iff.trans ⟨fun h => h (SimplexCategory.σ 0), fun h e => ?_⟩
    (edge_mem_edgesIn_iff (Edge.id x))
  obtain rfl : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
  exact h

/-! ### Maps into the mapping spaces -/

variable {x y : (edgeSubcomplex X (edgesIn W) : SSet.{u}) _⦋0⦌} {A : SSet.{u}}

/-- A family of arrows between objects over `W` lies over `W` when its members do. -/
theorem exists_comp_mapSpaceMap_eq [W.IsStableUnderComposition] [Quasicategory X]
    (g : A ⟶ X.mapSpace x.1 y.1)
    (hg : ∀ a : A _⦋0⦌, W (edgeClass (mapSpace.edge (SSet.const a ≫ g)))) :
    ∃ g' : A ⟶ (edgeSubcomplex X (edgesIn W) : SSet.{u}).mapSpace x y,
      g' ≫ mapSpaceMap (edgeSubcomplex X (edgesIn W)).ι x y = g := by
  have hr : Subcomplex.range (mapSpace.arrows g) ≤ edgeSubcomplex X (edgesIn W) :=
    range_le_edgeSubcomplex _ _ fun v => app_mem_of_homotopy (MappingClass.cylinder g)
      (MappingClass.ι₀_cylinder g) (MappingClass.ι₁_cylinder g) mem_edgesIn_of_triangle
      (v.2, v.1) (x.2 _) (y.2 _) ((congrArg (· ∈ edgesIn W)
        (LanglandsTheory.edge_const_comp g _)).mp ((edge_mem_edgesIn_iff _).2 (hg _)))
  let h := Subcomplex.lift (mapSpace.arrows g) hr
  have hh : h ≫ (edgeSubcomplex X (edgesIn W)).ι = mapSpace.arrows g := Subcomplex.lift_ι _ _
  refine ⟨mapSpace.ofArrows h ?_ ?_, mapSpace.hom_ext ?_⟩
  · rw [← cancel_mono (edgeSubcomplex X (edgesIn W)).ι, Category.assoc, hh,
      mapSpace.lift_const_zero_comp_arrows, const_comp]
    rfl
  · rw [← cancel_mono (edgeSubcomplex X (edgesIn W)).ι, Category.assoc, hh,
      mapSpace.lift_const_one_comp_arrows, const_comp]
    rfl
  · exact (arrows_comp_mapSpaceMap _ _).trans ((congrArg (· ≫ _)
      (mapSpace.arrows_ofArrows h _ _)).trans hh)

/-- The arrows over `W` have their classes in `W`. -/
theorem edgeClass_comp_mapSpaceMap
    (g : Δ[0] ⟶ (edgeSubcomplex X (edgesIn W) : SSet.{u}).mapSpace x y) :
    W (edgeClass (mapSpace.edge (g ≫ mapSpaceMap (edgeSubcomplex X (edgesIn W)).ι x y))) := by
  refine (edge_mem_edgesIn_iff _).1 (edge_mem_of_mem_edgeSubcomplex ?_)
  refine (congrArg (· ∈ (edgeSubcomplex X (edgesIn W)).obj (op ⦋1⦌)) ?_).mpr
    (mapSpace.edge g).edge.2
  exact congrArg (fun h => SSet.yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫ h))
    (arrows_comp_mapSpaceMap _ g)

/-! ### The fibre product -/

/-- The simplices of a simplicial set that a map to a discrete one carries into a subset form the
fibre product with the subset. -/
theorem exists_isPullback_const {A B : SSet.{u}} {S : Type u} (m : A ⟶ B) [Mono m]
    (c : B ⟶ (Functor.const _).obj S) (T : S → Prop)
    (h : ∀ Δ (s : B.obj Δ), T (c.app Δ s) ↔ s ∈ Set.range (m.app Δ)) :
    ∃ p : A ⟶ (Functor.const _).obj {s // T s},
      IsPullback m p c ((Functor.const _).map (↾ Subtype.val)) := by
  let p : A ⟶ (Functor.const _).obj {s // T s} :=
    { app Δ := ↾ fun s => ⟨c.app Δ (m.app Δ s), (h Δ _).2 ⟨s, rfl⟩⟩
      naturality Δ Δ' θ := ConcreteCategory.hom_ext _ _ fun s =>
        Subtype.ext (ConcreteCategory.congr_hom ((m ≫ c).naturality θ) s) }
  refine ⟨p, IsPullback.of_forall_isPullback_app fun Δ => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun s s' h => injective_of_mono (m.app Δ) h.1, fun s f hs => ?_⟩⟩
  obtain ⟨a, ha⟩ := (h Δ s).1 ((congrArg T hs).mpr f.2)
  exact ⟨a, ha, Subtype.ext ((congrArg _ ha).trans hs)⟩

variable [Quasicategory X]

/-- The vertices of a simplex of a mapping space have one class. -/
theorem edgeClass_vertex_eq {x y : X _⦋0⦌} {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ X.mapSpace x y)
    (i : Fin (n + 1)) :
    edgeClass (mapSpace.edge (SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ s)) =
      edgeClass (mapSpace.edge (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ s)) := by
  have e : SSet.Edge (X := (Δ[n] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm i) :=
    Edge.mk (stdSimplex.edge n 0 i (Fin.zero_le i))
      (by ext j; fin_cases j; rfl) (by ext j; fin_cases j; rfl)
  exact (LanglandsTheory.homMk_edge_eq_of_edge s e).symm

/-- The map from a mapping space `X(x, y)` to the set of morphisms from `x` to `y` in the homotopy
category.  It sends a simplex to the class of its vertices. -/
noncomputable def mapSpaceClass (x y : X _⦋0⦌) :
    X.mapSpace x y ⟶ (Functor.const _).obj
      (HomotopyCategory.mk (V := (truncation 2).obj X) x ⟶ HomotopyCategory.mk y) where
  app Δ := ↾ fun s =>
    edgeClass (mapSpace.edge (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm s))
  naturality Δ Δ' θ := by
    ext s
    refine Eq.trans ?_ (edgeClass_vertex_eq (n := Δ.unop.len) (SSet.yonedaEquiv.symm s)
      (θ.unop.toOrderHom 0))
    refine congrArg (fun v => edgeClass (mapSpace.edge v)) ?_
    refine (congrArg (SSet.const _ ≫ ·)
      (SSet.yonedaEquiv_symm_naturality_left θ.unop s).symm).trans ?_
    rw [← Category.assoc, const_comp]
    rfl

/-- **The mapping spaces of a subcategory.**  Let `W` be a set of morphisms of the homotopy category
of a quasicategory `X` that is closed under composition, and `X'` the simplicial subset of the
simplices whose edges have their classes in `W`.  For objects `x` and `y` of `X'` the mapping space
`X'(x, y)` is the fibre product of `X(x, y)` with the set of the morphisms from `x` to `y` in `W`
over the set of all morphisms from `x` to `y` in the homotopy category. -/
theorem exists_isPullback_mapSpaceMap [W.IsStableUnderComposition]
    (x y : (edgeSubcomplex X (edgesIn W) : SSet.{u}) _⦋0⦌) :
    ∃ p : (edgeSubcomplex X (edgesIn W) : SSet.{u}).mapSpace x y ⟶
        (Functor.const _).obj {f : HomotopyCategory.mk (V := (truncation 2).obj X) x.1 ⟶
          HomotopyCategory.mk y.1 // W f},
      IsPullback (mapSpaceMap (edgeSubcomplex X (edgesIn W)).ι x y) p (mapSpaceClass x.1 y.1)
        ((Functor.const _).map (↾ Subtype.val)) := by
  let ι := (edgeSubcomplex X (edgesIn W)).ι
  let m : (edgeSubcomplex X (edgesIn W) : SSet.{u}).mapSpace x y ⟶ X.mapSpace x.1 y.1 :=
    mapSpaceMap ι x y
  have hm : Mono m := ⟨fun g g' h => mapSpace.hom_ext (by
    rw [← cancel_mono ι, ← arrows_comp_mapSpaceMap, ← arrows_comp_mapSpaceMap]
    exact congrArg mapSpace.arrows h)⟩
  refine exists_isPullback_const m (mapSpaceClass x.1 y.1) (fun f => W f)
    fun Δ s => ⟨fun hs => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := exists_comp_mapSpaceMap_eq (W := W) (x := x) (y := y)
      (SSet.yonedaEquiv.symm s) fun a => by
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
        exact (congrArg (fun f => W f) (edgeClass_vertex_eq (SSet.yonedaEquiv.symm s) i)).mpr hs
    exact ⟨SSet.yonedaEquiv g, (SSet.yonedaEquiv_comp g m).symm.trans
      ((congrArg SSet.yonedaEquiv hg).trans (SSet.yonedaEquiv.apply_symm_apply s))⟩
  · rintro ⟨a, rfl⟩
    refine (congrArg (fun g => W (edgeClass (mapSpace.edge g))) ?_).mp
      (edgeClass_comp_mapSpaceMap (W := W) (x := x) (y := y)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm a))
    exact (Category.assoc _ _ _).trans
      (congrArg (SSet.const _ ≫ ·) (SSet.yonedaEquiv_symm_comp a m))

end InfinityCat
