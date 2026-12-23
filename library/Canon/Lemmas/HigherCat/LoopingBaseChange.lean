import Canon.Lemmas.HigherCat.LoopingComponentwise
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Changing the base object of a looping along a null-homotopic loop

Along a path between two objects the loopings at them are identified by the loopings of the
space of paths.  When the path maps to a loop that is homotopic, relative to its ends, to the
constant one, two loops at the two objects over cells in one component have images in one
component of the looping at the common image.

## Main definitions and results

* `HigherCat.NUpleSimplicialSpace.pathUple X`: the paths in the levels of `X`.
* `HigherCat.pathSpace.exists_square`: a loop in a contractible Kan complex bounds a square
  constant on the other three sides.
* `HigherCat.NUpleSimplicialSpace.mapπ₀_iteratedLoopingMap_eq`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

/-- In a contractible Kan complex a loop at a vertex is joined to the constant one by a path of
loops at that vertex. -/
theorem pathSpace.exists_square {Z : SSet.{u}} [SSet.KanComplex Z]
    (hZ : IsWeakEquivalence (toUnit Z)) (y : Δ[0] ⟶ Z) (δ : Δ[0] ⟶ pathSpace Z)
    (hδ : ∀ i, δ ≫ pathSpace.ev Z i = y) :
    ∃ Γ : Δ[0] ⟶ pathSpace (pathSpace Z),
      Γ ≫ pathSpace.ev (pathSpace Z) 0 = δ ∧
      Γ ≫ pathSpace.ev (pathSpace Z) 1 = y ≫ pathSpace.const Z ∧
      ∀ i, Γ ≫ (ihom Δ[1]).map (pathSpace.ev Z i) = y ≫ pathSpace.const Z := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (𝟙_ SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) isTerminalTensorUnit).2 inferInstance
  have : SSet.KanComplex (hoPullback y y) := kanComplex_hoPullback y y
  let a : Δ[0] ⟶ hoPullback y y := hoPullback.mk (𝟙 _) (𝟙 _) δ
    (by rw [hδ, Category.id_comp]) (by rw [hδ, Category.id_comp])
  let b : Δ[0] ⟶ hoPullback y y := hoPullback.mk (𝟙 _) (𝟙 _) (y ≫ pathSpace.const Z)
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp])
  let m : hoPullback y y ⟶ hoPullback (toUnit (Δ[0] : SSet.{u})) (toUnit Δ[0]) :=
    hoPullback.map (𝟙 _) (𝟙 _) (toUnit Z) (toUnit_unique _ _) (toUnit_unique _ _)
  have hm : IsWeakEquivalence m := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) hZ _ _
  have hab : a ≫ m = b ≫ m := hoPullback.hom_ext
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (MonoidalClosed.uncurry_injective (toUnit_unique _ _))
  have hπ : SSet.π₀.mk (SSet.yonedaEquiv a) = SSet.π₀.mk (SSet.yonedaEquiv b) :=
    hm.bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hab])
  obtain ⟨p, hp₀, hp₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2
    (nonempty_edge_of_π₀_mk_eq _ hπ)
  have hcst : ∀ c : Δ[0] ⟶ hoPullback y y, SSet.const (SSet.yonedaEquiv c) = c := fun c => by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [hcst] at hp₀ hp₁
  refine ⟨p ≫ (ihom Δ[1]).map (hoPullback.path y y), ?_, ?_, fun i => ?_⟩
  · rw [Category.assoc, pathSpace.map_ev, reassoc_of% hp₀, hoPullback.mk_path]
  · rw [Category.assoc, pathSpace.map_ev, reassoc_of% hp₁, hoPullback.mk_path]
  · have hy : ∀ f : hoPullback y y ⟶ Δ[0],
        (p ≫ (ihom Δ[1]).map f) ≫ (ihom Δ[1]).map y = y ≫ pathSpace.const Z := fun f => by
      rw [show p ≫ (ihom Δ[1]).map f = pathSpace.const Δ[0] from
        MonoidalClosed.uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
        pathSpace.const_map]
    have key : hoPullback.path y y ≫ pathSpace.ev Z i = hoPullback.fst y y ≫ y := by
      fin_cases i
      · exact (hoPullback.condition₀ y y).symm
      · exact (hoPullback.condition₁ y y).symm.trans
          (congrArg (· ≫ y) (hoPullback.snd_eq_fst_of_point y y))
    rw [Category.assoc, ← Functor.map_comp, key, Functor.map_comp, ← Category.assoc]
    exact hy _

namespace NUpleSimplicialSpace

variable {N n k : ℕ}

/-- The paths in the levels of an n-uple simplicial space. -/
noncomputable def pathUple (X : NUpleSimplicialSpace.{u} N) : NUpleSimplicialSpace.{u} N :=
  X ⋙ ihom Δ[1]

/-- Evaluation of paths at an end. -/
noncomputable def pathUple.ev (X : NUpleSimplicialSpace.{u} N) (i : Fin 2) : pathUple X ⟶ X where
  app M := pathSpace.ev (X.obj M) i
  naturality _ _ φ := pathSpace.map_ev (X.map φ) i

/-- The constant paths. -/
noncomputable def pathUple.const (X : NUpleSimplicialSpace.{u} N) : X ⟶ pathUple X where
  app M := pathSpace.const (X.obj M)
  naturality _ _ φ := (pathSpace.const_map (X.map φ)).symm

/-- The map of paths along a map. -/
noncomputable def pathUple.map {X Y : NUpleSimplicialSpace.{u} N} (f : X ⟶ Y) :
    pathUple X ⟶ pathUple Y :=
  Functor.whiskerRight f _

/-- Evaluation of paths is natural. -/
theorem pathUple.map_ev {X Y : NUpleSimplicialSpace.{u} N} (f : X ⟶ Y) (i : Fin 2) :
    pathUple.map f ≫ pathUple.ev Y i = pathUple.ev X i ≫ f :=
  NatTrans.ext (funext fun M => pathSpace.map_ev (f.app M) i)

/-- The ends of a constant path. -/
theorem pathUple.const_ev (X : NUpleSimplicialSpace.{u} N) (i : Fin 2) :
    pathUple.const X ≫ pathUple.ev X i = 𝟙 X :=
  NatTrans.ext (funext fun M => pathSpace.const_ev (X.obj M) i)

/-- The levels of the paths in Kan complexes are Kan complexes. -/
theorem kanComplex_pathUple {X : NUpleSimplicialSpace.{u} N}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (M) : SSet.KanComplex ((pathUple X).obj M) :=
  have := kX M
  kanComplex_pathSpace _

/-- The maps of loopings are bijective on components for levelwise weak equivalences. -/
theorem bijective_mapπ₀_iteratedLoopingMap_ev {X : NUpleSimplicialSpace.{u} (n + k)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (i : Fin 2) {γ : (pathUple X).Obj} {x : X.Obj}
    (h : objMap (pathUple.ev X i) γ = x) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective (SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev X i) h).app K)) :=
  (isWeakEquivalence_iteratedLoopingMap_app k _ h (kanComplex_pathUple kX) kX
    (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) i) K).bijective_mapπ₀

/-- The maps on components of loopings compose. -/
theorem mapπ₀_iteratedLoopingMap_comp {X Y Z : NUpleSimplicialSpace.{u} (n + k)} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h) {x : X.Obj} {y : Y.Obj} {z : Z.Obj}
    (hf : objMap f x = y) (hg : objMap g y = z) (hh : objMap h x = z)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SSet.π₀ ((iteratedLooping k X x).obj K)) :
    SSet.mapπ₀ ((iteratedLoopingMap k g hg).app K)
        (SSet.mapπ₀ ((iteratedLoopingMap k f hf).app K) c) =
      SSet.mapπ₀ ((iteratedLoopingMap k h hh).app K) c := by
  subst hfg
  rw [← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, ← iteratedLoopingMap_comp k f g hf hg hh]

variable {T : NUpleSimplicialSpace.{u} (n + k)} (kT : ∀ M, SSet.KanComplex (T.obj M))

include kT

/-- At a constant path the two evaluations agree on components of loopings. -/
theorem mapπ₀_ev_zero_eq_one_of_const {y : T.Obj} {γ : (pathUple T).Obj}
    (hγ : objMap (pathUple.const T) y = γ) (h : ∀ i, objMap (pathUple.ev T i) γ = y)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SSet.π₀ ((iteratedLooping k (pathUple T) γ).obj K)) :
    SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev T 0) (h 0)).app K) c =
      SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev T 1) (h 1)).app K) c := by
  have hid : ∀ i (d : SSet.π₀ ((iteratedLooping k T y).obj K)),
      SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev T i) (h i)).app K)
        (SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.const T) hγ).app K) d) = d := fun i d => by
    refine (mapπ₀_iteratedLoopingMap_comp (pathUple.const_ev T i) hγ (h i) rfl K d).trans ?_
    exact (congrArg (fun t => SSet.mapπ₀ (t.app K) d) (iteratedLoopingMap_id k T y rfl)).trans
      (SSet.mapπ₀_id_apply d)
  obtain ⟨d, rfl⟩ : ∃ d, SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.const T) hγ).app K) d = c :=
    ⟨_, (bijective_mapπ₀_iteratedLoopingMap_ev kT 0 (h 0) K).1 (hid 0 _)⟩
  rw [hid, hid]

/-- At a loop that bounds a square constant on the other sides, the two evaluations agree on
components of loopings. -/
theorem mapπ₀_ev_zero_eq_one {y : T.Obj} {δ : (pathUple T).Obj}
    (h : ∀ i, objMap (pathUple.ev T i) δ = y) (Γ : (pathUple (pathUple T)).Obj)
    (h₀ : objMap (pathUple.ev (pathUple T) 0) Γ = δ)
    (h₁ : objMap (pathUple.ev (pathUple T) 1) Γ = objMap (pathUple.const T) y)
    (hs : ∀ i, objMap (pathUple.map (pathUple.ev T i)) Γ = objMap (pathUple.const T) y)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (c : SSet.π₀ ((iteratedLooping k (pathUple T) δ).obj K)) :
    SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev T 0) (h 0)).app K) c =
      SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev T 1) (h 1)).app K) c := by
  let γ : (pathUple T).Obj := objMap (pathUple.const T) y
  have hγ : ∀ i, objMap (pathUple.ev T i) γ = y := fun i =>
    (congrArg (fun f => objMap f y) (pathUple.const_ev T i) :)
  obtain ⟨v, rfl⟩ := (bijective_mapπ₀_iteratedLoopingMap_ev
    (kanComplex_pathUple kT) 0 h₀ K).2 c
  have hf : ∀ i, objMap (pathUple.map (pathUple.ev T i) ≫ pathUple.ev T 0) Γ = y := fun i =>
    (congrArg (objMap (pathUple.ev T 0)) (hs i)).trans (hγ 0)
  have hg : ∀ i, objMap (pathUple.map (pathUple.ev T i) ≫ pathUple.ev T 1) Γ = y := fun i =>
    (congrArg (objMap (pathUple.ev T 1)) (hs i)).trans (hγ 1)
  -- the two sides of the square at the end `i`
  have hside : ∀ i,
      SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev T i) (h i)).app K)
        (SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev (pathUple T) 0) h₀).app K) v) =
      SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev T i) (hγ i)).app K)
        (SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev (pathUple T) 1) h₁).app K) v) := fun i => by
    rw [mapπ₀_iteratedLoopingMap_comp (pathUple.map_ev (pathUple.ev T i) 0).symm h₀ (h i) (hf i),
      mapπ₀_iteratedLoopingMap_comp (pathUple.map_ev (pathUple.ev T i) 1).symm h₁ (hγ i) (hg i),
      ← mapπ₀_iteratedLoopingMap_comp rfl (hs i) (hγ 0),
      ← mapπ₀_iteratedLoopingMap_comp rfl (hs i) (hγ 1)]
    exact mapπ₀_ev_zero_eq_one_of_const kT rfl hγ K _
  rw [hside 0, hside 1]
  exact mapπ₀_ev_zero_eq_one_of_const kT rfl hγ K _

/-- Loops at two objects joined by a path, over cells in one component, have images in one
component of the looping at their common image, when the image of the path bounds such a
square. -/
theorem mapπ₀_iteratedLoopingMap_eq {E : NUpleSimplicialSpace.{u} (n + k)}
    (kE : ∀ M, SSet.KanComplex (E.obj M)) (W : E ⟶ T) {K : Fin n → SimplexCategory}
    (hE : ∀ x : E.Obj, Function.Injective (SSet.mapπ₀ (iteratedLooping.toCell k E x K)))
    {x x' : E.Obj} {y : T.Obj} (hx : objMap W x = y) (hx' : objMap W x' = y)
    (c : (pathUple E).Obj) (hc₀ : objMap (pathUple.ev E 0) c = x)
    (hc₁ : objMap (pathUple.ev E 1) c = x') (Γ : (pathUple (pathUple T)).Obj)
    (h₀ : objMap (pathUple.ev (pathUple T) 0) Γ = objMap (pathUple.map W) c)
    (h₁ : objMap (pathUple.ev (pathUple T) 1) Γ = objMap (pathUple.const T) y)
    (hs : ∀ i, objMap (pathUple.map (pathUple.ev T i)) Γ = objMap (pathUple.const T) y)
    (z : SSet.π₀ ((iteratedLooping k E x).obj (op K)))
    (z' : SSet.π₀ ((iteratedLooping k E x').obj (op K)))
    (hz : SSet.mapπ₀ (iteratedLooping.toCell k E x K) z =
      SSet.mapπ₀ (iteratedLooping.toCell k E x' K) z') :
    SSet.mapπ₀ ((iteratedLoopingMap k W hx).app (op K)) z =
      SSet.mapπ₀ ((iteratedLoopingMap k W hx').app (op K)) z' := by
  obtain ⟨v, rfl⟩ := (bijective_mapπ₀_iteratedLoopingMap_ev kE 0 hc₀ (op K)).2 z
  have hcell : ∀ i {x₁ : E.Obj} (h : objMap (pathUple.ev E i) c = x₁),
      SSet.mapπ₀ (iteratedLooping.toCell k E x₁ K)
          (SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev E i) h).app (op K)) v) =
        SSet.mapπ₀ (pathSpace.ev (E.obj (op (loopIndex k K))) i)
          (SSet.mapπ₀ (iteratedLooping.toCell k (pathUple E) c K) v) := fun i x₁ h => by
    rw [← SSet.mapπ₀_comp_apply, iteratedLoopingMap_app_comp_toCell, SSet.mapπ₀_comp_apply]
    rfl
  have hev : ∀ (Z : SSet.{u}) (d : SSet.π₀ (pathSpace Z)),
      SSet.mapπ₀ (pathSpace.ev Z 0) d = SSet.mapπ₀ (pathSpace.ev Z 1) d := fun Z d => by
    obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d
    have he : ∀ i, SSet.yonedaEquiv.symm d ≫ pathSpace.ev Z i =
        SSet.const ((pathSpace.ev Z i).app (op ⦋0⦌) d) := fun i =>
      (yonedaEquiv_symm_comp d _).trans (SSet.yonedaEquiv_symm_zero _)
    obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
    exact SSet.π₀.sound e
  obtain rfl : z' = SSet.mapπ₀ ((iteratedLoopingMap k (pathUple.ev E 1) hc₁).app (op K)) v :=
    hE x' (hz.symm.trans ((hcell 0 hc₀).trans ((hev _ _).trans (hcell 1 hc₁).symm)))
  let δ : (pathUple T).Obj := objMap (pathUple.map W) c
  have hδ : ∀ i, objMap (pathUple.map W ≫ pathUple.ev T i) c = y := by
    intro i
    refine (congrArg (fun f => objMap f c) (pathUple.map_ev W i)).trans ?_
    fin_cases i
    · exact (congrArg (objMap W) hc₀).trans hx
    · exact (congrArg (objMap W) hc₁).trans hx'
  rw [mapπ₀_iteratedLoopingMap_comp (pathUple.map_ev W 0).symm hc₀ hx (hδ 0),
    mapπ₀_iteratedLoopingMap_comp (pathUple.map_ev W 1).symm hc₁ hx' (hδ 1),
    ← mapπ₀_iteratedLoopingMap_comp rfl (rfl : objMap (pathUple.map W) c = δ) (hδ 0),
    ← mapπ₀_iteratedLoopingMap_comp rfl (rfl : objMap (pathUple.map W) c = δ) (hδ 1)]
  exact mapπ₀_ev_zero_eq_one kT hδ Γ h₀ h₁ hs (op K) _

end NUpleSimplicialSpace

end HigherCat
