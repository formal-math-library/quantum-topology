import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.NoAdjointGenerator
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# Maps into nerves from functors out of the homotopy category

Let `R` be a 1-fold Segal space and `C` a category whose only isomorphisms are identities. A
functor from the homotopy category of `R` to `C` sends edges joined by a path to one arrow, since
the two ends of a space of paths induce functors that agree after it, and so it is read off a map
from `R` to the nerve of `C` with discrete levels.

## Main results

* `HigherFusion.map_levelPathsEv_comp_eq`: the ends of paths agree after such a functor.
* `HigherFusion.exists_natTrans_of_hoCat_functor`: the map into the nerve, with its values at
  edges.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat HigherCat.NUpleSimplicialSpace

variable {C : Type u} [Category.{u} C]
  (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)

include hC

/-- Composing with isomorphisms at both ends changes nothing up to equality of the ends. -/
theorem heq_isIso_comp_comp {a a' b b' : C} (u : a ⟶ a') [IsIso u] (m : a' ⟶ b') (v : b' ⟶ b)
    [IsIso v] : HEq (u ≫ m ≫ v) m := by
  obtain ⟨rfl, rfl⟩ := hC _ _ u inferInstance
  obtain ⟨rfl, rfl⟩ := hC _ _ v inferInstance
  simp

omit hC

/-! ### Paths in the levels -/

variable (R : NUpleSimplicialSpace.{u} 1)

/-- The paths in the levels. -/
noncomputable abbrev levelPathSpace : NUpleSimplicialSpace.{u} 1 := R ⋙ ihom (Δ[1] : SSet.{u})

/-- The paths evaluated at an end. -/
noncomputable def levelPathsEv (i : Fin 2) : levelPathSpace R ⟶ R where
  app K := pathSpace.ev (R.obj K) i
  naturality _ _ _ := pathSpace.map_ev _ i

/-- The constant paths in the levels. -/
noncomputable def levelPathsConst : R ⟶ levelPathSpace R where
  app K := pathSpace.const (R.obj K)
  naturality _ _ _ := (pathSpace.const_map _).symm

/-- The ends of constant paths. -/
theorem levelPathsConst_ev (i : Fin 2) : levelPathsConst R ≫ levelPathsEv R i = 𝟙 R :=
  NatTrans.ext (funext fun _ => pathSpace.const_ev _ i)

variable {R}
variable (hR : IsNFoldSegal R)

include hR

/-- The levels of a 1-fold Segal space are Kan complexes. -/
theorem kanComplex_obj_of_isNFoldSegal (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (R.obj K) :=
  IsNUpleSegal.kanComplex_obj hR.1 0 K.unop

/-- The paths in a Segal space form a Segal space. -/
theorem isSegalSpace_zeroSlice_levelPathSpace : IsSegalSpace (levelPathSpace R).zeroSlice := by
  have h : IsSegalSpace R.zeroSlice := slice_first_eq_zeroSlice R ▸ hR.1 0 (zeroIndex 1)
  have hP : ∀ K, SSet.KanComplex ((levelPathSpace R).obj K) := fun K => by
    have := kanComplex_obj_of_isNFoldSegal hR K
    exact kanComplex_pathSpace _
  exact (isSegalSpace_iff_of_isWeakEquivalence (Functor.whiskerRight
    (curryMap (levelPathsEv R 0)) ((evaluation _ _).obj (op (zeroIndex 0))))
    (fun _ => isWeakEquivalence_pathSpace_ev _ 0) (fun _ => hP _)
    fun _ => kanComplex_obj_of_isNFoldSegal hR _).2 h

/-- A path is isomorphic to the constant path at its start. -/
theorem nonempty_iso_levelPathsConst (p : (levelPathSpace R).Obj) :
    Nonempty (hoCat.mk p ≅
      hoCat.mk (objMap (levelPathsConst R) (objMap (levelPathsEv R 0) p))) := by
  have := kanComplex_obj_of_isNFoldSegal hR (op (zeroIndex 1))
  let cls : (levelPathSpace R).Obj → Quotient (isIsomorphicSetoid (hoCat (levelPathSpace R))) :=
    fun q => Quotient.mk _ (hoCat.mk q)
  have h : SSet.π₀.mk p =
      SSet.π₀.mk (objMap (levelPathsConst R) (objMap (levelPathsEv R 0) p)) := by
    refine (isWeakEquivalence_pathSpace_ev (R.obj (op (zeroIndex 1))) 0).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (congrArg (fun f => objMap f (objMap (levelPathsEv R 0) p)) (levelPathsConst_ev R 0)).symm
  exact Quotient.exact (congrArg (SSet.π₀.lift cls
    (fun _ _ e => Quotient.sound (hoCat.nonempty_iso_of_edge e))) h)

/-- The arrows between constant paths are classes of constant arrows. -/
theorem exists_map_levelPathsConst_eq {x y : R.Obj}
    (f : hoCat.mk (objMap (levelPathsConst R) x) ⟶ hoCat.mk (objMap (levelPathsConst R) y)) :
    ∃ g : hoCat.mk x ⟶ hoCat.mk y, (hoCat.map (levelPathsConst R)).map g = f := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice_levelPathSpace hR) f
  obtain ⟨c, hc⟩ := (isWeakEquivalence_homSpaceMapOfEq_app (levelPathsConst R)
    (x := x) (x' := y) rfl rfl (kanComplex_obj_of_isNFoldSegal hR)
    (fun K => by
      have := kanComplex_obj_of_isNFoldSegal hR K
      exact kanComplex_pathSpace _)
    (fun _ => isWeakEquivalence_pathSpace_const _) (op (zeroIndex 0))).bijective_mapπ₀.2
      (SSet.π₀.mk a)
  obtain ⟨b, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  exact ⟨hoCat.homMk b, (hoCat.map_map_homMk _ b).trans
    (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hc))⟩

include hC

/-- **The two ends of paths agree after a functor to `C`.** -/
theorem map_levelPathsEv_comp_eq (F : hoCat R ⥤ C) :
    hoCat.map (levelPathsEv R 0) ⋙ F = hoCat.map (levelPathsEv R 1) ⋙ F := by
  let G := fun i => hoCat.map (levelPathsEv R i) ⋙ F
  have hc : ∀ i, hoCat.map (levelPathsConst R) ⋙ G i = F := fun i =>
    (congrArg (· ⋙ F) ((hoCat.map_comp _ _).symm.trans
      ((congrArg hoCat.map (levelPathsConst_ev R i)).trans (hoCat.map_id R)))).trans
        (Functor.id_comp F)
  have hobj : ∀ i p, (G i).obj (hoCat.mk p) = F.obj (hoCat.mk (objMap (levelPathsEv R 0) p)) :=
    fun i p => by
      obtain ⟨φ⟩ := nonempty_iso_levelPathsConst hR p
      exact (hC _ _ ((G i).map φ.hom) inferInstance).1.trans
        (Functor.congr_obj (hc i) (hoCat.mk _))
  refine Functor.hext (fun p => (hobj 0 p.as).trans (hobj 1 p.as).symm) fun p q f => ?_
  obtain ⟨φ⟩ := nonempty_iso_levelPathsConst hR p.as
  obtain ⟨ψ⟩ := nonempty_iso_levelPathsConst hR q.as
  let p' : hoCat (levelPathSpace R) :=
    hoCat.mk (objMap (levelPathsConst R) (objMap (levelPathsEv R 0) p.as))
  let q' : hoCat (levelPathSpace R) :=
    hoCat.mk (objMap (levelPathsConst R) (objMap (levelPathsEv R 0) q.as))
  let φ' : p ≅ p' := φ
  let ψ' : q ≅ q' := ψ
  let f' : p' ⟶ q' := φ'.inv ≫ f ≫ ψ'.hom
  obtain ⟨g, hg⟩ := exists_map_levelPathsConst_eq hR f'
  have key : ∀ i, HEq ((G i).map f) (F.map g) := fun i => by
    have h₁ : HEq ((G i).map f') ((G i).map f) := by
      rw [Functor.map_comp, Functor.map_comp]
      exact heq_isIso_comp_comp hC _ _ _
    refine h₁.symm.trans ?_
    rw [← hg]
    exact Functor.hcongr_hom (hc i) g
  exact (key 0).trans (key 1).symm

omit hC hR

/-! ### Edges -/

open NoAdjointGenerator (toObj objZero_toObj)

variable (F : hoCat R ⥤ C)

/-- The value of a functor at a vertex of level zero. -/
abbrev valueObj (v : (R.zeroSlice _⦋0⦌) _⦋0⦌) : C := F.obj (hoCat.mk (toObj R v))

/-- The value of a functor at an edge. -/
noncomputable def valueHom (e : (R.zeroSlice _⦋1⦌) _⦋0⦌) {v w : (R.zeroSlice _⦋0⦌) _⦋0⦌}
    (hs : edgeSource R.zeroSlice e = v) (ht : edgeTarget R.zeroSlice e = w) :
    valueObj F v ⟶ valueObj F w :=
  F.map (hoCat.homOfEdge e (hs.trans (objZero_toObj R v).symm)
    (ht.trans (objZero_toObj R w).symm))

omit [Category.{u} C] in
/-- The object of a vertex of level zero is determined by it. -/
theorem toObj_objZero (R : NUpleSimplicialSpace.{u} 1) (x : R.Obj) :
    toObj R (R.objZero x) = x := by
  refine (NatTrans.comp_app_apply (R.map _) (R.map _) _ x).symm.trans ?_
  rw [← Functor.map_comp, ← op_comp, hom_zeroIndex_ext (_ ≫ toZero _) (𝟙 _), op_id, R.map_id]
  rfl

/-- The value at an edge, at given objects. -/
theorem valueHom_heq_map (e : (R.zeroSlice _⦋1⦌) _⦋0⦌) {v w : (R.zeroSlice _⦋0⦌) _⦋0⦌}
    (hs : edgeSource R.zeroSlice e = v) (ht : edgeTarget R.zeroSlice e = w) {x y : R.Obj}
    (hs' : edgeSource R.zeroSlice e = R.objZero x) (ht' : edgeTarget R.zeroSlice e = R.objZero y) :
    HEq (valueHom F e hs ht) (F.map (hoCat.homOfEdge e hs' ht')) := by
  obtain rfl : v = R.objZero x := hs.symm.trans hs'
  obtain rfl : w = R.objZero y := ht.symm.trans ht'
  unfold valueHom
  have key : ∀ {x' y' : R.Obj} (_ : x = x') (_ : y = y')
      (k₀ : edgeSource R.zeroSlice e = R.objZero x') (k₁ : edgeTarget R.zeroSlice e = R.objZero y'),
      HEq (F.map (hoCat.homOfEdge e k₀ k₁)) (F.map (hoCat.homOfEdge e hs' ht')) := by
    rintro _ _ rfl rfl _ _
    rfl
  exact key (toObj_objZero R x).symm (toObj_objZero R y).symm _ _

/-- The value at an edge depends on it alone. -/
theorem valueHom_congr {e e' : (R.zeroSlice _⦋1⦌) _⦋0⦌} (h : e = e')
    {v v' w w' : (R.zeroSlice _⦋0⦌) _⦋0⦌} (hs : edgeSource R.zeroSlice e = v)
    (ht : edgeTarget R.zeroSlice e = w) (hs' : edgeSource R.zeroSlice e' = v')
    (ht' : edgeTarget R.zeroSlice e' = w') :
    HEq (valueHom F e hs ht) (valueHom F e' hs' ht') := by
  subst h hs ht hs' ht'
  rfl

/-- The value at a degenerate edge. -/
theorem valueHom_σ (v : (R.zeroSlice _⦋0⦌) _⦋0⦌)
    (hs : edgeSource R.zeroSlice ((R.zeroSlice.σ 0).app (op ⦋0⦌) v) = v)
    (ht : edgeTarget R.zeroSlice ((R.zeroSlice.σ 0).app (op ⦋0⦌) v) = v) :
    valueHom F _ hs ht = 𝟙 _ := by
  unfold valueHom
  rw [hoCat.homOfEdge_σ, F.map_id]

/-- The value at the long edge of a triangle. -/
theorem valueHom_triangle (t : (R.zeroSlice _⦋2⦌) _⦋0⦌) {u v w : (R.zeroSlice _⦋0⦌) _⦋0⦌}
    (hu : triangleVertex R.zeroSlice t 0 = u) (hv : triangleVertex R.zeroSlice t 1 = v)
    (hw : triangleVertex R.zeroSlice t 2 = w) :
    valueHom F ((R.zeroSlice.δ 2).app (op ⦋0⦌) t) ((edgeSource_δ _ t 2).trans hu)
          ((edgeTarget_δ _ t 2).trans hv) ≫
        valueHom F ((R.zeroSlice.δ 0).app (op ⦋0⦌) t) ((edgeSource_δ _ t 0).trans hv)
          ((edgeTarget_δ _ t 0).trans hw) =
      valueHom F ((R.zeroSlice.δ 1).app (op ⦋0⦌) t) ((edgeSource_δ _ t 1).trans hu)
          ((edgeTarget_δ _ t 1).trans hw) := by
  unfold valueHom
  rw [← F.map_comp, hoCat.homOfEdge_comp_of_triangle R t
    (hu.trans (objZero_toObj R u).symm) (hv.trans (objZero_toObj R v).symm)
    (hw.trans (objZero_toObj R w).symm)]

include hC hR

/-- Vertices joined by a path have one value. -/
theorem valueObj_eq_of_edge {v w : (R.zeroSlice _⦋0⦌) _⦋0⦌} (p : SSet.Edge v w) :
    valueObj F v = valueObj F w := by
  have := kanComplex_obj_of_isNFoldSegal hR (op (zeroIndex 1))
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_edge
    (p.map (R.map (Quiver.Hom.op (Y := (consFunctor 0).obj (⦋0⦌, zeroIndex 0))
      (X := zeroIndex 1) fun i => Fin.cases (𝟙 ⦋0⦌) (fun j => j.elim0) i)))
  exact (hC _ _ (F.map i.hom) inferInstance).1

/-- Edges joined by a path have one value. -/
theorem valueHom_heq_of_edge {a b : (R.zeroSlice _⦋1⦌) _⦋0⦌} (p : SSet.Edge a b)
    {v v' w w' : (R.zeroSlice _⦋0⦌) _⦋0⦌} (hs : edgeSource R.zeroSlice a = v)
    (ht : edgeTarget R.zeroSlice a = w) (hs' : edgeSource R.zeroSlice b = v')
    (ht' : edgeTarget R.zeroSlice b = w') :
    HEq (valueHom F a hs ht) (valueHom F b hs' ht') := by
  obtain ⟨q, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge a b).2 ⟨p⟩
  let γ : ((levelPathSpace R).zeroSlice _⦋1⦌) _⦋0⦌ := SSet.yonedaEquiv q
  have e : ∀ (i : Fin 2) (c : (R.zeroSlice _⦋1⦌) _⦋0⦌),
      q ≫ pathSpace.ev (R.zeroSlice _⦋1⦌) i = SSet.const c →
      ((levelPathsEv R i).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) γ = c :=
    fun i c hc => (SSet.yonedaEquiv_comp q (pathSpace.ev (R.zeroSlice _⦋1⦌) i)).symm.trans
      ((congrArg SSet.yonedaEquiv hc).trans (SSet.yonedaEquiv_const _))
  have hγs := (objZero_toObj (levelPathSpace R) (edgeSource _ γ)).symm
  have hγt := (objZero_toObj (levelPathSpace R) (edgeTarget _ γ)).symm
  let φ := fun i : Fin 2 => Functor.whiskerRight (curryMap (levelPathsEv R i))
    ((evaluation _ _).obj (op (zeroIndex 0)))
  have hend : ∀ (i : Fin 2) (x : (levelPathSpace R).Obj),
      ((φ i).app (op ⦋0⦌)).app (op ⦋0⦌) ((levelPathSpace R).objZero x) =
        R.objZero (objMap (levelPathsEv R i) x) := fun i x =>
    congrArg (fun g => g.app (op ⦋0⦌) x)
      ((levelPathsEv R i).naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)
  have himg : ∀ i : Fin 2, ∃ k k', (hoCat.map (levelPathsEv R i)).map
      (hoCat.homOfEdge γ hγs hγt) =
        hoCat.homOfEdge (x := objMap (levelPathsEv R i) (toObj (levelPathSpace R) (edgeSource _ γ)))
          (y := objMap (levelPathsEv R i) (toObj (levelPathSpace R) (edgeTarget _ γ)))
          (((φ i).app (op ⦋1⦌)).app (op ⦋0⦌) γ) k k' := fun i => by
    refine ⟨(edgeSource_map (φ i) γ).trans ((congrArg _ hγs).trans (hend i _)),
      (edgeTarget_map (φ i) γ).trans ((congrArg _ hγt).trans (hend i _)),
      (hoCat.map_map_homMk _ _).trans (congrArg (fun t => hoCat.homMk
        (x := objMap (levelPathsEv R i) (toObj (levelPathSpace R) (edgeSource _ γ)))
        (y := objMap (levelPathsEv R i) (toObj (levelPathSpace R) (edgeTarget _ γ))) t) ?_)⟩
    dsimp only [objMap, homSpaceMap, hoPullbackFunctor.map]
    exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
      (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))
  obtain ⟨s₀, t₀, e₀⟩ := himg 0
  obtain ⟨s₁, t₁, e₁⟩ := himg 1
  have h := Functor.hcongr_hom (map_levelPathsEv_comp_eq hC hR F)
    (hoCat.homOfEdge γ hγs hγt)
  rw [Functor.comp_map, Functor.comp_map, e₀, e₁] at h
  exact ((valueHom_congr F (e 0 a h₀).symm hs ht rfl rfl).trans
    ((valueHom_heq_map F _ rfl rfl s₀ t₀).trans h)).trans
      ((valueHom_heq_map F _ rfl rfl s₁ t₁).symm.trans
        (valueHom_congr F (e 1 b h₁) rfl rfl hs' ht'))

omit hC hR

/-! ### Simplices -/

/-- The vertices of a simplex. -/
abbrev vertexAt {m : SimplexCategory} (v : (R.zeroSlice.obj (op m)) _⦋0⦌) (i : Fin (m.len + 1)) :
    (R.zeroSlice _⦋0⦌) _⦋0⦌ :=
  (R.zeroSlice.map (SimplexCategory.const ⦋0⦌ m i).op).app (op ⦋0⦌) v

/-- An iterated image of a vertex of a level. -/
theorem zeroSlice_map_map {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (v : (R.zeroSlice.obj (op c)) _⦋0⦌) :
    (R.zeroSlice.map f.op).app (op ⦋0⦌) ((R.zeroSlice.map g.op).app (op ⦋0⦌) v) =
      (R.zeroSlice.map (f ≫ g).op).app (op ⦋0⦌) v := by
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]

/-- The source of the edge of a simplex between two of its vertices. -/
theorem edgeSource_mkOfLe {m : ℕ} (v : (R.zeroSlice _⦋m⦌) _⦋0⦌) {i j : Fin (m + 1)} (h : i ≤ j) :
    edgeSource R.zeroSlice
        ((R.zeroSlice.map (SimplexCategory.mkOfLe i j h).op).app (op ⦋0⦌) v) = vertexAt v i :=
  (zeroSlice_map_map _ _ v).trans (congrArg (fun k => (R.zeroSlice.map (Quiver.Hom.op k)).app _ v)
    (SimplexCategory.const_comp _ _ _))

/-- The target of the edge of a simplex between two of its vertices. -/
theorem edgeTarget_mkOfLe {m : ℕ} (v : (R.zeroSlice _⦋m⦌) _⦋0⦌) {i j : Fin (m + 1)} (h : i ≤ j) :
    edgeTarget R.zeroSlice
        ((R.zeroSlice.map (SimplexCategory.mkOfLe i j h).op).app (op ⦋0⦌) v) = vertexAt v j :=
  (zeroSlice_map_map _ _ v).trans (congrArg (fun k => (R.zeroSlice.map (Quiver.Hom.op k)).app _ v)
    (SimplexCategory.const_comp _ _ _))

/-- The value of a functor at a vertex of a level, as a string of arrows. -/
noncomputable def valueString {m : ℕ} (v : (R.zeroSlice _⦋m⦌) _⦋0⦌) : ComposableArrows C m where
  obj i := valueObj F (vertexAt v i)
  map {i j} g := valueHom F ((R.zeroSlice.map (SimplexCategory.mkOfLe i j (leOfHom g)).op).app _ v)
    (edgeSource_mkOfLe v (leOfHom g)) (edgeTarget_mkOfLe v (leOfHom g))
  map_id i := by
    refine eq_of_heq ((valueHom_congr F ?_ _ _ (mapSpace.edgeSource_σ _ _)
      (mapSpace.edgeTarget_σ _ _)).trans (heq_of_eq (valueHom_σ F (vertexAt v i) _ _)))
    refine Eq.trans ?_ (zeroSlice_map_map _ _ v).symm
    refine congrArg (fun k => (R.zeroSlice.map (Quiver.Hom.op k)).app _ v) ?_
    ext k
    fin_cases k <;> rfl
  map_comp {i j k} g g' := by
    let t := (R.zeroSlice.map
      (SimplexCategory.mkOfLeComp i j k (leOfHom g) (leOfHom g')).op).app (op ⦋0⦌) v
    have hv : ∀ (l : Fin 3) (l' : Fin (m + 1)),
        (SimplexCategory.mkOfLeComp i j k (leOfHom g) (leOfHom g')).toOrderHom l = l' →
        triangleVertex R.zeroSlice t l = vertexAt v l' := fun l l' hl => by
      subst hl
      exact (zeroSlice_map_map _ _ v).trans (congrArg
        (fun q => (R.zeroSlice.map (Quiver.Hom.op q)).app _ v) (SimplexCategory.const_comp _ _ _))
    have hδ : ∀ (d : Fin 3) (p q : Fin (m + 1)) (hpq : p ≤ q),
        (SimplexCategory.δ d ≫
          SimplexCategory.mkOfLeComp i j k (leOfHom g) (leOfHom g')) =
          SimplexCategory.mkOfLe p q hpq →
        (R.zeroSlice.δ d).app (op ⦋0⦌) t =
          (R.zeroSlice.map (SimplexCategory.mkOfLe p q hpq).op).app (op ⦋0⦌) v :=
      fun d p q hpq h => (zeroSlice_map_map _ _ v).trans
        (congrArg (fun l => (R.zeroSlice.map (Quiver.Hom.op l)).app _ v) h)
    have h₂ := hδ 2 i j (leOfHom g) (by ext l; fin_cases l <;> rfl)
    have h₀ := hδ 0 j k (leOfHom g') (by ext l; fin_cases l <;> rfl)
    have h₁ := hδ 1 i k (leOfHom (g ≫ g')) (by ext l; fin_cases l <;> rfl)
    refine (eq_of_heq (valueHom_congr F h₁.symm _ _ _ _)).trans
      ((valueHom_triangle F t (hv 0 i rfl) (hv 1 j rfl) (hv 2 k rfl)).symm.trans ?_)
    rw [eq_of_heq (valueHom_congr F h₂ _ _ _ _), eq_of_heq (valueHom_congr F h₀ _ _ _ _)]

/-- The strings are natural in the level. -/
theorem valueString_map {m l : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) (v : (R.zeroSlice _⦋m⦌) _⦋0⦌) :
    valueString F ((R.zeroSlice.map θ.op).app (op ⦋0⦌) v) =
      (nerve C).map θ.op (valueString F v) := by
  have hv : ∀ i, vertexAt ((R.zeroSlice.map θ.op).app (op ⦋0⦌) v) i =
      vertexAt v (θ.toOrderHom i) := fun i => (zeroSlice_map_map _ _ v).trans
    (congrArg (fun q => (R.zeroSlice.map (Quiver.Hom.op q)).app _ v)
      (SimplexCategory.const_comp _ _ _))
  refine CategoryTheory.Functor.hext (fun i => congrArg (valueObj F) (hv i)) fun i j g => ?_
  refine valueHom_congr F ?_ (edgeSource_mkOfLe _ _) (edgeTarget_mkOfLe _ _) (edgeSource_mkOfLe _ _)
    (edgeTarget_mkOfLe _ _)
  refine (zeroSlice_map_map _ _ v).trans
    (congrArg (fun q => (R.zeroSlice.map (Quiver.Hom.op q)).app _ v) ?_)
  ext k
  fin_cases k <;> rfl

include hC hR

/-- Vertices of a level joined by a path have one string. -/
theorem valueString_eq_of_edge {m : ℕ} {v w : (R.zeroSlice _⦋m⦌) _⦋0⦌} (p : SSet.Edge v w) :
    valueString F v = valueString F w :=
  CategoryTheory.Functor.hext (fun _ => valueObj_eq_of_edge hC hR F (p.map _)) fun _ _ _ =>
    valueHom_heq_of_edge hC hR F (p.map _) (edgeSource_mkOfLe _ _) (edgeTarget_mkOfLe _ _)
      (edgeSource_mkOfLe _ _) (edgeTarget_mkOfLe _ _)

/-- **A functor out of the homotopy category gives a map into the nerve**, with its values at the
edges. -/
theorem exists_natTrans_of_hoCat_functor :
    ∃ β : R ⟶ discreteSpace.obj (nerve C),
      ∀ (x y : R.Obj) (e : (R.zeroSlice _⦋1⦌) _⦋0⦌)
        (hs : edgeSource R.zeroSlice e = R.objZero x)
        (ht : edgeTarget R.zeroSlice e = R.objZero y),
        (β.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) e =
          ComposableArrows.mk₁ (F.map (hoCat.homOfEdge e hs ht)) := by
  let t : ∀ k : Fin 1 → SimplexCategory, (consFunctor 0).obj (k 0, zeroIndex 0) ⟶ k :=
    fun _ i => Fin.cases (𝟙 _) (fun j => j.elim0) i
  have ht : ∀ {k l : Fin 1 → SimplexCategory} (θ : l ⟶ k),
      t l ≫ θ = (consFunctor 0).map
        (Prod.mkHom (θ 0) (𝟙 _) : (l 0, zeroIndex 0) ⟶ (k 0, zeroIndex 0)) ≫ t k :=
    fun θ => funext fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact (Category.id_comp (θ 0)).trans (Category.comp_id (θ 0)).symm
  let φ : ∀ K : (Fin 1 → SimplexCategory)ᵒᵖ, SSet.π₀ (R.obj K) →
      (nerve C).obj (op (K.unop 0)) := fun K =>
    SSet.π₀.lift
      (fun w => valueString F (m := (K.unop 0).len) ((R.map (t K.unop).op).app (op ⦋0⦌) w))
      fun _ _ p => valueString_eq_of_edge hC hR F (p.map _)
  refine ⟨{ app := fun K => discreteHomEquiv.symm (φ K), naturality := fun K L f => ?_ },
    fun x y e hs ht' => ?_⟩
  · refine discrete_hom_ext fun w => ?_
    refine (NatTrans.comp_app_apply (R.map f) _ _ w).trans ?_
    refine (discreteHomEquiv_symm_app _ _).trans ?_
    refine Eq.trans ?_ (congrArg ((nerve C).map (f.unop 0).op)
      (discreteHomEquiv_symm_app (φ K) w)).symm
    refine Eq.trans (congrArg (valueString F) ?_)
      (valueString_map F (f.unop 0) ((R.map (t K.unop).op).app (op ⦋0⦌) w))
    have h := congrArg (fun q => (R.map (Quiver.Hom.op q)).app (op ⦋0⦌) w) (ht f.unop)
    simp only [op_comp, Functor.map_comp, NatTrans.comp_app_apply, Quiver.Hom.op_unop] at h
    exact h
  · refine (discreteHomEquiv_symm_app _ _).trans ?_
    have h1 : t ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) = 𝟙 _ := funext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rfl
    refine (congrArg (fun q => valueString F (m := 1)
      ((R.map (Quiver.Hom.op q)).app (op ⦋0⦌) e)) h1).trans ?_
    refine (congrArg (valueString F) (congrArg (fun q => q.app (op ⦋0⦌) e) (R.map_id _))).trans ?_
    have ho : ∀ {v : (R.zeroSlice _⦋0⦌) _⦋0⦌} {x : R.Obj}, v = R.objZero x →
        valueObj F v = F.obj (hoCat.mk x) := fun {v x} h => by
      subst h
      exact congrArg (fun z => F.obj (hoCat.mk z)) (toObj_objZero R x)
    change valueString F (m := 1) e = _
    refine ComposableArrows.ext₁ (ho hs) (ho ht') ?_
    refine (conj_eqToHom_iff_heq _ _ (ho hs) (ho ht')).2 ((valueHom_congr F ?_
      (edgeSource_mkOfLe (m := 1) e _) (edgeTarget_mkOfLe (m := 1) e _) rfl rfl).trans
      (valueHom_heq_map F e rfl rfl hs ht'))
    have h2 : SimplexCategory.mkOfLe (n := 1) 0 1 (Fin.zero_le _) = 𝟙 _ := by
      ext k; fin_cases k <;> rfl
    exact (congrArg (fun q => (R.zeroSlice.map (Quiver.Hom.op q)).app _ _) h2).trans
      (congrArg (fun q : R.zeroSlice _⦋1⦌ ⟶ R.zeroSlice _⦋1⦌ => q.app (op ⦋0⦌) e)
        (R.zeroSlice.map_id (op ⦋1⦌)))

end HigherFusion
