/-
Arrows in one path component of all arrows have isomorphic classes.
-/
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.PathArrow
import Canon.TensorCat.TC.Presentation
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Classes of arrows up to isomorphism of their ends

An arrow with paths `p` and `q` from its two ends is, in the homotopy category, the class of the
arrow with constant paths composed with the two path isomorphisms; and an edge of the space of
all arrows moves an arrow with constant paths to an arrow with paths. So two arrows whose
underlying points lie in one path component are isomorphic as morphisms of the homotopy
category.

## Main results

* `HigherFusion.nonempty_arrowIso_of_π₀_mk_eq`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

namespace ArrowIsoClass

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Every point of the objects of the first direction is an object. -/
theorem exists_objZero_eq (s : (X.zeroSlice _⦋0⦌) _⦋0⦌) : ∃ x : X.Obj, X.objZero x = s := by
  let h : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    Fin.cases (𝟙 ⦋0⦌) fun _ => 𝟙 _
  refine ⟨(X.map h.op).app (op ⦋0⦌) s, ?_⟩
  have e : toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ h = 𝟙 _ := by
    funext j
    induction j using Fin.cases with
    | zero => exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
    | succ j => exact Subsingleton.elim (α := ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌)) _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((X.map_comp h.op (toZero _).op).symm.trans
    ((congrArg (fun u => X.map u.op) e).trans (X.map_id _))) (op ⦋0⦌)) s

/-- The morphism of a point of a space of arrows. -/
abbrev pointHom {x y : X.Obj} (φ : Δ[0] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) :
    hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homMk (SSet.yonedaEquiv φ)

/-- A triangle with paths composes the morphisms of its sides. -/
theorem pointHom_comp {x y z : X.Obj}
    (W : Δ[0] ⟶ compSpace X.zeroSlice (X.objZero x) (X.objZero y) (X.objZero z)) :
    pointHom (W ≫ compSpace.first _ _ _ _) ≫ pointHom (W ≫ compSpace.second _ _ _ _) =
      pointHom (W ≫ compSpace.composite _ _ _ _) := by
  have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z) (SSet.yonedaEquiv W)
  exact (congrArg₂ (· ≫ ·) (congrArg hoCat.homMk (SSet.yonedaEquiv_comp W _))
    (congrArg hoCat.homMk (SSet.yonedaEquiv_comp W _))).trans
      (k.trans (congrArg hoCat.homMk (SSet.yonedaEquiv_comp W _)).symm)

/-- The morphism of an arrow with paths depends only on the arrow and the paths. -/
theorem pointHom_congr {x y : X.Obj} {e e' : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h : e = e')
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (hp' : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e'))
    (hq' : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e')) :
    pointHom (mapSpace.pathPoint X.zeroSlice e p q hp hp₁ hq hq₁) =
      pointHom (mapSpace.pathPoint X.zeroSlice e' p q hp' hp₁ hq' hq₁) := by
  subst h
  rfl

/-- The degenerate arrow on `s` with paths to `x` and `y`. -/
def pathHom {x y : X.Obj} {s : (X.zeroSlice _⦋0⦌) _⦋0⦌} (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const s)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq : intervalVertex 0 ≫ q = SSet.const s)
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) : hoCat.mk x ⟶ hoCat.mk y :=
  pointHom (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) s) p q
    (hp.trans (congrArg SSet.const (mapSpace.edgeSource_σ _ s).symm)) hp₁
    (hq.trans (congrArg SSet.const (mapSpace.edgeTarget_σ _ s).symm)) hq₁)

/-- The vertices of the doubly degenerate triangle on `s`. -/
theorem triangleVertex_σ_σ (s : (X.zeroSlice _⦋0⦌) _⦋0⦌) (j : Fin 3) :
    triangleVertex X.zeroSlice
      ((X.zeroSlice.σ 0).app (op ⦋0⦌) ((X.zeroSlice.σ 0).app (op ⦋0⦌) s)) j =
      s := by
  have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
      SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
    ← op_comp, h, op_id]
  exact types_congr_hom (NatTrans.congr_app (X.zeroSlice.map_id _) (op ⦋0⦌)) s

/-- The path morphisms compose. -/
theorem pathHom_comp {x y z : X.Obj} {s : (X.zeroSlice _⦋0⦌) _⦋0⦌}
    (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const s)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq : intervalVertex 0 ≫ q = SSet.const s)
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (hr : intervalVertex 0 ≫ r = SSet.const s)
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero z)) :
    pathHom p q hp hp₁ hq hq₁ ≫ pathHom q r hq hq₁ hr hr₁ = pathHom p r hp hp₁ hr hr₁ := by
  have h : ∀ {γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌}, intervalVertex 0 ≫ γ = SSet.const s → ∀ j,
      intervalVertex 0 ≫ γ = SSet.const (triangleVertex X.zeroSlice
        ((X.zeroSlice.σ 0).app (op ⦋0⦌) ((X.zeroSlice.σ 0).app (op ⦋0⦌) s)) j) :=
    fun hγ j => hγ.trans (congrArg SSet.const (triangleVertex_σ_σ s j).symm)
  have k := pointHom_comp (compSpace.pathPoint X.zeroSlice
    ((X.zeroSlice.σ 0).app (op ⦋0⦌) ((X.zeroSlice.σ 0).app (op ⦋0⦌) s))
    p q r (h hp 0) hp₁ (h hq 1) hq₁ (h hr 2) hr₁)
  rw [compSpace.pathPoint_first, compSpace.pathPoint_second, compSpace.pathPoint_composite] at k
  exact (congrArg₂ (· ≫ ·) (pointHom_congr (δ_σ_σ s 2) _ _ _ _ _ _ _ _).symm
    (pointHom_congr (δ_σ_σ s 0) _ _ _ _ _ _ _ _).symm).trans
      (k.trans (pointHom_congr (δ_σ_σ s 1) _ _ _ _ _ _ _ _))

/-- A path morphism with twice the same path is an identity. -/
theorem pathHom_self {x : X.Obj} {s : (X.zeroSlice _⦋0⦌) _⦋0⦌}
    (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (hp : intervalVertex 0 ≫ p = SSet.const s)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x)) :
    pathHom p p hp hp₁ hp hp₁ = 𝟙 (hoCat.mk x) := by
  refine Eq.trans (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)) (hoCat.homMk_idHom x)
  rw [idHom_eq_idPoint]
  exact SSet.π₀.sound (edgeOfEndpoints (mapSpace.pathEdge _ p hp₁)
    (mapSpace.vertex_zero_comp_pathEdge _ p hp hp₁) (mapSpace.vertex_one_comp_pathEdge _ p hp₁))

/-- The isomorphism of two paths out of one point. -/
@[simps hom]
def pathIso {x y : X.Obj} {s : (X.zeroSlice _⦋0⦌) _⦋0⦌} (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const s)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq : intervalVertex 0 ≫ q = SSet.const s)
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) : hoCat.mk x ≅ hoCat.mk y where
  hom := pathHom p q hp hp₁ hq hq₁
  inv := pathHom q p hq hq₁ hp hp₁
  hom_inv_id := (pathHom_comp p q p hp hp₁ hq hq₁ hp hp₁).trans (pathHom_self p hp hp₁)
  inv_hom_id := (pathHom_comp q p q hq hq₁ hp hp₁ hq hq₁).trans (pathHom_self q hq hq₁)

/-- An arrow with paths is isomorphic to the arrow with constant paths. -/
theorem nonempty_iso_const {x y a b : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero a) (ht : edgeTarget X.zeroSlice e = X.objZero b)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    Nonempty (Arrow.mk (pointHom (mapSpace.pathPoint X.zeroSlice e p q hp hp₁ hq hq₁)) ≅
      Arrow.mk (pointHom (mapSpace.pathPoint X.zeroSlice e (SSet.const (X.objZero a))
        (SSet.const (X.objZero b)) (by rw [SSet.comp_const, hs]) (SSet.comp_const _ _)
        (by rw [SSet.comp_const, ht]) (SSet.comp_const _ _)))) := by
  let ca : Δ[1] ⟶ X.zeroSlice _⦋0⦌ := SSet.const (X.objZero a)
  let cb : Δ[1] ⟶ X.zeroSlice _⦋0⦌ := SSet.const (X.objZero b)
  have hca : intervalVertex 0 ≫ ca = SSet.const (X.objZero a) := SSet.comp_const _ _
  have hca₁ : intervalVertex 1 ≫ ca = SSet.const (X.objZero a) := SSet.comp_const _ _
  have hcb : intervalVertex 0 ≫ cb = SSet.const (X.objZero b) := SSet.comp_const _ _
  have hcb₁ : intervalVertex 1 ≫ cb = SSet.const (X.objZero b) := SSet.comp_const _ _
  let T₀ : (X.zeroSlice _⦋2⦌) _⦋0⦌ := (X.zeroSlice.σ 0).app (op ⦋0⦌) e
  let T₁ : (X.zeroSlice _⦋2⦌) _⦋0⦌ := (X.zeroSlice.σ 1).app (op ⦋0⦌) e
  have mm : ∀ {m m' : SimplexCategory} (φ : ⦋1⦌ ⟶ m) (ψ : m ⟶ ⦋1⦌) (φ' : ⦋1⦌ ⟶ m')
      (ψ' : m' ⟶ ⦋1⦌), φ ≫ ψ = φ' ≫ ψ' →
      (X.zeroSlice.map φ.op).app (op ⦋0⦌) ((X.zeroSlice.map ψ.op).app (op ⦋0⦌) e) =
        (X.zeroSlice.map φ'.op).app (op ⦋0⦌) ((X.zeroSlice.map ψ'.op).app (op ⦋0⦌) e) := by
    intro m m' φ ψ φ' ψ' h
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp, h]
  have δσ : ∀ (φ : ⦋1⦌ ⟶ ⦋2⦌) (ψ : ⦋2⦌ ⟶ ⦋1⦌) (θ : ⦋1⦌ ⟶ ⦋1⦌), φ ≫ ψ = θ →
      (X.zeroSlice.map φ.op).app (op ⦋0⦌) ((X.zeroSlice.map ψ.op).app (op ⦋0⦌) e) =
        (X.zeroSlice.map θ.op).app (op ⦋0⦌) e := by
    intro φ ψ θ h
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, h]
  have vert : ∀ (j : Fin 3) (ψ : ⦋2⦌ ⟶ ⦋1⦌) (i : Fin 2),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ ψ = SimplexCategory.const ⦋0⦌ ⦋1⦌ i →
      triangleVertex X.zeroSlice ((X.zeroSlice.map ψ.op).app (op ⦋0⦌) e) j =
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) e := by
    intro j ψ i h
    simp only [triangleVertex, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, h]
  have v00 : triangleVertex X.zeroSlice T₀ 0 = X.objZero a :=
    (vert 0 _ 0 (SimplexCategory.const_comp _ _ _ |>.trans (by decide))).trans hs
  have v01 : triangleVertex X.zeroSlice T₀ 1 = X.objZero a :=
    (vert 1 _ 0 (SimplexCategory.const_comp _ _ _ |>.trans (by decide))).trans hs
  have v02 : triangleVertex X.zeroSlice T₀ 2 = X.objZero b :=
    (vert 2 _ 1 (SimplexCategory.const_comp _ _ _ |>.trans (by decide))).trans ht
  have v10 : triangleVertex X.zeroSlice T₁ 0 = X.objZero a :=
    (vert 0 _ 0 (SimplexCategory.const_comp _ _ _ |>.trans (by decide))).trans hs
  have v11 : triangleVertex X.zeroSlice T₁ 1 = X.objZero b :=
    (vert 1 _ 1 (SimplexCategory.const_comp _ _ _ |>.trans (by decide))).trans ht
  have v12 : triangleVertex X.zeroSlice T₁ 2 = X.objZero b :=
    (vert 2 _ 1 (SimplexCategory.const_comp _ _ _ |>.trans (by decide))).trans ht
  have hp' : intervalVertex 0 ≫ p = SSet.const (X.objZero a) := hs ▸ hp
  have hq' : intervalVertex 0 ≫ q = SSet.const (X.objZero b) := ht ▸ hq
  -- the first end
  have k₀ := pointHom_comp (compSpace.pathPoint X.zeroSlice T₀ p ca q
    (hp'.trans (congrArg SSet.const v00.symm)) hp₁
    (hca.trans (congrArg SSet.const v01.symm)) hca₁
    (hq'.trans (congrArg SSet.const v02.symm)) hq₁)
  -- the second end
  have k₁ := pointHom_comp (compSpace.pathPoint X.zeroSlice T₁ ca cb q
    (hca.trans (congrArg SSet.const v10.symm)) hca₁
    (hcb.trans (congrArg SSet.const v11.symm)) hcb₁
    (hq'.trans (congrArg SSet.const v12.symm)) hq₁)
  have eid : (X.zeroSlice.map (𝟙 ⦋1⦌).op).app (op ⦋0⦌) e = e := by simp
  have a₀ : (X.zeroSlice.δ 2).app (op ⦋0⦌) T₀ =
      (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero a) :=
    (mm _ _ (SimplexCategory.σ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (by decide)).trans
      (congrArg ((X.zeroSlice.σ 0).app (op ⦋0⦌)) hs)
  have a₁ : (X.zeroSlice.δ 0).app (op ⦋0⦌) T₁ =
      (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero b) :=
    (mm _ _ (SimplexCategory.σ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (by decide)).trans
      (congrArg ((X.zeroSlice.σ 0).app (op ⦋0⦌)) ht)
  have f00 : (X.zeroSlice.δ 0).app (op ⦋0⦌) T₀ = e :=
    (δσ _ _ (𝟙 _) (by decide)).trans eid
  have f01 : (X.zeroSlice.δ 1).app (op ⦋0⦌) T₀ = e :=
    (δσ _ _ (𝟙 _) (by decide)).trans eid
  have f11 : (X.zeroSlice.δ 1).app (op ⦋0⦌) T₁ = e :=
    (δσ _ _ (𝟙 _) (by decide)).trans eid
  have f12 : (X.zeroSlice.δ 2).app (op ⦋0⦌) T₁ = e :=
    (δσ _ _ (𝟙 _) (by decide)).trans eid
  rw [compSpace.pathPoint_first, compSpace.pathPoint_second,
    compSpace.pathPoint_composite] at k₀ k₁
  have hp'' : intervalVertex 0 ≫ ca = SSet.const (edgeSource X.zeroSlice e) :=
    hca.trans (congrArg SSet.const hs.symm)
  have hq'' : intervalVertex 0 ≫ cb = SSet.const (edgeTarget X.zeroSlice e) :=
    hcb.trans (congrArg SSet.const ht.symm)
  have k₀' : pathHom p ca hp' hp₁ hca hca₁ ≫
      pointHom (mapSpace.pathPoint X.zeroSlice e ca q hp'' hca₁ hq hq₁) =
      pointHom (mapSpace.pathPoint X.zeroSlice e p q hp hp₁ hq hq₁) :=
    (congrArg₂ (· ≫ ·) (pointHom_congr a₀ _ _ _ _ _ _ _ _).symm
      (pointHom_congr f00 _ _ _ _ _ _ _ _).symm).trans
        (k₀.trans (pointHom_congr f01 _ _ _ _ _ _ _ _))
  have k₁' : pointHom (mapSpace.pathPoint X.zeroSlice e ca cb hp'' hca₁ hq'' hcb₁) ≫
      pathHom cb q hcb hcb₁ hq' hq₁ =
        pointHom (mapSpace.pathPoint X.zeroSlice e ca q hp'' hca₁ hq hq₁) :=
    (congrArg₂ (· ≫ ·) (pointHom_congr f12 _ _ _ _ _ _ _ _).symm
      (pointHom_congr a₁ _ _ _ _ _ _ _ _).symm).trans
        (k₁.trans (pointHom_congr f11 _ _ _ _ _ _ _ _))
  refine ⟨Arrow.isoMk (pathIso p ca hp' hp₁ hca hca₁) (pathIso cb q hcb hcb₁ hq' hq₁).symm ?_⟩
  change pathHom p ca hp' hp₁ hca hca₁ ≫
      pointHom (mapSpace.pathPoint X.zeroSlice e ca cb hp'' hca₁ hq'' hcb₁) =
    pointHom (mapSpace.pathPoint X.zeroSlice e p q hp hp₁ hq hq₁) ≫ pathHom q cb hq' hq₁ hcb hcb₁
  rw [← k₀', ← k₁', Category.assoc, Category.assoc, pathHom_comp, pathHom_self, Category.comp_id]

/-- The class of the arrow with constant paths on a point of the space of all arrows. -/
def coreHom (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) : Arrow (hoCat X) :=
  Arrow.mk (hoCat.homMk (x := (exists_objZero_eq (edgeSource X.zeroSlice e)).choose)
    (y := (exists_objZero_eq (edgeTarget X.zeroSlice e)).choose)
    (mapSpace.point X.zeroSlice e (exists_objZero_eq (edgeSource X.zeroSlice e)).choose_spec.symm
      (exists_objZero_eq (edgeTarget X.zeroSlice e)).choose_spec.symm))

/-- The morphism of an arrow with paths is isomorphic to the one with constant paths. -/
theorem nonempty_iso_coreHom {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    Nonempty (Arrow.mk (pointHom (mapSpace.pathPoint X.zeroSlice e p q hp hp₁ hq hq₁)) ≅
      coreHom e) := by
  have k := nonempty_iso_const e (exists_objZero_eq (edgeSource X.zeroSlice e)).choose_spec.symm
    (exists_objZero_eq (edgeTarget X.zeroSlice e)).choose_spec.symm p q hp hp₁ hq hq₁
  exact k.map fun i => i ≪≫ eqToIso (congrArg Arrow.mk (congrArg hoCat.homMk
    (mapSpace.yonedaEquiv_pathPoint_const X.zeroSlice e _ _)))

/-- A pair of constant maps is constant. -/
theorem lift_const {K A B : SSet.{u}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    lift (SSet.const a : K ⟶ A) (SSet.const b : K ⟶ B) =
      SSet.const (X := K) (Y := A ⊗ B) (a, b) := by
  ext : 1 <;> simp <;> rfl

/-- An edge of the space of all arrows joins isomorphic morphisms. -/
theorem nonempty_iso_of_edge {e₀ e₁ : (X.zeroSlice _⦋1⦌) _⦋0⦌} (E : SSet.Edge e₀ e₁) :
    Nonempty (coreHom e₀ ≅ coreHom e₁) := by
  obtain ⟨a, ha⟩ := exists_objZero_eq (edgeSource X.zeroSlice e₁)
  obtain ⟨b, hb⟩ := exists_objZero_eq (edgeTarget X.zeroSlice e₁)
  let H : Δ[1] ⟶ X.zeroSlice _⦋1⦌ := SSet.yonedaEquiv.symm E.edge
  have hH₀ : intervalVertex 0 ≫ H = SSet.const e₀ := intervalVertex_zero_comp_edge E
  have hH₁ : intervalVertex 1 ≫ H = SSet.const e₁ := intervalVertex_one_comp_edge E
  let Hs : Δ[1] ⟶ X.zeroSlice _⦋0⦌ :=
    H ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let Ht : Δ[1] ⟶ X.zeroSlice _⦋0⦌ :=
    H ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  have hs₀ : intervalVertex 0 ≫ Hs = SSet.const (edgeSource X.zeroSlice e₀) := by
    rw [← Category.assoc, hH₀, SSet.const_comp]
  have ht₀ : intervalVertex 0 ≫ Ht = SSet.const (edgeTarget X.zeroSlice e₀) := by
    rw [← Category.assoc, hH₀, SSet.const_comp]
  have hs₁ : intervalVertex 1 ≫ Hs = SSet.const (X.objZero a) := by
    rw [ha, ← Category.assoc, hH₁, SSet.const_comp]
  have ht₁ : intervalVertex 1 ≫ Ht = SSet.const (X.objZero b) := by
    rw [hb, ← Category.assoc, hH₁, SSet.const_comp]
  let F : Δ[1] ⟶ mapSpace X.zeroSlice (X.objZero a) (X.objZero b) :=
    hoPullback.mk H (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (MonoidalClosed.curry (intervalMax ≫ lift Hs Ht))
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
          reassoc_of% lift_const_zero_id_intervalMax, comp_lift])
      (by
        have h : intervalVertex 1 ≫ lift Hs Ht =
            lift (SSet.const (X.objZero a)) (SSet.const (X.objZero b)) := by
          rw [comp_lift, hs₁, ht₁]
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
          reassoc_of% lift_const_one_id_intervalMax,
          ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
            (SSet.stdSimplex.obj₀Equiv.symm 1), Category.assoc, h])
  have F₀ : intervalVertex 0 ≫ F = mapSpace.pathPoint X.zeroSlice e₀ Hs Ht hs₀ hs₁ ht₀ ht₁ :=
    (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ hH₀
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (pathSpace.vertex_zero_comp_curry_intervalMax _))
  have F₁ : intervalVertex 1 ≫ F = mapSpace.pathPoint X.zeroSlice e₁ (SSet.const (X.objZero a))
      (SSet.const (X.objZero b)) (by rw [SSet.comp_const, ha]) (SSet.comp_const _ _)
      (by rw [SSet.comp_const, hb]) (SSet.comp_const _ _) := by
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ hH₁
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [pathSpace.vertex_one_comp_curry_intervalMax, comp_lift, hs₁, ht₁, lift_const, lift_const]
    exact pathSpace.const_comp_const _
  have eq : pointHom (mapSpace.pathPoint X.zeroSlice e₀ Hs Ht hs₀ hs₁ ht₀ ht₁) =
      pointHom (mapSpace.pathPoint X.zeroSlice e₁ (SSet.const (X.objZero a))
        (SSet.const (X.objZero b))
        (by rw [SSet.comp_const, ha]) (SSet.comp_const _ _) (by rw [SSet.comp_const, hb])
        (SSet.comp_const _ _)) :=
    hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (SSet.π₀.sound (edgeOfEndpoints F F₀ F₁)))
  obtain ⟨i₀⟩ := nonempty_iso_coreHom e₀ Hs Ht hs₀ hs₁ ht₀ ht₁
  obtain ⟨i₁⟩ := nonempty_iso_coreHom (x := a) (y := b) e₁ (SSet.const (X.objZero a))
    (SSet.const (X.objZero b)) (by rw [SSet.comp_const, ha]) (SSet.comp_const _ _)
    (by rw [SSet.comp_const, hb]) (SSet.comp_const _ _)
  exact ⟨i₀.symm ≪≫ eqToIso (congrArg Arrow.mk eq) ≪≫ i₁⟩

/-- The point of the space of all arrows under a point of a space of arrows. -/
abbrev edgeBelow {x y : X.Obj} (φ : Δ[0] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) :
    (X.zeroSlice _⦋1⦌) _⦋0⦌ :=
  SSet.yonedaEquiv (φ ≫ hoPullback.fst _ _)

/-- The morphism of a point is isomorphic to the one of the point below it with constant
paths. -/
theorem nonempty_pointHom_iso_coreHom {x y : X.Obj}
    (φ : Δ[0] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) :
    Nonempty (Arrow.mk (pointHom φ) ≅ coreHom (edgeBelow φ)) := by
  obtain ⟨e, p, q, hp, hp₁, hq, hq₁, rfl⟩ := mapSpace.exists_eq_pathPoint X.zeroSlice φ
  have he : edgeBelow (mapSpace.pathPoint X.zeroSlice e p q hp hp₁ hq hq₁) = e :=
    (congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const e)
  exact he.symm ▸ nonempty_iso_coreHom e p q hp hp₁ hq hq₁

/-- A morphism is isomorphic to the one of its underlying point with constant paths. -/
theorem nonempty_homMk_iso_coreHom {x y : X.Obj} (f : (X.homSpace x y).Obj) :
    Nonempty (Arrow.mk (hoCat.homMk f) ≅ coreHom (objMap (homSpaceArrow X x y) f)) := by
  let φ : Δ[0] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y) := SSet.yonedaEquiv.symm f
  have hf : (SSet.yonedaEquiv φ : (X.homSpace x y).Obj) = f := SSet.yonedaEquiv.apply_symm_apply f
  have he : edgeBelow φ = objMap (homSpaceArrow X x y) f :=
    (SSet.yonedaEquiv_comp φ _).trans (congrArg (objMap (homSpaceArrow X x y)) hf)
  obtain ⟨i⟩ := nonempty_pointHom_iso_coreHom φ
  exact ⟨eqToIso (congrArg Arrow.mk (congrArg hoCat.homMk hf.symm)) ≪≫ i ≪≫
    eqToIso (congrArg coreHom he)⟩

end ArrowIsoClass

open ArrowIsoClass in
/-- Two arrows whose underlying points lie in one path component of the space of all arrows give
isomorphic morphisms of the homotopy category. -/
theorem nonempty_arrowIso_of_π₀_mk_eq {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    {x y x' y' : X.Obj} (f : (X.homSpace x y).Obj) (g : (X.homSpace x' y').Obj)
    (h : (SSet.π₀.mk (objMap (homSpaceArrow X x y) f) : SSet.π₀ (X.zeroSlice _⦋1⦌)) =
      SSet.π₀.mk (objMap (homSpaceArrow X x' y') g)) :
    Nonempty (Arrow.mk (hoCat.homMk f) ≅ Arrow.mk (hoCat.homMk g)) := by
  obtain ⟨i⟩ := nonempty_homMk_iso_coreHom f
  obtain ⟨j⟩ := nonempty_homMk_iso_coreHom g
  have key := congrArg (SSet.π₀.lift
    (fun e => (Quotient.mk (isIsomorphicSetoid (Arrow (hoCat X))) (coreHom e)))
    (fun _ _ E => Quotient.sound (nonempty_iso_of_edge E))) h
  obtain ⟨k⟩ := Quotient.exact (s := isIsomorphicSetoid (Arrow (hoCat X))) key
  exact ⟨i ≪≫ k ≪≫ j.symm⟩

end HigherFusion

end
