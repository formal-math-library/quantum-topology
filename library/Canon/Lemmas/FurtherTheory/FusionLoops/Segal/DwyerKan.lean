import Canon.HigherCat.DwyerKan
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalSpace
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Equivalent objects and Dwyer–Kan equivalences

* `isEquivalentObj_tensor_iff`: two objects of a levelwise product of n-uple simplicial spaces are
  equivalent exactly when their components are equivalent.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

namespace HigherCat

universe w v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### Equivalent objects -/

/-- Every object is equivalent to itself: the identity arrow is its own inverse, as witnessed
by the degenerate composition witness. -/
theorem IsEquivalentObj.refl : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj),
    IsEquivalentObj X x x
  | 0, _, _ => rfl
  | _ + 1, X, x =>
    ⟨Quot.mk _ (X.idHom x), Quot.mk _ (X.idHom x),
      ⟨X.idComp x, congrArg (Quot.mk _) (compFirst_idComp X x),
        congrArg (Quot.mk _) (compSecond_idComp X x),
        congrArg (Quot.mk _) (compComposite_idComp X x)⟩,
      ⟨X.idComp x, congrArg (Quot.mk _) (compFirst_idComp X x),
        congrArg (Quot.mk _) (compSecond_idComp X x),
        congrArg (Quot.mk _) (compComposite_idComp X x)⟩⟩

/-- Equivalence of objects is symmetric: the two arrows and the two composition witnesses
exchange their roles. -/
theorem IsEquivalentObj.symm : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n} {x y : X.Obj},
    IsEquivalentObj X x y → IsEquivalentObj X y x
  | 0, _, _, _, h => Eq.symm h
  | _ + 1, _, _, _, ⟨u, v, h₁, h₂⟩ => ⟨v, u, h₂, h₁⟩

/-- A map of n-uple simplicial spaces carries equivalent objects to equivalent objects: the
induced maps on the spaces of arrows and of composition witnesses carry morphisms of the
homotopy category, identities and composition witnesses to such. -/
theorem IsEquivalentObj.map : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    {x y : X.Obj}, IsEquivalentObj X x y → IsEquivalentObj Y (objMap f x) (objMap f y)
  | 0, _, _, f, _, _, h => congrArg (SSet.mapπ₀ (f.app (op (zeroIndex 0)))) h
  | n + 1, X, Y, f, x, y, ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ => by
    let F : ∀ a b : X.Obj, Quot (IsEquivalentObj (X.homSpace a b)) →
        Quot (IsEquivalentObj (Y.homSpace (objMap f a) (objMap f b))) := fun a b =>
      Quot.map (objMap (homSpaceMap f a b)) fun _ _ h => IsEquivalentObj.map (homSpaceMap f a b) h
    have c1 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap (Y.compFirst _ _ _) (objMap (compSpaceMap f a b c) s) =
          objMap (homSpaceMap f a b) (objMap (X.compFirst a b c) s) := fun a b c s =>
      congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compFirst f a b c)
    have c2 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap (Y.compSecond _ _ _) (objMap (compSpaceMap f a b c) s) =
          objMap (homSpaceMap f b c) (objMap (X.compSecond a b c) s) := fun a b c s =>
      congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compSecond f a b c)
    have c3 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap (Y.compComposite _ _ _) (objMap (compSpaceMap f a b c) s) =
          objMap (homSpaceMap f a c) (objMap (X.compComposite a b c) s) := fun a b c s =>
      congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compComposite f a b c)
    refine ⟨F x y u, F y x v, ⟨objMap (compSpaceMap f x y x) t, ?_, ?_, ?_⟩,
      ⟨objMap (compSpaceMap f y x y) t', ?_, ?_, ?_⟩⟩
    · exact (congrArg (Quot.mk _) (c1 x y x t)).trans (congrArg (F x y) h1)
    · exact (congrArg (Quot.mk _) (c2 x y x t)).trans (congrArg (F y x) h2)
    · exact (congrArg (Quot.mk _) (c3 x y x t)).trans ((congrArg (F x x) h3).trans
        (congrArg (Quot.mk _) (objMap_homSpaceMap_idHom f x)))
    · exact (congrArg (Quot.mk _) (c1 y x y t')).trans (congrArg (F y x) h1')
    · exact (congrArg (Quot.mk _) (c2 y x y t')).trans (congrArg (F x y) h2')
    · exact (congrArg (Quot.mk _) (c3 y x y t')).trans ((congrArg (F y y) h3').trans
        (congrArg (Quot.mk _) (objMap_homSpaceMap_idHom f y)))

/-- In a simplicial space `Z`, viewed as a 1-uple simplicial space, two objects `x` and `y` are
equivalent exactly when there are a class `u` of arrows from `x` to `y` and a class `v` of
arrows from `y` to `x` such that the class of the identity of `x` is a composite of `u` and `v`
and the class of the identity of `y` is a composite of `v` and `u`, for the composition relation
`IsComposite` of `Z`. -/
theorem isEquivalentObj_ofSimplicial_iff (Z : SimplicialObject SSet.{u}) (x y : (Z _⦋0⦌) _⦋0⦌) :
    IsEquivalentObj (ofSimplicial.obj Z) x y ↔
      ∃ (u : SSet.π₀ (mapSpace Z x y)) (v : SSet.π₀ (mapSpace Z y x)),
        IsComposite Z u v (SSet.π₀.mk (mapSpace.idPoint Z x)) ∧
          IsComposite Z v u (SSet.π₀.mk (mapSpace.idPoint Z y)) := by
  have hq : ∀ (W : NUpleSimplicialSpace.{u} 0) (a b : W.Obj),
      Quot.mk (IsEquivalentObj W) a = Quot.mk _ b ↔ SSet.π₀.mk a = SSet.π₀.mk b := fun W a b =>
    (⟨fun _ => rfl, Eq.symm, Eq.trans⟩ : Equivalence (IsEquivalentObj W)).quot_mk_eq_iff a b
  have main : ∀ (X : NUpleSimplicialSpace.{u} 1) (a b : X.Obj), IsEquivalentObj X a b ↔
      ∃ (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b)))
        (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero b) (X.objZero a))),
        IsComposite X.zeroSlice u v (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero a))) ∧
          IsComposite X.zeroSlice v u
            (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero b))) := by
    intro X a b
    constructor
    · rintro ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
      obtain ⟨f, rfl⟩ := Quot.exists_rep u
      obtain ⟨g, rfl⟩ := Quot.exists_rep v
      refine ⟨SSet.π₀.mk f, SSet.π₀.mk g, ⟨t, (hq _ _ _).1 h1, (hq _ _ _).1 h2, ?_⟩,
        ⟨t', (hq _ _ _).1 h1', (hq _ _ _).1 h2', ?_⟩⟩
      · exact ((hq _ _ _).1 h3).trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint a))
      · exact ((hq _ _ _).1 h3').trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint b))
    · rintro ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩
      obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective u
      obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective v
      refine ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, (hq _ _ _).2 h1, (hq _ _ _).2 h2, ?_⟩,
        ⟨t', (hq _ _ _).2 h1', (hq _ _ _).2 h2', ?_⟩⟩
      · exact (hq _ _ _).2 (h3.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint a)).symm)
      · exact (hq _ _ _).2 (h3'.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint b)).symm)
  have key : ∀ a b : (Z _⦋0⦌) _⦋0⦌, a = x → b = y →
      ((∃ (u : SSet.π₀ (mapSpace Z a b)) (v : SSet.π₀ (mapSpace Z b a)),
        IsComposite Z u v (SSet.π₀.mk (mapSpace.idPoint Z a)) ∧
          IsComposite Z v u (SSet.π₀.mk (mapSpace.idPoint Z b))) ↔
        ∃ (u : SSet.π₀ (mapSpace Z x y)) (v : SSet.π₀ (mapSpace Z y x)),
          IsComposite Z u v (SSet.π₀.mk (mapSpace.idPoint Z x)) ∧
            IsComposite Z v u (SSet.π₀.mk (mapSpace.idPoint Z y))) := by
    rintro a b rfl rfl
    exact Iff.rfl
  exact (main (ofSimplicial.obj Z) x y).trans
    (key _ _ (ofSimplicial_objZero Z x) (ofSimplicial_objZero Z y))

/-- Two objects of an n-uple simplicial space that are joined by an edge of the space of
objects, the level `(0, …, 0)`, are equivalent: the degenerate arrow on the first object,
moved along the edge at one of its two ends, is an arrow in either direction, and the two
composites are joined to the identity arrows by edges of the spaces of arrows, one level
down. -/
theorem isEquivalentObj_of_edge : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n) {x y : X.Obj},
    SSet.Edge x y → IsEquivalentObj X x y
  | 0, _, _, _, e => SSet.π₀.sound e
  | n + 1, X, x, y, e => by
    obtain ⟨f, g, t, t', h1, h2, h3, h4, h5, ⟨e'⟩⟩ := exists_inverse_arrows_of_edge X.zeroSlice
      (e.map (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))
    refine ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, ?_, ?_, ?_⟩, ⟨t', ?_, ?_, ?_⟩⟩
    · exact congrArg (Quot.mk _) h1
    · exact congrArg (Quot.mk _) h2
    · exact congrArg (Quot.mk _) (h3.trans (X.idHom_eq_idPoint x).symm)
    · exact congrArg (Quot.mk _) h4
    · exact congrArg (Quot.mk _) h5
    · exact Quot.sound (isEquivalentObj_of_edge (X.homSpace y y) ((X.idHom_eq_idPoint y) ▸ e'))

/-- Equivalence of objects is the existence of an invertible arrow. In a Segal space `Z`, two
objects `x` and `y` are equivalent exactly when there is an invertible arrow, in the sense of
`IsInvertible`, whose source lies in the path component of `x` and whose target lies in the
path component of `y`. -/
theorem isEquivalentObj_ofSimplicial_iff_exists_isInvertible (Z : SimplicialObject SSet.{u})
    (h : IsSegalSpace Z) (x y : (Z _⦋0⦌) _⦋0⦌) :
    IsEquivalentObj (ofSimplicial.obj Z) x y ↔
      ∃ a : (Z _⦋1⦌) _⦋0⦌, IsInvertible Z a ∧ SSet.π₀.mk (edgeSource Z a) = SSet.π₀.mk x ∧
        SSet.π₀.mk (edgeTarget Z a) = SSet.π₀.mk y := by
  have hZ := h.1
  have := hZ 0
  rw [isEquivalentObj_ofSimplicial_iff]
  constructor
  · rintro ⟨u, v, huv, hvu⟩
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, hf⟩ :=
      mapSpace.exists_eq_pathPoint Z (SSet.yonedaEquiv.symm f)
    obtain rfl : f = SSet.yonedaEquiv (mapSpace.pathPoint Z a p q hp₀ hp₁ hq₀ hq₁) := by
      rw [← hf, Equiv.apply_symm_apply]
    refine ⟨a, (isInvertible_iff_pathPoint Z hZ a p q hp₀ hp₁ hq₀ hq₁).2 ⟨⟨v, huv⟩, ⟨v, hvu⟩⟩,
      ?_, ?_⟩
    · have e := edgeOfEndpoints p hp₀ hp₁
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
      exact SSet.π₀.sound e
    · have e := edgeOfEndpoints q hq₀ hq₁
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
      exact SSet.π₀.sound e
  · rintro ⟨a, ha, hx, hy⟩
    obtain ⟨ex⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) hx
    obtain ⟨ey⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) hy
    obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := (isInvertible_iff_pathPoint Z hZ a _ _
      (intervalVertex_zero_comp_edge ex) (intervalVertex_one_comp_edge ex)
      (intervalVertex_zero_comp_edge ey) (intervalVertex_one_comp_edge ey)).1 ha
    -- the left inverse `k` and the right inverse `g` agree: `k = k (u g) = (k u) g = g`
    have h₁ := isComposite_assoc_of_isSegalSpace Z h hk (isComposite_idPoint_left Z (hZ 0) g) hg
    obtain rfl := (existsUnique_isComposite_of_isSegalSpace Z h _ _).unique h₁
      (isComposite_idPoint_right Z (hZ 0) k)
    exact ⟨_, g, hg, hk⟩

/-- In a complete Segal space, two objects are equivalent exactly when they lie in the same path
component of the space of objects: an invertible arrow between them lies in the path component
of a degenerate arrow, because the degeneracy map is a weak homotopy equivalence onto the space
of invertible arrows. -/
theorem isEquivalentObj_ofSimplicial_iff_of_isCompleteSegalSpace (Z : SimplicialObject SSet.{u})
    (h : IsCompleteSegalSpace Z) (x y : (Z _⦋0⦌) _⦋0⦌) :
    IsEquivalentObj (ofSimplicial.obj Z) x y ↔ SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨hS, φ, hφ, hw⟩ := (isCompleteSegalSpace_iff_exists Z).1 h
  have hZ := hS.1
  have := hZ 0
  constructor
  · intro hxy
    obtain ⟨a, ha, hx, hy⟩ :=
      (isEquivalentObj_ofSimplicial_iff_exists_isInvertible Z hS x y).1 hxy
    obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2
      (SSet.π₀.mk (⟨a, (mem_invSpace_obj_zero_iff Z a).2 ha⟩ : (invSpace Z : SSet.{u}) _⦋0⦌))
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    have key : ∀ j : Fin 2, SSet.π₀.mk z =
        SSet.π₀.mk ((Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) a) := by
      intro j
      have h₁ := congrArg (SSet.mapπ₀ ((invSpace Z).ι ≫
        Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)) hc
      rw [← SSet.mapπ₀_comp_apply, ← Category.assoc, hφ, σ_comp_map_const] at h₁
      exact h₁
    exact hx.symm.trans ((key 0).symm.trans ((key 1).trans hy))
  · intro hxy
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) hxy
    exact isEquivalentObj_of_edge _ e

/-! ### Dwyer–Kan equivalences -/

/-- A levelwise weak homotopy equivalence between n-uple simplicial spaces whose levels are Kan
complexes is a Dwyer–Kan equivalence: it is surjective on path components of the spaces of
objects, and on the spaces of arrows it induces levelwise weak homotopy equivalences between
n-uple simplicial spaces whose levels are Kan complexes. -/
theorem isDwyerKanEquivalence_of_forall_isWeakEquivalence :
    ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y),
      (∀ K, SSet.KanComplex (X.obj K)) → (∀ K, SSet.KanComplex (Y.obj K)) →
      (∀ K, IsWeakEquivalence (f.app K)) → IsDwyerKanEquivalence f
  | 0, _, _, _, _, _, h => h _
  | n + 1, X, Y, f, kX, kY, h => by
    refine ⟨fun y => ?_, fun x x' =>
      isDwyerKanEquivalence_of_forall_isWeakEquivalence (homSpaceMap f x x')
        (kanComplex_homSpace_obj kX x x') (kanComplex_homSpace_obj kY _ _)
        (fun K => isWeakEquivalence_homSpaceMapOfEq_app f rfl rfl kX kY h K)⟩
    obtain ⟨c, hc⟩ := (h (op (zeroIndex (n + 1)))).bijective_mapπ₀.surjective (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    have := kY (op (zeroIndex (n + 1)))
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hc
    exact ⟨x, isEquivalentObj_of_edge Y e⟩

/-- A Dwyer–Kan equivalence is essentially surjective: the map that it induces on the classes
of objects up to equivalence, the isomorphism classes of the homotopy categories, is
surjective. -/
theorem IsDwyerKanEquivalence.surjective_quot_map : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}
    {f : X ⟶ Y}, IsDwyerKanEquivalence f →
      Function.Surjective (Quot.map (objMap f) fun _ _ h => IsEquivalentObj.map f h)
  | 0, _, _, f, h, q => by
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ h).2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨Quot.mk _ x, Quot.sound hc⟩
  | _ + 1, _, _, _, h, q => by
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    obtain ⟨x, hx⟩ := h.1 y
    exact ⟨Quot.mk _ x, Quot.sound hx⟩

/-! ### Products -/

section Products

open MonoidalCategory CartesianMonoidalCategory

/-- In a product cone of n-uple simplicial spaces, a cone `p : C ⟶ A`, `q : C ⟶ B` whose
pairing `C ⟶ A ⊗ B` is an isomorphism at every level, two objects are equivalent as soon as
their components in the two factors are equivalent: the spaces of arrows and of composition
witnesses of `C` are the products of those of `A` and `B`, so that inverse arrows and their
composition witnesses are found factor by factor. -/
theorem IsEquivalentObj.of_isIso_lift : ∀ {n : ℕ} {C A B : NUpleSimplicialSpace.{u} n}
    (p : C ⟶ A) (q : C ⟶ B), (∀ k, IsIso (lift (p.app k) (q.app k))) → ∀ {x y : C.Obj},
    IsEquivalentObj A (objMap p x) (objMap p y) → IsEquivalentObj B (objMap q x) (objMap q y) →
    IsEquivalentObj C x y
  | 0, C, A, B, p, q, h, x, y, hA, hB => by
    have hφ := h (op (zeroIndex 0))
    have hb := (isWeakEquivalence_of_isIso
      (lift (p.app (op (zeroIndex 0))) (q.app (op (zeroIndex 0))))).bijective_mapπ₀.1
    have key : SSet.π₀.mk ((lift (p.app (op (zeroIndex 0))) (q.app (op (zeroIndex 0)))).app
        (op ⦋0⦌) x) = SSet.π₀.mk ((lift (p.app (op (zeroIndex 0)))
          (q.app (op (zeroIndex 0)))).app (op ⦋0⦌) y) :=
      π₀_mk_prod_eq hA hB
    exact hb ((SSet.mapπ₀_mk _ _).trans (key.trans (SSet.mapπ₀_mk _ _).symm))
  | n + 1, C, A, B, p, q, h, x, y, ⟨u₁, v₁, ⟨t₁, a1, a2, a3⟩, ⟨t₁', a1', a2', a3'⟩⟩,
      ⟨u₂, v₂, ⟨t₂, b1, b2, b3⟩, ⟨t₂', b1', b2', b3'⟩⟩ => by
    have hC := isIso_lift_homSpaceMap_app p q h
    have hT := fun a b c => isIso_lift_compSpaceMap_app p q h a b c (op (zeroIndex n))
    have E' : ∀ (a b : C.Obj) {f g : (C.homSpace a b).Obj},
        Quot.mk (IsEquivalentObj (A.homSpace _ _)) (objMap (homSpaceMap p a b) f) =
          Quot.mk _ (objMap (homSpaceMap p a b) g) →
        Quot.mk (IsEquivalentObj (B.homSpace _ _)) (objMap (homSpaceMap q a b) f) =
          Quot.mk _ (objMap (homSpaceMap q a b) g) →
        Quot.mk (IsEquivalentObj (C.homSpace a b)) f = Quot.mk _ g := by
      intro a b f g hA hB
      have hk := hC a b (op (zeroIndex n))
      have E : ∀ {f g : (C.homSpace a b).Obj},
          IsEquivalentObj (A.homSpace _ _) (objMap (homSpaceMap p a b) f)
            (objMap (homSpaceMap p a b) g) →
          IsEquivalentObj (B.homSpace _ _) (objMap (homSpaceMap q a b) f)
            (objMap (homSpaceMap q a b) g) → IsEquivalentObj (C.homSpace a b) f g :=
        IsEquivalentObj.of_isIso_lift (homSpaceMap p a b) (homSpaceMap q a b) (hC a b)
      have stepA : ∀ a₁ a₂ : (A.homSpace (objMap p a) (objMap p b)).Obj,
          Relation.EqvGen (IsEquivalentObj _) a₁ a₂ → ∀ c c' : (C.homSpace a b).Obj,
          objMap (homSpaceMap p a b) c = a₁ → objMap (homSpaceMap p a b) c' = a₂ →
          objMap (homSpaceMap q a b) c = objMap (homSpaceMap q a b) c' →
          Relation.EqvGen (IsEquivalentObj (C.homSpace a b)) c c' := by
        intro a₁ a₂ hgen
        induction hgen with
        | rel a₁ a₂ r =>
          intro c c' h1 h2 h3
          subst h1 h2
          exact Relation.EqvGen.rel _ _ (E r (h3 ▸ IsEquivalentObj.refl _ _))
        | refl a₁ =>
          intro c c' h1 h2 h3
          rw [eq_of_objMap_eq_of_isIso_lift _ _ hk (h1.trans h2.symm) h3]
          exact Relation.EqvGen.refl _
        | symm a₁ a₂ _ ih =>
          intro c c' h1 h2 h3
          exact Relation.EqvGen.symm _ _ (ih c' c h2 h1 h3.symm)
        | trans a₁ a₂ a₃ _ _ ih₁ ih₂ =>
          intro c c' h1 h2 h3
          obtain ⟨m, hm1, hm2⟩ := exists_objMap_eq_of_isIso_lift _ _ hk a₂
            (objMap (homSpaceMap q a b) c)
          exact Relation.EqvGen.trans _ _ _ (ih₁ c m h1 hm1 hm2.symm)
            (ih₂ m c' hm1 h2 (hm2.trans h3))
      have stepB : ∀ b₁ b₂ : (B.homSpace (objMap q a) (objMap q b)).Obj,
          Relation.EqvGen (IsEquivalentObj _) b₁ b₂ → ∀ c c' : (C.homSpace a b).Obj,
          objMap (homSpaceMap q a b) c = b₁ → objMap (homSpaceMap q a b) c' = b₂ →
          objMap (homSpaceMap p a b) c = objMap (homSpaceMap p a b) c' →
          Relation.EqvGen (IsEquivalentObj (C.homSpace a b)) c c' := by
        intro b₁ b₂ hgen
        induction hgen with
        | rel b₁ b₂ r =>
          intro c c' h1 h2 h3
          subst h1 h2
          exact Relation.EqvGen.rel _ _ (E (h3 ▸ IsEquivalentObj.refl _ _) r)
        | refl b₁ =>
          intro c c' h1 h2 h3
          rw [eq_of_objMap_eq_of_isIso_lift _ _ hk h3 (h1.trans h2.symm)]
          exact Relation.EqvGen.refl _
        | symm b₁ b₂ _ ih =>
          intro c c' h1 h2 h3
          exact Relation.EqvGen.symm _ _ (ih c' c h2 h1 h3.symm)
        | trans b₁ b₂ b₃ _ _ ih₁ ih₂ =>
          intro c c' h1 h2 h3
          obtain ⟨m, hm1, hm2⟩ := exists_objMap_eq_of_isIso_lift _ _ hk
            (objMap (homSpaceMap p a b) c) b₂
          exact Relation.EqvGen.trans _ _ _ (ih₁ c m h1 hm2 hm1.symm)
            (ih₂ m c' hm2 h2 (hm1.trans h3))
      obtain ⟨m, hm1, hm2⟩ := exists_objMap_eq_of_isIso_lift _ _ hk
        (objMap (homSpaceMap p a b) g) (objMap (homSpaceMap q a b) f)
      exact Quot.eqvGen_sound (Relation.EqvGen.trans _ _ _
        (stepA _ _ (Quot.eqvGen_exact hA) f m rfl hm1 hm2.symm)
        (stepB _ _ (Quot.eqvGen_exact hB) m g hm2 rfl hm1))
    have cA1 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap p a b) (objMap (C.compFirst a b c) s) =
          objMap (A.compFirst _ _ _) (objMap (compSpaceMap p a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compFirst p a b c)).symm
    have cA2 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap p b c) (objMap (C.compSecond a b c) s) =
          objMap (A.compSecond _ _ _) (objMap (compSpaceMap p a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compSecond p a b c)).symm
    have cA3 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap p a c) (objMap (C.compComposite a b c) s) =
          objMap (A.compComposite _ _ _) (objMap (compSpaceMap p a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compComposite p a b c)).symm
    have cB1 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap q a b) (objMap (C.compFirst a b c) s) =
          objMap (B.compFirst _ _ _) (objMap (compSpaceMap q a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compFirst q a b c)).symm
    have cB2 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap q b c) (objMap (C.compSecond a b c) s) =
          objMap (B.compSecond _ _ _) (objMap (compSpaceMap q a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compSecond q a b c)).symm
    have cB3 : ∀ (a b c : C.Obj) (s : (C.compSpace a b c).Obj),
        objMap (homSpaceMap q a c) (objMap (C.compComposite a b c) s) =
          objMap (B.compComposite _ _ _) (objMap (compSpaceMap q a b c) s) := fun a b c s =>
      (congrArg (fun φ => objMap φ s) (compSpaceMap_comp_compComposite q a b c)).symm
    obtain ⟨T, hT1, hT2⟩ := exists_objMap_eq_of_isIso_lift (compSpaceMap p x y x)
      (compSpaceMap q x y x) (hT x y x) t₁ t₂
    obtain ⟨T', hT1', hT2'⟩ := exists_objMap_eq_of_isIso_lift (compSpaceMap p y x y)
      (compSpaceMap q y x y) (hT y x y) t₁' t₂'
    refine ⟨Quot.mk _ (objMap (C.compFirst x y x) T), Quot.mk _ (objMap (C.compSecond x y x) T),
      ⟨T, rfl, rfl, E' x x ?_ ?_⟩, ⟨T', E' y x ?_ ?_, E' x y ?_ ?_, E' y y ?_ ?_⟩⟩
    · rw [cA3, hT1, objMap_homSpaceMap_idHom]
      exact a3
    · rw [cB3, hT2, objMap_homSpaceMap_idHom]
      exact b3
    · rw [cA1, hT1', cA2, hT1]
      exact a1'.trans a2.symm
    · rw [cB1, hT2', cB2, hT2]
      exact b1'.trans b2.symm
    · rw [cA2, hT1', cA1, hT1]
      exact a2'.trans a1.symm
    · rw [cB2, hT2', cB1, hT2]
      exact b2'.trans b1.symm
    · rw [cA3, hT1', objMap_homSpaceMap_idHom]
      exact a3'
    · rw [cB3, hT2', objMap_homSpaceMap_idHom]
      exact b3'

/-- Two objects of a levelwise product of n-uple simplicial spaces are equivalent exactly when
their components are equivalent. -/
theorem isEquivalentObj_tensor_iff {n : ℕ} (A B : NUpleSimplicialSpace.{u} n) (a a' : A.Obj)
    (b b' : B.Obj) :
    IsEquivalentObj (A ⊗ B) ((a, b) : (A.obj (op (zeroIndex n)) ⊗ B.obj (op (zeroIndex n))) _⦋0⦌)
      ((a', b') : (A.obj (op (zeroIndex n)) ⊗ B.obj (op (zeroIndex n))) _⦋0⦌) ↔
      IsEquivalentObj A a a' ∧ IsEquivalentObj B b b' :=
  ⟨fun h => ⟨IsEquivalentObj.map (fst A B) h, IsEquivalentObj.map (snd A B) h⟩,
    fun h => IsEquivalentObj.of_isIso_lift (fst A B) (snd A B) (isIso_lift_fst_snd_app A B)
      h.1 h.2⟩

end Products

/-! ### Completions -/

/-! ### Two directions: spaces of arrows that are not constant -/

/-! ### The classification diagram -/

end HigherCat

end FurtherTheory.FusionLoops
