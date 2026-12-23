import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Maps with unique lifts from the first vertex

A map `p : X ⟶ S` of simplicial sets has unique lifts from the first vertex if a simplex of `S`
has exactly one lift with prescribed first vertex.  These are the strictly discrete left
fibrations, such as the nerve of the projection of a category of elements.  Arrows of `S` out of
the image of a point of `X` then lift uniquely to arrows of `X` out of that point, strictly and
simplicially.

## Main results

* `InfinityCat.IsDiscreteLeftFibration`: the property, stable under pullback and cancellation.
* `InfinityCat.IsDiscreteLeftFibration.liftMap`, `InfinityCat.IsDiscreteLeftFibration.hom_ext`:
  maps to `X` are maps to `S` with compatible values on vertices.
* `InfinityCat.IsDiscreteLeftFibration.arrowsLift`: the lift of arrows out of a point.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat

variable {X S T K : SSet.{u}} {p : X ⟶ S}

/-- An element over an object equal to a given one is an element over the given one. -/
theorem exists_eq_elements {B : Type u} [Category B] {F : B ⥤ Type u} {y : F.Elements} {b : B}
    (h : y.1 = b) : ∃ a, y = ⟨b, a⟩ := by
  subst h
  exact ⟨y.2, rfl⟩

/-- A lifted chain starts at the given element. -/
theorem liftElements_obj_zero {B : Type u} [Category B] (F : B ⥤ Type u) {d : ℕ}
    (τ : ComposableArrows B d) (a : F.obj (τ.obj 0)) :
    (liftElements F τ a).obj 0 = ⟨τ.obj 0, a⟩ :=
  congrArg (Sigma.mk (τ.obj 0)) (by
    rw [show (homOfLE (Fin.zero_le (0 : Fin (d + 1)))) = 𝟙 _ from Subsingleton.elim _ _,
      τ.map_id, Functor.map_id_apply])

/-- The nerve of the projection of a category of elements has unique lifts from the first
vertex. -/
theorem isDiscreteLeftFibration_nerveMap_π {B : Type u} [Category.{v} B] (F : B ⥤ Type u) :
    IsDiscreteLeftFibration (nerveMap (CategoryOfElements.π F)) := by
  intro n τ x hx
  obtain ⟨a, ha⟩ := exists_eq_elements (F := F)
    (show (x.obj 0).1 = τ.obj 0 from congrArg (fun z : ComposableArrows B 0 => z.obj 0) hx)
  refine ⟨liftElements F τ a, ⟨rfl, ?_⟩, fun s hs => ?_⟩
  · exact ComposableArrows.ext₀ ((liftElements_obj_zero F τ a).trans ha.symm)
  · refine elements_simplex_ext F s _ hs.1 ?_
    exact (congrArg (fun z : ComposableArrows F.Elements 0 => z.obj 0) hs.2).trans
      (ha.trans (liftElements_obj_zero F τ a).symm)

namespace IsDiscreteLeftFibration

/-- The property is inherited by pullbacks. -/
theorem pullback_fst (hp : IsDiscreteLeftFibration p) (r : T ⟶ S) :
    IsDiscreteLeftFibration (pullback.fst r p) := by
  intro n τ x hx
  have hx' : p.app _ ((pullback.snd r p).app _ x) = vertexOf (r.app _ τ) 0 := by
    rw [vertexOf_app, ← hx]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := r) (g := p))
      _) x).symm
  obtain ⟨s, ⟨hs, hs₀⟩, huniq⟩ := hp n _ _ hx'
  have w : SSet.yonedaEquiv.symm τ ≫ r = SSet.yonedaEquiv.symm s ≫ p :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hs])
  have hfst : (pullback.fst r p).app _ (SSet.yonedaEquiv (pullback.lift _ _ w)) = τ := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hsnd : (pullback.snd r p).app _ (SSet.yonedaEquiv (pullback.lift _ _ w)) = s := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have ext : ∀ {m : SimplexCategory} (a b : (pullback r p).obj (op m)),
      (pullback.fst r p).app _ a = (pullback.fst r p).app _ b →
      (pullback.snd r p).app _ a = (pullback.snd r p).app _ b → a = b := fun a b h₁ h₂ =>
    SSet.yonedaEquiv.symm.injective (pullback.hom_ext
      (SSet.yonedaEquiv.injective (by simpa [SSet.yonedaEquiv_comp] using h₁))
      (SSet.yonedaEquiv.injective (by simpa [SSet.yonedaEquiv_comp] using h₂)))
  refine ⟨_, ⟨hfst, ext _ _ ?_ ?_⟩, fun t ht => ext _ _ ?_ ?_⟩
  · rw [← vertexOf_app, hfst, hx]
  · rw [← vertexOf_app, hsnd, hs₀]
  · rw [ht.1, hfst]
  · rw [hsnd]
    refine huniq _ ⟨?_, by rw [vertexOf_app, ht.2]⟩
    rw [← ht.1]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := r) (g := p))
      _) t).symm

/-- The property passes to the first map of a composite when the second has it. -/
theorem of_comp {s : T ⟶ X} (hp : IsDiscreteLeftFibration p)
    (hsp : IsDiscreteLeftFibration (s ≫ p)) : IsDiscreteLeftFibration s := by
  intro n τ x hx
  obtain ⟨t, ⟨ht, ht₀⟩, huniq⟩ := hsp n (p.app _ τ) x (by
    rw [NatTrans.comp_app_apply, hx, ← vertexOf_app])
  have hst : s.app _ t = τ := by
    obtain ⟨_, -, h⟩ := hp n (p.app _ τ) (vertexOf τ 0) ((vertexOf_app p τ 0).symm)
    rw [h τ ⟨rfl, rfl⟩]
    refine h _ ⟨ht, ?_⟩
    rw [vertexOf_app, ht₀, hx]
  exact ⟨t, ⟨hst, ht₀⟩, fun t' ht' => huniq t' ⟨by rw [NatTrans.comp_app_apply, ht'.1], ht'.2⟩⟩

variable (hp : IsDiscreteLeftFibration p)

include hp

/-- Simplices with the same image and first vertex are equal. -/
theorem simplex_ext {n : SimplexCategory} {a b : X.obj (op n)} (h : p.app _ a = p.app _ b)
    (h₀ : vertexOf a 0 = vertexOf b 0) : a = b :=
  (hp n.len (p.app _ b) _ ((vertexOf_app p b 0).symm)).unique ⟨h, h₀⟩ ⟨rfl, rfl⟩

/-- Maps to `X` with the same image and the same values on vertices are equal. -/
theorem hom_ext {f g : K ⟶ X} (h : f ≫ p = g ≫ p)
    (h₀ : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z => hp.simplex_ext ?_ ?_)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) z
  · rw [vertexOf_app, vertexOf_app, h₀]

variable (b : K ⟶ S) (e : K _⦋0⦌ → X _⦋0⦌) (he : ∀ v, p.app _ (e v) = b.app _ v)

/-- The lift of the image of a simplex that starts at the given value. -/
def liftSimplex {n : SimplexCategory} (z : K.obj (op n)) : X.obj (op n) :=
  (hp n.len (b.app _ z) (e (vertexOf z 0)) ((he _).trans ((vertexOf_app b z 0).symm))).choose

theorem app_liftSimplex {n : SimplexCategory} (z : K.obj (op n)) :
    p.app _ (hp.liftSimplex b e he z) = b.app _ z :=
  (hp n.len _ _ ((he _).trans ((vertexOf_app b z 0).symm))).choose_spec.1.1

theorem start_liftSimplex {n : SimplexCategory} (z : K.obj (op n)) :
    vertexOf (hp.liftSimplex b e he z) 0 = e (vertexOf z 0) :=
  (hp n.len _ _ ((he _).trans ((vertexOf_app b z 0).symm))).choose_spec.1.2

variable (hE : ∀ f : K _⦋1⦌,
  vertexOf (hp.liftSimplex b e he f) 1 = e (vertexOf f 1))

include hE in
/-- Every vertex of a lifted simplex has the given value. -/
theorem vertex_liftSimplex {n : SimplexCategory} (z : K.obj (op n)) (i : Fin (n.len + 1)) :
    vertexOf (hp.liftSimplex b e he z) i = e (vertexOf z i) := by
  let θ : ⦋1⦌ ⟶ n := SimplexCategory.Hom.mk ⟨![0, i], fun a a' h => by
    fin_cases a <;> fin_cases a' <;> simp_all⟩
  have h : X.map θ.op (hp.liftSimplex b e he z) = hp.liftSimplex b e he (K.map θ.op z) := by
    refine hp.simplex_ext ?_ ?_
    · rw [app_liftSimplex, NatTrans.naturality_apply, NatTrans.naturality_apply, app_liftSimplex]
    · rw [vertexOf_map, start_liftSimplex, vertexOf_map]
      exact start_liftSimplex hp b e he z
  have h₁ := congrArg (vertexOf · (1 : Fin 2)) h
  rw [vertexOf_map, hE, vertexOf_map] at h₁
  exact h₁

/-- The map to `X` with a given image and given compatible values on vertices. -/
def liftMap : K ⟶ X where
  app n := ↾fun z => hp.liftSimplex b e he (n := n.unop) z
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => hp.simplex_ext ?_ ?_
    · change p.app _ (hp.liftSimplex b e he (K.map θ z)) = p.app _ (X.map θ _)
      rw [app_liftSimplex, NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ (app_liftSimplex hp b e he z).symm
    · change vertexOf (hp.liftSimplex b e he (K.map θ z)) 0 =
        vertexOf (X.map θ (hp.liftSimplex b e he z)) 0
      rw [start_liftSimplex, ← Quiver.Hom.op_unop θ, vertexOf_map, vertexOf_map,
        hp.vertex_liftSimplex b e he hE]

theorem liftMap_comp : hp.liftMap b e he hE ≫ p = b :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => hp.app_liftSimplex b e he z)

theorem liftMap_app_vertex (v : K _⦋0⦌) : (hp.liftMap b e he hE).app _ v = e v := by
  have h := hp.start_liftSimplex b e he (n := ⦋0⦌) v
  have hid : ∀ (Y : SSet.{u}) (y : Y _⦋0⦌), vertexOf y (0 : Fin 1) = y := fun Y y => by
    rw [vertexOf, show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from
      Subsingleton.elim _ _, op_id, Functor.map_id_apply]
  rwa [hid, hid] at h

omit hE in
/-- A lifted edge over a degenerate edge is degenerate. -/
theorem end_eq_start {f : X _⦋1⦌} {v : S _⦋0⦌}
    (h : p.app _ f = S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) :
    vertexOf f (1 : Fin 2) = vertexOf f (0 : Fin 2) := by
  let c : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have e : X.map c.op f = f := by
    refine hp.simplex_ext ?_ ?_
    · rw [NatTrans.naturality_apply, h, ← Functor.map_comp_apply, ← op_comp]
      rfl
    · rw [vertexOf_map]
      rfl
  conv_lhs => rw [← e, vertexOf_map]
  rfl

end IsDiscreteLeftFibration

namespace IsDiscreteLeftFibration

/-! ### Arrows out of a point -/

/-- The source of an arrow commutes with a map. -/
theorem arrowSource_naturality (f : X ⟶ S) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ arrowSource S = arrowSource X ≫ f :=
  mappingFibration.map_evalAt f _

/-- The arrow of a simplex of the pairs of a point of `X` and an arrow out of its image. -/
abbrev pairArrow (p : X ⟶ S) : (Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) ⟶ S :=
  MonoidalClosed.uncurry (pullback.snd p (arrowSource S))

/-- Evaluation at a point of the interval of a map to arrows. -/
theorem lift_const_uncurry {Z : SSet.{u}} (g : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
    (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (SSet.const i) (𝟙 Z) ≫ MonoidalClosed.uncurry g = g ≫ SSet.evalAt S i := by
  rw [MonoidalClosed.uncurry_eq, SSet.evalAt, lift_whiskerLeft_assoc, comp_lift_assoc,
    Category.id_comp, Category.comp_id, SSet.comp_const]

/-- The arrow starts at the image of the point. -/
theorem pairArrow_start (p : X ⟶ S) (q : (pullback p (arrowSource S)) _⦋0⦌) :
    (pairArrow p).app _ (SSet.stdSimplex.obj₀Equiv.symm 0, q) =
      p.app _ ((pullback.fst p (arrowSource S)).app _ q) := by
  have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ pairArrow p =
      pullback.fst p (arrowSource S) ≫ p := by
    rw [pullback.condition]
    exact lift_const_uncurry _ _
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) q
  refine Eq.trans (congrArg ((pairArrow p).app _) (Prod.ext ?_ rfl)) h
  exact (const_app_vertex _ q).symm

variable (hp : IsDiscreteLeftFibration p)

include hp

/-- The edge of `Δ[1]` times the pairs from the start of an arrow to a point of it. -/
abbrev edgeFromStart (v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋1⦌ :=
  (SSet.stdSimplex.objMk ⟨![0, SSet.stdSimplex.obj₀Equiv v.1], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all⟩,
    (pullback p (arrowSource S)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v.2)

omit hp in
theorem start_edgeFromStart
    (v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌) :
    vertexOf (edgeFromStart v) (0 : Fin 2) = (SSet.stdSimplex.obj₀Equiv.symm 0, v.2) := by
  refine Prod.ext (SSet.stdSimplex.obj₀Equiv.injective rfl) ?_
  exact (Functor.map_comp_apply _ _ _ _).symm.trans
    ((congrArg (fun g => (pullback p (arrowSource S)).map g v.2)
      (show _ = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
      (Functor.map_id_apply _ _ _))

omit hp in
theorem end_edgeFromStart
    (v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌) :
    vertexOf (edgeFromStart v) (1 : Fin 2) = v := by
  refine Prod.ext (SSet.stdSimplex.obj₀Equiv.injective rfl) ?_
  exact (Functor.map_comp_apply _ _ _ _).symm.trans
    ((congrArg (fun g => (pullback p (arrowSource S)).map g v.2)
      (show _ = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
      (Functor.map_id_apply _ _ _))

omit hp in
theorem image_start (v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌) :
    p.app _ ((pullback.fst p (arrowSource S)).app _ v.2) =
      vertexOf ((pairArrow p).app _ (edgeFromStart v)) 0 := by
  rw [vertexOf_app, start_edgeFromStart, pairArrow_start]

/-- The lift of the arrow from its start to a point of it. -/
def edgeLift (v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌) : X _⦋1⦌ :=
  (hp 1 ((pairArrow p).app _ (edgeFromStart v)) ((pullback.fst p (arrowSource S)).app _ v.2)
    (image_start v)).choose

theorem app_edgeLift (v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌) :
    p.app _ (hp.edgeLift v) = (pairArrow p).app _ (edgeFromStart v) :=
  (hp 1 _ _ (image_start v)).choose_spec.1.1

theorem start_edgeLift (v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌) :
    vertexOf (hp.edgeLift v) (0 : Fin 2) = (pullback.fst p (arrowSource S)).app _ v.2 :=
  (hp 1 _ _ (image_start v)).choose_spec.1.2

theorem app_end_edgeLift
    (v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌) :
    p.app _ (vertexOf (hp.edgeLift v) (1 : Fin 2)) = (pairArrow p).app _ v := by
  rw [← vertexOf_app, app_edgeLift, vertexOf_app, end_edgeFromStart]

theorem edgeLift_end
    (f : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋1⦌) :
    vertexOf (hp.liftSimplex (pairArrow p)
        (fun v => vertexOf (hp.edgeLift v) (1 : Fin 2)) hp.app_end_edgeLift f) (1 : Fin 2) =
      vertexOf (hp.edgeLift (vertexOf f (1 : Fin 2))) (1 : Fin 2) := by
  let P := pullback p (arrowSource S)
  let t₀ := SSet.stdSimplex.obj₀Equiv (vertexOf f (0 : Fin 2)).1
  let t₁ := SSet.stdSimplex.obj₀Equiv (vertexOf f (1 : Fin 2)).1
  have ht : t₀ ≤ t₁ := (SSet.stdSimplex.asOrderHom f.1).monotone (by decide : (0 : Fin 2) ≤ 1)
  let T : ((Δ[1] : SSet.{u}) ⊗ P : SSet.{u}) _⦋2⦌ :=
    (SSet.stdSimplex.objMk ⟨![0, t₀, t₁], fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all⟩, P.map (SimplexCategory.σ 0).op f.2)
  let U : ((Δ[1] : SSet.{u}) ⊗ P : SSet.{u}) _⦋2⦌ :=
    (SSet.stdSimplex.objMk ⟨![0, 0, t₁], fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all⟩, P.map (SimplexCategory.σ 1).op f.2)
  have hT : vertexOf T (0 : Fin 3) = vertexOf (edgeFromStart (vertexOf f (0 : Fin 2))) (0 : Fin 2) := by
    rw [start_edgeFromStart]
    refine Prod.ext (SSet.stdSimplex.obj₀Equiv.injective rfl) ?_
    exact vertexOf_map (SimplexCategory.σ 0).op f.2 0
  have hU : vertexOf U (0 : Fin 3) = vertexOf T (0 : Fin 3) := by
    refine Prod.ext (SSet.stdSimplex.obj₀Equiv.injective rfl) ?_
    exact (vertexOf_map (SimplexCategory.σ 1).op f.2 0).trans
      (vertexOf_map (SimplexCategory.σ 0).op f.2 0).symm
  let x := (pullback.fst p (arrowSource S)).app _ (vertexOf f (0 : Fin 2)).2
  have hx : p.app _ x = vertexOf ((pairArrow p).app _ T) (0 : Fin 3) := by
    rw [vertexOf_app, hT, start_edgeFromStart, pairArrow_start]
  obtain ⟨s, ⟨hs, hs₀⟩, -⟩ := hp 2 _ x hx
  obtain ⟨r, ⟨hr, hr₀⟩, -⟩ := hp 2 ((pairArrow p).app _ U) x (by
    rw [vertexOf_app, hU, ← vertexOf_app]; exact hx)
  have faceT₂ : X.map (SimplexCategory.δ 2).op s = hp.edgeLift (vertexOf f (0 : Fin 2)) := by
    refine hp.simplex_ext ?_ ?_
    · rw [app_edgeLift, NatTrans.naturality_apply, hs, ← NatTrans.naturality_apply]
      refine congrArg ((pairArrow p).app _) (Prod.ext ?_ ?_)
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))
      · change P.map _ (P.map _ f.2) = P.map _ (P.map _ f.2)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        exact congrArg (fun g => P.map (Quiver.Hom.op g) _) (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))
    · rw [vertexOf_map, start_edgeLift]
      exact hs₀
  have faceT₀ : X.map (SimplexCategory.δ 0).op s = hp.liftSimplex (pairArrow p)
      (fun v => vertexOf (hp.edgeLift v) (1 : Fin 2)) hp.app_end_edgeLift f := by
    refine hp.simplex_ext ?_ ?_
    · rw [app_liftSimplex, NatTrans.naturality_apply, hs, ← NatTrans.naturality_apply]
      refine congrArg ((pairArrow p).app _) (Prod.ext ?_ ?_)
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))
      · change P.map _ (P.map _ f.2) = f.2
        rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.δ_comp_σ_self' (by rfl), op_id,
          Functor.map_id_apply]
    · rw [start_liftSimplex, vertexOf_map, ← faceT₂, vertexOf_map]
      rfl
  have faceTU : X.map (SimplexCategory.δ 1).op s = X.map (SimplexCategory.δ 1).op r := by
    refine hp.simplex_ext ?_ ?_
    · rw [NatTrans.naturality_apply, hs, NatTrans.naturality_apply, hr,
        ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      refine congrArg ((pairArrow p).app _) (Prod.ext ?_ ?_)
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))
      · change P.map _ (P.map _ f.2) = P.map _ (P.map _ f.2)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        exact congrArg (fun g => P.map (Quiver.Hom.op g) _) (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))
    · rw [vertexOf_map, vertexOf_map]
      exact hs₀.trans hr₀.symm
  have faceU₂ : X.map (SimplexCategory.δ 2).op r =
      (pullback.fst p (arrowSource S)).app _ f.2 := by
    refine hp.simplex_ext ?_ ?_
    · have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ pairArrow p =
          pullback.fst p (arrowSource S) ≫ p := by
        rw [pullback.condition]
        exact lift_const_uncurry _ _
      rw [NatTrans.naturality_apply, hr, ← NatTrans.naturality_apply]
      refine Eq.trans (congrArg ((pairArrow p).app _) (Prod.ext ?_ ?_))
        (ConcreteCategory.congr_hom (NatTrans.congr_app e _) f.2)
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))
      · change P.map _ (P.map _ f.2) = f.2
        rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.δ_comp_σ_succ' (by rfl), op_id,
          Functor.map_id_apply]
    · rw [vertexOf_map, vertexOf_app]
      exact hr₀
  have faceU₀ : X.map (SimplexCategory.δ 0).op r =
      hp.edgeLift (vertexOf f (1 : Fin 2)) := by
    refine hp.simplex_ext ?_ ?_
    · rw [app_edgeLift, NatTrans.naturality_apply, hr, ← NatTrans.naturality_apply]
      refine congrArg ((pairArrow p).app _) (Prod.ext ?_ ?_)
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))
      · change P.map _ (P.map _ f.2) = P.map _ (P.map _ f.2)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        exact congrArg (fun g => P.map (Quiver.Hom.op g) _) (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))
    · rw [vertexOf_map, start_edgeLift]
      have h := congrArg (vertexOf · (1 : Fin 2)) faceU₂
      rw [vertexOf_map, vertexOf_app] at h
      exact h
  rw [← faceT₀, ← faceU₀, vertexOf_map, vertexOf_map]
  have h := congrArg (vertexOf · (1 : Fin 2)) faceTU
  rw [vertexOf_map, vertexOf_map] at h
  exact h

/-- The lift of the arrows out of the image of a point: a pair of a point of `X` and an arrow out
of its image goes to the arrow of `X` out of the point over it. -/
def arrowsLift : pullback p (arrowSource S) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  MonoidalClosed.curry (hp.liftMap (pairArrow p)
    (fun v => vertexOf (hp.edgeLift v) (1 : Fin 2)) hp.app_end_edgeLift hp.edgeLift_end)

/-- The lifted arrow lies over the given one. -/
theorem arrowsLift_map :
    hp.arrowsLift ≫ (ihom (Δ[1] : SSet.{u})).map p = pullback.snd p (arrowSource S) := by
  rw [arrowsLift, ← MonoidalClosed.curry_natural_right, liftMap_comp, pairArrow,
    MonoidalClosed.curry_uncurry]

/-- The lifted arrow starts at the given point. -/
theorem arrowsLift_source : hp.arrowsLift ≫ arrowSource X = pullback.fst p (arrowSource S) := by
  refine hp.hom_ext ?_ fun q => ?_
  · rw [Category.assoc, ← arrowSource_naturality, reassoc_of% hp.arrowsLift_map,
      pullback.condition]
  · have e : arrowsLift hp ≫ arrowSource X =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ hp.liftMap (pairArrow p)
          (fun v => vertexOf (hp.edgeLift v) (1 : Fin 2)) hp.app_end_edgeLift
            hp.edgeLift_end := by
      refine Eq.trans (b := arrowsLift hp ≫ SSet.evalAt X (SSet.stdSimplex.obj₀Equiv.symm 0)) rfl ?_
      rw [← lift_const_uncurry, arrowsLift, MonoidalClosed.uncurry_curry]
    rw [e, NatTrans.comp_app_apply, liftMap_app_vertex]
    let v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌ :=
      (SSet.stdSimplex.obj₀Equiv.symm 0, q)
    have hv : (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) :
        pullback p (arrowSource S) ⟶ (Δ[1] : SSet.{u}) ⊗ _).app (op ⦋0⦌) q = v :=
      Prod.ext (show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :
        pullback p (arrowSource S) ⟶ (Δ[1] : SSet.{u})).app (op ⦋0⦌) q = v.1 from
          const_app_vertex _ q) rfl
    rw [hv]
    refine (hp.end_eq_start (v := (pairArrow p).app _ v) ?_).trans (hp.start_edgeLift v)
    rw [app_edgeLift, ← NatTrans.naturality_apply]
    refine congrArg ((pairArrow p).app _) (Prod.ext ?_ rfl)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun a => by fin_cases a <;> rfl)))

/-- Families of arrows of `X` with the same sources and the same images are equal. -/
theorem arrows_hom_ext {Z : SSet.{u}} {g g' : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (h₀ : g ≫ arrowSource X = g' ≫ arrowSource X)
    (h : g ≫ (ihom (Δ[1] : SSet.{u})).map p = g' ≫ (ihom (Δ[1] : SSet.{u})).map p) : g = g' := by
  refine MonoidalClosed.uncurry_injective (hp.hom_ext ?_ fun v => ?_)
  · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, h]
  · obtain ⟨t, z⟩ := v
    let f : ((Δ[1] : SSet.{u}) ⊗ Z : SSet.{u}) _⦋1⦌ :=
      (SSet.stdSimplex.objMk ⟨![0, SSet.stdSimplex.obj₀Equiv t], fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all⟩,
        Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
    have hz : Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
        (Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) = z ∧
        Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
        (Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) = z := by
      constructor <;> rw [← Functor.map_comp_apply, ← op_comp,
        show _ ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
        Functor.map_id_apply]
    have h1 : vertexOf f (1 : Fin 2) = (t, z) :=
      Prod.ext (SSet.stdSimplex.obj₀Equiv.injective rfl) hz.1
    have h0 : vertexOf f (0 : Fin 2) = (SSet.stdSimplex.obj₀Equiv.symm 0, z) :=
      Prod.ext (SSet.stdSimplex.obj₀Equiv.injective rfl) hz.2
    have hs : ∀ φ : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
        (MonoidalClosed.uncurry φ).app _ (SSet.stdSimplex.obj₀Equiv.symm 0, z) =
          (φ ≫ arrowSource X).app _ z := fun φ => by
      refine Eq.trans (congrArg ((MonoidalClosed.uncurry φ).app _) (Prod.ext ?_ rfl))
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (lift_const_uncurry φ (SSet.stdSimplex.obj₀Equiv.symm 0)) _) z)
      exact (show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :
        Z ⟶ (Δ[1] : SSet.{u})).app (op ⦋0⦌) z = _ from const_app_vertex _ z).symm
    have e : (MonoidalClosed.uncurry g).app _ f = (MonoidalClosed.uncurry g').app _ f := by
      refine hp.simplex_ext ?_ ?_
      · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
          ← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, h]
      · rw [vertexOf_app, vertexOf_app, h0, hs, hs, h₀]
    have := congrArg (vertexOf · (1 : Fin 2)) e
    rwa [vertexOf_app, vertexOf_app, h1] at this

end IsDiscreteLeftFibration

end InfinityCat
