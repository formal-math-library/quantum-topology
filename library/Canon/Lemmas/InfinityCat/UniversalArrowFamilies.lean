import Canon.Lemmas.InfinityCat.UniversalArrowTranspose

/-!
# Universal arrows by families

An edge `e : c ⟶ G d` sends a family of arrows from `d` to an object `y` to a family of arrows from
`c` to `G y`.  It is universal when this is a bijection of homotopy classes for families over every
simplicial set.

## Main results

* `InfinityCat.isUniversalArrow_of_bijective_families`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapSpace

section Functors

/-- The constant families of simplices over `K`. -/
abbrev constantMap (K X : SSet.{u}) : X ⟶ (ihom K).obj X :=
  MonoidalClosed.curry (snd K X)

/-- Constant families are natural in the values. -/
theorem constantMap_naturality (K : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) :
    constantMap K X ≫ (ihom K).map f = f ≫ constantMap K Y := by
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right, whiskerLeft_snd]

variable {C D : SSet.{u}}

/-- The constant family at a vertex is the constant map. -/
theorem constantMap_app (K : SSet.{u}) (x : D _⦋0⦌) :
    (constantMap K D).app _ x = MapEdge.mapVertex (SSet.const x) :=
  ((((Edge.id x).map (constantMap K D)).src_eq).symm.trans
    (MapEdge.mapEdge _ (ι₀_snd_edge (Edge.id x) K) (ι₁_snd_edge (Edge.id x) K)).src_eq)

/-- Edges with the same underlying simplex have the same class. -/
theorem homMk_eq_eqToHom_comp_eqToHom {X : SSet.{u}} {v w v' w' : X _⦋0⦌} (e : Edge v w)
    (e' : Edge v' w')
    (hv : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) v =
      Truncated.HomotopyCategory.mk v')
    (hw : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) w' =
      Truncated.HomotopyCategory.mk w)
    (h : e.edge = e'.edge) : Truncated.HomotopyCategory.homMk e.toTruncated =
      eqToHom hv ≫ Truncated.HomotopyCategory.homMk e'.toTruncated ≫ eqToHom hw := by
  obtain rfl : v = v' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : w = w' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  simp

variable [C.Quasicategory] {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}

omit [C.Quasicategory] in
variable (G) in
/-- The image of a constant family is the constant family at the image. -/
theorem mk_constantMap_app (K : SSet.{u}) (d : D _⦋0⦌) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj C))
      ((constantMap K C).app _ (G.app _ d)) =
        (SSet.hoFunctor.map ((ihom K).map G)).toFunctor.obj
          (Truncated.HomotopyCategory.mk ((constantMap K D).app _ d)) :=
  congrArg (fun f : D ⟶ (ihom K).obj C =>
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj C)) (f.app _ d))
      (constantMap_naturality K G).symm

/-- Identifications of the ends of a morphism can be cancelled. -/
theorem eqToHom_comp_comp_injective {E : Type*} [Category E] {x x' y y' : E} (p : x' = x)
    (q : y = y') {a b : x ⟶ y} (h : eqToHom p ≫ a ≫ eqToHom q = eqToHom p ≫ b ≫ eqToHom q) :
    a = b := by
  subst p q
  simpa using h

/-- Morphisms between identified objects come from morphisms between the objects. -/
theorem eqToHom_comp_comp_surjective {E : Type*} [Category E] {x x' y y' : E} (p : x' = x)
    (q : y = y') (b : x' ⟶ y') : ∃ a : x ⟶ y, eqToHom p ≫ a ≫ eqToHom q = b := by
  subst p q
  exact ⟨b, by simp⟩

/-- Identifications of objects can be moved to the ends of a composite. -/
theorem comp_map_eqToHom {E E' : Type*} [Category E] [Category E'] (F : E' ⥤ E) {x x' y y' : E'}
    (hx : x' = x) (hy : y = y') (a : x ⟶ y) {c c' z w w' : E} (hc : c' = c) (hw : w = F.obj x')
    (hz : z = w) (k : c ⟶ z) (b : z ⟶ w') (hw' : w' = F.obj y) {u : c' ⟶ w}
    (hu : u = eqToHom hc ≫ k ≫ eqToHom hz) (hF : F.map a = eqToHom (by rw [hz, hw, hx]) ≫ b ≫
      eqToHom hw') :
    u ≫ eqToHom hw ≫ F.map (eqToHom hx ≫ a ≫ eqToHom hy) =
      eqToHom hc ≫ (k ≫ b) ≫ eqToHom (hw'.trans (congrArg F.obj hy)) := by
  subst hx hy hc hw hz hw' hu
  simpa using congrArg (k ≫ ·) hF

/-- **Universal arrows by families**: an edge is universal if its constant families are universal in
  the
homotopy categories of families. -/
theorem isUniversalArrow_of_bijective_families [D.Quasicategory] {e : Edge c (G.app _ d)}
    (h : ∀ (K : SSet.{u}) (y : D _⦋0⦌), Function.Bijective fun
      α : (Truncated.HomotopyCategory.mk ((constantMap K D).app _ d) : hoFunctor.obj
        ((ihom K).obj D)) ⟶
        Truncated.HomotopyCategory.mk ((constantMap K D).app _ y) =>
          Truncated.HomotopyCategory.homMk (e.map (constantMap K C)).toTruncated ≫
            eqToHom (mk_constantMap_app G K d) ≫
              (SSet.hoFunctor.map ((ihom K).map G)).toFunctor.map α) :
    IsUniversalArrow G e := by
  have hD (M : SSet.{u}) (x : D _⦋0⦌) := congrArg
    (Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom M).obj D))) (constantMap_app M x)
  have key (M : SSet.{u}) (y : D _⦋0⦌) : ∃ (p : _ ) (q : _), ∀ ψ : M ⟶ SSet.mapSpace D d y,
      Truncated.HomotopyCategory.homMk (e.map (constantMap M C)).toTruncated ≫
        eqToHom (mk_constantMap_app G M d) ≫ (SSet.hoFunctor.map ((ihom M).map G)).toFunctor.map
          (eqToHom (hD M d) ≫ MapSpace.cls ψ ≫ eqToHom (hD M y).symm) =
      eqToHom p ≫ (edgeCls e M ≫ imageCls G ψ) ≫ eqToHom q := by
    refine ⟨congrArg _ (constantMap_app M c), (congrArg _ (constantMap_app M _)).symm.trans
      (mk_constantMap_app G M y), fun ψ => ?_⟩
    have h₁ : Truncated.HomotopyCategory.homMk (e.map (constantMap M C)).toTruncated =
        eqToHom (congrArg _ (constantMap_app M c)) ≫ edgeCls e M ≫
          eqToHom (congrArg _ (constantMap_app M _).symm) :=
      homMk_eq_eqToHom_comp_eqToHom _ (MapEdge.mapEdge _ (ι₀_snd_edge e M)
        (ι₁_snd_edge e M)) _ _ rfl
    have h₂ : (SSet.hoFunctor.map ((ihom M).map G)).toFunctor.map (MapSpace.cls ψ) =
        eqToHom (congrArg _ (congrArg MapEdge.mapVertex (const_comp _ _))) ≫ imageCls G ψ ≫
          eqToHom (congrArg _ (congrArg MapEdge.mapVertex (const_comp _ _).symm)) :=
      homMk_eq_eqToHom_comp_eqToHom ((MapEdge.mapEdge (family ψ) (ι₀_family ψ) (ι₁_family ψ)).map
        ((ihom M).map G)) (MapEdge.mapEdge (family ψ ≫ G) _ _) _ _ rfl
    exact comp_map_eqToHom _ _ _ _ _ _ _ _ _ _ h₁ h₂
  refine isUniversalArrow_of_families (fun y M χ => ?_) fun y M ψ χ hψ => ?_
  rotate_left
  · obtain ⟨p, q, k⟩ := key M y
    exact eqToHom_comp_comp_injective _ _ ((h M y).1 ((k ψ).trans
      ((congrArg (fun t => eqToHom p ≫ t ≫ eqToHom q) hψ).trans (k χ).symm)))
  · obtain ⟨p, q, k⟩ := key M y
    obtain ⟨α, hα⟩ := (h M y).2 (eqToHom p ≫ MapSpace.cls χ ≫ eqToHom q)
    obtain ⟨α', rfl⟩ := eqToHom_comp_comp_surjective (hD M d) (hD M y).symm α
    obtain ⟨a, a₀, a₁, ha⟩ := MapEdge.exists_cls_eq α'
    obtain ⟨ψ, rfl⟩ := exists_family_eq a a₀ a₁
    subst ha
    exact ⟨ψ, eqToHom_comp_comp_injective _ _ ((k ψ).symm.trans hα)⟩

end Functors

end InfinityCat
