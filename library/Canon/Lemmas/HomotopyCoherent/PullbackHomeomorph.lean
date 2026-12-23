/-
The homotopy colimit of a diagram that is concentrated on the image of a full embedding.
-/
import Canon.Lemmas.HomotopyCoherent.Pullback
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Combinatorics.Quiver.Cast

/-!
# Homotopy colimits of diagrams concentrated on a full subcategory

Let `φ : C' ⥤ C` be a fully faithful functor that is injective on objects, whose image is closed
under the morphisms that leave it: a morphism of `C` from an object of the image ends in the
image. Let `G` be a homotopy coherent diagram on `C` whose spaces at the objects outside the
image have one point. Then the homotopy colimit of `G` is the homotopy colimit of the
restriction of `G` along `φ`: a piece over a sequence of composable morphisms that starts
outside the image is collapsed to the base point, and a sequence that starts in the image
stays in it, so that it is the image of a unique sequence of `C'`.

The image is described by a map `ψ` from the objects of `C` to the objects of `C'` with
`ψ (φ c) = c`: an object `x` lies in the image when `φ (ψ x) = x`.

## Main definitions

* `HomotopyCoherentDiagram.unmapPath`: the sequence of `C'` over a sequence of `C` that starts
  in the image of `φ`.

* `HomotopyCoherentDiagram.Hocolim.pullbackHomeomorph`: the homeomorphism between the
  homotopy colimit of the restriction and the homotopy colimit of `G`.

## Main results

* `HomotopyCoherentDiagram.mapPath_unmapPath`, `HomotopyCoherentDiagram.unmapPath_mapPath`: the
  sequence over a sequence is sent to it by `φ`, and the sequence over the image of a sequence
  of `C'` is that sequence.
-/

universe v v' u u' w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

section Unmap

variable {φ : C' ⥤ C} (hφ : φ.FullyFaithful) (ψ : C → C')
  (hcl : ∀ {x y : C}, (x ⟶ y) → φ.obj (ψ x) = x → φ.obj (ψ y) = y)

include hcl in
/-- A sequence of composable morphisms that starts in the image of `φ` ends in it. -/
theorem map_obj_eq_of_path {x : C} (hx : φ.obj (ψ x) = x) :
    ∀ {y : C}, Quiver.Path x y → φ.obj (ψ y) = y
  | _, .nil => hx
  | _, .cons p f => hcl f (map_obj_eq_of_path hx p)

/-- The morphism of `C'` over a morphism of `C` between two objects of the image of `φ`. -/
def unmapHom {x y : C} (hx : φ.obj (ψ x) = x) (hy : φ.obj (ψ y) = y) (f : x ⟶ y) : ψ x ⟶ ψ y :=
  hφ.preimage (eqToHom hx ≫ f ≫ eqToHom hy.symm)

/-- The image under `φ` of the morphism over `f` is `f`, up to the equalities of the objects. -/
theorem map_unmapHom {x y : C} (hx : φ.obj (ψ x) = x) (hy : φ.obj (ψ y) = y) (f : x ⟶ y) :
    φ.map (unmapHom hφ ψ hx hy f) = eqToHom hx ≫ f ≫ eqToHom hy.symm :=
  hφ.map_preimage _

/-- The morphism over an identity is an identity. -/
theorem unmapHom_id {x : C} (hx : φ.obj (ψ x) = x) :
    unmapHom hφ ψ hx hx (𝟙 x) = 𝟙 (ψ x) := by
  apply hφ.map_injective
  rw [map_unmapHom]
  simp

/-- The morphism over a composite is the composite of the morphisms over the factors. -/
theorem unmapHom_comp {x y z : C} (hx : φ.obj (ψ x) = x) (hy : φ.obj (ψ y) = y)
    (hz : φ.obj (ψ z) = z) (f : x ⟶ y) (g : y ⟶ z) :
    unmapHom hφ ψ hx hz (f ≫ g) = unmapHom hφ ψ hx hy f ≫ unmapHom hφ ψ hy hz g := by
  apply hφ.map_injective
  rw [Functor.map_comp, map_unmapHom, map_unmapHom, map_unmapHom]
  simp

/-- The sequence of composable morphisms of `C'` over a sequence of `C` that starts in the
image of `φ`. -/
def unmapPath {x : C} (hx : φ.obj (ψ x) = x) :
    ∀ {y : C}, Quiver.Path x y → Quiver.Path (ψ x) (ψ y)
  | _, .nil => .nil
  | _, .cons p f => (unmapPath hx p).cons
      (unmapHom hφ ψ (map_obj_eq_of_path ψ hcl hx p) (hcl f (map_obj_eq_of_path ψ hcl hx p)) f)

/-- The sequence over a sequence has the same length. -/
theorem length_unmapPath {x : C} (hx : φ.obj (ψ x) = x) :
    ∀ {y : C} (p : Quiver.Path x y), (unmapPath hφ ψ hcl hx p).length = p.length
  | _, .nil => rfl
  | _, .cons p _ => congrArg (· + 1) (length_unmapPath hx p)

/-- The sequence over a concatenation is the concatenation of the sequences over the two
parts. -/
theorem unmapPath_comp {x y : C} (hx : φ.obj (ψ x) = x) (p : Quiver.Path x y) :
    ∀ {z : C} (q : Quiver.Path y z), unmapPath hφ ψ hcl hx (p.comp q) =
      (unmapPath hφ ψ hcl hx p).comp
        (unmapPath hφ ψ hcl (map_obj_eq_of_path ψ hcl hx p) q)
  | _, .nil => rfl
  | _, .cons q f => by
    change (unmapPath hφ ψ hcl hx (p.comp q)).cons _ = _
    rw [unmapPath_comp hx p q]
    rfl

/-- The sequence over a sequence of one morphism is the morphism over it. -/
theorem unmapPath_toPath {x y : C} (hx : φ.obj (ψ x) = x) (f : x ⟶ y) :
    unmapPath hφ ψ hcl hx f.toPath = (unmapHom hφ ψ hx (hcl f hx) f).toPath :=
  rfl

/-- Transporting a sequence along equalities of its ends, and then adding a morphism, is
adding the morphism and then transporting. -/
theorem cast_cons_eqToHom {x x' y y' z z' : C} (hx : x = x') (hy : y = y') (hz : z = z')
    (p : Quiver.Path x y) (f : y ⟶ z) :
    (p.cast hx hy).cons (eqToHom hy.symm ≫ f ≫ eqToHom hz) = (p.cons f).cast hx hz := by
  subst hx hy hz
  simp

/-- The image under `φ` of the sequence over `p` is `p`. -/
theorem mapPath_unmapPath {x : C} (hx : φ.obj (ψ x) = x) :
    ∀ {y : C} (p : Quiver.Path x y),
      φ.toPrefunctor.mapPath (unmapPath hφ ψ hcl hx p) =
        p.cast hx.symm (map_obj_eq_of_path ψ hcl hx p).symm
  | _, .nil => (Quiver.Path.cast_nil hx.symm).symm
  | z, .cons (b := y) p f => by
    have hy := map_obj_eq_of_path ψ hcl hx p
    have hz := hcl f hy
    change (φ.toPrefunctor.mapPath (unmapPath hφ ψ hcl hx p)).cons
      (φ.map (unmapHom hφ ψ hy hz f)) = _
    rw [mapPath_unmapPath hx p, map_unmapHom]
    exact cast_cons_eqToHom hx.symm hy.symm hz.symm p f

variable (hψ : ∀ c : C', ψ (φ.obj c) = c)

/-- One step of the computation of the sequence over the image of a sequence of `C'`. -/
theorem cons_unmapHom_map {x y z : C'} (P : Quiver.Path (ψ (φ.obj x)) (ψ (φ.obj y)))
    (p : Quiver.Path x y) (hP : P = p.cast (hψ x).symm (hψ y).symm) (f : y ⟶ z)
    (H₁ : φ.obj (ψ (φ.obj y)) = φ.obj y) (H₂ : φ.obj (ψ (φ.obj z)) = φ.obj z) :
    P.cons (unmapHom hφ ψ H₁ H₂ (φ.map f)) = (p.cons f).cast (hψ x).symm (hψ z).symm := by
  subst hP
  have h₁ : unmapHom hφ ψ H₁ H₂ (φ.map f) = eqToHom (hψ y) ≫ f ≫ eqToHom (hψ z).symm := by
    apply hφ.map_injective
    rw [map_unmapHom]
    simp [eqToHom_map]
  rw [h₁]
  exact cast_cons_eqToHom (hψ x).symm (hψ y).symm (hψ z).symm p f

/-- The sequence over the image of a sequence `p` of `C'` is `p`. -/
theorem unmapPath_mapPath {x : C'} :
    ∀ {y : C'} (p : Quiver.Path x y),
      unmapPath hφ ψ hcl (congrArg φ.obj (hψ x)) (φ.toPrefunctor.mapPath p) =
        p.cast (hψ x).symm (hψ y).symm
  | _, .nil => (Quiver.Path.cast_nil (hψ x).symm).symm
  | _, .cons p f =>
    cons_unmapHom_map hφ ψ hψ _ p (unmapPath_mapPath p) f _ _

end Unmap

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}

section Cast

omit [Category.{v} C] [∀ c, TopologicalSpace (X c)] in
/-- The base point, moved along an equality of objects, is the base point. -/
theorem cast_base {x x' : C} (h : x = x') : cast (congrArg X h) (base x) = base x' := by
  subst h
  rfl

omit [Category.{v} C] in
/-- Moving the points of a space of a diagram along an equality of objects is continuous. -/
theorem continuous_cast_obj {x x' : C} (h : x = x') :
    Continuous fun a : X x => cast (congrArg X h) a := by
  subst h
  exact continuous_id

/-- The map of a sequence moved along equalities of its two ends is the map of the sequence,
between the points moved along these equalities. -/
theorem map_cast (G : HomotopyCoherentDiagram X base) {x x' y y' : C} (hx : x = x')
    (hy : y = y') (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    G.map (p.cast hx hy) (fun j => t j, cast (congrArg X hx) a) =
      cast (congrArg X hy) (G.map p (fun j => t j, a)) := by
  subst hx hy
  rfl

/-- The point of the homotopy colimit over a sequence moved along equalities of its two ends is
the point over the sequence. -/
theorem Hocolim.mk_cast (G : HomotopyCoherentDiagram X base) {x x' y y' : C} (hx : x = x')
    (hy : y = y') (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    Hocolim.mk G (p.cast hx hy) (fun j => t j) (cast (congrArg X hx) a) =
      Hocolim.mk G p (fun j => t j) a := by
  subst hx hy
  rfl

end Cast

namespace Hocolim

variable {φ : C' ⥤ C} (hφ : φ.FullyFaithful) (ψ : C → C')
  (hcl : ∀ {x y : C}, (x ⟶ y) → φ.obj (ψ x) = x → φ.obj (ψ y) = y)
  (G : HomotopyCoherentDiagram X base)

open Classical in
/-- The function on the pieces of the homotopy colimit of `G` that sends a point over a
sequence that starts in the image of `φ` to the point with the same parameters over the
sequence of `C'` over it, and the points over the other sequences to the base point. -/
noncomputable def unpullbackCell ⦃x y : C⦄ (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) (a : X x) : (Hocolim (G.pullback φ)).right :=
  if hx : φ.obj (ψ x) = x then
    mk (G.pullback φ) (unmapPath hφ ψ hcl hx p)
      (fun j => t (Fin.cast (length_unmapPath hφ ψ hcl hx p) j)) (cast (congrArg X hx.symm) a)
  else (Hocolim (G.pullback φ)).pt

/-- The function on the pieces, over a sequence that starts in the image of `φ`. -/
theorem unpullbackCell_of_eq {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x)
    (hx : φ.obj (ψ x) = x) :
    unpullbackCell hφ ψ hcl G p (fun j => t j) a =
      mk (G.pullback φ) (unmapPath hφ ψ hcl hx p) (fun j => t j)
        (cast (congrArg X hx.symm) a) := by
  rw [unpullbackCell, dif_pos hx]
  rfl

/-- The function on the pieces, over a sequence that starts outside the image of `φ`. -/
theorem unpullbackCell_of_ne {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
    (a : X x) (hx : φ.obj (ψ x) ≠ x) :
    unpullbackCell hφ ψ hcl G p t a = (Hocolim (G.pullback φ)).pt := by
  rw [unpullbackCell, dif_neg hx]

variable (hpt : ∀ x : C, φ.obj (ψ x) ≠ x → ∀ a : X x, a = base x)

include hpt in
/-- The function on the pieces respects the identifications of the homotopy colimit of `G`, if
the spaces of `G` at the objects outside the image of `φ` have one point. -/
theorem cellsLift_unpullbackCell_eq :
    ∀ c c', HocolimRel G c c' →
      cellsLift (Hocolim (G.pullback φ)).pt (unpullbackCell hφ ψ hcl G) c =
        cellsLift (Hocolim (G.pullback φ)).pt (unpullbackCell hφ ψ hcl G) c' := by
  refine cellsLift_eq_of_hocolimRel G _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y q t a
    by_cases hx : φ.obj (ψ x) = x
    · rw [unpullbackCell_of_eq hφ ψ hcl G _ t a hx, unpullbackCell_of_eq hφ ψ hcl G _ _ a hx]
      have e₁ : unmapPath hφ ψ hcl hx ((𝟙 x : x ⟶ x).toPath.comp q) =
          (𝟙 (ψ x) : ψ x ⟶ ψ x).toPath.comp (unmapPath hφ ψ hcl hx q) := by
        rw [unmapPath_comp, unmapPath_toPath, unmapHom_id]
      exact (congrArg (fun P : Quiver.Path (ψ x) (ψ y) =>
        mk (G.pullback φ) P (fun j => t j) (cast (congrArg X hx.symm) a)) e₁).trans
          (mk_id_first (G.pullback φ) _ t _)
    · rw [unpullbackCell_of_ne hφ ψ hcl G _ _ a hx, unpullbackCell_of_ne hφ ψ hcl G _ _ a hx]
  · intro w x y z p f q t a
    by_cases hw : φ.obj (ψ w) = w
    · rw [unpullbackCell_of_eq hφ ψ hcl G _ t a hw, unpullbackCell_of_eq hφ ψ hcl G _ _ a hw]
      have hx := map_obj_eq_of_path ψ hcl hw p
      have hy := hcl f hx
      have e₁ : unmapPath hφ ψ hcl hw ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) =
          ((unmapPath hφ ψ hcl hw p).cons (unmapHom hφ ψ hx hy f)).comp
            ((𝟙 (ψ y) : ψ y ⟶ ψ y).toPath.comp (unmapPath hφ ψ hcl hy q)) := by
        rw [unmapPath_comp, unmapPath_comp, unmapPath_toPath, unmapHom_id]
        rfl
      have e₂ : unmapPath hφ ψ hcl hw ((p.cons f).comp q) =
          ((unmapPath hφ ψ hcl hw p).cons (unmapHom hφ ψ hx hy f)).comp
            (unmapPath hφ ψ hcl hy q) := by
        rw [unmapPath_comp]
        rfl
      have h₁ := mk_id_later (G.pullback φ) (unmapPath hφ ψ hcl hw p) (unmapHom hφ ψ hx hy f)
        (unmapPath hφ ψ hcl hy q) t (cast (congrArg X hw.symm) a)
      rw [length_unmapPath] at h₁
      exact ((congrArg (fun P : Quiver.Path (ψ w) (ψ z) =>
        mk (G.pullback φ) P (fun j => t j) (cast (congrArg X hw.symm) a)) e₁).trans h₁).trans
          (congrArg (fun P : Quiver.Path (ψ w) (ψ z) =>
            mk (G.pullback φ) P (fun j => merge p.length t j) (cast (congrArg X hw.symm) a))
            e₂.symm)
    · rw [unpullbackCell_of_ne hφ ψ hcl G _ _ a hw, unpullbackCell_of_ne hφ ψ hcl G _ _ a hw]
  · intro w x y z p f q t a ht
    by_cases hw : φ.obj (ψ w) = w
    · have hx := map_obj_eq_of_path ψ hcl hw p
      have hy := hcl f hx
      rw [unpullbackCell_of_eq hφ ψ hcl G _ t a hw,
        unpullbackCell_of_eq hφ ψ hcl G q (fun j => t (p.length + 1 + j)) _ hy]
      have e₁ : unmapPath hφ ψ hcl hw ((p.cons f).comp q) =
          ((unmapPath hφ ψ hcl hw p).cons (unmapHom hφ ψ hx hy f)).comp
            (unmapPath hφ ψ hcl hy q) := by
        rw [unmapPath_comp]
        rfl
      have h₁ := mk_zero (G.pullback φ) (unmapPath hφ ψ hcl hw p) (unmapHom hφ ψ hx hy f)
        (unmapPath hφ ψ hcl hy q) t (cast (congrArg X hw.symm) a)
        (by rw [length_unmapPath]; exact ht)
      rw [length_unmapPath hφ ψ hcl hw p] at h₁
      have e₃ : (G.pullback φ).map ((unmapPath hφ ψ hcl hw p).cons (unmapHom hφ ψ hx hy f))
          (fun j => t j, cast (congrArg X hw.symm) a) =
          cast (congrArg X hy.symm) (G.map (p.cons f) (fun j => t j, a)) := by
        have h₂ := mapPath_unmapPath hφ ψ hcl hw (p.cons f)
        have h₃ := map_cast G hw.symm hy.symm (p.cons f) t a
        rw [← h₂] at h₃
        exact h₃
      rw [e₃] at h₁
      exact (congrArg (fun P : Quiver.Path (ψ w) (ψ z) =>
        mk (G.pullback φ) P (fun j => t j) (cast (congrArg X hw.symm) a)) e₁).trans h₁
    · rw [unpullbackCell_of_ne hφ ψ hcl G _ _ a hw, hpt w hw a, G.map_base]
      by_cases hy : φ.obj (ψ y) = y
      · rw [unpullbackCell_of_eq hφ ψ hcl G q (fun j => t (p.length + 1 + j)) _ hy,
          cast_base hy.symm]
        exact (mk_base (G.pullback φ) _ _).symm
      · rw [unpullbackCell_of_ne hφ ψ hcl G _ _ _ hy]
  · intro w x y z z' p f g q t a ht
    by_cases hw : φ.obj (ψ w) = w
    · rw [unpullbackCell_of_eq hφ ψ hcl G _ t a hw, unpullbackCell_of_eq hφ ψ hcl G _ _ a hw]
      have hx := map_obj_eq_of_path ψ hcl hw p
      have hy := hcl f hx
      have hz := hcl g hy
      have e₁ : unmapPath hφ ψ hcl hw ((p.cons f).comp (g.toPath.comp q)) =
          ((unmapPath hφ ψ hcl hw p).cons (unmapHom hφ ψ hx hy f)).comp
            ((unmapHom hφ ψ hy hz g).toPath.comp (unmapPath hφ ψ hcl hz q)) := by
        rw [unmapPath_comp, unmapPath_comp, unmapPath_toPath]
        rfl
      have e₂ : unmapPath hφ ψ hcl hw ((p.cons (f ≫ g)).comp q) =
          ((unmapPath hφ ψ hcl hw p).cons
            (unmapHom hφ ψ hx hy f ≫ unmapHom hφ ψ hy hz g)).comp
              (unmapPath hφ ψ hcl hz q) := by
        rw [unmapPath_comp, ← unmapHom_comp]
        rfl
      have h₁ := mk_one (G.pullback φ) (unmapPath hφ ψ hcl hw p) (unmapHom hφ ψ hx hy f)
        (unmapHom hφ ψ hy hz g) (unmapPath hφ ψ hcl hz q) t (cast (congrArg X hw.symm) a)
        (by rw [length_unmapPath]; exact ht)
      rw [length_unmapPath] at h₁
      exact ((congrArg (fun P : Quiver.Path (ψ w) (ψ z') =>
        mk (G.pullback φ) P (fun j => t j) (cast (congrArg X hw.symm) a)) e₁).trans h₁).trans
          (congrArg (fun P : Quiver.Path (ψ w) (ψ z') =>
            mk (G.pullback φ) P (fun j => skip p.length t j) (cast (congrArg X hw.symm) a))
            e₂.symm)
    · rw [unpullbackCell_of_ne hφ ψ hcl G _ _ a hw, unpullbackCell_of_ne hφ ψ hcl G _ _ a hw]
  · intro x y z p f t a ht
    by_cases hx : φ.obj (ψ x) = x
    · rw [unpullbackCell_of_eq hφ ψ hcl G _ t a hx, unpullbackCell_of_eq hφ ψ hcl G _ t a hx]
      exact mk_one_last (G.pullback φ) (unmapPath hφ ψ hcl hx p) _ t _
        (by rw [length_unmapPath]; exact ht)
    · rw [unpullbackCell_of_ne hφ ψ hcl G _ _ a hx, unpullbackCell_of_ne hφ ψ hcl G _ _ a hx]
  · intro x y p t
    by_cases hx : φ.obj (ψ x) = x
    · obtain ⟨t', rfl⟩ := exists_eq_restrict t
      rw [unpullbackCell_of_eq hφ ψ hcl G _ t' _ hx, cast_base hx.symm]
      exact mk_base (G.pullback φ) _ _
    · exact unpullbackCell_of_ne hφ ψ hcl G _ _ _ hx

/-- The map from the homotopy colimit of `G` to the homotopy colimit of its restriction along
`φ`, for a diagram `G` whose spaces outside the image of `φ` have one point. -/
noncomputable def unpullbackMap : (Hocolim G).right → (Hocolim (G.pullback φ)).right :=
  lift G (Hocolim (G.pullback φ)).pt (unpullbackCell hφ ψ hcl G)
    (cellsLift_unpullbackCell_eq hφ ψ hcl G hpt)

/-- The map to the homotopy colimit of the restricted diagram is continuous. -/
theorem continuous_unpullbackMap : Continuous (unpullbackMap hφ ψ hcl G hpt) := by
  refine continuous_lift G _ _ _ fun x y p => ?_
  by_cases hx : φ.obj (ψ x) = x
  · have h : Continuous fun q : (Fin p.length → unitInterval) × X x =>
        ((fun j => q.1 (Fin.cast (length_unmapPath hφ ψ hcl hx p) j),
          cast (congrArg X hx.symm) q.2) :
          (Fin (unmapPath hφ ψ hcl hx p).length → unitInterval) × X (φ.obj (ψ x))) :=
      (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk
        ((continuous_cast_obj hx.symm).comp continuous_snd)
    refine ((continuous_mk (G.pullback φ) (unmapPath hφ ψ hcl hx p)).comp h).congr fun q => ?_
    rw [unpullbackCell, dif_pos hx]
    rfl
  · exact continuous_const.congr fun q => (unpullbackCell_of_ne hφ ψ hcl G p q.1 q.2 hx).symm

/-- The map to the homotopy colimit of the restricted diagram is inverse on the right to the
map from it. -/
theorem pullbackMap_unpullbackMap (z : (Hocolim G).right) :
    pullbackMap φ G (unpullbackMap hφ ψ hcl G hpt z) = z := by
  induction z using induction_on G with
  | base => rfl
  | @mk x y p t a =>
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    change pullbackMap φ G (unpullbackCell hφ ψ hcl G p (fun j => t' j) a) = _
    by_cases hx : φ.obj (ψ x) = x
    · rw [unpullbackCell_of_eq hφ ψ hcl G p t' a hx, pullbackMap_mk,
        mapPath_unmapPath hφ ψ hcl hx p]
      exact mk_cast G hx.symm _ p t' a
    · rw [unpullbackCell_of_ne hφ ψ hcl G p _ a hx, hpt x hx a, mk_base]
      rfl

variable (hψ : ∀ c : C', ψ (φ.obj c) = c)

include hψ in
/-- The map to the homotopy colimit of the restricted diagram is inverse on the left to the
map from it. -/
theorem unpullbackMap_pullbackMap (z : (Hocolim (G.pullback φ)).right) :
    unpullbackMap hφ ψ hcl G hpt (pullbackMap φ G z) = z := by
  induction z using induction_on (G.pullback φ) with
  | base => rfl
  | @mk x y p t a =>
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    refine (unpullbackCell_of_eq hφ ψ hcl G (φ.toPrefunctor.mapPath p) t' a
      (congrArg φ.obj (hψ x))).trans ?_
    refine (congrArg (fun P : Quiver.Path (ψ (φ.obj x)) (ψ (φ.obj y)) =>
      mk (G.pullback φ) P (fun j => t' j) (cast (congrArg X (congrArg φ.obj (hψ x)).symm) a))
      (unmapPath_mapPath hφ ψ hcl hψ p)).trans ?_
    exact mk_cast (G.pullback φ) (hψ x).symm (hψ y).symm p t' a

/-- **The homotopy colimit of a diagram concentrated on a full subcategory.** Let `φ : C' ⥤ C`
be a fully faithful functor and `ψ` a map on objects with `ψ (φ c) = c`, so that the objects
`x` with `φ (ψ x) = x` are those of the image of `φ`. If every morphism of `C` from an object
of the image ends in the image, and the spaces of the diagram `G` at the objects outside the
image have one point, then the map from the homotopy colimit of the restriction of `G` along
`φ` to the homotopy colimit of `G` is a homeomorphism. -/
noncomputable def pullbackHomeomorph :
    (Hocolim (G.pullback φ)).right ≃ₜ (Hocolim G).right where
  toFun := pullbackMap φ G
  invFun := unpullbackMap hφ ψ hcl G hpt
  left_inv := unpullbackMap_pullbackMap hφ ψ hcl G hpt hψ
  right_inv := pullbackMap_unpullbackMap hφ ψ hcl G hpt
  continuous_toFun := continuous_pullbackMap φ G
  continuous_invFun := continuous_unpullbackMap hφ ψ hcl G hpt

end Hocolim

end HomotopyCoherentDiagram
