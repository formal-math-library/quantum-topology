import Canon.InfinityCat.Adjunction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# An adjunction over a base whose triangle equalities have no witnesses over it

The one-cochains modulo two on the simplices form a contractible space over the space of
two-cocycles.  The identity of the one-cochains is adjoint to itself with the constant unit and
with the translation by a loop of the fibre as counit.  Both lie over the two-cocycles.  The loop
is contractible in the space of one-cochains, but not in the fibre, so the triangle equalities are
witnessed, but not over the two-cocycles.

Cochains have a value at all pairs or triples of vertices, not only at those in the order of the
simplex, and so there are more of them than normalised cochains of the simplex.

## Main results

* `InfinityCat.CochainTwist.twist`: the adjunction.
* `InfinityCat.CochainTwist.twist_over`: its unit and its counit lie over the two-cocycles.
* `InfinityCat.CochainTwist.not_witness`: no witness of a triangle equality does.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.CochainTwist

/-- The one-cochains modulo two on `n + 1` vertices, with values at the pairs in both orders. -/
def cochains (n : ℕ) : AddSubgroup (Fin (n + 1) → Fin (n + 1) → ZMod 2) where
  carrier := {c | ∀ i, c i i = 0}
  zero_mem' _ := rfl
  add_mem' ha hb i := by simp [ha i, hb i]
  neg_mem' ha i := by simp [ha i]

/-- Restriction of cochains along a map of vertices. -/
def restrict {a b : SimplexCategory} (θ : a ⟶ b) : cochains b.len →+ cochains a.len where
  toFun c := ⟨fun i j => c.1 (θ.toOrderHom i) (θ.toOrderHom j), fun _ => c.2 _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The simplicial abelian group of one-cochains. -/
def cochainGroup : SimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (cochains n.unop.len)
  map θ := AddCommGrpCat.ofHom (restrict θ.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The space of one-cochains. -/
abbrev cochainSpace : SSet.QCat.{0} :=
  ⟨cochainGroup ⋙ forget AddCommGrpCat,
    have : KanComplex (cochainGroup ⋙ forget AddCommGrpCat) :=
      DerivedGeometry.kanComplex_simplicialAddCommGrp _
    inferInstanceAs (Quasicategory (cochainGroup ⋙ forget AddCommGrpCat))⟩

/-- The space of two-cocycles modulo two, with values at the triples of vertices in any order.  The
interval with the ends `0` and `1` already has one that is not zero: its values at `(0, 1, 0)` and
`(1, 0, 1)` are `1`. -/
def cocycleSpace : SSet.{0} where
  obj n := {ω : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2 //
    (∀ i j, ω i i j = 0 ∧ ω i j j = 0) ∧
      ∀ i j l m, ω j l m + ω i l m + ω i j m + ω i j l = 0}
  map θ := ↾fun ω => ⟨fun i j l => ω.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)
    (θ.unop.toOrderHom l), fun _ _ => ω.2.1 _ _, fun _ _ _ _ => ω.2.2 _ _ _ _⟩

/-- The coboundary of one-cochains. -/
def coboundary : cochainSpace.obj ⟶ cocycleSpace where
  app n := ↾fun c : cochains n.unop.len => ⟨fun i j l => c.1 j l + c.1 i l + c.1 i j,
    fun i j => ⟨by simp [c.2 i, CharTwo.add_self_eq_zero],
      by simp [c.2 j, CharTwo.add_self_eq_zero]⟩,
    fun i j l m => by
      linear_combination (c.1 l m + c.1 j m + c.1 j l + c.1 i m + c.1 i l + c.1 i j) *
        CharTwo.two_eq_zero (R := ZMod 2)⟩

/-- Translation by the restrictions of a cochain. -/
def translate {n : ℕ} (e : cochains n) : cochainSpace.obj ⊗ Δ[n] ⟶ cochainSpace.obj where
  app k := ↾fun x : cochains k.unop.len × Δ[n].obj k =>
    x.1 + restrict (b := ⦋n⦌) (stdSimplex.objEquiv x.2) e

theorem translate_face {n : ℕ} (e : cochains (n + 1)) (i : Fin (n + 2)) :
    (cochainSpace.obj ◁ stdSimplex.δ i) ≫ translate e =
      translate (restrict (a := ⦋n⦌) (b := ⦋n + 1⦌) (SimplexCategory.δ i) e) := rfl

theorem translate_zero {n : ℕ} : translate (0 : cochains n) = fst _ _ := by
  ext k x
  exact add_zero (M := cochains k.unop.len) x.1

/-- Translation by a cocycle lies over the two-cocycles. -/
theorem translate_coboundary {n : ℕ} {e : cochains n}
    (he : ∀ i j l, e.1 j l + e.1 i l + e.1 i j = 0) :
    translate e ≫ coboundary = fst _ _ ≫ coboundary := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
    funext fun i => funext fun j => funext fun l => ?_)
  let s := (stdSimplex.objEquiv x.2).toOrderHom
  let c : cochains k.unop.len := x.1
  change (c.1 j l + e.1 (s j) (s l)) + (c.1 i l + e.1 (s i) (s l)) +
    (c.1 i j + e.1 (s i) (s j)) = c.1 j l + c.1 i l + c.1 i j
  linear_combination he (s i) (s j) (s l)

theorem ι₀_translate (e : cochains 1) : ι₀ ≫ translate e = 𝟙 cochainSpace.obj :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext <|
    funext fun _ => funext fun _ => (congrArg (_ + ·) (e.2 0)).trans (add_zero _))

theorem ι₁_translate (e : cochains 1) : ι₁ ≫ translate e = 𝟙 cochainSpace.obj :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext <|
    funext fun _ => funext fun _ => (congrArg (_ + ·) (e.2 1)).trans (add_zero _))

/-- The cochain of the edge with value one, a loop in the space of one-cochains. -/
def loop : cochains 1 := ⟨fun i j => if i = j then 0 else 1, fun _ => if_pos rfl⟩

/-- The cochain of the triangle that is the loop on the last edge and zero on the others. -/
def contraction : cochains 2 :=
  ⟨fun i j => if i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 then 1 else 0, fun i => by simp⟩

theorem contraction_faces :
    (cochainSpace.obj ◁ stdSimplex.δ 2) ≫ translate contraction = fst _ _ ∧
      (cochainSpace.obj ◁ stdSimplex.δ 0) ≫ translate contraction = translate loop ∧
      (cochainSpace.obj ◁ stdSimplex.δ 1) ≫ translate contraction = fst _ _ := by
  refine ⟨(translate_face contraction 2).trans ?_, (translate_face contraction 0).trans ?_,
    (translate_face contraction 1).trans ?_⟩
  · rw [← translate_zero]
    exact congrArg translate (Subtype.ext (by decide))
  · exact congrArg translate (Subtype.ext (by decide))
  · rw [← translate_zero]
    exact congrArg translate (Subtype.ext (by decide))

/-- The identity is adjoint to itself with the translation by the loop as counit. -/
def twist : Adjunction (𝟙 cochainSpace) (𝟙 cochainSpace) where
  unit := fst _ _
  counit := translate loop
  ι₀_unit := rfl
  ι₁_unit := rfl
  ι₀_counit := ι₀_translate loop
  ι₁_counit := ι₁_translate loop
  left_triangle := ⟨translate contraction, contraction_faces⟩
  right_triangle := ⟨translate contraction, contraction_faces⟩

/-- The unit and the counit lie over the two-cocycles. -/
theorem twist_over : twist.unit ≫ coboundary = fst _ _ ≫ coboundary ∧
    twist.counit ≫ coboundary = fst _ _ ≫ coboundary :=
  ⟨rfl, translate_coboundary (e := loop) (by decide)⟩

/-- No triangle of transformations over the two-cocycles has the faces of a triangle equality. -/
theorem not_witness {σ : cochainSpace.obj ⊗ Δ[2] ⟶ cochainSpace.obj}
    (hσ : σ ≫ coboundary = fst _ _ ≫ coboundary)
    (h₂ : (cochainSpace.obj ◁ stdSimplex.δ 2) ≫ σ = fst _ _)
    (h₀ : (cochainSpace.obj ◁ stdSimplex.δ 0) ≫ σ = translate loop)
    (h₁ : (cochainSpace.obj ◁ stdSimplex.δ 1) ≫ σ = fst _ _) : False := by
  let x : (cochainSpace.obj ⊗ Δ[2]).obj (op ⦋2⦌) :=
    ((0 : cochains 2), stdSimplex.objEquiv.symm (𝟙 _))
  let c : cochains 2 := σ.app (op ⦋2⦌) x
  have face (i : Fin 3) {f : cochainSpace.obj ⊗ Δ[1] ⟶ cochainSpace.obj}
      (hf : (cochainSpace.obj ◁ stdSimplex.δ i) ≫ σ = f) :
      c.1 (i.succAbove 0) (i.succAbove 1) = (show cochains 1 from
        f.app (op ⦋1⦌) ((0 : cochains 1), stdSimplex.objEquiv.symm (𝟙 _))).1 0 1 := by
    subst hf
    exact congrArg (fun c : cochains 1 => c.1 0 1)
      (NatTrans.naturality_apply σ (SimplexCategory.δ i).op x).symm
  have e := congrArg (fun ω : cocycleSpace.obj (op ⦋2⦌) => ω.1 0 1 2)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋2⦌)) x)
  change c.1 1 2 + c.1 0 2 + c.1 0 1 = 0 at e
  have e₂ : c.1 0 1 = 0 := face 2 h₂
  have e₀ : c.1 1 2 = 1 := face 0 h₀
  have e₁ : c.1 0 2 = 0 := face 1 h₁
  rw [e₀, e₁, e₂] at e
  exact absurd e (by decide)

end InfinityCat.CochainTwist
