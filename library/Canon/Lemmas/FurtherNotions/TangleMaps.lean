/-
The linear maps of the Reshetikhin–Turaev invariant for caps, cups and crossings.
-/
import Canon.Diagram.RegularIsotopy
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The linear maps of caps, cups and crossings

Let `V` be a plane with the basis `v₀`, `v₁` over a field with a number `q ≠ 0`.  Cautis and
Kamnitzer give a cap the tensor `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`, a cup the form with the values `q` at
`v₀ ⊗ v₁` and `-1` at `v₁ ⊗ v₀`, and a crossing a multiple of the braiding or of its inverse.

A sequence of layers acts on the functions of words in `v₀` and `v₁`, and these operators do not
change under the moves of isotopy.

## Main definitions

* `FurtherNotions.TangleMaps.capMap`, `cupMap`, `crossMap`: the maps between tensor powers of `V`.
* `FurtherNotions.TangleMaps.pathOp`: the operator of a sequence of layers.

## Main results

* `FurtherNotions.TangleMaps.pathOp_eq_of_move`, `pathOp_curl`: the moves keep the operators.

This file contains lemmas and auxiliary definitions only.
-/

namespace FurtherNotions.TangleMaps

open Diagram Diagram.Layered Piece

variable {F : Type*} [Field F] (q : F)

/-! ### The maps between tensor powers -/

/-- The words of `n` letters `v₀` (`false`) and `v₁` (`true`), a basis of the tensor power of the
plane. -/
abbrev Word (n : ℕ) : Type := {w : List Bool // w.length = n}

variable (F) in
/-- The `n`-th tensor power of the plane `V`, a tensor being given by its coordinates. -/
abbrev Power (n : ℕ) : Type _ := Word n → F

/-- The word `w` with the letters `a` and `b` put in at the place `i`. -/
def Word.insert {k : ℕ} (w : Word k) (i : Fin (k + 1)) (a b : Bool) : Word (k + 2) :=
  ⟨w.1.take i ++ [a, b] ++ w.1.drop i, by simp [w.2]; omega⟩

/-- The word `w` without the letters at the places `i` and `i + 1`. -/
def Word.erase {k : ℕ} (w : Word (k + 2)) (i : Fin (k + 1)) : Word k :=
  ⟨w.1.take i ++ w.1.drop (i + 2), by simp [w.2]; omega⟩

/-- The coordinates of the tensor `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁`. -/
def capTensor : Bool → Bool → F
  | true, false => q⁻¹
  | false, true => -1
  | _, _ => 0

/-- The map of a cap puts the tensor `q⁻¹ v₁ ⊗ v₀ - v₀ ⊗ v₁` in at the places `i` and `i + 1`. -/
def capMap (k : ℕ) (i : Fin (k + 1)) : Power F k →ₗ[F] Power F (k + 2) :=
  LinearMap.pi fun w => capTensor q (w.1.getD i false) (w.1.getD (i + 1) false) •
    LinearMap.proj (w.erase i)

/-- The map of a cup applies the form with the values `q` at `v₀ ⊗ v₁` and `-1` at `v₁ ⊗ v₀` to the
factors at the places `i` and `i + 1`. -/
def cupMap (k : ℕ) (i : Fin (k + 1)) : Power F (k + 2) →ₗ[F] Power F k :=
  LinearMap.pi fun w => q • LinearMap.proj (w.insert i false true) -
    LinearMap.proj (w.insert i true false)

/-- The map of a crossing of one of the four types.  With the braiding
`β = q ^ (1 / 2) (1 + q⁻¹ U)`, where `U` is a cup followed by a cap, these are
`-q ^ (3 / 2) β⁻¹`, `-q ^ (-3 / 2) β`, `-q ^ (-3 / 2) β⁻¹` and `-q ^ (3 / 2) β`. -/
def crossMap (l : Fin 4) (k : ℕ) (i : Fin (k + 1)) : Power F (k + 2) →ₗ[F] Power F (k + 2) :=
  let U := capMap q k i ∘ₗ cupMap q k i
  match l with
  | 0 => -q • (LinearMap.id + q • U)
  | 1 => -q⁻¹ • (LinearMap.id + q⁻¹ • U)
  | 2 => -q⁻¹ ^ 2 • (LinearMap.id + q • U)
  | 3 => -q ^ 2 • (LinearMap.id + q⁻¹ • U)

/-! ### The operators of layers -/

/-- The factor of the crossing of the strands `x` and `y`, the first one over when `o` is true. -/
def scale (x y o : Bool) : F :=
  if x = y then if o then -q else -q⁻¹ else if o then -q⁻¹ ^ 2 else -q ^ 2

/-- The value of the form of a cup on a tensor of degree two. -/
def cupForm (t : List Bool → F) : F := q * t [false, true] - t [true, false]

/-- The operator of a piece on functions of words. -/
def pieceOp : Piece Bool PEmpty.{1} → (List Bool → F) → List Bool → F
  | .inr (.inl _), t, [a, b] => capTensor q a b * t []
  | .inr (.inr (.inl _)), t, [] => cupForm q t
  | .inr (.inr (.inr (x, y, o))), t, [a, b] =>
    scale q x y o * (t [a, b] + (if o then q else q⁻¹) * (capTensor q a b * cupForm q t))
  | _, _, _ => 0

/-- The operator of a layer: that of its piece at its place. -/
def layerOp (l : Layer Bool PEmpty.{1}) (t : List Bool → F) (c : List Bool) : F :=
  pieceOp q l.2.1 (fun s => t (c.take l.1.length ++ s ++
    c.drop (l.1.length + (l.2.1.dom Bool.not PEmpty.elim).length)))
    ((c.drop l.1.length).take (l.2.1.dom Bool.not PEmpty.elim).length)

/-- The operator of a sequence of layers. -/
def pathOp (ls : List (Layer Bool PEmpty.{1})) (t : List Bool → F) : List Bool → F :=
  ls.foldr (layerOp q) t

/-- The operator of a composite is the composite of the operators. -/
theorem pathOp_append (A B : List (Layer Bool PEmpty.{1})) (t : List Bool → F) :
    pathOp q (A ++ B) t = pathOp q A (pathOp q B t) := by
  simp [pathOp]

/-- The operator of a layer at a word that is cut at its place. -/
theorem layerOp_eq (l : Layer Bool PEmpty.{1}) (t : List Bool → F) (a m b : List Bool)
    (ha : a.length = l.1.length) (hm : m.length = (l.2.1.dom Bool.not PEmpty.elim).length) :
    layerOp q l t (a ++ m ++ b) = pieceOp q l.2.1 (fun s => t (a ++ s ++ b)) m := by
  simp [layerOp, ← ha, ← hm, List.drop_append, List.drop_of_length_le]

/-- A piece reads its function at the words of its upper ends. -/
theorem pieceOp_congr (g : Piece Bool PEmpty.{1}) {t t' : List Bool → F}
    (h : ∀ s : List Bool, s.length = (g.cod Bool.not PEmpty.elim).length → t s = t' s)
    (m : List Bool) : pieceOp q g t m = pieceOp q g t' m := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    have h' := fun a b : Bool => h [a, b]
    rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨e, m⟩⟩⟩ <;>
      simp_all [pieceOp, Piece.cod, cupForm]

/-- Pieces side by side act in either order. -/
theorem pieceOp_comm (g g' : Piece Bool PEmpty.{1}) (t : List Bool → List Bool → F)
    (m m' : List Bool) :
    pieceOp q g (fun s => pieceOp q g' (t s) m') m =
      pieceOp q g' (fun r => pieceOp q g (fun s => t s r) m) m' := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    rcases g' with f | x' | x' | ⟨x', y', o'⟩
    · exact f.elim
    all_goals
      rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨e, m⟩⟩⟩ <;>
        rcases m' with _ | ⟨a', _ | ⟨b', _ | ⟨e', m'⟩⟩⟩ <;>
          simp only [pieceOp, cupForm, mul_zero, sub_zero, add_zero]
  all_goals ring

/-- A layer reads its function at the words of its upper ends. -/
theorem layerOp_congr (l : Layer Bool PEmpty.{1}) {t t' : List Bool → F}
    (h : ∀ s : List Bool, s.length = (l.cod Bool.not PEmpty.elim).length → t s = t' s)
    {c : List Bool} (hc : c.length = (l.dom Bool.not PEmpty.elim).length) :
    layerOp q l t c = layerOp q l t' c := by
  refine pieceOp_congr q _ (fun s hs => h _ ?_) _
  simp only [Layer.dom, Layer.cod, List.length_append] at hc ⊢
  simp [hs]
  omega

/-- A diagram reads its function at the words of its upper ends. -/
theorem pathOp_congr : ∀ {ls : List (Layer Bool PEmpty.{1})} {u v : List Bool}
    {t t' : List Bool → F}, IsPath Bool.not PEmpty.elim PEmpty.elim u ls v →
      (∀ s : List Bool, s.length = v.length → t s = t' s) →
        ∀ {c : List Bool}, c.length = u.length → pathOp q ls t c = pathOp q ls t' c
  | [], _, _, _, _, h, ht, _, hc => ht _ (hc.trans (congrArg List.length h))
  | l :: _, _, _, _, _, h, ht, _, hc =>
    layerOp_congr q l (fun _ hs => pathOp_congr h.2 ht hs) (hc.trans (congrArg List.length h.1))

/-- Straight strands at the sides of a layer keep their letters. -/
theorem layerOp_whisker (l : Layer Bool PEmpty.{1}) (p r : List Bool) (t : List Bool → F)
    (a c b : List Bool) (ha : a.length = p.length)
    (hc : c.length = (l.dom Bool.not PEmpty.elim).length) :
    layerOp q (Layer.whisker p r l) t (a ++ c ++ b) = layerOp q l (fun s => t (a ++ s ++ b)) c := by
  obtain ⟨p', g, r'⟩ := l
  simp only [Layer.dom, List.length_append] at hc
  obtain ⟨c₁, c₂, rfl, h₁⟩ : ∃ c₁ c₂, c = c₁ ++ c₂ ∧ c₁.length = p'.length :=
    ⟨c.take p'.length, c.drop p'.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨c₂, c₃, rfl, h₂⟩ : ∃ d₁ d₂, c₂ = d₁ ++ d₂ ∧
      d₁.length = (g.dom Bool.not PEmpty.elim).length :=
    ⟨c₂.take (g.dom Bool.not PEmpty.elim).length, c₂.drop (g.dom Bool.not PEmpty.elim).length,
      (List.take_append_drop _ _).symm, by simp at hc ⊢; omega⟩
  rw [show a ++ (c₁ ++ (c₂ ++ c₃)) ++ b = (a ++ c₁) ++ c₂ ++ (c₃ ++ b) by simp,
    layerOp_eq q _ _ _ _ _ (by simp [Layer.whisker, ha, h₁]) (by simp [Layer.whisker, h₂]),
    show c₁ ++ (c₂ ++ c₃) = c₁ ++ c₂ ++ c₃ by simp, layerOp_eq q _ _ _ _ _ h₁ h₂]
  simp [Layer.whisker]

/-- Straight strands at the sides of a diagram keep their letters. -/
theorem pathOp_whisker : ∀ {M : List (Layer Bool PEmpty.{1})} {u v : List Bool} (p r : List Bool)
    (t : List Bool → F) (a c b : List Bool), IsPath Bool.not PEmpty.elim PEmpty.elim u M v →
      a.length = p.length → c.length = u.length →
      pathOp q (M.map (Layer.whisker p r)) t (a ++ c ++ b) = pathOp q M (fun s => t (a ++ s ++ b)) c
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | l :: M, u, v, p, r, t, a, c, b, h, ha, hc => by
    have hc' : c.length = (l.dom Bool.not PEmpty.elim).length := by rw [hc, h.1]
    refine (layerOp_whisker q l p r _ a c b ha hc').trans (layerOp_congr q l (fun s hs => ?_) hc')
    exact pathOp_whisker p r t a s b h.2 ha hs

/-! ### The moves -/

/-- Pieces side by side are met in either order. -/
theorem pathOp_interchange (g g' : Piece Bool PEmpty.{1}) (m : List Bool) (f : List Bool → F)
    {a k b : List Bool} (ha : a.length = (g.dom Bool.not PEmpty.elim).length)
    (hk : k.length = m.length) (hb : b.length = (g'.dom Bool.not PEmpty.elim).length) :
    pathOp q [([], g, m ++ g'.dom Bool.not PEmpty.elim), (g.cod Bool.not PEmpty.elim ++ m, g', [])]
        f (a ++ k ++ b) =
      pathOp q [(g.dom Bool.not PEmpty.elim ++ m, g', []),
        ([], g, m ++ g'.cod Bool.not PEmpty.elim)] f (a ++ k ++ b) := by
  have h : ∀ (l : Layer Bool PEmpty.{1}) (t : List Bool → F) (p n r w : List Bool),
      w = p ++ n ++ r → p.length = l.1.length →
      n.length = (l.2.1.dom Bool.not PEmpty.elim).length →
      layerOp q l t w = pieceOp q l.2.1 (fun s => t (p ++ s ++ r)) n :=
    fun l t p n r w hw hp hn => hw ▸ layerOp_eq q l t p n r hp hn
  simp only [pathOp, List.foldr]
  rw [h _ _ [] a (k ++ b) _ (by simp) rfl ha, h _ _ (a ++ k) b [] _ (by simp) (by simp [ha, hk]) hb]
  refine (pieceOp_congr q g (fun s hs => ?_) a).trans
    ((pieceOp_comm q g g' (fun s r => f (s ++ k ++ r)) a b).trans
      (pieceOp_congr q g' (fun r _ => ?_) b))
  · simpa using h (g.cod Bool.not PEmpty.elim ++ m, g', []) f (s ++ k) b [] _ (by simp)
      (by simp [hs, hk]) hb
  · simpa using (h ([], g, m ++ g'.cod Bool.not PEmpty.elim) f [] a (k ++ r) _ rfl rfl ha).symm

/-- The operator of a cap at the left end. -/
theorem layerOp_cap (x : Bool) (r : List Bool) (f : List Bool → F) (a b : Bool) (c : List Bool) :
    layerOp q ([], cap x, r) f (a :: b :: c) = capTensor q a b * f c :=
  rfl

/-- The operator of a cap after one strand. -/
theorem layerOp_cons_cap (x p : Bool) (r : List Bool) (f : List Bool → F) (e a b : Bool)
    (c : List Bool) :
    layerOp q ([p], cap x, r) f (e :: a :: b :: c) = capTensor q a b * f (e :: c) :=
  rfl

/-- The operator of a cup at the left end. -/
theorem layerOp_cup (x : Bool) (r : List Bool) (f : List Bool → F) (c : List Bool) :
    layerOp q ([], cup x, r) f c = q * f (false :: true :: c) - f (true :: false :: c) :=
  rfl

/-- The operator of a cup after one strand. -/
theorem layerOp_cons_cup (x p : Bool) (r : List Bool) (f : List Bool → F) (e : Bool)
    (c : List Bool) : layerOp q ([p], cup x, r) f (e :: c) =
      q * f (e :: false :: true :: c) - f (e :: true :: false :: c) :=
  rfl

/-- The operator of a crossing at the left end. -/
theorem layerOp_cross (x y o : Bool) (r : List Bool) (f : List Bool → F) (a b : Bool)
    (c : List Bool) : layerOp q ([], cross x y o, r) f (a :: b :: c) =
      scale q x y o * (f (a :: b :: c) + (if o then q else q⁻¹) * (capTensor q a b *
        (q * f (false :: true :: c) - f (true :: false :: c)))) :=
  rfl

/-- The operator of a crossing after one strand. -/
theorem layerOp_cons_cross (x y o p : Bool) (r : List Bool) (f : List Bool → F) (e a b : Bool)
    (c : List Bool) : layerOp q ([p], cross x y o, r) f (e :: a :: b :: c) =
      scale q x y o * (f (e :: a :: b :: c) + (if o then q else q⁻¹) * (capTensor q a b *
        (q * f (e :: false :: true :: c) - f (e :: true :: false :: c)))) :=
  rfl

variable {q} (hq : q ≠ 0)
include hq

/-- The two zigzags are straight strands. -/
theorem pathOp_zigzag (x a : Bool) (f : List Bool → F) :
    pathOp q [([], cup x, [x]), ([x], cap x, [])] f [a] = f [a] ∧
      pathOp q [([!x], cup x, []), ([], cap x, [!x])] f [a] = f [a] := by
  simp only [pathOp, List.foldr, layerOp_cap, layerOp_cons_cap, layerOp_cup, layerOp_cons_cup]
  cases a <;> simp [capTensor, hq]

/-- The pitchfork moves below a cap and above a cup. -/
theorem pathOp_pitchfork (z x o a b e : Bool) (f : List Bool → F) :
    pathOp q [([!x], cross z x o, []), ([], cap x, [z])] f [a, b, e] =
        pathOp q [([], cross (!x) z (!o), [x]), ([z], cap x, [])] f [a, b, e] ∧
      pathOp q [([z], cup x, []), ([], cross z x o, [!x])] f [a] =
        pathOp q [([], cup x, [z]), ([x], cross (!x) z (!o), [])] f [a] := by
  have hs : scale q (!x) z (!o) = (if o then q else q⁻¹) * scale q z x o := by
    cases x <;> cases z <;> cases o <;> simp [scale] <;> field_simp
  simp only [pathOp, List.foldr, layerOp_cap, layerOp_cons_cap, layerOp_cup, layerOp_cons_cup,
    layerOp_cross, layerOp_cons_cross, hs]
  generalize scale q z x o = s
  constructor
  · cases o <;> cases a <;> cases b <;> cases e <;>
      simp only [capTensor, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true,
        if_false] <;> field_simp <;> ring
  · cases o <;> cases a <;>
      simp only [capTensor, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true,
        if_false] <;> field_simp <;> ring

/-- The second move: opposite crossings cancel. -/
theorem pathOp_cross_cross (x y o a b : Bool) (f : List Bool → F) :
    pathOp q [([], cross x y o, []), ([], cross y x (!o), [])] f [a, b] = f [a, b] := by
  have hs : scale q x y o * scale q y x (!o) = 1 := by
    cases x <;> cases y <;> cases o <;> simp [scale] <;> field_simp
  simp only [pathOp, List.foldr, layerOp_cross]
  generalize scale q x y o = s, scale q y x (!o) = s' at hs ⊢
  obtain ⟨h₀, rfl⟩ : s ≠ 0 ∧ s' = s⁻¹ :=
    ⟨left_ne_zero_of_mul_eq_one hs, eq_inv_of_mul_eq_one_right hs⟩
  cases o <;> cases a <;> cases b <;>
    simp only [capTensor, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] <;>
      field_simp <;> ring

/-- The third move. -/
theorem pathOp_braid (x y z o a b e : Bool) (f : List Bool → F) :
    pathOp q [([], cross x y o, [z]), ([y], cross x z o, []), ([], cross y z o, [x])] f [a, b, e] =
      pathOp q [([x], cross y z o, []), ([], cross x z o, [y]), ([z], cross x y o, [])] f
        [a, b, e] := by
  simp only [pathOp, List.foldr, layerOp_cross, layerOp_cons_cross]
  generalize scale q x y o = s, scale q x z o = s', scale q y z o = s''
  cases o <;> cases a <;> cases b <;> cases e <;>
    simp only [capTensor, Bool.false_eq_true, if_true, if_false] <;> field_simp <;> ring

/-- The first move, on both sides. -/
theorem pathOp_curl (x o a : Bool) (f : List Bool → F) :
    pathOp q [([x], cup x, []), ([], cross x x o, [!x]), ([x], cap (!x), [])] f [a] = f [a] ∧
      pathOp q [([], cup (!x), [x]), ([!x], cross x x o, []), ([], cap x, [x])] f [a] = f [a] := by
  simp only [pathOp, List.foldr, layerOp_cap, layerOp_cons_cap, layerOp_cup, layerOp_cons_cup,
    layerOp_cross, layerOp_cons_cross, scale]
  constructor <;> cases o <;> cases a <;>
    simp only [capTensor, Bool.false_eq_true, if_true, if_false] <;> field_simp <;> ring

/-- **The local moves keep the operators.** -/
theorem pathOp_eq_of_move {M M' : List (Layer Bool PEmpty.{1})}
    (hm : Move Bool.not PEmpty.elim PEmpty.elim M M') {s t : List Bool}
    (hs : IsPath Bool.not PEmpty.elim PEmpty.elim s M t) (f : List Bool → F) (c : List Bool)
    (hc : c.length = s.length) : pathOp q M f c = pathOp q M' f c := by
  rcases hm with ⟨g, g', m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ |
    ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, _⟩
  · have hc' : c.length = (g.dom Bool.not PEmpty.elim).length + m.length +
        (g'.dom Bool.not PEmpty.elim).length := by
      rw [hc, hs.1]
      simp [Layer.dom, Nat.add_assoc]
    rw [show c = c.take (g.dom Bool.not PEmpty.elim).length ++
      (c.drop (g.dom Bool.not PEmpty.elim).length).take m.length ++
        (c.drop (g.dom Bool.not PEmpty.elim).length).drop m.length by simp]
    exact pathOp_interchange q g g' m f (by simp; omega) (by simp; omega) (by simp; omega)
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (hc.trans (congrArg List.length hs.1))
    exact (pathOp_zigzag hq x a f).1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (hc.trans (congrArg List.length hs.1))
    exact (pathOp_zigzag hq x a f).2
  · obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.1 (hc.trans (congrArg List.length hs.1))
    exact (pathOp_pitchfork hq z x o a b e f).1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (hc.trans (congrArg List.length hs.1))
    exact (pathOp_pitchfork hq z x o a a a f).2
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (hc.trans (congrArg List.length hs.1))
    exact pathOp_cross_cross hq x y o a b f
  · obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.1 (hc.trans (congrArg List.length hs.1))
    exact pathOp_braid hq x y z o a b e f
  · exact f.elim

end FurtherNotions.TangleMaps
