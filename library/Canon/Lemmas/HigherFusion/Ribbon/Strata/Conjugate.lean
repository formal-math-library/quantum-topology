import Canon.Lemmas.HigherFusion.Ribbon.Regions.BundleIso
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# Conjugation of bundles over the simplex

Framed isomorphisms of the resolutions of a bundle over the simplex with other parts of products of
regions with cubes carry the link maps over, and so give another bundle, which is isomorphic to the
first.

## Main definitions

* `HigherFusion.Region.SimplexBundle.Conjugation`: the isomorphisms of the resolutions.
* `HigherFusion.Region.SimplexBundle.Conjugation.bundle`: the bundle that they give.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube)

variable {P : ParameterSpace} {n : ℕ}

/-- A framed map of a whole region restricts to sets of parameters. -/
theorem IsFramedMap.inter_params {R K : Region P} {U : Set P.Space} {ψ : P.Space → Fin 3 → ℝ}
    {F : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (hf : IsFramedMap R K U ψ F)
    (hU : U = R.space) (S : Set P.Point) :
    IsFramedMap (R.inter {x | x.2 ∈ S}) (K.inter {x | x.2 ∈ S}) (U ∩ {x | x.2 ∈ S})
      ((U ∩ {x | x.2 ∈ S}).indicator ψ) ((U ∩ {x | x.2 ∈ S}).indicator F) := by
  subst hU
  exact hf.restrict inter_subset_left inter_subset_left fun x hx =>
    and_congr_left fun _ => iff_of_true (hf.mapsTo x hx) hx

namespace SimplexBundle

/-- The link maps, as maps of the resolutions on the faces. -/
theorem isFramedMap_face (b : SimplexBundle P n) {i j : Fin (n + 1)} (h : i ≤ j) :
    IsFramedMap ((resolved (b.fibre j) (b.U j)).inter {x | x.2.2 ∈ face i j})
      ((resolved (b.fibre i) (b.U i)).pull (Prod.map id (lower h)))
      (b.U j ∩ {x | x.2.2 ∈ face i j}) (b.link i j h) (b.frame i j h) := by
  obtain ⟨O, hO, hOb⟩ := (b.isFramedMap i j h).exists_isOpen
  refine (b.isFramedMap i j h).congr_source rfl rfl hO (hOb.trans_subset inter_subset_left) ?_
  rw [← hOb]
  refine (congrArg (O ∩ ·) (congrArg (· ∩ _) (inter_eq_right.2 fun x hx =>
    (b.subset j x hx).1))).trans (inter_eq_right.2 ?_)
  exact hOb.trans_subset inter_subset_left

/-- Framed isomorphisms `map j` of the resolutions of a family `b` of bundles over the simplex with
open parts `U j` of products of regions with cubes, with their inverses `inv j`. -/
structure Conjugation (b : SimplexBundle P n) where
  /-- The new fibres. -/
  fibre : Fin (n + 1) → Region P
  /-- The new resolutions. -/
  U : ∀ j : Fin (n + 1), Set (P.prod (cube j)).Space
  /-- The isomorphisms. -/
  map : ∀ j : Fin (n + 1), (P.prod (cube j)).Space → Fin 3 → ℝ
  /-- Their homotopies of frames. -/
  mapFrame : ∀ j : Fin (n + 1), (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  /-- Their inverses. -/
  inv : ∀ j : Fin (n + 1), (P.prod (cube j)).Space → Fin 3 → ℝ
  /-- The homotopies of frames of these. -/
  invFrame : ∀ j : Fin (n + 1), (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  exists_isOpen : ∀ j, ∃ O, IsOpen O ∧
    U j = O ∩ (resolved (fibre j) {x | ∀ k, x.2.2 k ∈ Icc 0 1}).space
  generic : ∀ (j : Fin (n + 1)) (x : (P.prod (cube j)).Space), (x.1, x.2.1) ∈ (fibre j).space →
    (∀ k, x.2.2 k ∈ Ioc 0 1) → x ∈ U j
  isFramedMap_map : ∀ j, IsFramedMap (resolved (b.fibre j) (b.U j)) (resolved (fibre j) (U j))
    (b.U j) (map j) (mapFrame j)
  isFramedMap_inv : ∀ j, IsFramedMap (resolved (fibre j) (U j)) (resolved (b.fibre j) (b.U j))
    (U j) (inv j) (invFrame j)
  inv_map : ∀ j, ∀ x ∈ b.U j, inv j (map j x, x.2) = x.1 ∧
    ∀ t, invFrame j (map j x, x.2) t * mapFrame j x t = 1
  map_inv : ∀ j, ∀ x ∈ U j, map j (inv j x, x.2) = x.1 ∧
    ∀ t, mapFrame j (inv j x, x.2) t * invFrame j x t = 1

variable {b : SimplexBundle P n} (κ : b.Conjugation)

namespace Conjugation

/-- The new resolutions lie over the closed cubes. -/
theorem subset {j : Fin (n + 1)} {x : (P.prod (cube j)).Space} (hx : x ∈ κ.U j) :
    (x.1, x.2.1) ∈ (κ.fibre j).space ∧ ∀ k, x.2.2 k ∈ Icc 0 1 := by
  obtain ⟨O, -, h⟩ := κ.exists_isOpen j
  exact (h.le hx).2

/-- The inverses lead to the old resolutions. -/
theorem inv_mem {j : Fin (n + 1)} {x : (P.prod (cube j)).Space} (hx : x ∈ κ.U j) :
    (κ.inv j x, x.2) ∈ b.U j :=
  ((κ.isFramedMap_inv j).mapsTo x hx).2

/-- The isomorphisms lead to the new resolutions. -/
theorem map_mem {j : Fin (n + 1)} {x : (P.prod (cube j)).Space} (hx : x ∈ b.U j) :
    (κ.map j x, x.2) ∈ κ.U j :=
  ((κ.isFramedMap_map j).mapsTo x hx).2

/-- The link maps of the conjugate bundle. -/
def link (i j : Fin (n + 1)) (h : i ≤ j) : (P.prod (cube j)).Space → Fin 3 → ℝ :=
  (κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator fun x =>
    κ.map i (toLower h x (b.link i j h (κ.inv j x, x.2)))

/-- Their homotopies of frames. -/
def frame (i j : Fin (n + 1)) (h : i ≤ j) : (P.prod (cube j)).Space → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ :=
  (κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator fun x t =>
    κ.mapFrame i (toLower h x (b.link i j h (κ.inv j x, x.2))) t *
      (b.frame i j h (κ.inv j x, x.2) t * κ.invFrame j x t)

/-- The inverses on the faces. -/
theorem isFramedMap_inv_face (i : ℕ) (j : Fin (n + 1)) :
    IsFramedMap ((resolved (κ.fibre j) (κ.U j)).inter {x | x.2.2 ∈ face i j})
      ((resolved (b.fibre j) (b.U j)).inter {x | x.2.2 ∈ face i j})
      (κ.U j ∩ {x | x.2.2 ∈ face i j}) ((κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator (κ.inv j))
      ((κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator (κ.invFrame j)) :=
  (κ.isFramedMap_inv j).inter_params (inter_eq_right.2 fun _ hx => (κ.subset hx).1).symm
    {s | s.2 ∈ face i j}

/-- The link maps of the conjugate bundle are framed maps. -/
theorem isFramedMap_link (i j : Fin (n + 1)) (h : i ≤ j) :
    IsFramedMap (resolved (κ.fibre j) {x | x.2.2 ∈ face i j})
      ((resolved (κ.fibre i) (κ.U i)).pull (Prod.map id (lower h)))
      (κ.U j ∩ {x | x.2.2 ∈ face i j}) (κ.link i j h) (κ.frame i j h) := by
  have h₁ := κ.isFramedMap_inv_face i j
  have h₂ := b.isFramedMap_face h
  have h₃ := Map.isFramedMap_pull (P := P.prod (cube j)) (Q := P.prod (cube i))
    ⟨_, _, _, κ.isFramedMap_map i⟩ (isSmooth_lower h)
  have e₁ : ∀ x ∈ κ.U j ∩ {x | x.2.2 ∈ face i j},
    (κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator (κ.inv j) x = κ.inv j x :=
      fun x hx => indicator_of_mem hx _
  have e₂ : ∀ x ∈ κ.U j ∩ {x | x.2.2 ∈ face i j},
    (κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator (κ.invFrame j) x = κ.invFrame j x :=
      fun x hx => indicator_of_mem hx _
  have h₄ := h₁.comp h₂ fun x hx => by
    rw [e₁ x hx]
    exact ⟨κ.inv_mem hx.1, hx.2⟩
  have h₅ := h₄.comp h₃ fun x hx => h₄.mapsTo x hx |>.2
  obtain ⟨O', hO', hOκ⟩ := κ.exists_isOpen j
  have e₃ : ∀ x ∈ κ.U j ∩ {x | x.2.2 ∈ face i j}, (κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator
      (fun x => b.link i j h ((κ.U j ∩ {x | x.2.2 ∈ face i j}).indicator (κ.inv j) x, x.2)) x =
        b.link i j h (κ.inv j x, x.2) := fun x hx =>
    (indicator_of_mem hx _).trans (by rw [e₁ x hx])
  refine (congrArg₂ (IsFramedMap _ _ _) ?_ ?_).mp (h₅.congr_source
    (R' := resolved (κ.fibre j) {x | x.2.2 ∈ face i j}) rfl rfl hO' ?_ ?_)
  · refine indicator_congr fun x hx => ?_
    rw [e₃ x hx]
    rfl
  · refine indicator_congr fun x hx => funext fun t => ?_
    rw [e₃ x hx]
    refine congrArg (_ * ·) ((congrFun (indicator_of_mem hx _) t).trans ?_)
    rw [e₁ x hx, e₂ x hx]
  · exact inter_subset_left.trans (hOκ.trans_subset inter_subset_left)
  · refine Set.ext fun x => and_congr_right fun hx => ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h =>
      ⟨h.1.1, h.2⟩⟩
    exact hOκ.ge ⟨hx, h.1, h.2.1⟩

/-- The link maps on the faces. -/
theorem link_eq {i j : Fin (n + 1)} (h : i ≤ j) {x : (P.prod (cube j)).Space} (hx : x ∈ κ.U j)
    (hi : x.2.2 ∈ face i j) :
    κ.link i j h x = κ.map i (toLower h x (b.link i j h (κ.inv j x, x.2))) :=
  indicator_of_mem (s := κ.U j ∩ {x | x.2.2 ∈ face i j}) ⟨hx, hi⟩ _

/-- Their homotopies of frames on the faces. -/
theorem frame_eq {i j : Fin (n + 1)} (h : i ≤ j) {x : (P.prod (cube j)).Space} (hx : x ∈ κ.U j)
    (hi : x.2.2 ∈ face i j) (t : unitInterval) :
    κ.frame i j h x t = κ.mapFrame i (toLower h x (b.link i j h (κ.inv j x, x.2))) t *
      (b.frame i j h (κ.inv j x, x.2) t * κ.invFrame j x t) :=
  congrFun (indicator_of_mem (s := κ.U j ∩ {x | x.2.2 ∈ face i j}) ⟨hx, hi⟩ _) t

/-- **The conjugate bundle.** -/
def bundle : SimplexBundle P n where
  fibre := κ.fibre
  U := κ.U
  link := κ.link
  frame := κ.frame
  subset _ _ hx := κ.subset hx
  generic := κ.generic
  isFramedMap := κ.isFramedMap_link
  refl j x hx := by
    have hj : x.2.2 ∈ face j j := ⟨(κ.subset hx).2, fun h => absurd h (lt_irrefl _)⟩
    have hb := b.refl j _ (κ.inv_mem hx)
    have e : toLower le_rfl x (b.link j j le_rfl (κ.inv j x, x.2)) = (κ.inv j x, x.2) :=
      Prod.ext hb.1 rfl
    rw [κ.link_eq _ hx hj, e]
    refine ⟨(κ.map_inv j x hx).1, fun t => ?_⟩
    rw [κ.frame_eq _ hx hj, e, hb.2, one_mul]
    exact (κ.map_inv j x hx).2 t
  trans i j k h h' x hx hi hj := by
    have hb := b.trans i j k h h' _ (κ.inv_mem hx) hi hj
    let y : (P.prod (cube k)).Space := (κ.inv k x, x.2)
    let w : (P.prod (cube j)).Space := toLower h' x (b.link j k h' y)
    have hw : w ∈ b.U j := b.toLower_mem h' (κ.inv_mem hx) hj
    let z : (P.prod (cube j)).Space := toLower h' x (κ.map j w)
    have hz : z ∈ κ.U j := κ.map_mem hw
    have hi' : z.2.2 ∈ face i j := lower_mem_face h' hi
    have e : (κ.inv j z, z.2) = w := Prod.ext (κ.inv_map j w hw).1 rfl
    have e' := (κ.inv_map j w hw).2
    have l := κ.link_eq h hz hi'
    have f := κ.frame_eq h hz hi'
    rw [e] at l f
    rw [κ.link_eq h' hx hj, κ.link_eq _ hx hi]
    refine ⟨l.trans (congrArg (fun y => κ.map i (toLower (h.trans h') x y)) hb.1), fun t => ?_⟩
    rw [κ.frame_eq h' hx hj, κ.frame_eq _ hx hi, ← hb.1, ← hb.2 t]
    have key (a b c d e g : Matrix (Fin 3) (Fin 3) ℝ) (h : c * d = 1) :
        a * (b * c) * (d * (e * g)) = a * (b * e * g) := by
      rw [mul_assoc a, mul_assoc b, ← mul_assoc c, h, one_mul, mul_assoc b]
    exact (congrArg (· * _) (f t)).trans (key _ _ _ _ _ _ (e' t))

end Conjugation

end SimplexBundle

end HigherFusion.Region

end
