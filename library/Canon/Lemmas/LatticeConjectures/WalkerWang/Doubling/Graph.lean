import Canon.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig

/-!
# Two copies of a ribbon graph with some edges exchanged

Take two copies of a ribbon graph with a branching, the second with all edges reversed, and cut
the edges marked by `τ`: each end of such an edge is joined to the same end in the other copy.
The result is a trivalent branched ribbon graph. Near the edges that are not cut the first copy
looks like the given graph, and every dart of a cut edge has as partner a dart with the same
labels read along the branching, so a configuration that is admissible at a set of vertices
extends to one that is admissible everywhere.

## Main definitions

* `LatticeConjectures.Doubling.map`: the doubled ribbon graph.
* `LatticeConjectures.Doubling.branch`: its branching.
* `LatticeConjectures.Doubling.point`, `LatticeConjectures.Doubling.down`: the points on the
  sides of its hexagons.

## Main results

* `LatticeConjectures.Doubling.isRoot_map_iff`: roots are those of the given graph.
* `LatticeConjectures.Doubling.joinPoint_point_mid`: across an edge that is not cut a point goes
  on in its copy.
-/

namespace LatticeConjectures.Doubling

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  (Γ : CombinatorialMapB D V E F) (b : {dir : E → D // Γ.IsBranching dir}) (τ : E → Bool)

/-- Whether a dart leaves its vertex along the branching. -/
def outward (d : D) : Bool :=
  decide (b.1 (Γ.edge d) = d)

/-- The other end of an edge is outward exactly when the dart is not. -/
theorem outward_flip (d : D) : outward Γ b (Γ.flip d) = !outward Γ b d := by
  unfold outward
  rw [edge_flip_apply]
  by_cases h : b.1 (Γ.edge d) = d
  · simp [h, (Γ.flip_ne d).symm]
  · simp [b.2.dir_edge_eq_flip h, Γ.flip_ne d]

/-- The other end: in the other copy on a cut edge, in the same copy otherwise. -/
def flipFun (x : D × Bool) : D × Bool :=
  if τ (Γ.edge x.1) then (x.1, !x.2) else (Γ.flip x.1, x.2)

omit [DecidableEq D] in
/-- Taking the other end twice gives the dart back. -/
theorem involutive_flipFun : Function.Involutive (flipFun Γ τ) := fun x => by
  cases h : τ (Γ.edge x.1)
  · simp [flipFun, h, edge_flip_apply, Γ.flip_flip]
  · simp [flipFun, h]

/-- The next dart at a vertex, copy by copy. -/
def rotPerm : Equiv.Perm (D × Bool) :=
  Equiv.prodCongrLeft fun _ => Γ.rot

/-- The other ends as a permutation. -/
def flipPerm : Equiv.Perm (D × Bool) :=
  (involutive_flipFun Γ τ).toPerm

/-- The edge of a dart of the two copies: a cut edge gives one edge at each of its ends. -/
def edgeFun (x : D × Bool) : E × Bool :=
  (Γ.edge x.1, if τ (Γ.edge x.1) then outward Γ b x.1 else x.2)

/-- The tail of an edge of the two copies. -/
def branchFun (x : E × Bool) : D × Bool :=
  if (if τ x.1 then !x.2 else x.2) then (Γ.flip (b.1 x.1), true) else (b.1 x.1, false)

/-- The tail is on its edge. -/
theorem edgeFun_branchFun (x : E × Bool) : edgeFun Γ b τ (branchFun Γ b τ x) = x := by
  obtain ⟨e, j⟩ := x
  have h1 : outward Γ b (b.1 e) = true := by simp [outward, b.2.1 e]
  have h2 : outward Γ b (Γ.flip (b.1 e)) = false := by simp [outward_flip, h1]
  cases h : τ e <;> cases j <;>
    simp [edgeFun, branchFun, h, h1, h2, b.2.1 e, edge_flip_apply]

omit [DecidableEq D] in
/-- A power of the rotation of the copies acts copy by copy. -/
theorem rotPerm_pow (n : ℕ) (d : D) (i : Bool) :
    (rotPerm Γ ^ n) (d, i) = ((Γ.rot ^ n) d, i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl

/-- The two darts of an edge of the copies. -/
theorem edgeFun_eq_iff (x y : D × Bool) :
    edgeFun Γ b τ x = edgeFun Γ b τ y ↔ y = x ∨ y = flipFun Γ τ x := by
  obtain ⟨d, i⟩ := x
  obtain ⟨d', i'⟩ := y
  constructor
  · intro h
    obtain ⟨he, hj⟩ := Prod.mk.inj h
    simp only at he hj
    rcases (Γ.edge_eq_iff d d').1 he with rfl | rfl
    · cases hτ : τ (Γ.edge d') <;> cases i <;> cases i' <;> simp_all [flipFun]
    · cases hτ : τ (Γ.edge d) <;> simp_all [flipFun, edge_flip_apply, outward_flip]
  · rintro (h | h)
    · rw [h]
    · rw [h]
      cases hτ : τ (Γ.edge d) <;> simp [flipFun, edgeFun, hτ, edge_flip_apply]

/-- The faces of the two copies: the cycles of their face permutation. -/
abbrev Face : Type u :=
  Quotient (Equiv.Perm.SameCycle.setoid ((rotPerm Γ)⁻¹ * flipPerm Γ τ))

/-- The two copies with the cut edges exchanged. -/
def map : CombinatorialMapB (D × Bool) (V × Bool) (E × Bool) (Face Γ τ) where
  rot := rotPerm Γ
  flip := flipPerm Γ τ
  vert x := (Γ.vert x.1, x.2)
  edge := edgeFun Γ b τ
  face x := Quotient.mk _ x
  flip_flip := involutive_flipFun Γ τ
  flip_ne x := by
    obtain ⟨d, i⟩ := x
    change flipFun Γ τ (d, i) ≠ (d, i)
    cases hτ : τ (Γ.edge d) <;> simp [flipFun, hτ, Γ.flip_ne]
  vert_surjective x := by
    obtain ⟨d, hd⟩ := Γ.vert_surjective x.1
    exact ⟨(d, x.2), Prod.ext hd rfl⟩
  edge_surjective x := ⟨branchFun Γ b τ x, edgeFun_branchFun Γ b τ x⟩
  face_surjective := Quotient.mk_surjective
  vert_eq_iff := by
    rintro ⟨d, i⟩ ⟨d', i'⟩
    constructor
    · intro h
      obtain ⟨h, rfl⟩ := Prod.mk.inj h
      obtain ⟨n, hn⟩ := ((Γ.vert_eq_iff d d').1 h).exists_nat_pow_eq
      exact ⟨n, by rw [zpow_natCast, rotPerm_pow, hn]⟩
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [rotPerm_pow] at hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hn
      exact Prod.ext (Γ.vert_rot_pow_apply d n).symm rfl
  edge_eq_iff := edgeFun_eq_iff Γ b τ
  face_eq_iff _ _ := Quotient.eq

/-- Leaving along the branching of the copies: outward in the first, inward in the second. -/
theorem branchFun_edgeFun_eq_iff (d : D) (i : Bool) :
    branchFun Γ b τ (edgeFun Γ b τ (d, i)) = (d, i) ↔ outward Γ b d = !i := by
  by_cases h : b.1 (Γ.edge d) = d
  · have h1 : outward Γ b d = true := decide_eq_true h
    cases hτ : τ (Γ.edge d) <;> cases i <;>
      simp [branchFun, edgeFun, hτ, h1, h, Γ.flip_ne d]
  · have h1 : outward Γ b d = false := decide_eq_false h
    have h2 := b.2.dir_edge_eq_flip h
    cases hτ : τ (Γ.edge d) <;> cases i <;>
      simp [branchFun, edgeFun, hτ, h1, h2, Γ.flip_flip, Γ.flip_ne d]

/-- The branching of the copies. -/
def branch : {dir : E × Bool → D × Bool // (map Γ b τ).IsBranching dir} :=
  ⟨branchFun Γ b τ, edgeFun_branchFun Γ b τ, fun v => by
    obtain ⟨⟨d, hd, ho⟩, ⟨d', hd', ho'⟩⟩ := b.2.2 v.1
    have h1 : outward Γ b d = true := decide_eq_true ho
    have h2 : outward Γ b d' = false := decide_eq_false ho'
    obtain ⟨v, i⟩ := v
    have key := branchFun_edgeFun_eq_iff Γ b τ
    cases i
    · exact ⟨⟨(d, false), Prod.ext hd rfl, (key d false).2 h1⟩,
        ⟨(d', false), Prod.ext hd' rfl, fun h => by simp [(key d' false).1 h] at h2⟩⟩
    · exact ⟨⟨(d', true), Prod.ext hd' rfl, (key d' true).2 h2⟩,
        ⟨(d, true), Prod.ext hd rfl, fun h => by simp [(key d true).1 h] at h1⟩⟩⟩

/-- The two copies are trivalent. -/
theorem isTrivalent_map (hΓ : Γ.IsTrivalent) : (map Γ b τ).IsTrivalent := fun x =>
  ⟨Prod.ext (hΓ.rot_rot_rot x.1) rfl, fun h => hΓ.rot_ne x.1 (congrArg Prod.fst h)⟩

/-- A dart of the first copy leaves as the dart does. -/
theorem branch_edge_fst (d : D) :
    (branch Γ b τ).1 ((map Γ b τ).edge (d, false)) = (d, false) ↔ b.1 (Γ.edge d) = d :=
  (branchFun_edgeFun_eq_iff Γ b τ d false).trans decide_eq_true_iff

/-- A dart of the second copy leaves when the dart does not. -/
theorem branch_edge_snd (d : D) :
    (branch Γ b τ).1 ((map Γ b τ).edge (d, true)) = (d, true) ↔ b.1 (Γ.edge d) ≠ d :=
  (branchFun_edgeFun_eq_iff Γ b τ d true).trans decide_eq_false_iff_not

/-- The roots of both copies are the roots of the graph. -/
theorem isRoot_map_iff (d : D) (i : Bool) :
    (map Γ b τ).IsRoot (branch Γ b τ).1 (d, i) ↔ Γ.IsRoot b.1 d := by
  have hr : ∀ e, (map Γ b τ).rot (e, i) = (Γ.rot e, i) := fun _ => rfl
  unfold CombinatorialMapB.IsRoot
  cases i
  · simp only [hr, ne_eq, branch_edge_fst]
  · simp only [hr, ne_eq, branch_edge_snd]
    tauto

variable (mid : E → Bool → ℕ) (corner : D → ℕ)

/-- The counts of points on the middles of the copies. -/
abbrev midCount (e : E × Bool) (top : Bool) : ℕ :=
  mid e.1 top

/-- The counts of points on the corners of the copies. -/
abbrev cornerCount (x : D × Bool) : ℕ :=
  corner x.1

variable {mid corner}

/-- A point in the copy `i`. -/
def point (i : Bool) (x : Γ.SidePoint mid corner) :
    (map Γ b τ).SidePoint (midCount mid) (cornerCount corner) :=
  ⟨(x.1, i), x.2⟩

/-- The point of the graph under a point of the copies. -/
def down (x : (map Γ b τ).SidePoint (midCount mid) (cornerCount corner)) :
    Γ.SidePoint mid corner :=
  ⟨x.1.1, x.2⟩

/-- A point is the point under it in its copy. -/
theorem point_down (x : (map Γ b τ).SidePoint (midCount mid) (cornerCount corner)) :
    point Γ b τ x.1.2 (down Γ b τ x) = x :=
  rfl

/-- Points of one copy are different. -/
theorem point_injective (i : Bool) :
    Function.Injective (point Γ b τ i (mid := mid) (corner := corner)) := fun _ _ h =>
  congrArg (down Γ b τ) h

omit [DecidableEq D] in
/-- Points with equal dart, side, sheet and number are equal. -/
theorem sidePoint_ext' {G : CombinatorialMapB (D × Bool) (V × Bool) (E × Bool) (Face Γ τ)}
    {m : E × Bool → Bool → ℕ} {k : D × Bool → ℕ} {x y : G.SidePoint m k} (h₁ : x.1 = y.1)
    (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2.1 = y.2.2.1) (h₄ : (x.2.2.2 : ℕ) = y.2.2.2) : x = y := by
  obtain ⟨d, c, t, n⟩ := x
  obtain ⟨d', c', t', n'⟩ := y
  dsimp only at h₁ h₂ h₃ h₄
  subst h₁ h₂ h₃
  rw [Fin.ext h₄]

/-- Across a corner a point stays in its copy. -/
theorem joinPoint_point_corner (i : Bool) : ∀ {x : Γ.SidePoint mid corner}, x.2.1 = true →
    joinPoint (point Γ b τ i x) = point Γ b τ i (joinPoint x)
  | ⟨_, true, _, _⟩, _ => rfl

/-- Across an edge that is not cut a point stays in its copy. -/
theorem joinPoint_point_mid (i : Bool) : ∀ {x : Γ.SidePoint mid corner}, x.2.1 = false →
    τ (Γ.edge x.1) = false → joinPoint (point Γ b τ i x) = point Γ b τ i (joinPoint x)
  | ⟨d, false, top, n⟩, _, hτ => by
    have h : (map Γ b τ).flip (d, i) = (Γ.flip d, i) := by
      change flipFun Γ τ (d, i) = _
      simp [flipFun, show τ (Γ.edge d) = false from hτ]
    exact sidePoint_ext' Γ τ h rfl rfl rfl

variable (i : Bool) (x y : Γ.SidePoint mid corner)

/-- Legs are counted in a copy as in the graph. -/
theorem legsPassed_point :
    legsPassed (point Γ b τ i x) (point Γ b τ i y) = legsPassed x y := by
  unfold legsPassed
  have h1 : ((x.1, i) = (y.1, i)) ↔ x.1 = y.1 := by simp
  have h2 : ((map Γ b τ).rot (x.1, i) = (y.1, i)) ↔ Γ.rot x.1 = y.1 :=
    ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
  simp only [point, h1, h2]
  congr

/-- Positions on a hexagon of a copy are those on the hexagon of the graph. -/
theorem arcPosition_point :
    arcPosition (point Γ b τ i x) (point Γ b τ i y) = arcPosition x y := by
  unfold arcPosition
  rw [legsPassed_point]
  rfl

end LatticeConjectures.Doubling
