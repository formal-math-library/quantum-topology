/-
Normal forms of the points of the homotopy colimit of a homotopy coherent diagram.
-/
import Canon.Lemmas.HomotopyCoherent.Chain

/-!
# Normal forms in a homotopy colimit

The homotopy colimit of a homotopy coherent diagram `F` is a quotient of a disjoint union of
pieces `[0, 1]^n × F x₀`. This file shows that every point other than the base point has a
representative `(fₙ, …, f₁; t₁, …, tₙ; a)` which is *reduced*: no `fᵢ` is an identity, every
`tᵢ` lies strictly between `0` and `1`, and `a` is not the base point.

The reduced representative is computed by reading a chain from its starting point on. The
morphisms read so far are kept as a reduced chain together with a *tail*, the composite of the
last morphisms whose parameter was `1`. A morphism with parameter `1` is composed into the
tail; at a parameter `0` the chain read so far is applied to its point and the reading starts
again; a morphism that makes the tail an identity disappears and its parameter multiplies the
parameter before it; every other morphism is added to the reduced chain, composed with the
tail. The laws of a homotopy coherent diagram say that the points of the homotopy colimit are
not changed by these steps.

## Main definitions

* `HomotopyCoherentDiagram.OpenForm X y`: a chain followed by a tail that ends at `y`.
* `HomotopyCoherentDiagram.Chain.nf F c`: the open form that the chain `c` is reduced to, or
  `none` if `c` is identified with the base point.
* `HomotopyCoherentDiagram.Chain.IsReduced pt c`: the chain `c` is reduced.

## Main results

* `HomotopyCoherentDiagram.Chain.toPoint_eq_closeOpt_nf`: a chain and the chain of its open
  form have the same point in the homotopy colimit.
* `HomotopyCoherentDiagram.Hocolim.eq_pt_or_eq_toPoint`: every point of the homotopy colimit
  is the base point or the point of a reduced chain.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C] {X : C → Type w}

/-- A sequence of morphisms whose last morphism is followed by more morphisms: the last
morphism and what follows it, as one sequence. -/
theorem cons_comp_eq {x y z w : C} (p : Quiver.Path x y) (e : y ⟶ z) (q : Quiver.Path z w) :
    (p.cons e).comp q = p.comp (e.toPath.comp q) := by
  rw [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc]

/-- Removing the term of index `n` from a sequence glued at `n` removes the first term of the
second sequence. -/
theorem skip_glue_push (n : ℕ) (t τ : ℕ → unitInterval) (s : unitInterval) (j : ℕ) :
    skip n (glue n t (push s τ)) j = glue n t τ j := by
  rcases Nat.lt_or_ge j n with h | h
  · rw [skip_of_lt _ h, glue_of_lt _ _ h, glue_of_lt _ _ h]
  · obtain ⟨i, rfl⟩ : ∃ i, j = n + i := ⟨j - n, by omega⟩
    rw [skip_of_le _ h, show n + i + 1 = n + (i + 1) by omega, glue_add, glue_add]
    rfl

/-- An *open form* that ends at `y`: a chain from `src` to `mid` and a morphism, the tail,
from `mid` to `y`. It stands for the chain followed by the tail with a parameter that is not
yet known. -/
structure OpenForm (X : C → Type w) (y : C) where
  /-- The object at which the chain starts. -/
  src : C
  /-- The object at which the chain ends and the tail starts. -/
  mid : C
  /-- The chain. -/
  chain : Chain X src mid
  /-- The tail. -/
  tail : mid ⟶ y

variable [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt)

namespace Chain

/-- The image of the point of a chain under the map of the diagram for the morphisms of the
chain followed by one more morphism `g`, at the parameters of the chain. -/
def value {x y z : C} (c : Chain X x y) (g : y ⟶ z) : X z :=
  F.map (c.path.cons g) (fun j => c.par j, c.point)

open Classical in
/-- One step of the reduction: the chain `c` is followed by the morphism `k` with the
parameter `s`. If `s = 1` the morphism becomes the tail. If `s = 0` the chain is applied to its
point and a new chain starts at the image, unless the image is the base point. Otherwise, if
`k` is an identity it disappears and `s` multiplies the last parameter of `c`, and if not, `k`
is added to the chain with the parameter `s`. -/
noncomputable def stepAux {x y z : C} (c : Chain X x y) (k : y ⟶ z) (s : unitInterval) :
    Option (OpenForm X z) :=
  if s = 1 then some ⟨x, y, c, k⟩
  else if s = 0 then
    if value F c k = pt z then none else some ⟨z, z, nil (value F c k), 𝟙 z⟩
  else if IsIdentity k then some ⟨x, y, c.scaleLast s, k⟩
  else some ⟨x, z, cons c k s, 𝟙 z⟩

/-- One step of the reduction of an open form: the tail is composed with the next morphism
`f`, which comes with the parameter `s`. -/
noncomputable def step {y z : C} (o : OpenForm X y) (f : y ⟶ z) (s : unitInterval) :
    Option (OpenForm X z) :=
  stepAux F o.chain (o.tail ≫ f) s

open Classical in
/-- The open form to which a chain is reduced, or `none` if the chain is identified with the
base point of the homotopy colimit. -/
noncomputable def nf {x : C} : ∀ {y : C}, Chain X x y → Option (OpenForm X y)
  | _, nil a => if a = pt x then none else some ⟨x, x, nil a, 𝟙 x⟩
  | _, cons c f s => (nf c).bind fun o => step F o f s

/-- The reduction of a chain with one more morphism: reduce the chain, then take one step with the
last morphism and its parameter. -/
theorem nf_cons {x y z : C} (c : Chain X x y) (f : y ⟶ z) (s : unitInterval) :
    nf F (cons c f s) = (nf F c).bind fun o => step F o f s :=
  rfl

/-- A chain without morphisms whose point is not the base point is reduced to itself, with an
identity as tail. -/
theorem nf_nil_of_ne {x : C} {a : X x} (h : a ≠ pt x) :
    nf F (nil a) = some ⟨x, x, nil a, 𝟙 x⟩ :=
  if_neg h

/-- A chain without morphisms whose point is the base point is reduced to `none`. -/
theorem nf_nil_of_eq {x : C} {a : X x} (h : a = pt x) : nf F (nil a) = none :=
  if_pos h

/-- At the parameter `1` the step keeps the chain and makes the morphism the tail. -/
theorem stepAux_one {x y z : C} (c : Chain X x y) (k : y ⟶ z) :
    stepAux F c k 1 = some ⟨x, y, c, k⟩ :=
  if_pos rfl

open Classical in
/-- At the parameter `0` the step applies the chain to its point: a new chain starts at the image,
unless the image is the base point. -/
theorem stepAux_zero {x y z : C} (c : Chain X x y) (k : y ⟶ z) :
    stepAux F c k 0 =
      if value F c k = pt z then none else some ⟨z, z, nil (value F c k), 𝟙 z⟩ := by
  rw [stepAux, if_neg (zero_ne_one' unitInterval), if_pos rfl]

/-- At a parameter other than `0` and `1` an identity disappears, and its parameter multiplies the
last parameter of the chain. -/
theorem stepAux_of_isIdentity {x y z : C} (c : Chain X x y) {k : y ⟶ z} {s : unitInterval}
    (h1 : s ≠ 1) (h0 : s ≠ 0) (hk : IsIdentity k) :
    stepAux F c k s = some ⟨x, y, c.scaleLast s, k⟩ := by
  rw [stepAux, if_neg h1, if_neg h0, if_pos hk]

/-- At a parameter other than `0` and `1` a morphism that is not an identity is added to the chain
with its parameter. -/
theorem stepAux_of_not_isIdentity {x y z : C} (c : Chain X x y) {k : y ⟶ z} {s : unitInterval}
    (h1 : s ≠ 1) (h0 : s ≠ 0) (hk : ¬ IsIdentity k) :
    stepAux F c k s = some ⟨x, z, cons c k s, 𝟙 z⟩ := by
  rw [stepAux, if_neg h1, if_neg h0, if_neg hk]

/-- The value of a chain depends only on its morphisms, its parameters and its point. -/
theorem value_eq {x y z : C} (c : Chain X x y) (g : y ⟶ z) (p : Quiver.Path x y)
    (t : ℕ → unitInterval) (a : X x) (hp : c.path = p)
    (ht : ∀ j, j < p.length → c.par j = t j) (ha : c.point = a) :
    value F c g = F.map (p.cons g) (fun j => t j, a) :=
  map_congr_of_eq F (congrArg (fun q => Quiver.Path.cons q g) hp)
    (fun j hj => ht j (by
      subst hp
      exact Nat.lt_of_succ_lt_succ hj)) ha

/-- The value of the chain of a cell. -/
theorem value_ofCell {x y z : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x)
    (g : y ⟶ z) : value F (ofCell p t a) g = F.map (p.cons g) (fun j => t j, a) :=
  value_eq F _ g p t a (path_ofCell p t a) (fun _ hj => par_ofCell p t a hj)
    (point_ofCell p t a)

end Chain

namespace OpenForm

/-- The point of the homotopy colimit of an open form followed by the morphism `g` and the
further morphisms `q`, with the parameters `τ`. -/
def toPointOpen {y : C} (o : OpenForm X y) {z w : C} (g : y ⟶ z) (q : Quiver.Path z w)
    (τ : ℕ → unitInterval) : (Hocolim F).right :=
  Hocolim.mk F ((o.chain.path.cons (o.tail ≫ g)).comp q)
    (fun j => glue o.chain.path.length o.chain.par τ j) o.chain.point

end OpenForm

/-- The value of `OpenForm.toPointOpen` on an open form, and the base point on `none`. -/
def mkOpt {y : C} (o : Option (OpenForm X y)) {z w : C} (g : y ⟶ z) (q : Quiver.Path z w)
    (τ : ℕ → unitInterval) : (Hocolim F).right :=
  o.elim (Hocolim F).pt fun o => o.toPointOpen F g q τ

/-- The point of the chain of an open form, without its tail, and the base point on `none`. -/
def closeOpt {y : C} (o : Option (OpenForm X y)) : (Hocolim F).right :=
  o.elim (Hocolim F).pt fun o => o.chain.toPoint F

namespace Chain

/-- **The points of the homotopy colimit are not changed by a step of the reduction**, when
more morphisms follow. -/
theorem mkOpt_stepAux {x y z w w' : C} (c : Chain X x y) (k : y ⟶ z) (s : unitInterval)
    (g : z ⟶ w) (q : Quiver.Path w w') (τ : ℕ → unitInterval) :
    mkOpt F (stepAux F c k s) g q τ =
      Hocolim.mk F ((c.path.cons k).comp (g.toPath.comp q))
        (fun j => glue c.path.length c.par (push s τ) j) c.point := by
  by_cases h1 : s = 1
  · subst h1
    rw [stepAux_one]
    have h := Hocolim.mk_one F c.path k g q (glue c.path.length c.par (push 1 τ)) c.point
      (glue_self _ _ _)
    change Hocolim.mk F ((c.path.cons (k ≫ g)).comp q)
      (fun j => glue c.path.length c.par τ j) c.point = _
    exact (Hocolim.mk_congr F rfl (fun j _ => (skip_glue_push _ _ _ _ j).symm) rfl).trans h.symm
  by_cases h0 : s = 0
  · subst h0
    rw [stepAux_zero]
    have h := Hocolim.mk_zero F c.path k (g.toPath.comp q)
      (glue c.path.length c.par (push 0 τ)) c.point (glue_self _ _ _)
    have hv : F.map (c.path.cons k)
        (fun j => glue c.path.length c.par (push 0 τ) j, c.point) = value F c k :=
      map_congr_of_eq F rfl (fun j hj => glue_of_lt _ _ (Nat.lt_of_succ_lt_succ hj)) rfl
    rw [hv] at h
    rw [h]
    by_cases hb : value F c k = pt z
    · rw [if_pos hb, hb]
      exact (Hocolim.mk_base F _ _).symm
    · rw [if_neg hb]
      change Hocolim.mk F ((Quiver.Path.nil.cons (𝟙 z ≫ g)).comp q)
        (fun j => glue 0 (nil (value F c k)).par τ j) (value F c k) = _
      refine Hocolim.mk_congr F (t := glue 0 (nil (value F c k)).par τ)
        (t' := fun j => glue c.path.length c.par (push 0 τ) (c.path.length + 1 + j))
        (show (Quiver.Path.nil.cons (𝟙 z ≫ g)).comp q = g.toPath.comp q by
          rw [Category.id_comp]; rfl) (fun j _ => ?_) rfl
      rw [glue_of_le _ _ (Nat.zero_le j), Nat.add_assoc, glue_add, Nat.add_comm 1 j]
      rfl
  by_cases hk : IsIdentity k
  · rw [stepAux_of_isIdentity F c h1 h0 hk]
    obtain ⟨e, rfl⟩ := hk
    subst e
    change Hocolim.mk F (((c.scaleLast s).path.cons (𝟙 y ≫ g)).comp q)
      (fun j => glue (c.scaleLast s).path.length (c.scaleLast s).par τ j)
        (c.scaleLast s).point = Hocolim.mk F ((c.path.cons (𝟙 y)).comp (g.toPath.comp q)) _ _
    cases c with
    | nil a =>
      have h := Hocolim.mk_id_first F (g.toPath.comp q)
        (glue (0 : ℕ) (nil a : Chain X _ _).par (push s τ)) a
      refine (Hocolim.mk_congr F (show (Quiver.Path.nil.cons (𝟙 _ ≫ g)).comp q =
        g.toPath.comp q by rw [Category.id_comp]; rfl) (fun j _ => ?_) rfl).trans h.symm
      exact (skip_glue_push 0 _ _ _ j).symm
    | cons c' f' s' =>
      have h := Hocolim.mk_id_later F c'.path f' (g.toPath.comp q)
        (glue (c'.path.length + 1) (cons c' f' s').par (push s τ)) c'.point
      have hpath : ((c'.path.cons f').cons (𝟙 y)).comp (g.toPath.comp q) =
          (c'.path.cons f').comp ((𝟙 y : y ⟶ y).toPath.comp (g.toPath.comp q)) :=
        cons_comp_eq _ _ _
      have hpath' : ((c'.path.cons f').cons (𝟙 y ≫ g)).comp q =
          (c'.path.cons f').comp (g.toPath.comp q) := by
        rw [Category.id_comp, cons_comp_eq]
      refine ((Hocolim.mk_congr F hpath' (fun j _ => ?_) rfl).trans h.symm).trans
        (Hocolim.mk_congr F hpath.symm (fun _ _ => rfl) rfl)
      change glue (c'.path.length + 1) (cons c' f' (s' * s)).par τ j =
        merge c'.path.length (glue (c'.path.length + 1) (cons c' f' s').par (push s τ)) j
      rcases lt_trichotomy j c'.path.length with hj | hj | hj
      · rw [merge_of_lt _ hj, glue_of_lt _ _ (Nat.lt_succ_of_lt hj),
          glue_of_lt _ _ (Nat.lt_succ_of_lt hj), par_cons_of_lt _ _ _ hj,
          par_cons_of_lt _ _ _ hj]
      · subst hj
        rw [merge_self, glue_of_lt _ _ (Nat.lt_succ_self _), glue_of_lt _ _ (Nat.lt_succ_self _),
          glue_self, par_cons_self, par_cons_self]
        rfl
      · obtain ⟨i, rfl⟩ : ∃ i, j = c'.path.length + 1 + i := ⟨j - (c'.path.length + 1), by omega⟩
        rw [merge_of_gt _ hj, glue_add, show c'.path.length + 1 + i + 1 =
          c'.path.length + 1 + (i + 1) by omega, glue_add]
        rfl
  · rw [stepAux_of_not_isIdentity F c h1 h0 hk]
    change Hocolim.mk F (((c.path.cons k).cons (𝟙 z ≫ g)).comp q)
      (fun j => glue (c.path.length + 1) (Function.update c.par c.path.length s) τ j) c.point = _
    refine Hocolim.mk_congr F (by rw [Category.id_comp, cons_comp_eq]) (fun j _ => ?_) rfl
    exact (glue_push _ _ _ _ j).symm

/-- The point of a chain followed by more morphisms is the point of its open form followed by
these morphisms. -/
theorem mk_eq_mkOpt_nf {x y z w : C} (c : Chain X x y) (g : y ⟶ z) (q : Quiver.Path z w)
    (τ : ℕ → unitInterval) :
    Hocolim.mk F ((c.path.cons g).comp q) (fun j => glue c.path.length c.par τ j) c.point =
      mkOpt F (nf F c) g q τ := by
  induction c generalizing z w τ with
  | nil a =>
    by_cases ha : a = pt _
    · rw [nf_nil_of_eq F ha]
      subst ha
      exact Hocolim.mk_base F _ _
    · rw [nf_nil_of_ne F ha]
      change _ = Hocolim.mk F ((Quiver.Path.nil.cons (𝟙 _ ≫ g)).comp q) _ _
      rw [Category.id_comp]
      rfl
  | cons c f s ih =>
    have h₁ : Hocolim.mk F (((c.path.cons f).cons g).comp q)
        (fun j => glue (c.path.length + 1) (cons c f s).par τ j) c.point =
        Hocolim.mk F ((c.path.cons f).comp (g.toPath.comp q))
          (fun j => glue c.path.length c.par (push s τ) j) c.point :=
      Hocolim.mk_congr F (cons_comp_eq _ _ _) (fun j _ => (glue_push _ _ _ _ j).symm) rfl
    refine h₁.trans ((ih f (g.toPath.comp q) (push s τ)).trans ?_)
    rw [nf_cons]
    cases nf F c with
    | none => rfl
    | some o => exact (mkOpt_stepAux F o.chain (o.tail ≫ f) s g q τ).symm

/-- **The points of the homotopy colimit are not changed by a last step of the reduction**:
the point of the chain `c` followed by `k` with the parameter `s` is the point of the chain of
the open form of the step. -/
theorem closeOpt_stepAux {x y z : C} (c : Chain X x y) (k : y ⟶ z) (s : unitInterval) :
    closeOpt F (stepAux F c k s) = (cons c k s).toPoint F := by
  change _ = Hocolim.mk F (c.path.cons k) (fun j => (cons c k s).par j) c.point
  by_cases h1 : s = 1
  · subst h1
    rw [stepAux_one]
    have h := Hocolim.mk_one_last F c.path k (cons c k 1).par c.point (par_cons_self c k 1)
    exact (Hocolim.mk_congr F rfl (fun j hj => (par_cons_of_lt c k 1 hj).symm) rfl).trans h.symm
  by_cases h0 : s = 0
  · subst h0
    rw [stepAux_zero]
    have h := Hocolim.mk_zero F c.path k Quiver.Path.nil (cons c k 0).par c.point
      (par_cons_self c k 0)
    have hv : F.map (c.path.cons k) (fun j => (cons c k 0).par j, c.point) = value F c k :=
      map_congr_of_eq F rfl
        (fun j hj => par_cons_of_lt c k 0 (Nat.lt_of_succ_lt_succ hj)) rfl
    rw [hv] at h
    refine Eq.trans ?_ h.symm
    by_cases hb : value F c k = pt z
    · rw [if_pos hb, hb]
      exact (Hocolim.mk_base F _ _).symm
    · rw [if_neg hb]
      exact Hocolim.mk_nil_eq F _ _ _
  by_cases hk : IsIdentity k
  · rw [stepAux_of_isIdentity F c h1 h0 hk]
    obtain ⟨e, rfl⟩ := hk
    subst e
    change (c.scaleLast s).toPoint F = Hocolim.mk F (c.path.cons (𝟙 y)) _ c.point
    cases c with
    | nil a =>
      have h := Hocolim.mk_id_first F (Quiver.Path.nil : Quiver.Path _ _)
        (cons (nil a : Chain X _ _) (𝟙 _) s).par a
      exact (Hocolim.mk_nil_eq F _ _ _).trans h.symm
    | cons c' f' s' =>
      have h := Hocolim.mk_id_later F c'.path f' (Quiver.Path.nil : Quiver.Path y y)
        (cons (cons c' f' s') (𝟙 y) s).par c'.point
      refine (Hocolim.mk_congr F rfl (fun j hj => ?_) rfl).trans h.symm
      change (cons c' f' (s' * s)).par j = merge c'.path.length (cons (cons c' f' s') (𝟙 y) s).par j
      have hj' : j < c'.path.length ∨ j = c'.path.length := Nat.lt_succ_iff_lt_or_eq.1 hj
      rcases hj' with hj' | hj'
      · rw [merge_of_lt _ hj', par_cons_of_lt _ _ _ hj',
          par_cons_of_lt (cons c' f' s') (𝟙 y) s (Nat.lt_succ_of_lt hj'),
          par_cons_of_lt _ _ _ hj']
      · subst hj'
        rw [merge_self, par_cons_self, par_cons_of_lt (cons c' f' s') (𝟙 y) s (Nat.lt_succ_self _),
          par_cons_self]
        exact congrArg (s' * ·) (par_cons_self (cons c' f' s') (𝟙 y) s).symm
  · rw [stepAux_of_not_isIdentity F c h1 h0 hk]
    rfl

/-- The point of a chain is the point of the chain of its open form: the reduction does not
change the point of the homotopy colimit. -/
theorem toPoint_eq_closeOpt_nf {x y : C} (c : Chain X x y) :
    c.toPoint F = closeOpt F (nf F c) := by
  cases c with
  | nil a =>
    by_cases ha : a = pt _
    · rw [nf_nil_of_eq F ha]
      subst ha
      exact Hocolim.mk_base F _ _
    · rw [nf_nil_of_ne F ha]
      rfl
  | cons c f s =>
    have h₁ : (cons c f s).toPoint F =
        Hocolim.mk F ((c.path.cons f).comp Quiver.Path.nil)
          (fun j => glue c.path.length c.par (push s fun _ => 0) j) c.point :=
      Hocolim.mk_congr F rfl (fun j hj => by
        have hj' : j < c.path.length ∨ j = c.path.length := Nat.lt_succ_iff_lt_or_eq.1 hj
        rcases hj' with hj' | hj'
        · rw [par_cons_of_lt _ _ _ hj', glue_of_lt _ _ hj']
        · subst hj'
          rw [par_cons_self, glue_self]
          rfl) rfl
    rw [h₁, mk_eq_mkOpt_nf F c f Quiver.Path.nil, nf_cons]
    cases nf F c with
    | none => rfl
    | some o =>
      refine Eq.trans ?_ (closeOpt_stepAux F o.chain (o.tail ≫ f) s).symm
      refine Hocolim.mk_congr F rfl (fun j hj => ?_) rfl
      have hj' : j < o.chain.path.length ∨ j = o.chain.path.length :=
        Nat.lt_succ_iff_lt_or_eq.1 hj
      rcases hj' with hj' | hj'
      · rw [par_cons_of_lt _ _ _ hj', glue_of_lt _ _ hj']
      · subst hj'
        rw [par_cons_self, glue_self]
        rfl

/-- A chain is *reduced*: its point is not the base point, none of its morphisms is an
identity, and every parameter lies strictly between `0` and `1`. -/
def IsReduced (pt : ∀ c, X c) {x : C} : ∀ {y : C}, Chain X x y → Prop
  | _, nil a => a ≠ pt x
  | _, cons c f s => IsReduced pt c ∧ ¬ IsIdentity f ∧ 0 < s ∧ s < 1

omit [∀ c, TopologicalSpace (X c)] in
/-- A reduced chain stays reduced when its last parameter is multiplied by a number strictly
between `0` and `1`. -/
theorem IsReduced.scaleLast {x y : C} {c : Chain X x y} (hc : IsReduced pt c) {s : unitInterval}
    (h0 : 0 < s) (h1 : s < 1) : IsReduced pt (c.scaleLast s) := by
  cases c with
  | nil a => exact hc
  | cons c f s' =>
    obtain ⟨hc', hf, h0', h1'⟩ := hc
    refine ⟨hc', hf, ?_, ?_⟩
    · rw [← unitInterval.coe_pos, Set.Icc.coe_mul]
      exact mul_pos h0' h0
    · rw [← unitInterval.coe_lt_one, Set.Icc.coe_mul]
      have h2 : (s' : ℝ) * s ≤ s' * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt h1) s'.2.1
      rw [mul_one] at h2
      exact lt_of_le_of_lt h2 h1'

/-- A step of the reduction of a reduced chain gives an open form with a reduced chain. -/
theorem isReduced_of_stepAux {x y z : C} {c : Chain X x y} (hc : IsReduced pt c) (k : y ⟶ z)
    (s : unitInterval) {o : OpenForm X z} (ho : stepAux F c k s = some o) :
    IsReduced pt o.chain := by
  by_cases h1 : s = 1
  · subst h1
    rw [stepAux_one] at ho
    obtain rfl := Option.some.inj ho
    exact hc
  by_cases h0 : s = 0
  · subst h0
    rw [stepAux_zero] at ho
    by_cases hb : value F c k = pt z
    · rw [if_pos hb] at ho
      exact absurd ho (Option.some_ne_none o).symm
    · rw [if_neg hb] at ho
      obtain rfl := Option.some.inj ho
      exact hb
  have hs0 : 0 < s := unitInterval.pos_iff_ne_zero.2 h0
  have hs1 : s < 1 := unitInterval.lt_one_iff_ne_one.2 h1
  by_cases hk : IsIdentity k
  · rw [stepAux_of_isIdentity F c h1 h0 hk] at ho
    obtain rfl := Option.some.inj ho
    exact hc.scaleLast hs0 hs1
  · rw [stepAux_of_not_isIdentity F c h1 h0 hk] at ho
    obtain rfl := Option.some.inj ho
    exact ⟨hc, hk, hs0, hs1⟩

/-- The open form to which a chain is reduced has a reduced chain. -/
theorem isReduced_of_nf {x y : C} (c : Chain X x y) {o : OpenForm X y} (ho : nf F c = some o) :
    IsReduced pt o.chain := by
  induction c with
  | nil a =>
    by_cases ha : a = pt _
    · rw [nf_nil_of_eq F ha] at ho
      exact absurd ho (Option.some_ne_none o).symm
    · rw [nf_nil_of_ne F ha] at ho
      obtain rfl := Option.some.inj ho
      exact ha
  | cons c f s ih =>
    rw [nf_cons] at ho
    cases h : nf F c with
    | none =>
      rw [h] at ho
      exact absurd ho (Option.some_ne_none o).symm
    | some o' =>
      rw [h] at ho
      exact isReduced_of_stepAux F (ih h) _ s ho

end Chain

namespace Hocolim

/-- **Reduced representatives.** Every point of the homotopy colimit is the base point or the
point of a reduced chain. -/
theorem eq_pt_or_eq_toPoint (z : (Hocolim F).right) :
    z = (Hocolim F).pt ∨
      ∃ (x y : C) (c : Chain X x y), c.IsReduced pt ∧ z = c.toPoint F := by
  induction z using induction_on F with
  | base => exact Or.inl rfl
  | @mk x y p t a =>
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    rw [← Chain.toPoint_ofCell F p t' a, Chain.toPoint_eq_closeOpt_nf]
    cases h : Chain.nf F (Chain.ofCell p t' a) with
    | none => exact Or.inl rfl
    | some o => exact Or.inr ⟨o.src, o.mid, o.chain, Chain.isReduced_of_nf F _ h, rfl⟩

end Hocolim

end HomotopyCoherentDiagram
