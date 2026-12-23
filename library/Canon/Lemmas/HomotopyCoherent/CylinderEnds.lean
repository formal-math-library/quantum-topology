/-
The two ends of the cylinder over a homotopy coherent diagram are homotopic.
-/
import Canon.Lemmas.HomotopyCoherent.ChainRel
import Canon.Lemmas.HomotopyCoherent.HocolimRetract
import Canon.Lemmas.HomotopyCoherent.Pullback
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The cylinder over a homotopy coherent diagram

Let `Y` be a homotopy coherent diagram on a category `C`, let `J` be a category and
`g : s ⟶ e` a morphism of `J`. The diagram `Y` restricts to the product `C × J` along the
first projection. Every object `j` of `J` gives a section `C ⥤ C × J` and hence a map from the
homotopy colimit of `Y` to the homotopy colimit of the restriction. The maps of `s` and `e`
are homotopic by a homotopy that keeps the base point.

At the time `τ` the homotopy sends the point `(fₙ, …, f₁; t₁, …, tₙ; a)` to a point over a
sequence that runs at the level `s` up to some place, passes to the level `e` by `g`, and
runs at the level `e` from there on. With the products `Tᵢ = tᵢ₊₁ ⋯ tₙ`, the place is the
`i` with `Tᵢ₋₁ ≤ τ ≤ Tᵢ`, and the parameter `tᵢ` is divided into `Tᵢ₋₁ / τ`, before `g`, and
`τ / Tᵢ`, at `g`. The chain is built by recursion on the last morphism.

## Main definitions

* `HomotopyCoherentDiagram.ratio r τ`: the quotient `r / τ` in `[0, 1]`.
* `HomotopyCoherentDiagram.Chain.sect j c`: the chain `c` at the level `j` of `C × J`.
* `HomotopyCoherentDiagram.Chain.prism g c τ`: the chain of the cylinder homotopy at the time
  `τ`.

## Main results

* `HomotopyCoherentDiagram.Chain.map_prism_comp`, `HomotopyCoherentDiagram.Chain.value_prism`:
  the chain of the cylinder homotopy lies over the chain.
* `HomotopyCoherentDiagram.Chain.prismRel_id_first`, `prismRel_id_later`, `prismRel_zero`,
  `prismRel_one`: the cylinder homotopy respects the identifications that allow further
  morphisms.
* `HomotopyCoherentDiagram.Hocolim.cellsLift_prismCell_eq`: the cylinder homotopy respects the
  identifications of the homotopy colimit.
* `HomotopyCoherentDiagram.Hocolim.continuous_prismTail`: it is continuous on every piece.
* `HomotopyCoherentDiagram.Hocolim.exists_homotopy_sections`: the two ends of the cylinder are
  homotopic.
-/

universe v v' u u' w

open CategoryTheory CategoryTheory.Prod

namespace HomotopyCoherentDiagram

/-- The quotient `r / τ` of two numbers of `[0, 1]`, cut off at `1`; it is `0` if `τ = 0`. -/
noncomputable def ratio (r τ : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((r : ℝ) / τ)

/-- The quotient of a number by a larger one is not cut off. -/
theorem coe_ratio {r τ : unitInterval} (h : r ≤ τ) : (ratio r τ : ℝ) = r / τ := by
  have h0 : (0 : ℝ) ≤ r / τ := div_nonneg r.2.1 τ.2.1
  have h1 : (r : ℝ) / τ ≤ 1 := div_le_one_of_le₀ h τ.2.1
  rw [ratio, Set.projIcc_of_mem _ ⟨h0, h1⟩]

/-- The quotient of `r` by a larger number `τ`, multiplied by `τ`, is `r`. -/
theorem ratio_mul_cancel {r τ : unitInterval} (h : r ≤ τ) : ratio r τ * τ = r := by
  refine Subtype.ext ?_
  change (ratio r τ : ℝ) * τ = r
  rw [coe_ratio h]
  by_cases hτ : (τ : ℝ) = 0
  · have hr : (r : ℝ) = 0 := le_antisymm (hτ ▸ h) r.2.1
    rw [hτ, hr, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ hτ

/-- The quotient of a product by its second factor is the first factor. -/
theorem ratio_mul_right (α : unitInterval) {β : unitInterval} (hβ : β ≠ 0) :
    ratio (α * β) β = α := by
  have hβ' : (β : ℝ) ≠ 0 := fun h => hβ (Subtype.ext h)
  refine Subtype.ext ?_
  rw [coe_ratio (unitInterval.mul_le_right)]
  change (α : ℝ) * β / β = α
  exact mul_div_cancel_right₀ _ hβ'

/-- The quotient by `1`. -/
theorem ratio_one_right (r : unitInterval) : ratio r 1 = r := by
  refine Subtype.ext ?_
  rw [coe_ratio unitInterval.le_one']
  change (r : ℝ) / 1 = r
  exact div_one _

/-- The quotient of `0`. -/
theorem ratio_zero_left (τ : unitInterval) : ratio 0 τ = 0 := by
  refine Subtype.ext ?_
  rw [coe_ratio unitInterval.nonneg']
  change (0 : ℝ) / τ = 0
  exact zero_div _

/-- The quotient of a number by a strictly larger one is less than `1`. -/
theorem ratio_lt_one {r τ : unitInterval} (h : τ < r) : ratio τ r < 1 := by
  have hr : (0 : ℝ) < r := lt_of_le_of_lt τ.2.1 h
  change (ratio τ r : ℝ) < 1
  rw [coe_ratio h.le]
  exact (div_lt_one hr).2 h

namespace Chain

variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J] {X : C → Type w}

/-- The chain at the level `j` of the product `C × J`: every morphism `f` of the chain is
replaced by the pair of `f` and the identity of `j`. -/
def sect (j : J) {x : C} : ∀ {y : C}, Chain X x y →
    Chain (fun c : C × J => X ((CategoryTheory.Prod.fst C J).obj c)) (x, j) (y, j)
  | _, nil a => nil a
  | _, cons c f r => cons (sect j c) (f ×ₘ 𝟙 j) r

open Classical in
/-- **The chain of the cylinder homotopy** at the time `τ`, for a morphism `g : s ⟶ e` of
`J`. The chain of a point alone passes from the level `s` to the level `e` by `g`, with the
parameter `τ`. For a chain `c` followed by a morphism `f` with the parameter `r`: if `r ≤ τ`,
the whole chain stays at the level `s`, the parameter of `f` becomes `r / τ`, and `g` follows
with the parameter `τ`; otherwise the chain of `c` at the time `τ / r` is followed by `f` at
the level `e` with the parameter `r`. -/
noncomputable def prism {s e : J} (g : s ⟶ e) {x : C} : ∀ {y : C}, Chain X x y → unitInterval →
    Chain (fun c : C × J => X ((CategoryTheory.Prod.fst C J).obj c)) (x, s) (y, e)
  | _, nil a, τ => cons (nil a) (𝟙 x ×ₘ g) τ
  | _, cons c f r, τ =>
    if r ≤ τ then cons (cons (sect s c) (f ×ₘ 𝟙 s) (ratio r τ)) (𝟙 _ ×ₘ g) τ
    else cons (prism g c (ratio τ r)) (f ×ₘ 𝟙 e) r

/-- The chain at the level `j` of a chain with one more morphism. -/
theorem sect_cons (j : J) {x y z : C} (c : Chain X x y) (f : y ⟶ z) (r : unitInterval) :
    sect j (cons c f r) = cons (sect j c) (f ×ₘ 𝟙 j) r :=
  rfl

/-- The chain of the cylinder homotopy when the last parameter is at most the time. -/
theorem prism_cons_of_le {s e : J} (g : s ⟶ e) {x y z : C} (c : Chain X x y) (f : y ⟶ z)
    {r τ : unitInterval} (h : r ≤ τ) :
    prism g (cons c f r) τ = cons (cons (sect s c) (f ×ₘ 𝟙 s) (ratio r τ)) (𝟙 z ×ₘ g) τ :=
  if_pos h

/-- The chain of the cylinder homotopy when the last parameter is larger than the time. -/
theorem prism_cons_of_lt {s e : J} (g : s ⟶ e) {x y z : C} (c : Chain X x y) (f : y ⟶ z)
    {r τ : unitInterval} (h : τ < r) :
    prism g (cons c f r) τ = cons (prism g c (ratio τ r)) (f ×ₘ 𝟙 e) r :=
  if_neg (not_le.2 h)

/-- At the time `1` the whole chain stays at the level `s`, and `g` follows with the
parameter `1`. -/
theorem prism_one {s e : J} (g : s ⟶ e) {x y : C} (c : Chain X x y) :
    prism g c 1 = cons (sect s c) (𝟙 y ×ₘ g) 1 := by
  cases c with
  | nil a => rfl
  | cons c f r => rw [prism_cons_of_le g c f unitInterval.le_one', ratio_one_right, sect_cons]

/-- The chain at the level `j` starts at the same point. -/
theorem point_sect (j : J) {x y : C} (c : Chain X x y) : (sect j c).point = c.point := by
  induction c with
  | nil a => rfl
  | cons c f r ih => exact ih

/-- The chain of the cylinder homotopy starts at the same point. -/
theorem point_prism {s e : J} (g : s ⟶ e) {x y : C} (c : Chain X x y) (τ : unitInterval) :
    (prism g c τ).point = c.point := by
  induction c generalizing τ with
  | nil a => rfl
  | cons c f r ih =>
    by_cases h : r ≤ τ
    · rw [prism_cons_of_le g c f h]
      exact point_sect s c
    · rw [prism_cons_of_lt g c f (not_le.1 h)]
      exact ih _

/-- The first projection sends the morphisms of the chain at the level `j` to the morphisms
of the chain. -/
theorem mapPath_fst_path_sect (j : J) {x y : C} (c : Chain X x y) :
    (CategoryTheory.Prod.fst C J).toPrefunctor.mapPath (sect j c).path = c.path := by
  induction c with
  | nil a => rfl
  | cons c f r ih => exact congrArg (fun q => Quiver.Path.cons q f) ih

/-- The chain at the level `j` has as many morphisms as the chain. -/
theorem length_path_sect (j : J) {x y : C} (c : Chain X x y) :
    (sect j c).path.length = c.path.length := by
  induction c with
  | nil a => rfl
  | cons c f r ih => exact congrArg (· + 1) ih

/-- The chain at the level `j` has the parameters of the chain. -/
theorem par_sect (j : J) {x y : C} (c : Chain X x y) : (sect j c).par = c.par := by
  induction c with
  | nil a => rfl
  | cons c f r ih =>
    change Function.update (sect j c).par (sect j c).path.length r = _
    rw [ih, length_path_sect]
    rfl

/-- The chain of a cell at the level `j` is the chain of the cell of the image sequence. -/
theorem sect_ofCell (j : J) {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    sect j (ofCell p t a) =
      ofCell ((CategoryTheory.Prod.sectL C j).toPrefunctor.mapPath p) t a := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    change cons (sect j (ofCell p t a)) (f ×ₘ 𝟙 j) (t p.length) =
      cons (ofCell ((CategoryTheory.Prod.sectL C j).toPrefunctor.mapPath p) t a) (f ×ₘ 𝟙 j)
        (t ((CategoryTheory.Prod.sectL C j).toPrefunctor.mapPath p).length)
    rw [ih, length_mapPath]
    rfl

section Value

variable [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c} (Y : HomotopyCoherentDiagram X base)

omit [∀ c, TopologicalSpace (X c)] in
/-- The parameters of a chain with two more morphisms, as a glued sequence. -/
theorem glue_par_cons_cons {x y z w : C} (c : Chain X x y) (f : y ⟶ z) (k : z ⟶ w)
    (α β : unitInterval) (t : ℕ → unitInterval) (i : ℕ) :
    glue (c.path.length + 2) (cons (cons c f α) k β).par t i =
      glue c.path.length c.par (push α (push β t)) i := by
  rw [glue_push, glue_push]
  rfl

omit [∀ c, TopologicalSpace (X c)] in
/-- The parameters of a chain with one more morphism, as a glued sequence. -/
theorem glue_par_cons {x y z : C} (c : Chain X x y) (f : y ⟶ z) (α : unitInterval)
    (t : ℕ → unitInterval) (i : ℕ) :
    glue (c.path.length + 1) (cons c f α).par t i = glue c.path.length c.par (push α t) i := by
  rw [glue_push]
  rfl

/-- The image of the point of a chain at the level `j`, followed by one more morphism at
that level, is the image for the chain itself. -/
theorem value_sect (j : J) {x y z : C} (c : Chain X x y) (f : y ⟶ z) :
    value (Y.pullback (CategoryTheory.Prod.fst C J)) (sect j c) (f ×ₘ 𝟙 j) = value Y c f := by
  change Y.map ((CategoryTheory.Prod.fst C J).toPrefunctor.mapPath
      ((sect j c).path.cons (f ×ₘ 𝟙 j))) (fun i => (sect j c).par i, (sect j c).point) =
    Y.map (c.path.cons f) (fun i => c.par i, c.point)
  exact map_congr_of_eq Y
    (congrArg (fun q => Quiver.Path.cons q f) (mapPath_fst_path_sect j c))
    (fun i _ => congrFun (par_sect j c) i) (point_sect j c)

/-- The image of a point under the passage from one level to another is the point. -/
theorem value_nil_mkHom {s e : J} (g : s ⟶ e) {x : C} (a : X x) :
    value (Y.pullback (CategoryTheory.Prod.fst C J)) (sect s (nil a)) (𝟙 x ×ₘ g) = a := by
  change Y.map ((Quiver.Path.nil : Quiver.Path x x).cons (𝟙 x))
    (fun i => (sect s (nil a : Chain X x x)).par i, a) = a
  exact (Y.map_id_last Quiver.Path.nil _ a).trans (Y.map_nil x _ a)

/-- The image of the point of a chain at the level `s`, followed by the passage to another
level, is the image for the chain itself; it does not depend on the last parameter. -/
theorem value_cons_sect_mkHom {s e : J} (g : s ⟶ e) {x y z : C} (c : Chain X x y) (f : y ⟶ z)
    (α : unitInterval) :
    value (Y.pullback (CategoryTheory.Prod.fst C J)) (cons (sect s c) (f ×ₘ 𝟙 s) α) (𝟙 z ×ₘ g) =
      value Y c f := by
  change Y.map (((CategoryTheory.Prod.fst C J).toPrefunctor.mapPath
      ((sect s c).path.cons (f ×ₘ 𝟙 s))).cons (𝟙 z))
      (fun i => (cons (sect s c) (f ×ₘ 𝟙 s) α).par i, (sect s c).point) =
    Y.map (c.path.cons f) (fun i => c.par i, c.point)
  refine (map_congr_of_eq Y
    (congrArg (fun q => (Quiver.Path.cons q f).cons (𝟙 z)) (mapPath_fst_path_sect s c))
    (fun i _ => rfl) (point_sect s c)).trans ?_
  refine (Y.map_id_last (c.path.cons f) _ c.point).trans ?_
  refine map_congr_of_eq Y rfl (fun i hi => ?_) rfl
  have hi' : i < (sect s c).path.length := by
    rw [length_path_sect]
    exact Nat.lt_of_succ_lt_succ hi
  rw [par_cons_of_lt _ _ _ hi', par_sect]

/-- **The chain of the cylinder homotopy lies over the chain.** The maps of the diagram on
the morphisms of the chain of the cylinder homotopy followed by further morphisms are the maps
on the chain followed by these morphisms: the first projection turns the passage from the level
`s` to the level `e` into an identity, which may be removed. -/
theorem map_prism_comp {s e : J} (g : s ⟶ e) {x y : C} (c : Chain X x y) :
    ∀ (τ : unitInterval) {z : C} (q : Quiver.Path y z), q.length ≠ 0 → ∀ t : ℕ → unitInterval,
      Y.map (((CategoryTheory.Prod.fst C J).toPrefunctor.mapPath (prism g c τ).path).comp q)
          (fun i => glue (prism g c τ).path.length (prism g c τ).par t i, c.point) =
        Y.map (c.path.comp q) (fun i => glue c.path.length c.par t i, c.point) := by
  induction c with
  | nil a =>
    intro τ z q _ t
    change Y.map ((𝟙 x : x ⟶ x).toPath.comp q)
        (fun i => glue 1 (cons (sect s (nil a)) (𝟙 x ×ₘ g) τ).par t i, a) =
      Y.map ((Quiver.Path.nil : Quiver.Path x x).comp q)
        (fun i => glue 0 (nil a : Chain X x x).par t i, a)
    refine (Y.map_id_first q _ a).trans ?_
    refine map_congr_of_eq Y (Quiver.Path.nil_comp q).symm (fun i _ => ?_) rfl
    rw [skip_of_le _ (Nat.zero_le i), show i + 1 = 1 + i from Nat.add_comm i 1, glue_add,
      glue_of_le _ _ (Nat.zero_le i)]
    rfl
  | cons c f r ih =>
    intro τ z q hq t
    by_cases h : r ≤ τ
    · rw [prism_cons_of_le g c f h]
      refine (map_congr_of_eq Y
        (congrArg (fun P => ((Quiver.Path.cons P f).cons (𝟙 _)).comp q)
          (mapPath_fst_path_sect s c)) (fun i _ => rfl) rfl).trans ?_
      refine (map_congr_of_eq Y (cons_comp_eq (c.path.cons f) (𝟙 _) q) (fun i _ => rfl)
        rfl).trans ?_
      refine (Y.map_id_middle (c.path.cons f) q _ c.point (Nat.succ_ne_zero _) hq).trans ?_
      refine map_congr_of_eq Y rfl (fun i _ => ?_) rfl
      have hT : (fun i => glue ((sect s c).path.length + 2)
          (cons (cons (sect s c) (f ×ₘ 𝟙 s) (ratio r τ)) (𝟙 _ ×ₘ g) τ).par t i) =
          glue c.path.length c.par (push (ratio r τ) (push τ t)) := by
        funext i
        rw [glue_par_cons_cons, par_sect, length_path_sect]
      change merge c.path.length (fun i => glue ((sect s c).path.length + 2)
          (cons (cons (sect s c) (f ×ₘ 𝟙 s) (ratio r τ)) (𝟙 _ ×ₘ g) τ).par t i) i =
        glue (c.path.length + 1) (cons c f r).par t i
      rw [hT, merge_glue_push, ratio_mul_cancel h, glue_par_cons]
    · rw [prism_cons_of_lt g c f (not_le.1 h)]
      refine (map_congr_of_eq Y (cons_comp_eq _ f q)
        (fun i _ => glue_par_cons (prism g c (ratio τ r)) (f ×ₘ 𝟙 e) r t i) rfl).trans ?_
      refine (ih (ratio τ r) (f.toPath.comp q) ?_ (push r t)).trans ?_
      · rw [Quiver.Path.length_comp]
        omega
      · exact map_congr_of_eq Y (cons_comp_eq c.path f q).symm
          (fun i _ => (glue_par_cons c f r t i).symm) rfl

/-- The image of the point of the chain of the cylinder homotopy, followed by one more
morphism at the level `e`, is the image for the chain itself, at every time. -/
theorem value_prism {s e : J} (g : s ⟶ e) {x y z : C} (c : Chain X x y) (τ : unitInterval)
    (f : y ⟶ z) :
    value (Y.pullback (CategoryTheory.Prod.fst C J)) (prism g c τ) (f ×ₘ 𝟙 e) = value Y c f := by
  have h := map_prism_comp Y g c τ f.toPath Nat.one_ne_zero fun _ => 0
  change Y.map (((CategoryTheory.Prod.fst C J).toPrefunctor.mapPath (prism g c τ).path).cons f)
      (fun i => (prism g c τ).par i, (prism g c τ).point) =
    Y.map (c.path.cons f) (fun i => c.par i, c.point)
  refine (map_congr_of_eq Y rfl (fun i hi => ?_) (point_prism g c τ)).trans
    (h.trans (map_congr_of_eq Y rfl (fun i hi => ?_) rfl))
  · refine (glue_of_lt _ _ ?_).symm
    have h₁ : ((CategoryTheory.Prod.fst C J).toPrefunctor.mapPath (prism g c τ).path).length =
        (prism g c τ).path.length := length_mapPath _ _
    have h₂ := hi
    change i + 1 <
      ((CategoryTheory.Prod.fst C J).toPrefunctor.mapPath (prism g c τ).path).length + 1 at h₂
    rw [h₁] at h₂
    exact Nat.lt_of_succ_lt_succ h₂
  · refine glue_of_lt _ _ ?_
    have h₂ := hi
    change i + 1 < c.path.length + 1 at h₂
    exact Nat.lt_of_succ_lt_succ h₂

end Value

section Rel

variable [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c} (Y : HomotopyCoherentDiagram X base)
  {s e : J} (g : s ⟶ e)

/-- Two chains are related for the cylinder homotopy if their chains at the level `s` are
related and their chains of the cylinder homotopy are related at every time. -/
def PrismRel {x x' y : C} (c : Chain X x y) (c' : Chain X x' y) : Prop :=
  Rel (Y.pullback (CategoryTheory.Prod.fst C J)) (sect s c) (sect s c') ∧
    ∀ τ, Rel (Y.pullback (CategoryTheory.Prod.fst C J)) (prism g c τ) (prism g c' τ)

variable {Y g}

/-- Chains related for the cylinder homotopy stay related when one morphism is added to
both. -/
theorem PrismRel.cons {x x' y z : C} {c : Chain X x y} {c' : Chain X x' y}
    (h : PrismRel Y g c c') (f : y ⟶ z) (r : unitInterval) :
    PrismRel Y g (Chain.cons c f r) (Chain.cons c' f r) := by
  refine ⟨h.1.cons _ _, fun τ => ?_⟩
  by_cases hr : r ≤ τ
  · rw [prism_cons_of_le g c f hr, prism_cons_of_le g c' f hr]
    exact (h.1.cons _ _).cons _ _
  · rw [prism_cons_of_lt g c f (not_le.1 hr), prism_cons_of_lt g c' f (not_le.1 hr)]
    exact (h.2 _).cons _ _

/-- Chains related for the cylinder homotopy stay related when the same morphisms are added
to both. -/
theorem PrismRel.append {x x' y z : C} {c : Chain X x y} {c' : Chain X x' y}
    (h : PrismRel Y g c c') (q : Quiver.Path y z) (t : ℕ → unitInterval) :
    PrismRel Y g (c.append q t) (c'.append q t) := by
  induction q with
  | nil => exact h
  | cons q f ih => exact ih.cons f (t q.length)

variable (Y g)

/-- The removal of an identity in first place is respected by the cylinder homotopy. -/
theorem prismRel_id_first {x : C} (a : X x) (r : unitInterval) :
    PrismRel Y g (Chain.cons (nil a) (𝟙 x) r) (nil a) := by
  refine ⟨Rel.id_first (F := Y.pullback (CategoryTheory.Prod.fst C J)) (x := (x, s)) a r,
    fun τ => ?_⟩
  by_cases hr : r ≤ τ
  · rw [prism_cons_of_le g _ _ hr]
    exact Rel.cons (Rel.id_first (F := Y.pullback (CategoryTheory.Prod.fst C J)) (x := (x, s))
      a _) _ _
  · rw [prism_cons_of_lt g _ _ (not_le.1 hr)]
    have h := Rel.id_later (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect s (nil a))
      (𝟙 x ×ₘ g) (ratio τ r) r
    rw [ratio_mul_cancel (not_le.1 hr).le] at h
    exact h

/-- The removal of a later identity is respected by the cylinder homotopy. -/
theorem prismRel_id_later {x y z : C} (c : Chain X x y) (f : y ⟶ z) (r r' : unitInterval) :
    PrismRel Y g (Chain.cons (Chain.cons c f r) (𝟙 z) r') (Chain.cons c f (r * r')) := by
  refine ⟨Rel.id_later (sect s c) (f ×ₘ 𝟙 s) r r', fun τ => ?_⟩
  by_cases h' : r' ≤ τ
  · have h'' : r * r' ≤ τ := le_trans unitInterval.mul_le_right h'
    rw [prism_cons_of_le g _ _ h', prism_cons_of_le g _ _ h'']
    have h₁ := (Rel.id_later (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect s c)
      (f ×ₘ 𝟙 s) r (ratio r' τ)).cons (𝟙 z ×ₘ g) τ
    have e₁ : r * ratio r' τ = ratio (r * r') τ := by
      refine Subtype.ext ?_
      rw [coe_ratio h'']
      change (r : ℝ) * (ratio r' τ : ℝ) = (r : ℝ) * r' / τ
      rw [coe_ratio h', mul_div_assoc]
    rw [e₁] at h₁
    exact h₁
  · have hlt : τ < r' := not_le.1 h'
    have hr' : (0 : ℝ) < r' := lt_of_le_of_lt τ.2.1 hlt
    have hσ : (ratio τ r' : ℝ) = τ / r' := coe_ratio hlt.le
    rw [prism_cons_of_lt g _ _ hlt]
    by_cases h₂ : r ≤ ratio τ r'
    · have h₂' : (r : ℝ) ≤ τ / r' := hσ ▸ h₂
      have h'' : r * r' ≤ τ := (le_div_iff₀ hr').1 h₂'
      rw [prism_cons_of_le g _ _ h₂, prism_cons_of_le g _ _ h'']
      have h₁ := Rel.id_later (F := Y.pullback (CategoryTheory.Prod.fst C J))
        (Chain.cons (sect s c) (f ×ₘ 𝟙 s) (ratio r (ratio τ r'))) (𝟙 z ×ₘ g) (ratio τ r') r'
      have e₁ : ratio r (ratio τ r') = ratio (r * r') τ := by
        refine Subtype.ext ?_
        rw [coe_ratio h₂, coe_ratio h'', hσ]
        change (r : ℝ) / (τ / r') = (r : ℝ) * r' / τ
        rw [div_div_eq_mul_div]
      rw [ratio_mul_cancel hlt.le] at h₁
      rw [← e₁]
      exact h₁
    · have h₃ : ratio τ r' < r := not_le.1 h₂
      have h₃' : (τ : ℝ) / r' < r := hσ ▸ h₃
      have h'' : τ < r * r' := (div_lt_iff₀ hr').1 h₃'
      rw [prism_cons_of_lt g _ _ h₃, prism_cons_of_lt g _ _ h'']
      have h₁ := Rel.id_later (F := Y.pullback (CategoryTheory.Prod.fst C J))
        (prism g c (ratio (ratio τ r') r)) (f ×ₘ 𝟙 e) r r'
      have e₁ : ratio (ratio τ r') r = ratio τ (r * r') := by
        refine Subtype.ext ?_
        rw [coe_ratio h₃.le, coe_ratio h''.le, hσ]
        change (τ : ℝ) / r' / r = (τ : ℝ) / (r * r')
        rw [div_div, mul_comm]
      rw [← e₁]
      exact h₁

/-- The application of the morphisms up to a parameter `0` is respected by the cylinder
homotopy. -/
theorem prismRel_zero {x y z : C} (c : Chain X x y) (f : y ⟶ z) :
    PrismRel Y g (Chain.cons c f 0) (nil (value Y c f)) := by
  refine ⟨?_, fun τ => ?_⟩
  · have h := Rel.zero (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect s c) (f ×ₘ 𝟙 s)
    rw [value_sect] at h
    exact h
  · rw [prism_cons_of_le g c f unitInterval.nonneg', ratio_zero_left]
    have h := (Rel.zero (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect s c)
      (f ×ₘ 𝟙 s)).cons (𝟙 z ×ₘ g) τ
    rw [value_sect] at h
    exact h

/-- The composition of two morphisms at a parameter `1` is respected by the cylinder
homotopy. -/
theorem prismRel_one {x y z w : C} (c : Chain X x y) (f : y ⟶ z) (k : z ⟶ w)
    (r : unitInterval) :
    PrismRel Y g (Chain.cons (Chain.cons c f 1) k r) (Chain.cons c (f ≫ k) r) := by
  have hcomp : ∀ j : J, (f ×ₘ 𝟙 j) ≫ (k ×ₘ 𝟙 j) = (f ≫ k) ×ₘ 𝟙 j := fun j =>
    congrArg (fun m => (f ≫ k) ×ₘ m) (Category.comp_id (𝟙 j))
  refine ⟨?_, fun τ => ?_⟩
  · have h := Rel.one (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect s c) (f ×ₘ 𝟙 s)
      (k ×ₘ 𝟙 s) r
    rw [hcomp] at h
    exact h
  · by_cases hr : r ≤ τ
    · rw [prism_cons_of_le g _ _ hr, prism_cons_of_le g _ _ hr]
      have h := (Rel.one (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect s c) (f ×ₘ 𝟙 s)
        (k ×ₘ 𝟙 s) (ratio r τ)).cons (𝟙 w ×ₘ g) τ
      rw [hcomp] at h
      exact h
    · have hlt : τ < r := not_le.1 hr
      rw [prism_cons_of_lt g _ _ hlt, prism_cons_of_lt g _ _ hlt,
        prism_cons_of_lt g c f (ratio_lt_one hlt), ratio_one_right]
      have h := Rel.one (F := Y.pullback (CategoryTheory.Prod.fst C J)) (prism g c (ratio τ r))
        (f ×ₘ 𝟙 e) (k ×ₘ 𝟙 e) r
      rw [hcomp] at h
      exact h

/-- A last morphism with the parameter `1` does not change the point of the chain of the
cylinder homotopy. -/
theorem toPoint_prism_cons_one {x y z : C} (c : Chain X x y) (f : y ⟶ z) (τ : unitInterval) :
    (prism g (Chain.cons c f 1) τ).toPoint (Y.pullback (CategoryTheory.Prod.fst C J)) =
      (prism g c τ).toPoint (Y.pullback (CategoryTheory.Prod.fst C J)) := by
  by_cases h : (1 : unitInterval) ≤ τ
  · have hτ : τ = 1 := le_antisymm unitInterval.le_one' h
    subst hτ
    rw [prism_cons_of_le g c f h, ratio_one_right, prism_one, toPoint_cons_one,
      toPoint_cons_one, toPoint_cons_one]
  · rw [prism_cons_of_lt g c f (not_le.1 h), ratio_one_right, toPoint_cons_one]

/-- At the time `0` the chain of the cylinder homotopy is related to the chain at the level
`e`. -/
theorem rel_prism_zero {x y : C} (c : Chain X x y) :
    Rel (Y.pullback (CategoryTheory.Prod.fst C J)) (prism g c 0) (sect e c) := by
  induction c with
  | nil a =>
    have h := Rel.zero (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect s (nil a))
      (𝟙 _ ×ₘ g)
    rw [value_nil_mkHom] at h
    exact h
  | cons c f r ih =>
    by_cases hr : r ≤ 0
    · have hr0 : r = 0 := le_antisymm hr unitInterval.nonneg'
      subst hr0
      rw [prism_cons_of_le g c f hr]
      have h₁ := Rel.zero (F := Y.pullback (CategoryTheory.Prod.fst C J))
        (Chain.cons (sect s c) (f ×ₘ 𝟙 s) (ratio 0 0)) (𝟙 _ ×ₘ g)
      rw [value_cons_sect_mkHom] at h₁
      have h₂ := Rel.zero (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect e c) (f ×ₘ 𝟙 e)
      rw [value_sect] at h₂
      exact h₁.trans h₂.symm
    · rw [prism_cons_of_lt g c f (not_le.1 hr), ratio_zero_left]
      exact ih.cons _ _

/-- At the time `1` the chain of the cylinder homotopy has the point of the chain at the
level `s`. -/
theorem toPoint_prism_one {x y : C} (c : Chain X x y) :
    (prism g c 1).toPoint (Y.pullback (CategoryTheory.Prod.fst C J)) =
      (sect s c).toPoint (Y.pullback (CategoryTheory.Prod.fst C J)) := by
  rw [prism_one, toPoint_cons_one]

/-- Where the passage to the level `e` has the parameter `0`, the parameter before it does not
matter. -/
theorem rel_cons_sect_mkHom_zero {x y z : C} (c : Chain X x y) (f : y ⟶ z) (α α' : unitInterval) :
    Rel (Y.pullback (CategoryTheory.Prod.fst C J))
      (Chain.cons (Chain.cons (sect s c) (f ×ₘ 𝟙 s) α) (𝟙 z ×ₘ g) 0)
      (Chain.cons (Chain.cons (sect s c) (f ×ₘ 𝟙 s) α') (𝟙 z ×ₘ g) 0) := by
  have h₁ := Rel.zero (F := Y.pullback (CategoryTheory.Prod.fst C J))
    (Chain.cons (sect s c) (f ×ₘ 𝟙 s) α) (𝟙 z ×ₘ g)
  have h₂ := Rel.zero (F := Y.pullback (CategoryTheory.Prod.fst C J))
    (Chain.cons (sect s c) (f ×ₘ 𝟙 s) α') (𝟙 z ×ₘ g)
  rw [value_cons_sect_mkHom] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The chain of the cylinder homotopy of a chain followed by a morphism with the parameter
`α β`, at the time `β`: the chain at the level `s`, the morphism with the parameter `α`, and
the passage to the level `e` with the parameter `β`, up to the identifications. -/
theorem rel_prism_cons_mul {x y z : C} (c : Chain X x y) (f : y ⟶ z) (α β : unitInterval) :
    Rel (Y.pullback (CategoryTheory.Prod.fst C J)) (prism g (Chain.cons c f (α * β)) β)
      (Chain.cons (Chain.cons (sect s c) (f ×ₘ 𝟙 s) α) (𝟙 z ×ₘ g) β) := by
  rw [prism_cons_of_le g c f unitInterval.mul_le_right]
  by_cases hβ : β = 0
  · subst hβ
    exact rel_cons_sect_mkHom_zero Y g c f _ _
  · rw [ratio_mul_right α hβ]
    exact Rel.refl _

/-- The quotient of a nonzero number by itself. -/
theorem _root_.HomotopyCoherentDiagram.ratio_self {ρ : unitInterval} (hρ : ρ ≠ 0) :
    ratio ρ ρ = 1 := by
  have h := ratio_mul_right 1 hρ
  rwa [one_mul] at h

/-- The chain of the cylinder homotopy of a chain followed by a morphism with the parameter
`ρ`, at the time `ρ σ`: the chain of the cylinder homotopy at the time `σ`, followed by the
morphism at the level `e`, up to the identifications. -/
theorem rel_prism_cons_mul' {x y z : C} (c : Chain X x y) (f : y ⟶ z) (ρ σ : unitInterval) :
    Rel (Y.pullback (CategoryTheory.Prod.fst C J)) (prism g (Chain.cons c f ρ) (ρ * σ))
      (Chain.cons (prism g c σ) (f ×ₘ 𝟙 e) ρ) := by
  by_cases h : ρ ≤ ρ * σ
  · rw [prism_cons_of_le g c f h]
    by_cases hρ : ρ = 0
    · subst hρ
      rw [zero_mul]
      have h₁ := Rel.zero (F := Y.pullback (CategoryTheory.Prod.fst C J))
        (Chain.cons (sect s c) (f ×ₘ 𝟙 s) (ratio 0 0)) (𝟙 z ×ₘ g)
      have h₂ := Rel.zero (F := Y.pullback (CategoryTheory.Prod.fst C J)) (prism g c σ)
        (f ×ₘ 𝟙 e)
      rw [value_cons_sect_mkHom] at h₁
      rw [value_prism] at h₂
      exact h₁.trans h₂.symm
    · have hρσ : ρ * σ = ρ := le_antisymm unitInterval.mul_le_left h
      have hσ : σ = 1 := by
        have hρ' : (ρ : ℝ) ≠ 0 := fun h0 => hρ (Subtype.ext h0)
        have h₁ : (ρ : ℝ) * σ = ρ := congrArg Subtype.val hρσ
        exact Subtype.ext (mul_right_cancel₀ hρ'
          (show (σ : ℝ) * ρ = (1 : ℝ) * ρ by rw [mul_comm, h₁, one_mul]))
      subst hσ
      rw [mul_one, ratio_self hρ, prism_one]
      have h₁ := Rel.one (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect s c) (f ×ₘ 𝟙 s)
        (𝟙 z ×ₘ g) ρ
      have h₂ := Rel.one (F := Y.pullback (CategoryTheory.Prod.fst C J)) (sect s c) (𝟙 y ×ₘ g)
        (f ×ₘ 𝟙 e) ρ
      have e₁ : (f ×ₘ 𝟙 s) ≫ (𝟙 z ×ₘ g) = (𝟙 y ×ₘ g) ≫ (f ×ₘ 𝟙 e) :=
        Prod.hom_ext ((Category.comp_id f).trans (Category.id_comp f).symm)
          ((Category.id_comp g).trans (Category.comp_id g).symm)
      rw [e₁] at h₁
      exact h₁.trans h₂.symm
  · have hlt : ρ * σ < ρ := not_le.1 h
    have hρ : ρ ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hlt
      exact lt_irrefl _ hlt
    rw [prism_cons_of_lt g c f hlt, mul_comm, ratio_mul_right σ hρ]
    exact Rel.refl _

end Rel

end Chain

section Continuity

/-- A function is continuous on the image of a closed map if its composite with the map is
continuous. -/
theorem continuousOn_range_of_comp {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] {π : A → B} (hπ : IsClosedMap π) {F : B → Z}
    (h : Continuous (F ∘ π)) : ContinuousOn F (Set.range π) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨π '' ((F ∘ π) ⁻¹' t), hπ _ (ht.preimage h), ?_⟩
  ext b
  constructor
  · rintro ⟨hb, a, rfl⟩
    exact ⟨⟨a, hb, rfl⟩, a, rfl⟩
  · rintro ⟨⟨a, ha, rfl⟩, -⟩
    exact ⟨ha, a, rfl⟩

/-- Gluing two sequences of parameters is continuous in both. -/
theorem continuous_glue (n : ℕ) :
    Continuous fun q : (ℕ → unitInterval) × (ℕ → unitInterval) => glue n q.1 q.2 := by
  refine continuous_pi fun j => ?_
  by_cases h : j < n
  · simp only [glue, if_pos h]
    exact (continuous_apply j).comp continuous_fst
  · simp only [glue, if_neg h]
    exact (continuous_apply (j - n)).comp continuous_snd

/-- Putting a term in front of a sequence of parameters is continuous in both. -/
theorem continuous_push :
    Continuous fun q : unitInterval × (ℕ → unitInterval) => push q.1 q.2 := by
  refine continuous_pi fun j => ?_
  cases j with
  | zero => exact continuous_fst
  | succ j => exact (continuous_apply j).comp continuous_snd

end Continuity

namespace Hocolim

variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J] {X : C → Type w}
  [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c} (Y : HomotopyCoherentDiagram X base)
  {s e : J} (g : s ⟶ e)

/-- The point of a piece, as a function of a sequence of parameters and the point, is
continuous. -/
theorem continuous_mk_seq {x y : C} (p : Quiver.Path x y) :
    Continuous fun q : (ℕ → unitInterval) × X x => mk Y p (fun j => q.1 j) q.2 := by
  have h : Continuous fun q : (ℕ → unitInterval) × X x => fun j : Fin p.length => q.1 j :=
    continuous_pi fun j : Fin p.length => (continuous_apply (j : ℕ)).comp continuous_fst
  exact (continuous_mk Y p).comp (h.prodMk continuous_snd)

/-- The point of the chain of a cell followed by a sequence of morphisms. -/
theorem toPoint_ofCell_append {x y z : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x)
    (q : Quiver.Path y z) (τ : ℕ → unitInterval) :
    ((Chain.ofCell p t a).append q τ).toPoint Y =
      mk Y (p.comp q) (fun j => glue p.length t τ j) a := by
  rw [Chain.toPoint_append]
  refine mk_congr Y (congrArg (fun r => Quiver.Path.comp r q) (Chain.path_ofCell p t a))
    (fun j _ => ?_) (Chain.point_ofCell p t a)
  rw [Chain.path_ofCell]
  by_cases h : j < p.length
  · rw [glue_of_lt _ _ h, glue_of_lt _ _ h, Chain.par_ofCell p t a h]
  · rw [glue_of_le _ _ (not_lt.1 h), glue_of_le _ _ (not_lt.1 h)]

/-- The cylinder homotopy on the pieces of the homotopy colimit, at the time `τ`: the point
of the chain of the cylinder homotopy of the chain of a cell. -/
noncomputable def prismCell (τ : unitInterval) ⦃x y : C⦄ (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) (a : X x) :
    (Hocolim (Y.pullback (CategoryTheory.Prod.fst C J))).right :=
  (Chain.prism g (Chain.ofCell p (extendSeq t) a) τ).toPoint
    (Y.pullback (CategoryTheory.Prod.fst C J))

/-- The cylinder homotopy on a piece, for parameters given by a sequence of numbers. -/
theorem prismCell_apply (τ : unitInterval) {x y : C} (p : Quiver.Path x y)
    (t : ℕ → unitInterval) (a : X x) :
    prismCell Y g τ p (fun j => t j) a =
      (Chain.prism g (Chain.ofCell p t a) τ).toPoint
        (Y.pullback (CategoryTheory.Prod.fst C J)) := by
  rw [prismCell, Chain.ofCell_congr p a fun j hj => extendSeq_restrict t hj]

/-- **The cylinder homotopy respects the identifications** of the homotopy colimit, at every
time. -/
theorem cellsLift_prismCell_eq (τ : unitInterval) :
    ∀ c c', HocolimRel Y c c' →
      cellsLift (Hocolim (Y.pullback (CategoryTheory.Prod.fst C J))).pt (prismCell Y g τ) c =
        cellsLift (Hocolim (Y.pullback (CategoryTheory.Prod.fst C J))).pt (prismCell Y g τ) c' := by
  refine cellsLift_eq_of_hocolimRel Y _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y q t a
    rw [prismCell_apply, prismCell_apply]
    have h := ((Chain.prismRel_id_first Y g a (t 0)).append q fun j => t (1 + j)).2 τ
    have e₁ : Chain.ofCell ((𝟙 x : x ⟶ x).toPath.comp q) t a =
        (Chain.cons (Chain.nil a) (𝟙 x) (t 0)).append q fun j => t (1 + j) := by
      rw [Chain.ofCell_comp]
      rfl
    have e₂ : Chain.ofCell q (fun j => skip 0 t j) a =
        (Chain.nil a).append q fun j => t (1 + j) := by
      rw [Chain.ofCell_eq_append]
      exact Chain.append_congr _ q fun j _ => by
        rw [skip_of_le _ (Nat.zero_le j), Nat.add_comm]
    rw [e₁, e₂]
    exact h.toPoint_eq
  · intro w x y z p f q t a
    rw [prismCell_apply, prismCell_apply]
    have h := ((Chain.prismRel_id_later Y g (Chain.ofCell p t a) f (t p.length)
      (t (p.length + 1))).append q fun j => t (p.length + 2 + j)).2 τ
    have e₁ : Chain.ofCell ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) t a =
        (Chain.cons (Chain.cons (Chain.ofCell p t a) f (t p.length)) (𝟙 y)
          (t (p.length + 1))).append q fun j => t (p.length + 2 + j) := by
      rw [← Quiver.Path.comp_assoc, Chain.ofCell_comp]
      rfl
    have e₂ : Chain.ofCell ((p.cons f).comp q) (fun j => merge p.length t j) a =
        (Chain.cons (Chain.ofCell p t a) f (t p.length * t (p.length + 1))).append q
          fun j => t (p.length + 2 + j) := by
      rw [Chain.ofCell_comp]
      change (Chain.cons (Chain.ofCell p (merge p.length t) a) f
        (merge p.length t p.length)).append q _ = _
      rw [Chain.ofCell_congr p a fun j hj => merge_of_lt t hj, merge_self]
      exact Chain.append_congr _ q fun j _ => by
        change merge p.length t (p.length + 1 + j) = t (p.length + 2 + j)
        rw [merge_of_gt t (by omega)]
        exact congrArg t (by omega)
    rw [e₁, e₂]
    exact h.toPoint_eq
  · intro w x y z p f q t a ht
    rw [prismCell_apply, prismCell_apply Y g τ q fun j => t (p.length + 1 + j)]
    have h := ((Chain.prismRel_zero Y g (Chain.ofCell p t a) f).append q
      fun j => t (p.length + 1 + j)).2 τ
    have e₁ : Chain.ofCell ((p.cons f).comp q) t a =
        (Chain.cons (Chain.ofCell p t a) f 0).append q fun j => t (p.length + 1 + j) := by
      rw [Chain.ofCell_comp]
      change (Chain.cons (Chain.ofCell p t a) f (t p.length)).append q _ = _
      rw [ht]
      rfl
    have e₂ : Chain.ofCell q (fun j => t (p.length + 1 + j)) (Y.map (p.cons f) (fun j => t j, a)) =
        (Chain.nil (Chain.value Y (Chain.ofCell p t a) f)).append q
          fun j => t (p.length + 1 + j) := by
      rw [Chain.ofCell_eq_append, Chain.value_ofCell]
    rw [e₁, e₂]
    exact h.toPoint_eq
  · intro w x y z z' p f k q t a ht
    rw [prismCell_apply, prismCell_apply]
    have h := ((Chain.prismRel_one Y g (Chain.ofCell p t a) f k (t (p.length + 1))).append q
      fun j => t (p.length + 2 + j)).2 τ
    have e₁ : Chain.ofCell ((p.cons f).comp (k.toPath.comp q)) t a =
        (Chain.cons (Chain.cons (Chain.ofCell p t a) f 1) k (t (p.length + 1))).append q
          fun j => t (p.length + 2 + j) := by
      rw [← Quiver.Path.comp_assoc, Chain.ofCell_comp]
      change (Chain.cons (Chain.cons (Chain.ofCell p t a) f (t p.length)) k
        (t (p.length + 1))).append q _ = _
      rw [ht]
      rfl
    have e₂ : Chain.ofCell ((p.cons (f ≫ k)).comp q) (fun j => skip p.length t j) a =
        (Chain.cons (Chain.ofCell p t a) (f ≫ k) (t (p.length + 1))).append q
          fun j => t (p.length + 2 + j) := by
      rw [Chain.ofCell_comp]
      change (Chain.cons (Chain.ofCell p (skip p.length t) a) (f ≫ k)
        (skip p.length t p.length)).append q _ = _
      rw [Chain.ofCell_congr p a fun j hj => skip_of_lt t hj, skip_of_le t le_rfl]
      exact Chain.append_congr _ q fun j _ => by
        change skip p.length t (p.length + 1 + j) = t (p.length + 2 + j)
        rw [skip_of_le t (by omega)]
        exact congrArg t (by omega)
    rw [e₁, e₂]
    exact h.toPoint_eq
  · intro x y z p f t a ht
    rw [prismCell_apply, prismCell_apply]
    change (Chain.prism g (Chain.cons (Chain.ofCell p t a) f (t p.length)) τ).toPoint _ = _
    rw [ht, Chain.toPoint_prism_cons_one]
  · intro x y p t
    exact Chain.toPoint_eq_pt _ _
      ((Chain.point_prism g _ τ).trans (Chain.point_ofCell p _ _))

/-- The point of the chain of the cylinder homotopy of a cell, followed by further morphisms
of the product category, as a function of the time, the parameters of the cell, the parameters
of the further morphisms, and the point. -/
noncomputable def prismTail {x y : C} (p : Quiver.Path x y) {z : C × J}
    (Q : Quiver.Path ((y, e) : C × J) z)
    (q : (unitInterval × (ℕ → unitInterval) × (ℕ → unitInterval)) × X x) :
    (Hocolim (Y.pullback (CategoryTheory.Prod.fst C J))).right :=
  ((Chain.prism g (Chain.ofCell p q.1.2.1 q.2) q.1.1).append Q q.1.2.2).toPoint
    (Y.pullback (CategoryTheory.Prod.fst C J))

/-- **The cylinder homotopy is continuous on every piece**, also when further morphisms
follow. For a sequence that ends with a morphism `f` with the parameter `r`, the set of the
times `τ ≥ r` is the image of the proper map `(α, β) ↦ (α β, β)` and the set of the times
`τ ≤ r` is the image of the proper map `(ρ, σ) ↦ (ρ, ρ σ)`; on the sources of these maps the
homotopy is the map of one piece, respectively the homotopy for the sequence without `f`. -/
theorem continuous_prismTail {x y : C} (p : Quiver.Path x y) :
    ∀ {z : C × J} (Q : Quiver.Path ((y, e) : C × J) z), Continuous (prismTail Y g p Q) := by
  induction p with
  | nil =>
    intro z Q
    have h : prismTail Y g (Quiver.Path.nil : Quiver.Path x x) Q = fun q =>
        mk (Y.pullback (CategoryTheory.Prod.fst C J))
          (((Quiver.Path.nil : Quiver.Path ((x, s) : C × J) (x, s)).cons (𝟙 x ×ₘ g)).comp Q)
          (fun j => glue 0 (fun _ => 0) (push q.1.1 q.1.2.2) j) q.2 :=
      funext fun q => Chain.toPoint_cons_append _ (Chain.sect s (Chain.nil q.2)) (𝟙 x ×ₘ g)
        q.1.1 Q q.1.2.2
    rw [h]
    have h₁ : Continuous fun q : (unitInterval × (ℕ → unitInterval) × (ℕ → unitInterval)) × X x =>
        glue 0 (fun _ => 0) (push q.1.1 q.1.2.2) :=
      (continuous_glue 0).comp (continuous_const.prodMk (continuous_push.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))))
    exact (continuous_mk_seq (Y.pullback (CategoryTheory.Prod.fst C J)) _).comp
      (h₁.prodMk continuous_snd)
  | @cons y' y p f ih =>
    intro z Q
    let πA : (unitInterval × unitInterval × (ℕ → unitInterval) × (ℕ → unitInterval)) × X x →
        (unitInterval × (ℕ → unitInterval) × (ℕ → unitInterval)) × X x :=
      Prod.map (fun q => (q.2.1, Function.update q.2.2.1 p.length (q.1 * q.2.1), q.2.2.2)) id
    let πB : (unitInterval × unitInterval × (ℕ → unitInterval) × (ℕ → unitInterval)) × X x →
        (unitInterval × (ℕ → unitInterval) × (ℕ → unitInterval)) × X x :=
      Prod.map (fun q => (q.2.1 * q.1, Function.update q.2.2.1 p.length q.2.1, q.2.2.2)) id
    have hπA : Continuous fun q : unitInterval × unitInterval × (ℕ → unitInterval) ×
        (ℕ → unitInterval) =>
        (q.2.1, Function.update q.2.2.1 p.length (q.1 * q.2.1), q.2.2.2) :=
      (continuous_fst.comp continuous_snd).prodMk
        ((Continuous.update (f := fun q : unitInterval × unitInterval × (ℕ → unitInterval) ×
            (ℕ → unitInterval) => q.2.2.1)
          (continuous_fst.comp (continuous_snd.comp continuous_snd)) p.length
          (continuous_fst.mul (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hπB : Continuous fun q : unitInterval × unitInterval × (ℕ → unitInterval) ×
        (ℕ → unitInterval) =>
        (q.2.1 * q.1, Function.update q.2.2.1 p.length q.2.1, q.2.2.2) :=
      ((continuous_fst.comp continuous_snd).mul continuous_fst).prodMk
        ((Continuous.update (f := fun q : unitInterval × unitInterval × (ℕ → unitInterval) ×
            (ℕ → unitInterval) => q.2.2.1)
          (continuous_fst.comp (continuous_snd.comp continuous_snd)) p.length
          (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hclA : IsClosedMap πA := (hπA.isProperMap.prodMap isProperMap_id).isClosedMap
    have hclB : IsClosedMap πB := (hπB.isProperMap.prodMap isProperMap_id).isClosedMap
    have hcell : ∀ (t : ℕ → unitInterval) (r : unitInterval) (a : X x),
        Chain.ofCell (p.cons f) (Function.update t p.length r) a =
          Chain.cons (Chain.ofCell p t a) f r := by
      intro t r a
      change Chain.cons (Chain.ofCell p (Function.update t p.length r) a) f
        (Function.update t p.length r p.length) = _
      rw [Function.update_self,
        Chain.ofCell_congr p a fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _]
    have hm₁ : Continuous fun q : (unitInterval × unitInterval × (ℕ → unitInterval) ×
        (ℕ → unitInterval)) × X x =>
        ((Chain.cons (Chain.cons (Chain.sect s (Chain.ofCell p q.1.2.2.1 q.2)) (f ×ₘ 𝟙 s) q.1.1)
          (𝟙 y ×ₘ g) q.1.2.1).append Q q.1.2.2.2).toPoint
          (Y.pullback (CategoryTheory.Prod.fst C J)) := by
      have h : (fun q : (unitInterval × unitInterval × (ℕ → unitInterval) ×
          (ℕ → unitInterval)) × X x =>
          ((Chain.cons (Chain.cons (Chain.sect s (Chain.ofCell p q.1.2.2.1 q.2)) (f ×ₘ 𝟙 s)
            q.1.1) (𝟙 y ×ₘ g) q.1.2.1).append Q q.1.2.2.2).toPoint
            (Y.pullback (CategoryTheory.Prod.fst C J))) = fun q =>
          mk (Y.pullback (CategoryTheory.Prod.fst C J))
            (((CategoryTheory.Prod.sectL C s).toPrefunctor.mapPath p).comp
              ((f ×ₘ 𝟙 s).toPath.comp ((𝟙 y ×ₘ g).toPath.comp Q)))
            (fun j => glue ((CategoryTheory.Prod.sectL C s).toPrefunctor.mapPath p).length
              q.1.2.2.1 (push q.1.1 (push q.1.2.1 q.1.2.2.2)) j) q.2 := by
        funext q
        refine (congrArg (fun c => ((Chain.cons (Chain.cons c (f ×ₘ 𝟙 s) q.1.1) (𝟙 y ×ₘ g)
          q.1.2.1).append Q q.1.2.2.2).toPoint (Y.pullback (CategoryTheory.Prod.fst C J)))
          (Chain.sect_ofCell s p q.1.2.2.1 q.2)).trans ?_
        refine (congrArg (Chain.toPoint (Y.pullback (CategoryTheory.Prod.fst C J)))
          ((Chain.cons_append _ _ _ _ _).trans (Chain.cons_append _ _ _ _ _))).trans ?_
        exact toPoint_ofCell_append (Y.pullback (CategoryTheory.Prod.fst C J)) _ _ _ _ _
      rw [h]
      have h₁ : Continuous fun q : (unitInterval × unitInterval × (ℕ → unitInterval) ×
          (ℕ → unitInterval)) × X x =>
          glue ((CategoryTheory.Prod.sectL C s).toPrefunctor.mapPath p).length q.1.2.2.1
            (push q.1.1 (push q.1.2.1 q.1.2.2.2)) :=
        (continuous_glue _).comp
          ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_push.comp ((continuous_fst.comp continuous_fst).prodMk
              (continuous_push.comp ((continuous_fst.comp (continuous_snd.comp
                continuous_fst)).prodMk (continuous_snd.comp (continuous_snd.comp
                  (continuous_snd.comp continuous_fst))))))))
      exact (continuous_mk_seq (Y.pullback (CategoryTheory.Prod.fst C J)) _).comp
        (h₁.prodMk continuous_snd)
    have hm₂ : Continuous fun q : (unitInterval × unitInterval × (ℕ → unitInterval) ×
        (ℕ → unitInterval)) × X x =>
        prismTail Y g p ((f ×ₘ 𝟙 e).toPath.comp Q)
          ((q.1.1, q.1.2.2.1, push q.1.2.1 q.1.2.2.2), q.2) :=
      (ih _).comp (((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_push.comp ((continuous_fst.comp (continuous_snd.comp
            continuous_fst)).prodMk (continuous_snd.comp (continuous_snd.comp
              (continuous_snd.comp continuous_fst))))))).prodMk continuous_snd)
    have hA : ∀ q, prismTail Y g (p.cons f) Q (πA q) =
        ((Chain.cons (Chain.cons (Chain.sect s (Chain.ofCell p q.1.2.2.1 q.2)) (f ×ₘ 𝟙 s) q.1.1)
          (𝟙 y ×ₘ g) q.1.2.1).append Q q.1.2.2.2).toPoint
          (Y.pullback (CategoryTheory.Prod.fst C J)) := by
      rintro ⟨⟨α, β, t, u⟩, a⟩
      change ((Chain.prism g (Chain.ofCell (p.cons f) (Function.update t p.length (α * β)) a)
        β).append Q u).toPoint _ = _
      rw [hcell]
      exact (Chain.rel_prism_cons_mul Y g _ f α β).toPoint_append_eq Q u
    have hB : ∀ q, prismTail Y g (p.cons f) Q (πB q) =
        prismTail Y g p ((f ×ₘ 𝟙 e).toPath.comp Q)
          ((q.1.1, q.1.2.2.1, push q.1.2.1 q.1.2.2.2), q.2) := by
      rintro ⟨⟨σ, ρ, t, u⟩, a⟩
      change ((Chain.prism g (Chain.ofCell (p.cons f) (Function.update t p.length ρ) a)
        (ρ * σ)).append Q u).toPoint _ =
        ((Chain.prism g (Chain.ofCell p t a) σ).append ((f ×ₘ 𝟙 e).toPath.comp Q)
          (push ρ u)).toPoint _
      rw [hcell, ← Chain.cons_append]
      exact (Chain.rel_prism_cons_mul' Y g _ f ρ σ).toPoint_append_eq Q u
    have hcA : ContinuousOn (prismTail Y g (p.cons f) Q) (Set.range πA) :=
      continuousOn_range_of_comp hclA (hm₁.congr fun q => (hA q).symm)
    have hcB : ContinuousOn (prismTail Y g (p.cons f) Q) (Set.range πB) :=
      continuousOn_range_of_comp hclB (hm₂.congr fun q => (hB q).symm)
    have hcover : Set.range πA ∪ Set.range πB = Set.univ := by
      refine Set.eq_univ_of_forall fun q => ?_
      obtain ⟨⟨τ, t, u⟩, a⟩ := q
      rcases le_total (t p.length) τ with h | h
      · refine Or.inl ⟨((ratio (t p.length) τ, τ, t, u), a), ?_⟩
        change ((τ, Function.update t p.length (ratio (t p.length) τ * τ), u), a) = _
        rw [ratio_mul_cancel h, Function.update_eq_self]
      · refine Or.inr ⟨((ratio τ (t p.length), t p.length, t, u), a), ?_⟩
        change ((t p.length * ratio τ (t p.length), Function.update t p.length (t p.length), u),
          a) = _
        rw [mul_comm, ratio_mul_cancel h, Function.update_eq_self]
    have hc := hcA.union_of_isClosed hcB hclA.isClosed_range hclB.isClosed_range
    rw [hcover] at hc
    exact continuousOn_univ.1 hc

/-- **The cylinder homotopy.** Let `Y` be a homotopy coherent diagram on `C` and `g : s ⟶ e` a
morphism of a category `J`. The two maps from the homotopy colimit of `Y` to the homotopy
colimit of the restriction of `Y` to `C × J` along the first projection that are given by the
sections of `s` and of `e` are homotopic, by a homotopy that keeps the base point: there is a
map `H` on `[0, 1] × hocolim Y` that at the time `0` sends the point
`(fₙ, …, f₁; t₁, …, tₙ; a)` to the point with the same parameters over the sequence at the
level `e`, at the time `1` to the point over the sequence at the level `s`, and that sends
the base point to the base point at every time. -/
theorem exists_homotopy_sections (g : s ⟶ e) :
    ∃ H : C(unitInterval × (Hocolim Y).right,
        (Hocolim (Y.pullback (CategoryTheory.Prod.fst C J))).right),
      (∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x),
        H (0, mk Y p (fun j => t j) a) =
          mk (Y.pullback (CategoryTheory.Prod.fst C J))
            ((CategoryTheory.Prod.sectL C e).toPrefunctor.mapPath p) (fun j => t j) a) ∧
      (∀ {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x),
        H (1, mk Y p (fun j => t j) a) =
          mk (Y.pullback (CategoryTheory.Prod.fst C J))
            ((CategoryTheory.Prod.sectL C s).toPrefunctor.mapPath p) (fun j => t j) a) ∧
      ∀ u, H (u, (Hocolim Y).pt) = (Hocolim (Y.pullback (CategoryTheory.Prod.fst C J))).pt := by
  have hc : Continuous fun q : unitInterval × (Hocolim Y).right =>
      lift Y (Hocolim (Y.pullback (CategoryTheory.Prod.fst C J))).pt (prismCell Y g q.1)
        (cellsLift_prismCell_eq Y g q.1) q.2 := by
    refine continuous_lift_prod (fun _ => (Hocolim (Y.pullback (CategoryTheory.Prod.fst C J))).pt)
      (fun τ => prismCell Y g τ) (cellsLift_prismCell_eq Y g) continuous_const fun x y p => ?_
    have h₁ : Continuous fun q : unitInterval × ((Fin p.length → unitInterval) × X x) =>
        (((q.1, extendSeq q.2.1, fun _ : ℕ => (0 : unitInterval)), q.2.2) :
          (unitInterval × (ℕ → unitInterval) × (ℕ → unitInterval)) × X x) :=
      (continuous_fst.prodMk ((continuous_extendSeq.comp (continuous_fst.comp
        continuous_snd)).prodMk continuous_const)).prodMk (continuous_snd.comp continuous_snd)
    exact (continuous_prismTail Y g p Quiver.Path.nil).comp h₁
  refine ⟨⟨_, hc⟩, fun p t a => ?_, fun p t a => ?_, fun u => rfl⟩
  · change prismCell Y g 0 p (fun j => t j) a = _
    rw [prismCell_apply, (Chain.rel_prism_zero Y g _).toPoint_eq, Chain.sect_ofCell]
    exact Chain.toPoint_ofCell _ _ _ _
  · change prismCell Y g 1 p (fun j => t j) a = _
    rw [prismCell_apply, Chain.toPoint_prism_one, Chain.sect_ofCell]
    exact Chain.toPoint_ofCell _ _ _ _

end Hocolim

end HomotopyCoherentDiagram
