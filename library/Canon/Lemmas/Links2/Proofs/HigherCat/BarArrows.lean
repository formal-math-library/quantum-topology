/-
The arrows of the bar construction and those of the official delooping.
-/
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.BarHom
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.OrderedMonoidNerve

/-!
# The arrows of the bar construction

The (n+1)-fold bar construction `HigherCat.bar (n + 1) A` of a commutative monoid `A` consists of
the labellings of grids by elements of `A`.  Cut into layers in the first direction, such a
labelling is a tuple of labellings of grids of one dimension less, so the bar construction is the
official delooping of the n-fold one.  Under this isomorphism the identification
`HigherCat.barHomIso` of its looping with the n-fold bar construction is the official map
`HigherCat.NUpleSimplicialSpace.iteratedLooping.toCell` from a looping to the cells.

## Main definitions

* `Published2.Links.HigherCat.barIso`: the bar construction is an official delooping.

## Main results

* `Published2.Links.HigherCat.barHomIso_hom_app`: the two descriptions of its looping agree.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published2.Links.HigherCat

variable {n : ℕ} {A : Type u} [AddCommMonoid A]

/-- A grid vertex from its first coordinate and the others. -/
abbrev consVertex (K : Fin (n + 1) → SimplexCategory) (a : Fin ((K 0).len + 1))
    (p : GridVertex fun j : Fin n => K j.succ) : GridVertex K :=
  Fin.cons (α := fun i => Fin ((K i).len + 1)) a p

/-- The coordinates of a grid vertex after the first. -/
abbrev tailVertex {K : Fin (n + 1) → SimplexCategory} (P : GridVertex K) :
    GridVertex fun j : Fin n => K j.succ :=
  Fin.tail (α := fun i => Fin ((K i).len + 1)) P

/-- The restriction of a labelling of a grid to the boxes between two heights in the first
direction. -/
def slab {K : Fin (n + 1) → SimplexCategory} (f : (barSet (n + 1) A).obj (op K))
    (a b : Fin ((K 0).len + 1)) : boxSubmonoid A fun j : Fin n => K j.succ :=
  ⟨fun p q => f.1 (consVertex K a p) (consVertex K b q),
    fun p q ⟨i, h⟩ => f.2.1 _ _ ⟨i.succ, h⟩, fun i p q y hp hq => by
      have h := f.2.2 i.succ (consVertex K a p) (consVertex K b q) y hp hq
      rwa [← Fin.cons_update, ← Fin.cons_update] at h⟩

/-- A slab without height carries no labels. -/
theorem slab_eq_zero {K : Fin (n + 1) → SimplexCategory} (f : (barSet (n + 1) A).obj (op K))
    {a b : Fin ((K 0).len + 1)} (h : b ≤ a) : slab f a b = 0 :=
  Subtype.ext (funext fun _ => funext fun _ => f.2.1 _ _ ⟨0, h⟩)

/-- The labels of a slab add up when the slab is cut. -/
theorem slab_add_slab {K : Fin (n + 1) → SimplexCategory} (f : (barSet (n + 1) A).obj (op K))
    {a y b : Fin ((K 0).len + 1)} (ha : a ≤ y) (hb : y ≤ b) :
    slab f a y + slab f y b = slab f a b :=
  Subtype.ext (funext fun p => funext fun q => by
    have h := f.2.2 0 (consVertex K a p) (consVertex K b q) y ha hb
    rw [Fin.update_cons_zero, Fin.update_cons_zero] at h
    exact h.symm)

/-- The labels of a slab are the sum of those of its layers. -/
theorem sum_slab {K : Fin (n + 1) → SimplexCategory} (f : (barSet (n + 1) A).obj (op K))
    (a b : Fin ((K 0).len + 1)) :
    (∑ j : Fin (K 0).len, if a < j.succ ∧ j.succ ≤ b then slab f j.castSucc j.succ else 0) =
      slab f a b :=
  prod_steps_eq (M := Multiplicative (boxSubmonoid A fun j : Fin n => K j.succ))
    (fun i j => Multiplicative.ofAdd (slab f i j)) (fun _ _ h => slab_eq_zero f h)
    (fun _ _ _ h h' => slab_add_slab f h h') a b

/-- The sum of the labellings of the layers between two heights. -/
def layerSum {K : Fin (n + 1) → SimplexCategory}
    (c : Fin (K 0).len → boxSubmonoid A fun j : Fin n => K j.succ) (a b : Fin ((K 0).len + 1)) :
    boxSubmonoid A fun j : Fin n => K j.succ :=
  ∑ j : Fin (K 0).len, if a < j.succ ∧ j.succ ≤ b then c j else 0

/-- There are no layers between a height and a lower one. -/
theorem layerSum_eq_zero {K : Fin (n + 1) → SimplexCategory}
    (c : Fin (K 0).len → boxSubmonoid A fun j : Fin n => K j.succ) {a b : Fin ((K 0).len + 1)}
    (h : b ≤ a) : layerSum c a b = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg fun h' => (h'.1.trans_le h'.2).not_ge h

/-- The layers between two heights are those below and those above a height between them. -/
theorem layerSum_add_layerSum {K : Fin (n + 1) → SimplexCategory}
    (c : Fin (K 0).len → boxSubmonoid A fun j : Fin n => K j.succ) {a y b : Fin ((K 0).len + 1)}
    (ha : a ≤ y) (hb : y ≤ b) : layerSum c a y + layerSum c y b = layerSum c a b := by
  rw [layerSum, layerSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_or_gt j.succ y with h | h
  · rw [if_neg (fun h' => h'.1.not_ge h : ¬ (y < j.succ ∧ j.succ ≤ b)), add_zero]
    exact if_congr (and_congr_right fun _ => iff_of_true h (h.trans hb)) rfl rfl
  · rw [if_neg (fun h' => h.not_ge h'.2 : ¬ (a < j.succ ∧ j.succ ≤ y)), zero_add]
    exact if_congr (and_congr_left fun _ => iff_of_true h (ha.trans_lt h)) rfl rfl

/-- A labelling of a grid is the same as one of each of its layers in the first direction. -/
def layers (K : Fin (n + 1) → SimplexCategory) :
    (barSet (n + 1) A).obj (op K) ≃
      (Fin (K 0).len → boxSubmonoid A fun j : Fin n => K j.succ) where
  toFun f j := slab f j.castSucc j.succ
  invFun c := ⟨fun P Q => (layerSum c (P 0) (Q 0)).1 (tailVertex P) (tailVertex Q), by
    refine ⟨fun P Q ⟨i, h⟩ => ?_, fun i P Q y hP hQ => ?_⟩
    · refine Fin.cases (fun h => ?_) (fun i h => ?_) i h
      · beta_reduce
        rw [layerSum_eq_zero c h]
        rfl
      · exact (layerSum c (P 0) (Q 0)).2.1 _ _ ⟨i, h⟩
    · revert y hP hQ
      refine Fin.cases (fun y hP hQ => ?_) (fun i y hP hQ => ?_) i
      · beta_reduce
        rw [Function.update_self, Function.update_self, tailVertex, tailVertex, tailVertex,
          tailVertex, Fin.tail_update_zero, Fin.tail_update_zero, ← layerSum_add_layerSum c hP hQ]
        rfl
      · beta_reduce
        rw [Function.update_of_ne (Fin.succ_ne_zero i).symm,
          Function.update_of_ne (Fin.succ_ne_zero i).symm, tailVertex, tailVertex, tailVertex,
          tailVertex, Fin.tail_update_succ, Fin.tail_update_succ]
        exact (layerSum c (P 0) (Q 0)).2.2 i _ _ y hP hQ⟩
  left_inv f := Subtype.ext (funext fun P => funext fun Q => by
    refine (congrArg (fun g => g.1 (tailVertex P) (tailVertex Q)) (sum_slab f (P 0) (Q 0))).trans ?_
    exact congrArg₂ f.1 (Fin.cons_self_tail P) (Fin.cons_self_tail Q))
  right_inv c := funext fun j => by
    have h : layerSum c j.castSucc j.succ = c j := by
      refine (Finset.sum_eq_single j (fun i _ h => if_neg fun h' => h ?_)
        fun h => absurd (Finset.mem_univ j) h).trans (if_pos ⟨j.castSucc_lt_succ, le_rfl⟩)
      have h1 := Fin.lt_def.1 h'.1
      have h2 := Fin.le_def.1 h'.2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      exact Fin.ext (by omega)
    exact Subtype.ext (funext fun p => funext fun q => congrArg (fun g => g.1 p q) h)

/-- The step of a monotone map that passes a given height. -/
theorem cutIndex_eq_succ_iff {m k : ℕ} (θ : Fin (k + 1) →o Fin (m + 1)) (j : Fin m) (i : Fin k) :
    cutIndex θ j.succ = i.succ ↔ θ i.castSucc < j.succ ∧ j.succ ≤ θ i.succ := by
  have hN : (Finset.univ.filter fun i => θ i < j.succ).card ≤ k + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (k + 1))) fun i => θ i < j.succ
  rw [← not_lt (a := θ i.succ), lt_iff_val_lt_card θ j.succ i.castSucc,
    lt_iff_val_lt_card θ j.succ i.succ, Fin.ext_iff, cutIndex, Fin.val_ofNat]
  generalize (Finset.univ.filter fun i => θ i < j.succ).card = N at hN
  have hi := i.2
  simp only [Fin.val_castSucc, Fin.val_succ]
  rcases Nat.lt_or_ge N (k + 1) with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · obtain rfl : N = k + 1 := le_antisymm hN h
    rw [Nat.mod_self]
    omega

/-- The image of a grid vertex under a morphism of grids, coordinate by coordinate. -/
theorem map_consVertex {K K' : Fin (n + 1) → SimplexCategory} (θ : K' ⟶ K)
    (a : Fin ((K' 0).len + 1)) (p : GridVertex fun j : Fin n => K' j.succ) :
    GridVertex.map θ (consVertex K' a p) = consVertex K ((θ 0).toOrderHom a)
      (GridVertex.map (m := fun j : Fin n => K' j.succ) (m' := fun j => K j.succ)
        (fun j => θ j.succ) p) :=
  funext (Fin.cases rfl fun _ => rfl)

/-- Restricting a labelling along a morphism of grids adds up the layers that lie between two
consecutive heights. -/
theorem layers_map {K K' : Fin (n + 1) → SimplexCategory} (θ : K' ⟶ K)
    (f : (barSet (n + 1) A).obj (op K)) :
    layers K' ((barSet (n + 1) A).map θ.op f) = fun i =>
      boxSubmonoid.comap (fun j => θ j.succ)
        (gammaPush (cutIndex (θ 0).toOrderHom) (layers K f) i) := by
  funext i
  refine Eq.trans (b := boxSubmonoid.comap (fun j => θ j.succ)
    (slab f ((θ 0).toOrderHom i.castSucc) ((θ 0).toOrderHom i.succ))) ?_ ?_
  · exact Subtype.ext (funext fun p => funext fun q =>
      congrArg₂ f.1 (map_consVertex θ _ p) (map_consVertex θ _ q))
  · rw [← sum_slab]
    exact congrArg _ (Finset.sum_congr rfl fun j _ =>
      if_congr (cutIndex_eq_succ_iff _ j i).symm rfl rfl)

variable (n A)

/-- The (n+1)-fold bar construction is the official delooping of the n-fold one, with the symmetric
monoidal structure given by the addition of labels. -/
def barIso : bar (n + 1) A ≅ deloopingSpace ((barGamma n).obj (AddCommMonCat.of A)) :=
  NatIso.ofComponents (fun K => discrete.mapIso (layers K.unop).toIso) fun θ =>
    discrete_hom_ext fun f => layers_map θ.unop f

variable {n}

/-- A labelling of a grid, as the tuple of the labellings of one layer. -/
def layerIso (K : Fin n → SimplexCategory) :
    (bar n A).obj (op K) ≅
      (deloopingSpace ((barGamma n).obj (AddCommMonCat.of A))).obj (op (loopIndex 1 K)) :=
  discrete.mapIso (Equiv.funUnique (Fin 1) _).symm.toIso

/-- **The looping of the bar construction.**  On every level the isomorphism `HigherCat.barHomIso`
from the looping of the (n+1)-fold bar construction of `A` to the n-fold one is the official map
from the looping to the cells, for a cell of the official delooping of the n-fold bar
construction. -/
theorem barHomIso_hom_app (x : (bar (n + 1) A).Obj) (K : Fin n → SimplexCategory) :
    (barHomIso A x x).hom.app (op K) ≫ (layerIso A K).hom =
      iteratedLooping.toCell 1 (bar (n + 1) A) x K ≫ (barIso n A).hom.app (op (loopIndex 1 K)) := by
  refine discrete_hom_ext fun p => ?_
  refine (congrArg (fun f (_ : Fin 1) => f) (barHomLevelIso_hom_app A x x (op K) p)).trans ?_
  refine funext fun j : Fin 1 => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

end Published2.Links.HigherCat
