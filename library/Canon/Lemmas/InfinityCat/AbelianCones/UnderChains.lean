import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The extra degeneracy of chains under the simplices

A chain of simplices under `⦋s⦌` gives one under `⦋s + 1⦌` by sending the new least vertex to
the least vertex of the first simplex.  This commutes with pullback along a map of chains as soon
as the maps of the chain involved fix the least vertex, which holds on the simplices of a
skeleton outside the one before it.

## Main definitions and results

* `CoherentNerve.consZero`, `CoherentNerve.shiftUnder`, `CoherentNerve.shiftBase`;
* `CoherentNerve.fixesLeast_of_mem_skeleton`;
* `CoherentNerve.underChain_ext`, `CoherentNerve.shiftUnder_comp_underMap_zero`,
  `CoherentNerve.shiftUnder_comp_underMap_succ`, `CoherentNerve.shiftUnder_comp_underMap_one`.
-/

universe v

open CategoryTheory Simplicial Opposite

namespace CoherentNerve

/-- A map out of a simplex with a new least vertex, sent to the least one. -/
def consZero {s : ℕ} {m : SimplexCategory} (h : ⦋s⦌ ⟶ m) : ⦋s + 1⦌ ⟶ m :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases (motive := fun _ => Fin (m.len + 1)) 0 h.toOrderHom, fun x y hxy => by
      induction x using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a =>
        induction y using Fin.cases with
        | zero => exact absurd hxy (by simp)
        | succ b => exact h.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hxy)⟩

/-- Omitting the new vertex gives the map back. -/
theorem δ_zero_comp_consZero {s : ℕ} {m : SimplexCategory} (h : ⦋s⦌ ⟶ m) :
    SimplexCategory.δ 0 ≫ consZero h = h :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- Omitting another vertex commutes with adding a least one. -/
theorem δ_succ_comp_consZero {s : ℕ} {m : SimplexCategory} (i : Fin (s + 2)) (h : ⦋s + 1⦌ ⟶ m) :
    SimplexCategory.δ i.succ ≫ consZero h = consZero (SimplexCategory.δ i ≫ h) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  change Fin.cases (motive := fun _ => Fin (m.len + 1)) 0 h.toOrderHom
      (Fin.succAbove i.succ x) = Fin.cases (motive := fun _ => Fin (m.len + 1)) 0
        (fun a => h.toOrderHom (Fin.succAbove i a)) x
  induction x using Fin.cases with
  | zero => rw [Fin.succ_succAbove_zero]; rfl
  | succ a => rw [Fin.succ_succAbove_succ]; rfl

/-- Omitting the only old vertex leaves the least one. -/
theorem δ_one_comp_consZero {m : SimplexCategory} (h : ⦋0⦌ ⟶ m) :
    SimplexCategory.δ 1 ≫ consZero h = ⦋0⦌.const m 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  obtain rfl : x = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- A map that fixes the least vertex commutes with adding one. -/
theorem consZero_comp {s : ℕ} {m m' : SimplexCategory} (h : ⦋s⦌ ⟶ m) {f : m ⟶ m'}
    (hf : f.toOrderHom 0 = 0) : consZero h ≫ f = consZero (h ≫ f) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  induction x using Fin.cases with
  | zero => exact hf
  | succ a => rfl

/-- The simplex category, in the universe `v`. -/
abbrev SmallSimplex : Type v := AsSmall.{v} SimplexCategory

/-- A simplex, as an object of `SmallSimplex`. -/
abbrev smallSimplex (s : ℕ) : SmallSimplex.{v} := AsSmall.up.obj ⦋s⦌

/-- The simplices under a simplex. -/
abbrev SimplexUnder (s : ℕ) : Type v := Under (smallSimplex.{v} s)

/-- Restriction along a map of simplices. -/
abbrev underMap {s t : ℕ} (f : ⦋s⦌ ⟶ ⦋t⦌) : SimplexUnder.{v} t ⥤ SimplexUnder.{v} s :=
  Under.map (AsSmall.up.map f)

variable {n m s : ℕ}

/-- The map of a chain from its first simplex. -/
abbrev fromLeft {C : Type*} [Category C] (x : ComposableArrows C n) (j : Fin (n + 1)) :
    x.left ⟶ x.obj j :=
  x.map (homOfLE (Fin.zero_le j))

/-- The map from the first simplex to itself is the identity. -/
theorem comp_fromLeft_zero {C : Type*} [Category C] {A : C} (x : ComposableArrows C n)
    (a : A ⟶ x.left) : a ≫ fromLeft x 0 = a :=
  (congrArg (a ≫ ·) (x.map_id _)).trans (Category.comp_id a)

/-- The maps from the first simplex are natural. -/
theorem fromLeft_map {C : Type*} [Category C] (x : ComposableArrows C n) {i j : Fin (n + 1)}
    (g : i ⟶ j) : fromLeft x i ≫ x.map g = fromLeft x j :=
  (x.map_comp _ g).symm.trans (congrArg x.map (Subsingleton.elim _ _))

/-- A chain of simplices, under a simplex mapped to the first. -/
abbrev liftUnder {A : SmallSimplex.{v}} (x : ComposableArrows SmallSimplex.{v} n)
    (a : A ⟶ x.left) : ComposableArrows (Under A) n :=
  Functor.toUnder x A (fun j => a ≫ fromLeft x j)
    fun g => (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (fromLeft_map x g))

/-- The chain under `⦋s + 1⦌` of a chain under `⦋s⦌`. -/
abbrev shiftUnder (ρ : ComposableArrows (SimplexUnder.{v} s) n) :
    ComposableArrows (SimplexUnder.{v} (s + 1)) n :=
  liftUnder (ρ ⋙ Under.forget _) (AsSmall.up.map (consZero (AsSmall.down.map (ρ.obj 0).hom)))

/-- The chain under the point of a chain. -/
abbrev shiftBase (x : ComposableArrows SmallSimplex.{v} n) :
    ComposableArrows (SimplexUnder.{v} 0) n :=
  liftUnder x (AsSmall.up.map (⦋0⦌.const (AsSmall.down.obj x.left) 0))

/-- Chains under an object with the same simplices and structure maps are equal. -/
theorem underChain_ext {A : SmallSimplex.{v}} {F G : ComposableArrows (Under A) n}
    (h : F ⋙ Under.forget A = G ⋙ Under.forget A)
    (hhom : ∀ j, HEq (F.obj j).hom (G.obj j).hom) : F = G := by
  have hobj : ∀ j, F.obj j = G.obj j := fun j => by
    have e : (F.obj j).right = (G.obj j).right := CategoryTheory.Functor.congr_obj h j
    have e' := hhom j
    generalize F.obj j = a, G.obj j = b at e e' ⊢
    obtain ⟨l₁, r₁, f₁⟩ := a
    obtain ⟨l₂, r₂, f₂⟩ := b
    cases (e : r₁ = r₂)
    cases (Subsingleton.elim l₁ l₂)
    obtain rfl : f₁ = f₂ := eq_of_heq e'
    rfl
  refine CategoryTheory.Functor.ext hobj fun i j g => ?_
  refine Under.UnderMorphism.ext ?_
  have e := CategoryTheory.Functor.congr_hom h g
  simp only [Functor.comp_map, Under.forget_map] at e
  rw [e]
  simp [Under.eqToHom_right]

/-- Two chains under a simplex with the same simplices agree if they agree at the first one. -/
theorem underChain_ext_left {A : SmallSimplex.{v}} {F G : ComposableArrows (Under A) n}
    (h : F ⋙ Under.forget A = G ⋙ Under.forget A) (h₀ : HEq (F.obj 0).hom (G.obj 0).hom) :
    F = G := by
  refine underChain_ext h fun j => ?_
  have w : ∀ H : ComposableArrows (Under A) n,
      (H.obj j).hom = (H.obj 0).hom ≫ fromLeft (H ⋙ Under.forget A) j := fun H =>
    (Under.w (H.map (homOfLE (Fin.zero_le j)))).symm
  rw [w F, w G]
  have key : ∀ (x y : ComposableArrows SmallSimplex.{v} n) (a : A ⟶ x.left) (b : A ⟶ y.left),
      x = y → HEq a b → HEq (a ≫ fromLeft x j) (b ≫ fromLeft y j) := by
    rintro x _ a b rfl hab
    rw [eq_of_heq hab]
  exact key _ _ _ _ h h₀

/-- Omitting the new vertex of a shifted chain gives the chain back. -/
theorem shiftUnder_comp_underMap_zero (ρ : ComposableArrows (SimplexUnder.{v} s) n) :
    shiftUnder ρ ⋙ underMap (SimplexCategory.δ 0) = ρ := by
  refine underChain_ext_left rfl (heq_of_eq ?_)
  exact (congrArg (AsSmall.up.map (SimplexCategory.δ 0) ≫ ·)
    (comp_fromLeft_zero (ρ ⋙ Under.forget _) _)).trans
      (ULift.ext _ _ (δ_zero_comp_consZero (AsSmall.down.map (ρ.obj 0).hom)))

/-- Omitting another vertex of a shifted chain gives a shifted chain. -/
theorem shiftUnder_comp_underMap_succ (i : Fin (s + 2))
    (ρ : ComposableArrows (SimplexUnder.{v} (s + 1)) n) :
    shiftUnder ρ ⋙ underMap (SimplexCategory.δ i.succ) =
      shiftUnder (ρ ⋙ underMap (SimplexCategory.δ i)) := by
  refine underChain_ext_left rfl (heq_of_eq ?_)
  exact (congrArg (AsSmall.up.map (SimplexCategory.δ i.succ) ≫ ·)
    (comp_fromLeft_zero (ρ ⋙ Under.forget _) _)).trans
      ((ULift.ext _ _ (δ_succ_comp_consZero i (AsSmall.down.map (ρ.obj 0).hom))).trans
        (comp_fromLeft_zero (ρ ⋙ Under.forget _)
          (AsSmall.up.map (consZero (SimplexCategory.δ i ≫ AsSmall.down.map (ρ.obj 0).hom)))).symm)

/-- Omitting the old vertex of a shifted chain under the point gives the shift of the chain. -/
theorem shiftUnder_comp_underMap_one (ρ : ComposableArrows (SimplexUnder.{v} 0) n) :
    shiftUnder ρ ⋙ underMap (SimplexCategory.δ 1) = shiftBase (ρ ⋙ Under.forget _) := by
  refine underChain_ext_left rfl (heq_of_eq ?_)
  exact (congrArg (AsSmall.up.map (SimplexCategory.δ 1) ≫ ·)
    (comp_fromLeft_zero (ρ ⋙ Under.forget _) _)).trans
      ((ULift.ext _ _ (δ_one_comp_consZero (AsSmall.down.map (ρ.obj 0).hom))).trans
        (comp_fromLeft_zero (ρ ⋙ Under.forget _) (AsSmall.up.map (⦋0⦌.const
          (AsSmall.down.obj (ρ.obj 0).right) 0))).symm)

/-- On a simplex of a skeleton whose pullback is not in the one before, the map to the first
simplex of the pullback fixes the least vertex. -/
theorem fixesLeast_of_mem_skeleton {k : ℕ} {x : ComposableArrows SmallSimplex.{v} n}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hx : x ∈ ((nerve SmallSimplex.{v}).skeleton (k + 1)).obj (op ⦋n⦌))
    (hf : (nerve SmallSimplex.{v}).map f.op x ∉
      ((nerve SmallSimplex.{v}).skeleton k).obj (op ⦋m⦌)) :
    (AsSmall.down.map (fromLeft x (f.toOrderHom 0))).toOrderHom 0 = 0 := by
  obtain ⟨l, σ, hσ, y, rfl⟩ := (nerve SmallSimplex.{v}).exists_nonDegenerate x
  have := isSplitEpi_of_epi σ
  have hl : l < k + 1 := by
    refine ((nerve SmallSimplex.{v}).mem_skeleton_obj_iff_of_nonDegenerate y (k + 1)).1 ?_
    have h := ((nerve SmallSimplex.{v}).skeleton (k + 1)).map (section_ σ).op hx
    change (nerve SmallSimplex.{v}).map (section_ σ).op ((nerve SmallSimplex.{v}).map σ.op y.1) ∈
      ((nerve SmallSimplex.{v}).skeleton (k + 1)).obj (op ⦋l⦌) at h
    rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, IsSplitEpi.id, op_id,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at h
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at hf
  have hzero : σ.toOrderHom (f.toOrderHom 0) = σ.toOrderHom 0 := by
    have hsurj : Function.Surjective (f ≫ σ).toOrderHom := by
      intro i
      by_contra hi
      obtain _ | l := l
      · exact hi ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
      · obtain ⟨g, hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (f ≫ σ) i
          fun a ha => hi ⟨a, ha⟩
        refine hf ?_
        rw [hg, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
        exact ((nerve SmallSimplex.{v}).skeleton k).map g.op
          (SSet.mem_skeleton _ _ (by omega))
    obtain ⟨a, ha⟩ := hsurj 0
    refine le_antisymm ?_ (σ.toOrderHom.monotone (Fin.zero_le _))
    exact ((f ≫ σ).toOrderHom.monotone (Fin.zero_le a)).trans (ha.le.trans (Fin.zero_le _))
  have key : ∀ (z : ComposableArrows SmallSimplex.{v} l) {i j : Fin (l + 1)} (g : i ⟶ j),
      i = j → (AsSmall.down.map (z.map g)).toOrderHom 0 = 0 := by
    rintro z i _ g rfl
    obtain rfl := Subsingleton.elim g (𝟙 i)
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact key (y.1 : ComposableArrows SmallSimplex.{v} l)
    (homOfLE (σ.toOrderHom.monotone (Fin.zero_le _))) hzero.symm

end CoherentNerve
