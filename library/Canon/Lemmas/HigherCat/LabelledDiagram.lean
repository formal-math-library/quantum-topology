import Canon.Lemmas.HigherCat.DeltaPowerPush
import Canon.Lemmas.HigherCat.LabelledPowers
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The diagram of rows with labels in the differences along a simplex

The natural numbers with their order, `0` being the unit and initial, form the row at `0`.  In
the row `[k]` the identity of a positive number carries a label: a system `D i j` of integers
for `i, j ≤ k` with `D i j + D j p = D i p` and `0 ≤ D i j` for `i ≤ j`, the differences along a
weakly increasing sequence of `k + 1` integers.  Such a system is `k` natural numbers, so a
2-cell is one natural number and composable cells are added.  The rows do depend on `k`: the
maps between them restrict the systems.

## Main definitions and results

* `InfinityCat.Differences k`: the labels at `[k]`.
* `InfinityCat.LabFam.mapFibre`: a map of labels on the fibres.
* `HigherCat.labelledRows`: the rows.
* `InfinityCat.LabFam.deltaPowerPush_fromPower`: the maps between the powers restrict the labels.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The differences along weakly increasing sequences of integers indexed by `[k]`. -/
def differences (k : SimplexCategory) :
    AddSubmonoid (Fin (k.len + 1) → Fin (k.len + 1) → ℤ) where
  carrier := {D | (∀ i j p, D i j + D j p = D i p) ∧ ∀ i j, i ≤ j → 0 ≤ D i j}
  add_mem' {D E} hD hE := ⟨fun i j p => by
    simp only [Pi.add_apply, ← hD.1 i j p, ← hE.1 i j p]
    exact add_add_add_comm _ _ _ _, fun i j h => add_nonneg (hD.2 i j h) (hE.2 i j h)⟩
  zero_mem' := ⟨fun _ _ _ => add_zero _, fun _ _ _ => le_rfl⟩

/-- The monoid of the labels at `[k]`. -/
abbrev Differences (k : SimplexCategory) : Type := differences k

namespace Differences

/-- A monotone map restricts the labels. -/
def restrict {k k' : SimplexCategory} (φ : k' ⟶ k) : Differences k →+ Differences k' where
  toFun D := ⟨fun i j => D.1 (φ.toOrderHom i) (φ.toOrderHom j),
    fun _ _ _ => D.2.1 _ _ _, fun _ _ h => D.2.2 _ _ (φ.toOrderHom.monotone h)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The differences of a constant sequence vanish. -/
theorem apply_self {k : SimplexCategory} (D : Differences k) (i : Fin (k.len + 1)) :
    D.1 i i = 0 :=
  left_eq_add.1 (D.2.1 i i i).symm

/-- No label but `0` has a negative. -/
theorem eq_zero_of_add_eq_zero {k : SimplexCategory} (D E : Differences k) (h : D + E = 0) :
    D = 0 := by
  have hle : ∀ i j, i ≤ j → D.1 i j = 0 := fun i j hij => by
    have h1 : D.1 i j + E.1 i j = 0 := congrArg (fun F : Differences k => F.1 i j) h
    exact ((add_eq_zero_iff_of_nonneg (D.2.2 i j hij) (E.2.2 i j hij)).1 h1).1
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  rcases le_total i j with hij | hij
  · exact hle i j hij
  · have h1 := D.2.1 i j i
    rw [apply_self, hle j i hij, add_zero] at h1
    exact h1

/-- At `[0]` there is no label but `0`. -/
instance subsingleton_zero : Subsingleton (Differences ⦋0⦌) :=
  ⟨fun D E => Subtype.ext (funext fun i => funext fun j => by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [apply_self, apply_self])⟩

end Differences

namespace LabFam

variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B)

/-- A map of labels on the families of `n` numbers. -/
def mapFibre (n : ℕ) : Fibre A n ⥤ Fibre B n where
  obj x := ⟨x.mem⟩
  map f := ⟨(mapLab φ).map f.1, f.2⟩
  map_id _ := Subtype.ext ((mapLab φ).map_id _)
  map_comp f g := Subtype.ext ((mapLab φ).map_comp f.1 g.1)

/-- A map of labels keeps coCartesian edges, if no label but `0` has a negative. -/
theorem isCoCartesianEdge_mapLab (hA : ∀ a b : A, a + b = 0 → a = 0)
    (e : (nerve (LabFam A)) _⦋1⦌) (he : IsCoCartesianEdge (proj A) e) :
    IsCoCartesianEdge (proj B) ((nerveMap (mapLab φ)).app (op ⦋1⦌) e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h₁, h₂⟩ := of_isCoCartesianEdge hA f he
  rw [nerveMap_app_mk₁]
  exact isCoCartesianEdge_mk₁ _ h₁ (funext fun b => (congrArg φ (congrFun h₂ b)).trans φ.map_zero)

/-- If no label but `0` has a negative, an isomorphism of families of `n` numbers is an
identity. -/
theorem fibre_iso_eq_eqToHom (hA : ∀ a b : A, a + b = 0 → a = 0) {n : ℕ} (x y : Fibre A n)
    (f : x ⟶ y) (hf : IsIso f) : ∃ h : x = y, f = eqToHom h := by
  have hle : ∀ {a b : Fibre A n} (g : a ⟶ b) (i : Fin n), a.mem i ≤ b.mem i := fun g i => by
    have h := g.1.push_le i
    rw [g.2, SumFam.push_some] at h
    exact h
  obtain rfl : x = y := Fibre.ext (funext fun i => le_antisymm (hle f i) (hle (inv f) i))
  refine ⟨rfl, Subtype.ext (hom_ext f.2 (funext fun i => ?_))⟩
  by_cases h0 : x.mem i = 0
  · exact f.1.lab_eq_zero h0
  · have h := congrArg (fun g : x ⟶ x => g.1.lab i) (IsIso.hom_inv_id f)
    change (if CanLabel (fun a => (f.1.map a).bind (inv f).1.map) x.mem x.mem i then
      (inv f).1.lab i + SumFam.push (inv f).1.map f.1.lab i else 0) = 0 at h
    rw [f.2, (inv f).2, show (fun a => (some a : Option (Fin n)).bind some) = some from rfl,
      if_pos ⟨congrFun (SumFam.push_some x.mem) i, h0⟩, SumFam.push_some, add_comm] at h
    exact hA _ _ h

variable (A) in
/-- Evaluation at the identity of `⟨m⟩` commutes with a map of labels. -/
theorem deltaPowerPush_fromPower (m : HigherCat.SegalGamma)
    (hA : ∀ a b : A, a + b = 0 → a = 0) :
    deltaPowerPush (q := proj A) (r := proj B) (F := nerveMap (mapLab φ)) rfl
        (isCoCartesianEdge_mapLab φ hA) 0 m ≫ fromPower m =
      fromPower m ≫ nerveMap (mapFibre φ (powerCard m)) := by
  have hmono : Mono (nerveMap (fibreIncl (A := B) (powerCard m))) := by
    rw [← fibreIso_hom_ι]
    infer_instance
  rw [← cancel_mono (nerveMap (fibreIncl (A := B) (powerCard m))), Category.assoc,
    fromPower_fibreIncl, Category.assoc]
  have h : nerveMap (mapFibre φ (powerCard m)) ≫ nerveMap (fibreIncl (powerCard m)) =
      nerveMap (fibreIncl (powerCard m)) ≫ nerveMap (mapLab φ) := rfl
  rw [h, fromPower_fibreIncl_assoc, PropFam.deltaPowerEval, PropFam.deltaPowerEval]
  refine (deltaPowerPush_ι_assoc _ _ 0 m _).trans ?_
  rw [whiskerRight_fst_assoc, ihom_map_comp_evAt, Category.assoc, Category.assoc]

end LabFam

end InfinityCat

namespace HigherCat

open InfinityCat

/-- The rows of families of natural numbers, labelled at `[k]` by differences along `[k]`. -/
def labelledRowsFunctor : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj l := nerve (LabFam (Differences (l.unop 0)))
  map f := nerveMap (LabFam.mapLab (Differences.restrict (f.unop 0)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The maps of the rows to pointed finite sets. -/
def labelledRows : labelledRowsFunctor ⟶ (Functor.const _).obj NFin.{0} where
  app l := LabFam.proj (Differences (l.unop 0))
  naturality _ _ _ := rfl

/-- The maps between the rows keep coCartesian edges. -/
theorem isCoCartesianEdge_labelledRows ⦃l l' : (Fin 1 → SimplexCategory)ᵒᵖ⦄ (f : l ⟶ l')
    (e : (labelledRowsFunctor.obj l) _⦋1⦌) (he : IsCoCartesianEdge (labelledRows.app l) e) :
    IsCoCartesianEdge (labelledRows.app l') ((labelledRowsFunctor.map f).app _ e) :=
  LabFam.isCoCartesianEdge_mapLab _ Differences.eq_zero_of_add_eq_zero e he

end HigherCat
