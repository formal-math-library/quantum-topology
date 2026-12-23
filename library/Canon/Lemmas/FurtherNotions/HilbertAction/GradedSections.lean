/-
Graded submodules of the sections of a coherent sheaf on a chart of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartGrading
import Canon.Lemmas.FurtherNotions.HilbertAction.GradedModules

/-!
# Graded submodules of the sections over a chart

The sections of a coherent sheaf over a chart are a finitely generated graded module over the ring
of functions.  As this ring is Noetherian, graded submodules are finitely generated and satisfy the
ascending chain condition.

## Main results

* `Supplements.HilbertKTheory.exists_generators`: graded submodules are finitely generated.
* `Supplements.HilbertKTheory.le_of_combinations_le`: they are determined by submodules of a free
  module over the Noetherian ring of functions.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open CategoryTheory Functions Site GradedModule

variable {s : Finset ℕ} {F G : Site s ⥤ ModuleCat.{0} ℂ}

/-- The maps of a functor are linear in the functions. -/
structure IsLinear (F : Site s ⥤ ModuleCat.{0} ℂ) : Prop where
  map_eq {A B : Site s} (c : ℂ) (f g h : A ⟶ B) (hfg : Hom.fn h = c • Hom.fn f + Hom.fn g) :
    F.map h = c • F.map f + F.map g

theorem IsCoherent.isLinear (hF : IsCoherent F) : IsLinear F := ⟨hF.linear⟩

/-- Maps with the same function are the same. -/
theorem map_congr {A B : Site s} {f g : A ⟶ B} (h : Hom.fn f = Hom.fn g) (x : F.obj A) :
    F.map f x = F.map g x := by
  rw [hom_ext h]

/-- The composition of two maps. -/
theorem map_map {A B C : Site s} (f : A ⟶ B) (g : B ⟶ C) (x : F.obj A) :
    F.map g (F.map f x) = F.map (f ≫ g) x := by
  rw [F.map_comp]
  rfl

namespace IsLinear

variable {A B : Site s} (hF : IsLinear F)

include hF

theorem map_add {f g h : A ⟶ B} (hfg : Hom.fn h = Hom.fn f + Hom.fn g) (x : F.obj A) :
    F.map h x = F.map f x + F.map g x := by
  rw [hF.map_eq 1 f g h (by rw [hfg, one_smul]), one_smul]
  rfl

theorem map_zero {h : A ⟶ B} (hh : Hom.fn h = 0) (x : F.obj A) : F.map h x = 0 := by
  have h1 := hF.map_add (f := h) (g := h) (h := h) (by rw [hh, add_zero]) x
  exact left_eq_add.1 h1

theorem map_smul {c : ℂ} {f h : A ⟶ B} (hf : Hom.fn h = c • Hom.fn f) (x : F.obj A) :
    F.map h x = c • F.map f x := by
  rw [hF.map_eq c f (Hom.mk (Hom.le f) 0 (zero_mem _)) h (by rw [hf]; exact (add_zero _).symm)]
  exact (congrArg (c • F.map f x + ·) (hF.map_zero rfl x)).trans (add_zero _)

theorem map_sum {ι : Type*} {t : Finset ι} {f : ι → (A ⟶ B)} {h : A ⟶ B}
    (hf : Hom.fn h = ∑ i ∈ t, Hom.fn (f i)) (x : F.obj A) : F.map h x = ∑ i ∈ t, F.map (f i) x := by
  classical
  induction t using Finset.induction_on generalizing h with
  | empty => exact hF.map_zero (by simpa using hf) x
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hmem : ∑ i ∈ t, Hom.fn (f i) ∈ piece B.chart (B.weight - A.weight) :=
      sum_mem fun i _ => Hom.mem (f i)
    rw [← ih (h := Hom.mk (Hom.le h) _ hmem) rfl]
    exact hF.map_add (by rw [hf, Finset.sum_insert hi]) x

end IsLinear

section Graded

variable {A : Site s} {n : ℕ} {w : Fin n → ℤ × ℤ} {x : ∀ i, F.obj (A.up (w i))}
  {q q' : ∀ v, Submodule ℂ (F.obj (A.up v))}

theorem mem_piece_sub {v w : ℤ × ℤ} (g : A.up v ⟶ A.up w) : Hom.fn g ∈ piece A.chart (w - v) := by
  have h := Hom.mem g
  rwa [add_sub_add_left_eq_sub] at h

/-- The component of a function as a map. -/
def component (A : Site s) (f : Functions A.chart) (v w : ℤ × ℤ) : A.up v ⟶ A.up w :=
  Hom.mk (subset_refl A.chart) (DirectSum.decompose (piece A.chart) f (w - v)) <| by
    rw [add_sub_add_left_eq_sub]
    exact SetLike.coe_mem _

@[simp]
theorem component_fn (f : Functions A.chart) (v w : ℤ × ℤ) :
    Hom.fn (component A f v w) = DirectSum.decompose (piece A.chart) f (w - v) := rfl

/-- The degrees over a chart, relative to that of `A`. -/
def degrees (A : Site s) : Degree (piece A.chart) ⥤ Site s where
  obj v := A.up v.val
  map f := Hom.mk (subset_refl A.chart) (Degree.elt f) <| by
    rw [add_sub_add_left_eq_sub]
    exact Degree.elt_mem f
  map_id _ := hom_ext rfl
  map_comp f g := hom_ext (congrArg (· * Degree.elt g) (scale_one (Degree.elt f)).symm)

/-- The sections of all degrees over a chart. -/
abbrev sections (F : Site s ⥤ ModuleCat.{0} ℂ) (A : Site s) :
    Degree (piece A.chart) ⥤ ModuleCat.{0} ℂ :=
  degrees A ⋙ F

theorem exists_eq_sum
    (hx : ∀ v (y : F.obj (A.up v)), ∃ f : ∀ i, A.up (w i) ⟶ A.up v, y = ∑ i, F.map (f i) (x i))
    (v : Degree (piece A.chart)) (y : (sections F A).obj v) :
    ∃ f : ∀ i, (⟨w i⟩ : Degree _) ⟶ v, y = ∑ i, (sections F A).map (f i) (x i) := by
  obtain ⟨f, rfl⟩ := hx v.val y
  let g (i) : (⟨w i⟩ : Degree (piece A.chart)) ⟶ v :=
    Degree.hom (Hom.fn (B := A.up v.val) (f i)) (mem_piece_sub (f i))
  have h (i) : f i = (degrees A).map (g i) := hom_ext rfl
  exact ⟨g, Finset.sum_congr rfl fun i _ => congrArg (fun k => F.map k (x i)) (h i)⟩

/-- The sections over a chart are a finitely generated graded module. -/
theorem isFinite_sections (hF : IsLinear F)
    (hx : ∀ v (y : F.obj (A.up v)), ∃ f : ∀ i, A.up (w i) ⟶ A.up v, y = ∑ i, F.map (f i) (x i)) :
    GradedModule.IsFinite (sections F A) where
  linear c f g h hfg x := congrArg (fun k : F.obj (A.up _) ⟶ F.obj (A.up _) => k x)
    (hF.map_eq c ((degrees A).map f) ((degrees A).map g) ((degrees A).map h) hfg)
  finite := ⟨n, fun i => ⟨w i⟩, x, exists_eq_sum hx⟩

/-- The coefficients of the combinations of the `x i` that lie in a graded submodule. -/
abbrev combinations (x : ∀ i, F.obj (A.up (w i))) (q : ∀ v, Submodule ℂ (F.obj (A.up v))) :
    Submodule (Functions A.chart) (Fin n → Functions A.chart) :=
  IsFinite.combinations (V := sections F A) (w := fun i => ⟨w i⟩) x fun v => q v.val

/-- Larger combinations belong to larger graded submodules. -/
theorem le_of_combinations_le (hF : IsLinear F)
    (hx : ∀ v (y : F.obj (A.up v)), ∃ f : ∀ i, A.up (w i) ⟶ A.up v, y = ∑ i, F.map (f i) (x i))
    (hq : ∀ {v w} (f : A.up v ⟶ A.up w) {z}, z ∈ q v → F.map f z ∈ q w)
    (h : combinations x q' ≤ combinations x q) (v : ℤ × ℤ) : q' v ≤ q v :=
  (isFinite_sections hF hx).le_of_combinations_le (exists_eq_sum hx)
    (fun f _ => hq ((degrees A).map f)) h ⟨v⟩

theorem combinations_mono (h : ∀ v, q' v ≤ q v) : combinations x q' ≤ combinations x q :=
  IsFinite.combinations_mono fun v => h v.val

/-- **Graded submodules are finitely generated**: for spaces `q v` of sections of a finitely
generated graded module finitely many elements of them generate all. -/
theorem exists_generators (hF : IsLinear F)
    (hx : ∀ v (y : F.obj (A.up v)), ∃ f : ∀ i, A.up (w i) ⟶ A.up v, y = ∑ i, F.map (f i) (x i))
    (q : ∀ v, Submodule ℂ (F.obj (A.up v))) :
    ∃ (m : ℕ) (u : Fin m → ℤ × ℤ) (y : ∀ j, F.obj (A.up (u j))), (∀ j, y j ∈ q (u j)) ∧
      ∀ v, ∀ z ∈ q v, ∃ f : ∀ j, A.up (u j) ⟶ A.up v, z = ∑ j, F.map (f j) (y j) := by
  obtain ⟨m, u, y, hy, h⟩ := (isFinite_sections hF hx).exists_generators fun v => q v.val
  refine ⟨m, fun j => (u j).val, y, hy, fun v z hz => ?_⟩
  obtain ⟨f, hf⟩ := h ⟨v⟩ z hz
  exact ⟨fun j => (degrees A).map (f j), hf⟩

end Graded

end Supplements.HilbertKTheory

end
