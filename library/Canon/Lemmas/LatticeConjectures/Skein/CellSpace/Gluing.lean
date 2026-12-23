import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Spaces glued from simplices along changes of flags

Flags with changes `c i`, one for each entry `i`, give a space with one simplex for each flag, in
which two flags that differ by `c i` share the facet opposite to `i`. Two points of simplices
are one point exactly when they have the same coordinates and their flags are joined by changes
of entries whose coordinates vanish. For finitely many flags the space is compact Hausdorff: a
product of coordinates on each class of flags separates its points.

## Main definitions

* `LatticeConjectures.SimplexGluing.Space`: the glued space.
* `LatticeConjectures.SimplexGluing.changeSetoid`: flags joined by changes of given entries.
* `LatticeConjectures.SimplexGluing.coordinate`: the barycentric coordinates.
* `LatticeConjectures.SimplexGluing.cellCoordinate`: the coordinates that separate points.

## Main results

* `LatticeConjectures.SimplexGluing.mk_eq_iff`: equality of points.
-/

namespace LatticeConjectures.SimplexGluing

open Function

variable {ι : Type*} [Fintype ι] {Φ : Type*} (ch : ι → Φ → Φ)

/-- The space glued from one simplex for each flag: the simplices of two flags that differ by the
change `c i` share the facet opposite to the vertex `i`. -/
abbrev Space : Type _ :=
  Quot fun a b : Σ _ : Φ, stdSimplex ℝ ι => ∃ i, b.1 = ch i a.1 ∧ a.2 = b.2 ∧ (a.2 : ι → ℝ) i = 0

/-- The point with given coordinates in the simplex of a flag. -/
def mk (f : Φ) (t : stdSimplex ℝ ι) : Space ch :=
  Quot.mk _ ⟨f, t⟩

/-- Flags joined by changes of the entries in a set. -/
def changeSetoid (S : Set ι) : Setoid Φ :=
  Relation.EqvGen.setoid fun f g => ∃ i ∈ S, g = ch i f

omit [Fintype ι] in
/-- A change of an entry of the set stays in the class. -/
theorem changeSetoid_change {S : Set ι} {i : ι} (hi : i ∈ S) (f : Φ) :
    changeSetoid ch S f (ch i f) :=
  Relation.EqvGen.rel _ _ ⟨i, hi, rfl⟩

omit [Fintype ι] in
/-- Induction along changes: a property that the changes keep is constant on a class. -/
theorem changeSetoid_induction {S : Set ι} {α : Type*} (φ : Φ → α)
    (h : ∀ i ∈ S, ∀ f, φ (ch i f) = φ f) {f g : Φ} (hfg : changeSetoid ch S f g) :
    φ f = φ g := by
  induction hfg with
  | rel a b hab =>
    obtain ⟨i, hi, rfl⟩ := hab
    exact (h i hi a).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype ι] in
/-- Larger sets of entries give larger classes. -/
theorem changeSetoid_mono {S S' : Set ι} (h : S ⊆ S') :
    changeSetoid ch S ≤ changeSetoid ch S' := fun _ _ hfg => by
  induction hfg with
  | rel a b hab =>
    obtain ⟨i, hi, rfl⟩ := hab
    exact changeSetoid_change ch (h hi) a
  | refl a => exact (changeSetoid ch S').refl' a
  | symm _ _ _ ih => exact (changeSetoid ch S').symm' ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (changeSetoid ch S').trans' ih₁ ih₂

/-- Two points are equal exactly when their coordinates agree and their flags are joined by
changes of entries with coordinate zero. -/
theorem mk_eq_iff (f g : Φ) (t u : stdSimplex ℝ ι) :
    mk ch f t = mk ch g u ↔
      t = u ∧ changeSetoid ch {i | (t : ι → ℝ) i = 0} f g := by
  constructor
  · intro h
    have key := Quot.eqvGen_exact h
    suffices ∀ a b : Σ _ : Φ, stdSimplex ℝ ι,
        Relation.EqvGen (fun a b : Σ _ : Φ, stdSimplex ℝ ι =>
          ∃ i, b.1 = ch i a.1 ∧ a.2 = b.2 ∧ (a.2 : ι → ℝ) i = 0) a b →
        a.2 = b.2 ∧ changeSetoid ch {i | (a.2 : ι → ℝ) i = 0} a.1 b.1 from
      this ⟨f, t⟩ ⟨g, u⟩ key
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨i, hb, hab, hi⟩ := hab
      exact ⟨hab, hb ▸ changeSetoid_change ch hi a.1⟩
    | refl a => exact ⟨rfl, (changeSetoid ch _).refl' _⟩
    | symm a b _ ih => exact ⟨ih.1.symm, ih.1 ▸ (changeSetoid ch _).symm' ih.2⟩
    | trans a b c _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, (changeSetoid ch _).trans' ih₁.2 (ih₁.1 ▸ ih₂.2)⟩
  · rintro ⟨rfl, hfg⟩
    refine changeSetoid_induction ch (fun a => mk ch a t) (fun i hi a => ?_) hfg
    exact (Quot.sound ⟨i, rfl, rfl, hi⟩).symm

/-- The class of a flag under the changes of the other entries is read off a point at which the
coordinate of the entry `i` is not zero. -/
theorem class_eq_of_mk_eq {i : ι} {f g : Φ} {t u : stdSimplex ℝ ι} (h : mk ch f t = mk ch g u)
    (hi : (t : ι → ℝ) i ≠ 0) :
    Quotient.mk (changeSetoid ch {j | j ≠ i}) f = Quotient.mk (changeSetoid ch {j | j ≠ i}) g :=
  Quotient.sound (changeSetoid_mono ch
    (fun j (hj : (t : ι → ℝ) j = 0) (e : j = i) => hi (e ▸ hj)) ((mk_eq_iff ch f g t u).1 h).2)

/-- Every point lies in the simplex of a flag. -/
theorem exists_mk_eq (y : Space ch) :
    ∃ f t, mk ch f t = y := by
  obtain ⟨⟨f, t⟩, rfl⟩ := Quot.exists_rep y
  exact ⟨f, t, rfl⟩

/-- The map of a simplex into the space is continuous. -/
theorem continuous_mk (f : Φ) : Continuous (mk ch f) :=
  continuous_quot_mk.comp continuous_sigmaMk

/-- The glued space is compact. -/
instance compactSpace_space [Finite Φ] : CompactSpace (Space ch) :=
  Quot.compactSpace

/-- A barycentric coordinate of a simplex is continuous. -/
theorem continuous_simplexCoord (i : ι) :
    Continuous fun t : stdSimplex ℝ ι => (t : ι → ℝ) i :=
  (continuous_apply i).comp continuous_subtype_val

/-- A barycentric coordinate on the glued space. -/
def coordinate {c : ι → Φ → Φ} (i : ι) : Space c → ℝ :=
  Quot.lift (fun a => (a.2 : ι → ℝ) i) fun _ _ ⟨_, _, h, _⟩ => by simp only [h]

/-- The coordinate at a point of a simplex. -/
theorem coordinate_mk {c : ι → Φ → Φ} (i : ι) (f : Φ) (t : stdSimplex ℝ ι) :
    coordinate i (mk c f t) = t.1 i :=
  rfl

/-- The coordinates are continuous. -/
theorem continuous_coordinate {c : ι → Φ → Φ} (i : ι) : Continuous (coordinate (c := c) i) :=
  continuous_quot_lift _ (continuous_sigma fun _ => continuous_simplexCoord i)

open Classical in
/-- The coordinate of the class `c` of flags joined by changes of entries outside `K`: on a
simplex of the class the product of the barycentric coordinates in `K`, and zero on the
others. -/
noncomputable def cellCoordinate (K : Finset ι)
    (c : Quotient (changeSetoid ch {i | i ∉ K})) : (Space ch) → ℝ :=
  Quot.lift (fun a => if Quotient.mk (changeSetoid ch {i | i ∉ K}) a.1 = c then
      ∏ i ∈ K, (a.2 : ι → ℝ) i else 0) (by
    rintro ⟨f, t⟩ ⟨g, u⟩ ⟨i, rfl, rfl, hi⟩
    dsimp only
    by_cases hiK : i ∈ K
    · have h0 : ∏ j ∈ K, (t : ι → ℝ) j = 0 := Finset.prod_eq_zero hiK hi
      simp only [h0, ite_self]
    · rw [Quotient.sound (changeSetoid_change ch (S := {i | i ∉ K}) hiK f)])

open Classical in
/-- The coordinate at a point of a simplex. -/
theorem cellCoordinate_mk (K : Finset ι)
    (c : Quotient (changeSetoid ch {i | i ∉ K})) (f : Φ) (t : stdSimplex ℝ ι) :
    cellCoordinate ch K c (mk ch f t) =
      if Quotient.mk (changeSetoid ch {i | i ∉ K}) f = c then ∏ i ∈ K, (t : ι → ℝ) i else 0 :=
  rfl

/-- The coordinates are continuous. -/
theorem continuous_cellCoordinate (K : Finset ι)
    (c : Quotient (changeSetoid ch {i | i ∉ K})) : Continuous (cellCoordinate ch K c) := by
  refine continuous_quot_lift _ (continuous_sigma fun f => ?_)
  dsimp only
  split_ifs
  · exact continuous_finsetProd _ fun i _ => continuous_simplexCoord i
  · exact continuous_const

/-- The coordinates separate the points. -/
theorem eq_of_cellCoordinate_eq {x y : (Space ch)}
    (h : ∀ K c, cellCoordinate ch K c x = cellCoordinate ch K c y) : x = y := by
  classical
  obtain ⟨f, t, rfl⟩ := exists_mk_eq ch x
  obtain ⟨g, u, rfl⟩ := exists_mk_eq ch y
  simp only [cellCoordinate_mk] at h
  have htu : t = u := Subtype.ext <| funext fun i => by
    have h₁ := h {i} (Quotient.mk _ f)
    have h₂ := h {i} (Quotient.mk _ g)
    simp only [Finset.prod_singleton, if_true] at h₁ h₂
    split_ifs at h₁ h₂ with e e'
    all_goals first | exact h₁ | exact h₂ | exact h₁.trans h₂
  subst htu
  refine (mk_eq_iff ch f g t t).2 ⟨rfl, ?_⟩
  set K : Finset ι := Finset.univ.filter fun i => (t : ι → ℝ) i ≠ 0 with hK
  have hpos : ∏ i ∈ K, (t : ι → ℝ) i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2
  have h₁ := h K (Quotient.mk _ f)
  rw [if_pos rfl] at h₁
  have he : Quotient.mk (changeSetoid ch {i | i ∉ K}) g = Quotient.mk _ f := by
    by_contra hne
    rw [if_neg hne] at h₁
    exact hpos h₁
  have hS : {i | i ∉ K} = {i | (t : ι → ℝ) i = 0} := by
    ext i
    simp [hK]
  exact hS ▸ (changeSetoid ch _).symm' (Quotient.exact he)

/-- The glued space is Hausdorff. -/
instance t2Space_space : T2Space (Space ch) :=
  T2Space.of_injective_continuous
    (f := fun y (Kc : Σ K : Finset ι, Quotient (changeSetoid ch {i | i ∉ K})) =>
      cellCoordinate ch Kc.1 Kc.2 y)
    (fun _ _ h => eq_of_cellCoordinate_eq ch fun K c => congrFun h ⟨K, c⟩)
    (continuous_pi fun Kc => continuous_cellCoordinate ch Kc.1 Kc.2)

end LatticeConjectures.SimplexGluing
