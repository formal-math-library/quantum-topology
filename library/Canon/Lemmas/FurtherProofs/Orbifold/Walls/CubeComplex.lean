/-
The exact complex of a cube of links which lie along walls of one four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageBoundary
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.RowSigns
import Canon.Lemmas.FurtherProofs.SingularCube.Complex

/-!
# The complex of a cube

The links of a cube lie along walls of one four-orbifold.  The numbers of solutions on the parts
between them are the maps of a complex.  Three successive changes in one ball have one more
equation, with a map `D` that comes from no wall.  If these maps are isomorphisms on homology, then
the complex is exact along the lines of the cube.

## Main definition

* `FurtherProofs.Orbifold.HasTripleStep`: the equation for three successive changes in one ball.

## Main result

* `FurtherProofs.Orbifold.eventually_exists_isExactOn`: **the complex of a cube**.
-/

open scoped Manifold ContDiff NNReal
open Manifold Filter Module
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism
open SingularCube (Times changes isCut_changes mem_tower_of_le tower embed corner line IsComplexOn
  IsExactOn ofMatrix IsHomologyIso)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

section TripleStep

variable {m : ℕ} {S : (Fin n → Fin (m + 1)) → FloerSlice} {K : ∀ v, Wall F (S v).datum r}

open Classical in
/-- **The equation of three changes** in one ball.  The products at the two links in between, with
signs, and the matrix `D` are a boundary. -/
def HasTripleStep (p : ∀ ⦃v u⦄, u < v → Passage (K v) (K u))
    (k : ∀ ⦃v w u⦄ (h : u < w) (h' : w < v), (p (h.trans h')).Neck (p h') (p h)) (L : Slab r)
    (P : ∀ ⦃v u⦄ (h : u < v), Family (p h).bundle (Times (changes v u))) (c : ℝ)
    ⦃v u : Fin n → Fin (m + 1)⦄ (D : (S v).Generator → (S u).Generator → ℤ) : Prop :=
  ∃ κ : (S v).Generator → (S u).Generator → ℤ, ∀ χ : ∀ w, u < w → w < v → ℝ≥0 → ℤˣ,
    (∀ w h₁ h₂, (k h₁ h₂).IsSign L (χ w h₁ h₂)) →
      ∀ (hP₁ : ∀ w (_ : u < w) (h₂ : w < v), (p h₂).IsComplete (P h₂) c)
        (hP₂ : ∀ w (h₁ : u < w) (_ : w < v), (p h₁).IsComplete (P h₁) c) x y,
        ∀ᶠ t in atTop, ∑ w : {w // u < w ∧ w < v}, (isCut_changes w.2.1 w.2.2).sign *
          ((χ w.1 w.2.1 w.2.2 t : ℤ) * ∑ s, (p w.2.2).number (hP₁ _ w.2.1 w.2.2) x s *
            (p w.2.1).number (hP₂ _ w.2.1 w.2.2) s y) =
        boundarySign (Times (changes v u)) * (∑ s, (S v).differential x s * κ s y +
          (-1) ^ (finrank ℝ (Times (changes v u)) + 1) * ∑ s, κ x s * (S u).differential s y) +
            D x y

end TripleStep

variable {S : (Fin n → Fin 6) → FloerSlice} {K : ∀ v, Wall F (S v).datum r}
  {p : ∀ ⦃v u⦄, u < v → Passage (K v) (K u)}
  {k : ∀ ⦃v w u⦄ (h : u < w) (h' : w < v), (p (h.trans h')).Neck (p h') (p h)} {L : Slab r}
  {P : ∀ ⦃v u⦄ (h : u < v), Family (p h).bundle (Times (changes v u))}

private theorem eq_of_changes_eq {v w w' : Fin n → Fin 6} (h : w ≤ v) (h' : w' ≤ v)
    (heq : changes v w = changes v w') : w = w' := by
  have key {w w' : Fin n → Fin 6} (h : w ≤ v) (heq : changes v w = changes v w') : w ≤ w' :=
    fun i => by
      by_contra! hi
      have h1 : (w' i : ℕ) < w i := hi
      have h2 : (w i : ℕ) ≤ v i := h i
      have h3 : (i, (⟨w' i, by omega⟩ : Fin 5)) ∈ changes v w := by
        rw [heq, SingularCube.mem_changes]
        exact ⟨le_rfl, h1.trans_le h2⟩
      exact (SingularCube.mem_changes.1 h3).1.not_gt h1
  exact le_antisymm (key h heq) (key h' heq.symm)

open Classical in
/-- **The complex of a cube.**  Between links with at most two changes in one ball and at most one
in each of the others, complete families have their faces at the links in between.  For three
changes in one ball there is one more equation, and its matrix `D` is an isomorphism on homology.
Then the numbers of solutions are, up to signs `s`, the maps of a complex which is exact along the
lines of the cube.  The signs `χ` of the necks determine `s` up to signs of the vertices. -/
theorem eventually_exists_isExactOn [Nonempty (S 0).Generator]
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) {c : ℝ} (hc : 0 < c) (hL : 5 ≤ L.lower)
    (hcL : c ≤ L.lower) (hr : L.upper + 2 ≤ r)
    {χ : ∀ ⦃v w u : Fin n → Fin 6⦄, u < w → w < v → ℝ≥0 → ℤˣ}
    (hχ : ∀ ⦃v w u⦄ (h : u < w) (h' : w < v), (k h h').IsSign L (χ h h'))
    (hP : ∀ i : Fin n, ∀ v ∈ tower 5 i, ∀ u ∈ tower 5 i, ∀ h : u < v, (v i : ℕ) ≤ u i + 2 →
      (p h).IsComplete (P h) c ∧ HasFaces p k L P h)
    (hT : ∀ i : Fin n, ∀ v ∈ tower 5 i, ∀ u ∈ tower 5 i, u < v → (v i : ℕ) = u i + 3 →
      (∀ j ≠ i, v j = u j) → ∃ D : (S v).Generator → (S u).Generator → ℤ,
        HasTripleStep p k L P c D ∧ IsHomologyIso (S v).boundary (S u).boundary (ofMatrix D)) :
    ∀ᶠ t in atTop, ∃ (f : ∀ v u : Fin n → Fin 3, (S (embed v)).Chain →+ (S (embed u)).Chain)
      (s : (Fin n → Fin 3) → (Fin n → Fin 3) → ℤˣ),
      (∀ v, f v v = (-1 : ℤ) ^ (∑ i, (v i : ℕ)) • (S (embed v)).boundary) ∧
      (∀ v u, ¬u ≤ v → f v u = 0) ∧
      (∀ v u, u < v → ∀ (h : embed u < embed v) (h₀ : (p h).IsComplete (P h) c),
        f v u = (s v u : ℤ) • ofMatrix ((p h).number h₀)) ∧
      (∀ ⦃v w u⦄ (h : embed u < embed w) (h' : embed w < embed v),
        Nonempty (S (embed v)).Generator → Nonempty (S (embed w)).Generator →
          Nonempty (S (embed u)).Generator → (s v w * s w u * s v u : ℤ) =
            (-1) ^ (∑ i, (u i : ℕ)) * InstantonKnot.productSign Unit ℝ * χ h h' t *
              (isCut_changes h h').sign) ∧
      (∀ i : Fin n, IsComplexOn f (corner n i ∪ corner n (i + 1))) ∧
      ∀ i : Fin n, ∀ v ∈ corner n i, IsExactOn f (line i v) := by
  let D (v u : Fin n → Fin 6) : (S v).Generator → (S u).Generator → ℤ :=
    if h : ∃ D, HasTripleStep p k L P c D ∧ IsHomologyIso (S v).boundary (S u).boundary (ofMatrix D)
      then h.choose else 0
  replace hT (i : Fin n) (v) (hv : v ∈ tower 5 i) (u) (hu : u ∈ tower 5 i) (h : u < v)
      (hi : (v i : ℕ) = u i + 3) (hj : ∀ j ≠ i, v j = u j) : HasTripleStep p k L P c (D v u) ∧
        IsHomologyIso (S v).boundary (S u).boundary (ofMatrix (D v u)) := by
    have h1 := hT i v hv u hu h hi hj
    rw [show D v u = h1.choose from dif_pos h1]
    exact h1.choose_spec
  let κ (v u : Fin n → Fin 6) (x : (S v).Generator) (y : (S u).Generator) : ℤ :=
    if ∀ j, (v j : ℕ) ≤ u j + 2 then
      if h : ∃ h : u < v, (p h).IsComplete (P h) c then (p h.choose).number h.choose_spec x y else 0
    else if h : HasTripleStep p k L P c (D v u) then h.choose x y else 0
  have hκ {v u : Fin n → Fin 6} (h : u < v) (h₀ : (p h).IsComplete (P h) c)
      (hj : ∀ j, (v j : ℕ) ≤ u j + 2) : κ v u = (p h).number h₀ := by
    funext x y
    exact (if_pos hj).trans (dif_pos ⟨h, h₀⟩)
  have hle {i : Fin n} {v u : Fin n → Fin 6} (hv : v ∈ tower 5 i) (hi : (v i : ℕ) ≤ u i + 2)
      (j : Fin n) : (v j : ℕ) ≤ u j + 2 := by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hv
    rcases lt_trichotomy j i with hji | rfl | hji
    · exact (h1 j hji).trans (by omega)
    · exact hi
    · exact (h2 j hji).le.trans (Nat.le_add_left _ _)
  have hb : (InstantonKnot.productSign Unit ℝ : ℤ) * InstantonKnot.productSign Unit ℝ = 1 :=
    InstantonKnot.productSign_mul_self
  -- the equations for one length of all necks
  have h1 : ∀ᶠ t in atTop, ∀ i : Fin n, ∀ v u : Fin n → Fin 6, v ∈ tower 5 i → u ∈ tower 5 i →
      u < v → ((v i : ℕ) ≤ u i + 2 ∨ (v i : ℕ) = u i + 3 ∧ ∀ j ≠ i, v j = u j) → ∀ x y,
        ∑ w : {w // u < w ∧ w < v}, (isCut_changes w.2.1 w.2.2).sign *
            ((χ w.2.1 w.2.2 t : ℤ) * ∑ s, κ v w.1 x s * κ w.1 u s y) =
          boundarySign (Times (changes v u)) * (∑ s, (S v).differential x s * κ v u s y +
            (-1) ^ (finrank ℝ (Times (changes v u)) + 1) *
              ∑ s, κ v u x s * (S u).differential s y) +
                if (v i : ℕ) = u i + 3 then D v u x y else 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun v => eventually_all.2 fun u =>
      eventually_all.2 fun hv => eventually_all.2 fun hu => eventually_all.2 fun h =>
      eventually_all.2 fun hi => eventually_all.2 fun x => eventually_all.2 fun y => ?_
    rcases hi with hi | ⟨hi, hj⟩
    · obtain ⟨h₀, g, hg, hk, ℱ, hℱ, hΛ⟩ := hP i v hv u hu h hi
      have hw (w : {w // u < w ∧ w < v}) : w.1 ∈ tower 5 i :=
        mem_tower_of_le hv hu w.2.1.le w.2.2.le
      have hi₁ (w : {w // u < w ∧ w < v}) : (v i : ℕ) ≤ w.1 i + 2 :=
        hi.trans (Nat.add_le_add_right (w.2.1.le i) 2)
      have hi₂ (w : {w // u < w ∧ w < v}) : (w.1 i : ℕ) ≤ u i + 2 := le_trans (w.2.2.le i) hi
      have hw₁ (w : {w // u < w ∧ w < v}) := (hP i v hv w.1 (hw w) w.2.2 (hi₁ w)).1
      have hw₂ (w : {w // u < w ∧ w < v}) := (hP i w.1 (hw w) u hu w.2.1 (hi₂ w)).1
      have h3 := Passage.eventually_sum_mul_eq hM h₀ (β := {w // u < w ∧ w < v})
        (fun w => hχ w.2.1 w.2.2) hw₁ hw₂ hc (by linarith [L.nonneg, L.lt])
        hcL (by linarith [L.nonneg, L.lt]) (g := fun w => g w.1) (fun w => hg w.1)
        (fun w => hk w.1 w.2.1 w.2.2) (γ := Empty) (Λ₁ := fun _ => ℝ) (P₁ := fun b => b.elim)
        (fun b => b.elim) (U₁ := fun b => b.elim) (fun b => b.elim) (fun b => b.elim)
        (e₁ := fun b => b.elim) (g₁ := fun b => b.elim) (fun b => b.elim) (fun b => b.elim) ?_ hℱ
        (hΛ.trans (sup_le_sup_right le_sup_left _)) x y
      · filter_upwards [h3] with t ht
        simp only [Finset.univ_eq_empty (α := Empty), Finset.sum_empty, add_zero] at ht
        rw [hκ h h₀ (hle hv hi), if_neg (by omega), add_zero, ← ht]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hκ w.2.2 (hw₁ w) (hle hv (hi₁ w)), hκ w.2.1 (hw₂ w) (hle (hw w) (hi₂ w)),
          SingularCube.IsCut.sign, mul_assoc]
      · rintro (w | b) (w' | b') hne
        · exact (isCut_changes w.2.1 w.2.2).not_sameRay (isCut_changes w'.2.1 w'.2.2)
            fun heq => hne (congrArg _ (Subtype.ext (eq_of_changes_eq w.2.2.le w'.2.2.le heq)))
        exacts [b'.elim, b.elim, b.elim]
    · have h3 := (hT i v hv u hu h hi hj).1
      have hw (w : Fin n → Fin 6) (h₁ : u < w) (h₂ : w < v) : w ∈ tower 5 i ∧
          (v i : ℕ) ≤ w i + 2 ∧ (w i : ℕ) ≤ u i + 2 := by
        have h4 (j) (hji : j ≠ i) : w j = u j :=
          le_antisymm ((h₂.le j).trans_eq (hj j hji)) (h₁.le j)
        obtain ⟨-, j, h5⟩ := Pi.lt_def.1 h₁
        obtain ⟨-, j', h6⟩ := Pi.lt_def.1 h₂
        obtain rfl : j = i := by_contra fun h7 => h5.ne' (h4 j h7)
        obtain rfl : j' = j := by_contra fun h7 => h6.ne ((h4 j' h7).trans (hj j' h7).symm)
        have h5 : (u j' : ℕ) < w j' := h5
        have h6 : (w j' : ℕ) < v j' := h6
        exact ⟨mem_tower_of_le hv hu h₁.le h₂.le, by omega, by omega⟩
      have hw₁ (w) (h₁ : u < w) (h₂ : w < v) : (p h₂).IsComplete (P h₂) c :=
        (hP i v hv w (hw w h₁ h₂).1 h₂ (hw w h₁ h₂).2.1).1
      have hw₂ (w) (h₁ : u < w) (h₂ : w < v) : (p h₁).IsComplete (P h₁) c :=
        (hP i w (hw w h₁ h₂).1 u hu h₁ (hw w h₁ h₂).2.2).1
      have h4 : κ v u = h3.choose := by
        funext x y
        exact (if_neg fun h4 => absurd (h4 i) (by omega)).trans (dif_pos h3)
      filter_upwards [h3.choose_spec (fun w h₁ h₂ => χ h₁ h₂) (fun w h₁ h₂ => hχ h₁ h₂)
        hw₁ hw₂ x y] with t ht
      rw [h4, if_pos hi, ← ht]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h5 := hw w.1 w.2.1 w.2.2
      rw [hκ w.2.2 (hw₁ _ w.2.1 w.2.2) (hle hv h5.2.1),
        hκ w.2.1 (hw₂ _ w.2.1 w.2.2) (hle h5.1 h5.2.2)]
  have h2 : ∀ᶠ t in atTop, ∀ (v w w' u : Fin n → Fin 6) (_ : Nonempty (S v).Generator)
      (_ : Nonempty (S w).Generator) (_ : Nonempty (S w').Generator) (_ : Nonempty (S u).Generator)
      (h₁ : u < w') (h₂ : w' < w) (h₃ : w < v), χ (h₁.trans h₂) h₃ t * χ h₁ h₂ t =
        χ h₁ (h₂.trans h₃) t * χ h₂ h₃ t :=
    eventually_all.2 fun v => eventually_all.2 fun w => eventually_all.2 fun w' =>
      eventually_all.2 fun u => eventually_all.2 fun _ => eventually_all.2 fun _ =>
      eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_all.2 fun h₁ =>
      eventually_all.2 fun h₂ => eventually_all.2 fun h₃ =>
        (hχ (h₁.trans h₂) h₃).eventually_mul_eq hL hr (hχ h₁ h₂) (hχ h₁ (h₂.trans h₃)) (hχ h₂ h₃)
  filter_upwards [h1, h2] with t h1 h2
  obtain ⟨f, s, hf1, hf2, hf3, hs, hf4, hf5⟩ := SingularCube.exists_isExactOn
    (G := fun v => (S v).Generator) (d := fun v => (S v).differential) (fun v x y => by
      rw [← Matrix.mul_apply, (S v).differential_mul_self, Matrix.zero_apply]) κ
    (θ := fun v w u => if h : u < w ∧ w < v then χ h.1 h.2 t else 1)
    (fun v w w' u hv hw hw' hu h₁ h₂ h₃ => by
      rw [dif_pos ⟨h₁.trans h₂, h₃⟩, dif_pos ⟨h₁, h₂⟩, dif_pos ⟨h₁, h₂.trans h₃⟩, dif_pos ⟨h₂, h₃⟩]
      exact h2 v w w' u hv hw hw' hu h₁ h₂ h₃)
    ⟨InstantonKnot.productSign Unit ℝ, InstantonKnot.productSign Unit ℝ, hb, hb⟩ D
    (fun i v hv u hu h hi x y => by
      refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (h1 i v u hv hu h hi x y)
      rw [dif_pos w.2])
    fun i v hv u hu h hj => (hT i v hv u hu (Pi.lt_def.2 ⟨fun j => by
      rcases eq_or_ne j i with rfl | hji
      · exact Fin.le_def.2 (by omega)
      · exact (hj j hji).ge, i, Fin.lt_def.2 (by omega)⟩) h hj).2
  refine ⟨f, s, hf1, hf2, fun v u hvu h h₀ => ?_, fun v w u h h' hv hw hu => ?_, hf4, hf5⟩
  · rw [← hκ h h₀ fun j => (Nat.le_of_lt_succ (v j).2).trans (Nat.le_add_left _ _)]
    exact hf3 v u hvu
  · rw [hs h h' hv hw hu, dif_pos ⟨h, h'⟩]

end FurtherProofs.Orbifold
