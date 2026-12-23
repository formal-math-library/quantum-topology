/-
The matrix of a visit is unitary and trivial for the vacuum string.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.LocalIdentities
import Canon.Lemmas.FusionTheory.WalkerWang.StepUnitary

/-!
# The matrix of a visit is unitary

A visit is a walk of the end from the entry dart to the exit dart. Every step has orthonormal
columns at the pairs of a state and a junction that fit at its start, and takes them to pairs that
fit at its end. So the matrix of the visit has orthonormal columns there. For the vacuum string
one junction fits at each position and each step has the entry one between them, so the visit
changes nothing.

## Main results

* `FusionTheory.isUnitaryAtVisits`, `FusionTheory.isTrivialForVacuum`.
-/

namespace FusionTheory

open CombinatorialMapB Matrix SplittingVertex

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D]
  {T : FusionTheory M}

namespace Braiding

variable (B : T.Braiding)

omit [Fintype D] [DecidableEq D] in
/-- The topological spin of the vacuum is one. -/
theorem topologicalSpin_one : T.topologicalSpin B T.one = 1 := by
  have hR : B.R T.one T.one T.one (T.unitL T.one) (T.unitL T.one) = 1 := by
    simpa only [unitR_one] using B.R_vacuum_right T.one
  have hF : T.F T.one T.one T.one T.one ⟨T.one, T.unitL T.one, T.unitL T.one⟩
      ⟨T.one, T.unitL T.one, T.unitL T.one⟩ = 1 := by
    simpa only [unitR_one] using T.triangle T.one T.one T.one (T.unitL T.one)
  have h := B.topologicalSpin_mul_R (T.unitL T.one) (T.unitL T.one)
  rw [hR, mul_one, unitR_one, hF, mul_one] at h
  have hn := B.norm_topologicalSpin T.one
  rw [h, Complex.norm_real, Real.norm_of_nonneg (T.qdim_pos T.one).le] at hn
  rw [h, hn, Complex.ofReal_one]

omit [Fintype D] [DecidableEq D] in
/-- The exchange of the vacuum with a label on its right is trivial. -/
theorem R_vacuum_left (x : M) : B.R T.one x x (T.unitR x) (T.unitL x) = 1 := by
  obtain ⟨B', hR, -⟩ := B.exists_reversed
  have h := B'.R_vacuum_right x
  rw [hR, Matrix.conjTranspose_apply] at h
  rw [← star_star (B.R T.one x x (T.unitR x) (T.unitL x)), h, star_one]

end Braiding

variable {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}
  {B : T.Braiding}

variable (T Γ b) in
/-- The junction of the vacuum string at a position in a state. -/
def vacJunction (P : D × Bool) (y : Σ a b c, T.V a b c) : Σ a b c, T.V a b c :=
  if decide (b.1 (Γ.edge P.1) = P.1) = P.2 then T.unitJunction (stateLabel Γ b.1 y P.1)
  else ⟨stateLabel Γ b.1 y P.1, T.one, stateLabel Γ b.1 y P.1, T.unitL _⟩

/-- The junction of the vacuum string where the string label is the first. -/
theorem vacJunction_of_eq {P : D × Bool} {y : Σ a b c, T.V a b c} {x : M}
    (hs : decide (b.1 (Γ.edge P.1) = P.1) = P.2) (hx : stateLabel Γ b.1 y P.1 = x) :
    vacJunction T Γ b P y = T.unitJunction x := by
  subst hx
  exact if_pos hs

/-- The junction of the vacuum string where the string label is the second. -/
theorem vacJunction_of_ne {P : D × Bool} {y : Σ a b c, T.V a b c} {x : M}
    (hs : decide (b.1 (Γ.edge P.1) = P.1) ≠ P.2) (hx : stateLabel Γ b.1 y P.1 = x) :
    vacJunction T Γ b P y = ⟨x, T.one, x, T.unitL x⟩ := by
  subst hx
  exact if_neg hs

/-- The junction of the vacuum string fits. -/
theorem fits_vacJunction (P : D × Bool) (y : Σ a b c, T.V a b c) :
    T.Fits Γ b T.one P (y, vacJunction T Γ b P y) := by
  obtain ⟨d, side⟩ := P
  by_cases hs : decide (b.1 (Γ.edge d) = d) = side
  · rw [vacJunction_of_eq (P := (d, side)) hs rfl]
    subst hs
    by_cases ho : b.1 (Γ.edge d) = d <;>
      simp [Fits, stringLabel, innerLabel, unitJunction, ho]
  · rw [vacJunction_of_ne (P := (d, side)) hs rfl]
    by_cases ho : b.1 (Γ.edge d) = d <;> cases side <;>
      simp_all [Fits, stringLabel, innerLabel]

/-- A junction of the vacuum string that fits is the unit. -/
theorem eq_vacJunction_of_fits {P : D × Bool} {y j : Σ a b c, T.V a b c}
    (h : T.Fits Γ b T.one P (y, j)) : j = vacJunction T Γ b P y := by
  obtain ⟨d, side⟩ := P
  obtain ⟨j₁, j₂, j₃, ψ⟩ := j
  obtain ⟨hs, hi⟩ := h
  by_cases ho : b.1 (Γ.edge d) = d <;> cases side <;>
    simp [stringLabel, innerLabel, ho] at hs hi
  all_goals
    subst hs
    first
      | (obtain rfl := T.vacuum_left _ _ ψ
         rw [vacJunction_of_eq (x := j₂) (by simp [ho]) hi.symm, T.unitR_unique _ ψ]; rfl)
      | (obtain rfl := T.vacuum_right _ _ ψ
         rw [vacJunction_of_ne (x := j₁) (by simp [ho]) hi.symm, T.unitL_unique _ ψ])

omit [Fintype D] [DecidableEq D] in
/-- A column of norm one with an entry one has no other entry. -/
theorem column_eq_ite {X : Type*} [Fintype X] [DecidableEq X] {N : Matrix X X ℂ} {x y₀ : X}
    (h : (Nᴴ * N) x x = 1) (h0 : N y₀ x = 1) (y : X) : N y x = if y = y₀ then 1 else 0 := by
  split_ifs with hy
  · rw [hy, h0]
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀),
    Matrix.conjTranspose_apply, h0, star_one, one_mul, add_eq_left] at h
  have h' := congrArg Complex.re h
  simp only [Matrix.conjTranspose_apply, Complex.star_def, mul_comm (starRingEnd ℂ _),
    Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.zero_re] at h'
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    Complex.normSq_nonneg _).mp h' y (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩))

variable (hΓ : Γ.IsTrivalent)
include hΓ

/-- The slide of the vacuum string at a fusion vertex has the entry one between the units. -/
theorem slideMatrix_vacuum_out {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r) (d : D)
    (hd : Γ.vert d = Γ.vert r) (y : Σ a b c, T.V a b c) :
    T.slideMatrix Γ b T.one d (y, vacJunction T Γ b (Γ.rot d, false) y)
      (y, vacJunction T Γ b (d, true) y) = 1 := by
  obtain ⟨r1, r2⟩ := FusionVertex.not_isRoot_legs hΓ hr
  have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  have h3 := hΓ.rot_rot_rot r
  obtain ⟨a, c, u, φ⟩ := y
  have hsqrt : ∀ x z : M, Real.sqrt (T.qdim x * T.qdim z / (T.qdim x * T.qdim z)) = 1 := fun x z =>
    by rw [div_self (mul_pos (T.qdim_pos x) (T.qdim_pos z)).ne', Real.sqrt_one]
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl
  · have h := (FusionVertex.slideMatrix_root (T := T) hr ho (s := T.one) (u := u) (a := a) (c := c)
      ⟨a, T.unitR a, φ⟩ ⟨u, T.unitR u, φ⟩)
    rw [vacJunction_of_eq (x := a) (by simp [o1]) (by simp [stateLabel, r1, r2, o1]),
      vacJunction_of_eq (x := u) (by simp [ho]) (by simp [stateLabel, hr])]
    simpa [unitJunction, FusionVertex.place, hsqrt, T.F_vacuum_left] using h
  · have h := (FusionVertex.slideMatrix_fst (T := T) hΓ hr ho (s := T.one) (u := u) (a := a)
      (c := c) ⟨c, T.unitR c, φ⟩ ⟨a, T.unitL a, φ⟩)
    rw [vacJunction_of_eq (x := c) (by simp [o2]) (by simp [stateLabel, r2, h3, hr, o2]),
      vacJunction_of_ne (x := a) (by simp [o1]) (by simp [stateLabel, r1, r2, o1])]
    simpa [unitJunction, FusionVertex.place, hsqrt, T.F_vacuum_middle] using h
  · have h := (FusionVertex.slideMatrix_snd (T := T) hΓ hr ho (s := T.one) (u := u) (a := a)
      (c := c) ⟨u, T.unitL u, φ⟩ ⟨c, T.unitL c, φ⟩)
    rw [vacJunction_of_ne (x := u) (by simp [h3, ho]) (by simp [stateLabel, h3, hr]),
      vacJunction_of_ne (x := c) (by simp [o2]) (by simp [stateLabel, r2, h3, hr, o2])]
    simpa [FusionVertex.place, hsqrt, T.F_vacuum_right] using h

omit hΓ in
/-- The slide of the vacuum string from a root that comes in has the entry one between the
units. -/
theorem slideMatrix_vacuum_root {d : D} (hr : Γ.IsRoot b.1 d) (ho : ¬ b.1 (Γ.edge d) = d)
    (r1 : ¬ Γ.IsRoot b.1 (Γ.rot d)) (r2 : ¬ Γ.IsRoot b.1 (Γ.rot (Γ.rot d)))
    (y : Σ a b c, T.V a b c) :
    T.slideMatrix Γ b T.one d (y, vacJunction T Γ b (Γ.rot d, false) y)
      (y, vacJunction T Γ b (d, true) y) = 1 := by
  have o1 : b.1 (Γ.edge (Γ.rot d)) = Γ.rot d := not_not.1 fun h => ho (hr.1.2 h)
  obtain ⟨a, c, u, φ⟩ := y
  have h := apply_of_eq_sum_single (ι := M × M × M) (N := T.slideMatrix Γ b T.one d)
    (A := fun i => Σ b₁, T.V i.1 b₁ i.2.2 × T.V i.2.1 T.one b₁)
    (C := fun i => Σ c₁, T.V i.1 i.2.1 c₁ × T.V c₁ T.one i.2.2)
    (fun i r => (⟨i.1, r.1, i.2.2, r.2.1⟩, ⟨i.2.1, T.one, r.1, r.2.2⟩))
    (fun i l => (⟨i.1, i.2.1, l.1, l.2.1⟩, ⟨l.1, T.one, i.2.2, l.2.2⟩))
    (fun i l r => T.F i.1 i.2.1 T.one i.2.2 l r)
    (by simp only [slideMatrix, if_pos hr, if_neg ho, Fintype.sum_prod_type])
    (by rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h; cases h; rfl)
    (by rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h; cases h; rfl)
    (a, c, u) ⟨u, φ, T.unitL u⟩ ⟨c, φ, T.unitL c⟩
  rw [vacJunction_of_ne (x := c) (by simp [o1]) (by simp [stateLabel, r1, r2, o1]),
    vacJunction_of_ne (x := u) (by simp [ho]) (by simp [stateLabel, hr])]
  simpa [T.F_vacuum_right] using h

/-- The slide of the vacuum string to a root that comes in has the entry one between the units. -/
theorem slideMatrix_vacuum_rot {d : D} (hr : Γ.IsRoot b.1 (Γ.rot d))
    (ho : ¬ b.1 (Γ.edge (Γ.rot d)) = Γ.rot d) (r0 : ¬ Γ.IsRoot b.1 d)
    (y : Σ a b c, T.V a b c) :
    T.slideMatrix Γ b T.one d (y, vacJunction T Γ b (Γ.rot d, false) y)
      (y, vacJunction T Γ b (d, true) y) = 1 := by
  have od : b.1 (Γ.edge d) = d := by
    have hB := hr.2
    rw [hΓ.rot_rot_rot] at hB
    exact not_not.1 fun h => ho (hB.2 h)
  obtain ⟨a, c, u, φ⟩ := y
  have h := apply_of_eq_sum_single (ι := M × M × M) (N := T.slideMatrix Γ b T.one d)
    (A := fun i => Σ c₁, T.V T.one c₁ i.2.2 × T.V i.1 i.2.1 c₁)
    (C := fun i => Σ a₁, T.V T.one i.1 a₁ × T.V a₁ i.2.1 i.2.2)
    (fun i r => (⟨i.1, i.2.1, r.1, r.2.2⟩, ⟨T.one, r.1, i.2.2, r.2.1⟩))
    (fun i l => (⟨l.1, i.2.1, i.2.2, l.2.2⟩, ⟨T.one, i.1, l.1, l.2.1⟩))
    (fun i l r => T.F T.one i.1 i.2.1 i.2.2 l r)
    (by simp only [slideMatrix, if_neg r0, if_pos hr, if_pos od, Fintype.sum_prod_type])
    (by rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h; cases h; rfl)
    (by rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h; cases h; rfl)
    (a, c, u) ⟨a, T.unitR a, φ⟩ ⟨u, T.unitR u, φ⟩
  rw [vacJunction_of_eq (x := u) (by simp [ho]) (by simp [stateLabel, hr]),
    vacJunction_of_eq (x := a) (by simp [od]) (by simp [stateLabel, r0, hr, od])]
  simpa [unitJunction, T.F_vacuum_left] using h

/-- The slide of the vacuum string between the legs under a root that comes in has the entry one
between the units. -/
theorem slideMatrix_vacuum_legs {d : D} (hr : Γ.IsRoot b.1 (Γ.rot (Γ.rot d)))
    (ho : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d)) (r0 : ¬ Γ.IsRoot b.1 d)
    (r1 : ¬ Γ.IsRoot b.1 (Γ.rot d)) (y : Σ a b c, T.V a b c) :
    T.slideMatrix Γ b T.one d (y, vacJunction T Γ b (Γ.rot d, false) y)
      (y, vacJunction T Γ b (d, true) y) = 1 := by
  have hA := hr.1
  have hB := hr.2
  rw [hΓ.rot_rot_rot] at hA hB
  have od : b.1 (Γ.edge d) = d := not_not.1 fun h => ho (hA.2 h)
  have o1 : b.1 (Γ.edge (Γ.rot d)) = Γ.rot d := not_not.1 fun h => ho (hB.2 h)
  obtain ⟨a, c, u, φ⟩ := y
  have h := apply_of_eq_sum_single (ι := M × M × M) (N := T.slideMatrix Γ b T.one d)
    (A := fun i => Σ a₁, T.V i.1 T.one a₁ × T.V a₁ i.2.1 i.2.2)
    (C := fun i => Σ b₁, T.V i.1 b₁ i.2.2 × T.V T.one i.2.1 b₁)
    (fun i l => (⟨l.1, i.2.1, i.2.2, l.2.2⟩, ⟨i.1, T.one, l.1, l.2.1⟩))
    (fun i r => (⟨i.1, r.1, i.2.2, r.2.1⟩, ⟨T.one, i.2.1, r.1, r.2.2⟩))
    (fun i r l => star (T.F i.1 T.one i.2.1 i.2.2 l r))
    (by simp only [slideMatrix, if_neg r0, if_neg r1, if_pos od, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    (by rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h; cases h; rfl)
    (by rintro ⟨⟨_, _, _⟩, _, _, _⟩ ⟨⟨_, _, _⟩, _, _, _⟩ h; cases h; rfl)
    (a, c, u) ⟨c, φ, T.unitR c⟩ ⟨a, T.unitL a, φ⟩
  rw [vacJunction_of_ne (x := a) (by simp [o1]) (by simp [stateLabel, hr, r1, o1]),
    vacJunction_of_eq (x := c) (by simp [od]) (by simp [stateLabel, r0, r1, od])]
  simpa [unitJunction, T.F_vacuum_middle] using h

/-- A slide of the vacuum string changes nothing. -/
theorem slideMatrix_vacuum (B : T.Braiding) (d : D) (y : Σ a b c, T.V a b c)
    (X' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.slideMatrix Γ b T.one d X' (y, vacJunction T Γ b (d, true) y) =
      if X' = (y, vacJunction T Γ b (Γ.rot d, false) y) then 1 else 0 := by
  refine column_eq_ite ((conjTranspose_mul_slideMatrix_apply hΓ (fits_vacJunction _ y) _ B).trans
    (if_pos rfl)) ?_ X'
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert d)
  by_cases ho : b.1 (Γ.edge r) = r
  · exact slideMatrix_vacuum_out hΓ hr ho d hrv.symm y
  have hne : ∀ d', Γ.vert d' = Γ.vert d → d' ≠ r → ¬ Γ.IsRoot b.1 d' := fun d' hd' hn h =>
    hn (b.2.isRoot_unique hΓ (hd'.trans hrv.symm) h hr)
  have v1 : Γ.vert (Γ.rot d) = Γ.vert d := Γ.vert_rot_apply d
  have v2 : Γ.vert (Γ.rot (Γ.rot d)) = Γ.vert d := (Γ.vert_rot_apply _).trans v1
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hrv with rfl | rfl | rfl
  · exact slideMatrix_vacuum_root hr ho (hne _ v1 (hΓ.rot_ne _)) (hne _ v2 (hΓ.rot_rot_ne _)) y
  · exact slideMatrix_vacuum_rot hΓ hr ho (hne _ rfl (hΓ.rot_ne _).symm) y
  · exact slideMatrix_vacuum_legs hΓ hr ho (hne _ rfl (hΓ.rot_rot_ne _).symm)
      (hne _ v1 (hΓ.rot_rot_ne_rot _).symm) y

omit hΓ in
/-- A swing of the vacuum string changes nothing. -/
theorem localStep_inr_vacuum (d : D) (top back : Bool) (y : Σ a b c, T.V a b c)
    (X' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    T.localStep B Γ b T.one (Sum.inr (d, top, back)) X' (y, vacJunction T Γ b (d, false) y) =
      if X' = (y, vacJunction T Γ b (d, true) y) then 1 else 0 := by
  refine column_eq_ite ((conjTranspose_mul_localStep_inr_apply top back (fits_vacJunction _ y)
    _).trans (if_pos rfl)) ?_ X'
  refine (if_pos rfl).trans ?_
  by_cases ho : b.1 (Γ.edge d) = d
  · have h := FusionVertex.crossMatrix_out B top back ho T.one (stateLabel Γ b.1 y d)
      (stateLabel Γ b.1 y d) (T.unitL _) (T.unitR _)
    rw [vacJunction_of_eq (x := stateLabel Γ b.1 y d) (by simp [ho]) rfl,
      vacJunction_of_ne (x := stateLabel Γ b.1 y d) (by simp [ho]) rfl]
    cases top <;> simpa [unitJunction, B.R_vacuum_right, B.R_vacuum_left] using h
  · have h := FusionVertex.crossMatrix_in B top back ho T.one (stateLabel Γ b.1 y d)
      (stateLabel Γ b.1 y d) (T.unitR _) (T.unitL _)
    rw [vacJunction_of_ne (x := stateLabel Γ b.1 y d) (by simp [ho]) rfl,
      vacJunction_of_eq (x := stateLabel Γ b.1 y d) (by simp [ho]) rfl]
    cases top <;> cases back <;>
      simpa [unitJunction, turnPhase, B.R_vacuum_right, B.R_vacuum_left,
        B.topologicalSpin_one] using h

/-- Along a walk the columns at pairs that fit at the start are orthonormal. -/
theorem conjTranspose_mul_prod_apply {s : M} : ∀ {l : List (D ⊕ (D × Bool × Bool))}
    {P Q : D × Bool}, IsWalk Γ P Q l →
      ∀ {X : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}, T.Fits Γ b s P X → ∀ X₀,
        (((l.map (T.localStep B Γ b s)).reverse.prod)ᴴ *
            (l.map (T.localStep B Γ b s)).reverse.prod) X X₀ = if X = X₀ then 1 else 0
  | [], _, _, _, X, _, X₀ => by simp [Matrix.one_apply]
  | st :: l, P, Q, hw, X, hX, X₀ => by
    have key : ∀ R, IsWalk Γ R Q l →
        (∀ Z, T.localStep B Γ b s st Z X ≠ 0 → T.Fits Γ b s R Z) →
        ((T.localStep B Γ b s st)ᴴ * T.localStep B Γ b s st) X X₀ = (if X = X₀ then 1 else 0) →
        (((((st :: l).map (T.localStep B Γ b s)).reverse).prod)ᴴ *
          (((st :: l).map (T.localStep B Γ b s)).reverse).prod) X X₀ =
            if X = X₀ then 1 else 0 := by
      intro R hw' hfit hcol
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (T.localStep B Γ b s st),
        ← hcol, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun Z _ => ?_
      by_cases hZ : T.localStep B Γ b s st Z X = 0
      · simp [Matrix.conjTranspose_apply, hZ]
      rw [Matrix.mul_apply]
      simp [conjTranspose_mul_prod_apply hw' (hfit Z hZ)]
    rcases st with d | ⟨d, top, back⟩
    · obtain ⟨rfl, hw'⟩ := hw
      exact key _ hw' (fun Z hZ => (fits_of_slideMatrix_ne_zero hΓ hZ).2.1)
        (conjTranspose_mul_slideMatrix_apply hΓ hX X₀ B)
    · obtain ⟨rfl, hw'⟩ := hw
      exact key _ hw' (fun Z hZ => (fits_iff_of_localStep_inr_ne_zero hZ).1.1 hX)
        (conjTranspose_mul_localStep_inr_apply top back hX X₀)

/-- Along a walk the vacuum string changes nothing. -/
theorem prod_vacuum_apply : ∀ {l : List (D ⊕ (D × Bool × Bool))} {P Q : D × Bool},
    IsWalk Γ P Q l → ∀ (y : Σ a b c, T.V a b c) (X' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)),
      (l.map (T.localStep B Γ b T.one)).reverse.prod X' (y, vacJunction T Γ b P y) =
        if X' = (y, vacJunction T Γ b Q y) then 1 else 0
  | [], P, Q, hw, y, X' => by
    obtain rfl : P = Q := hw
    simp [Matrix.one_apply]
  | Sum.inl d :: l, _, Q, ⟨rfl, hw⟩, y, X' => by
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply]
    simp only [localStep, slideMatrix_vacuum hΓ B, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact prod_vacuum_apply hw y X'
  | Sum.inr (d, top, back) :: l, _, Q, ⟨rfl, hw⟩, y, X' => by
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply]
    simp only [localStep_inr_vacuum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact prod_vacuum_apply hw y X'

variable {P : Type*} {L : Γ.PlaquetteSystem P}

/-- The matrix of a visit has orthonormal columns at pairs that fit. -/
theorem isUnitaryAtVisits : IsUnitaryAtVisits B Γ b L := by
  intro p x hx hx0 s y j y₀ j₀ hj hy
  have hfit : T.Fits Γ b s (x.1, decide (b.1 (Γ.edge x.1) = x.1)) (y, j) := by
    refine ⟨by simp [stringLabel, hj], ?_⟩
    rw [hy]
    by_cases ho : b.1 (Γ.edge x.1) = x.1 <;>
      simp [innerLabel, junctionOld, entryAlong, ho]
  have h := conjTranspose_mul_prod_apply hΓ (B := B) (visitSteps_isWalk L hΓ hx hx0) hfit (y₀, j₀)
  simpa [Matrix.mul_apply, visitMatrix, Prod.ext_iff] using h

/-- The vacuum string changes nothing. -/
theorem isTrivialForVacuum : IsTrivialForVacuum B Γ b L := by
  intro p x hx hx0 y' y l' l
  have hP : vacJunction T Γ b (x.1, decide (b.1 (Γ.edge x.1) = x.1)) y =
      T.unitJunction (stateLabel Γ b.1 y x.1) := by simp [vacJunction]
  have hQ : vacJunction T Γ b
      ((L.exitPoint x).1, decide (b.1 (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).1)) y =
      T.unitJunction (stateLabel Γ b.1 y (L.exitPoint x).1) := by simp [vacJunction]
  by_cases hl : l = T.unitJunction (stateLabel Γ b.1 y x.1)
  · subst hl
    have h := prod_vacuum_apply (T := T) (b := b) hΓ (B := B) (visitSteps_isWalk (b := b) L hΓ hx hx0) y
      (y', l')
    rw [hP, hQ] at h
    simpa [visitMatrix, Prod.ext_iff] using h
  · rw [if_neg fun h => hl h.2.1]
    by_contra hne
    obtain ⟨⟨e1, e2, -⟩, -⟩ := labels_of_visitMatrix_ne_zero hΓ hx hx0 hne
    have hfit : T.Fits Γ b T.one (x.1, decide (b.1 (Γ.edge x.1) = x.1)) (y, l) := by
      refine ⟨by simp [stringLabel, e1], ?_⟩
      rw [e2]
      by_cases ho : b.1 (Γ.edge x.1) = x.1 <;>
        simp [innerLabel, junctionOld, entryAlong, ho]
    exact hl ((eq_vacJunction_of_fits hfit).trans hP)

end FusionTheory
