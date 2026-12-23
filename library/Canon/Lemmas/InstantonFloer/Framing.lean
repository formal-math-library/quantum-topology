/-
Framings of a linear map: the framings with unknowns and equations added at the end, the sign of
a framing against itself, and the sign of a framing against the one with an equation reversed.
-/
import Canon.InstantonFloer.Framing

/-!
# Framings with added unknowns and equations, and two relative signs

A framing `b` of a map `D` stays uniquely solvable when unknowns `pₘ, pₘ₊₁, …` and equations
`pₘ = yₙ, pₘ₊₁ = yₙ₊₁, …` are added at the end.  From this the relative sign of a framing and
itself is `1`, and the relative sign of a framing and the same framing with one equation reversed
is `-1`: the two are the two orientations of the determinant line of `D`.  Both hold for every
map `D` with `D 0 = 0`; the chosen solutions of `Border.solve` do not enter the result.
-/

namespace SingularInstanton

universe u v

variable {U : Type u} {T : Type v}

namespace Border

/-- The first `m` vectors of the border brought to `m + r` unknowns are the vectors of the
border. -/
theorem padψ_castAdd [AddCommGroup T] (b : Border U T) (r : ℕ) (j : Fin b.m) :
    b.padψ (b.m + r) (Fin.castAdd r j) = b.ψ j := by
  simp [padψ]

/-- The last `r` vectors of the border brought to `m + r` unknowns are zero. -/
theorem padψ_natAdd [AddCommGroup T] (b : Border U T) (r : ℕ) (j : Fin r) :
    b.padψ (b.m + r) (Fin.natAdd b.m j) = 0 := by
  simp [padψ]

/-- The first `n` functions of the border brought to `n + r` equations are the functions of the
border. -/
theorem padQ_castAdd (b : Border U T) (r : ℕ) (u : U) (i : Fin b.n) :
    b.padQ (b.n + r) u (Fin.castAdd r i) = b.Q u i := by
  simp [padQ]

/-- The last `r` functions of the border brought to `n + r` equations are zero. -/
theorem padQ_natAdd (b : Border U T) (r : ℕ) (u : U) (i : Fin r) :
    b.padQ (b.n + r) u (Fin.natAdd b.n i) = 0 := by
  simp [padQ]

/-- The block of the old rows and the old columns of the padded matrix is the matrix of the
border. -/
theorem padM_castAdd_castAdd (b : Border U T) (r : ℕ) (i : Fin b.n) (j : Fin b.m) :
    b.padM (b.m + r) (b.n + r) (Fin.castAdd r i) (Fin.castAdd r j) = b.M i j := by
  simp [padM]

/-- The new columns of the padded matrix are zero in the old rows. -/
theorem padM_castAdd_natAdd (b : Border U T) (r : ℕ) (i : Fin b.n) (j : Fin r) :
    b.padM (b.m + r) (b.n + r) (Fin.castAdd r i) (Fin.natAdd b.m j) = 0 := by
  simp [padM]

/-- The old columns of the padded matrix are zero in the new rows. -/
theorem padM_natAdd_castAdd (b : Border U T) (r : ℕ) (i : Fin r) (j : Fin b.m) :
    b.padM (b.m + r) (b.n + r) (Fin.natAdd b.n i) (Fin.castAdd r j) = 0 := by
  simp [padM]

/-- The block of the new rows and the new columns of the padded matrix is an identity matrix. -/
theorem padM_natAdd_natAdd (b : Border U T) (r : ℕ) (i j : Fin r) :
    b.padM (b.m + r) (b.n + r) (Fin.natAdd b.n i) (Fin.natAdd b.m j) =
      if i = j then 1 else 0 := by
  simp [padM, Fin.ext_iff]

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

omit [AddCommGroup U] [Module ℝ U] in
/-- The extended map of a border with `r` unknowns and `r` equations added at the end: the old
unknowns enter the old equations, and each new equation reads off one new unknown. -/
theorem extend_pad (D : U → T) (b : Border U T) (r : ℕ) (u : U) (p : Fin (b.m + r) → ℝ) :
    extend D (b.padψ (b.m + r)) (b.padQ (b.n + r)) (b.padM (b.m + r) (b.n + r)) (u, p) =
      (D u + ∑ j, p (Fin.castAdd r j) • b.ψ j,
        Fin.append (b.Q u + b.M.mulVec fun j => p (Fin.castAdd r j))
          fun i => p (Fin.natAdd b.m i)) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [extend, Fin.sum_univ_add, padψ_castAdd, padψ_natAdd]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [extend, Matrix.mulVec, dotProduct, Fin.sum_univ_add, padQ_castAdd,
        padM_castAdd_castAdd, padM_castAdd_natAdd]
    · simp [extend, Matrix.mulVec, dotProduct, Fin.sum_univ_add, padQ_natAdd,
        padM_natAdd_castAdd, padM_natAdd_natAdd]

variable {D : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}

/-- A framing stays uniquely solvable when unknowns and equations are added at the end. -/
theorem IsFraming.existsUnique_pad {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) (r : ℕ)
    {f : T} (hf : f ∈ T0) (y : Fin (b.n + r) → ℝ) :
    ∃! x : U × (Fin (b.m + r) → ℝ), x.1 ∈ U0 ∧
      extend D (b.padψ (b.m + r)) (b.padQ (b.n + r)) (b.padM (b.m + r) (b.n + r)) x = (f, y) := by
  obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, huniq⟩ := hb.2.2.2.2 f hf fun i => y (Fin.castAdd r i)
  have hx1 : D u + ∑ j, p j • b.ψ j = f := congrArg Prod.fst hx
  have hx2 : b.Q u + b.M.mulVec p = fun i => y (Fin.castAdd r i) := congrArg Prod.snd hx
  refine ⟨(u, Fin.append p fun i => y (Fin.natAdd b.n i)), ⟨hu, ?_⟩, ?_⟩
  · rw [extend_pad]
    refine Prod.ext ?_ ?_
    · simpa using hx1
    · simp only [Fin.append_left, Fin.append_right]
      rw [show (fun j => p j) = p from rfl, hx2]
      exact Fin.append_castAdd_natAdd (f := y)
  · rintro ⟨u', p'⟩ ⟨hu', hx'⟩
    rw [extend_pad] at hx'
    have h1 : D u' + ∑ j, p' (Fin.castAdd r j) • b.ψ j = f := congrArg Prod.fst hx'
    have h2 : Fin.append (b.Q u' + b.M.mulVec fun j => p' (Fin.castAdd r j))
        (fun i => p' (Fin.natAdd b.m i)) = y := congrArg Prod.snd hx'
    have h3 : b.Q u' + b.M.mulVec (fun j => p' (Fin.castAdd r j)) =
        fun i => y (Fin.castAdd r i) := by
      funext i
      rw [← h2, Fin.append_left]
    have h4 : ∀ i, p' (Fin.natAdd b.m i) = y (Fin.natAdd b.n i) := fun i => by
      rw [← h2, Fin.append_right]
    have h5 := huniq (u', fun j => p' (Fin.castAdd r j)) ⟨hu', Prod.ext h1 h3⟩
    have h6 : u' = u := congrArg Prod.fst h5
    have h7 : (fun j => p' (Fin.castAdd r j)) = p := congrArg Prod.snd h5
    refine Prod.ext h6 (funext fun j => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using congrFun h7 j
    · simpa using h4 j

omit [Module ℝ U] in
/-- The chosen solution of a solvable extended equation is a solution. -/
theorem solve_spec {m n : ℕ} {ψ : Fin m → T} {Q : U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    {w : T × (Fin n → ℝ)} (h : ∃ x : U × (Fin m → ℝ), x.1 ∈ U0 ∧ extend D ψ Q M x = w) :
    (solve D U0 ψ Q M w).1 ∈ U0 ∧ extend D ψ Q M (solve D U0 ψ Q M w) = w :=
  Classical.epsilon_spec h

omit [Module ℝ U] in
/-- The chosen solution of a uniquely solvable extended equation is the solution: the choice in
`Border.solve` is a choice among one. -/
theorem solve_eq {m n : ℕ} {ψ : Fin m → T} {Q : U → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    {w : T × (Fin n → ℝ)} (h : ∃! x : U × (Fin m → ℝ), x.1 ∈ U0 ∧ extend D ψ Q M x = w)
    {x : U × (Fin m → ℝ)} (hx : x.1 ∈ U0 ∧ extend D ψ Q M x = w) : solve D U0 ψ Q M w = x :=
  h.unique (solve_spec h.exists) hx

/-- The functions of a framing vanish at zero. -/
theorem IsFraming.Q_zero {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) (h0 : (0 : U) ∈ U0) :
    b.Q 0 = 0 := by
  simpa using hb.2.2.2.1 0 0 h0

/-- The padded equation of a framing of a map with `D 0 = 0` has the solution zero for the
right-hand side zero, and `Border.solve` finds it. -/
theorem IsFraming.solve_pad_zero {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) (r : ℕ)
    (h0 : (0 : U) ∈ U0) (hT : (0 : T) ∈ T0) (hD : D 0 = 0) :
    solve D U0 (b.padψ (b.m + r)) (b.padQ (b.n + r)) (b.padM (b.m + r) (b.n + r)) (0, 0) = 0 := by
  refine solve_eq (hb.existsUnique_pad r hT 0) ⟨h0, ?_⟩
  rw [show (0 : U × (Fin (b.m + r) → ℝ)) = (0, 0) from rfl, extend_pad]
  refine Prod.ext (by simp [hD]) (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [hb.Q_zero h0, Matrix.mulVec, dotProduct]

/-- The border `b` with its equation number `i` reversed: the function `Qᵢ` and the row `i` of
the matrix change their signs. -/
def negRow (b : Border U T) (i : Fin b.n) : Border U T :=
  ⟨b.m, b.n, b.ψ, fun u => Function.update (b.Q u) i (-b.Q u i), b.M.updateRow i (-b.M i)⟩

omit [AddCommGroup U] [Module ℝ U] in
/-- Reversing the equation `i` of an extended map reverses the component `i` of its value. -/
theorem extend_update (D : U → T) {m n : ℕ} (ψ : Fin m → T) (Q : U → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (x : U × (Fin m → ℝ)) :
    extend D ψ (fun u => Function.update (Q u) i (-Q u i)) (M.updateRow i (-M i)) x =
      ((extend D ψ Q M x).1,
        Function.update (extend D ψ Q M x).2 i (-(extend D ψ Q M x).2 i)) := by
  refine Prod.ext rfl (funext fun k => ?_)
  by_cases hk : k = i
  · subst hk
    simp only [extend, Pi.add_apply, Function.update_self, Matrix.mulVec, Matrix.updateRow_self,
      neg_dotProduct, neg_add]
  · simp [extend, Matrix.mulVec, Function.update_of_ne hk, Matrix.updateRow_ne hk]

/-- The conditions of a framing for a border given by its parts. -/
theorem isFraming_mk_iff {m n : ℕ} (ψ : Fin m → T) (Q : U → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) :
    IsFraming (U := U) (T := T) ⟨m, n, ψ, Q, M⟩ D U0 T0 Q0 ↔
      (∀ j, ψ j ∈ T0) ∧ (∀ i, (fun u => Q u i) ∈ Q0) ∧
        (∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v) ∧ (∀ (c : ℝ), ∀ u ∈ U0, Q (c • u) = c • Q u) ∧
        ∀ f ∈ T0, ∀ y, ∃! x : U × (Fin m → ℝ), x.1 ∈ U0 ∧ extend D ψ Q M x = (f, y) :=
  Iff.rfl

/-- Reversing an equation of a framing gives a framing, when the admitted forms are closed under
change of sign. -/
theorem IsFraming.negRow {b : Border U T} (hb : b.IsFraming D U0 T0 Q0)
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (i : Fin b.n) : (b.negRow i).IsFraming D U0 T0 Q0 := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  change Fin n at i
  change IsFraming (U := U) (T := T)
    ⟨m, n, ψ, fun u => Function.update (Q u) i (-Q u i), M.updateRow i (-M i)⟩ D U0 T0 Q0
  rw [isFraming_mk_iff] at hb ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨h1, fun k => ?_, fun u hu w hw => funext fun k => ?_, fun c u hu => funext fun k => ?_,
    fun f hf y => ?_⟩
  · by_cases hk : k = i
    · subst hk
      simpa using hQ _ (h2 k)
    · simpa [Function.update_of_ne hk] using h2 k
  · have h : Q (u + w) k = Q u k + Q w k := congrFun (h3 u hu w hw) k
    by_cases hk : k = i
    · subst hk
      simp [h, add_comm]
    · simpa [Function.update_of_ne hk] using h
  · have h : Q (c • u) k = c * Q u k := congrFun (h4 c u hu) k
    by_cases hk : k = i
    · subst hk
      simp [h]
    · simpa [Function.update_of_ne hk] using h
  · obtain ⟨x, ⟨hx0, hx⟩, huniq⟩ := h5 f hf (Function.update y i (-y i))
    refine ⟨x, ⟨hx0, ?_⟩, fun x' hx' => huniq x' ⟨hx'.1, ?_⟩⟩
    · rw [extend_update, hx]
      simp
    · have h := hx'.2
      rw [extend_update] at h
      have hf1 : (extend D ψ Q M x').1 = f := congrArg Prod.fst h
      refine Prod.ext hf1 (funext fun k => ?_)
      have hk : Function.update (extend D ψ Q M x').2 i (-(extend D ψ Q M x').2 i) k = y k :=
        congrFun (congrArg Prod.snd h) k
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self] at hk ⊢
        linarith
      · simpa [Function.update_of_ne hki] using hk

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
/-- Reversing an equation of a border does not change its vectors brought to `μ` unknowns. -/
theorem padψ_negRow (b : Border U T) (i : Fin b.n) (μ : ℕ) :
    (b.negRow i).padψ μ = b.padψ μ :=
  rfl

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- Reversing the equation `i` of a border changes the sign of the function `i` of the border
brought to `n + r` equations, and no other. -/
theorem padQ_negRow (b : Border U T) (i : Fin b.n) (r : ℕ) (u : U) :
    (b.negRow i).padQ (b.n + r) u =
      Function.update (b.padQ (b.n + r) u) (Fin.castAdd r i)
        (-b.padQ (b.n + r) u (Fin.castAdd r i)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  change Fin n at i
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases hk : k = i
    · subst hk
      simp [padQ, Border.negRow, Border.Q, Border.n]
    · have hk' : Fin.castAdd r k ≠ Fin.castAdd r i := fun h => hk (Fin.castAdd_injective _ _ h)
      simp [padQ, Border.negRow, Border.Q, Border.n, Function.update_of_ne hk,
        Function.update_of_ne hk']
  · have hk' : Fin.natAdd n k ≠ Fin.castAdd r i := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [padQ, Border.negRow, Border.Q, Border.n, Function.update_of_ne hk']

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- Reversing the equation `i` of a border changes the sign of the row `i` of its padded matrix, and
no other. -/
theorem padM_negRow (b : Border U T) (i : Fin b.n) (r : ℕ) :
    (b.negRow i).padM (b.m + r) (b.n + r) =
      (b.padM (b.m + r) (b.n + r)).updateRow (Fin.castAdd r i)
        (-b.padM (b.m + r) (b.n + r) (Fin.castAdd r i)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  change Fin n at i
  ext k j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases hk : k = i
    · subst hk
      by_cases hj : (j : ℕ) < m <;>
        simp [padM, Border.negRow, Border.M, Border.n, Border.m, Matrix.updateRow_apply, hj]
    · have hk' : Fin.castAdd r k ≠ Fin.castAdd r i := fun h => hk (Fin.castAdd_injective _ _ h)
      by_cases hj : (j : ℕ) < m <;>
        simp [padM, Border.negRow, Border.M, Border.n, Border.m, Matrix.updateRow_apply, hj, hk,
          hk']
  · have hk' : Fin.natAdd n k ≠ Fin.castAdd r i := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [padM, Border.negRow, Border.M, Border.n, Border.m, Matrix.updateRow_apply, hk']

omit [Module ℝ U] in
/-- The matrix that compares a border with itself, when the equation with right-hand side zero
has the solution zero: the identity, with the unknowns of the solutions of `Q u + M p = eᵢ` in
its upper right block. -/
theorem compMatrix_self {μ ν : ℕ} (ψ : Fin μ → T) (Q : U → Fin ν → ℝ)
    (M : Matrix (Fin ν) (Fin μ) ℝ) (h : solve D U0 ψ Q M (0, 0) = 0) :
    compMatrix D U0 ψ ψ Q Q M M =
      Matrix.fromBlocks 1 (Matrix.of fun j i => (solve D U0 ψ Q M (0, Pi.single i 1)).2 j) 0 1 := by
  ext l k
  rcases k with j | i
  · rcases l with j' | i' <;> simp [compMatrix, h, Matrix.one_apply]
  · rcases l with j' | i' <;> simp [compMatrix, Matrix.one_apply]

omit [Module ℝ U] in
/-- The matrix that compares a border with its equation `i` reversed and the border itself: the
identity with the entry `-1` at the equation `i`, and the unknowns of the solutions of
`Q u + M p = eₖ` in its upper right block. -/
theorem compMatrix_update {μ ν : ℕ} (ψ : Fin μ → T) (Q : U → Fin ν → ℝ)
    (M : Matrix (Fin ν) (Fin μ) ℝ) (i : Fin ν) (h : solve D U0 ψ Q M (0, 0) = 0)
    (hQ : Q 0 = 0)
    (hs : ∀ k, extend D ψ Q M (solve D U0 ψ Q M (0, Pi.single k 1)) = (0, Pi.single k 1)) :
    compMatrix D U0 ψ ψ (fun u => Function.update (Q u) i (-Q u i)) Q (M.updateRow i (-M i)) M =
      Matrix.fromBlocks 1 (Matrix.of fun j k => (solve D U0 ψ Q M (0, Pi.single k 1)).2 j) 0
        (Matrix.diagonal fun k => if k = i then -1 else 1) := by
  ext l k
  rcases k with j | k
  · rcases l with j' | i' <;> simp [compMatrix, h, hQ, Matrix.one_apply]
  · rcases l with j' | i'
    · simp [compMatrix, Matrix.one_apply]
    · have hc : (M.updateRow i (-M i)).mulVec (solve D U0 ψ Q M (0, Pi.single k 1)).2 =
          Function.update (M.mulVec (solve D U0 ψ Q M (0, Pi.single k 1)).2) i
            (-M.mulVec (solve D U0 ψ Q M (0, Pi.single k 1)).2 i) := by
        funext r
        by_cases hr : r = i
        · subst hr
          simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
        · simp [Matrix.mulVec, Matrix.updateRow_ne hr, Function.update_of_ne hr]
      have hac : ∀ r, Q (solve D U0 ψ Q M (0, Pi.single k 1)).1 r +
          M.mulVec (solve D U0 ψ Q M (0, Pi.single k 1)).2 r = (Pi.single k 1 : Fin ν → ℝ) r :=
        fun r => congrFun (congrArg Prod.snd (hs k)) r
      have hentry : compMatrix D U0 ψ ψ (fun u => Function.update (Q u) i (-Q u i)) Q
          (M.updateRow i (-M i)) M (Sum.inr i') (Sum.inr k) =
          (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) (Sum.inr i') (Sum.inr k) +
            (Function.update (Q (solve D U0 ψ Q M (0, Pi.single k 1)).1) i
                (-Q (solve D U0 ψ Q M (0, Pi.single k 1)).1 i) i' -
              Q (solve D U0 ψ Q M (0, Pi.single k 1)).1 i' +
              ((M.updateRow i (-M i)).mulVec (solve D U0 ψ Q M (0, Pi.single k 1)).2 i' -
                M.mulVec (solve D U0 ψ Q M (0, Pi.single k 1)).2 i')) := by
        simp [compMatrix, Matrix.sub_mulVec]
      rw [hentry, hc]
      have hki := hac i'
      by_cases hi : i' = i
      · subst hi
        by_cases hk : i' = k
        · subst hk
          simp only [Pi.single_eq_same] at hki
          simp only [Matrix.one_apply, Function.update_self, Matrix.fromBlocks_apply₂₂,
            Matrix.diagonal_apply, if_true]
          linarith
        · simp only [Pi.single_eq_of_ne hk] at hki
          simp only [Matrix.one_apply, Sum.inr.injEq, hk, if_false, Function.update_self,
            Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
          linarith
      · by_cases hk : i' = k
        · subst hk
          simp [hi]
        · simp [Function.update_of_ne hi, hk]

end Border

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T} {U0 : Set U}
  {T0 : Set T} {Q0 : Set (U → ℝ)}

/-- The relative sign of a framing and itself is `1`, for a map with `D 0 = 0`. -/
theorem relSign_self {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) (h0 : (0 : U) ∈ U0)
    (hT : (0 : T) ∈ T0) (hD : D 0 = 0) : relSign D U0 T0 Q0 b b = 1 := by
  rw [relSign, if_pos ⟨hb, hb, rfl⟩, Border.compMatrix_self _ _ _ (hb.solve_pad_zero b.m h0 hT hD),
    Matrix.det_fromBlocks_zero₂₁]
  simp

/-- The relative sign of a framing with one equation reversed and the framing itself is `-1`,
for a map with `D 0 = 0`: the two framings are the two orientations. -/
theorem relSign_negRow {b : Border U T} (hb : b.IsFraming D U0 T0 Q0)
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (h0 : (0 : U) ∈ U0) (hT : (0 : T) ∈ T0)
    (hD : D 0 = 0) (i : Fin b.n) : relSign D U0 T0 Q0 (b.negRow i) b = -1 := by
  rw [relSign, if_pos ⟨hb.negRow hQ i, hb, rfl⟩]
  have hpad : Border.compMatrix D U0 ((b.negRow i).padψ ((b.negRow i).m + b.m))
      (b.padψ ((b.negRow i).m + b.m)) ((b.negRow i).padQ ((b.negRow i).n + b.m))
      (b.padQ ((b.negRow i).n + b.m)) ((b.negRow i).padM ((b.negRow i).m + b.m)
        ((b.negRow i).n + b.m)) (b.padM ((b.negRow i).m + b.m) ((b.negRow i).n + b.m)) =
      Border.compMatrix D U0 (b.padψ (b.m + b.m)) (b.padψ (b.m + b.m))
        (fun u => Function.update (b.padQ (b.n + b.m) u) (Fin.castAdd b.m i)
          (-b.padQ (b.n + b.m) u (Fin.castAdd b.m i)))
        (b.padQ (b.n + b.m))
        ((b.padM (b.m + b.m) (b.n + b.m)).updateRow (Fin.castAdd b.m i)
          (-b.padM (b.m + b.m) (b.n + b.m) (Fin.castAdd b.m i)))
        (b.padM (b.m + b.m) (b.n + b.m)) := by
    have h1 := Border.padM_negRow b i b.m
    have h2 : (b.negRow i).padQ (b.n + b.m) = fun u =>
        Function.update (b.padQ (b.n + b.m) u) (Fin.castAdd b.m i)
          (-b.padQ (b.n + b.m) u (Fin.castAdd b.m i)) :=
      funext fun u => Border.padQ_negRow b i b.m u
    exact congrArg₂ (fun q m => Border.compMatrix D U0 (b.padψ (b.m + b.m)) (b.padψ (b.m + b.m)) q
      (b.padQ (b.n + b.m)) m (b.padM (b.m + b.m) (b.n + b.m))) h2 h1
  have hzero := hb.solve_pad_zero b.m h0 hT hD
  have hQ0 : b.padQ (b.n + b.m) 0 = 0 := by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp [Border.padQ_castAdd, hb.Q_zero h0]
    · simp [Border.padQ_natAdd]
  have hs : ∀ k, Border.extend D (b.padψ (b.m + b.m)) (b.padQ (b.n + b.m))
      (b.padM (b.m + b.m) (b.n + b.m))
      (Border.solve D U0 (b.padψ (b.m + b.m)) (b.padQ (b.n + b.m))
        (b.padM (b.m + b.m) (b.n + b.m)) (0, Pi.single k 1)) = (0, Pi.single k 1) := fun k =>
    (Border.solve_spec (hb.existsUnique_pad b.m hT _).exists).2
  have hdet : (Border.compMatrix D U0 (b.padψ (b.m + b.m)) (b.padψ (b.m + b.m))
      (fun u => Function.update (b.padQ (b.n + b.m) u) (Fin.castAdd b.m i)
        (-b.padQ (b.n + b.m) u (Fin.castAdd b.m i)))
      (b.padQ (b.n + b.m))
      ((b.padM (b.m + b.m) (b.n + b.m)).updateRow (Fin.castAdd b.m i)
        (-b.padM (b.m + b.m) (b.n + b.m) (Fin.castAdd b.m i)))
      (b.padM (b.m + b.m) (b.n + b.m))).det = -1 := by
    rw [Border.compMatrix_update _ _ _ _ hzero hQ0 hs, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ (Fin.castAdd b.m i)]
    simp
  rw [hpad]
  change ((SignType.sign (Border.compMatrix D U0 (b.padψ (b.m + b.m)) (b.padψ (b.m + b.m))
      (fun u => Function.update (b.padQ (b.n + b.m) u) (Fin.castAdd b.m i)
        (-b.padQ (b.n + b.m) u (Fin.castAdd b.m i)))
      (b.padQ (b.n + b.m))
      ((b.padM (b.m + b.m) (b.n + b.m)).updateRow (Fin.castAdd b.m i)
        (-b.padM (b.m + b.m) (b.n + b.m) (Fin.castAdd b.m i)))
      (b.padM (b.m + b.m) (b.n + b.m))).det : SignType) : ℤ) = -1
  rw [hdet]
  simp

end SingularInstanton
