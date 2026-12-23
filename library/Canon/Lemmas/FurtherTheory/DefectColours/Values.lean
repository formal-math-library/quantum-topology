import Canon.DefectTQFT.Gray.Presentation
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Folds
import Canon.Lemmas.DefectTQFT.Gray.TensorValue
import Canon.Lemmas.FurtherTheory.DefectColours.States

/-!
# The values of the theory of colourings on the balls of a presentation

In the theory of colourings a vector on the sphere of two sequences of lines is a matrix indexed
by the colours of the lines. The product ball gives the identity matrix and the ball of vertical
composition multiplies matrices.

## Main definitions

* `FurtherTheory.DefectColours.colours`: the theory with weight one at every point.
* `FurtherTheory.DefectColours.lineVector`: the vector of given colours at the lines.
* `FurtherTheory.DefectColours.coeff`: the coefficient of a vector at a state.
* `FurtherTheory.DefectColours.joined`: colours of two groups of lines, one after the other.

## Main results

* `FurtherTheory.DefectColours.vec_idBall`, `bilin_vcomp`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorProduct Finset DefectTQFT
  DefectTQFT.StratifiedComplex DefectTQFT.ColourModel DefectTQFT.TensorValue

noncomputable section

universe u

namespace FurtherTheory.DefectColours

variable (D : DefectTQFT.DefectData.{u} 3) (Γ : Type) [Inhabited Γ] [Finite Γ] (k : Type)
  [Field k]

/-- The theory of colourings of the lines with weight one at every point. -/
abbrev colours : DefectObj D ⥤ ModuleCat.{0} k :=
  ColourModel.theory (D := D) Γ fun _ => (1 : k)

variable {D Γ k}

/-- The coefficient of a vector at a state. -/
def coeff {N : DefectObj D} (v : (colours D Γ k).obj N) (σ : State N Γ) : k :=
  DFunLike.coe (F := State N Γ →₀ k) v σ

/-- Vectors with the same coefficients are equal. -/
theorem ext_coeff {N : DefectObj D} {v v' : (colours D Γ k).obj N}
    (h : ∀ σ, coeff v σ = coeff v' σ) : v = v' :=
  Finsupp.ext (f := v) (g := v') h

/-- The image of a basis vector has the amplitudes as coefficients. -/
theorem coeff_map_single {M N : DefectObj D} (F : M ⟶ N) (θ : State M Γ) (σ : State N Γ) :
    coeff ((colours D Γ k).map F (Finsupp.single θ 1)) σ =
      amplitudeHom (fun _ => (1 : k)) F θ σ := by
  classical
  let := ColourModel.fintypeColouring (X := Γ) N.complex
  show DFunLike.coe (F := State N Γ →₀ k) (amplitudeMap Γ _ F (Finsupp.single θ 1)) σ = _
  rw [amplitudeMap_single, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

omit [Finite Γ] in
/-- With weight one the amplitude is the number of colourings. -/
theorem amplitude_one {M N : DefectObj D} (W : Prebordism M N) (θ : State M Γ) (σ : State N Γ) :
    amplitude (fun _ => (1 : k)) W θ σ = numColourings W θ σ := by
  have hw : pointWeight (fun _ => (1 : k)) W.complex = 1 := prod_eq_one fun v _ => by
    by_cases hy : ∃ y, W.complex.label {v} = some ⟨0, y⟩
    · obtain ⟨y, hy⟩ := hy
      rw [hy, weightAt_zero]
    · exact weightAt_of_ne _ fun y h => hy ⟨y, h⟩
  rw [amplitude, hw, one_mul]

omit [Inhabited Γ] [Finite Γ] in
/-- A condition met by at most one colouring of the segments is met by one or none. -/
theorem card_le_one_solution {ι : Type} {Q : (ι → Γ) → Prop} {c₀ : ι → Γ}
    (h : ∀ c, Q c → c = c₀) [Decidable (Q c₀)] :
    Nat.card {c // Q c} = if Q c₀ then 1 else 0 := by
  split_ifs with hq
  · exact Nat.card_eq_one_iff_unique.2
      ⟨⟨fun x y => Subtype.ext ((h _ x.2).trans (h _ y.2).symm)⟩, ⟨c₀, hq⟩⟩
  · exact @Nat.card_of_isEmpty _ ⟨fun c => hq (h _ c.2 ▸ c.2)⟩

variable {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} [DrawsLines glyph] (P : Presentation glyph)
  {a b c : D.Label 3} {f g h : SurfaceWord A.data a b}

/-- The basis vector with the colours `s` at the lines of `X` at the bottom and `t` at those of
`X'` at the top, in the order of the sequences. -/
def lineVector (X X' : StepSequence G f g) (s t : ℕ → Γ) :
    (colours D Γ k).obj (P.sphere X X') :=
  Finsupp.single (lineState P X X' s t) (1 : k)

open Classical in
omit [DrawsLines glyph] in
/-- The coefficients of a basis vector. -/
theorem coeff_lineVector (X X' : StepSequence G f g) (s t : ℕ → Γ)
    (σ : State (P.sphere X X') Γ) :
    coeff (lineVector (k := k) P X X' s t) σ = if σ = lineState P X X' s t then 1 else 0 := by
  unfold coeff lineVector
  rw [Finsupp.single_apply]
  by_cases hσ : σ = lineState P X X' s t
  · rw [if_pos hσ, if_pos hσ.symm]
  · rw [if_neg hσ, if_neg (Ne.symm hσ)]

/-- Basis vectors of different colours at a line on the bottom differ. -/
theorem lineVector_ne {X X' : StepSequence G f g} {s s' : ℕ → Γ} (t t' : ℕ → Γ) {j : ℕ}
    (hj : j < X.gens.length) (h : s j ≠ s' j) :
    lineVector (k := k) P X X' s t ≠ lineVector (k := k) P X X' s' t' := by
  classical
  intro he
  have he' := congrArg (fun v => coeff v (lineState P X X' s t)) he
  have hne : lineState P X X' s t ≠ lineState P X X' s' t' := fun hs =>
    h (((lineState_eq_iff P X X' _ _ _ _).1 hs).1 j hj)
  simp only [coeff_lineVector, if_true, if_neg hne] at he'
  exact one_ne_zero he'

/-- Colours of two groups of lines: `s` at the first `n`, then `t`. -/
def joined (n : ℕ) (s t : ℕ → Γ) (j : ℕ) : Γ := if j < n then s j else t (j - n)

/-- The coefficient of a bilinear value at a state counts colourings of the ball. -/
theorem coeff_bilin_single {S T N : DefectObj D} (W : DefectBordism (S.tensor T) N)
    (φ : State S Γ) (ψ : State T Γ) (σ : State N Γ) :
    coeff (bilin (colours D Γ k) (A := S) (B := T) W.toHom
        (Finsupp.single φ (1 : k)) (Finsupp.single ψ (1 : k))) σ =
      Nat.card {F : Colouring W.complex Γ //
        (State.ofFun S (fun v => F.toFun (W.inMap (firstSummand v))) = φ ∧
          State.ofFun T (fun v => F.toFun (W.inMap (secondSummand v))) = ψ) ∧
        State.ofFun N (fun v => F.toFun (W.outMap v)) = σ} := by
  show coeff ((colours D Γ k).map W.toHom (pairVectors Γ S T
    (Finsupp.single φ (1 : k) ⊗ₜ Finsupp.single ψ (1 : k)))) σ = _
  rw [pairVectors_single, mul_one, coeff_map_single, amplitudeHom_toHom, amplitude_one]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun F => ?_))
  refine and_congr ?_ Iff.rfl
  rw [Equiv.eq_symm_apply]
  have hlow : ∀ v, (IsLow S.complex {v} → IsLow (S.tensor T).complex {2 * v}) ∧
      (IsLow T.complex {v} → IsLow (S.tensor T).complex {2 * v + 1}) := fun v =>
    ⟨fun hv => Finset.image_singleton (fun x => 2 * x) v ▸
        (hv.map (injOn_two_mul _)).of_sub (Sub.union_left _ _),
      fun hv => Finset.image_singleton (fun x => 2 * x + 1) v ▸
        (hv.map (injOn_two_mul_add_one _)).of_sub
          (Sub.union_right_of_disjoint (disjoint_map_two _ _))⟩
  have hpair : pairStates S T (inState W.toPrebordism F) =
      (State.ofFun S fun v => F.toFun (W.inMap (firstSummand v)),
        State.ofFun T fun v => F.toFun (W.inMap (secondSummand v))) :=
    pairStates_eq
      (fun v hv => (State.ofFun_apply _ ((hlow v).1 hv)).trans
        (State.ofFun_apply (fun v => F.toFun (W.inMap (firstSummand v))) hv).symm)
      (fun v hv => (State.ofFun_apply _ ((hlow v).2 hv)).trans
        (State.ofFun_apply (fun v => F.toFun (W.inMap (secondSummand v))) hv).symm)
  rw [hpair, Prod.mk.injEq]

/-- The coefficient of the vector of a closed ball at a state counts its colourings. -/
theorem coeff_vec {N : DefectObj D} (W : DefectBordism (DefectObj.empty D) N) (σ : State N Γ) :
    coeff (vec (colours D Γ k) W.toHom) σ =
      Nat.card {F : Colouring W.complex Γ //
        State.ofFun N (fun v => F.toFun (W.outMap v)) = σ} := by
  let := ColourModel.uniqueEmptyState (X := Γ) (D := D)
  show coeff ((colours D Γ k).map W.toHom
    ((Finsupp.uniqueLinearEquiv k k (default : State (DefectObj.empty D) Γ)).symm (1 : k))) σ = _
  rw [show (Finsupp.uniqueLinearEquiv k k (default : State (DefectObj.empty D) Γ)).symm (1 : k) =
    Finsupp.single default 1 from rfl, coeff_map_single, amplitudeHom_toHom, amplitude_one]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun F =>
    ⟨fun h => h.2, fun h => ⟨Unique.eq_default _, h⟩⟩))

/-- The `j`-th line of two groups, the first of `n`, the second of `m` lines. -/
def blockOf {N n m : ℕ} (hN : N = n + m) (j : Fin N) : Fin n ⊕ Fin m :=
  finSumFinEquiv.symm (Fin.cast hN j)

omit [Inhabited Γ] [Finite Γ] in
/-- The lines of a block. -/
theorem forall_blockOf {N n m : ℕ} (hN : N = n + m) (F : Fin n ⊕ Fin m → Γ) (s : ℕ → Γ) :
    (∀ j : Fin N, F (blockOf hN j) = s j) ↔
      (∀ i : Fin n, F (.inl i) = s i) ∧ ∀ i : Fin m, F (.inr i) = s (n + i) := by
  subst hN
  constructor
  · intro hF
    exact ⟨fun i => by simpa [blockOf] using hF (Fin.castAdd m i),
      fun i => by simpa [blockOf] using hF (Fin.natAdd n i)⟩
  · rintro ⟨h₁, h₂⟩ j
    induction j using Fin.addCases with
    | left i => simpa [blockOf] using h₁ i
    | right i => simpa [blockOf] using h₂ i

/-- Two groups of stubs, the first higher in the middle coordinate, are met in their order. -/
theorem strictAnti_blockOf {N n m : ℕ} (hN : N = n + m) :
    StrictAnti fun j : Fin N => Sum.elim (fun i : Fin n => (1 : ℝ) + inward (lineY n i))
      (fun i : Fin m => 0 + inward (lineY m i)) (blockOf hN j) := by
  subst hN
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [blockOf, Fin.cast_eq_self, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      have hv : (i : ℕ) < j := hij
      have := lineY_lt j.isLt hv
      unfold inward
      linarith
    | right j =>
      simp only [blockOf, Fin.cast_eq_self, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr]
      have h₁ := inward_bounds (lineY_mem i.isLt)
      have h₂ := inward_bounds (lineY_mem j.isLt)
      linarith
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have hv : n + (i : ℕ) < j := hij
      have := j.isLt
      omega
    | right j =>
      simp only [blockOf, Fin.cast_eq_self, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
      have hv : (i : ℕ) < j := by
        have : n + (i : ℕ) < n + j := hij
        omega
      have := lineY_lt j.isLt hv
      unfold inward
      linarith

/-- The lines of a sphere are met in their order from the side `1` of the middle coordinate. -/
theorem strictAnti_linePoint (X X' : StepSequence G f g) :
    (StrictAnti fun j : Fin X.gens.length =>
        ((P.sphereChart X X').toHomeomorph (linePoint P X X' (.inl j))).1 1) ∧
      StrictAnti fun j : Fin X'.gens.length =>
        ((P.sphereChart X X').toHomeomorph (linePoint P X X' (.inr j))).1 1 := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩ <;>
    simpa only [chart_linePoint, Sum.elim_inl, Sum.elim_inr, lineAt, Matrix.cons_val_one,
      Matrix.cons_val_zero] using lineY_lt j.isLt (show (i : ℕ) < j from hij)

/-- A sphere in a hole has its lines at the stubs below and above the hole. -/
theorem sitsAt_hole {W : StratifiedComplex D.Label 0} {S : Set (Fin 3 → ℝ)}
    {μ : (Fin 3 → ℝ) → Mark D.Label} {nrm : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    (φ : W.PictureIso S μ nrm) (X X' : StepSequence G f g) {m : ℕ → ℕ} {o : Fin 3 → ℝ}
    (ho : φ.FillsHole (P.sphereChart X X') m o) :
    (∀ j : Fin X.gens.length,
        φ.SitsAt m (linePoint P X X' (.inl j)) (stubAt X (o 0) (o 1) j (o 2 + 1 / 4))) ∧
      ∀ j : Fin X'.gens.length,
        φ.SitsAt m (linePoint P X X' (.inr j)) (stubAt X' (o 0) (o 1) j (o 2 + 3 / 4)) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · convert ho (linePoint P X X' (.inl j)) using 1
    funext i
    fin_cases i <;> simp [holePlace, chart_linePoint, lineAt, stubAt, inward] <;> ring
  · convert ho (linePoint P X X' (.inr j)) using 1
    funext i
    fin_cases i <;> simp [holePlace, chart_linePoint, lineAt, stubAt, inward] <;> ring

/-- The identity is the identity matrix on the colours of the lines. -/
theorem vec_idBall (X : StepSequence G f g) (s t : ℕ → Γ)
    [Decidable (∀ j < X.gens.length, s j = t j)] :
    coeff (vec (colours D Γ k) (P.idBall X).toHom) (lineState P X X s t) =
      if ∀ j < X.gens.length, s j = t j then 1 else 0 := by
  classical
  obtain ⟨φ, hφ⟩ := P.idBall_isBall X
  obtain ⟨e, he⟩ := exists_rodEquiv (Γ := Γ) φ (P.idBall X).frontier (isRods_product X)
  have hs : ∀ i, 0 < (![1, 1, 1] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> simp
  have hany : ∀ r ∈ lineSet (boxWithHoles ![1, 1, 1] []) (productMark glyph X),
      ∃ j : Fin X.gens.length, r = ![lineSlot X j, lineY X.gens.length j, r 2] := by
    intro r hr
    obtain ⟨j, hj⟩ := ((isRods_product X).mem_iff r).1 hr
    simp only [lineAt, mem_vertical zero_le_one] at hj
    exact ⟨j, funext fun i => by fin_cases i <;> simp [hj.1, hj.2.1]⟩
  have key := fun (F : Colouring (P.idBall X).complex Γ) =>
    state_of_ports P X X φ he (isRods_product X) (P.idBall X).outMap (fun j => j) (fun j => j)
      (fun j => ⟨_, sitsAt_outer hφ hs false (fun j => linePoint P X X (.inl j))
        (fun j => lineAt X j 0) (fun j => by simp [chart_linePoint, lineAt])
        (fun j => isLow_linePoint P X X _) (strictAnti_linePoint P X X).1
        (fun i j hij => lineY_lt j.isLt hij) (fun r hr h0 => by
          obtain ⟨j, hj⟩ := hany r hr
          exact ⟨j, by rw [hj]; simp [lineAt]; simpa using h0⟩) j,
        left_mem_segment ℝ _ _⟩)
      (fun j => ⟨_, sitsAt_outer hφ hs true (fun j => linePoint P X X (.inr j))
        (fun j => lineAt X j 1) (fun j => by simp [chart_linePoint, lineAt])
        (fun j => isLow_linePoint P X X _) (strictAnti_linePoint P X X).2
        (fun i j hij => lineY_lt j.isLt hij) (fun r hr h1 => by
          obtain ⟨j, hj⟩ := hany r hr
          exact ⟨j, by rw [hj]; simp [lineAt]; simpa using h1⟩) j,
        right_mem_segment ℝ _ _⟩) F s t
  rw [coeff_vec, Nat.card_congr (e.subtypeEquiv
    (q := fun col : Fin X.gens.length → Γ =>
      (∀ j : Fin X.gens.length, col j = s j) ∧ ∀ j : Fin X.gens.length, col j = t j) key),
    card_le_one_solution (c₀ := fun j : Fin X.gens.length => s j) fun col hcol => funext hcol.1]
  have : ((∀ j : Fin X.gens.length, s j = s j) ∧ ∀ j : Fin X.gens.length, s j = t j) ↔
      ∀ j < X.gens.length, s j = t j := by simp [Fin.forall_iff]
  by_cases hst : ∀ j < X.gens.length, s j = t j
  · rw [if_pos (this.2 hst), if_pos hst, Nat.cast_one]
  · rw [if_neg (fun hh => hst (this.1 hh)), if_neg hst, Nat.cast_zero]

/-- Vertical composition is the product of matrices: the colours on the top of the lower cube
must agree with those on the bottom of the upper one. -/
theorem bilin_vcomp (X Y W : StepSequence G f g) (s t t' w : ℕ → Γ)
    [Decidable (∀ j < Y.gens.length, t j = t' j)] :
    bilin (colours D Γ k) (A := P.sphere X Y) (B := P.sphere Y W) (P.vcomp X Y W).toHom
        (lineVector (k := k) P X Y s t) (lineVector (k := k) P Y W t' w) =
      if ∀ j < Y.gens.length, t j = t' j then lineVector P X W s w else 0 := by
  classical
  obtain ⟨φ, hφ, hX, hY⟩ := P.vcomp_isBall X Y W
  obtain ⟨e, he⟩ := exists_rodEquiv (Γ := Γ) φ (P.vcomp X Y W).frontier (isRods_vcomp X Y W)
  have hs : ∀ i, 0 < (![1, 1, 2] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> simp
  refine ext_coeff fun σ => ?_
  obtain ⟨d, d', rfl⟩ := exists_lineState P X W σ
  refine (coeff_bilin_single _ _ _ _).trans ?_
  have hholeX := sitsAt_hole P φ X Y hX
  have hholeY := sitsAt_hole P φ Y W hY
  have hsx := fun (F : Colouring (P.vcomp X Y W).complex Γ) =>
    state_of_ports P X Y φ he (isRods_vcomp X Y W)
      (fun v => (P.vcomp X Y W).inMap (firstSummand v))
      (fun j => .inl (.inl j)) (fun j => .inl (.inr j))
      (fun j => ⟨_, hholeX.1 j, by simp only [Sum.elim_inl, Pi.zero_apply, zero_add]
                                   exact right_mem_segment ℝ _ _⟩)
      (fun j => ⟨_, hholeX.2 j, by simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_add]
                                   exact left_mem_segment ℝ _ _⟩) F s t
  have hsy := fun (F : Colouring (P.vcomp X Y W).complex Γ) =>
    state_of_ports P Y W φ he (isRods_vcomp X Y W)
      (fun v => (P.vcomp X Y W).inMap (secondSummand v))
      (fun j => .inl (.inr j)) (fun j => .inr j)
      (fun j => ⟨_, hholeY.1 j, by simp only [Sum.elim_inl, Sum.elim_inr]
                                   norm_num
                                   exact right_mem_segment ℝ _ _⟩)
      (fun j => ⟨_, hholeY.2 j, by simp only [Sum.elim_inr]
                                   norm_num
                                   exact left_mem_segment ℝ _ _⟩) F t' w
  have hout := fun (F : Colouring (P.vcomp X Y W).complex Γ) =>
    state_of_ports P X W φ he (isRods_vcomp X Y W) (P.vcomp X Y W).outMap
      (fun j => .inl (.inl j)) (fun j => .inr j)
      (fun j => ⟨_, sitsAt_outer hφ hs false (fun j => linePoint P X W (.inl j))
        (fun j => stubAt X 0 0 j 0) (fun j => by simp [chart_linePoint, lineAt])
        (fun j => isLow_linePoint P X W _) (strictAnti_linePoint P X W).1
        (fun i j hij => by
          have := lineY_lt j.isLt (show (i : ℕ) < j from hij)
          simp [stubAt, inward]
          linarith)
        (fun r hr h0 => by
          simp only [Bool.false_eq_true, if_false] at h0
          obtain ⟨i, hi⟩ := ((isRods_vcomp X Y W).mem_iff r).1 hr
          rcases i with (i | i) | i <;> simp only [Sum.elim_inl, Sum.elim_inr] at hi <;>
            rw [mem_stub (by norm_num)] at hi <;> obtain ⟨h₀, h₁, h₂, h₃⟩ := hi
          · exact ⟨i, funext fun l => by fin_cases l <;> simp [stubAt, h₀, h₁, h0]⟩
          · linarith
          · linarith) j, by simp only [Sum.elim_inl]; exact left_mem_segment ℝ _ _⟩)
      (fun j => ⟨_, sitsAt_outer hφ hs true (fun j => linePoint P X W (.inr j))
        (fun j => stubAt W 0 0 j 2) (fun j => by simp [chart_linePoint, lineAt])
        (fun j => isLow_linePoint P X W _) (strictAnti_linePoint P X W).2
        (fun i j hij => by
          have := lineY_lt j.isLt (show (i : ℕ) < j from hij)
          simp [stubAt, inward]
          linarith)
        (fun r hr h0 => by
          simp at h0
          obtain ⟨i, hi⟩ := ((isRods_vcomp X Y W).mem_iff r).1 hr
          rcases i with (i | i) | i <;> simp only [Sum.elim_inl, Sum.elim_inr] at hi <;>
            rw [mem_stub (by norm_num)] at hi <;> obtain ⟨h₀, h₁, h₂, h₃⟩ := hi
          · linarith
          · linarith
          · exact ⟨i, funext fun l => by fin_cases l <;> simp [stubAt, h₀, h₁, h0]⟩) j,
        by simp only [Sum.elim_inr]; exact right_mem_segment ℝ _ _⟩) F d d'
  rw [Nat.card_congr (e.subtypeEquiv (q := fun col =>
    (((∀ j : Fin X.gens.length, col (.inl (.inl j)) = s j) ∧
        ∀ j : Fin Y.gens.length, col (.inl (.inr j)) = t j) ∧
      ((∀ j : Fin Y.gens.length, col (.inl (.inr j)) = t' j) ∧
        ∀ j : Fin W.gens.length, col (.inr j) = w j)) ∧
    (∀ j : Fin X.gens.length, col (.inl (.inl j)) = d j) ∧
      ∀ j : Fin W.gens.length, col (.inr j) = d' j)
    fun F => and_congr (and_congr (hsx F) (hsy F)) (hout F))]
  rw [card_le_one_solution (c₀ := Sum.elim (Sum.elim (fun j : Fin X.gens.length => s j)
    fun j : Fin Y.gens.length => t j) fun j : Fin W.gens.length => w j) fun col hcol => by
      funext i
      rcases i with (i | i) | i
      exacts [hcol.1.1.1 i, hcol.1.1.2 i, hcol.1.2.2 i]]
  simp only [Sum.elim_inl, Sum.elim_inr, implies_true, true_and, and_true, Fin.forall_iff,
    ← lineState_eq_iff P X W s w d d', eq_comm (a := lineState P X W s w)]
  by_cases hm : ∀ j < Y.gens.length, t j = t' j
  · rw [if_pos hm, coeff_lineVector]
    by_cases hd : lineState P X W d d' = lineState P X W s w
    · rw [if_pos hd, if_pos ⟨hm, hd⟩, Nat.cast_one]
    · rw [if_neg hd, if_neg (fun hh => hd hh.2), Nat.cast_zero]
  · rw [if_neg hm, if_neg (fun hh => hm hh.1), Nat.cast_zero]
    rfl

end FurtherTheory.DefectColours

end
