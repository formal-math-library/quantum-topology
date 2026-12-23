/-
Open strings of the toric code and of the semions.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.SignSteps
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.OpenString

/-!
# Open strings of the toric code and of the semions

The labels `1` and `-1` of the toric code and of the semion theory are the values of `σᶻ` on an
edge. In both theories an open string with the label `-1` flips the labels of the edges along which
it runs, those at its two ends included, and changes no other label. In the toric code it is the
product of the `σˣ` of these edges; for the semions there is a phase as well.

## Main results

* `FurtherNotions.WalkerWang.SurfaceString.exists_op_single`: the value on an admissible configuration.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.SignModel

open scoped ComplexOrder

/-- A product of matrices with non-negative entries has non-negative entries. -/
theorem list_prod_apply_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {l : List (Matrix ι ι ℂ)}
    (h : ∀ K ∈ l, ∀ i j, 0 ≤ K i j) (i j : ι) : 0 ≤ l.prod i j := by
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil, Matrix.one_apply]
    split_ifs
    exacts [zero_le_one, le_rfl]
  | cons K l ih =>
    rw [List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h K (List.mem_cons_self ..) i k)
      (ih (fun K' hK' => h K' (List.mem_cons_of_mem _ hK')) k)

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}

/-- The slides of the toric code have non-negative entries. -/
theorem slideMatrix_toric_nonneg (s : ℤˣ) (d : D) (Y X) :
    0 ≤ (signTheory false).slideMatrix Γ b s d Y X := by
  have hsqrt : ∀ x : ℝ, (0 : ℂ) ≤ ((Real.sqrt x : ℝ) : ℂ) := fun x =>
    Complex.zero_le_real.2 (Real.sqrt_nonneg x)
  have hF : ∀ a b c u l r, (signTheory false).F a b c u l r = 1 := fun _ _ _ _ _ _ => rfl
  unfold slideMatrix
  split_ifs <;>
  · simp only [hF, star_one, mul_one, Matrix.sum_apply, Matrix.single_apply]
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    exacts [by first | exact hsqrt _ | exact zero_le_one, le_rfl]

/-- The swings of the toric code have non-negative entries. -/
theorem crossMatrix_toric_nonneg (s : ℤˣ) (d : D) (top back : Bool) (j' j) :
    0 ≤ (signTheory false).crossMatrix (signBraiding false) Γ b s d top back j' j := by
  unfold crossMatrix
  split_ifs <;>
  · simp only [signBraiding_R, topologicalSpin_signBraiding, signPhase, cond_false, star_one,
      mul_one, Matrix.sum_apply, Matrix.single_apply]
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    exacts [zero_le_one, le_rfl]

/-- A junction is determined by the string and the old label. -/
theorem eq_of_junctionOld_eq {w o : Bool} {j j' : Σ a b c, (signTheory w).V a b c} (h₁ : j.1 = j'.1)
    (h₂ : junctionOld o j = junctionOld o j') : j = j' := by
  refine sign_state_ext w h₁ ?_
  obtain ⟨a, x, y, ⟨h⟩⟩ := j
  obtain ⟨a', x', y', ⟨h'⟩⟩ := j'
  cases o
  · dsimp only [junctionOld, cond_false] at h₁ h₂
    subst h₁ h₂
    exact mul_left_cancel (h.trans h'.symm)
  · exact h₂

/-- The new label at a junction is the product of the string and the old label. -/
theorem junctionNew_eq_mul {w : Bool} (o : Bool) (j : Σ a b c, (signTheory w).V a b c) :
    junctionNew o j = j.1 * junctionOld o j := by
  obtain ⟨a, x, y, ⟨h⟩⟩ := j
  cases o
  · dsimp only [junctionOld, junctionNew, cond_false]
    rw [← h, ← mul_assoc, Int.units_mul_self, one_mul]
  · exact h.symm

/-- Each string and each old label have a junction. -/
theorem exists_junctionOld_eq (w o : Bool) (s x : ℤˣ) :
    ∃ j : Σ a b c, (signTheory w).V a b c, j.1 = s ∧ x = junctionOld o j := by
  cases o
  · have h : s * (s * x) = x := by rw [← mul_assoc, Int.units_mul_self, one_mul]
    exact ⟨⟨s, s * x, x, ⟨h⟩⟩, rfl, rfl⟩
  · exact ⟨⟨s, x, s * x, ⟨rfl⟩⟩, rfl, rfl⟩

omit [DecidableEq D] in
/-- The label of an edge is the same in both directions. -/
theorem dartLabel_dir_edge {w : Bool} (c : (x : E ⊕ V) → (signTheory w).SiteBasis Γ x) (d : D) :
    (signTheory w).dartLabel Γ c (b.1 (Γ.edge d)) = (signTheory w).dartLabel Γ c d := by
  rcases (Γ.edge_eq_iff d _).1 (b.2.1 (Γ.edge d)).symm with h | h
  · rw [h]
  · rw [h, dartLabel_flip]
    exact Int.units_inv_eq_self _

/-- A configuration is determined by its labels. -/
theorem config_ext {w : Bool} {c c' : (x : E ⊕ V) → (signTheory w).SiteBasis Γ x}
    (h : ∀ e, (signTheory w).dartLabel Γ c (b.1 e) = (signTheory w).dartLabel Γ c' (b.1 e)) :
    c = c' := by
  have hn : ∀ (c : (x : E ⊕ V) → (signTheory w).SiteBasis Γ x) v, c (Sum.inr v) = none := by
    intro c v
    rcases h : c (Sum.inr v) with _ | ⟨⟨x, y, z, i⟩, hx⟩
    · rfl
    · exact absurd hx (not_lt.2 (Fintype.card_le_one_iff_subsingleton.2
        ⟨fun i j => Subsingleton.elim (α := PLift _) i j⟩))
  exact localConfig_injective b.2 (funext fun v =>
    Prod.ext (funext fun d => h _) ((hn c v).trans (hn c' v).symm))

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The transfer matrix of a string of the toric code has non-negative entries. -/
theorem stringTransfer_toric_nonneg (L : Γ.PlaquetteSystem P) (p : P) (m : ℕ) (s : ℤˣ) (Y X) :
    0 ≤ stringTransfer (signBraiding false) b L p m s Y X := by
  refine list_prod_apply_nonneg (fun K hK => ?_) Y X
  rw [List.mem_reverse, List.mem_ofFn] at hK
  obtain ⟨i, rfl⟩ := hK
  intro Y X
  rw [liftAt, Matrix.of_apply]
  split_ifs
  · refine list_prod_apply_nonneg (fun K hK => ?_) _ _
    rw [List.mem_reverse, List.mem_map] at hK
    obtain ⟨d | ⟨d, top, back⟩, -, rfl⟩ := hK
    · exact slideMatrix_toric_nonneg s d
    · intro Y X
      rw [localStep, Matrix.of_apply]
      split_ifs
      exacts [crossMatrix_toric_nonneg s d top back _ _, le_rfl]
  · exact le_rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Between the states of two configurations a non-zero entry of the transfer matrix of a string
with label `s` multiplies the labels along the string by `s`. -/
theorem dartLabel_eq_mul_of_stringTransfer_ne_zero {w : Bool} {L : Γ.PlaquetteSystem P} {p : P}
    {m : ℕ} (hm0 : 0 < m) (hm : m < L.visitCount p) {s : ℤˣ}
    {c c' : (x : E ⊕ V) → (signTheory w).SiteBasis Γ x}
    {X' X : stringVertices L p m → Σ a b c, (signTheory w).V a b c} (hX : AreStates b L p m c X)
    (hX' : AreStates b L p m c' X') {ψ' ψ : Σ a b c, (signTheory w).V a b c}
    (h : stringTransfer (signBraiding w) b L p m s (X', ψ') (X, ψ) ≠ 0) {i : ℕ} (hi : i ≤ m) :
    (signTheory w).dartLabel Γ c' (b.1 (Γ.edge (L.entryPoint p i).1)) =
      s * (signTheory w).dartLabel Γ c (b.1 (Γ.edge (L.entryPoint p i).1)) := by
  obtain ⟨g, -, -, hg⟩ := exists_of_stringTransfer_ne_zero hm h
  have hlab : ∀ {c X}, AreStates b L p m c X → ∀ (i : Fin m) d,
      Γ.vert d = Γ.vert (L.entryPoint p i).1 → (signTheory w).dartLabel Γ c (b.1 (Γ.edge d)) =
        stateLabel Γ b.1 (X ⟨_, vert_mem_stringVertices i.isLt⟩) d := fun hX i d hd =>
    (congrFun (congrArg Prod.fst (hX ⟨_, vert_mem_stringVertices i.isLt⟩)) ⟨d, hd⟩).symm
  rcases hi.lt_or_eq with hi | rfl
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := labels_of_visitMatrix_ne_zero L.trivalent
      (L.entryPoint_mem_loop p i) (L.entryPoint_side p i) (hg ⟨i, hi⟩)
    rw [hlab hX' ⟨i, hi⟩ _ rfl, h3, junctionNew_eq_mul, h1, hlab hX ⟨i, hi⟩ _ rfl, h2]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨-, h1, h2, h3⟩ := labels_of_visitMatrix_ne_zero L.trivalent
      (L.entryPoint_mem_loop p k) (L.entryPoint_side p k) (hg (Fin.last k))
    have hv := L.vert_exitPoint (L.entryPoint_side p k)
    rw [← edge_exitPoint_eq, hlab hX' (Fin.last k) _ hv, h2, junctionNew_eq_mul, h1,
      hlab hX (Fin.last k) _ hv, h3]

/-- **Open strings of the toric code and of the semions.** On a configuration that is admissible at
its vertices an open string multiplies the labels of the edges along which it runs by its own label,
and changes nothing else. There is a phase, which is one for the toric code. -/
theorem SurfaceString.exists_op_single (w : Bool) {L : PlaquetteCurves Γ P} (C : SurfaceString L)
    (hC : C.stop ≠ C.curves.start none) (b : {dir : E → D // Γ.IsBranching dir}) (s : ℤˣ)
    {c : (x : E ⊕ V) → (signTheory w).SiteBasis Γ x}
    (hc : ∀ v ∈ C.vertices, (signTheory w).IsAdmissibleAt Γ b.1 c v) :
    ∃ (c' : (x : E ⊕ V) → (signTheory w).SiteBasis Γ x) (z : ℂ), ‖z‖ = 1 ∧ (w = false → z = 1) ∧
      (∀ d, (signTheory w).dartLabel Γ c' d =
        if ∃ x ∈ C.stop :: C.points, x.2.1 = false ∧ Γ.edge x.1 = Γ.edge d then
          s * (signTheory w).dartLabel Γ c d else (signTheory w).dartLabel Γ c d) ∧
      C.op (signTheory w) (signBraiding w) b s (EuclideanSpace.single c 1) =
        z • EuclideanSpace.single c' 1 := by
  classical
  obtain ⟨m, hm0, hm, h⟩ := C.exists_entryPoint_eq_stop hC
  have hΓ := C.system.trivalent
  rw [SurfaceString.vertices_eq hC hm h] at hc
  -- the states of the configuration, and the junction at the start
  choose X hX using fun v : stringVertices C.system none m =>
    (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c v.1).1 (hc v.1 v.2)
  replace hX : AreStates b C.system none m c X := fun v => (hX v).symm
  obtain ⟨ψ, hψ, hψ'⟩ := exists_junctionOld_eq w (entryAlong Γ b C.system (C.system.start none)) s
    ((signTheory w).dartLabel Γ c (b.1 (Γ.edge (C.system.start none).1)))
  set K := stringTransfer (signBraiding w) b C.system none m s
  -- some entry of their column is not zero
  have hcol := conjTranspose_mul_stringTransfer (B := signBraiding w) hm hX hψ hψ' (X, ψ)
  rw [if_pos rfl, Matrix.mul_apply] at hcol
  obtain ⟨⟨X₁, ψ₁⟩, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hcol.trans_ne one_ne_zero)
  replace h1 := right_ne_zero_of_mul h1
  obtain ⟨c₁, hoff₁, hX₁, -, -⟩ := exists_agreeOff_of_stringTransfer_ne_zero hm hX h1
  have hlab : ∀ {c' X' ψ' X₂ ψ₂}, AgreeOff b C.system none m c' c →
      AreStates b C.system none m c' X' → AreStates b C.system none m c X₂ →
      K (X', ψ') (X₂, ψ₂) ≠ 0 → ∀ e, (signTheory w).dartLabel Γ c' (b.1 e) =
        if ∃ i ≤ m, Γ.edge (C.system.entryPoint none i).1 = e then
          s * (signTheory w).dartLabel Γ c (b.1 e) else (signTheory w).dartLabel Γ c (b.1 e) := by
    intro c' X' ψ' X₂ ψ₂ hoff hX' hX₂ hne e
    split_ifs with he
    · obtain ⟨i, hi, rfl⟩ := he
      exact dartLabel_eq_mul_of_stringTransfer_ne_zero hm0 hm hX₂ hX' hne hi
    · push Not at he
      exact hoff.1 e he
  -- it is the only one, as it fixes all labels
  have hstate : ∀ {c' : (x : E ⊕ V) → (signTheory w).SiteBasis Γ x} {X' X''},
      AreStates b C.system none m c' X' →
      AreStates b C.system none m c' X'' → X' = X'' := fun h h' => funext fun v =>
    stateConfig_injective b.2 hΓ v.1 ((h v).trans (h' v).symm)
  have huniq : ∀ {c' X' ψ' X₂ ψ₂}, AgreeOff b C.system none m c' c →
      AreStates b C.system none m c' X' → AreStates b C.system none m c X₂ →
      K (X', ψ') (X₂, ψ₂) ≠ 0 → c' = c₁ ∧ (X', ψ') = (X₁, ψ₁) ∧ (X₂, ψ₂) = (X, ψ) := by
    intro c' X' ψ' X₂ ψ₂ hoff hX' hX₂ hne
    obtain rfl : c' = c₁ := config_ext (b := b) fun e => by
      rw [hlab hoff hX' hX₂ hne, hlab hoff₁ hX₁ hX h1]
    obtain rfl := hstate hX' hX₁
    obtain rfl := hstate hX₂ hX
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := labels_of_stringTransfer_ne_zero hm0 hm hX hne
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := labels_of_stringTransfer_ne_zero hm0 hm hX h1
    exact ⟨rfl, congrArg _ (eq_of_junctionOld_eq (a3.trans b3.symm) (a4.symm.trans b4)),
      congrArg _ (eq_of_junctionOld_eq (a1.trans b1.symm) (a2.symm.trans b2))⟩
  have hnorm : ‖K (X₁, ψ₁) (X, ψ)‖ = 1 := by
    rw [Finset.sum_eq_single (X₁, ψ₁) (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ _) h),
      Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul'] at hcol
    · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast hcol)
    · by_contra hne
      replace hne := right_ne_zero_of_mul hne
      obtain ⟨c', hoff', hX', -, -⟩ := exists_agreeOff_of_stringTransfer_ne_zero hm hX hne
      exact hz (huniq hoff' hX' hX hne).2.1
  refine ⟨c₁, K (X₁, ψ₁) (X, ψ), hnorm, ?_, fun d => ?_, PiLp.ext fun c' => ?_⟩
  · rintro rfl
    have h0 : 0 ≤ K (X₁, ψ₁) (X, ψ) := stringTransfer_toric_nonneg _ none m s _ _
    rw [Complex.eq_coe_norm_of_nonneg h0, hnorm, Complex.ofReal_one]
  · simp only [SurfaceString.exists_edge_eq_iff hC hm h]
    have := hlab hoff₁ hX₁ hX h1 (Γ.edge d)
    rwa [dartLabel_dir_edge, dartLabel_dir_edge] at this
  · rw [C.op_eq_tensorNetwork _ _ b hC hm0 hm h, tensorNetwork_stringTensor hm0 hm,
      EuclideanSpace.single, ← PiLp.toLp_single, Matrix.toEuclideanCLM_toLp,
      Matrix.mulVec_single_one]
    simp only [← sum_stringTransfer hm, forall_isStateAt_iff_areStates, Matrix.col_apply,
      Matrix.of_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hcc : c' = c₁
    · subst hcc
      have hother : ∀ X' X₂ ψ' ψ₂, AreStates b C.system none m c' X' →
          AreStates b C.system none m c X₂ → ¬ ((X', ψ') = (X₁, ψ₁) ∧ (X₂, ψ₂) = (X, ψ)) →
          K (X', ψ') (X₂, ψ₂) = 0 := fun X' X₂ ψ' ψ₂ h1 h2 hne => by
        by_contra h0
        exact hne (huniq hoff₁ h1 h2 h0).2
      rw [if_pos hoff₁, if_pos rfl, Finset.sum_eq_single X₁ (fun X' _ hne => ?_) (by simp),
        Finset.sum_eq_single X (fun X₂ _ hne => ?_) (by simp), if_pos ⟨hX₁, hX⟩,
        Finset.sum_eq_single ψ₁ (fun ψ' _ hne => ?_) (by simp),
        Finset.sum_eq_single ψ (fun ψ₂ _ hne => ?_) (by simp)]
      · exact hother _ _ _ _ hX₁ hX fun h => hne (congrArg Prod.snd h.2)
      · exact Finset.sum_eq_zero fun ψ₂ _ =>
          hother _ _ _ _ hX₁ hX fun h => hne (congrArg Prod.snd h.1)
      · exact if_neg fun h => hne (hstate h.2 hX)
      · exact Finset.sum_eq_zero fun X₂ _ => if_neg fun h => hne (hstate h.1 hX₁)
    · rw [if_neg hcc]
      split_ifs with hoff
      · refine Finset.sum_eq_zero fun X' _ => Finset.sum_eq_zero fun X₂ _ => ?_
        split_ifs with hst
        · refine Finset.sum_eq_zero fun ψ' _ => Finset.sum_eq_zero fun ψ₂ _ => ?_
          by_contra hne
          exact hcc (huniq hoff hst.1 hst.2 hne).1
        · rfl
      · rfl

end FurtherNotions.WalkerWang
