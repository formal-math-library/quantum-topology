import Canon.Lemmas.Anyon.TeleportAttempt
import Canon.Lemmas.Links.Proofs.Anyon.ProtocolCarries
import Canon.Lemmas.TensorCat.Measurement.PairOps
import Canon.Published.Anyon.Teleports

/-!
# Anyonic teleportation

Charge measurements move the state of an anyon across a pair in the vacuum.
`Published.Anyon.Teleports p P i` says so for one protocol `P`, which measures the two pairs of the
three anyons `a`, `a*`, `a`, and for the states of these and of further anyons on their left.
`TensorCat.Measurement.Teleports` says, by identities between morphisms, that there are such
protocols in both directions, for each row of further strands on the right; they may measure these
as well.

A protocol for the two pairs does the one exactly when it does the other, and both notions hold for
every simple object with its dual.

## Main results

* `Published.Links.Teleports.exists_phase`: the phase of the teleported state depends on the outcomes
  of the measurements only, not on the other anyons.
* `Published.Links.Teleports.teleports_iff`: the two notions agree for each protocol.
* `Published.Links.Teleports.measurement_teleports_iff`: they agree on the existence of protocols.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon AdaptiveProtocol
open TensorCat.Measurement (Carries Pairwise atFirst pairFirst blockFirst strands)

namespace Published.Links.Teleports

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] (p : UnitaryDual a)

/-- The projection for the charge `c` of the first or of the last two of the strands `a`, `a*`,
`a`. -/
noncomputable def proj : Bool → SimpleClass C → (a ⊗ (p.dual ⊗ a) ⟶ a ⊗ (p.dual ⊗ a))
  | true, c => atFirst (chargeProj c (a ⊗ p.dual)) a
  | false, c => a ◁ chargeProj c (p.dual ⊗ a)

/-- The strand `a` with a vacuum pair before or behind it. -/
noncomputable def pair : Bool → (a ⟶ a ⊗ (p.dual ⊗ a))
  | true => pairFirst p.unitPair a
  | false => (ρ_ a).inv ≫ a ◁ p.unitPair'

/-- The state `ψ` beside a pair. -/
theorem teleportState_eq (i : Bool) {t y : C} (ψ : t ⟶ y ⊗ a) :
    teleportState p i ψ = ψ ≫ y ◁ pair p i := by
  cases i <;> rfl

/-- A measurement acts by composition with a projection. -/
theorem teleportPairProj_eq {t y : C} : teleportPairProj p =
    fun i c (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) => φ ≫ y ◁ proj p i c := by
  funext i c φ
  cases i <;> rfl

/-- The pairs are normalised. -/
theorem pair_isometry (i : Bool) : pair p i ≫ dagger (pair p i) = 𝟙 a := by
  cases i
  · exact pairBehind_isometry p.unitPair'_isometry a
  · exact pairFirst_isometry p.unitPair_isometry a

/-- The projections are orthogonal projections. -/
theorem proj_self (i : Bool) (c : SimpleClass C) :
    dagger (proj p i c) = proj p i c ∧ proj p i c ≫ proj p i c = proj p i c := by
  cases i
  · exact ⟨by simp only [proj, IsUnitaryFusion.dagger_whiskerLeft, dagger_chargeProj],
      by simp only [proj, ← MonoidalCategory.whiskerLeft_comp, chargeProj_comp_self]⟩
  · exact ⟨by simp only [proj, TensorCat.Measurement.dagger_atFirst, dagger_chargeProj],
      by simp only [proj, TensorCat.Measurement.atFirst_comp, chargeProj_comp_self]⟩

variable [Fintype (SimpleClass C)] {P : AdaptiveProtocol Bool (SimpleClass C)} {i : Bool}

/-- A protocol which carries one pair to the other moves every state `ψ`, up to a phase that depends
neither on `ψ` nor on the other anyons `y`, but only on the outcomes. -/
theorem exists_phase (h : Carries (proj p) P.next (pair p i) (pair p !i)) :
    ∃ θ : List (SimpleClass C) → ℝ, ∀ (y t : C) [Simple t] (ψ : t ⟶ y ⊗ a), IsUnitState ψ →
      P.expectedSteps stateInner (teleportPairProj p) (teleportState p i ψ) < ⊤ ∧
      ∀ h, P.HaltsWith stateInner (teleportPairProj p) h (teleportState p i ψ) →
        P.finalState stateInner (teleportPairProj p) h (teleportState p i ψ) =
          Complex.exp (θ h * Complex.I) • teleportState p (!i) ψ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨c, hc⟩ := exists_factor_of_carries h
  refine ⟨fun h => (c h).arg, fun y t _ ψ hψ => ?_⟩
  have h2 : Carries (fun j c => y ◁ proj p j c) P.next (y ◁ pair p i) (y ◁ pair p !i) :=
    h.functor (tensorLeft y) fun f => (IsUnitaryFusion.dagger_whiskerLeft y f).symm
  obtain ⟨B, h3⟩ := arg_phase_of_carries h2
    (fun j c => ⟨by rw [IsUnitaryFusion.dagger_whiskerLeft, (proj_self p j c).1],
      by rw [← MonoidalCategory.whiskerLeft_comp, (proj_self p j c).2]⟩)
    (whiskerLeft_isometry (pair_isometry p i) y) (whiskerLeft_isometry (pair_isometry p !i) y)
    (c := c) fun r hr => by
      refine (congrArg (_ ≫ ·) (TensorCat.Measurement.history_functor (tensorLeft y) (proj p) r
        P.next)).trans ?_
      exact ((tensorLeft y).map_comp _ _).symm.trans
        ((congrArg (y ◁ ·) (hc r hr)).trans (MonoidalLinear.whiskerLeft_smul _ _ _))
  obtain ⟨-, h4, h5⟩ := h3 t ψ hψ
  rw [teleportPairProj_eq, teleportState_eq, teleportState_eq]
  exact ⟨h4.trans_lt ENNReal.coe_lt_top, h5⟩

/-- A protocol which carries one pair to the other teleports. -/
theorem teleports_of_carries (h : Carries (proj p) P.next (pair p i) (pair p !i)) :
    Published.Anyon.Teleports p P i :=
  exists_phase p h

omit [Fintype (SimpleClass C)] in
/-- If a protocol, started in one unit state `E` of a simple object, ends after finitely many
measurements on average, and always in a multiple of the state `F`, it carries `E` to `F`. -/
theorem carries_of_state {M O : Type*} [Fintype O] {t Y : C} [Simple t] {meas : M → O → (Y ⟶ Y)}
    (hm : ∀ m o, dagger (meas m o) = meas m o ∧ meas m o ≫ meas m o = meas m o)
    {P : AdaptiveProtocol M O} {E F : t ⟶ Y} (hE : stateNormSq E = 1)
    (hsteps : P.expectedSteps stateInner (fun m o (φ : t ⟶ Y) => φ ≫ meas m o) E < ⊤)
    (hfin : ∀ r, P.HaltsWith stateInner (fun m o (φ : t ⟶ Y) => φ ≫ meas m o) r E →
      ∃ c : ℂ, P.finalState stateInner (fun m o (φ : t ⟶ Y) => φ ≫ meas m o) r E = c • F) :
    Carries meas P.next E F := by
  have hact : ∀ (m : M) (o : O) (z : ℂ) (w : t ⟶ Y), (z • w) ≫ meas m o = z • (w ≫ meas m o) :=
    fun m o z w => Linear.smul_comp _ _ _ _ _ _
  have hproj : ∀ (m : M) (o : O) (w : t ⟶ Y), (stateInner w (w ≫ meas m o)).re =
      stateNormSq (w ≫ meas m o) := fun m o w => re_stateInner_comp_projection w (hm m o)
  have hα : ∀ k, 0 ≤ notHaltedWeight stateNormSq (fun m o (φ : t ⟶ Y) => φ ≫ meas m o) P k E :=
    fun k => Finset.sum_nonneg fun f _ => by split_ifs <;> simp [stateNormSq_nonneg]
  refine ⟨fun r hr => ?_, fun k => notHaltedWeight stateNormSq _ P k E,
    (P.expectedSteps stateInner (fun m o (φ : t ⟶ Y) => φ ≫ meas m o) E).toReal, hα, fun N => ?_,
    fun k => comp_alive_eq_notHaltedWeight meas k P E⟩
  · rw [← applyHistory_comp meas r P E]
    by_cases h0 : applyHistory (fun m o (φ : t ⟶ Y) => φ ≫ meas m o) P r E = 0
    · exact ⟨0, by rw [h0, zero_smul]⟩
    have hpos := (stateNormSq_nonneg _).lt_of_ne fun h => h0 ((stateNormSq_eq_zero_iff _).1 h.symm)
    obtain ⟨c, hc⟩ := hfin r ⟨ProtocolCarries.next_eq_none_of_halted r _ hr, by
      rwa [probability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff stateNormSq_smul hact hproj
        r P E hE]⟩
    rw [finalState_eq stateNormSq_nonneg stateNormSq_eq_zero_iff stateNormSq_smul hact hproj
      r P E hE hpos, Complex.ofReal_inv, inv_smul_eq_iff₀
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'), smul_smul] at hc
    exact ⟨_, hc⟩
  · rw [← ENNReal.ofReal_le_iff_le_toReal hsteps.ne, ENNReal.ofReal_sum_of_nonneg fun k _ => hα k,
      expectedSteps_eq_tsum]
    simp only [notHaltedProbability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff stateNormSq_smul
      hact hproj P _ hE]
    exact ENNReal.sum_le_tsum _

/-- A protocol which teleports carries one pair to the other. -/
theorem carries_of_teleports (h : Published.Anyon.Teleports p P i) :
    Carries (proj p) P.next (pair p i) (pair p !i) := by
  obtain ⟨θ, h⟩ := h
  have hu : (λ_ a).inv ≫ dagger (λ_ a).inv = 𝟙 a := by
    rw [IsUnitaryFusion.dagger_leftUnitor_inv, Iso.inv_hom_id]
  have hψ : IsUnitState (λ_ a).inv := stateNormSq_eq_of_comp_dagger (by simpa using hu)
  obtain ⟨h1, h2⟩ := h (𝟙_ C) a (λ_ a).inv hψ
  rw [teleportPairProj_eq, teleportState_eq] at h1
  rw [teleportPairProj_eq, teleportState_eq, teleportState_eq] at h2
  have h3 := carries_of_state (meas := fun j c => 𝟙_ C ◁ proj p j c)
    (fun j c => ⟨by rw [IsUnitaryFusion.dagger_whiskerLeft, (proj_self p j c).1],
      by rw [← MonoidalCategory.whiskerLeft_comp, (proj_self p j c).2]⟩)
    ((stateNormSq_comp_isometry _ (whiskerLeft_isometry (pair_isometry p i) _)).trans hψ) h1
    fun r hr => ⟨_, h2 r hr⟩
  have h4 := h3.map id (λ_ _).hom (by
    rw [IsUnitaryFusion.dagger_leftUnitor, Iso.hom_inv_id]) (meas' := proj p)
    fun j c => (leftUnitor_naturality _).symm
  simpa using h4

omit [DaggerCategory C] [IsCStarFusion C] [Fintype (SimpleClass C)] in
/-- The charge measurements of two neighbouring strands. -/
noncomputable abbrev charges (x y : C) (c : SimpleClass C) : x ⊗ y ⟶ x ⊗ y := chargeProj c (x ⊗ y)

/-- The charge measurement of the first or of the last two of the strands `a`, `a*`, `a` in front of
the strands `l`. -/
noncomputable def rowProj (l : List C) : Bool → SimpleClass C →
    (strands (a :: p.dual :: a :: l) ⟶ strands (a :: p.dual :: a :: l))
  | true, c => atFirst (chargeProj c (a ⊗ p.dual)) (strands (a :: l))
  | false, c => a ◁ atFirst (chargeProj c (p.dual ⊗ a)) (strands l)

/-- The strands `a`, `l` with a vacuum pair before or behind the strand `a`. -/
noncomputable def rowPair (l : List C) :
    Bool → (strands (a :: l) ⟶ strands (a :: p.dual :: a :: l))
  | true => pairFirst p.unitPair (strands (a :: l))
  | false => a ◁ pairFirst p.unitPair' (strands l)

/-- A protocol for three strands, with further strands behind them. -/
theorem carries_row (h : Carries (proj p) P.next (pair p i) (pair p !i)) (l : List C) :
    Carries (rowProj p l) P.next (rowPair p l i) (rowPair p l !i) := by
  have e : ∀ j, rowPair p l j = blockFirst (pair p j) (strands l) := fun j => by
    cases j
    · exact TensorCat.Measurement.whiskerLeft_pairFirst_eq_blockFirst _ _ _
    · exact TensorCat.Measurement.pairFirst_eq_blockFirst _ _ _
  have h' := h.block (strands l) id (meas' := rowProj p l) fun j c => by
    have h := TensorCat.Measurement.blockFirst_id_comp (P := charges (C := C)) a p.dual a
      (strands l) c
    cases j
    exacts [h.1, h.2]
  rw [e, e]
  simpa using h'

/-- **Teleportation by one protocol.** A protocol teleports exactly when, in each row that begins
with the strands `a`, `a*`, `a`, it carries the vacuum pair `i` to the other one. -/
theorem teleports_iff : Published.Anyon.Teleports p P i ↔
    ∀ l : List C, Carries (rowProj p l) P.next (rowPair p l i) (rowPair p l !i) := by
  refine ⟨fun h l => carries_row p (carries_of_teleports p h) l, fun h => teleports_of_carries p ?_⟩
  have hJ : (ρ_ a).inv ≫ dagger (ρ_ a).inv = 𝟙 a := by
    rw [IsUnitaryFusion.dagger_rightUnitor_inv, Iso.inv_hom_id]
  have h1 := ((h []).precomp (ρ_ a).inv hJ).map id (a ◁ p.dual ◁ (ρ_ a).hom) (by
    simp only [IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_rightUnitor,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id])
    (meas' := proj p) fun j c => by
      cases j
      · simp only [rowProj, proj, atFirst]
        monoidal
      · exact TensorCat.Measurement.atFirst_naturality _ _
  have e : ∀ j, ((ρ_ a).inv ≫ rowPair p [] j) ≫ a ◁ p.dual ◁ (ρ_ a).hom = pair p j := by
    intro j
    cases j <;> simp only [rowPair, pair, pairFirst] <;> monoidal
  rw [e, e] at h1
  simpa using h1

omit [Fintype (SimpleClass C)] in
/-- The projection for the vacuum is that onto the pair. -/
theorem proj_unit (i : Bool) :
    proj p i (SimpleClass.unit ℂ C) = dagger (pair p i) ≫ pair p i := by
  cases i
  · have : Simple p.dual := by
      let _ := p.exactPairing
      let _ := p.dualPairing
      exact IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
    exact (congrArg _ (chargeProj_unit_eq p.dualPairing p.unitPair'_isometry)).trans
      (dagger_pairBehind_comp p.unitPair' a).symm
  · exact atFirst_chargeProj_unit p

omit [Fintype (SimpleClass C)] in
/-- The overlap of the two pairs. -/
theorem pair_overlap (i : Bool) :
    pair p i ≫ dagger (pair p !i) = ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 a := by
  have h : pair p true ≫ dagger (pair p false) = ((p.dim⁻¹ : ℝ) : ℂ) • 𝟙 a :=
    (pairFirst_comp_dagger_pairBehind p.unitPair p.unitPair').trans p.unitPair_snake
  cases i
  · have h1 := congrArg dagger h
    rwa [dagger_comp, dagger_dagger, dagger_smul, dagger_id, Complex.conj_ofReal] at h1
  · exact h

attribute [local instance] homNormedAddCommGroup homInnerProductSpace

/-- Forced measurement teleports: the two pairs are measured in turn until the second one is in the
vacuum. -/
theorem exists_teleports (i : Bool) : ∃ P, Published.Anyon.Teleports p P i := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have hsum : ∀ j, ∑ c, proj p j c = 𝟙 _ := fun j => by
    cases j
    · simp only [proj, ← CategoryTheory.whiskerLeft_sum, sum_chargeProj,
        MonoidalCategory.whiskerLeft_id]
    · simp only [proj, atFirst, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        ← CategoryTheory.sum_whiskerRight, sum_chargeProj, id_whiskerRight, Category.id_comp,
        Iso.inv_hom_id]
  have hfix : pair p (!i) ≫ proj p (!i) (SimpleClass.unit ℂ C) = pair p !i := by
    rw [proj_unit, ← Category.assoc, pair_isometry, Category.id_comp]
  have h := TensorCat.Measurement.carries_alternate (p := fun j : Fin 2 => proj p (![i, !i] j))
    (z₀ := SimpleClass.unit ℂ C) (u := pair p i) (v₀ := pair p !i)
    ⟨fun j c => (proj_self p _ c).1, fun j c => (proj_self p _ c).2, fun j => hsum _⟩
    (mem_reachSpace_of_comp_dagger' (P := fun j : Fin 2 => proj p (![i, !i] j)) hfix (j := 0)
      (proj_unit p i) (by simp [p.dim_pos.ne']) (pair_overlap p i))
    fun x => ⟨_, (congrArg (x ≫ ·) (proj_unit p !i)).trans (comp_dagger_comp_self _ x)⟩
  have h' := h.map ![i, !i] (𝟙 _) (by simp [dagger_id]) (meas' := proj p) fun j c => by simp
  exact ⟨⟨_⟩, teleports_of_carries p (by simpa using h')⟩

variable [BraidedCategory C]

omit [Fintype (SimpleClass C)] in
/-- The measurements of two of three strands are pairwise measurements. -/
theorem pairwise_rowProj (l : List C) : ∀ j,
    Pairwise charges (a :: p.dual :: a :: l) (rowProj p l j)
  | true => .head a p.dual (a :: l)
  | false => .cons a (.head p.dual a l)

/-- A protocol which teleports carries the vacuum pair of each row by pairwise measurements. -/
theorem carried_row (h : Published.Anyon.Teleports p P i) (l : List C) :
    TensorCat.Measurement.Carried charges (a :: p.dual :: a :: l) (rowPair p l i)
      (rowPair p l !i) := by
  have h1 := ((teleports_iff p).1 h l).map
    (fun j => (⟨rowProj p l j, pairwise_rowProj p l j⟩ : {q // Pairwise charges _ q}))
    (𝟙 _) (by simp [dagger_id]) (meas' := fun q => q.1) fun j c => by simp
  exact ⟨_, by simpa using h1⟩

/-- **Teleportation.** The strands `a`, `a*`, `a` can be teleported in both directions exactly when
there is a protocol for each direction. Both always hold, by forced measurement. -/
theorem measurement_teleports_iff :
    TensorCat.Measurement.Teleports charges p.unitPair p.unitPair' ↔
      ∀ i, ∃ P, Published.Anyon.Teleports p P i :=
  ⟨fun _ => exists_teleports p, fun h l =>
    ⟨carried_row p (h true).choose_spec l, carried_row p (h false).choose_spec l⟩⟩

end Published.Links.Teleports
