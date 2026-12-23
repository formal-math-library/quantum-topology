import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.LatticeConjectures.Modular.PassPoint
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.PassNorm
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.LoopWalk
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.StepColumns

/-!
# A vacuum string along a curve

Every step of a string with the vacuum as label keeps the states of the vertices and takes the unit
junction at one position to that at the next, with the coefficient one. So the string does nothing
to a configuration that is admissible along its curve.

## Main results

* `LatticeConjectures.Modular.isColumn_vacuum_walk`: a walk of the vacuum string.
* `LatticeConjectures.Modular.loopOp_one_apply`: the vacuum string does nothing to an admissible
  vector.
-/

-- the states and pairs of junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {T : FusionTheory M} (B : T.Braiding)

section Pass

/-- The exchange of the vacuum with a label is trivial, in either sense. -/
theorem crossingCoeff_one (above : Bool) (x : M) :
    crossingCoeff B above T.one x x (T.unitR x) (T.unitL x) = 1 := by
  cases above
  · simp [crossingCoeff, Matrix.conjTranspose_apply, B.R_vacuum_right]
  · simp [crossingCoeff, B.R_vacuum_left]

/-- The vacuum string passes its start without a phase. -/
theorem passCoeff_one (above : Bool) (x : M) :
    passCoeff B above (T.unitR x) (T.unitR x) (T.unitR x) (T.unitR x) = 1 := by
  rw [passCoeff_eq, Fintype.sum_eq_single (T.unitL x) fun g hg => absurd (T.unitL_unique x g) hg,
    Fintype.sum_eq_single (T.unitL x) fun g hg => absurd (T.unitL_unique x g) hg,
    crossingCoeff_one, T.F_vacuum_left]
  simp

/-- The passage of the vacuum string past its start keeps both junctions. -/
theorem isColumn_passMatrix_one (down above : Bool) (x : M) :
    IsColumn (passMatrix T B T.one down above) (T.unitJunction x, T.unitJunction x)
      (T.unitJunction x, T.unitJunction x) 1 := by
  intro z
  split_ifs with hz
  · subst hz
    cases down
    · exact (passMatrix_forward above (T.unitR x) (T.unitR x) (T.unitR x) (T.unitR x)).trans
        (passCoeff_one B above x)
    · refine (passMatrix_backward above (T.unitR x) (T.unitR x) (T.unitR x) (T.unitR x)).trans ?_
      rw [passCoeff_one, div_self (mul_pos (T.qdim_pos x) (T.qdim_pos x)).ne']
      simp
  · by_contra hne
    obtain ⟨U, X, W, X', ψ, ψ₀, ψ', ψ₀', rfl, h⟩ := exists_of_passMatrix_ne_zero hne
    cases down
    · simp only [cond_false, unitJunction] at h hz
      cases h
      obtain rfl := T.vacuum_left _ _ ψ'
      exact hz (by rw [T.unitR_unique _ ψ', T.unitR_unique _ ψ₀'])
    · simp only [cond_true, unitJunction] at h hz
      cases h
      obtain rfl := T.vacuum_left _ _ ψ
      exact hz (by rw [T.unitR_unique _ ψ, T.unitR_unique _ ψ₀])

end Pass

section Walk

variable {Γ : CombinatorialMapB D V E F} (b : {dir : E → D // Γ.IsBranching dir})

variable (T) in
/-- The junction of the vacuum string at the position `q` on an edge with the label `x`. -/
def vacuumEnd (q : D × Bool) (x : M) : Σ a b c, T.V a b c :=
  if PointedLift.leftSide Γ b.1 q.1 = q.2 then T.unitJunction x else ⟨x, T.one, x, T.unitL x⟩

/-- Every label is that of a dart in some state. -/
theorem exists_stateLabel_eq (d : D) (x : M) :
    ∃ y : Σ a b c, T.V a b c, stateLabel Γ b.1 y d = x := by
  unfold stateLabel
  split_ifs
  exacts [⟨T.unitJunction x, rfl⟩, ⟨⟨x, T.one, x, T.unitL x⟩, rfl⟩, ⟨T.unitJunction x, rfl⟩,
    ⟨T.unitJunction x, rfl⟩, ⟨⟨x, T.one, x, T.unitL x⟩, rfl⟩]

/-- A swing of the vacuum string takes the unit to the unit. -/
theorem isColumn_crossMatrix_one (d : D) (top back : Bool) (x : M) :
    IsColumn (T.crossMatrix B Γ b T.one d top back) (vacuumEnd T b (d, false) x)
      (vacuumEnd T b (d, true) x) 1 := by
  intro z
  obtain ⟨y, rfl⟩ := exists_stateLabel_eq (T := T) b d x
  have h := localStep_inr_vacuum (B := B) (b := b) d top back y (y, z)
  simpa [localStep, vacJunction, vacuumEnd, PointedLift.leftSide] using h

variable [DecidableEq V] {P : Type*} (L : PlaquetteCurves Γ P) (p : P)
  {lab : E → M} {X : L.plaquetteVertices p → Σ a b c, T.V a b c}

/-- **A walk of the vacuum string.** It takes the unit at one end to that at the other and changes
nothing else. -/
theorem isColumn_vacuum_walk [DecidableEq E] {S : E → Prop} {e₀ : E}
    (hX : ∀ (w : L.plaquetteVertices p) d, Γ.vert d = w →
      stateLabel Γ b.1 (X w) d = lab (Γ.edge d)) {q q' : D × Bool} {l : List (LoopStep D)}
    (h : PointedLift.IsWalk Γ b.1 e₀ S q l q')
    (hl : ∀ d, Sum.inl (Sum.inl d) ∈ l → Γ.vert d ∈ L.plaquetteVertices p) :
    IsColumn ((l.map (L.stepMatrix T B b p T.one)).reverse.prod)
      (X, (vacuumEnd T b q (lab (Γ.edge q.1)), T.unitJunction (lab e₀)))
      (X, (vacuumEnd T b q' (lab (Γ.edge q'.1)), T.unitJunction (lab e₀))) 1 := by
  have hleft : ∀ d, vacuumEnd T b (d, PointedLift.leftSide Γ b.1 d) (lab (Γ.edge d)) =
      T.unitJunction (lab (Γ.edge d)) := fun d => if_pos rfl
  have key : ∀ {a : LoopStep D} {l : List (LoopStep D)} {i j k},
      IsColumn (L.stepMatrix T B b p T.one a) i j 1 →
      IsColumn ((l.map (L.stepMatrix T B b p T.one)).reverse.prod) j k 1 →
      IsColumn (((a :: l).map (L.stepMatrix T B b p T.one)).reverse.prod) i k 1 :=
    fun h h' => by simpa using IsColumn.prod_cons _ h h'
  induction h with
  | nil q => exact IsColumn.one _
  | @slide d l q h ih =>
    refine key ?_ (ih fun d hd => hl d (List.mem_cons_of_mem _ hd))
    have hv := hl d List.mem_cons_self
    have hs := slideMatrix_vacuum (b := b) L.trivalent B d (X ⟨_, hv⟩)
    have hd : ∀ (d' : D) (side : Bool), Γ.vert d' = Γ.vert d →
        vacJunction T Γ b (d', side) (X ⟨_, hv⟩) = vacuumEnd T b (d', side) (lab (Γ.edge d')) :=
      fun d' side h => by rw [← hX ⟨_, hv⟩ d' h]; rfl
    rw [hd d _ rfl, hd (Γ.rot d) _ (Γ.vert_rot_apply d)] at hs
    rintro ⟨Y, j, j₀⟩
    simp only [PlaquetteCurves.stepMatrix, Matrix.of_apply, dif_pos hv, hs, Prod.mk.injEq,
      ← ite_and]
    refine if_congr ⟨fun h => ⟨?_, h.2.2, h.1.2⟩, fun h => ⟨⟨fun w _ => by rw [h.1], h.2.2⟩, by
      rw [h.1], h.2.1⟩⟩ rfl rfl
    funext w
    by_cases hw : w = ⟨_, hv⟩
    · rw [hw, h.2.1]
    · exact h.1.1 w hw
  | @swing d top back l q h ih =>
    refine key ?_ (ih fun d hd => hl d (List.mem_cons_of_mem _ hd))
    rintro ⟨Y, j, j₀⟩
    simp only [PlaquetteCurves.stepMatrix, Matrix.of_apply, Prod.mk.injEq,
      isColumn_crossMatrix_one B b d top back (lab (Γ.edge d)) j, ← ite_and]
    exact if_congr ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩ rfl rfl
  | @turn q top l q' h ih =>
    refine key ?_ (ih fun d hd => hl d (List.mem_cons_of_mem _ hd))
    have h := isColumn_stepMatrix_turn L T B b p T.one top
      (X, (vacuumEnd T b q (lab (Γ.edge q.1)), T.unitJunction (lab e₀)))
    rwa [B.topologicalSpin_one, star_one, ite_self] at h
  | @middle d l q he _ h ih =>
    have := ih hl
    rw [hleft, Γ.edge_flip_apply] at this
    rwa [hleft]
  | @pass d above l q he h ih =>
    refine key ?_ (ih fun d hd => hl d (List.mem_cons_of_mem _ hd))
    rw [hleft, hleft, Γ.edge_flip_apply, he]
    exact isColumn_stepMatrix_pass L T B b p T.one X (isColumn_passMatrix_one B _ _ _)

end Walk

section Loop

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} (L : PlaquetteCurves Γ P) (p : P)

omit [Fintype D] [DecidableEq D] in
/-- A junction of the vacuum string with its label first is a unit. -/
theorem eq_unitJunction {ψ : Σ a b c, T.V a b c} (h : ψ.1 = T.one) :
    ψ.2.1 = ψ.2.2.1 ∧ ψ = T.unitJunction ψ.2.1 := by
  obtain ⟨a, x, y, ψ⟩ := ψ
  obtain rfl : a = T.one := h
  obtain rfl := T.vacuum_left _ _ ψ
  exact ⟨rfl, by rw [T.unitR_unique _ ψ]; rfl⟩

omit [Fintype V] [Fintype E] in
/-- The vacuum string along a curve, cut at its start, from one family of states to another. -/
theorem sum_endWeight_one {old new : M} (out : Bool)
    {X X' : L.plaquetteVertices p → Σ a b c, T.V a b c}
    (h : IsColumn (L.transferMatrix T B b p T.one) (X, (T.unitJunction old, T.unitJunction old))
      (X, (T.unitJunction old, T.unitJunction old)) 1) :
    ∑ ψ, ∑ ψ', PlaquetteCurves.endWeight T T.one old new out ψ ψ' *
        L.transferMatrix T B b p T.one (X', (ψ', ψ')) (X, (ψ, ψ)) =
      if X' = X ∧ new = old then 1 else 0 := by
  have hd : T.qdim old * T.qdim old ≠ 0 := (mul_pos (T.qdim_pos old) (T.qdim_pos old)).ne'
  rw [Fintype.sum_eq_single (T.unitJunction old), Fintype.sum_eq_single (T.unitJunction old)]
  · rw [h]
    by_cases hX : X' = X <;> by_cases hn : new = old <;> cases out <;>
      simp_all [PlaquetteCurves.endWeight, unitJunction, eq_comm]
  · intro ψ' hψ'
    rw [h, if_neg fun e => hψ' (congrArg (·.2.1) e), mul_zero]
  · intro ψ hψ
    refine Finset.sum_eq_zero fun ψ' _ => mul_eq_zero_of_left ?_ _
    unfold PlaquetteCurves.endWeight
    have hn : ψ.1 = T.one → ψ.2.1 ≠ old ∧ ψ.2.2.1 ≠ old := fun h1 => by
      obtain ⟨h2, h3⟩ := eq_unitJunction h1
      exact ⟨fun e => hψ (by rw [h3, e]), fun e => hψ (by rw [h3, h2, e])⟩
    split_ifs with _ h1 h1
    exacts [absurd h1.2.2.1 (hn h1.1).2, rfl, absurd h1.2.2.1 (hn h1.1).1, rfl]

/-- **The vacuum string does nothing** to a configuration that is admissible along its curve. -/
theorem loopOp_one_single {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ v ∈ L.plaquetteVertices p, T.IsAdmissibleAt Γ b.1 c v) :
    L.loopOp T B b p T.one (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 := by
  have hΓ := L.trivalent
  choose X hX using fun w : L.plaquetteVertices p =>
    (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c w.1).1 (hc w w.2)
  have hstate : ∀ (c' : (x : E ⊕ V) → T.SiteBasis Γ x)
      (Y : L.plaquetteVertices p → Σ a b c, T.V a b c),
      (∀ (w : L.plaquetteVertices p) r, Γ.vert r = w → Γ.IsRoot b.1 r →
        T.IsStateAt Γ b.1 c' r (Y w)) ↔
        ∀ w : L.plaquetteVertices p, localConfig Γ b.1 c' w = stateConfig Γ b.1 w.1 (Y w) := by
    refine fun c' Y => forall_congr' fun w => ⟨fun h => ?_, ?_⟩
    · obtain ⟨r, ⟨hrw, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ w.1
      exact hrw ▸ (isStateAt_iff_localConfig_eq b.2 hΓ hr c' _).1 (h r hrw hr)
    · rintro h r hrw hr
      exact (isStateAt_iff_localConfig_eq b.2 hΓ hr c' _).2 (hrw ▸ h)
  have hcol : IsColumn (L.transferMatrix T B b p T.one)
      (X, (T.unitJunction (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1))),
        T.unitJunction (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)))))
      (X, (T.unitJunction (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1))),
        T.unitJunction (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1))))) 1 := by
    have h := isColumn_vacuum_walk B b L p (lab := fun e => T.dartLabel Γ c (b.1 e)) (X := X)
      (fun w d hd => (congrFun (congrArg (·.1) (hX w)) ⟨d, hd⟩).symm)
      (PointedLift.isWalk_loopSteps L b p) (fun d hd => PointedLift.vert_slide_loopSteps L b hd)
    simpa [vacuumEnd, Γ.edge_flip_apply, PlaquetteCurves.transferMatrix] using h
  refine PiLp.ext fun c' => ?_
  rw [PlaquetteCurves.loopOp, EuclideanSpace.single, ← PiLp.toLp_single,
    Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  have hpair : ∀ X' X₁ : L.plaquetteVertices p → Σ a b c, T.V a b c,
      (∀ (w : L.plaquetteVertices p) r, Γ.vert r = w → Γ.IsRoot b.1 r →
        T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X₁ w)) ↔
      (∀ w : L.plaquetteVertices p, localConfig Γ b.1 c' w = stateConfig Γ b.1 w.1 (X' w)) ∧
        X₁ = X := fun X' X₁ => by
    simp only [forall_and, hstate]
    exact and_congr_right fun _ => ⟨fun h => funext fun w =>
      stateConfig_injective b.2 hΓ w.1 ((h w).symm.trans (hX w)), fun h w => h ▸ hX w⟩
  have hcollapse : ∀ (Q : Prop) [Decidable Q]
      (g : (L.plaquetteVertices p → Σ a b c, T.V a b c) → ℂ),
      ∑ X₁, (if Q ∧ X₁ = X then g X₁ else 0) = if Q then g X else 0 := fun Q _ g => by
    split_ifs with h <;> simp [h]
  simp only [Matrix.col_apply, Matrix.of_apply, Pi.single_apply, hpair, hcollapse,
    sum_endWeight_one B b L p _ hcol]
  by_cases hcc : c' = c
  · subst hcc
    rw [if_pos ⟨fun _ _ => rfl, fun _ _ => rfl⟩, if_pos rfl, Finset.sum_eq_single X]
    · rw [if_pos hX, if_pos ⟨rfl, rfl⟩]
    · exact fun X' _ hne => by simp [hne]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [if_neg hcc]
  split_ifs with hoff
  swap
  · rfl
  refine Finset.sum_eq_zero fun X' _ => ?_
  split_ifs with h1 h2
  · obtain ⟨rfl, -⟩ := h2
    refine absurd (localConfig_injective b.2 (funext fun v => ?_)) hcc
    by_cases hv : v ∈ L.plaquetteVertices p
    · exact (h1 ⟨v, hv⟩).trans (hX ⟨v, hv⟩).symm
    · refine Prod.ext (funext fun ⟨d, hd⟩ => ?_) (hoff.2 v hv)
      by_cases he : ∃ x ∈ L.loop p, x.2.1 = false ∧ Γ.edge x.1 = Γ.edge d
      · obtain ⟨x, hx, -, hxd⟩ := he
        have hw : Γ.vert x.1 ∈ L.plaquetteVertices p :=
          List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
        have := congrFun (congrArg (·.1) ((h1 ⟨_, hw⟩).trans (hX ⟨_, hw⟩).symm)) ⟨x.1, rfl⟩
        simpa [localConfig, hxd] using this
      · exact hoff.1 _ fun x hx hx0 hxe => he ⟨x, hx, hx0, hxe⟩
  · rfl
  · rfl

/-- A string with the vacuum as label does nothing to a vector that every vertex admits. -/
theorem loopOp_one_apply {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hx : ∀ v, T.vertexProj Γ b v x = x) : L.loopOp T B b p T.one x = x := by
  have hc : ∀ c, x.ofLp c ≠ 0 → ∀ v, T.IsAdmissibleAt Γ b.1 c v := fun c h0 v => by
    by_contra hv
    have h := congrFun (congrArg WithLp.ofLp (hx v)) c
    simp [vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, hv] at h
    exact h0 h.symm
  have hsum : x = ∑ c, x.ofLp c • EuclideanSpace.single c (1 : ℂ) := by
    ext c
    simp [Pi.single_apply]
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul]
  by_cases h0 : x.ofLp c = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [loopOp_one_single B b L p fun v _ => hc c h0 v]

end Loop

end LatticeConjectures.Modular
