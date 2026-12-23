import Canon.Lemmas.FreeFermion.CubeData

/-!
# Momentum phases are phases of the cube

Drawing a pair into the cube and spreading a pair of the cube over momentum space are inverse
isomorphisms between the momentum phases of a class and the phases of the cube relative to its
boundary.

## Main definitions

* `FreeFermion.toCube`, `FreeFermion.ofCube`: the two maps.
* `FreeFermion.momentumCubeEquiv`: the isomorphism.
-/

namespace FreeFermion

open Matrix AltlandZirnbauer
open scoped unitInterval InnerProductSpace

variable {L : CartanLabel} {d : ℕ} {n : Type} [Fintype n] [DecidableEq n]

/-- Equal families have equal phases. -/
lemma mk_ofMatrix_congr {R : Rep (labelSymm L) n} {H H' : (Fin d → ℝ) → Matrix n n ℂ}
    {c c' : Matrix n n ℂ} (h : IsMomPair R H c) (h' : IsMomPair R H' c') (hH : H = H')
    (hc : c = c') : MomentumPhases.mk (ofMatrix h) = MomentumPhases.mk (ofMatrix h') := by
  subst hH hc
  rfl

/-- The class on the cube of a pair. -/
noncomputable def toCubePair (P : MomentumPair L d) : CubePhases (labelSymm L) d :=
  haveI := P.space.finiteDimensional
  Phases.cls (cubeData (isMomPair_pairMat P (stdOrthonormalBasis ℂ P.space.carrier)))

/-- The class on the cube of a pair given by matrices. -/
lemma toCubePair_ofMatrix {R : Rep (labelSymm L) n} {H : (Fin d → ℝ) → Matrix n n ℂ}
    {c : Matrix n n ℂ} (h : IsMomPair R H c) :
    toCubePair (ofMatrix h) = Phases.cls (cubeData h) :=
  have := (ofMatrix h).space.finiteDimensional
  cls_cubeData_eq (ofMatrix h) _ h (LinearIsometryEquiv.refl ℂ _) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl

/-- Homotopic pairs have one class on the cube. -/
lemma toCubePair_homotopic {P Q : MomentumPair L d} (h : P.Homotopic Q) :
    toCubePair P = toCubePair Q := by
  obtain ⟨V, H, Hl, hH, hl, R, hR, rfl, rfl⟩ := h
  have := V.finiteDimensional
  let b := stdOrthonormalBasis ℂ V.carrier
  let P : I → MomentumPair L d := fun t =>
    ⟨V, H.comp ((ContinuousMap.const _ t).prodMk (ContinuousMap.id _)), Hl t, hH t, hl t, R, hR t⟩
  have hm : Continuous fun A : V.carrier →L[ℂ] V.carrier => matOf b b ⇑A :=
    continuous_matrix fun i j => by simp only [matOf, Matrix.of_apply]; fun_prop
  have hK : Continuous fun p : I × (Fin d → ℝ) => pairMat (P p.1) b p.2 :=
    hm.comp (H.continuous.comp (continuous_fst.prodMk
      ((PiLp.continuous_toLp 2 _).comp continuous_snd)))
  refine Phases.cls_path (fun t => cubeData (isMomPair_pairMat (P t) b)) (fun _ => rfl) ?_
    (hm.comp (Hl.continuous.comp continuous_snd))
  exact (continuous_rush hK (hm.comp Hl.continuous) fun t v hv => congrArg (fun A :
      V.carrier →L[ℂ] V.carrier => matOf b b ⇑A) (hR t _ (hv.trans_le (norm_ofLp_le _)))).comp
    (continuous_snd.prodMk ((continuous_const (y := (1 : I))).prodMk
      (continuous_cubeVal.comp continuous_fst)))

/-- The class on the cube of a direct sum. -/
lemma toCubePair_directSum {P Q R : MomentumPair L d} (h : P.IsDirectSum Q R) :
    toCubePair P = toCubePair Q + toCubePair R := by
  obtain ⟨e, hT, hC, hS, hH, hI⟩ := h
  have := P.space.finiteDimensional
  have := Q.space.finiteDimensional
  have := R.space.finiteDimensional
  set a := stdOrthonormalBasis ℂ Q.space.carrier
  set b := stdOrthonormalBasis ℂ R.space.carrier
  have hQ := isMomPair_pairMat Q a
  have hR := isMomPair_pairMat R b
  obtain ⟨r, hr⟩ := hQ.radius
  obtain ⟨r', hr'⟩ := hR.radius
  have hs : IsMomPair ((spaceRep Q.space a).sum (spaceRep R.space b))
      (fun v => fromBlocks (pairMat Q a v) 0 0 (pairMat R b v))
      (fromBlocks (matOf a a Q.atInfinity) 0 0 (matOf b b R.atInfinity)) :=
    ⟨hQ.ham.sum hR.ham, hQ.hamLim.sum hR.hamLim, max r r', fun v hv => by
      rw [hr v ((le_max_left _ _).trans_lt hv), hr' v ((le_max_right _ _).trans_lt hv)]⟩
  have hsum : cubeData hs = (cubeData hQ).sum (cubeData hR) := by
    refine Data.eq_of_fields rfl (funext fun x => ?_) rfl
    simp only [cubeData, cubePair, Data.sum_H, rush]
    split_ifs <;> rfl
  let f := e.trans (a.prod b).repr
  have hf : ∀ v, (f v).ofLp = Sum.elim (coord a (e v).fst) (coord b (e v).snd) := fun v => by
    funext i
    rcases i with i | i <;>
      simp [f, coord, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.prod_apply,
        WithLp.prod_inner_apply]
  have blk : ∀ {p q : Type} [Fintype p] [Fintype q] (A : Matrix p p ℂ) (B : Matrix q q ℂ)
      (u : p → ℂ) (w : q → ℂ),
      fromBlocks A 0 0 B *ᵥ Sum.elim u w = Sum.elim (A *ᵥ u) (B *ᵥ w) := fun A B u w => by
    simp [fromBlocks_mulVec]
  have hstar : ∀ {p q : Type} (u : p → ℂ) (w : q → ℂ),
      star (Sum.elim u w) = Sum.elim (star u) (star w) := fun u w => funext fun i => by
    cases i <;> rfl
  rw [show toCubePair P = Phases.cls (cubeData hs) from
      cls_cubeData_eq P _ hs f ?_ ?_ ?_ ?_ ?_, hsum, Phases.cls_sum]
  · rfl
  · intro ε hε v
    refine WithLp.ofLp_injective 2 ?_
    show (f _).ofLp = fromBlocks _ 0 0 _ *ᵥ star (f v).ofLp
    rw [hf, hf, hT, hstar, blk]
    exact congrArg₂ Sum.elim
      (matOf_mulVec_anti a a (Q.space.timeReversalOp ε hε).toLinearEquiv.toLinearMap _).symm
      (matOf_mulVec_anti b b (R.space.timeReversalOp ε hε).toLinearEquiv.toLinearMap _).symm
  · intro ε hε v
    refine WithLp.ofLp_injective 2 ?_
    show (f _).ofLp = fromBlocks _ 0 0 _ *ᵥ star (f v).ofLp
    rw [hf, hf, hC, hstar, blk]
    exact congrArg₂ Sum.elim
      (matOf_mulVec_anti a a (Q.space.particleHoleOp ε hε).toLinearEquiv.toLinearMap _).symm
      (matOf_mulVec_anti b b (R.space.particleHoleOp ε hε).toLinearEquiv.toLinearMap _).symm
  · intro hε v
    refine WithLp.ofLp_injective 2 ?_
    show (f _).ofLp = fromBlocks _ 0 0 _ *ᵥ (f v).ofLp
    rw [hf, hf, hS, blk]
    exact congrArg₂ Sum.elim
      (matOf_mulVec a a (Q.space.chiralOp hε).toLinearEquiv.toLinearMap _).symm
      (matOf_mulVec b b (R.space.chiralOp hε).toLinearEquiv.toLinearMap _).symm
  · intro k v
    refine WithLp.ofLp_injective 2 ?_
    show (f _).ofLp = fromBlocks _ 0 0 _ *ᵥ (f v).ofLp
    rw [hf, hf, hH, blk]
    exact congrArg₂ Sum.elim (matOf_mulVec a a (Q.hamiltonian k).toLinearMap _).symm
      (matOf_mulVec b b (R.hamiltonian k).toLinearMap _).symm
  · intro v
    refine WithLp.ofLp_injective 2 ?_
    show (f _).ofLp = fromBlocks _ 0 0 _ *ᵥ (f v).ofLp
    rw [hf, hf, hI, blk]
    exact congrArg₂ Sum.elim (matOf_mulVec a a Q.atInfinity.toLinearMap _).symm
      (matOf_mulVec b b R.atInfinity.toLinearMap _).symm

/-- A constant pair has class zero on the cube. -/
lemma toCubePair_trivial {P : MomentumPair L d} (h : P.IsTrivial) : toCubePair P = 0 := by
  have := P.space.finiteDimensional
  refine Phases.cls_eq_zero _ (funext fun x => ?_)
  simp only [cubeData, cubePair, rush]
  split_ifs
  · exact congrArg (fun A : P.space.carrier →L[ℂ] P.space.carrier => matOf _ _ ⇑A) (h _)
  · rfl

/-- From momentum phases to phases of the cube. -/
noncomputable def toCube (L : CartanLabel) (d : ℕ) :
    MomentumPhases L d →+ CubePhases (labelSymm L) d :=
  QuotientAddGroup.lift (phaseRelations L d) (FreeAbelianGroup.lift toCubePair) <| by
    rw [phaseRelations, AddSubgroup.closure_le]
    rintro z ((⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) | ⟨P, h, rfl⟩)
    · simp [toCubePair_homotopic h]
    · simp [toCubePair_directSum h]
    · simp [toCubePair_trivial h]

/-- The value on a pair. -/
lemma toCube_mk (P : MomentumPair L d) : toCube L d (MomentumPhases.mk P) = toCubePair P :=
  FreeAbelianGroup.lift_apply_of _ _

/-! ### From the cube to momentum space -/

/-- The nearest point of the scaled coordinates. -/
noncomputable def shrink (d : ℕ) : C(I × Cube d, Cube d) :=
  ⟨fun p => cubeOf ((p.1 : ℝ) • cubeVal p.2),
    continuous_cubeOf.comp
      ((continuous_subtype_val.comp continuous_fst).smul (continuous_cubeVal.comp continuous_snd))⟩

/-- A shrunk Hamiltonian is a Hamiltonian. -/
lemma isHam_shrink {G : Symm} {R : Rep G n} {H : Cube d → Matrix n n ℂ}
    (h : IsHam R (momAct G (cubeNeg d)) H) (t : I) :
    IsHam R (momAct G (cubeNeg d)) fun x => H (shrink d (t, x)) :=
  h.comp ((shrink d).comp ((ContinuousMap.const _ t).prodMk (ContinuousMap.id _))) fun i x => by
    show cubeOf ((t : ℝ) • cubeVal (momAct G (cubeNeg d) i x)) =
      momAct G (cubeNeg d) i (cubeOf ((t : ℝ) • cubeVal x))
    rw [cubeVal_momAct, ← cubeOf_momAct]
    cases hi : G.anti i <;> simp [momAct, hi, vecNeg]

omit [Fintype n] [DecidableEq n] in
/-- Fully shrunk is constant. -/
lemma shrink_zero (x : Cube d) : shrink d (0, x) = cubeOf 0 := by simp [shrink]

omit [Fintype n] [DecidableEq n] in
/-- Not shrunk is unchanged. -/
lemma shrink_one (x : Cube d) : shrink d (1, x) = x := by simp [shrink]

omit [Fintype n] [DecidableEq n] in
/-- The centre stays. -/
lemma shrink_centre (t : I) : shrink d (t, cubeOf 0) = cubeOf 0 := by
  simp [shrink, cubeVal_cubeOf (v := (0 : Fin d → ℝ)) (by simp)]

omit [Fintype n] [DecidableEq n] in
/-- A spread constant is constant. -/
lemma spread_const {α : Type*} (a : α) (v : Fin d → ℝ) :
    spread (fun _ : Cube d => a) (fun _ => a) v = a := by
  unfold spread; split_ifs <;> rfl

/-- The constant family at the centre. -/
lemma isHam_centre {G : Symm} {R : Rep G n} {H : Cube d → Matrix n n ℂ}
    (h : IsHam R (momAct G (cubeNeg d)) H) :
    IsHam R (momAct G (vecNeg d)) fun _ => H (cubeOf 0) :=
  h.comp ⟨fun _ => cubeOf 0, continuous_const⟩ fun i _ => by
    simp only [ContinuousMap.coe_mk, ← cubeOf_momAct]
    cases hi : G.anti i <;> simp [momAct, hi, vecNeg]

/-- A pair of the cube spread over momentum space. -/
lemma isMomPair_spread (D : Data (labelSymm L) (momAct _ (cubeNeg d)) (cubeBoundary d) n) :
    IsMomPair D.rep (spread D.H D.H₀) (D.H₀ (cubeOf 0)) :=
  ⟨isHam_spread D.ham D.ham₀ D.eqOn, isHam_centre D.ham₀, 2,
    fun _ hv => spread_of_two_le _ _ hv.le⟩

/-- Spreading a pair of equal Hamiltonians gives zero. -/
lemma mk_spread_eq_zero (D : Data (labelSymm L) (momAct _ (cubeNeg d)) (cubeBoundary d) n)
    (h : D.H = D.H₀) : MomentumPhases.mk (ofMatrix (isMomPair_spread D)) = 0 := by
  have hp : ∀ t : I, IsMomPair D.rep
      (spread (fun x => D.H₀ (shrink d (t, x))) fun x => D.H₀ (shrink d (t, x)))
      (D.H₀ (cubeOf 0)) := fun t =>
    ⟨isHam_spread (isHam_shrink D.ham₀ t) (isHam_shrink D.ham₀ t) (Set.eqOn_refl _ _),
      isHam_centre D.ham₀, 2, fun v hv => by rw [spread_of_two_le _ _ hv.le, shrink_centre]⟩
  have hc : Continuous fun p : I × Cube d => D.H₀ (shrink d p) :=
    D.ham₀.continuous.comp (shrink d).continuous
  rw [mk_ofMatrix_congr (isMomPair_spread D) (hp 1) (by simp only [shrink_one, h]) rfl,
    ← mk_ofMatrix_path (continuous_spread (H := fun t x => D.H₀ (shrink d (t, x)))
      (H₀ := fun t x => D.H₀ (shrink d (t, x))) hc hc fun _ => Set.eqOn_refl _ _)
      continuous_const hp (r := 2)
      fun t v hv => by rw [spread_of_two_le _ _ hv.le, shrink_centre]]
  refine mk_trivial fun k => congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) ?_
  simp only [shrink_zero, spread_const]

/-- From phases of the cube to momentum phases. -/
noncomputable def ofCube (L : CartanLabel) (d : ℕ) :
    CubePhases (labelSymm L) d →+ MomentumPhases L d :=
  Phases.lift (fun D => MomentumPhases.mk (ofMatrix (isMomPair_spread D)))
    (fun {k l} _ _ _ _ {D D'} W h => by
      refine (mk_ofMatrix_iso (isMomPair_spread D) (isMomPair_spread D') h.isometry h.coisometry
        h.rep (fun v => ?_) (h.ham₀ _)).symm
      unfold spread
      split_ifs
      exacts [h.ham _, h.ham₀ _])
    (fun D h => mk_spread_eq_zero D h)
    (fun {k l} _ _ _ _ D D' => by
      have e : spread (D.sum D').H (D.sum D').H₀ =
          fun v => fromBlocks (spread D.H D.H₀ v) 0 0 (spread D'.H D'.H₀ v) := by
        funext v
        simp only [spread, Data.sum_H, Data.sum_H₀]
        split_ifs <;> rfl
      have hs : IsMomPair (D.rep.sum D'.rep)
          (fun v => fromBlocks (spread D.H D.H₀ v) 0 0 (spread D'.H D'.H₀ v))
          (fromBlocks (D.H₀ (cubeOf 0)) 0 0 (D'.H₀ (cubeOf 0))) :=
        e ▸ isMomPair_spread (D.sum D')
      exact (mk_ofMatrix_congr (isMomPair_spread (D.sum D')) hs e rfl).trans
        (mk_ofMatrix_sum _ _ hs))
    fun {k} _ _ P => by
      refine mk_ofMatrix_path (continuous_spread (H := fun t x => P.H (x, t))
        (H₀ := fun t x => P.H₀ (x, t)) (P.ham.continuous.comp continuous_swap)
        (P.ham₀.continuous.comp continuous_swap) fun t x hx => P.eqOn ⟨hx, trivial⟩)
        (P.ham₀.continuous.comp (continuous_const.prodMk continuous_id))
        (fun t => isMomPair_spread (P.comap (cylinderSection t) (isMap_cylinderSection t)))
        (r := 2) fun t v hv => spread_of_two_le _ _ hv.le

/-- The value on a class. -/
lemma ofCube_cls (D : Data (labelSymm L) (momAct _ (cubeNeg d)) (cubeBoundary d) n) :
    ofCube L d (Phases.cls D) = MomentumPhases.mk (ofMatrix (isMomPair_spread D)) :=
  Phases.lift_cls _ _ _ _ _ D

/-- Drawing a pair into the cube and spreading it keeps the phase. -/
lemma ofCube_toCubePair (P : MomentumPair L d) :
    ofCube L d (toCubePair P) = MomentumPhases.mk P := by
  have := P.space.finiteDimensional
  set b := stdOrthonormalBasis ℂ P.space.carrier
  have h := isMomPair_pairMat P b
  obtain ⟨r, hr⟩ := h.radius
  have hp : ∀ s : I, IsMomPair (spaceRep P.space b)
      (rush (matOf b b P.atInfinity) (pairMat P b) s) (matOf b b P.atInfinity) := fun s =>
    ⟨isHam_rush h.ham h.hamLim hr s, h.hamLim, r, fun v hv => rush_eq_of_lt hr s hv⟩
  have e : spread (cubeData h).H (cubeData h).H₀ =
      rush (matOf b b P.atInfinity) (pairMat P b) (1 : I) := by
    funext v
    simp only [spread, cubeData, cubePair]
    split_ifs with hv
    · simp [cubeVal_cubeOf hv]
    · simp [rush, (not_le.1 hv).le]
  show ofCube L d (Phases.cls (cubeData h)) = _
  have hq : IsMomPair (spaceRep P.space b) (spread (cubeData h).H (cubeData h).H₀)
      (matOf b b P.atInfinity) := isMomPair_spread (cubeData h)
  rw [ofCube_cls]
  show MomentumPhases.mk (ofMatrix hq) = _
  rw [mk_ofMatrix_congr hq (hp 1) e rfl,
    ← mk_ofMatrix_path ((continuous_rush (Z := Unit) (H := fun _ => pairMat P b)
      (c := fun _ => matOf b b P.atInfinity) (h.ham.continuous.comp continuous_snd)
      continuous_const fun _ => hr).comp ((continuous_const (y := ())).prodMk continuous_id))
      continuous_const hp (r := r) fun s v hv => rush_eq_of_lt hr s hv,
    mk_ofMatrix_congr (hp 0) h (funext fun v => by simp) rfl]
  have hv : ∀ v, (b.repr v).ofLp = coord b v := fun v => funext (b.repr_apply_apply v)
  have lin : ∀ (A : P.space.carrier →ₗ[ℂ] P.space.carrier) v,
      (b.repr (A v)).ofLp = matOf b b A *ᵥ (b.repr v).ofLp := fun A v => by
    rw [hv, hv, matOf_mulVec]
  have anti : ∀ (A : P.space.carrier →ₛₗ[starRingEnd ℂ] P.space.carrier) v,
      (b.repr (A v)).ofLp = matOf b b A *ᵥ star (b.repr v).ofLp := fun A v => by
    rw [hv, hv, matOf_mulVec_anti]
  exact (mk_eq_of_isometry b.repr
    (fun ε hε v => WithLp.ofLp_injective 2
      (anti (P.space.timeReversalOp ε hε).toLinearEquiv.toLinearMap v))
    (fun ε hε v => WithLp.ofLp_injective 2
      (anti (P.space.particleHoleOp ε hε).toLinearEquiv.toLinearMap v))
    (fun hε v => WithLp.ofLp_injective 2 (lin (P.space.chiralOp hε).toLinearEquiv.toLinearMap v))
    (fun k v => WithLp.ofLp_injective 2 (lin (P.hamiltonian k).toLinearMap v))
    fun v => WithLp.ofLp_injective 2 (lin P.atInfinity.toLinearMap v)).symm

/-- A radial map of the cube into momentum space. -/
noncomputable def radial (g : C(ℝ, ℝ)) : C(Cube d, Fin d → ℝ) :=
  ⟨fun x => g ‖cubeVal x‖ • cubeVal x,
    (g.continuous.comp (continuous_norm.comp continuous_cubeVal)).smul continuous_cubeVal⟩

omit [Fintype n] [DecidableEq n] in
/-- A radial map commutes with the symmetries. -/
lemma radial_momAct {G : Symm} (g : C(ℝ, ℝ)) (i : G.ι) (x : Cube d) :
    radial g (momAct G (cubeNeg d) i x) = momAct G (vecNeg d) i (radial g x) := by
  show g ‖cubeVal _‖ • cubeVal _ = momAct G (vecNeg d) i (g ‖cubeVal x‖ • cubeVal x)
  rw [cubeVal_momAct]
  cases hi : G.anti i <;> simp [momAct, hi, vecNeg]

omit [Fintype n] [DecidableEq n] in
/-- The length of a radial image of a boundary point. -/
lemma norm_radial_boundary (g : C(ℝ, ℝ)) {x : Cube d} (hx : x ∈ cubeBoundary d) :
    ‖radial g x‖ = |g 1| := by
  show ‖g ‖cubeVal x‖ • cubeVal x‖ = _
  rw [norm_smul, norm_of_mem_boundary hx, mul_one, Real.norm_eq_abs]

/-- Spreading a pair of the cube and drawing it in again keeps the class. -/
lemma cls_cubeData_spread (D : Data (labelSymm L) (momAct _ (cubeNeg d)) (cubeBoundary d) n) :
    Phases.cls (cubeData (isMomPair_spread D)) = Phases.cls D := by
  let S := spread D.H D.H₀
  let S₀ := spread D.H₀ D.H₀
  have hS := isHam_spread D.ham D.ham₀ D.eqOn
  have hS₀ := isHam_spread D.ham₀ D.ham₀ (Set.eqOn_refl _ _)
  have hc := isHam_centre D.ham₀
  let κ : I → C(ℝ, ℝ) := fun t => ⟨fun r => (1 - t) * 3 + t * (max (1 - r) (1 / 3))⁻¹,
    continuous_const.add (continuous_const.mul ((by fun_prop : Continuous fun r : ℝ =>
      max (1 - r) (1 / 3)).inv₀ fun r => (lt_max_of_lt_right (by norm_num)).ne'))⟩
  let g : I → C(ℝ, ℝ) := fun t => ContinuousMap.const ℝ (1 + 2 * t)
  have hκ : ∀ t, ∀ x ∈ cubeBoundary d, S (radial (κ t) x) = D.H₀ (cubeOf 0) := fun t x hx => by
    refine spread_of_two_le _ _ ?_
    rw [norm_radial_boundary _ hx]
    norm_num [κ]
    exact le_abs.2 (Or.inl (by linarith [t.2.2]))
  let A : I → Data (labelSymm L) (momAct _ (cubeNeg d)) (cubeBoundary d) n := fun t =>
    cubePair hS hc (radial (κ t)) (radial_momAct _) (hκ t)
  have hg : ∀ t, ∀ x ∈ cubeBoundary d, 1 ≤ ‖radial (g t) x‖ := fun t x hx => by
    rw [norm_radial_boundary _ hx]
    exact le_abs.2 (Or.inl (by simpa [g] using t.2.1))
  let B : I → Data (labelSymm L) (momAct _ (cubeNeg d)) (cubeBoundary d) n := fun t =>
    cubePair hS hS₀ (radial (g t)) (radial_momAct _) fun x hx => by
      show spread D.H D.H₀ _ = spread D.H₀ D.H₀ _
      unfold spread
      split_ifs with h
      · exact D.eqOn (cubeOf_mem_boundary (le_antisymm h (hg t x hx)))
      · rfl
  let C : I → Data (labelSymm L) (momAct _ (cubeNeg d)) (cubeBoundary d) n := fun t =>
    cubePair (A := spread (fun x => D.H₀ (shrink d (t, x))) fun x => D.H₀ (shrink d (t, x)))
      (isHam_spread (isHam_shrink D.ham₀ t) (isHam_shrink D.ham₀ t) (Set.eqOn_refl _ _)) hc
      (radial (g 1)) (radial_momAct _) fun x hx => by
        rw [spread_of_two_le, shrink_centre]
        rw [norm_radial_boundary _ hx]
        norm_num [g]
  have hκc : Continuous fun p : Cube d × I => (radial (κ p.2) p.1 : Fin d → ℝ) := by
    show Continuous fun p : Cube d × I => ((1 - (p.2 : ℝ)) * 3 +
      (p.2 : ℝ) * (max (1 - ‖cubeVal p.1‖) (1 / 3))⁻¹) • cubeVal p.1
    have : Continuous fun p : Cube d × I => (max (1 - ‖cubeVal p.1‖) (1 / 3))⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => (lt_max_of_lt_right (by norm_num)).ne'
    fun_prop
  have hgc : Continuous fun p : Cube d × I => (radial (g p.2) p.1 : Fin d → ℝ) := by
    show Continuous fun p : Cube d × I => (1 + 2 * (p.2 : ℝ)) • cubeVal p.1
    fun_prop
  have hA : Phases.cls (A 0) = Phases.cls (A 1) :=
    Phases.cls_path A (fun _ => rfl) (hS.continuous.comp hκc) continuous_const
  have hB : Phases.cls (B 0) = Phases.cls (B 1) :=
    Phases.cls_path B (fun _ => rfl) (hS.continuous.comp hgc) (hS₀.continuous.comp hgc)
  have hC : Phases.cls (C 0) = Phases.cls (C 1) := by
    have hsh : Continuous fun p : I × Cube d => D.H₀ (shrink d p) :=
      D.ham₀.continuous.comp (shrink d).continuous
    exact Phases.cls_path C (fun _ => rfl)
      ((continuous_spread (H := fun t x => D.H₀ (shrink d (t, x)))
        (H₀ := fun t x => D.H₀ (shrink d (t, x))) hsh hsh fun _ => Set.eqOn_refl _ _).comp
        (continuous_snd.prodMk ((radial (g 1)).continuous.comp continuous_fst)))
      continuous_const
  have hC0 : Phases.cls (C 0) = 0 :=
    Phases.cls_eq_zero _ (funext fun x => by simp only [C, cubePair, shrink_zero, spread_const])
  have hB0 : B 0 = D := Data.eq_of_fields rfl
    (funext fun x => by simp [B, g, cubePair, radial, spread_cubeVal])
    (funext fun x => by simp [B, g, cubePair, radial, spread_cubeVal])
  have hA1 : A 1 = cubeData (isMomPair_spread D) := by
    refine Data.eq_of_fields rfl (funext fun x => ?_) rfl
    show S (radial (κ 1) x) = rush _ S ((1 : I) : ℝ) (cubeVal x)
    simp only [radial, κ, rush, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul,
      zero_add, one_mul]
    split_ifs with h
    · rcases le_or_gt (1 / 3) (1 - ‖cubeVal x‖) with h' | h'
      · rw [max_eq_left h']
      · rw [max_eq_right h'.le]
        refine (spread_of_two_le _ _ ?_).trans (spread_of_two_le _ _ ?_).symm <;>
          rw [norm_smul, Real.norm_eq_abs]
        · norm_num; linarith
        · have hp : 0 < 1 - ‖cubeVal x‖ := by linarith
          rw [abs_inv, abs_of_pos hp, inv_mul_eq_div, le_div_iff₀ hp]
          linarith
    · refine spread_of_two_le _ _ ?_
      rw [max_eq_right (by linarith), norm_smul]
      norm_num
      linarith [norm_cubeVal_le x]
  have hsum : Phases.cls (B 1) + Phases.cls (C 1) = Phases.cls (A 0) :=
    Phases.cls_add_cls (d := B 1) (e := C 1) rfl
      (funext fun x => by simp [B, C, cubePair, shrink_one]) (A 0) rfl
      (funext fun x => congrArg S (by simp [radial, κ, g]; norm_num)) rfl
  rw [← hA1, ← hA, ← hsum, ← hC, hC0, add_zero, ← hB, hB0]

/-- Momentum phases of a class are the phases of the cube relative to its boundary. -/
noncomputable def momentumCubeEquiv (L : CartanLabel) (d : ℕ) :
    MomentumPhases L d ≃+ CubePhases (labelSymm L) d :=
  AddMonoidHom.toAddEquiv (toCube L d) (ofCube L d)
    (QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun P =>
      (congrArg (ofCube L d) (toCube_mk P)).trans (ofCube_toCubePair P)))
    (Phases.hom_ext fun D => by
      rw [AddMonoidHom.comp_apply, ofCube_cls, toCube_mk, toCubePair_ofMatrix,
        cls_cubeData_spread, AddMonoidHom.id_apply])

end FreeFermion
