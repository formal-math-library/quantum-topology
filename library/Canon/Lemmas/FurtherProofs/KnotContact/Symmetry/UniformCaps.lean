/-
Capping operators for the chords of all knots.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Copies
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.AxisTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Signs

/-!
# Capping operators for all knots

A capping operator sees its chord, and of the knot the first two derivatives at the ends of the
chord.  So for an almost complex structure that isometries keep, capping operators can be chosen for
the chords of all knots at once: they are equal where two knots agree, rotations about the third
axis carry them along, and when a knot runs faster only their frames change.

## Main definitions

* `KnotContact.ReebChord.jet`: what a capping operator sees of its chord.
* `KnotContact.speedJet a`, `KnotContact.speedFrame a`: the jet and the frame of the cone when the
  knot runs `a` times as fast.
* `KnotContact.IsUniformCapping cap J`: capping operators for all knots.

## Main results

* `KnotContact.FramedCapping.exists_of_jet_eq`: chords with one jet, up to the speed of the knots,
  have the same capping operators.
* `KnotContact.exists_isUniformCapping`: capping operators for all knots exist.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K K' : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The length of a chord, its start, and the first two derivatives of the knot at its ends. -/
def ReebChord.jet (c : ReebChord K) : ℝ × (Fin 6 → Space) :=
  let s := parameter K c.start.1
  let t := parameter K c.finish.1
  (c.length, ![c.start.1, c.start.2, deriv (K 0) s, deriv (deriv (K 0)) s, deriv (K 0) t,
    deriv (deriv (K 0)) t])

/-- The jet of the chord when the knot runs `a` times as fast. -/
def speedJet (a : ℝ) (x : ℝ × (Fin 6 → Space)) : ℝ × (Fin 6 → Space) :=
  (x.1, fun i => a ^ (![0, 0, 1, 2, 1, 2] i) • x.2 i)

/-- The change of the frame of the cone when the knot runs `a` times as fast. -/
def speedFrame (a : ℝˣ) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  .piCongrRight fun i => ContinuousLinearEquiv.unitsEquivAut ℝ (![a, 1, 1] i)

theorem speedFrame_apply (a : ℝˣ) (v : Fin 3 → ℝ) (i : Fin 3) :
    speedFrame a v i = v i * (![a, 1, 1] i : ℝˣ) :=
  rfl

/-- The frame of the cone when the knot runs `a` times as fast. -/
theorem coneFrame_eq_comp_speedFrame {a : ℝˣ} (ha : 0 < (a : ℝ)) {x : Phase}
    (hx : x ∈ conormalCone K) (hx' : x ∈ conormalCone K')
    (h1 : deriv (K' 0) (parameter K' x.1) = (a : ℝ) • deriv (K 0) (parameter K x.1))
    (h2 : deriv (deriv (K' 0)) (parameter K' x.1) =
      (a : ℝ) ^ 2 • deriv (deriv (K 0)) (parameter K x.1)) :
    coneFrame K' x = (coneFrame K x).comp (speedFrame a : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) := by
  have h4 (a : ℝ) (v w : Space) : cross (a • v) w = a • cross v w := by simp [cross]
  refine ContinuousLinearMap.ext fun v => ?_
  set w := deriv (K 0) (parameter K x.1)
  have h5 : (-(((a : ℝ) ^ 2) * ⟪x.2, deriv (deriv (K 0)) (parameter K x.1)⟫) /
      ((a : ℝ) * ((a : ℝ) * ⟪w, w⟫))) = -⟪x.2, deriv (deriv (K 0)) (parameter K x.1)⟫ / ⟪w, w⟫ := by
    rw [← mul_assoc, ← pow_two, ← mul_neg, mul_div_mul_left _ _ (by positivity)]
  have h6 : ‖(a : ℝ) • w‖⁻¹ • (a : ℝ) • w = ‖w‖⁻¹ • w := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ ha.ne', one_mul]
  simp only [FurtherNotions.ConormalCone.coneFrame_eq hx, FurtherNotions.ConormalCone.coneFrame_eq hx', h1,
    h2, h6, real_inner_smul_right, real_inner_smul_left, h5]
  refine Prod.ext ?_ ?_ <;>
  · simp [Fin.sum_univ_three, speedFrame_apply]
    module

/-- A chord whose jet is that of another one when the knot runs `a` times as fast. -/
private theorem ReebChord.of_jet_eq {a : ℝ} {c : ReebChord K} {c' : ReebChord K'}
    (h : c'.jet = speedJet a c.jet) : c'.length = c.length ∧ c'.start = c.start ∧
      c'.finish = c.finish ∧
      deriv (K' 0) (parameter K' c.start.1) = a • deriv (K 0) (parameter K c.start.1) ∧
      deriv (deriv (K' 0)) (parameter K' c.start.1) =
        a ^ 2 • deriv (deriv (K 0)) (parameter K c.start.1) ∧
      deriv (K' 0) (parameter K' c.finish.1) = a • deriv (K 0) (parameter K c.finish.1) ∧
      deriv (deriv (K' 0)) (parameter K' c.finish.1) =
        a ^ 2 • deriv (deriv (K 0)) (parameter K c.finish.1) := by
  have hl : c'.length = c.length := congrArg Prod.fst h
  have h2 (i : Fin 6) := congrFun (congrArg Prod.snd h) i
  have hs : c'.start = c.start := Prod.ext ((h2 0).trans (one_smul ℝ c.start.1))
    ((h2 1).trans (one_smul ℝ c.start.2))
  have hf : c'.finish = c.finish := by rw [ReebChord.finish, hl, hs, ReebChord.finish]
  have e1 : deriv (K' 0) (parameter K' c'.start.1) =
    a ^ 1 • deriv (K 0) (parameter K c.start.1) := h2 2
  have e2 : deriv (deriv (K' 0)) (parameter K' c'.start.1) =
    a ^ 2 • deriv (deriv (K 0)) (parameter K c.start.1) := h2 3
  have e3 : deriv (K' 0) (parameter K' c'.finish.1) =
    a ^ 1 • deriv (K 0) (parameter K c.finish.1) := h2 4
  have e4 : deriv (deriv (K' 0)) (parameter K' c'.finish.1) =
    a ^ 2 • deriv (deriv (K 0)) (parameter K c.finish.1) := h2 5
  rw [hs] at e1 e2
  rw [hf] at e3 e4
  rw [pow_one] at e1 e3
  exact ⟨hl, hs, hf, e1, e2, e3, e4⟩

/-- The degree of the chord does not see how fast the knot runs. -/
theorem ReebChord.degree_eq_of_jet_eq {a : ℝ} (ha : a ≠ 0) {c : ReebChord K} {c' : ReebChord K'}
    (h : c'.jet = speedJet a c.jet) : c'.degree = c.degree := by
  obtain ⟨-, hs, hf, e1, e2, e3, e4⟩ := ReebChord.of_jet_eq h
  have h1 : c'.hessian = a ^ 2 • c.hessian := by
    simp only [ReebChord.hessian, hs, hf, e1, e2, e3, e4]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow] <;> ring
  have h2 : 0 < a ^ 2 := by positivity
  simp only [ReebChord.degree, h1, Matrix.det_smul, Matrix.trace_smul, smul_eq_mul, mul_neg_iff,
    pow_pos h2, h2, not_lt.2 h2.le, false_and, or_false, true_and, not_lt.2 (pow_pos h2 _).le]

/-- **A capping operator sees the jet of its chord alone**, and its frame changes with the speed of
the knot. -/
theorem FramedCapping.exists_of_jet_eq {a : ℝˣ} (ha : 0 < (a : ℝ)) {c : ReebChord K}
    {c' : ReebChord K'} (h : c'.jet = speedJet a c.jet) (C : FramedCapping J c) :
    ∃ C' : FramedCapping J c',
      C'.toEndOperator = C.toEndOperator.conj (.refl ℂ Vec) (speedFrame a) := by
  obtain ⟨hl, hs, hf, e1, e2, e3, e4⟩ := ReebChord.of_jet_eq h
  have hn : c'.degree + 2 = c.degree + 2 := by rw [ReebChord.degree_eq_of_jet_eq a.ne_zero h]
  have h0 : coneCondition K' J c'.start = (coneCondition K J c.start).comp
      (speedFrame a : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) := by
    rw [hs, coneCondition, coneFrame_eq_comp_speedFrame ha (FurtherNotions.ConormalCone.start_mem c)
      (hs ▸ FurtherNotions.ConormalCone.start_mem c') e1 e2]
    rfl
  have h1 : coneCondition K' J c'.finish = (coneCondition K J c.finish).comp
      (speedFrame a : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) := by
    rw [hf, coneCondition, coneFrame_eq_comp_speedFrame ha (FurtherNotions.ConormalCone.finish_mem c)
      (hf ▸ FurtherNotions.ConormalCone.finish_mem c') e3 e4]
    rfl
  have hr : radialVector J c' = radialVector J c := by simp only [radialVector, hs]
  have hc : chordCylinder c' = chordCylinder c := by
    funext w
    simp only [chordCylinder, hs, hl]
  let C₀ := C.toEndOperator.conj (.refl ℂ Vec) (speedFrame a)
  refine ⟨FurtherNotions.ConormalCaps.framedCapping C₀.frame C₀.potential
    (fun i => C₀.forms (Fin.cast hn i))
    (contDiff_const.clm_comp (C.contDiff_frame.clm_comp contDiff_const)) (fun s => ?_)
    (contDiffOn_const.clm_comp (C.contDiffOn_potential.clm_comp contDiffOn_const)) C.cylindrical
    ?_ ?_, ?_⟩
  · let b (i : Fin 3) : ℂˣ := Units.map (algebraMap ℝ ℂ).toMonoidHom (![a, 1, 1] i)
    have e : (fun i => C₀.frame s (Pi.single i 1)) = b • fun i => C.frame s (Pi.single i 1) := by
      funext i
      have h' : speedFrame a (Pi.single i 1) = ((![a, 1, 1] i : ℝˣ) : ℝ) • Pi.single i 1 := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp [speedFrame_apply]
        · simp [speedFrame_apply, hj]
      change C.frame s (speedFrame a (Pi.single i 1)) = _
      rw [h', map_smul]
      rfl
    rw [e]
    exact (C.totallyReal s).units_smul b
  · obtain ⟨r, h3, h4, h5⟩ := C.static
    exact ⟨r, fun s hs => by rw [h0, ← h3 s hs]; rfl, fun s hs => by rw [h1, ← h4 s hs]; rfl,
      fun z hz hr v => hc ▸ h5 z hz hr v⟩
  · have h := ((frameEquiv (.refl ℂ Vec) (speedFrame a) (Fin.elim0 : Fin 0 → ℝ) C.frame
      (radialVector J c)).isFraming_push_iff (D' := dbarOperator Fin.elim0 C₀.potential)
      (dbarOperator_valueEquiv (.refl ℂ Vec) fun z _ v => rfl) _).2 C.isFraming
    rw [hr]
    refine Eq.subst (motive := fun b => SingularInstanton.Border.IsFraming b _ _ _ _) ?_ h
    exact (border_eq hn (fun j => j.elim0) fun _ _ => rfl).symm
  · have key (m n : ℕ) (e : m = n) (Q : Fin n → (ℂ → Vec) → ℝ) :
        (⟨m, fun i => Q (Fin.cast e i)⟩ : Σ n : ℕ, Fin n → (ℂ → Vec) → ℝ) = ⟨n, Q⟩ := by
      subst e
      rfl
    exact congrArg (fun Q => (C₀.frame, C₀.potential, Q)) (key _ _ hn C₀.forms)

/-- A chord over the common part of two knots has one jet. -/
theorem ReebChord.jet_carry {U : Set Space} (h : AgreesOver U K K') (c : ReebChord K)
    (hc : c.IsOver U) : (c.carry h hc).jet = c.jet := by
  obtain ⟨s, hs, -⟩ := c.start_mem
  obtain ⟨t, ht, -⟩ := c.finish_mem
  obtain ⟨h1, h2⟩ := h.deriv_parameter_eq ⟨s, hs⟩ hc.1
  obtain ⟨h3, h4⟩ := h.deriv_parameter_eq (q := c.finish.1) ⟨t, ht⟩ hc.2
  change (c.length, ![c.start.1, c.start.2, deriv (K' 0) (parameter K' c.start.1),
    deriv (deriv (K' 0)) (parameter K' c.start.1), deriv (K' 0) (parameter K' c.finish.1),
    deriv (deriv (K' 0)) (parameter K' c.finish.1)]) = _
  rw [h1, h2, h3, h4]
  rfl

theorem EndOperator.conj_conj (C : EndOperator) (R R' : Vec ≃L[ℂ] Vec)
    (E E' : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) :
    (C.conj R E).conj R' E' = C.conj (R.trans R') (E'.trans E) :=
  rfl

/-- An isometry that keeps the orientation of the knots carries jets along. -/
theorem KnotIsometry.jet_chord (σ : KnotIsometry K K') (hσ : σ.slope = 1) (c : ReebChord K) :
    (σ.chord c).jet = (c.length, fun i => σ.map (c.jet.2 i)) := by
  obtain ⟨s, hs, -⟩ := c.start_mem
  obtain ⟨t, ht, -⟩ := c.finish_mem
  obtain ⟨h1, h2⟩ := σ.deriv_parameter_map (q := c.start.1) ⟨s, hs⟩
  obtain ⟨h3, h4⟩ := σ.deriv_parameter_map (q := c.finish.1) ⟨t, ht⟩
  have hf : (σ.chord c).finish.1 = σ.map c.finish.1 := by
    simp [ReebChord.finish, chord, reebFlow, lift_apply]
  simp only [hσ, Units.val_one, one_smul] at h1 h3
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · exact h1
  · exact h2
  · exact (congrArg (fun q => deriv (K' 0) (parameter K' q)) hf).trans h3
  · exact (congrArg (fun q => deriv (deriv (K' 0)) (parameter K' q)) hf).trans h4

/-- Operators `cap` for the chords of all knots are capping operators for the structure `J` wherever
there are any.  They depend on the jets of the chords alone, and change with the speed of the knots
and turn about the third axis along with them. -/
structure IsUniformCapping (cap : ∀ K : SpaceKnot, ReebChord K → EndOperator)
    (J : Phase → Phase →L[ℝ] Phase) : Prop where
  exists_eq : ∀ {K : SpaceKnot} {c : ReebChord K}, Nonempty (FramedCapping J c) →
    ∃ C : FramedCapping J c, C.toEndOperator = cap K c
  speed : ∀ {K K' : SpaceKnot} {c : ReebChord K} {c' : ReebChord K'} {a : ℝˣ}, 0 < (a : ℝ) →
    c'.jet = speedJet a c.jet → cap K' c' = (cap K c).conj (.refl ℂ Vec) (speedFrame a)
  turn : ∀ {K K' : SpaceKnot} (σ : KnotIsometry K K') (a : ℝ), σ.map = axisTurn a → σ.slope = 1 →
    ∀ c : ReebChord K, planar c.start.1 ≠ 0 →
      cap K' (σ.chord c) = (cap K c).conj σ.coordinates σ.frameSigns

private theorem speedJet_speedJet (a b : ℝ) (x) : speedJet a (speedJet b x) = speedJet (a * b) x :=
  Prod.ext rfl (funext fun i => by simp only [speedJet, smul_smul, mul_pow])

private theorem speedJet_one (x) : speedJet 1 x = x :=
  Prod.ext rfl (funext fun i => by simp only [speedJet, one_pow, one_smul])

private theorem speedFrame_trans (a b : ℝˣ) :
    (speedFrame a).trans (speedFrame b) = speedFrame (a * b) := by
  ext v i
  change v i * _ * _ = v i * _
  fin_cases i <;> simp [mul_assoc]

private theorem speedFrame_one : speedFrame 1 = .refl ℝ _ := by
  ext v i
  change v i * _ = v i
  fin_cases i <;> simp

/-- Chords with one jet have one operator. -/
theorem IsUniformCapping.eq_of_jet_eq {cap : ∀ K : SpaceKnot, ReebChord K → EndOperator}
    (h : IsUniformCapping cap J) {c : ReebChord K} {c' : ReebChord K'} (hc : c'.jet = c.jet) :
    cap K' c' = cap K c := by
  have := h.speed (a := 1) one_pos (hc.trans (speedJet_one c.jet).symm)
  rw [speedFrame_one] at this
  exact this

/-- A rotation keeps the frame of the cone. -/
private theorem frameSigns_eq {σ : KnotIsometry K K'} {a : ℝ} (h : σ.map = axisTurn a)
    (h1 : σ.slope = 1) : σ.frameSigns = .refl ℝ _ := by
  have h2 : σ.sign = 1 := by
    let e (i : Fin 3) : Space := EuclideanSpace.single i 1
    have h3 := σ.map_cross (e 0) (e 1)
    have h4 : cross (e 0) (e 1) = e 2 := by
      ext i
      fin_cases i <;> simp [e, cross, crossProduct]
    rw [h, cross_axisTurn, h4] at h3
    have h5 := congrFun (congrArg WithLp.ofLp h3) 2
    simpa [axisTurn_apply, Units.smul_def, e, eq_comm] using h5
  ext v i
  fin_cases i <;> simp [KnotIsometry.frameSigns_apply, h1, h2]

/-- **Capping operators for the chords of all knots**, for a structure that isometries keep. -/
theorem exists_isUniformCapping
    (hJ : ∀ (K K' : SpaceKnot) (σ : KnotIsometry K K'), σ.carry J = J) :
    ∃ cap, IsUniformCapping cap J := by
  let X := ℝ × (Fin 6 → Space)
  let S (x : X) : Set EndOperator := {E | ∃ (K : SpaceKnot) (c : ReebChord K)
    (C : FramedCapping J c) (b : ℝˣ), 0 < (b : ℝ) ∧ speedJet b c.jet = x ∧
      C.toEndOperator.conj (.refl ℂ Vec) (speedFrame b) = E}
  have : Nonempty EndOperator := ⟨(0, 0, ⟨0, 0⟩)⟩
  choose! E₀ hE₀ using fun (x) (h : (S x).Nonempty) => h
  -- jets and operators for other speeds, turned about the axis
  let τ (b : ℝˣ) (a : ℝ) (x : X) : X := speedJet b (x.1, fun i => axisTurn a (x.2 i))
  let act (b : ℝˣ) (a : ℝ) (E : EndOperator) : EndOperator :=
    E.conj (complexAction (axisTurn a)) (speedFrame b)
  have hτs (a b : ℝ) (x : X) : (speedJet b (x.1, fun i => axisTurn a (x.2 i))) =
      ((speedJet b x).1, fun i => axisTurn a ((speedJet b x).2 i)) :=
    Prod.ext rfl (funext fun i => (map_smul (axisTurn a) _ _).symm)
  have hcomp {a a' a'' : ℝ} (h : Complex.exp (a * Complex.I) =
      Complex.exp (a' * Complex.I) * Complex.exp (a'' * Complex.I)) (b b' : ℝˣ) :
      (∀ x, τ (b * b') a x = τ b a' (τ b' a'' x)) ∧
        ∀ E, act (b * b') a E = act b a' (act b' a'' E) := by
    refine ⟨fun x => ?_, fun E => ?_⟩
    · simp only [τ]
      rw [Units.val_mul, ← speedJet_speedJet, hτs a'' b', hτs a b']
      simp only [← axisTurn_eq_of_exp h]
    · simp only [act]
      rw [EndOperator.conj_conj, ← complexAction_comp (axisTurn_eq_of_exp h), speedFrame_trans,
        mul_comm]
  have hS {b : ℝˣ} (hb : 0 < (b : ℝ)) (a : ℝ) {x : X} {E : EndOperator} (h : E ∈ S x) :
      act b a E ∈ S (τ b a x) := by
    obtain ⟨K, c, C, b', hb', rfl, rfl⟩ := h
    let σ := KnotIsometry.turn K a
    have := σ.exists_framedCapping C
    rw [hJ] at this
    obtain ⟨C', hC'⟩ := this
    refine ⟨_, σ.chord c, C', b * b', mul_pos hb hb', ?_, ?_⟩
    · rw [σ.jet_chord rfl c, Units.val_mul, ← speedJet_speedJet]
      exact congrArg _ (hτs a b' c.jet)
    · rw [hC', frameSigns_eq rfl rfl, ← speedFrame_trans]
      rfl
  -- each jet comes from one with speed and angle `1` and `0`
  let θ (x : X) : ℝ := (planar (x.2 0)).arg
  let u (x : X) : ℝˣ := if h : ‖x.2 2‖ = 0 then 1 else .mk0 _ h
  have hu (x : X) : 0 < (u x : ℝ) := by
    simp only [u]
    split_ifs with h
    exacts [one_pos, (norm_nonneg _).lt_of_ne' h]
  have hu' {K : SpaceKnot} (c : ReebChord K) : (u c.jet : ℝ) = ‖c.jet.2 2‖ := by
    have h : ‖c.jet.2 2‖ ≠ 0 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 _)
    simp only [u, dif_neg h, Units.val_mk0]
  have hinv (x : X) : τ (u x) (θ x) (τ (u x)⁻¹ (-θ x) x) = x := by
    rw [← (hcomp (a := 0) (by rw [← Complex.exp_add]; simp) (u x) (u x)⁻¹).1, mul_inv_cancel]
    refine (speedJet_one _).trans (Prod.ext rfl (funext fun i => ?_))
    ext j
    fin_cases j <;> simp [axisTurn_apply]
  refine ⟨fun K c => act (u c.jet) (θ c.jet) (E₀ (τ (u c.jet)⁻¹ (-θ c.jet) c.jet)), ⟨?_, ?_, ?_⟩⟩
  · rintro K c ⟨C⟩
    have h1 : C.toEndOperator ∈ S c.jet :=
      ⟨K, c, C, 1, one_pos, speedJet_one _, by rw [speedFrame_one]; rfl⟩
    have h2 := hS (hu c.jet) (θ c.jet) (hE₀ _ ⟨_, hS (b := (u c.jet)⁻¹)
      (by rw [Units.val_inv_eq_inv_val]; exact inv_pos.2 (hu _)) (-θ c.jet) h1⟩)
    rw [hinv] at h2
    obtain ⟨K', c', C', b, hb, h3, h4⟩ := h2
    obtain ⟨C₁, h5⟩ := C'.exists_of_jet_eq hb h3.symm
    exact ⟨C₁, h5.trans h4⟩
  · intro K K' c c' a ha h
    have h1 : θ c'.jet = θ c.jet := by simp [θ, h, speedJet]
    have h2 : u c'.jet = a * u c.jet := Units.ext (by
      rw [hu', Units.val_mul, hu', h]
      simp [speedJet, norm_smul, abs_of_pos ha])
    have h3 : τ (a * u c.jet)⁻¹ (-θ c.jet) c'.jet = τ (u c.jet)⁻¹ (-θ c.jet) c.jet := by
      simp only [τ]
      rw [h, ← hτs, speedJet_speedJet, ← Units.val_mul, mul_inv_rev, inv_mul_cancel_right]
    simp only [h1, h2, h3, act]
    rw [← speedFrame_trans]
    rfl
  · intro K K' σ a hσ h1 c hc
    have h2 : (σ.chord c).jet = τ 1 a c.jet := (σ.jet_chord h1 c).trans
      (by rw [hσ]; exact (speedJet_one _).symm)
    have h3 : Complex.exp (θ (σ.chord c).jet * Complex.I) =
        Complex.exp (a * Complex.I) * Complex.exp (θ c.jet * Complex.I) := by
      have hz : ‖planar c.start.1‖ ≠ 0 := norm_ne_zero_iff.2 hc
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hz) ?_
      have h4 := Complex.norm_mul_exp_arg_mul_I (planar (axisTurn a c.start.1))
      rw [planar_axisTurn, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at h4
      have h5 : (σ.chord c).jet.2 0 = axisTurn a c.start.1 := by
        rw [h2]
        exact one_smul ℝ _
      simp only [θ, h5, planar_axisTurn]
      refine h4.trans ?_
      rw [mul_left_comm]
      exact congrArg _ (Complex.norm_mul_exp_arg_mul_I _).symm
    have h4 : u (σ.chord c).jet = u c.jet := Units.ext (by
      rw [hu', hu', σ.jet_chord h1 c]
      exact σ.map.norm_map _)
    have h5 : Complex.exp ((-θ c.jet : ℝ) * Complex.I) =
        Complex.exp ((-θ (σ.chord c).jet : ℝ) * Complex.I) * Complex.exp (a * Complex.I) := by
      rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_mul, neg_mul, Complex.exp_neg,
        Complex.exp_neg, h3, mul_inv_rev, inv_mul_cancel_right₀ (Complex.exp_ne_zero _)]
    have h6 := (hcomp h5 (u c.jet)⁻¹ 1).1 c.jet
    have h7 := (hcomp h3 1 (u c.jet)).2 (E₀ (τ (u c.jet)⁻¹ (-θ c.jet) c.jet))
    rw [mul_one, ← h2] at h6
    rw [one_mul] at h7
    simp only [h4, ← h6, h7]
    simp only [act]
    rw [frameSigns_eq hσ h1, KnotIsometry.coordinates, hσ, speedFrame_one]

end KnotContact

end
