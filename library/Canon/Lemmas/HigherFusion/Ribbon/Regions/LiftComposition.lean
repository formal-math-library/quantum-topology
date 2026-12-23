import Canon.Lemmas.HigherFusion.Ribbon.Regions.LiftSpaces

/-!
# Solid framings of composites

The composite of two framed maps has the products of their frames.  Its lift of the tangent
classifier is homotopic to the lift of the first map, on the vectors that the derivative of the
second one gives, followed by the lift of the second map.

## Main definitions

* `HigherFusion.Region.concatFrame f g u`: the matrices of the homotopy at the time `u`.
* `HigherFusion.Region.concatLifts C`: the composites with `C` with the second of the two lifts.

## Main results

* `HigherFusion.Region.isFibreHomotopy_concatLifts`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherBord Set
open scoped Matrix unitInterval

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (simplex)

/-- The time in the first of two homotopies: the second one waits for the share `u / (1 + u)`. -/
def early (u : ℝ) (t : I) : I := projIcc 0 1 zero_le_one ((1 + u) * t)

/-- The time in the second of two homotopies, which waits for the share `u / (1 + u)`. -/
def late (u : ℝ) (t : I) : I := projIcc 0 1 zero_le_one ((1 + u) * t - u)

/-- The first homotopy starts at the beginning. -/
theorem early_zero (u : ℝ) : early u 0 = 0 := by simp [early]

/-- The first homotopy comes to its end. -/
theorem early_one {u : ℝ} (hu : 0 ≤ u) : early u 1 = 1 :=
  projIcc_of_right_le _ (by simpa using hu)

/-- The first homotopy starts at once. -/
theorem early_pos {u : ℝ} (hu : 0 ≤ u) {t : I} (ht : 0 < t) : 0 < early u t := by
  have h : 0 < (1 + u) * (t : ℝ) := mul_pos (by linarith) ht
  refine Subtype.coe_lt_coe.1 ?_
  rw [early, coe_projIcc]
  exact lt_max_of_lt_right (lt_min one_pos h)

/-- The second homotopy starts at the beginning. -/
theorem late_zero {u : ℝ} (hu : 0 ≤ u) : late u 0 = 0 :=
  projIcc_of_le_left _ (by simpa using hu)

/-- The second homotopy comes to its end. -/
theorem late_one (u : ℝ) : late u 1 = 1 := by simp [late]

variable {P : ParameterSpace} {R K N : Region P}

/-- The products of the frames of two maps at the times `early` and `late`: for `u = 0` the frames
of the composite, for `u = 1` first those of `f` and then those of `g`. -/
def concatFrame (f : Map R K) (g : Map K N) (u : P.Point → ℝ) (x : P.Space) (t : I) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  g.frame (f.toTarget x) (late (u x.2) t) * f.frame x (early (u x.2) t)

/-- At the time zero these are the frames of the composite. -/
theorem concatFrame_zero (f : Map R K) (g : Map K N) {u : P.Point → ℝ} {x : P.Space}
    (hx : x ∈ (f.comp g).U) (hu : u x.2 = 0) (t : I) :
    concatFrame f g u x t = (f.comp g).frame x t := by
  rw [concatFrame, Map.comp_frame f g hx, hu]
  simp [early, late]

/-- These matrices are lifts of the tangent classifier of the composite. -/
theorem Map.isTangentLift_concat (f : Map R K) (g : Map K N) {u : P.Point → ℝ}
    (hu : Continuous u) (hu' : ∀ s, 0 ≤ u s) :
    IsTangentLift N (f.comp g).U (f.comp g).ψ ((f.comp g).frame · 0)
      ((f.comp g).U.indicator (overWalls N (f.comp g).ψ (concatFrame f g u))) := by
  have h := isFramedMap_iff.1 (f.comp g).isFramedMap
  have hg := isFramedMap_iff.1 g.isFramedMap
  have e : ∀ x ∈ (f.comp g).U, ∀ t, ∀ v ∈ N.tangentSpace ((f.comp g).ψ x, x.2),
      v ᵥ* (f.comp g).U.indicator (overWalls N (f.comp g).ψ (concatFrame f g u)) x t =
        v ᵥ* concatFrame f g u x t := fun x hx t v hv => by
    rw [indicator_of_mem hx, vecMul_overWalls hv]
  have h0 : ∀ x ∈ (f.comp g).U, concatFrame f g u x 0 = (f.comp g).frame x 0 := fun x hx => by
    rw [concatFrame, late_zero (hu' _), early_zero, Map.comp_frame f g hx]
  refine ⟨fun x hx => indicator_of_notMem hx _, fun x hx hw t => ?_, fun v => ?_,
    fun x hx t v hv hv0 => ?_, fun x hx v hv => ?_, fun x hx v hv => ?_⟩
  · rw [indicator_of_mem hx, overWalls_of_mem hw, frameMatrix_two]
  · refine ContinuousOn.congr (f := fun z : P.Space × I => v ᵥ* concatFrame f g u z.1 z.2) ?_
      fun z hz => e _ hz.1.1 _ _ hz.1.2
    have hu2 : Continuous fun z : P.Space × I => u z.1.2 :=
      hu.comp (continuous_snd.comp continuous_fst)
    have ht : Continuous fun z : P.Space × I => (1 + u z.1.2) * (z.2 : ℝ) :=
      (continuous_const.add hu2).mul (continuous_subtype_val.comp continuous_snd)
    have h1 : ContinuousOn (fun z : P.Space × I => f.frame z.1 (early (u z.1.2) z.2))
        ((f.comp g).U ×ˢ univ) :=
      f.isFramedMap.continuousOn.comp (f := fun z : P.Space × I => (z.1, early (u z.1.2) z.2))
        (continuous_fst.prodMk (continuous_projIcc.comp ht)).continuousOn
        fun z hz => ⟨hz.1.1, mem_univ _⟩
    have h2 : ContinuousOn (fun z : P.Space × I => g.frame (f.toTarget z.1) (late (u z.1.2) z.2))
        ((f.comp g).U ×ˢ univ) :=
      g.isFramedMap.continuousOn.comp
        (f := fun z : P.Space × I => (f.toTarget z.1, late (u z.1.2) z.2))
        (((f.continuousOn_ψ.prodMk continuous_snd.continuousOn).comp continuous_fst.continuousOn
          fun z hz => hz.1.1).prodMk (continuous_projIcc.comp (ht.sub hu2)).continuousOn)
        fun z hz => ⟨hz.1.2, mem_univ _⟩
    exact (Continuous.matrix_vecMul continuous_const continuous_id).comp_continuousOn
      ((h2.mul h1).mono fun z hz => ⟨hz.1.1, hz.2⟩)
  · rw [e x hx t v hv] at hv0
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with rfl | ht
    · rw [h0 x hx] at hv0
      exact h.1.eq_zero_of_vecMul hx hv hv0
    · have h1 := f.isFramedMap.det_pos x hx.1 _ (early_pos (hu' x.2) ht)
      rw [concatFrame, ← Matrix.vecMul_vecMul] at hv0
      have h2 := (Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
        (Ne.isUnit h1.ne'))) (hv0.trans (Matrix.zero_vecMul _).symm)
      rw [Map.comp_ψ f g hx] at hv
      refine (hg.2.isTangentLift hg.1).injective _ hx.2 (late (u x.2) t) v hv ?_
      rwa [indicator_of_mem hx.2, vecMul_overWalls hv]
  · rw [e x hx 0 v hv, h0 x hx]
  · rw [e x hx 1 v hv, concatFrame, late_one, early_one (hu' _), g.isFramedMap.frame_one _ hx.2,
      f.isFramedMap.frame_one _ hx.1, mul_one, Matrix.vecMul_one]

variable {l p q : ℕ} {R : Region (simplex l)} {K K' : Region (simplex 0)} {E : ParameterSpace}

/-- The composite of a simplex of framed maps with a framed map, with the lift at the time `u`. -/
def MapSimplex.concat (a : MapSimplex R K E p)
    (C : Map (K.pull (overSimplex E (p := p) (OrderHom.const _ 0)))
      (K'.pull (overSimplex E (OrderHom.const _ 0))))
    {u : ((simplex p).prod E).Point → ℝ} (hu : Continuous u) (hu' : ∀ s, 0 ≤ u s) :
    LiftSimplex R K' E p where
  param := a.param
  U := (a.toMap.comp C).U
  ψ := (a.toMap.comp C).ψ
  D x := (a.toMap.comp C).frame x 0
  L := (a.toMap.comp C).U.indicator
    (overWalls (K'.pull (overSimplex E (OrderHom.const _ 0))) (a.toMap.comp C).ψ
      (concatFrame a.toMap C u))
  isLinkMap := (isFramedMap_iff.1 (a.toMap.comp C).isFramedMap).1
  isTangentLift := a.toMap.isTangentLift_concat C hu hu'

/-- At the time zero this is the lift of the composite. -/
theorem MapSimplex.concat_zero (a : MapSimplex R K E p)
    (C : Map (K.pull (overSimplex E (p := p) (OrderHom.const _ 0)))
      (K'.pull (overSimplex E (OrderHom.const _ 0))))
    {u : ((simplex p).prod E).Point → ℝ} (hu : Continuous u) (hu' : ∀ s, 0 ≤ u s)
    (h : ∀ s, u s = 0) : a.concat C hu hu' = (a.compRight C).toLift :=
  LiftSimplex.ext rfl rfl rfl rfl (indicator_congr fun x hx => funext fun t =>
    overWalls_congr (concatFrame_zero a.toMap C hx (h x.2) t))

/-- Restriction of such a composite. -/
theorem MapSimplex.restrict_concat (α : Fin (q + 1) →o Fin (p + 1)) (a : MapSimplex R K E p)
    (C : Map (K.pull (overSimplex E (p := p) (OrderHom.const _ 0)))
      (K'.pull (overSimplex E (OrderHom.const _ 0))))
    (C' : Map (K.pull (overSimplex E (p := q) (OrderHom.const _ 0)))
      (K'.pull (overSimplex E (OrderHom.const _ 0))))
    (hU : C'.U = {x | (x.1, mapParam E α x.2) ∈ C.U})
    (hψ : ∀ x, C'.ψ x = C.ψ (x.1, mapParam E α x.2))
    (hF : ∀ x, C'.frame x = C.frame (x.1, mapParam E α x.2))
    {u : ((simplex p).prod E).Point → ℝ} (hu : Continuous u) (hu' : ∀ s, 0 ≤ u s)
    {v : ((simplex q).prod E).Point → ℝ} (hv : Continuous v) (hv' : ∀ s, 0 ≤ v s)
    (h : v = u ∘ mapParam E α) :
    (a.restrict α).concat C' hv hv' = (a.concat C hu hu').restrict α := by
  subst h
  obtain ⟨U, ψ, F, hA⟩ := C'
  obtain rfl : U = _ := hU
  obtain rfl : ψ = _ := funext hψ
  obtain rfl : F = _ := funext hF
  have e : overSimplex E (OrderHom.const (Fin (q + 1)) (0 : Fin 1)) = _ :=
    overSimplex_comp E (OrderHom.const (Fin (p + 1)) 0) α
  exact LiftSimplex.ext rfl rfl rfl rfl (congrArg (fun g =>
    indicator ((a.restrict α).toMap.comp ⟨_, _, _, hA⟩).U (overWalls (K'.pull g)
      ((a.restrict α).toMap.comp ⟨_, _, _, hA⟩).ψ
      (concatFrame (a.restrict α).toMap ⟨_, _, _, hA⟩ (u ∘ mapParam E α)))) e)

variable (C : Map K K')

/-- The target map over the parameters of a simplex. -/
def pullTarget (E : ParameterSpace) (p : ℕ) :
    Map (K.pull (overSimplex E (p := p) (OrderHom.const _ 0)))
      (K'.pull (overSimplex E (OrderHom.const _ 0))) :=
  C.pull _ (isSmooth_overSimplex E _)

/-- The homotopy of lifts of the composites with `C`. -/
def concatHomotopy : mapSSet R K E ⊗ Δ[1] ⟶ liftSSet R K' E where
  app L := TypeCat.ofHom fun z => MapSimplex.concat z.1 (pullTarget C E _)
    (continuous_timeAt E z.2) fun s => (timeAt_mem E z.2 s).1
  naturality L L' f := by
    ext z : 3
    have h := congrFun (overSimplex_comp E (OrderHom.const (Fin (L.unop.len + 1)) (0 : Fin 1))
      f.unop.toOrderHom)
    refine MapSimplex.restrict_concat f.unop.toOrderHom z.1 _ _ ?_ ?_ ?_
      (continuous_timeAt E z.2) (fun s => (timeAt_mem E z.2 s).1) (continuous_timeAt E _)
      (fun s => (timeAt_mem E _ s).1) (timeAt_map E z.2 f.unop.toOrderHom)
    · exact Set.ext fun x => iff_of_eq (congrArg (fun s => (x.1, s) ∈ C.U) (h x.2))
    · exact fun x => congrArg (fun s => C.ψ (x.1, s)) (h x.2)
    · exact fun x => congrArg (fun s => C.frame (x.1, s)) (h x.2)

/-- The composites with `C`, with the lift of the first map followed by that of `C`. -/
def concatLifts : mapSSet R K E ⟶ liftSSet R K' E :=
  SSet.ι₁ ≫ concatHomotopy C

/-- **The solid framing of a composite is homotopic to that of the first map followed by that of the
second one.** -/
theorem isFibreHomotopy_concatLifts :
    IsFibreHomotopy (mapProj R K E) (liftProj R K' E) (postcomp C ≫ toLifts R K' E)
      (concatLifts C) := by
  refine ⟨concatHomotopy C, rfl, ?_, rfl⟩
  ext L a : 5
  exact MapSimplex.concat_zero a (pullTarget C E _) (continuous_timeAt E _)
    (fun s => (timeAt_mem E _ s).1) fun s => clock_const_zero s.1

end HigherFusion.Region

end
