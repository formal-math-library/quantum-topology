/-
A two-cocycle of the punctured three-space with a primitive on the spinors.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LiftTransport
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularHomology.SimplexChain

/-!
# The class of a map to three-space without zeros

A map `G` of a space to `ℝ × ℂ` pulls back a two-cochain which is a cocycle on the simplices on
which `G` has no zero.  Its value on a triangle is the number of turns, along the boundary, of a
lift to spinors over the triangle against chosen lifts over the edges.  Where `G` has a lift to
spinors the cochain is the coboundary of the turns of that lift, and the turns of two lifts differ
by the turns of their factor up to a coboundary.  This is the class of `G` in second cohomology
for the fibration of the spinors over the sphere.

## Main definitions

* `SpinorCocycle.cochain`: the cochain of a map to `ℝ × ℂ`.
* `SpinorCocycle.liftCochain`: the turns of a lift to spinors.
* `SpinorCocycle.factorCochain`: the turns of a function without zeros.

## Main results

* `SpinorCocycle.singularCoboundary_liftCochain`: the primitive.
* `SpinorCocycle.singularCoboundary_cochain`: the cocycle.
* `SpinorCocycle.exists_liftCochain_sub`: two lifts.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex PoleDegree EulerVect
  FloerAnalysis.SpinClass FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
open scoped Real

universe u

noncomputable section

namespace FurtherProofs.RationalSurgery.SpinorCocycle

open FurtherProofs.RationalSurgery

/-! ### Logarithmic turns -/

/-- The turn of a function without zeros between two points, in full turns, read on a continuous
logarithm (zero if there is none). -/
def logTurn {Y : Type*} [TopologicalSpace Y] (f : Y → ℂ) (a b : Y) : ℝ :=
  open Classical in
  if h : ∃ l : Y → ℂ, Continuous l ∧ ∀ y, Complex.exp (l y) = f y then
    ((h.choose b).im - (h.choose a).im) / (2 * π) else 0

/-- The turn is read on any continuous logarithm. -/
theorem logTurn_eq {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {f l : Y → ℂ}
    (hl : Continuous l) (he : ∀ y, Complex.exp (l y) = f y) (a b : Y) :
    logTurn f a b = ((l b).im - (l a).im) / (2 * π) := by
  have h : ∃ l : Y → ℂ, Continuous l ∧ ∀ y, Complex.exp (l y) = f y := ⟨l, hl, he⟩
  rw [logTurn, dif_pos h]
  have hc := h.choose_spec
  have e := Complex.eq_of_forall_exp_eq_exp hc.1
    (hl.add (continuous_const (y := h.choose a - l a))) (fun y => ?_) (x₀ := a)
    (by simp)
  · rw [show h.choose b = l b + (h.choose a - l a) from congrFun e b]
    simp only [Complex.add_im, Complex.sub_im]
    ring
  · show Complex.exp (h.choose y) = Complex.exp (l y + (h.choose a - l a))
    rw [Complex.exp_add, Complex.exp_sub, hc.2, hc.2, he, he, div_self, mul_one]
    exact (he a).symm ▸ Complex.exp_ne_zero _

/-- A standard simplex is simply connected. -/
theorem simplyConnectedSpace_stdSimplex (n : ℕ) :
    SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  infer_instance

/-- A function without zeros on a standard simplex has a continuous logarithm. -/
theorem exists_log {n : ℕ} {f : stdSimplex ℝ (Fin (n + 1)) → ℂ} (hf : Continuous f)
    (h0 : ∀ t, f t ≠ 0) :
    ∃ l : stdSimplex ℝ (Fin (n + 1)) → ℂ, Continuous l ∧ ∀ t, Complex.exp (l t) = f t := by
  have := simplyConnectedSpace_stdSimplex n
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  exact CircleLog.exists_continuous_log f hf h0

/-- Turns of a product add up. -/
theorem logTurn_mul {n : ℕ} {f g : stdSimplex ℝ (Fin (n + 1)) → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hf0 : ∀ t, f t ≠ 0) (hg0 : ∀ t, g t ≠ 0)
    (a b : stdSimplex ℝ (Fin (n + 1))) :
    logTurn (fun t => f t * g t) a b = logTurn f a b + logTurn g a b := by
  obtain ⟨l, hl, hle⟩ := exists_log hf hf0
  obtain ⟨m, hm, hme⟩ := exists_log hg hg0
  rw [logTurn_eq hl hle, logTurn_eq hm hme,
    logTurn_eq (hl.add hm) fun t => by rw [Pi.add_apply, Complex.exp_add, hle, hme]]
  simp only [Pi.add_apply, Complex.add_im]
  ring

/-- A turn is the difference of the arguments up to an integer. -/
theorem exists_logTurn_sub_arg {n : ℕ} {f : stdSimplex ℝ (Fin (n + 1)) → ℂ} (hf : Continuous f)
    (h0 : ∀ t, f t ≠ 0) (a b : stdSimplex ℝ (Fin (n + 1))) :
    ∃ k : ℤ, (k : ℝ) = logTurn f a b -
      (Complex.arg (f b) / (2 * π) - Complex.arg (f a) / (2 * π)) := by
  obtain ⟨l, hl, hle⟩ := exists_log hf h0
  have hk : ∀ t, ∃ k : ℤ, (l t).im = Complex.arg (f t) + k * (2 * π) := fun t => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hle t).trans (Complex.exp_log (h0 t)).symm)
    exact ⟨k, by rw [hk]; simp [Complex.log_im]⟩
  obtain ⟨i, hi⟩ := hk a
  obtain ⟨j, hj⟩ := hk b
  refine ⟨j - i, ?_⟩
  rw [logTurn_eq hl hle, hi, hj]
  have := Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-! ### Lifts over simplices -/

/-- A chosen spinor of a vector. -/
def spinorAt (v : ℝ × ℂ) : ℂ × ℂ :=
  if len v + v.1 = 0 then (0, 1) else (((len v + v.1 : ℝ) : ℂ), v.2)

/-- The chosen spinor is a spinor. -/
theorem isSpinor_spinorAt (v : ℝ × ℂ) : IsSpinor v (spinorAt v) := by
  unfold spinorAt
  split_ifs with h
  · have hc : v.2 = 0 := by
      by_contra hc
      exact not_south_of_snd_ne_zero hc h
    refine ⟨?_, ?_⟩ <;> simp [hc, h]
  · refine ⟨?_, ?_⟩
    · rw [mul_comm, mul_conj_snd]
      ring
    · ring

/-- The chosen spinor is not zero. -/
theorem spinorAt_ne_zero (v : ℝ × ℂ) : spinorAt v ≠ 0 := by
  unfold spinorAt
  split_ifs with h
  · simp
  · exact fun e => h (Complex.ofReal_eq_zero.1 (congrArg Prod.fst e))

/-- A map of a standard simplex to `ℝ × ℂ` without zeros lifts to spinors. -/
theorem exists_simplexLift {n : ℕ} (p : C(stdSimplex ℝ (Fin (n + 1)), ℝ × ℂ))
    (h0 : ∀ t, p t ≠ 0) :
    ∃ L : stdSimplex ℝ (Fin (n + 1)) → ℂ × ℂ, Continuous L ∧
      ∀ t, IsSpinor (p t) (L t) ∧ L t ≠ 0 := by
  classical
  let S := stdSimplex ℝ (Fin (n + 1))
  let q : (Fin (n + 1) → ℝ) → ℝ × ℂ := fun x => if hx : x ∈ S then p ⟨x, hx⟩ else 0
  have hq : ∀ x : S, q x = p x := fun x => dif_pos x.2
  have hqc : ContinuousOn q S := continuousOn_iff_continuous_domRestrict.2 <| by
    rw [show S.domRestrict q = p from funext hq]
    exact p.continuous
  set e₀ : Fin (n + 1) → ℝ := Pi.single 0 1
  have he₀ : e₀ ∈ S := single_mem_stdSimplex ℝ 0
  have hmem : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ S, (1 - z.1) • z.2 + z.1 • e₀ ∈ S := fun z hz =>
    convex_stdSimplex ℝ _ hz.2 he₀ (by linarith [hz.1.2]) hz.1.1 (by ring)
  obtain ⟨s, hs, hsx, -⟩ := exists_lift_rel (isCompact_stdSimplex ℝ (Fin (n + 1)))
    (f := fun z : ℝ × (Fin (n + 1) → ℝ) => q ((1 - z.1) • z.2 + z.1 • e₀))
    (hqc.comp (by fun_prop) hmem) (fun z hz => by
      exact (hq ⟨(1 - z.1) • z.2 + z.1 • e₀, hmem z hz⟩).trans_ne (h0 _))
    (s₁ := fun _ => spinorAt (q e₀)) continuousOn_const fun x _ => by
      simp only [sub_self, zero_smul, one_smul, zero_add]
      exact ⟨isSpinor_spinorAt _, spinorAt_ne_zero _⟩
  refine ⟨fun t => s t.1, hs.domRestrict, fun t => ?_⟩
  obtain ⟨h1, h2⟩ := hsx t.1 t.2
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h1
  exact ⟨hq t ▸ h1, h2⟩

/-- A path of vectors without zeros lifts to spinors with the chosen ones at the two ends. -/
theorem exists_edgeLift (p : C(stdSimplex ℝ (Fin 2), ℝ × ℂ)) (h0 : ∀ t, p t ≠ 0) :
    ∃ L : stdSimplex ℝ (Fin 2) → ℂ × ℂ, Continuous L ∧
      (∀ t, IsSpinor (p t) (L t) ∧ L t ≠ 0) ∧
      ∀ i : Fin 2, L (stdSimplex.vertex i) = spinorAt (p (stdSimplex.vertex i)) := by
  obtain ⟨L, hL, hLx⟩ := exists_simplexLift p h0
  let f : Fin 2 → ℂ := fun i =>
    spinorFactor (L (stdSimplex.vertex i)) (spinorAt (p (stdSimplex.vertex i)))
  have hf : ∀ i, f i ≠ 0 := fun i => spinorFactor_ne_zero (h0 _) (hLx _).1 (hLx _).2
    (isSpinor_spinorAt _) (spinorAt_ne_zero _)
  let μ : stdSimplex ℝ (Fin 2) → ℂ := fun t =>
    Complex.exp ((t.1 0 : ℂ) * Complex.log (f 0) + (t.1 1 : ℂ) * Complex.log (f 1))
  have hμ : Continuous μ := by
    have h1 : ∀ i : Fin 2, Continuous fun t : stdSimplex ℝ (Fin 2) => t.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp (h1 0)).mul
      continuous_const).add ((Complex.continuous_ofReal.comp (h1 1)).mul continuous_const))
  have hμv : ∀ i : Fin 2, μ (stdSimplex.vertex i) = f i := fun i => by
    fin_cases i <;> simp [μ, stdSimplex.vertex, Complex.exp_log (hf _)]
  refine ⟨fun t => (μ t * (L t).1, μ t * (L t).2), (hμ.mul hL.fst).prodMk (hμ.mul hL.snd),
    fun t => ⟨(hLx t).1.mul _, fun e => (hLx t).2 (Prod.ext
      ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left (Complex.exp_ne_zero _))
      ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left (Complex.exp_ne_zero _)))⟩,
    fun i => ?_⟩
  show (μ (stdSimplex.vertex i) * _, μ (stdSimplex.vertex i) * _) = _
  rw [hμv]
  exact (eq_spinorFactor (h0 _) (hLx _).1 (hLx _).2 (isSpinor_spinorAt _)).symm

/-- The chosen lift of an edge. -/
def edgeLift (p : C(stdSimplex ℝ (Fin 2), ℝ × ℂ)) : stdSimplex ℝ (Fin 2) → ℂ × ℂ :=
  open Classical in if h : ∀ t, p t ≠ 0 then (exists_edgeLift p h).choose else fun _ => 0

/-- The properties of the chosen lift. -/
theorem edgeLift_spec {p : C(stdSimplex ℝ (Fin 2), ℝ × ℂ)} (h : ∀ t, p t ≠ 0) :
    Continuous (edgeLift p) ∧ (∀ t, IsSpinor (p t) (edgeLift p t) ∧ edgeLift p t ≠ 0) ∧
      ∀ i : Fin 2, edgeLift p (stdSimplex.vertex i) = spinorAt (p (stdSimplex.vertex i)) := by
  rw [edgeLift, dif_pos h]
  exact (exists_edgeLift p h).choose_spec

/-- The turn of a lift of an edge against the chosen one. -/
def edgeTurn (p : C(stdSimplex ℝ (Fin 2), ℝ × ℂ)) (L : stdSimplex ℝ (Fin 2) → ℂ × ℂ) : ℝ :=
  logTurn (fun t => spinorFactor (edgeLift p t) (L t)) (stdSimplex.vertex 0) (stdSimplex.vertex 1)

/-- A second lift of an edge turns by the turn of the factor more. -/
theorem edgeTurn_of_factor {p : C(stdSimplex ℝ (Fin 2), ℝ × ℂ)} (h0 : ∀ t, p t ≠ 0)
    {L L' : stdSimplex ℝ (Fin 2) → ℂ × ℂ} (hL : Continuous L) (hL' : Continuous L')
    (hx : ∀ t, IsSpinor (p t) (L t) ∧ L t ≠ 0) (hx' : ∀ t, IsSpinor (p t) (L' t) ∧ L' t ≠ 0) :
    edgeTurn p L' = edgeTurn p L + logTurn (fun t => spinorFactor (L t) (L' t))
      (stdSimplex.vertex 0) (stdSimplex.vertex 1) := by
  obtain ⟨he, hex, -⟩ := edgeLift_spec h0
  have hc : ∀ {A B : stdSimplex ℝ (Fin 2) → ℂ × ℂ}, Continuous A → Continuous B →
      (∀ t, A t ≠ 0) → Continuous fun t => spinorFactor (A t) (B t) := fun hA hB hA0 =>
    continuousOn_univ.1 (continuousOn_spinorFactor hA.continuousOn hB.continuousOn
      fun t _ => hA0 t)
  rw [edgeTurn, edgeTurn, ← logTurn_mul (hc he hL fun t => (hex t).2) (hc hL hL' fun t => (hx t).2)
    (fun t => spinorFactor_ne_zero (h0 t) (hex t).1 (hex t).2 (hx t).1 (hx t).2)
    (fun t => spinorFactor_ne_zero (h0 t) (hx t).1 (hx t).2 (hx' t).1 (hx' t).2)]
  congr 1
  funext t
  exact (spinorFactor_trans (h0 t) (hex t).1 (hex t).2 (hx t).1 (hx t).2 (hx' t).1).symm

/-- The sum of the turns of the faces of a triangle. -/
def triangleTurn (p : C(stdSimplex ℝ (Fin 3), ℝ × ℂ)) (L : stdSimplex ℝ (Fin 3) → ℂ × ℂ) : ℝ :=
  ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) • edgeTurn (p.comp (stdFace i)) (L ∘ stdFace i)

/-- The turns of the boundary do not depend on the lift over the triangle. -/
theorem triangleTurn_eq {p : C(stdSimplex ℝ (Fin 3), ℝ × ℂ)} (h0 : ∀ t, p t ≠ 0)
    {L L' : stdSimplex ℝ (Fin 3) → ℂ × ℂ} (hL : Continuous L) (hL' : Continuous L')
    (hx : ∀ t, IsSpinor (p t) (L t) ∧ L t ≠ 0) (hx' : ∀ t, IsSpinor (p t) (L' t) ∧ L' t ≠ 0) :
    triangleTurn p L' = triangleTurn p L := by
  have hf : Continuous fun t => spinorFactor (L t) (L' t) := continuousOn_univ.1
    (continuousOn_spinorFactor hL.continuousOn hL'.continuousOn fun t _ => (hx t).2)
  obtain ⟨l, hl, hle⟩ := exists_log hf fun t =>
    spinorFactor_ne_zero (h0 t) (hx t).1 (hx t).2 (hx' t).1 (hx' t).2
  have key : ∀ i : Fin 3, edgeTurn (p.comp (stdFace i)) (L' ∘ stdFace i) =
      edgeTurn (p.comp (stdFace i)) (L ∘ stdFace i) +
        ((l (stdSimplex.vertex (i.succAbove 1))).im -
          (l (stdSimplex.vertex (i.succAbove 0))).im) / (2 * π) := fun i => by
    have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
    have hv : ∀ m : Fin 2, stdFace i (stdSimplex.vertex m) = stdSimplex.vertex (i.succAbove m) :=
      fun m => stdSimplex.map_vertex _ _
    rw [edgeTurn_of_factor (fun t => h0 _) (hL.comp (stdFace i).continuous)
      (hL'.comp (stdFace i).continuous) (fun t => hx _) (fun t => hx' _),
      logTurn_eq (f := fun t => spinorFactor ((L ∘ stdFace i) t) ((L' ∘ stdFace i) t))
        (l := l ∘ stdFace i) (hl.comp (stdFace i).continuous) (fun t => hle _)]
    simp only [Function.comp_apply, hv]
  simp only [triangleTurn, key, Fin.sum_univ_three, zsmul_eq_mul]
  simp only [show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  ring

/-! ### The cochains -/

variable {X : Type u} [TopologicalSpace X]

open Classical in
/-- The cochain of a map to `ℝ × ℂ`: on a triangle, the turns of a lift along the boundary. -/
def cochain (G : C(X, ℝ × ℂ)) : singularCochain X ℤ 2 := fun σ =>
  if h : ∀ t, G.comp (toMap σ) t ≠ 0 then
    round (triangleTurn (G.comp (toMap σ)) (exists_simplexLift _ h).choose) else 0

/-- The argument, in full turns, of a lift against the chosen spinor. -/
def argAt (G : C(X, ℝ × ℂ)) (s : X → ℂ × ℂ) (x : X) : ℝ :=
  Complex.arg (spinorFactor (spinorAt (G x)) (s x)) / (2 * π)

/-- The real turns of a lift. -/
def realTurn (G : C(X, ℝ × ℂ)) (s : X → ℂ × ℂ) : singularCochain X ℝ 1 := fun σ =>
  edgeTurn (G.comp (toMap σ)) (s ∘ toMap σ)

/-- The turns of a lift to spinors, with the arguments of the ends removed. -/
def liftCochain (G : C(X, ℝ × ℂ)) (s : X → ℂ × ℂ) : singularCochain X ℤ 1 := fun σ =>
  round (realTurn G s σ -
    (argAt G s (toMap σ (stdSimplex.vertex 1)) - argAt G s (toMap σ (stdSimplex.vertex 0))))

/-- The turns of a function without zeros, with the arguments of the ends removed. -/
def factorCochain (c : X → ℂ) : singularCochain X ℤ 1 := fun σ =>
  round (logTurn (c ∘ toMap σ) (stdSimplex.vertex 0) (stdSimplex.vertex 1) -
    (Complex.arg (c (toMap σ (stdSimplex.vertex 1))) / (2 * π) -
      Complex.arg (c (toMap σ (stdSimplex.vertex 0))) / (2 * π)))

/-- A lift of `G` to spinors over a set on which `G` has no zero. -/
structure IsLift (G : C(X, ℝ × ℂ)) (s : X → ℂ × ℂ) (S : Set X) : Prop where
  /-- The lift is continuous on the set. -/
  continuousOn : ContinuousOn s S
  /-- It lifts `G`, which has no zero on the set. -/
  lifts : ∀ x ∈ S, G x ≠ 0 ∧ IsSpinor (G x) (s x) ∧ s x ≠ 0

variable {G : C(X, ℝ × ℂ)} {s s' : X → ℂ × ℂ} {S : Set X}

/-- A lift over a smaller set. -/
theorem IsLift.mono (h : IsLift G s S) {T : Set X} (hT : T ⊆ S) : IsLift G s T :=
  ⟨h.continuousOn.mono hT, fun x hx => h.lifts x (hT hx)⟩

/-- A lift restricted to a simplex in its set. -/
theorem IsLift.comp_toMap (h : IsLift G s S) {n : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (hσ : ∀ t, toMap σ t ∈ S) :
    Continuous (s ∘ toMap σ) ∧ ∀ t, G (toMap σ t) ≠ 0 ∧
      IsSpinor (G (toMap σ t)) (s (toMap σ t)) ∧ s (toMap σ t) ≠ 0 :=
  ⟨h.continuousOn.comp_continuous (toMap σ).continuous hσ, fun t => h.lifts _ (hσ t)⟩

/-- The integral turns of a lift differ from the real ones by the arguments of the ends. -/
theorem cast_liftCochain (h : IsLift G s S) {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    (hσ : ∀ t, toMap σ t ∈ S) :
    (liftCochain G s σ : ℝ) = realTurn G s σ -
      (argAt G s (toMap σ (stdSimplex.vertex 1)) - argAt G s (toMap σ (stdSimplex.vertex 0))) := by
  obtain ⟨hc, hx⟩ := h.comp_toMap hσ
  obtain ⟨he, hex, hev⟩ := edgeLift_spec (p := G.comp (toMap σ)) fun t => (hx t).1
  have hf : Continuous fun t => spinorFactor (edgeLift (G.comp (toMap σ)) t) (s (toMap σ t)) :=
    continuousOn_univ.1 (continuousOn_spinorFactor he.continuousOn hc.continuousOn
      fun t _ => (hex t).2)
  obtain ⟨k, hk⟩ := exists_logTurn_sub_arg hf
    (fun t => spinorFactor_ne_zero (hx t).1 (hex t).1 (hex t).2 (hx t).2.1 (hx t).2.2)
    (stdSimplex.vertex 0) (stdSimplex.vertex 1)
  rw [hev, hev] at hk
  simp only [liftCochain]
  have hk' : realTurn G s σ - (argAt G s (toMap σ (stdSimplex.vertex 1)) -
      argAt G s (toMap σ (stdSimplex.vertex 0))) = (k : ℝ) := hk.symm
  rw [hk', round_intCast]

/-- The integral turns of a function differ from the real ones by the arguments of the ends. -/
theorem cast_factorCochain {c : X → ℂ} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌}
    (hc : Continuous (c ∘ toMap σ)) (h0 : ∀ t, c (toMap σ t) ≠ 0) :
    (factorCochain c σ : ℝ) = logTurn (c ∘ toMap σ) (stdSimplex.vertex 0) (stdSimplex.vertex 1) -
      (Complex.arg (c (toMap σ (stdSimplex.vertex 1))) / (2 * π) -
        Complex.arg (c (toMap σ (stdSimplex.vertex 0))) / (2 * π)) := by
  obtain ⟨k, hk⟩ := exists_logTurn_sub_arg hc h0 (stdSimplex.vertex 0) (stdSimplex.vertex 1)
  simp only [factorCochain]
  have hk' : logTurn (c ∘ toMap σ) (stdSimplex.vertex 0) (stdSimplex.vertex 1) -
      (Complex.arg (c (toMap σ (stdSimplex.vertex 1))) / (2 * π) -
        Complex.arg (c (toMap σ (stdSimplex.vertex 0))) / (2 * π)) = (k : ℝ) := hk.symm
  rw [hk', round_intCast]

/-- The underlying map of a face. -/
theorem toMap_δ_eq {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (i : Fin (n + 2)) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = (toMap σ).comp (stdFace i) := by
  conv_lhs => rw [← ofMap_toMap σ, δ_ofMap, toMap_ofMap]
  rfl

/-- **The primitive**: on a triangle in a set with a lift, the cochain is the coboundary of the
turns of the lift. -/
theorem singularCoboundary_liftCochain (h : IsLift G s S)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌} (hσ : ∀ t, toMap σ t ∈ S) :
    singularCoboundary ℤ X ℤ 1 (liftCochain G s) σ = cochain G σ := by
  obtain ⟨hc, hx⟩ := h.comp_toMap hσ
  have h0 : ∀ t, G.comp (toMap σ) t ≠ 0 := fun t => (hx t).1
  obtain ⟨hLc, hLx⟩ := (exists_simplexLift _ h0).choose_spec
  have key : ((singularCoboundary ℤ X ℤ 1 (liftCochain G s) σ : ℤ) : ℝ) =
      triangleTurn (G.comp (toMap σ)) (exists_simplexLift _ h0).choose := by
    rw [← triangleTurn_eq h0 hLc hc hLx fun t => (hx t).2]
    have hface : ∀ i : Fin 3, ∀ t,
        toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) t ∈ S := fun i t => by
      rw [toMap_δ_eq]
      exact hσ _
    show ((∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
      liftCochain G s ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) : ℤ) : ℝ) = _
    simp only [Fin.sum_univ_three, smul_eq_mul, Int.cast_add, Int.cast_mul,
      cast_liftCochain h (hface _), realTurn, toMap_δ_eq, ContinuousMap.comp_apply,
      triangleTurn, zsmul_eq_mul]
    simp only [stdFace, ContinuousMap.coe_mk, stdSimplex.map_vertex,
      show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
      show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
      show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    ring_nf
    rfl
  rw [cochain, dif_pos h0, ← key, round_intCast]

/-- The turns of a lift on the faces of a simplex read on the standard simplex. -/
theorem cochain_comp {n : ℕ} (τ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (ρ : (TopCat.toSSet.obj (TopCat.of (stdSimplex ℝ (Fin (n + 1))))) _⦋2⦌) :
    cochain G (ofMap (τ.comp (toMap ρ))) = cochain (G.comp τ) ρ := by
  have e : G.comp (toMap (ofMap (τ.comp (toMap ρ)))) = (G.comp τ).comp (toMap ρ) := by
    rw [toMap_ofMap]
    rfl
  simp only [cochain]
  rw! (castMode := .all) [e]
  rfl

/-- **The cocycle**: the cochain is closed on the simplices without zeros of the map. -/
theorem singularCoboundary_cochain {τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌}
    (h0 : ∀ t, G (toMap τ t) ≠ 0) : singularCoboundary ℤ X ℤ 2 (cochain G) τ = 0 := by
  let Y := stdSimplex ℝ (Fin 4)
  let G' : C(Y, ℝ × ℂ) := G.comp (toMap τ)
  obtain ⟨L, hL, hLx⟩ := exists_simplexLift G' h0
  have hlift : IsLift G' L univ := ⟨hL.continuousOn, fun t _ => ⟨h0 t, hLx t⟩⟩
  let ι₄ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋3⦌ := ofMap (ContinuousMap.id Y)
  have hz := congrFun (LinearMap.congr_fun
    (show singularCoboundary ℤ Y ℤ 2 ∘ₗ singularCoboundary ℤ Y ℤ 1 = 0 from
      LinearMap.ext fun φ => singularCoboundary_singularCoboundary 1 φ) (liftCochain G' L)) ι₄
  refine Eq.trans ?_ hz
  show ∑ i : Fin 4, ((-1) ^ (i : ℕ) : ℤ) • cochain G ((TopCat.toSSet.obj (TopCat.of X)).δ i τ) =
    ∑ i : Fin 4, ((-1) ^ (i : ℕ) : ℤ) • singularCoboundary ℤ Y ℤ 1 (liftCochain G' L)
      ((TopCat.toSSet.obj (TopCat.of Y)).δ i ι₄)
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [singularCoboundary_liftCochain hlift fun _ => mem_univ _, ← cochain_comp (toMap τ)]
  congr 1

/-- **Two lifts**: their turns differ by the turns of the factor and a coboundary. -/
theorem exists_liftCochain_sub (h : IsLift G s S) (h' : IsLift G s' S) :
    ∃ k : X → ℤ, ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, (∀ t, toMap σ t ∈ S) →
      liftCochain G s' σ - liftCochain G s σ =
        factorCochain (fun x => spinorFactor (s x) (s' x)) σ +
          (k (toMap σ (stdSimplex.vertex 1)) - k (toMap σ (stdSimplex.vertex 0))) := by
  set c : X → ℂ := fun x => spinorFactor (s x) (s' x)
  refine ⟨fun x => round (Complex.arg (c x) / (2 * π) + argAt G s x - argAt G s' x),
    fun σ hσ => ?_⟩
  obtain ⟨hc, hx⟩ := h.comp_toMap hσ
  obtain ⟨hc', hx'⟩ := h'.comp_toMap hσ
  have hcc : Continuous (c ∘ toMap σ) := continuousOn_univ.1
    (continuousOn_spinorFactor hc.continuousOn hc'.continuousOn fun t _ => (hx t).2.2)
  have hc0 : ∀ t, c (toMap σ t) ≠ 0 := fun t =>
    spinorFactor_ne_zero (hx t).1 (hx t).2.1 (hx t).2.2 (hx' t).2.1 (hx' t).2.2
  have hint : ∀ x ∈ S, (round (Complex.arg (c x) / (2 * π) + argAt G s x - argAt G s' x) : ℝ) =
      Complex.arg (c x) / (2 * π) + argAt G s x - argAt G s' x := fun x hxS => by
    obtain ⟨g0, hs, hs0⟩ := h.lifts x hxS
    obtain ⟨-, hs', hs'0⟩ := h'.lifts x hxS
    set a := spinorFactor (spinorAt (G x)) (s x)
    set b := spinorFactor (spinorAt (G x)) (s' x)
    have hab : a * c x = b :=
      spinorFactor_trans g0 (isSpinor_spinorAt _) (spinorAt_ne_zero _) hs hs0 hs'
    have ha : a ≠ 0 := spinorFactor_ne_zero g0 (isSpinor_spinorAt _) (spinorAt_ne_zero _) hs hs0
    have hcx : c x ≠ 0 := spinorFactor_ne_zero g0 hs hs0 hs' hs'0
    have hang := Complex.arg_mul_coe_angle ha hcx
    rw [hab, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
    obtain ⟨m, hm⟩ := hang
    have : Complex.arg (c x) / (2 * π) + argAt G s x - argAt G s' x = ((-m : ℤ) : ℝ) := by
      have := Real.pi_ne_zero
      simp only [argAt]
      push_cast
      field_simp
      linear_combination -hm
    rw [this, round_intCast]
  have hturn : realTurn G s' σ = realTurn G s σ +
      logTurn (c ∘ toMap σ) (stdSimplex.vertex 0) (stdSimplex.vertex 1) :=
    edgeTurn_of_factor (fun t => (hx t).1) hc hc' (fun t => (hx t).2) fun t => (hx' t).2
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [cast_liftCochain h hσ, cast_liftCochain h' hσ, cast_factorCochain hcc hc0,
    hint _ (hσ _), hint _ (hσ _), hturn]
  ring

/-- The cochain only depends on the values of the map on the simplex. -/
theorem cochain_congr {G' : C(X, ℝ × ℂ)} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌}
    (h : ∀ t, G (toMap σ t) = G' (toMap σ t)) : cochain G σ = cochain G' σ := by
  have e : G.comp (toMap σ) = G'.comp (toMap σ) := ContinuousMap.ext h
  simp only [cochain]
  rw! (castMode := .all) [e]
  rfl

end FurtherProofs.RationalSurgery.SpinorCocycle
