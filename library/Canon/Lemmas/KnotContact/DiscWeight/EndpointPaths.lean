/-
Endpoint paths of chords in coordinates of the conormal lift.
-/
import Canon.Lemmas.KnotContact.DiscWeight.Coordinates
import Canon.Lemmas.KnotContact.DiscWeight.ArcClasses
import Canon.Lemmas.KnotContact.DiscWeight.ChangeNormal
import Canon.Lemmas.KnotContact.TorusCoordinates

/-!
# Endpoint paths in coordinates

The coordinates on the conormal lift change by a well-defined amount along each path.  So endpoint
paths of all chords are the same as coordinates of the ends of the chords, up to those of the base
point, and the classes and weights of discs can be read off in coordinates.

## Main results

* `KnotContact.exists_changesBy`, `KnotContact.ChangesBy.eq`: the turn of a path.
* `KnotContact.exists_fits`, `KnotContact.exists_fits_of_coord`: endpoint paths give coordinates of
  the ends of the chords, and these give endpoint paths.
* `KnotContact.ConeDisc.existsUnique_hasArcClasses`: every disc has one tuple of classes.
* `KnotContact.ConeDisc.hasArcClasses_iff`: classes in coordinates.
* `KnotContact.ConeDisc.HasArcClasses.of_isSeifertNormal`: the classes do not depend on the Seifert
  normal field.
-/

open Set Filter Topology
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {b : unitConormal K}
  {x y : unitConormal K}

/-! ### Turns of paths -/

/-- Coordinates of a point of the lift. -/
theorem exists_coord (hN : IsSeifertNormal K N) (x : unitConormal K) :
    ∃ a : Fin 2 → ℝ, torusPoint K N (a 0) (a 1) = x :=
  have ⟨a, ha⟩ := exists_torusPoint hN x.2
  ⟨![a.1, a.2], ha⟩

/-- The coordinates give points of the lift. -/
theorem torusPoint_mem (h : IsSeifertNormal K N) (s θ : ℝ) :
    torusPoint K N s θ ∈ unitConormal K := by
  have hn := h.norm_eq_one s
  have hT : ‖unitTangent K s‖ = 1 := by
    rw [unitTangent, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s))]
  have hTN : ⟪unitTangent K s, N s⟫ = 0 := by
    rw [unitTangent, real_inner_smul_left, real_inner_comm, h.inner_deriv, mul_zero]
  have c1 : ∀ v w : Space, ⟪cross v w, v⟫ = 0 ∧ ⟪cross v w, w⟫ = 0 ∧
      ⟪cross v w, cross v w⟫ = ⟪v, v⟫ * ⟪w, w⟫ - ⟪v, w⟫ ^ 2 := fun v w => by
    simp only [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, LinearMap.mk₂_apply, Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  obtain ⟨a, b, c⟩ := c1 (unitTangent K s) (N s)
  rw [real_inner_self_eq_norm_sq (unitTangent K s), real_inner_self_eq_norm_sq (N s), hT, hn,
    hTN] at c
  refine ⟨s, rfl, ?_, ?_⟩
  · rw [torusPoint, norm_eq_sqrt_real_inner]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, b, c,
      real_inner_comm (cross (unitTangent K s) (N s)) (N s), real_inner_self_eq_norm_sq (N s), hn]
    rw [Real.sqrt_eq_one]
    linear_combination Real.cos_sq_add_sin_sq θ
  · have ed : deriv (K 0) s = ‖deriv (K 0) s‖ • unitTangent K s := by
      rw [unitTangent, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)),
        one_smul]
    rw [torusPoint, ed]
    simp [inner_add_left, real_inner_smul_left, real_inner_smul_right, a,
      real_inner_comm (unitTangent K s) (N s), hTN]

/-- The coordinates change by some amount along every path. -/
theorem exists_changesBy (hN : IsSeifertNormal K N) (γ : Path x y) : ∃ v, ChangesBy N γ v := by
  obtain ⟨L, hL, hf⟩ := (ConeDisc.isAngleMap_torusPoint hN).exists_lift (S := Icc 0 1)
    ordConnected_Icc (f := fun t => (γ (projIcc 0 1 zero_le_one t) : Phase))
    (continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)).continuousOn
    fun s _ => exists_coord hN _
  refine ⟨_, ⟨fun t => L t, continuousOn_iff_continuous_domRestrict.1 hL⟩, fun t => ?_, rfl⟩
  have := hf t t.2
  rwa [projIcc_val] at this

/-- They change by one amount along a path. -/
theorem ChangesBy.eq (hN : IsSeifertNormal K N) {γ : Path x y} {v w : Fin 2 → ℝ}
    (hv : ChangesBy N γ v) (hw : ChangesBy N γ w) : v = w := by
  obtain ⟨a, ha, rfl⟩ := hv
  obtain ⟨a', ha', rfl⟩ := hw
  have key := lift_sub_const hN (S := Icc 0 1) isPreconnected_Icc
    (f := fun t => (a (projIcc 0 1 zero_le_one t) 0, a (projIcc 0 1 zero_le_one t) 1))
    (g := fun t => (a' (projIcc 0 1 zero_le_one t) 0, a' (projIcc 0 1 zero_le_one t) 1))
    (by fun_prop) (by fun_prop) (fun s _ => by simp [ha, ha'])
    (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simp only [projIcc_left, projIcc_right, Prod.mk_sub_mk, Prod.mk.injEq] at key
  change a 0 0 - a' 0 0 = a 1 0 - a' 1 0 ∧ a 0 1 - a' 0 1 = a 1 1 - a' 1 1 at key
  ext l
  fin_cases l
  · simpa using by linarith [key.1]
  · simpa using by linarith [key.2]

/-- A path carries coordinates of its source to coordinates of its target. -/
theorem ChangesBy.torusPoint_eq_iff (hN : IsSeifertNormal K N) {γ : Path x y} {v a : Fin 2 → ℝ}
    (hv : ChangesBy N γ v) : torusPoint K N (a 0) (a 1) = x ↔
      torusPoint K N (a 0 + v 0) (a 1 + v 1) = y := by
  have hΦ := ConeDisc.isAngleMap_torusPoint hN
  obtain ⟨l, hl, rfl⟩ := hv
  have h0 := hl 0
  have h1 := hl 1
  rw [γ.source] at h0
  rw [γ.target] at h1
  rw [← h0, ← h1]
  have e1 := hΦ.eq_iff (v := a) (w := l 0)
  have e2 := hΦ.eq_iff (v := a + (l 1 - l 0)) (w := l 1)
  rw [show l 1 - (a + (l 1 - l 0)) = l 0 - a by abel] at e2
  exact e1.trans e2.symm

/-- Coordinates of two points are those of the ends of a path. -/
theorem exists_path_changesBy (hN : IsSeifertNormal K N) {v w : Fin 2 → ℝ}
    (hv : torusPoint K N (v 0) (v 1) = x) (hw : torusPoint K N (w 0) (w 1) = y) :
    ∃ γ : Path x y, ChangesBy N γ (w - v) := by
  let Φ : (Fin 2 → ℝ) → unitConormal K := fun v => ⟨_, torusPoint_mem hN (v 0) (v 1)⟩
  have hΦ : Continuous Φ := (ConeDisc.isAngleMap_torusPoint hN).continuous.subtype_mk _
  let line : C(I, Fin 2 → ℝ) := ⟨fun t => (1 - (t : ℝ)) • v + (t : ℝ) • w, by fun_prop⟩
  exact ⟨⟨⟨fun t => Φ (line t), hΦ.comp line.continuous⟩, by simpa [line, Φ] using Subtype.ext hv,
    by simpa [line, Φ] using Subtype.ext hw⟩, line, fun t => rfl, by simp [line]⟩

/-! ### Endpoint paths of all chords -/

/-- Along the endpoint paths the coordinates `P` of the ends of the chords change to `β`. -/
def Fits (N : ℝ → Space) (path : ∀ c : ReebChord K, CappingPath b c) (P : ∀ c, CappingCoord K N c)
    (β : Fin 2 → ℝ) : Prop :=
  ∀ c, ChangesBy N (path c).start (β - (P c).startAngles) ∧
    ChangesBy N (path c).finish (β - (P c).finishAngles)

/-- Endpoint paths give coordinates of the ends. -/
theorem exists_fits (hN : IsSeifertNormal K N) (path : ∀ c : ReebChord K, CappingPath b c) :
    ∃ P β, Fits N path P β := by
  obtain ⟨β, hβ⟩ := exists_coord hN b
  choose v hv using fun c => exists_changesBy hN (path c).start
  choose w hw using fun c => exists_changesBy hN (path c).finish
  have h1 (c) := ((hv c).torusPoint_eq_iff hN (a := β - v c)).2 (by simpa using hβ)
  have h2 (c) := ((hw c).torusPoint_eq_iff hN (a := β - w c)).2 (by simpa using hβ)
  refine ⟨fun c => ⟨(β 0 - v c 0, β 1 - v c 1), (β 0 - w c 0, β 1 - w c 1), h1 c, h2 c⟩, β,
    fun c => ⟨?_, ?_⟩⟩
  · convert hv c using 1
    ext l
    fin_cases l <;> simp [CappingCoord.startAngles]
  · convert hw c using 1
    ext l
    fin_cases l <;> simp [CappingCoord.finishAngles]

/-- Coordinates of the ends give endpoint paths. -/
theorem exists_fits_of_coord (hN : IsSeifertNormal K N) (P : ∀ c, CappingCoord K N c) :
    ∃ (b : unitConormal K) (path : ∀ c : ReebChord K, CappingPath b c), Fits N path P 0 := by
  let b : unitConormal K := ⟨_, torusPoint_mem hN 0 0⟩
  have h1 (c : ReebChord K) : ∃ γ : Path (⟨c.start, c.start_mem⟩ : unitConormal K) b,
      ChangesBy N γ (0 - (P c).startAngles) := exists_path_changesBy hN (P c).torusPoint_start rfl
  have h2 (c : ReebChord K) : ∃ γ : Path (⟨c.finish, c.finish_mem⟩ : unitConormal K) b,
      ChangesBy N γ (0 - (P c).finishAngles) := exists_path_changesBy hN (P c).torusPoint_finish rfl
  choose s hs using h1
  choose f hf using h2
  exact ⟨b, fun c => ⟨s c, f c⟩, fun c => ⟨hs c, hf c⟩⟩

/-! ### Classes and weights -/

variable {path : ∀ c : ReebChord K, CappingPath b c} {P : ∀ c, CappingCoord K N c} {β : Fin 2 → ℝ}

/-- The classes of the boundary arcs are their turns in coordinates, in the opposite order and
sense. -/
theorem ConeDisc.hasArcClasses_iff (D : ConeDisc K J) {hN : IsSeifertNormal K N}
    (h : Fits N path P β) {A : Fin (D.arity + 1) → Fin 2 → ℤ} :
    D.HasArcClasses hN path A ↔ D.HasArcTurns hN P fun j => -A j.rev := by
  have key (top bot : Fin 2 → ℝ) (left right : Fin D.arity → Fin 2 → ℝ)
      {start finish : ReebChord K → Fin 2 → ℝ} (hs : ∀ c, start c = β - (P c).startAngles)
      (hf : ∀ c, finish c = β - (P c).finishAngles) : IsTurnCount
      (Fin.cons (top + start D.positive) fun i => left i.rev + finish (D.negative i.rev))
      (Fin.snoc (fun i => right i.rev + start (D.negative i.rev)) (bot + finish D.positive)) A ↔
      HasTurns (Fin.cons (P D.positive).finishAngles fun i => (P (D.negative i)).startAngles)
      (Fin.snoc (fun i => (P (D.negative i)).finishAngles) (P D.positive).startAngles)
      (Fin.cons bot right) (Fin.snoc left top) fun j => -A j.rev := by
    have e1 (j : Fin (D.arity + 1)) : (Fin.cons (top + start D.positive) fun i =>
        left i.rev + finish (D.negative i.rev) : Fin (D.arity + 1) → Fin 2 → ℝ) j.rev = β +
        (Fin.snoc left top : Fin (D.arity + 1) → Fin 2 → ℝ) j -
        (Fin.snoc (fun i => (P (D.negative i)).finishAngles) (P D.positive).startAngles :
          Fin (D.arity + 1) → Fin 2 → ℝ) j := by
      induction j using Fin.lastCases with
      | last => simp [hs]; abel
      | cast i => simp [Fin.rev_castSucc, hf]; rw [Fin.rev_rev]; abel
    have e2 (j : Fin (D.arity + 1)) : (Fin.snoc (fun i => right i.rev + start (D.negative i.rev))
        (bot + finish D.positive) : Fin (D.arity + 1) → Fin 2 → ℝ) j.rev = β +
        (Fin.cons bot right : Fin (D.arity + 1) → Fin 2 → ℝ) j -
        (Fin.cons (P D.positive).finishAngles fun i => (P (D.negative i)).startAngles :
          Fin (D.arity + 1) → Fin 2 → ℝ) j := by
      induction j using Fin.cases with
      | zero => simp [hf]; abel
      | succ i => simp [Fin.rev_succ, hs]; rw [Fin.rev_rev]; abel
    have e3 : IsTurnCount
      (Fin.cons (top + start D.positive) fun i => left i.rev + finish (D.negative i.rev))
      (Fin.snoc (fun i => right i.rev + start (D.negative i.rev)) (bot + finish D.positive)) A ↔
        ∀ j l, _ := (Fin.revPerm.forall_congr_right (q := fun j => ∀ l, _ - _ = _)).symm
    rw [e3]
    refine forall₂_congr fun j l => ?_
    simp only [Fin.revPerm_apply, e1, e2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Int.cast_neg]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨L, top, bot, left, right, start, finish, h1, h2, h3, h4, h5, h6⟩
    exact ⟨L, top, bot, left, right, h1, h2, h3, h4, (key _ _ _ _
      (fun c => (h5 c).1.eq hN (h c).1) fun c => (h5 c).2.eq hN (h c).2).1 h6⟩
  · rintro ⟨L, top, bot, left, right, h1, h2, h3, h4, h6⟩
    exact ⟨L, top, bot, left, right, _, _, h1, h2, h3, h4, h,
      (key _ _ _ _ (fun _ => rfl) fun _ => rfl).2 h6⟩

/-- **The boundary arcs of a disc have one tuple of classes.** -/
theorem ConeDisc.existsUnique_hasArcClasses (D : ConeDisc K J) (hN : IsSeifertNormal K N)
    (path : ∀ c, CappingPath b c) : ∃! A, D.HasArcClasses hN path A := by
  obtain ⟨P, β, h⟩ := exists_fits hN path
  obtain ⟨A, hA⟩ := D.exists_hasArcClasses hN P
  refine ⟨fun j => -A j.rev, (D.hasArcClasses_iff h).2 (by simpa using hA), fun B hB => ?_⟩
  have := hasArcClasses_eq D ((D.hasArcClasses_iff h).1 hB) hA
  ext j l
  simpa [eq_neg_iff_add_eq_zero, neg_eq_iff_eq_neg] using congrFun (congrFun this j.rev) l

/-- **The classes do not depend on the Seifert normal field.** -/
theorem ConeDisc.HasArcClasses.of_isSeifertNormal {N' : ℝ → Space} {D : ConeDisc K J}
    {hN : IsSeifertNormal K N} {A : Fin (D.arity + 1) → Fin 2 → ℤ} (h : D.HasArcClasses hN path A)
    (hN' : IsSeifertNormal K N') : D.HasArcClasses hN' path A := by
  obtain ⟨φ, hφ, hp, hφN⟩ := hN.exists_periodic_angle hN'
  obtain ⟨P, β, hP⟩ := exists_fits hN path
  let T : (Fin 2 → ℝ) → Fin 2 → ℝ := fun a => ![a 0, a 1 - φ (a 0)]
  have hT : Continuous T := continuous_pi fun l => by
    fin_cases l
    · exact continuous_apply 0
    · exact (continuous_apply 1).sub (hφ.continuous.comp (continuous_apply 0))
  have turn {x y : unitConormal K} {γ : Path x y} {v : Fin 2 → ℝ}
      (hv : torusPoint K N (v 0) (v 1) = x) (h : ChangesBy N γ (β - v)) :
      ChangesBy N' γ (T β - T v) := by
    obtain ⟨a, ha, hav⟩ := h
    obtain ⟨n, hn⟩ := (exists_int_torusPoint hN
      ((ha 0).trans (by rw [γ.source, ← hv]))).2 0
    have h0 : φ (a 0 0) = φ (v 0) := by
      rw [show a 0 0 = v 0 + n * (2 * Real.pi) by linarith]
      exact hp.int_mul n (v 0)
    have h1 : φ (a 1 0) = φ (β 0) := by
      have := congrFun hav 0
      simp only [Pi.sub_apply] at this
      rw [show a 1 0 = β 0 + n * (2 * Real.pi) by linarith]
      exact hp.int_mul n (β 0)
    refine ⟨⟨fun t => T (a t), hT.comp a.continuous⟩, fun t => ?_, ?_⟩
    · rw [← ha t]
      simp [T, hφN]
    · ext l
      have := congrFun hav l
      fin_cases l <;> simp [T, h0, h1] at this ⊢ <;> linarith
  refine (D.hasArcClasses_iff (P := fun c => (P c).turnBack hφN) (β := T β) fun c => ⟨?_, ?_⟩).2
    (((D.hasArcClasses_iff hP).1 h).turnBack hN' hφ.continuous hp hφN)
  · exact turn (P c).torusPoint_start (hP c).1
  · exact turn (P c).torusPoint_finish (hP c).2

end KnotContact
