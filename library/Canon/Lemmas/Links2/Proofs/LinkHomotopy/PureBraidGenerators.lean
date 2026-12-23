/-
The chord generators of the classes of configurations of strands and the official generators of the
pure braid group.
-/
import Canon.Lemmas.ConfigurationSpace.BraidGroupLoops
import Canon.Lemmas.LinkHomotopy.Decide.Rigidity
import Canon.Lemmas.Links2.Proofs.LinkHomotopy.Brunnian
import Canon.Lemmas.Links2.Proofs.LinkHomotopy.ChordBraid

/-!
# Chord generators and the generators of the pure braid group

Over points of a circle the proofs generate the group of the configurations of strands up to link
homotopy by the classes in which one strand runs along a chord around another one.  These are the
classes of the official generators `Braid.PureBraidGroup.A s t` of the pure braid group.

## Main results

* `exists_mulEquiv`: over the rational points of the circle the braid `A s t` gives the chord
  generator of the strands `s` and `t`.
* `exists_gens_eq`: over any points the set of the chord generators is the image of the set of the
  braids `A s t`.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres meridianCurve)
open LinkHomotopy
open LinkHomotopy.Plane (straightArc straightArc_apply meridianPath_apply)

noncomputable section

namespace Published2.Links.ChordLoop

open BraidClass (DiscConf braidClass moveOne_apply)
open EraseStrand (loopClass loopClass_eq_iff op_mapOfEq_loopClass_eq exists_loopClass_eq)
open _root_.Published2.Links.StringLinkMap (points moveOne)
open Braid (PureBraidGroup pureA)
open ConfigurationSpace (squeeze squeeze_of_le squeeze_injective continuous_squeeze norm_squeeze_le
  norm_squeeze_one_lt)
open UnorderedConfigurationSpace (continuous_tuple continuous_entry)

variable {n : ℕ}

/-! ### Configurations of points of the disc -/

/-- If `g` after `f` can be deformed to the identity with the base point fixed, then it keeps the
classes of loops. -/
theorem op_mapOfEq_comp_eq_self {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X}
    {y : Y} {f : C(X, Y)} {g : C(Y, X)} (hf : f x = y) (hg : g y = x) (H : C(I × X, X))
    (h0 : ∀ z, H (0, z) = g (f z)) (h1 : ∀ z, H (1, z) = z) (hx : ∀ u, H (u, x) = x)
    (q : (FundamentalGroup X x)ᵐᵒᵖ) : MonoidHom.op (FundamentalGroup.mapOfEq g hg)
      (MonoidHom.op (FundamentalGroup.mapOfEq f hf) q) = q := by
  obtain ⟨γ, rfl⟩ := exists_loopClass_eq q
  have hgf : x = g (f x) := by rw [hf, hg]
  let γ' : Path y y := (γ.map f.continuous).cast hf.symm hf.symm
  rw [op_mapOfEq_loopClass_eq (δ := γ') fun _ => rfl, op_mapOfEq_loopClass_eq
    (δ := (γ'.map g.continuous).cast hg.symm hg.symm) fun _ => rfl, loopClass_eq_iff]
  refine ⟨⟨⟨⟨fun z => H (z.1, γ z.2), by fun_prop⟩, fun t => h0 _, fun t => h1 _⟩, ?_⟩⟩
  rintro u t (rfl | rfl)
  · show H (u, γ 0) = g (f (γ 0))
    rw [γ.source, hx, ← hgf]
  · show H (u, γ 1) = g (f (γ 1))
    rw [γ.target, hx, ← hgf]

/-- The configurations of points of the disc as configurations of points of the plane. -/
def incl (n : ℕ) : C(DiscConf n, Conf n) :=
  ⟨fun w => ⟨fun k => w.1 k, Subtype.val_injective.comp w.2⟩,
    continuous_tuple fun k =>
      continuous_subtype_val.comp (continuous_entry k)⟩

/-- The configurations of points of the plane squeezed into the disc. -/
def squeezeIn (n : ℕ) : C(Conf n, DiscConf n) :=
  ⟨fun w => ⟨fun k => ⟨squeeze (1 / 2) 1 (w.1 k), mem_closedBall_zero_iff.2
      (norm_squeeze_one_lt (by norm_num) (by norm_num) _).le⟩,
    fun _ _ h => w.2 (squeeze_injective (by norm_num) (by norm_num) ⟨zero_le_one, le_rfl⟩
      (congrArg Subtype.val h))⟩,
    continuous_tuple fun k => Continuous.subtype_mk
      ((continuous_squeeze (by norm_num) (by norm_num)).comp (continuous_const.prodMk
        (continuous_entry k))) _⟩

/-- The points of the plane are squeezed into the disc while the points of the circle rest. -/
def squeezeConf (n : ℕ) : C(I × Conf n, Conf n) :=
  ⟨fun z => ⟨fun k => squeeze (1 / 2) (unitInterval.symm z.1) (z.2.1 k), fun _ _ h =>
      z.2.2 (squeeze_injective (by norm_num) (by norm_num) (unitInterval.symm z.1).2 h)⟩,
    continuous_tuple fun k =>
      (continuous_squeeze (by norm_num) (by norm_num)).comp
        (Continuous.prodMk (f := fun z : I × Conf n => ((unitInterval.symm z.1 : I) : ℝ))
          (by fun_prop) ((continuous_entry k).comp continuous_snd))⟩

/-- The squeezing of the plane maps the disc to itself. -/
def squeezeDisc (n : ℕ) : C(I × DiscConf n, DiscConf n) :=
  ⟨fun z => ⟨fun k => ⟨(squeezeConf n (z.1, incl n z.2)).1 k, mem_closedBall_zero_iff.2
      ((norm_squeeze_le (by norm_num) (by norm_num) (unitInterval.symm z.1).2 _).trans
        (mem_closedBall_zero_iff.1 (z.2.1 k).2))⟩,
      fun _ _ h => (squeezeConf n (z.1, incl n z.2)).2 (congrArg Subtype.val h)⟩,
    continuous_tuple fun k => Continuous.subtype_mk
      ((continuous_entry k).comp
        (by fun_prop : Continuous fun z : I × DiscConf n => squeezeConf n (z.1, incl n z.2))) _⟩

theorem squeezeConf_zero (w : Conf n) (k : Fin n) :
    (squeezeConf n (0, w)).1 k = squeeze (1 / 2) 1 (w.1 k) := by
  show squeeze (1 / 2) (unitInterval.symm 0 : I) (w.1 k) = _
  rw [unitInterval.symm_zero, Icc.coe_one]

theorem squeezeConf_one (w : Conf n) (k : Fin n) : (squeezeConf n (1, w)).1 k = w.1 k := by
  show squeeze (1 / 2) (unitInterval.symm 1 : I) (w.1 k) = _
  rw [unitInterval.symm_one, Icc.coe_zero, ConfigurationSpace.squeeze_zero]

theorem squeezeConf_circlePts (u : I) (k : Fin n) :
    (squeezeConf n (u, circlePts n)).1 k = (circlePts n).1 k :=
  squeeze_of_le _ (norm_ratPoint _).le

theorem incl_points (n : ℕ) : incl n (points (stdPoints n)) = circlePts n := rfl

theorem squeezeIn_circlePts (n : ℕ) : squeezeIn n (circlePts n) = points (stdPoints n) :=
  Subtype.ext (funext fun _ => Subtype.ext (squeeze_of_le 1 (norm_ratPoint _).le))

theorem squeezeDisc_eq {u : I} {w w' : DiscConf n}
    (h : ∀ k, (squeezeConf n (u, incl n w)).1 k = w'.1 k) : squeezeDisc n (u, w) = w' :=
  Subtype.ext (funext fun k => Subtype.ext (h k))

theorem squeezeDisc_points (u : I) :
    squeezeDisc n (u, points (stdPoints n)) = points (stdPoints n) :=
  squeezeDisc_eq fun _ => by
    rw [incl_points]
    exact squeezeConf_circlePts u _

/-- The fundamental group of the configurations of points of the disc is that of the configurations
of points of the plane. -/
def inclEquiv (n : ℕ) : (FundamentalGroup (DiscConf n) (points (stdPoints n)))ᵐᵒᵖ ≃*
    (FundamentalGroup (Conf n) (circlePts n))ᵐᵒᵖ :=
  MonoidHom.toMulEquiv (MonoidHom.op (FundamentalGroup.mapOfEq (incl n) (incl_points n)))
    (MonoidHom.op (FundamentalGroup.mapOfEq (squeezeIn n) (squeezeIn_circlePts n)))
    (MonoidHom.ext fun q => op_mapOfEq_comp_eq_self (incl_points n) (squeezeIn_circlePts n)
      (squeezeDisc n) (fun w => squeezeDisc_eq (squeezeConf_zero (incl n w)))
      (fun w => squeezeDisc_eq (squeezeConf_one (incl n w))) squeezeDisc_points q)
    (MonoidHom.ext fun q => op_mapOfEq_comp_eq_self (squeezeIn_circlePts n) (incl_points n)
      (squeezeConf n) (fun w => Subtype.ext (funext (squeezeConf_zero w)))
      (fun w => Subtype.ext (funext (squeezeConf_one w)))
      (fun u => Subtype.ext (funext (squeezeConf_circlePts u))) q)

/-- A loop of configurations of points of the disc. -/
theorem inclEquiv_loopClass {γ : Path (points (stdPoints n)) (points (stdPoints n))}
    {δ : Path (circlePts n) (circlePts n)} (h : ∀ t k, ((γ t).1 k : ℂ) = (δ t).1 k) :
    inclEquiv n (loopClass γ) = loopClass δ :=
  op_mapOfEq_loopClass_eq (f := incl n) (h := incl_points n) fun t => Subtype.ext (funext (h t))

/-- The meridian along a segment. -/
theorem meridianCurve_straightArc {x y : ℂ} {ε : ℝ} {τ : I} (hτ : (τ : ℝ) = 1 - ε) (t : I) :
    meridianCurve (straightArc x y) y τ t = chordPt x y ε t := by
  have ht := t.2
  have hm : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      straightArc x y (projIcc 0 1 zero_le_one (s * τ)) = y + (1 - s * τ : ℝ) * (x - y) :=
    fun s h0 h1 => by
      rw [straightArc_apply, projIcc_of_mem zero_le_one (⟨mul_nonneg h0 τ.2.1,
        mul_le_one₀ h1 τ.2.1 τ.2.2⟩ : s * (τ : ℝ) ∈ Icc (0 : ℝ) 1), Complex.real_smul]
      push_cast
      ring
  have hε : ε = 1 - τ := by rw [hτ]; ring
  subst hε
  unfold meridianCurve chordPt
  split_ifs with h h'
  · rw [hm _ (by linarith [ht.1]) (by linarith), wind,
      max_eq_left ((min_le_right _ _).trans (by linarith)), go,
      min_eq_right ((min_le_left _ _).trans (by linarith)), min_eq_left (by linarith), mul_zero,
      unit_zero, mul_one]
    congr 3
    ring
  · push Not at h
    rw [straightArc_apply, wind, min_eq_right (by linarith), max_eq_right (by linarith), go,
      min_eq_left (le_min (by linarith) (by linarith)), unit, Circle.coe_exp, Complex.real_smul]
    push_cast
    ring_nf
  · push Not at h h'
    rw [hm _ (by linarith [ht.2]) (by linarith), wind, min_eq_left (by linarith),
      max_eq_right zero_le_one, go, min_eq_right ((min_le_right _ _).trans (by linarith)),
      min_eq_right (by linarith), mul_one, unit_two, mul_one]
    congr 3
    ring

/-- **The generators of the pure braid group are the chord generators.**  The pure braid group is
the fundamental group of the configurations of points of the disc at the rational points of the
circle, in such a way that up to link homotopy the geometric braid of `A s t` is the configuration
in which the strand `s` runs along the chord around the strand `t`. -/
theorem exists_mulEquiv (n : ℕ) :
    ∃ Ψ : ↥(PureBraidGroup n) ≃* (FundamentalGroup (DiscConf n) (points (stdPoints n)))ᵐᵒᵖ,
      ∀ s t, s ≠ t → braidClass (stdPoints n) (Ψ (pureA s t)) = gen (stdPoints n) s t := by
  obtain ⟨ε, h⟩ := exists_isSmall n
  obtain ⟨ψ, hψ⟩ := exists_circle_mulEquiv h
  refine ⟨ψ.trans (inclEquiv n).symm, fun s t hst => ?_⟩
  let τ : I := ⟨1 - ε, by linarith [h.le_one], by linarith [h.pos]⟩
  have hτ : IsLassoAt (stdPoints n) s t τ := by
    have hr : ‖straightArc (centres (stdPoints n) s) (centres (stdPoints n) t) τ -
        centres (stdPoints n) t‖ ≤ ε := by
      rw [norm_straightArc_sub, sub_sub_cancel]
      refine mul_le_of_le_one_right h.pos.le ((norm_sub_le _ _).trans_eq ?_)
      rw [onCircle_stdPoints, onCircle_stdPoints]
      norm_num
    refine ⟨hst, fun e => ?_, by linarith [h.le], fun l hl => hr.trans_lt (h.lt l t hl)⟩
    have : 1 - ε = 1 := congrArg Subtype.val e
    linarith [h.pos]
  have key : ψ (pureA s t) = inclEquiv n (loopClass (moveOne s (lassoPath (stdPoints n) s t τ)
      fun u => (hτ.lassoPath_mem (onCircle_stdPoints n) u).2)) := by
    rw [hψ s t hst, chordClass_of_ne h hst]
    refine (inclEquiv_loopClass fun u k => (moveOne_apply _ u k).trans ?_).symm
    show _ = lasso (circlePts n).1 s t ε u k
    split_ifs with hk
    · subst hk
      rw [lasso_self, lassoPath, meridianPath_apply, meridianCurve_straightArc rfl]
      rfl
    · rw [lasso_of_ne _ _ _ _ hk]
      rfl
  rw [MulEquiv.trans_apply, key, MulEquiv.symm_apply_apply, gen_eq (onCircle_stdPoints n) hτ]
  rfl

/-! ### Other points of the circle -/

/-- The rational points of the circle are in counterclockwise order. -/
theorem strictMono_arg_ratPoint : StrictMono fun k : ℕ => (ratPoint k).arg := fun j k hjk => by
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  have him : ∀ l : ℕ, 0 ≤ (ratPoint l).im := fun l => by
    simp only [ratPoint]
    positivity
  have hne : ∀ l : ℕ, ratPoint l ≠ 0 := fun l h => by
    simpa [h] using norm_ratPoint l
  have hre : ∀ l : ℕ, (ratPoint l).re / ‖ratPoint l‖ = 2 / (1 + (l : ℝ) ^ 2) - 1 := fun l => by
    rw [norm_ratPoint]
    simp only [ratPoint]
    field_simp
    ring
  have hmem : ∀ l : ℕ, (ratPoint l).re / ‖ratPoint l‖ ∈ Icc (-1 : ℝ) 1 := fun l => by
    have h1 : 2 / (1 + (l : ℝ) ^ 2) ≤ 2 :=
      div_le_self zero_le_two (by nlinarith [sq_nonneg (l : ℝ)])
    have h2 : 0 < 2 / (1 + (l : ℝ) ^ 2) := by positivity
    rw [hre]
    constructor <;> linarith
  show (ratPoint j).arg < (ratPoint k).arg
  rw [Complex.arg_of_im_nonneg_of_ne_zero (him j) (hne j),
    Complex.arg_of_im_nonneg_of_ne_zero (him k) (hne k)]
  refine Real.strictAntiOn_arccos (hmem k) (hmem j) ?_
  rw [hre, hre]
  gcongr

/-- Points of the circle of radius one half in counterclockwise order can be moved to the rational
ones. -/
theorem carriesGen_of_strictMono {p : Fin n ↪ openDisc} (hp : OnCircle p)
    (h : StrictMono fun k => (centres p k).arg) : CarriesGen (stdPoints n) p := by
  let θ : I → Fin n → ℝ := fun u k =>
    (1 - (u : ℝ)) * (ratPoint (k : ℕ)).arg + u * (centres p k).arg
  have hθ : ∀ u, StrictMono (θ u) := fun u j k hjk => by
    have h1 : (ratPoint (j : ℕ)).arg < (ratPoint (k : ℕ)).arg := strictMono_arg_ratPoint hjk
    have h2 : (centres p j).arg < (centres p k).arg := h hjk
    rcases u.2.1.eq_or_lt with h0 | h0
    · simp only [θ, ← h0]
      linarith
    · have := mul_lt_mul_of_pos_left h2 h0
      have := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 u.2.2)
      simp only [θ]
      linarith
  have hmem : ∀ u k, θ u k ∈ Ioc (-Real.pi) Real.pi := fun u k =>
    (convex_Ioc (-Real.pi) Real.pi) (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)
      (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)
  have hn : ∀ u k, ‖(1 / 2 : ℂ) * Circle.exp (θ u k)‖ = 1 / 2 := fun u k => by simp
  let P : I → Fin n ↪ openDisc := fun u =>
    ⟨fun k => ⟨1 / 2 * Circle.exp (θ u k), mem_ball_zero_iff.2 (by rw [hn]; norm_num)⟩,
      fun j k e => (hθ u).injective (by
        have e1 : (Circle.exp (θ u j) : ℂ) = Circle.exp (θ u k) :=
          mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) (congrArg Subtype.val e)
        rw [← Circle.arg_exp (hmem u j).1 (hmem u j).2, ← Circle.arg_exp (hmem u k).1 (hmem u k).2,
          e1])⟩
  have hz : ∀ z : ℂ, ‖z‖ = 1 / 2 → (1 / 2 : ℂ) * Circle.exp z.arg = z := fun z hz => by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    push_cast at this
    rwa [Circle.coe_exp]
  have h0 : P 0 = stdPoints n := Embedding.ext fun k => Subtype.ext (by
    show (1 / 2 : ℂ) * Circle.exp (θ 0 k) = ratPoint (k : ℕ)
    simp only [θ, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact hz _ (norm_ratPoint _))
  have h1 : P 1 = p := Embedding.ext fun k => Subtype.ext (by
    show (1 / 2 : ℂ) * Circle.exp (θ 1 k) = centres p k
    simp only [θ, Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
    exact hz _ (hp k))
  rw [← h0, ← h1]
  exact carriesGen_of_path (fun u k => hn u k) fun k => by
    show Continuous fun u : I => (1 / 2 : ℂ) * Circle.exp (θ u k)
    fun_prop

/-- Renumbering the points renumbers the generators. -/
theorem exists_renumber {p : Fin n ↪ openDisc} (hp : OnCircle p) (e : Equiv.Perm (Fin n)) :
    ∃ h : ConfigClass (e.toEmbedding.trans p) →* ConfigClass p,
      ∀ j k, j ≠ k → h (gen (e.toEmbedding.trans p) j k) = gen p (e j) (e k) := by
  have key : ∀ q : Fin n ↪ openDisc, e.symm.toEmbedding.trans (e.toEmbedding.trans p) = q →
      ∃ h : ConfigClass (e.toEmbedding.trans p) →* ConfigClass q,
        ∀ j k, j ≠ k → h (gen (e.toEmbedding.trans p) j k) = gen q (e j) (e k) := by
    rintro q rfl
    refine ⟨restrictHom e.symm.toEmbedding, fun j k hjk => ?_⟩
    have := restrictHom_gen (hp.trans e.toEmbedding) e.symm.toEmbedding (e.injective.ne hjk)
    simpa using this
  exact key p (Embedding.ext fun k => congrArg p (e.apply_symm_apply k))

theorem pureA_symm (s t : Fin n) : pureA s t = pureA t s :=
  Subtype.ext (PureBraidGroup.A_symm s t)

/-- Off the circle the chord generators are trivial. -/
theorem gen_eq_one {p : Fin n ↪ openDisc} (hp : ¬OnCircle p) (j k : Fin n) : gen p j k = 1 :=
  dif_neg fun h => hp h.1

/-- **The chord generators are the images of the generators of the pure braid group**, for any
points of the open disc: some homomorphism from the pure braid group to the classes of
configurations of strands carries the set of the braids `A s t` to the set of the chord generators.
For points of the circle of radius one half it is onto; for other points the chord generators are
trivial. -/
theorem exists_gens_eq (p : Fin n ↪ openDisc) :
    ∃ ψ : ↥(PureBraidGroup n) →* ConfigClass p, (OnCircle p → Surjective ψ) ∧
      gens p = ψ '' {x | ∃ s t, s < t ∧ x = pureA s t} := by
  by_cases hp : OnCircle p
  · let f : Fin n → ℝ := fun i => (centres p i).arg
    have hf : Injective f := fun i j h =>
      centres_injective p (Complex.ext_norm_arg ((hp i).trans (hp j).symm) h)
    let e := Tuple.sort f
    obtain ⟨Ψ, hΨ⟩ := exists_mulEquiv n
    obtain ⟨h, hh⟩ := carriesGen_of_strictMono (hp.trans e.toEmbedding)
      ((Tuple.monotone_sort f).strictMono_of_injective (hf.comp e.injective))
    obtain ⟨r, hr⟩ := exists_renumber hp e
    let ψ := r.comp (h.comp ((braidClass (stdPoints n)).comp Ψ.toMonoidHom))
    have hψ : ∀ s t, s ≠ t → ψ (pureA s t) = gen p (e s) (e t) := fun s t hst => by
      show r (h (braidClass (stdPoints n) (Ψ (pureA s t)))) = _
      rw [hΨ s t hst, hh s t hst, hr s t hst]
    have hg : gens p = ψ '' {x | ∃ s t, s < t ∧ x = pureA s t} := by
      ext x
      constructor
      · rintro ⟨j, k, hkj, rfl⟩
        have hne : e.symm j ≠ e.symm k := e.symm.injective.ne hkj.ne'
        refine ⟨pureA (e.symm j) (e.symm k), ?_, by simp [hψ _ _ hne]⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        exacts [⟨_, _, hlt, rfl⟩, ⟨_, _, hlt, pureA_symm _ _⟩]
      · rintro ⟨_, ⟨s, t, hst, rfl⟩, rfl⟩
        rcases lt_or_gt_of_ne (e.injective.ne hst.ne) with hlt | hlt
        · exact ⟨_, _, hlt, by rw [pureA_symm, hψ t s hst.ne']⟩
        · exact ⟨_, _, hlt, (hψ s t hst.ne).symm⟩
    refine ⟨ψ, fun _ => MonoidHom.range_eq_top.1 (top_le_iff.1 ?_), hg⟩
    rw [← closure_gens_eq_top hp, Subgroup.closure_le, hg]
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · refine ⟨1, fun h => absurd h hp, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨j, k, hkj, rfl⟩
      exact ⟨_, ⟨k, j, hkj, rfl⟩, (gen_eq_one hp j k).symm⟩
    · rintro ⟨_, ⟨s, t, hst, rfl⟩, rfl⟩
      exact ⟨t, s, hst, gen_eq_one hp t s⟩

end Published2.Links.ChordLoop
