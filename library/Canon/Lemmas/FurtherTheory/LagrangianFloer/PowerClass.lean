/-
The vanishing cycles of a power of a coordinate.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SectionValues
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TrivialCover
import Mathlib.Analysis.Complex.Convex

/-!
# The vanishing cycles of a power of a coordinate

A point with a logarithm `w` of `z ^ n` has the `n`-th root of unity `z e ^ (-w / n)`.  So functions
on the roots of unity are functions on the logarithms, and they give the vanishing cycles of `z ^ n`
in degree zero.

## Main definitions

* `FurtherTheory.LagrangianFloer.powerClass`: the vanishing cycle of a function on the roots of
  unity.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal Set

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- The exchange of the sheets over the logarithms. -/
theorem sheetSwap_logSheets {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
    (hp : IsDoubleCovering p) (f : U → ℂ) (y : {y : Q × ℂ // Complex.exp y.2 = f (p y.1)}) :
    ((isDoubleCovering_logSheets hp f).sheetSwap y).1 = (hp.sheetSwap y.1.1, y.1.2) := by
  refine Prod.ext ?_ (congrArg (fun b => b.1.2)
    ((isDoubleCovering_logSheets hp f).apply_otherPoint y))
  exact map_sheetSwap (hp := hp) (hp' := isDoubleCovering_logSheets hp f)
    (G := fun b => b.1.1) (m := fun y => y.1.1) (fun _ => rfl)
      (fun _ _ h h' => Subtype.ext (Prod.ext h' (congrArg (fun b => b.1.2) h))) y

section Root

variable {V : Type} {n : ℕ} {f : ℂ × V → ℂ}

/-- The logarithms of a function on the sheets of the trivial double cover. -/
abbrev LogPoint (f : ℂ × V → ℂ) : Type :=
  {y : ((ℂ × V) × Bool) × ℂ // Complex.exp y.2 = f y.1.1}

variable (n) in
/-- The root of unity of a logarithm of `z ^ n`. -/
def logRoot (y : LogPoint f) : ℂ :=
  y.1.1.1.1 * Complex.exp (-(y.1.2 / n))

theorem logRoot_pow (hn : n ≠ 0) (hf : ∀ z, f z = z.1 ^ n) (y : LogPoint f) :
    logRoot n y ^ n = 1 := by
  have h : Complex.exp y.1.2 = y.1.1.1.1 ^ n := y.2.trans (hf _)
  rw [logRoot, mul_pow, ← h, ← Complex.exp_nat_mul, ← Complex.exp_add,
    show y.1.2 + n * -(y.1.2 / n) = 0 by field_simp; ring, Complex.exp_zero]

/-- There are finitely many roots of unity. -/
theorem discreteTopology_roots (hn : n ≠ 0) : DiscreteTopology {ζ : ℂ // ζ ^ n = 1} := by
  have : Finite {ζ : ℂ // ζ ^ n = 1} :=
    ((Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset fun _ hζ =>
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)).2 hζ)).to_subtype
  infer_instance

variable (hn : n ≠ 0) (hf : ∀ z, f z = z.1 ^ n)

/-- The point on the first sheet with the root of unity `ζ` and the logarithm `w`. -/
def logPoint {ζ : ℂ} (hζ : ζ ^ n = 1) (z : ℂ × V) : LogPoint f :=
  ⟨(((ζ * Complex.exp (z.1 / n), z.2), true), z.1), by
    rw [hf, mul_pow, hζ, one_mul, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]⟩

theorem logPoint_logRoot (y : LogPoint f) (hy : y.1.1.2 = true) :
    logPoint hn hf (logRoot_pow hn hf y) (y.1.2, y.1.1.1.2) = y := by
  refine Subtype.ext (Prod.ext (Prod.ext (Prod.ext ?_ rfl) hy.symm) rfl)
  show y.1.1.1.1 * Complex.exp (-(y.1.2 / n)) * Complex.exp (y.1.2 / n) = y.1.1.1.1
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem logRoot_logPoint {ζ : ℂ} (hζ : ζ ^ n = 1) (z : ℂ × V) :
    logRoot n (logPoint hn hf hζ z) = ζ := by
  show ζ * Complex.exp (z.1 / n) * Complex.exp (-(z.1 / n)) = ζ
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

variable [TopologicalSpace V]

theorem continuous_logPoint {ζ : ℂ} (hζ : ζ ^ n = 1) : Continuous (logPoint hn hf hζ) := by
  unfold logPoint
  fun_prop

include hn hf in
theorem isLocallyConstant_logRoot {k : Type} (g : Bool → ℂ → k) :
    IsLocallyConstant fun y : LogPoint f => g y.1.1.2 (logRoot n y) := by
  have := discreteTopology_roots hn
  let r : LogPoint f → Bool × {ζ : ℂ // ζ ^ n = 1} := fun y =>
    (y.1.1.2, ⟨logRoot n y, logRoot_pow hn hf y⟩)
  have hr : Continuous r := by
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
    unfold logRoot
    fun_prop
  exact ((IsLocallyConstant.iff_continuous r).2 hr).comp fun z => g z.1 z.2.1

theorem cond_not_mul {k : Type} [Ring k] (b : Bool) (r : k) :
    cond (!b) 1 (-1) * r = -(cond b 1 (-1) * r) := by
  cases b <;> simp

variable (k : Type) [CommRing k]

/-- A function on the roots of unity as a function on the logarithms of `z ^ n`. -/
def rootFunction (W : Opens (TopCat.of (ℂ × V))) :
    (ℂ → k) →ₗ[k] logFunctions k (isDoubleCovering_fst (ℂ × V)) f W where
  toFun g := ⟨fun y => cond y.1.1.1.2 1 (-1) * g (logRoot n y.1),
    (isLocallyConstant_logRoot hn hf fun b ζ => cond b 1 (-1) * g ζ).comp_continuous
      continuous_subtype_val, fun y h h' => by
    have e := (sheetSwap_logSheets (isDoubleCovering_fst (ℂ × V)) f y).trans
      (congrArg (·, y.1.2) (sheetSwap_fst y.1.1))
    exact (congrArg (fun z : ((ℂ × V) × Bool) × ℂ => cond z.1.2 (1 : k) (-1) *
      g (z.1.1.1 * Complex.exp (-(z.2 / n)))) e).trans (cond_not_mul y.1.1.2 (g (logRoot n y)))⟩
  map_add' g g' := Subtype.ext (funext fun y => mul_add _ _ _)
  map_smul' r g := Subtype.ext (funext fun y => mul_left_comm _ _ _)

variable {P : TopCat.{0}} (i : P ⟶ TopCat.of (ℂ × V)) (x : P)

/-- The vanishing cycle of `z ^ n` in degree zero which is given by a function on the roots of
unity. -/
def powerClass : (ℂ → k) →ₗ[k] ((stalkFunctor k x).obj ((vanishingCycleFunctor k
    (U := TopCat.of (ℂ × V)) f i).obj (localSystem k (isDoubleCovering_fst (ℂ × V))))).homology 0 :=
  sectionClass k (isDoubleCovering_fst (ℂ × V)) f i ⊤ trivial ∘ₗ rootFunction hn hf k ⊤

end Root

section Values

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {f : ℂ × V → ℂ} (hn : n ≠ 0)
  (hf : ∀ z, f z = z.1 ^ n)

omit [NormedSpace ℝ V] in
theorem logPoint_mem_ball {c : ℂ × V} (h₀ : c.1 = 0) {ε : ℝ} (hε : 0 < ε) {ζ : ℂ} (hζ : ζ ^ n = 1)
    (z : ℂ × V) : (logPoint hn hf hζ z).1.1.1 ∈ Metric.ball c ε ↔
      z ∈ {w : ℂ | w.re < n * Real.log ε} ×ˢ Metric.ball c.2 ε := by
  have h₁ : dist (ζ * Complex.exp (z.1 / n)) c.1 = Real.exp (z.1.re / n) := by
    rw [h₀, dist_zero_right, norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ hn, one_mul,
      Complex.norm_exp, Complex.div_natCast_re]
  have h₂ : dist (ζ * Complex.exp (z.1 / n)) c.1 < ε ↔ z.1.re < n * Real.log ε := by
    rw [h₁, ← Real.lt_log_iff_exp_lt hε, div_lt_iff₀' (by positivity)]
  exact (Metric.mem_ball.trans max_lt_iff).trans (and_congr h₂ Iff.rfl)

variable {k : Type} [CommRing k]

/-- Near a zero, the functions on the logarithms are functions on the roots of unity. -/
theorem exists_rootFunction_eq {W : Opens (TopCat.of (ℂ × V))} {c : ℂ × V} (hc : c ∈ W)
    (h₀ : c.1 = 0) (s : logFunctions k (isDoubleCovering_fst (ℂ × V)) f W) :
    ∃ (B : Opens (TopCat.of (ℂ × V))) (e : B ⟶ W) (_ : c ∈ B) (g : ℂ → k),
      resLogFunction k _ f e s = rootFunction hn hf k B g := by
  obtain ⟨ε, hε, hW⟩ := Metric.isOpen_iff.1 W.2 c hc
  let D : Set (ℂ × V) := {w | w.re < n * Real.log ε} ×ˢ Metric.ball c.2 ε
  have hD : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.1
    ((convex_halfSpace_re_lt _).prod (convex_ball c.2 ε)).isPreconnected
  have hmem {ζ : ℂ} (hζ : ζ ^ n = 1) (z : ℂ × V) :
      (logPoint hn hf hζ z).1.1.1 ∈ Metric.ball c ε ↔ z ∈ D := logPoint_mem_ball hn hf h₀ hε hζ z
  let σ {ζ : ℂ} (hζ : ζ ^ n = 1) (z : D) : logSheets (Prod.fst : (ℂ × V) × Bool → ℂ × V) f ⁻¹'
      (logPart f W) := ⟨logPoint hn hf hζ z, hW ((hmem hζ z).2 z.2)⟩
  have hσ {ζ : ℂ} (hζ : ζ ^ n = 1) (z z' : D) : s.1 (σ hζ z) = s.1 (σ hζ z') :=
    have h : Continuous (σ hζ) :=
      ((continuous_logPoint hn hf hζ).comp continuous_subtype_val).subtype_mk _
    (s.2.1.comp_continuous h).apply_eq_of_preconnectedSpace z z'
  let z₀ : D := ⟨((n * Real.log ε - 1 : ℝ), c.2), by simp [D, hε]⟩
  let g : ℂ → k := fun ζ => if hζ : ζ ^ n = 1 then s.1 (σ hζ z₀) else 0
  have hg {ζ : ℂ} (hζ : ζ ^ n = 1) : g ζ = s.1 (σ hζ z₀) := dif_pos hζ
  have key (y : LogPoint f) (hy : y.1.1.1 ∈ Metric.ball c ε) (h : y.1.1.2 = true) :
      s.1 ⟨y, hW hy⟩ = g (logRoot n y) := by
    have e := logPoint_logRoot hn hf y h
    have hz := (hmem (logRoot_pow hn hf y) (y.1.2, y.1.1.1.2)).1
      ((congrArg (fun y : LogPoint f => y.1.1.1 ∈ Metric.ball c ε) e).mpr hy)
    rw [hg (logRoot_pow hn hf y), ← hσ (logRoot_pow hn hf y) ⟨_, hz⟩ z₀]
    exact congrArg s.1 (Subtype.ext e.symm)
  refine ⟨⟨Metric.ball c ε, Metric.isOpen_ball⟩, homOfLE hW, Metric.mem_ball_self hε, g,
    Subtype.ext (funext fun ⟨y, hy⟩ => ?_)⟩
  show s.1 ⟨y, hW hy⟩ = cond y.1.1.2 1 (-1) * g (logRoot n y)
  by_cases h : y.1.1.2 = true
  · rw [key y hy h, h, cond_true, one_mul]
  · let y' : LogPoint f := ⟨((y.1.1.1, true), y.1.2), y.2⟩
    have h' : y.1.1.2 = false := by simpa using h
    have e : (isDoubleCovering_logSheets (isDoubleCovering_fst (ℂ × V)) f).sheetSwap y' = y :=
      Subtype.ext ((sheetSwap_logSheets (isDoubleCovering_fst (ℂ × V)) f y').trans
        (congrArg (·, y.1.2) ((sheetSwap_fst y'.1.1).trans (Prod.ext rfl h'.symm))))
    rw [h', cond_false, neg_one_mul]
    exact (congrArg s.1 (Subtype.ext e.symm)).trans
      ((s.2.2 y' (hW hy) (e.symm ▸ hW hy)).trans (congrArg Neg.neg (key y' hy rfl)))

variable {P : TopCat.{0}} {i : P ⟶ TopCat.of (ℂ × V)} {x : P} (hx : (i x).1 = 0)
include hx

/-- **Every vanishing cycle of `z ^ n` in degree zero is given by a function on the roots of
unity.** -/
theorem surjective_powerClass : Function.Surjective (powerClass hn hf k i x) := fun b => by
  obtain ⟨W, hW, s, rfl⟩ := exists_sectionClass_eq b
  obtain ⟨B, e, hB, g, hg⟩ := exists_rootFunction_eq hn hf hW hx s
  exact ⟨g, (sectionClass_res ⊤ (rootFunction hn hf k ⊤ g) (homOfLE le_top) hB).symm.trans
    ((congrArg (sectionClass k _ f i B hB) hg.symm).trans (sectionClass_res W s e hB))⟩

/-- **Only the constant functions give no vanishing cycles.** -/
theorem powerClass_eq_zero_iff (g : ℂ → k) :
    powerClass hn hf k i x g = 0 ↔ ∃ r, ∀ ζ, ζ ^ n = 1 → g ζ = r := by
  refine (sectionClass_eq_zero_iff (i := i) (x := x) ⊤ trivial (rootFunction hn hf k ⊤ g)).trans
    ⟨?_, ?_⟩
  · rintro ⟨W, hW, e, t, ht⟩
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 W.2 _ hW
    have h₁ : PreconnectedSpace (Metric.ball (i x) ε) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball (i x) ε).isPreconnected
    let σ : Metric.ball (i x) ε → Prod.fst ⁻¹' (W : Set (ℂ × V)) := fun z => ⟨(z.1, true), hB z.2⟩
    have hσ : Continuous σ := (by fun_prop : Continuous fun z : Metric.ball (i x) ε =>
      (z.1, true)).subtype_mk _
    refine ⟨t.1 (σ ⟨i x, Metric.mem_ball_self hε⟩), fun ζ hζ => ?_⟩
    let y := logPoint hn hf hζ ((n * Real.log ε - 1 : ℝ), (i x).2)
    have hy : y.1.1.1 ∈ Metric.ball (i x) ε :=
      (logPoint_mem_ball hn hf hx hε hζ _).2 (by simp [hε])
    have h₂ : cond true 1 (-1) * g (logRoot n y) = t.1 (σ ⟨y.1.1.1, hy⟩) :=
      congrFun (congrArg Subtype.val ht) ⟨y, hB hy⟩
    rw [logRoot_logPoint, cond_true, one_mul] at h₂
    exact h₂.trans ((t.2.1.comp_continuous hσ).apply_eq_of_preconnectedSpace _ _)
  · rintro ⟨r, hr⟩
    refine ⟨⊤, trivial, 𝟙 _, ⟨fun y => cond y.1.2 1 (-1) * r,
      (IsLocallyConstant.of_discrete fun b => cond b 1 (-1) * r).comp_continuous
        (continuous_snd.comp continuous_subtype_val), fun y h h' => ?_⟩,
          Subtype.ext (funext fun y => ?_)⟩
    · exact (congrArg (fun z : (ℂ × V) × Bool => cond z.2 (1 : k) (-1) * r) (sheetSwap_fst y)).trans
        (cond_not_mul y.2 r)
    · exact congrArg (_ * ·) (hr _ (logRoot_pow hn hf y.1))

end Values

section Map

variable {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] {n n' a : ℕ} {f : ℂ × V → ℂ}
  {f' : ℂ × V' → ℂ} (hn : n ≠ 0) (hf : ∀ z, f z = z.1 ^ n) (hn' : n' ≠ 0)
  (hf' : ∀ z, f' z = z.1 ^ n') {G : C(ℂ × V', ℂ × V)} {b c d : ℂ} (hG : ∀ z, (G z).1 = b * z.1 ^ a)
  (ha : n' = a * n) {l : C(expCover (U := TopCat.of (ℂ × V')) f', ℂ)}
  (hl : ∀ y, Complex.exp (l y) = f ((TopCat.ofHom G : TopCat.of _ ⟶ TopCat.of _) y.1.1))
  (hc : ∀ y, l y = y.1.2 + c) (hd : d = b * Complex.exp (-(c / n))) {k : Type} [CommRing k]
  (g : ℂ → k)
include hG ha hc hd

theorem logFunctionMap_rootFunction :
    logFunctionMap k (isDoubleCovering_fst (ℂ × V)) (isDoubleCovering_fst (ℂ × V')) (G := G)
        (m := G.prodMap (.id Bool)) (fun _ => rfl)
          (fun _ _ h h' => Prod.ext h (Prod.ext_iff.1 h').2) hl ⊤ (rootFunction hn hf k ⊤ g) =
      rootFunction hn' hf' k ⊤ fun ζ => g (d * ζ ^ a) := by
  refine Subtype.ext (funext fun y => congrArg (fun ζ => cond y.1.1.1.2 1 (-1) * g ζ) ?_)
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have ha₀ : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hn' (by rw [ha, h, zero_mul])
  have h : -((y.1.1.2 + c) / n) = -(c / n) + a * -(y.1.1.2 / n') := by
    rw [ha]
    push_cast
    field_simp
    ring
  show (G y.1.1.1.1).1 * Complex.exp (-(l (logSheets _ _ y.1) / n)) =
    d * (y.1.1.1.1.1 * Complex.exp (-(y.1.1.2 / n'))) ^ a
  rw [hG, hc, mul_pow, ← Complex.exp_nat_mul, hd]
  show b * _ * Complex.exp (-((y.1.1.2 + c) / n)) = _
  rw [h, Complex.exp_add]
  ring

/-- **Maps of vanishing cycles compose the functions on the roots of unity**; the choice of another
logarithm is the monodromy. -/
theorem homologyMap_powerClass {P P' : TopCat.{0}} {i : P ⟶ TopCat.of (ℂ × V)}
    {i' : P' ⟶ TopCat.of (ℂ × V')} {j : P' ⟶ P} (h : j ≫ i = i' ≫ TopCat.ofHom G) (x : P') :
    HomologicalComplex.homologyMap (germsMap (vanishingCyclesMap k h hl (localSystemMap k
        (isDoubleCovering_fst (ℂ × V)) (isDoubleCovering_fst (ℂ × V')) G (G.prodMap (.id Bool))
          (fun _ => rfl) fun _ _ h h' => Prod.ext h (Prod.ext_iff.1 h').2)) x) 0
            (powerClass hn hf k i (j x) g) =
      powerClass hn' hf' k i' x fun ζ => g (d * ζ ^ a) := by
  have h₁ := homologyMap_sectionClass (k := k) (hp := isDoubleCovering_fst (ℂ × V))
    (hp' := isDoubleCovering_fst (ℂ × V')) (m := G.prodMap (.id Bool)) (fun _ => rfl)
      (fun _ _ h h' => Prod.ext h (Prod.ext_iff.1 h').2) hl h (x := x) ⊤ trivial trivial
        (rootFunction hn hf k ⊤ g)
  have h₂ := logFunctionMap_rootFunction hn hf hn' hf' hG ha hl hc hd g
  exact h₁.trans (congrArg (sectionClass k (isDoubleCovering_fst (ℂ × V')) f' i' ⊤ trivial) h₂)

end Map

section Manifold

open scoped Manifold ContDiff

/-- The zeros of the powers of the first coordinate. -/
abbrev firstZeros (V : Type) : Set (ℂ × V) := {z | z.1 = 0}

/-- The map `(z, v) ↦ (b z ^ a, A v)`, which is branched at the zeros of `z` for `a > 1`. -/
def branchedMap {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] (a : ℕ+) (b : ℂ)
    (A : C(V', V)) : C(ℂ × V', ℂ × V) :=
  ⟨fun z => (b * z.1 ^ (a : ℕ), A z.2), by fun_prop⟩

theorem mapsTo_branchedMap {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] (a : ℕ+) (b : ℂ)
    (A : C(V', V)) : MapsTo (branchedMap a b A) (firstZeros V') (firstZeros V) := fun _ hz =>
  (congrArg (fun w => b * w ^ (a : ℕ)) hz).trans ((congrArg (b * ·) (zero_pow a.ne_zero)).trans
    (mul_zero b))

variable (k : Type) [CommRing k] (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (n : ℕ+)

/-- The function `z ^ n` on `ℂ × V`. -/
def firstPower : C^ω⟮𝓘(ℂ, ℂ × V), ℂ × V; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun z => z.1 ^ (n : ℕ), ContDiff.contMDiff (by fun_prop)⟩

theorem firstPower_eq_zero : ∀ z ∈ firstZeros V, firstPower V n z = 0 := fun _ hz =>
  (congrArg (· ^ (n : ℕ)) hz).trans (zero_pow n.ne_zero)

theorem firstPower_branchedMap {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V'] (a : ℕ+)
    {b : ℂ} (hb : b ^ (n : ℕ) = 1) (A : C(V', V)) (z : ℂ × V') :
    firstPower V' (a * n) z = firstPower V n (branchedMap a b A z) := by
  show z.1 ^ (a * n : ℕ) = (b * z.1 ^ (a : ℕ)) ^ (n : ℕ)
  rw [mul_pow, hb, one_mul, pow_mul]

/-- The vanishing cycles of `z ^ n`, with constant coefficients. -/
abbrev powerCycles : SheafComplex k (TopCat.of (firstZeros V)) :=
  vanishingCycles k (firstPower V n) (isDoubleCovering_fst (ℂ × V)) (firstPower_eq_zero V n)

/-- The inclusion of the zeros. -/
abbrev zerosInclusion : TopCat.of (firstZeros V) ⟶ TopCat.of (ℂ × V) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

variable {V} (x : firstZeros V)

/-- The vanishing cycle of `z ^ n` at a zero which is given by a function on the roots of unity: its
value at a point with the logarithm `w` of `z ^ n` is the one at `z e ^ (-w / n)`. -/
def rootClass : (ℂ → k) →ₗ[k]
    ((stalkFunctor k (U := TopCat.of (firstZeros V)) x).obj (powerCycles k V n)).homology 0 :=
  powerClass (f := firstPower V n) n.ne_zero (fun _ => rfl) k (zerosInclusion V) x

/-- **Every vanishing cycle of `z ^ n` in degree zero is given by a function on the roots of
unity.** -/
theorem surjective_rootClass : Function.Surjective (rootClass k n x) :=
  surjective_powerClass (f := firstPower V n) (i := zerosInclusion V) n.ne_zero (fun _ => rfl) x.2

/-- **Only the constant functions give no vanishing cycles.** -/
theorem rootClass_eq_zero_iff (g : ℂ → k) :
    rootClass k n x g = 0 ↔ ∃ r, ∀ ζ : ℂ, ζ ^ (n : ℕ) = 1 → g ζ = r :=
  powerClass_eq_zero_iff (f := firstPower V n) (i := zerosInclusion V) n.ne_zero (fun _ => rfl) x.2
    g

/-- **Maps of vanishing cycles of powers**: another choice of the logarithm is the monodromy. -/
theorem homologyMap_rootClass {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V'] (a : ℕ+)
    {b c d : ℂ} (hd : d = b * Complex.exp (-(c / n))) (A : C(V', V))
    {j : TopCat.of (firstZeros V') ⟶ TopCat.of (firstZeros V)}
    (h : j ≫ zerosInclusion V = zerosInclusion V' ≫ TopCat.ofHom (branchedMap a b A))
    {l : C(expCover (U := TopCat.of (ℂ × V')) (firstPower V' (a * n)), ℂ)}
    (hl : ∀ y, Complex.exp (l y) = firstPower V n (branchedMap a b A y.1.1))
    (hc : ∀ y, l y = y.1.2 + c) (x : firstZeros V') (g : ℂ → k) :
    HomologicalComplex.homologyMap (germsMap (vanishingCyclesMap k h hl (localSystemMap k
        (isDoubleCovering_fst (ℂ × V)) (isDoubleCovering_fst (ℂ × V')) (branchedMap a b A)
          ((branchedMap a b A).prodMap (.id Bool)) (fun _ => rfl)
            fun _ _ h h' => Prod.ext h (Prod.ext_iff.1 h').2)) x) 0 (rootClass k n (j x) g) =
      rootClass k (a * n) x fun ζ => g (d * ζ ^ (a : ℕ)) :=
  homologyMap_powerClass (f := firstPower V n) (f' := firstPower V' (a * n))
    (G := branchedMap a b A) n.ne_zero (fun _ => rfl) (a * n).ne_zero (fun _ => rfl) (fun _ => rfl)
      (PNat.mul_coe a n) hl hc hd g h x

end Manifold

end FurtherTheory.LagrangianFloer

end
