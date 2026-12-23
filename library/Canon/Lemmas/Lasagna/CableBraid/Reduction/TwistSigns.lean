/-
The sign of the twist of two opposite strands from the transfer along a cup.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.TwistCharacter
import Canon.Lemmas.Lasagna.PairStrands

/-!
# The twist of opposite strands is trivial

Loops of a cable that keep off an arc `C` between the places of a further pair act on it as on the
cable with that pair, if they act there by a scalar.  The full turn of the two innermost strands can
be flattened off the arc, so it acts by the same sign `s` in both cables.  A strand carried once
round the whole component winds round one more opposite strand in the larger cable, so `s = 1`.

## Main definitions and results

* `Lasagna.encircleLoop`: the innermost positive strand carried once round all others.
* `Lasagna.oppositeWinding_encircleLoop`: it winds round every negative strand once.
* `Lasagna.Theory.classMap_neighbourTwist_eq_id_of_addPair`: the twist is trivial.
-/

open Metric Set Function Real
open scoped unitInterval

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {l : Fin m}

/-- The multiple of the imaginary part by `t`. -/
def squeezeIm (t : ℝ) (z : ℂ) : ℂ := ⟨z.re, t * z.im⟩

theorem continuous_squeezeIm : Continuous fun p : ℝ × ℂ => squeezeIm p.1 p.2 := by
  have e : (fun p : ℝ × ℂ => squeezeIm p.1 p.2) =
      fun p => (p.2.re : ℂ) + ((p.1 * p.2.im : ℝ) : ℂ) * Complex.I :=
    funext fun p => Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_snd)).add
    ((Complex.continuous_ofReal.comp (continuous_fst.mul
      (Complex.continuous_im.comp continuous_snd))).mul continuous_const)

theorem squeezeIm_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {Q : Strand k → ℂ}
    (hQ : Q ∈ strandConfigurations k) :
    (fun a => squeezeIm t (Q a)) ∈ strandConfigurations k := by
  refine ⟨fun a => lt_of_le_of_lt ?_ (hQ.1 a), fun a b hi h => hQ.2 a b hi ?_⟩
  · rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, squeezeIm]
    nlinarith [mul_le_one₀ ht.2 ht.1.le ht.2, mul_self_nonneg (Q a).im]
  · simp only [squeezeIm, Complex.mk.injEq] at h
    exact Complex.ext h.1 (mul_left_cancel₀ ht.1.ne' h.2)

theorem squeezeIm_of_im_eq_zero (t : ℝ) {z : ℂ} (hz : z.im = 0) : squeezeIm t z = z :=
  Complex.ext rfl (by simp [squeezeIm, hz])

theorem Strand.im_point (a : Strand k) : a.point.im = 0 := by
  rw [← Strand.ofReal_re_point, Complex.ofReal_im]

/-- A loop with all imaginary parts multiplied by `t`. -/
def squeezePath {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf) :
    Path (1 : CablePerm k).conf (1 : CablePerm k).conf where
  toFun u := ⟨_, squeezeIm_mem ht (p u).2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun a => continuous_squeezeIm.comp
    (continuous_const.prodMk ((continuous_apply a).comp
      (continuous_subtype_val.comp p.continuous)))) _
  source' := Subtype.ext (funext fun a => by
    show squeezeIm t ((p 0).1 a) = _
    rw [Path.source]
    exact squeezeIm_of_im_eq_zero t (Strand.im_point _))
  target' := Subtype.ext (funext fun a => by
    show squeezeIm t ((p 1).1 a) = _
    rw [Path.target]
    exact squeezeIm_of_im_eq_zero t (Strand.im_point _))

/-- A squeezed loop has the class of the loop. -/
theorem mk_squeezePath {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf) :
    Path.Homotopic.Quotient.mk (squeezePath ht p) = Path.Homotopic.Quotient.mk p := by
  have hts : ∀ r : I, (1 - (r : ℝ)) + (r : ℝ) * t ∈ Ioc (0 : ℝ) 1 := fun r => by
    constructor
    · nlinarith [r.2.1, r.2.2, ht.1, mul_nonneg r.2.1 ht.1.le]
    · nlinarith [r.2.1, r.2.2, ht.2]
  refine (Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun z => ⟨_, squeezeIm_mem (hts z.1) (p z.2).2⟩
    continuous_toFun := Continuous.subtype_mk (continuous_pi fun a => continuous_squeezeIm.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
      ((continuous_apply a).comp (continuous_subtype_val.comp
        (p.continuous.comp continuous_snd))))) _
    map_zero_left := fun u => Subtype.ext (funext fun a => by
      show squeezeIm _ _ = _
      apply Complex.ext <;> simp [squeezeIm])
    map_one_left := fun u => Subtype.ext (funext fun a => by
      show squeezeIm _ _ = squeezeIm t _
      simp)
    prop' := fun r u hu => Subtype.ext (funext fun a => by
      show squeezeIm _ ((p u).1 a) = _
      refine squeezeIm_of_im_eq_zero _ ?_
      rcases hu with rfl | hu
      · rw [Path.source]
        exact Strand.im_point _
      · rw [mem_singleton_iff] at hu
        subst hu
        rw [Path.target]
        exact Strand.im_point _) }⟩).symm

theorem exchangePoint_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {f : ι → κ}
    (hf : Injective f) {x : κ → ℝ} {y : ι → ℝ} (hxy : ∀ c, x (f c) = y c) (a b : ι) (z : ℂ)
    (c : ι) : exchangePoint x (f a) (f b) z (f c) = exchangePoint y a b z c := by
  simp [exchangePoint, hf.eq_iff, hxy]

/-! ### The further pair -/

theorem Strand.rank_old {a : Strand k} (ha : a.1 = l) :
    (Strand.old l a).rank = a.rank + 1 := by
  subst ha
  obtain ⟨l, j | j⟩ := a
  · show (addPair k l).2 l + j.val = k.2 l + j.val + 1
    rw [(Strand.addPair_self k l).2]
    omega
  · show (addPair k l).2 l - 1 - j.val = k.2 l - 1 - j.val + 1
    rw [(Strand.addPair_self k l).2]
    omega

theorem Strand.rank_born (k : (Fin m → ℕ) × (Fin m → ℕ)) (l : Fin m) (c : Bool) :
    (Strand.born k l c).rank = if c then k.2 l + k.1 l + 1 else 0 := by
  cases c <;> simp [Strand.rank, Strand.born, addPair]
  omega

/-- Places with a further pair at rest. -/
def addRestingPair (l : Fin m) (Q : Strand k → ℂ) : Strand (addPair k l) → ℂ :=
  Function.extend (Strand.old l) Q Strand.point

theorem addRestingPair_old (Q : Strand k → ℂ) (a : Strand k) :
    addRestingPair l Q (Strand.old l a) = Q a :=
  Strand.old_injective.extend_apply _ _ a

theorem addRestingPair_born (Q : Strand k → ℂ) (c : Bool) :
    addRestingPair l Q (Strand.born k l c) = (Strand.born k l c).point :=
  extend_apply' _ _ _ fun ⟨a, h⟩ => Strand.old_ne_born a c h

theorem addRestingPair_mem {Q : Strand k → ℂ} (hQ : Q ∈ strandConfigurations k)
    (hne : ∀ a : Strand k, a.1 = l → ∀ c, Q a ≠ (Strand.born k l c).point) :
    addRestingPair l Q ∈ strandConfigurations (addPair k l) := by
  refine ⟨fun e => ?_, fun e f hi h => ?_⟩
  · rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · rw [addRestingPair_old]
      exact hQ.1 a
    · rw [addRestingPair_born]
      exact norm_point_lt_one _
  · rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩ <;>
      rcases Strand.old_or_born f with ⟨b, rfl⟩ | ⟨d, rfl⟩ <;>
      simp only [addRestingPair_old, addRestingPair_born] at h
    · rw [Strand.fst_old, Strand.fst_old] at hi
      rw [hQ.2 a b hi h]
    · exact absurd h (hne a (by rwa [Strand.fst_old, Strand.fst_born] at hi) d)
    · exact absurd h.symm (hne b (by rw [Strand.fst_old, Strand.fst_born] at hi; exact hi.symm) c)
    · exact Strand.point_injective hi h

theorem continuous_addRestingPair {X : Type*} [TopologicalSpace X] {Q : X → Strand k → ℂ}
    (hQ : Continuous Q) : Continuous fun x => addRestingPair l (Q x) :=
  continuous_pi fun e => by
    rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · simp only [addRestingPair_old]
      exact (continuous_apply a).comp hQ
    · simp only [addRestingPair_born]
      exact continuous_const

theorem addRestingPair_point :
    addRestingPair l (Strand.point : Strand k → ℂ) = Strand.point := funext fun e => by
  rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
  · rw [addRestingPair_old, Strand.point_old]
  · rw [addRestingPair_born]

/-- A loop with a further pair at rest. -/
def pathAddRestingPair (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (hne : ∀ u (a : Strand k), a.1 = l → ∀ c, (p u).1 a ≠ (Strand.born k l c).point) :
    Path (1 : CablePerm (addPair k l)).conf (1 : CablePerm (addPair k l)).conf where
  toFun u := ⟨addRestingPair l (p u).1, addRestingPair_mem (p u).2 (hne u)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_addRestingPair (continuous_subtype_val.comp p.continuous)) _
  source' := Subtype.ext (by
    show addRestingPair l (p 0).1 = _
    rw [p.source]
    exact (congrArg (addRestingPair l) (funext fun a => congrArg Strand.point
      (CablePerm.onStrands_one a))).trans (addRestingPair_point.trans (funext fun e =>
        (congrArg Strand.point (CablePerm.onStrands_one e)).symm)))
  target' := Subtype.ext (by
    show addRestingPair l (p 1).1 = _
    rw [p.target]
    exact (congrArg (addRestingPair l) (funext fun a => congrArg Strand.point
      (CablePerm.onStrands_one a))).trans (addRestingPair_point.trans (funext fun e =>
        (congrArg Strand.point (CablePerm.onStrands_one e)).symm)))

/-- The full turn of old neighbours with the pair at rest is a full turn of neighbours. -/
theorem neighbourTwist_addPair (i : Fin (k.2 l + k.1 l - 1))
    (i' : Fin ((addPair k l).2 l + (addPair k l).1 l - 1)) (hi : (i' : ℕ) = i + 1) (u : I) :
    (neighbourTwist l i' u).1 = addRestingPair l (neighbourTwist l i u).1 := by
  let f : Fin (k.2 l + k.1 l) → Fin ((addPair k l).2 l + (addPair k l).1 l) := fun c =>
    ⟨c + 1, by simp [addPair]; omega⟩
  have hf : Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
  have hxy : ∀ c, componentPlaces l (f c) = componentPlaces (k := k) l c := fun c => by
    have hr : (⟨(Strand.old l (Strand.atRank l c)).rank, Strand.rank_lt
        ((Strand.fst_old _).trans (Strand.fst_atRank l c))⟩ :
          Fin ((addPair k l).2 l + (addPair k l).1 l)) = f c :=
      Fin.ext (by simp [f, Strand.rank_old (Strand.fst_atRank l c), Strand.rank_atRank])
    rw [componentPlaces, ← hr, Strand.atRank_rank ((Strand.fst_old _).trans
      (Strand.fst_atRank l c)), Strand.point_old, componentPlaces]
  have e1 : lineFst i' = f (lineFst i) := Fin.ext (by simp [f, lineFst, hi])
  have e2 : lineSnd i' = f (lineSnd i) := Fin.ext (by simp [f, lineSnd, hi])
  show componentTuple l _ = addRestingPair l (componentTuple l _)
  refine funext fun e => ?_
  rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
  · rw [addRestingPair_old]
    by_cases ha : a.1 = l
    · rw [componentTuple, dif_pos (by simpa using ha), componentTuple, dif_pos ha,
        show (⟨(Strand.old l a).rank, Strand.rank_lt ((Strand.fst_old a).trans ha)⟩ :
          Fin ((addPair k l).2 l + (addPair k l).1 l)) = f ⟨a.rank, Strand.rank_lt ha⟩ from
          Fin.ext (Strand.rank_old ha), e1, e2, exchangePoint_map hf hxy]
    · rw [componentTuple, dif_neg (by simpa using ha), componentTuple, dif_neg ha,
        Strand.point_old]
  · rw [addRestingPair_born, componentTuple, dif_pos (Strand.fst_born c)]
    have hne : ∀ {j : Fin ((addPair k l).2 l + (addPair k l).1 l)}, (j : ℕ) = i + 1 ∨
        (j : ℕ) = i + 2 → (⟨(Strand.born k l c).rank, Strand.rank_lt (Strand.fst_born c)⟩ :
          Fin ((addPair k l).2 l + (addPair k l).1 l)) ≠ j := fun {j} hj e => by
      have := congrArg Fin.val e
      simp only [Strand.rank_born] at this
      have := i.2
      cases c <;> simp_all <;> omega
    rw [exchangePoint_of_ne _ (hne (Or.inl (by simp [lineFst, hi])))
        (hne (Or.inr (by simp [lineSnd, hi]))), componentPlaces,
      Strand.atRank_rank (Strand.fst_born c), Strand.ofReal_re_point]

/-! ### A strand carried round all others -/

/-- How far the strand has moved out at the time `u`. -/
def encircleOut (u : ℝ) : ℝ := max 0 (min 1 (min (3 * u) (3 - 3 * u)))

/-- How far the strand has turned at the time `u`. -/
def encircleTurn (u : ℝ) : ℝ := max 0 (min 1 (3 * u - 1))

/-- From `x` out to height `ρ`, once round and back. -/
def encirclePlace (x ρ u : ℝ) : ℂ :=
  circlePlace (2 * encircleTurn u) *
    (((1 - encircleOut u) * x : ℝ) + ((encircleOut u * ρ : ℝ) : ℂ) * Complex.I)

theorem circlePlace_two : circlePlace 2 = 1 := by
  rw [circlePlace]
  push_cast
  rw [mul_comm (π : ℂ) 2, Complex.exp_two_pi_mul_I]

theorem encircle_cases (u : ℝ) :
    (circlePlace (2 * encircleTurn u) = 1 ∨ encircleOut u = 1) ∧
      encircleOut u ∈ Icc (0 : ℝ) 1 := by
  have h0 : circlePlace (2 * 0) = 1 := by simp [circlePlace]
  have h1 : circlePlace (2 * 1) = 1 := by rw [mul_one, circlePlace_two]
  refine ⟨?_, le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  rcases le_total u (1 / 3) with h | h
  · left
    rw [encircleTurn, max_eq_left ((min_le_right _ _).trans (by linarith))]
    exact h0
  rcases le_total (2 / 3) u with h' | h'
  · left
    rw [encircleTurn, min_eq_left (by linarith), max_eq_right zero_le_one]
    exact h1
  · right
    rw [encircleOut, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

theorem continuous_encirclePlace (x ρ : ℝ) : Continuous (encirclePlace x ρ) := by
  have ho : Continuous encircleOut :=
    continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).min
      (continuous_const.sub (continuous_const.mul continuous_id))))
  have ht : Continuous encircleTurn :=
    continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).sub continuous_const))
  exact (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul ht))).mul continuous_const)).mul
    ((Complex.continuous_ofReal.comp ((continuous_const.sub ho).mul continuous_const)).add
      ((Complex.continuous_ofReal.comp (ho.mul continuous_const)).mul continuous_const))

/-- The place is high, or on the axis at the start, or on the circle. -/
theorem encirclePlace_cases {x ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    0 < (encirclePlace x ρ u).im ∨ encirclePlace x ρ u = x ∨ ‖encirclePlace x ρ u‖ = ρ := by
  obtain ⟨h | h, hb⟩ := encircle_cases u
  · rcases eq_or_lt_of_le hb.1 with e | e
    · right; left
      rw [encirclePlace, h, ← e]
      simp
    · left
      rw [encirclePlace, h, one_mul]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]
      nlinarith
  · right; right
    rw [encirclePlace, h, norm_mul, norm_circlePlace]
    simp [hρ.le]

theorem norm_encirclePlace_lt {x ρ : ℝ} (hx : |x| < ρ) (hρ : ρ < 1) (u : ℝ) :
    ‖encirclePlace x ρ u‖ < 1 := by
  obtain ⟨-, hb⟩ := encircle_cases u
  have h0 : (0 : ℝ) ≤ ρ := (abs_nonneg x).trans hx.le
  rw [encirclePlace, norm_mul, norm_circlePlace, one_mul]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hb.2), abs_of_nonneg hb.1,
    abs_of_nonneg h0]
  nlinarith [hb.1, hb.2]

theorem encirclePlace_ne {x ρ c : ℝ} (hρ : 0 < ρ) (u : ℝ) (hcx : c ≠ x)
    (hc : |c| < ρ) : encirclePlace x ρ u ≠ c := fun e => by
  rcases encirclePlace_cases (x := x) hρ u with h | h | h
  · rw [e, Complex.ofReal_im] at h
    exact h.false
  · exact hcx (Complex.ofReal_injective (e.symm.trans h))
  · rw [e, Complex.norm_real, Real.norm_eq_abs] at h
    exact hc.ne h

variable (k l) in
/-- The places of the strands while the innermost positive one goes round. -/
def encircleTuple (ρ u : ℝ) (a : Strand k) : ℂ :=
  if a.1 = l ∧ a.rank = k.2 l then encirclePlace (1 / 2) ρ u else a.point

theorem eq_inner_iff (hl : 0 < k.1 l) (a : Strand k) :
    a.1 = l ∧ a.rank = k.2 l ↔ a = ⟨l, Sum.inl ⟨0, hl⟩⟩ := by
  refine ⟨fun ⟨h, hr⟩ => ?_, fun h => by subst h; simp [Strand.rank]⟩
  subst h
  obtain ⟨l, j | j⟩ := a <;> simp [Strand.rank] at hr ⊢
  · exact Fin.ext hr
  · omega

theorem encircleTuple_mem (hl : 0 < k.1 l) {ρ : ℝ} (hρ : ρ < 1)
    (hpts : ∀ a : Strand k, a.1 = l → ‖a.point‖ < ρ) (u : ℝ) :
    encircleTuple k l ρ u ∈ strandConfigurations k := by
  have h12 : Strand.point (k := k) ⟨l, Sum.inl ⟨0, hl⟩⟩ = ((1 / 2 : ℝ) : ℂ) := by
    simp [Strand.point, copyRadius]
  have hhalf : |(1 / 2 : ℝ)| < ρ := by
    have := hpts ⟨l, Sum.inl ⟨0, hl⟩⟩ rfl
    rwa [h12, Complex.norm_real, Real.norm_eq_abs] at this
  have hρ0 : 0 < ρ := (abs_nonneg _).trans_lt hhalf
  refine ⟨fun a => ?_, fun a b hi h => ?_⟩
  · unfold encircleTuple
    split_ifs
    exacts [norm_encirclePlace_lt hhalf hρ u, norm_point_lt_one a]
  have key : ∀ c : Strand k, c.1 = l → ¬ (c.1 = l ∧ c.rank = k.2 l) →
      encirclePlace (1 / 2) ρ u ≠ c.point := fun c hc hn e => by
    rw [← Strand.ofReal_re_point] at e
    refine encirclePlace_ne hρ0 u (fun ec => hn ((eq_inner_iff hl c).2
      (Strand.point_injective hc ?_))) ?_ e
    · rw [← Strand.ofReal_re_point c, ec, h12]
    · exact (Complex.abs_re_le_norm _).trans_lt (hpts c hc)
  unfold encircleTuple at h
  split_ifs at h with ha hb hb
  · rw [(eq_inner_iff hl a).1 ha, (eq_inner_iff hl b).1 hb]
  · exact absurd h (key b (hi.symm.trans ha.1) hb)
  · exact absurd h.symm (key a (hi.trans hb.1) ha)
  · exact Strand.point_injective hi h

theorem encircleTuple_ends (hl : 0 < k.1 l) (ρ : ℝ) {u : ℝ} (hu : u = 0 ∨ u = 1) :
    encircleTuple k l ρ u = (1 : CablePerm k).conf.1 := funext fun a => by
  show _ = ((1 : CablePerm k).onStrands a).point
  rw [CablePerm.onStrands_one, encircleTuple]
  split_ifs with h
  · rw [(eq_inner_iff hl a).1 h]
    have h0 : encircleOut u = 0 := by rcases hu with rfl | rfl <;> norm_num [encircleOut]
    have h1 : circlePlace (2 * encircleTurn u) = 1 :=
      (encircle_cases u).1.resolve_right (by rw [h0]; norm_num)
    simp [encirclePlace, h0, h1, Strand.point, copyRadius]
  · rfl

/-- **The innermost positive strand carried once round all others.** -/
def encircleLoop (hl : 0 < k.1 l) (ρ : ℝ) (hρ : ρ < 1)
    (hpts : ∀ a : Strand k, a.1 = l → ‖a.point‖ < ρ) :
    Path (1 : CablePerm k).conf (1 : CablePerm k).conf where
  toFun u := ⟨encircleTuple k l ρ u, encircleTuple_mem hl hρ hpts u⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun a => by
    unfold encircleTuple
    split_ifs
    exacts [(continuous_encirclePlace _ _).comp continuous_subtype_val, continuous_const]) _
  source' := Subtype.ext (encircleTuple_ends hl ρ (Or.inl rfl))
  target' := Subtype.ext (encircleTuple_ends hl ρ (Or.inr rfl))

/-- The strand winds round every opposite one once. -/
theorem oppositeWinding_encircleLoop (hl : 0 < k.1 l) (ρ : ℝ) (hρ : ρ < 1)
    (hpts : ∀ a : Strand k, a.1 = l → ‖a.point‖ < ρ) :
    oppositeWinding l (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (encircleLoop hl ρ hρ hpts))) =
      Multiplicative.ofAdd (k.2 l : ℤ) := by
  set p := encircleLoop hl ρ hρ hpts
  have key : ∀ c : Fin (k.1 l) × Fin (k.2 l), ∃ Γ : C(I, ℝ),
      (∀ u, Circle.exp (Γ u) =
        Circle.exp ((p u).1 ⟨l, Sum.inl c.1⟩ - (p u).1 ⟨l, Sum.inr c.2⟩).arg) ∧
      Γ 1 = Γ 0 + ((if (c.1 : ℕ) = 0 then 1 else 0 : ℤ) : ℝ) * (2 * π) := by
    intro c
    have hn : ∀ u, (p u).1 ⟨l, Sum.inr c.2⟩ = ((-copyRadius c.2 : ℝ) : ℂ) := fun u => by
      show encircleTuple k l ρ u _ = _
      rw [encircleTuple, if_neg (by simp [Strand.rank]; omega)]
      simp [Strand.point]
    by_cases hc : (c.1 : ℕ) = 0
    · have hq : copyRadius c.2 < ρ := by
        have := hpts ⟨l, Sum.inr c.2⟩ rfl
        simpa [Strand.point, abs_of_pos (Strand.copyRadius_pos _)] using this
      have hpu : ∀ u, (p u).1 ⟨l, Sum.inl c.1⟩ = encirclePlace (1 / 2) ρ u := fun u => by
        show encircleTuple k l ρ u _ = _
        rw [encircleTuple, if_pos (by simp [Strand.rank, hc])]
      let e : I → ℂ := fun u => circlePlace (2 * encircleTurn u)
      let wv : I → ℂ := fun u => (((1 - encircleOut u) * (1 / 2) : ℝ) : ℂ) +
        ((encircleOut u * ρ : ℝ) : ℂ) * Complex.I + (copyRadius c.2 : ℂ) * (starRingEnd ℂ) (e u)
      have hev : ∀ u, (p u).1 ⟨l, Sum.inl c.1⟩ - (p u).1 ⟨l, Sum.inr c.2⟩ = e u * wv u :=
        fun u => by
          have h1 : e u * (starRingEnd ℂ) (e u) = 1 := by
            rw [Complex.mul_conj']
            simp [e, norm_circlePlace]
          rw [hpu, hn, encirclePlace]
          simp only [wv, e] at h1 ⊢
          push_cast
          linear_combination (-(copyRadius c.2 : ℂ)) * h1
      have hwv : ∀ u : I, wv u ∈ Complex.slitPlane := fun u => by
        obtain ⟨hcase, hb⟩ := encircle_cases (u : ℝ)
        rw [Complex.mem_slitPlane_iff]
        rcases hcase with h | h
        · left
          simp [wv, e, h]
          linarith [hb.2, Strand.copyRadius_pos (c.2 : ℕ)]
        · right
          have he := abs_le.1 ((Complex.abs_im_le_norm (e u)).trans_eq (norm_circlePlace _))
          simp [wv, h]
          nlinarith [Strand.copyRadius_pos (c.2 : ℕ), he.1, he.2]
      have ht : Continuous fun u : I => encircleTurn u :=
        (continuous_const.max (continuous_const.min
          ((continuous_const.mul continuous_id).sub continuous_const))).comp continuous_subtype_val
      have ho : Continuous fun u : I => encircleOut u :=
        (continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).min
          (continuous_const.sub (continuous_const.mul continuous_id))))).comp
            continuous_subtype_val
      have hcw : Continuous wv := by
        have he : Continuous e := Complex.continuous_exp.comp ((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul ht))).mul continuous_const)
        exact ((Complex.continuous_ofReal.comp ((continuous_const.sub ho).mul continuous_const)).add
          ((Complex.continuous_ofReal.comp (ho.mul continuous_const)).mul continuous_const)).add
            (continuous_const.mul (Complex.continuous_conj.comp he))
      refine ⟨⟨fun u => π * (2 * encircleTurn u) + (wv u).arg,
        (continuous_const.mul (continuous_const.mul ht)).add (continuous_iff_continuousAt.2 fun u =>
          (Complex.continuousAt_arg (hwv u)).comp hcw.continuousAt)⟩, fun u => ?_, ?_⟩
      · rw [hev]
        refine Subtype.ext ?_
        show ((Circle.exp (π * (2 * encircleTurn u) + (wv u).arg) : Circle) : ℂ) = _
        rw [Circle.coe_exp, Circle.coe_exp]
        have hne := Complex.slitPlane_ne_zero (hwv u)
        have h1 := Complex.norm_mul_exp_arg_mul_I (wv u)
        have h2 := Complex.norm_mul_exp_arg_mul_I (e u * wv u)
        have he1 : ‖e u‖ = 1 := norm_circlePlace _
        rw [norm_mul, he1, one_mul] at h2
        refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)) ?_
        rw [h2, Complex.ofReal_add, add_mul, Complex.exp_add,
          show Complex.exp ((π * (2 * encircleTurn u) : ℝ) * Complex.I) = e u by
            simp [e, circlePlace], mul_left_comm, h1]
      · rw [if_pos hc]
        have h0 : circlePlace 0 = 1 := by simp [circlePlace]
        simp [wv, e, encircleTurn, encircleOut]
        norm_num [h0, circlePlace_two]
        ring
    · refine ⟨ContinuousMap.const _
        (Strand.point (k := k) ⟨l, Sum.inl c.1⟩ - ((-copyRadius c.2 : ℝ) : ℂ)).arg, fun u => ?_, ?_⟩
      · rw [hn, show (p u).1 ⟨l, Sum.inl c.1⟩ = Strand.point (k := k) ⟨l, Sum.inl c.1⟩ from
          if_neg (by simp [Strand.rank, hc])]
        rfl
      · rw [if_neg hc]
        simp
  choose Γ hΓ hn using key
  rw [oppositeWinding_eq_of_lifts l p Γ _ hΓ hn, Fintype.sum_prod_type]
  refine congrArg _ ?_
  rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin (k.1 l))]
  · simp
  · intro a _ ha
    have : (a : ℕ) ≠ 0 := fun e => ha (Fin.ext e)
    simp [this]
  · simp

namespace Theory

variable {A : Theory.{v} R N} {T : Knot.Tube L}

/-- **The twist of opposite strands is trivial.**  `C` is an arc of the disc between the places
of a further pair, below the axis otherwise, along which loops that keep off it transfer. -/
theorem classMap_neighbourTwist_eq_id_of_addPair {C : Set ℂ} (hC : IsCompact C)
    (hball : C ⊆ ball 0 1) (him : ∀ z ∈ C, 0 ≤ z.im → ∃ c, z = (Strand.born k l c).point)
    (hcup : ∀ (g : Strand k → ℝ → ℂ) (g' : Strand (addPair k l) → ℝ → ℂ)
      (h : IsBraidPath (1 : CablePerm k) g) (h' : IsBraidPath (1 : CablePerm (addPair k l)) g'),
      (∀ a, g' (Strand.old l a) = g a) →
      (∀ c, g' (Strand.born k l c) = fun _ => (Strand.born k l c).point) →
      (∀ a, a.1 = l → ∀ r ∈ Icc (1 / 2 : ℝ) 1, g a r ∉ C) →
      ∀ s : R, (∀ d, A.classMap T (Path.Homotopic.Quotient.mk h'.toPath) d = s • LinearMap.id) →
        ∀ d, A.classMap T (Path.Homotopic.Quotient.mk h.toPath) d = s • LinearMap.id)
    (hsame : ∀ i : Fin (k.2 l + k.1 l - 1), (i : ℕ) + 1 ≠ k.2 l → ∀ d,
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id)
    (hsame' : ∀ i : Fin ((addPair k l).2 l + (addPair k l).1 l - 1),
      (i : ℕ) + 1 ≠ (addPair k l).2 l → ∀ d,
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id)
    {s : Rˣ} (hopp' : ∀ i : Fin ((addPair k l).2 l + (addPair k l).1 l - 1),
      (i : ℕ) + 1 = (addPair k l).2 l → ∀ d,
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = (s : R) • LinearMap.id)
    (i : Fin (k.2 l + k.1 l - 1)) (hi : (i : ℕ) + 1 = k.2 l) (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id := by
  -- loops off the arc
  have transfer : ∀ (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf)
      (hne : ∀ u (a : Strand k), a.1 = l → ∀ c, (p u).1 a ≠ (Strand.born k l c).point),
      (∀ u (a : Strand k), a.1 = l → (p u).1 a ∉ C) → ∀ t : R,
      (∀ d, A.classMap T (Path.Homotopic.Quotient.mk (pathAddRestingPair p hne)) d =
        t • LinearMap.id) →
      ∀ d, A.classMap T (Path.Homotopic.Quotient.mk p) d = t • LinearMap.id := by
    intro p hne havoid t ht d
    let U : Set (Strand k → ℂ) :=
      ⋂ (a : Strand k) (_ : a.1 = l), {Q | Q a ∈ (C ∪ range fun c => (Strand.born k l c).point)ᶜ}
    have hU : IsOpen U := isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun _ =>
      (hC.isClosed.union (finite_range _).isClosed).isOpen_compl.preimage (continuous_apply a)
    have hUmem : ∀ {Q : Strand k → ℂ}, Q ∈ U → ∀ a : Strand k, a.1 = l →
        Q a ∉ C ∧ ∀ c, Q a ≠ (Strand.born k l c).point := fun {Q} hQ a ha => by
      have h : Q a ∉ C ∪ range fun c => (Strand.born k l c).point := mem_iInter₂.1 hQ a ha
      exact ⟨fun h' => h (Or.inl h'), fun c h' => h (Or.inr ⟨c, h'.symm⟩)⟩
    obtain ⟨g, hg, hseg⟩ := exists_isBraidPath_segments_mem p hU fun u =>
      mem_iInter₂.2 fun a ha h => h.elim (havoid u a ha) fun ⟨c, hc⟩ => hne u a ha c hc.symm
    have hgU : ∀ r ∈ Icc (1 / 2 : ℝ) 1, (fun a => g a r) ∈ U := fun r hr => by
      have := (hseg ⟨2 * r - 1, by linarith [hr.1], by linarith [hr.2]⟩ 0).1
      simpa using this
    let g' : Strand (addPair k l) → ℝ → ℂ := fun e r => addRestingPair l (fun a => g a r) e
    have hold : ∀ a, g' (Strand.old l a) = g a := fun a => funext fun r => addRestingPair_old _ a
    have hnew : ∀ c, g' (Strand.born k l c) = fun _ => (Strand.born k l c).point := fun c =>
      funext fun r => addRestingPair_born _ c
    have hg' : IsBraidPath (1 : CablePerm (addPair k l)) g' := by
      refine isBraidPath_of_mem (fun e => ?_) (fun e => ?_) fun r hr => addRestingPair_mem
        (hg.mem_strandConfigurations hr) fun a ha => (hUmem (hgU r hr) a ha).2
      · rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
        · rw [hold]
          exact hg.1 a
        · rw [hnew]
          exact contDiff_const
      · rw [CablePerm.onStrands_one]
        rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
        · simp only [hold, Strand.point_old]
          exact ⟨(hg.2.1 a).1, (hg.2.1 a).2.trans (congrArg _ (CablePerm.onStrands_one a))⟩
        · simp [hnew]
    rw [← hg.mk_eq_of_segments fun u s => (hseg u s).2]
    refine hcup g g' hg hg' hold hnew
      (fun a ha r hr => (hUmem (hgU r hr) a ha).1) t (fun d => ?_) d
    rw [hg'.mk_eq_of_segments (p := pathAddRestingPair p hne) fun u s => ?_]
    · exact ht d
    · convert addRestingPair_mem (hseg u s).2 (fun a ha => (hUmem (hseg u s).1 a ha).2) using 1
      funext e
      show g' e _ + (s : ℝ) • (addRestingPair l (p u).1 e - g' e _) = _
      rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
      · simp [hold, addRestingPair_old]
      · simp [hnew, addRestingPair_born]
  have hK : IsCompact (C ∪ range fun a : Strand (addPair k l) => a.point) :=
    hC.union (finite_range _).isCompact
  obtain ⟨ρ₀, hρ₀, hsub⟩ : ∃ r < (1 : ℝ),
      (C ∪ range fun a : Strand (addPair k l) => a.point) ⊆ ball 0 r :=
    exists_lt_subset_ball hK.isClosed (union_subset hball (by
      rintro _ ⟨a, rfl⟩
      exact mem_ball_zero_iff.2 (norm_point_lt_one a)))
  have hpts' : ∀ a : Strand (addPair k l), a.1 = l → ‖a.point‖ < ρ₀ := fun a _ =>
    mem_ball_zero_iff.1 (hsub (Or.inr ⟨a, rfl⟩))
  have hpts : ∀ a : Strand k, a.1 = l → ‖a.point‖ < ρ₀ := fun a ha => by
    rw [← Strand.point_old (i := l) a]
    exact hpts' _ ((Strand.fst_old a).trans ha)
  -- the twist acts by `s`
  have htwist : ∀ j : Fin (k.2 l + k.1 l - 1), (j : ℕ) + 1 = k.2 l → ∀ d,
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l j)) d =
        (s : R) • LinearMap.id := by
    intro j hj
    obtain ⟨δ, hδ, hstrip⟩ : ∃ δ > 0, ∀ z ∈ C, z.re ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
        z.im < -δ := by
      have hK' : IsCompact (C ∩ Complex.re ⁻¹' Icc (-(1 / 2) : ℝ) (1 / 2)) :=
        hC.inter_right (isClosed_Icc.preimage Complex.continuous_re)
      obtain ⟨δ, hδ, h⟩ := hK'.exists_forall_le' (a := 0)
        Complex.continuous_im.neg.continuousOn fun z hz => by
          show 0 < -z.im
          by_contra hneg
          obtain ⟨c, rfl⟩ := him z hz.1 (by linarith)
          have h2 := hz.2
          cases c <;>
            simp only [Strand.born, Strand.point, Sum.elim_inl, Sum.elim_inr, mem_preimage,
              Complex.neg_re, Complex.ofReal_re, mem_Icc] at h2
          · have := Strand.copyRadius_lt (show 0 < k.2 l by omega)
            norm_num [copyRadius] at this h2
            linarith [h2.1]
          · have := j.2
            have := Strand.copyRadius_lt (show 0 < k.1 l by omega)
            norm_num [copyRadius] at this h2
            linarith [h2.2]
      refine ⟨δ / 2, by linarith, fun z hz hre => ?_⟩
      have := h z ⟨hz, hre⟩
      simp only [Pi.neg_apply] at this
      linarith
    set t : ℝ := min δ 1 with htdef
    have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hδ one_pos, min_le_right _ _⟩
    let P := squeezePath ht (neighbourTwist l j)
    have hval : ∀ (u : I) (a : Strand k), a.1 = l →
        (P u).1 a = a.point ∨ ((P u).1 a).re ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧
          |((P u).1 a).im| ≤ δ / 2 := by
      intro u a ha
      show squeezeIm t ((neighbourTwist l j u).1 a) = _ ∨ _
      have hz := norm_circlePlace (2 * (u : ℝ))
      have hx : componentPlaces (k := k) l (lineFst j) = -(1 / 2) ∧
          componentPlaces (k := k) l (lineSnd j) = 1 / 2 := by
        have := j.2
        have key : ∀ b : Strand k, b.1 = l →
            (b.rank + 1 = k.2 l → b.point.re = -(1 / 2)) ∧
            (b.rank = k.2 l → b.point.re = 1 / 2) := by
          rintro ⟨l', x | x⟩ (rfl : l' = l)
          · refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp [Strand.rank] at e
            · omega
            · simp [Strand.point, e, copyRadius]
          · refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp [Strand.rank] at e
            · simp [Strand.point, show (x : ℕ) = 0 by omega, copyRadius]
            · omega
        exact ⟨(key _ (Strand.fst_atRank l _)).1 (by rw [Strand.rank_atRank]; simpa [lineFst]),
          (key _ (Strand.fst_atRank l _)).2 (by rw [Strand.rank_atRank]; simpa [lineSnd])⟩
      have hzr := abs_le.1 ((Complex.abs_re_le_norm _).trans_eq hz)
      have hzi := (Complex.abs_im_le_norm _).trans_eq hz
      have htδ : t * (1 / 2) ≤ δ / 2 := by nlinarith [min_le_left δ 1]
      show squeezeIm t (componentTuple l _ a) = _ ∨ _ ∧ _
      simp only [componentTuple, dif_pos ha]
      by_cases h1 : (⟨a.rank, Strand.rank_lt ha⟩ : Fin (k.2 l + k.1 l)) = lineFst j
      · right
        show (squeezeIm t (componentTuple l _ a)).re ∈ _ ∧
          |(squeezeIm t (componentTuple l _ a)).im| ≤ _
        simp only [componentTuple, dif_pos ha, h1, exchangePoint_left, hx.1, hx.2, squeezeIm]
        norm_num
        refine ⟨⟨by linarith [hzr.2], by linarith [hzr.1]⟩, ?_⟩
        rw [abs_of_pos ht.1]
        nlinarith [ht.1]
      by_cases h2 : (⟨a.rank, Strand.rank_lt ha⟩ : Fin (k.2 l + k.1 l)) = lineSnd j
      · right
        show (squeezeIm t (componentTuple l _ a)).re ∈ _ ∧
          |(squeezeIm t (componentTuple l _ a)).im| ≤ _
        simp only [componentTuple, dif_pos ha, h2, exchangePoint_right _ (lineFst_ne_lineSnd j),
          hx.1, hx.2, squeezeIm]
        norm_num
        refine ⟨⟨by linarith [hzr.1], by linarith [hzr.2]⟩, ?_⟩
        rw [abs_of_pos ht.1]
        nlinarith [ht.1]
      · left
        rw [exchangePoint_of_ne _ h1 h2, componentPlaces, Strand.atRank_rank ha,
          Strand.ofReal_re_point, squeezeIm_of_im_eq_zero t (Strand.im_point a)]
    have hne : ∀ u (a : Strand k), a.1 = l → ∀ c, (P u).1 a ≠ (Strand.born k l c).point := by
      intro u a ha c h
      rcases hval u a ha with h' | ⟨h', -⟩
      · rw [h', ← Strand.point_old (i := l) a] at h
        exact Strand.old_ne_born a c (Strand.point_injective (by simp [ha]) h)
      · rw [h] at h'
        have := j.2
        cases c <;>
          simp only [Strand.born, Strand.point, Sum.elim_inl, Sum.elim_inr, Complex.neg_re,
            Complex.ofReal_re, mem_Icc] at h'
        · have := Strand.copyRadius_lt (show 0 < k.2 l by omega)
          norm_num [copyRadius] at this h'
          linarith [h'.1]
        · have := Strand.copyRadius_lt (show 0 < k.1 l by omega)
          norm_num [copyRadius] at this h'
          linarith [h'.2]
    have havoid : ∀ u (a : Strand k), a.1 = l → (P u).1 a ∉ C := by
      intro u a ha h
      rcases hval u a ha with h' | ⟨h', h''⟩
      · obtain ⟨c, hc⟩ := him _ h (by rw [h', Strand.im_point])
        exact hne u a ha c hc
      · linarith [hstrip _ h h', (abs_le.1 h'').1]
    intro d
    rw [← mk_squeezePath ht (neighbourTwist l j)]
    refine transfer P hne havoid s (fun d => ?_) d
    let j' : Fin ((addPair k l).2 l + (addPair k l).1 l - 1) :=
      ⟨j + 1, by have := j.2; simp [addPair]; omega⟩
    have e : pathAddRestingPair P hne = squeezePath ht (neighbourTwist l j') := by
      refine Path.ext (funext fun u => Subtype.ext (funext fun e => ?_))
      show addRestingPair l (P u).1 e = squeezeIm t ((neighbourTwist l j' u).1 e)
      rw [neighbourTwist_addPair j j' rfl]
      rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
      · simp only [addRestingPair_old]
        rfl
      · rw [addRestingPair_born, addRestingPair_born]
        exact (squeezeIm_of_im_eq_zero _ (Strand.im_point _)).symm
    rw [e, mk_squeezePath]
    exact hopp' j' (by simp [j', addPair, ← hj]) d
  -- the strand carried round
  have hl : 0 < k.1 l := by have := i.2; omega
  have hl' : 0 < (addPair k l).1 l := by simp [addPair]
  set p := encircleLoop hl ρ₀ hρ₀ hpts
  have hcase : ∀ u (a : Strand k), a.1 = l → (p u).1 a = a.point ∨ 0 < ((p u).1 a).im ∨
      ‖(p u).1 a‖ = ρ₀ := by
    intro u a ha
    show encircleTuple k l ρ₀ u a = _ ∨ 0 < (encircleTuple k l ρ₀ u a).im ∨
      ‖encircleTuple k l ρ₀ u a‖ = _
    unfold encircleTuple
    split_ifs with h
    · rcases encirclePlace_cases (x := 1 / 2) ((norm_nonneg _).trans_lt (hpts a ha)) u
        with e | e | e
      · exact Or.inr (Or.inl e)
      · left
        rw [e, (eq_inner_iff hl a).1 h]
        simp [Strand.point, copyRadius]
      · exact Or.inr (Or.inr e)
    · exact Or.inl rfl
  have hne : ∀ u (a : Strand k), a.1 = l → ∀ c, (p u).1 a ≠ (Strand.born k l c).point := by
    intro u a ha c h
    rcases hcase u a ha with e | e | e
    · rw [e, ← Strand.point_old (i := l) a] at h
      exact Strand.old_ne_born a c (Strand.point_injective (by simp [ha]) h)
    · rw [h, Strand.im_point] at e
      exact e.false
    · rw [h] at e
      exact (hpts' _ (Strand.fst_born c)).ne e
  have havoid : ∀ u (a : Strand k), a.1 = l → (p u).1 a ∉ C := by
    intro u a ha h
    rcases hcase u a ha with e | e | e
    · obtain ⟨c, hc⟩ := him _ h (by rw [e, Strand.im_point])
      exact hne u a ha c hc
    · obtain ⟨c, hc⟩ := him _ h e.le
      exact hne u a ha c hc
    · exact (mem_ball_zero_iff.1 (hsub (Or.inl h))).ne e
  have hp : pathAddRestingPair p hne = encircleLoop hl' ρ₀ hρ₀ hpts' := by
    refine Path.ext (funext fun u => Subtype.ext (funext fun e => ?_))
    show addRestingPair l (encircleTuple k l ρ₀ u) e = encircleTuple (addPair k l) l ρ₀ u e
    rcases Strand.old_or_born e with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · rw [addRestingPair_old, encircleTuple, encircleTuple]
      refine if_congr ?_ rfl (Strand.point_old a).symm
      constructor
      · rintro ⟨h, h'⟩
        refine ⟨by simpa using h, ?_⟩
        rw [Strand.rank_old h, h', (Strand.addPair_self k l).2]
      · rintro ⟨h, h'⟩
        rw [Strand.fst_old] at h
        rw [Strand.rank_old h, (Strand.addPair_self k l).2] at h'
        exact ⟨h, by omega⟩
    · rw [addRestingPair_born, encircleTuple, if_neg]
      rintro ⟨-, h⟩
      rw [Strand.rank_born] at h
      cases c <;> simp [addPair] at h
      omega
  have big := transfer p hne havoid ((s ^ (((addPair k l).2 l : ℕ) : ℤ) : Rˣ) : R) (fun d => by
    rw [hp, classMap_eq_zpow_oppositeWinding hsame' hopp' _ (fun u a ha =>
      (if_neg fun h => ha h.1).trans (congrArg Strand.point (CablePerm.onStrands_one a)).symm) d,
      oppositeWinding_encircleLoop]
    rfl) d
  rw [classMap_eq_zpow_oppositeWinding hsame htwist p (fun u a ha =>
    (if_neg fun h => ha h.1).trans (congrArg Strand.point (CablePerm.onStrands_one a)).symm) d,
    oppositeWinding_encircleLoop] at big
  have hs : (s : R) • (LinearMap.id : A.space (cable T k) d →ₗ[R] A.space (cable T k) d) =
      LinearMap.id := by
    have e : (((addPair k l).2 l : ℕ) : ℤ) = (k.2 l : ℤ) + 1 := by simp [addPair]
    rw [toAdd_ofAdd, e, zpow_add_one, Units.val_mul, mul_smul] at big
    have := congrArg (fun f => ((s ^ (-(k.2 l : ℤ)) : Rˣ) : R) • f) big
    simp only [smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul, one_smul] at this
    exact this.symm
  rw [htwist i hi d, hs]

end Theory

end Lasagna

end
