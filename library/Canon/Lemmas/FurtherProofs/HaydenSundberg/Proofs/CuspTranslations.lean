import Canon.Lemmas.Hyperbolic.CuspCommute
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.OrientationCharacter

/-!
# Isometries that carry translations of a horoball to translations

An isometry of hyperbolic 3-space that conjugates one translation of a horoball to a translation is
a similarity in the coordinates of the horoballs. So an isometry that acts on two independent
translations by a sign is a translation or a half-turn, and a symmetry of a group that commutes with
the group of a cusp has finite order modulo the group.

## Main results

* `FurtherProofs.HaydenSundberg.IsShift.exists_similarity`: the similarity.
* `FurtherProofs.HaydenSundberg.exists_isShift_of_commute`: an isometry that commutes with two
  independent translations is a translation.
* `FurtherProofs.HaydenSundberg.sq_eq_one_of_conj_eq_inv`: one that inverts them is an involution.
* `FurtherProofs.HaydenSundberg.exists_pow_mem`: finite order modulo the group.
-/

noncomputable section

open Matrix Set Hyperbolic Hyperbolic.UpperHalfSpace

namespace FurtherProofs.HaydenSundberg

/-- An isometry of hyperbolic 3-space that carries one translation to another is a similarity of
the horizontal planes, which may reverse their orientation. -/
theorem exists_similarity {t : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a a' : ℂ} (ha : a ≠ 0)
    (h : ∀ p, t (shift a p) = shift a' (t p)) :
    ∃ (w v : ℂ) (σ : ℂ →+* ℂ), w ≠ 0 ∧
      ((σ = RingHom.id ℂ ∧ ∃ A, t = moebius A) ∨
        (σ = starRingEnd ℂ ∧ ¬∃ A, t = moebius A)) ∧
      ∀ p, (t p).z = w * σ p.z + v ∧ (t p).t = ‖w‖ * p.t := by
  have key : ∀ (A : SpecialLinearGroup (Fin 2) ℂ) {b : ℂ}, b ≠ 0 →
      (∀ p : UpperHalfSpace, A • shift b p = shift a' (A • p)) →
      ∃ w v : ℂ, w ≠ 0 ∧ ∀ p : UpperHalfSpace, (A • p).z = w * p.z + v ∧ (A • p).t = ‖w‖ * p.t := by
    intro A b hb hA
    have hc := lower_left_eq_zero_of_forall_smul_t_eq A hb fun p =>
      show (A • shift b p).t = (A • p).t by rw [hA]; rfl
    have hd := diag_mul_eq_one_of_lower_left_eq_zero A hc
    refine ⟨A 0 0 ^ 2, A 0 0 * A 0 1, pow_ne_zero _ (left_ne_zero_of_mul_eq_one hd), fun p =>
      ⟨smul_z_of_lower_left_eq_zero A hc p, ?_⟩⟩
    rw [smul_t_of_lower_left_eq_zero A hc p, norm_pow, Complex.normSq_eq_norm_sq]
  by_cases ht : ∃ A, t = moebius A
  · obtain ⟨A, rfl⟩ := ht
    obtain ⟨w, v, hw, hA⟩ := key A ha h
    exact ⟨w, v, RingHom.id ℂ, hw, Or.inl ⟨rfl, A, rfl⟩, hA⟩
  · obtain ⟨A, rfl⟩ := (exists_moebius_eq_or_eq_mul_reflection t).imp fun A h =>
      h.resolve_left fun h => ht ⟨A, h⟩
    obtain ⟨w, v, hw, hA⟩ := key A (b := starRingEnd ℂ a) (by simpa using ha) fun p => by
      have h1 : reflection (shift a (reflection p)) = shift (starRingEnd ℂ a) p :=
        UpperHalfSpace.ext (by change starRingEnd ℂ (starRingEnd ℂ p.z + a) = _; simp [shift]) rfl
      have h2 : reflection (reflection p) = p := congrArg (· p) reflection_mul_reflection
      have h3 := h (reflection p)
      rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, h1, h2] at h3
      exact h3
    exact ⟨w, v, starRingEnd ℂ, hw, Or.inr ⟨rfl, ht⟩, fun p => hA (reflection p)⟩

/-- The isometry `x` is the translation by `a` in the coordinate `g` of hyperbolic 3-space. -/
def IsShift (g : SpecialLinearGroup (Fin 2) ℂ) (a : ℂ) (x : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    Prop :=
  ∀ p, x (g • p) = g • shift a p

namespace IsShift

variable {g g' : SpecialLinearGroup (Fin 2) ℂ} {a a' b b' : ℂ}
  {t x y x' y' : UpperHalfSpace ≃ᵢ UpperHalfSpace}

theorem mul (hx : IsShift g a x) (hy : IsShift g b y) : IsShift g (a + b) (x * y) := fun p => by
  rw [IsometryEquiv.mul_apply, hy, hx, add_comm]
  exact congrArg (g • ·) (UpperHalfSpace.ext (add_assoc _ _ _) rfl)

theorem eq (hx : IsShift g a x) (hy : IsShift g a y) : x = y :=
  IsometryEquiv.ext fun p => by rw [← smul_inv_smul g p, hx, hy]

theorem one : IsShift g 0 1 := fun p =>
  (congrArg (g • ·) (UpperHalfSpace.ext (add_zero _) rfl : shift 0 p = p)).symm

theorem inv (hx : IsShift g a x) : IsShift g (-a) x⁻¹ := fun p => by
  refine x.injective ?_
  rw [hx]
  exact (x.apply_symm_apply _).trans
    (congrArg (g • ·) (UpperHalfSpace.ext (by simp [shift]) rfl))

theorem pow (hx : IsShift g a x) (n : ℕ) : IsShift g (n * a) (x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul hx

theorem zpow (hx : IsShift g a x) (n : ℤ) : IsShift g (n * a) (x ^ n) := by
  cases n with
  | ofNat n => simpa using hx.pow n
  | negSucc n =>
    rw [zpow_negSucc, Int.cast_negSucc, neg_mul]
    exact (hx.pow _).inv

/-- In the coordinate `g` the vector of a translation is determined by the translation. -/
theorem injective (hx : IsShift g a x) (hx' : IsShift g b x) : a = b := by
  have := smul_left_cancel g ((hx (UpperHalfSpace.mk 0 1 one_pos)).symm.trans (hx' _))
  simpa [shift] using congrArg UpperHalfSpace.z this

theorem eq_zero (hx : IsShift g a 1) : a = 0 := hx.injective one

/-- In coordinates in which it carries translations to translations, an isometry is a
similarity. -/
theorem exists_similarity (ha : a ≠ 0) (hx : IsShift g a x) (hx' : IsShift g' a' (t * x * t⁻¹)) :
    ∃ (w v : ℂ) (σ : ℂ →+* ℂ), w ≠ 0 ∧
      ((σ = RingHom.id ℂ ∧ ∃ A, t = moebius A) ∨
        (σ = starRingEnd ℂ ∧ ¬∃ A, t = moebius A)) ∧
      ∀ p, (g'⁻¹ • t (g • p)).z = w * σ p.z + v ∧ (g'⁻¹ • t (g • p)).t = ‖w‖ * p.t := by
  have h : ∀ p, (moebius g'⁻¹ * t * moebius g) (shift a p) =
      shift a' ((moebius g'⁻¹ * t * moebius g) p) := by
    intro p
    have h1 := hx' (g'⁻¹ • t (g • p))
    rw [smul_inv_smul] at h1
    have h2 : (t * x * t⁻¹) (t (g • p)) = t (g • shift a p) := by
      rw [← hx]
      exact congrArg (fun q => t (x q)) (t.symm_apply_apply _)
    exact (congrArg (g'⁻¹ • ·) (h2.symm.trans h1)).trans (inv_smul_smul _ _)
  obtain ⟨w, v, σ, hw, hσ, hT⟩ := HaydenSundberg.exists_similarity ha h
  refine ⟨w, v, σ, hw, hσ.imp (fun ⟨h1, A, hA⟩ => ⟨h1, g' * A * g⁻¹, ?_⟩)
    (fun ⟨h1, hn⟩ => ⟨h1, ?_⟩), hT⟩
  · rw [map_mul, map_mul, ← hA, map_inv, map_inv]
    group
  · rintro ⟨A, rfl⟩
    exact hn ⟨g'⁻¹ * A * g, by rw [map_mul, map_mul]⟩

/-- A similarity carries every translation to a translation. -/
theorem conj {w v : ℂ} {σ : ℂ →+* ℂ} (hy : IsShift g b y)
    (h : ∀ p, (g'⁻¹ • t (g • p)).z = w * σ p.z + v ∧ (g'⁻¹ • t (g • p)).t = ‖w‖ * p.t) :
    IsShift g' (w * σ b) (t * y * t⁻¹) := by
  intro p
  obtain ⟨q, rfl⟩ : ∃ q, g'⁻¹ • t (g • q) = p :=
    ⟨g⁻¹ • t.symm (g' • p), by rw [smul_inv_smul, t.apply_symm_apply, inv_smul_smul]⟩
  have h1 : (t * y * t⁻¹) (g' • g'⁻¹ • t (g • q)) = t (g • shift b q) := by
    rw [smul_inv_smul, ← hy]
    exact congrArg (fun q => t (y q)) (t.symm_apply_apply _)
  rw [h1, ← smul_inv_smul g' (t (g • shift b q))]
  refine congrArg (g' • ·) (UpperHalfSpace.ext ?_ ?_)
  · rw [(h _).1]
    change _ = (g'⁻¹ • t (g • q)).z + _
    rw [(h q).1]
    change w * σ (q.z + b) + v = _
    rw [map_add]
    ring
  · rw [(h _).2]
    exact (h q).2.symm

end IsShift

/-- No antilinear similarity multiplies two independent vectors by the same sign. -/
theorem false_of_conj_eq {a b w : ℂ} (h : LinearIndependent ℝ ![a, b]) (hw : w ≠ 0) {e : ℤ}
    (h1 : w * starRingEnd ℂ a = e * a) (h2 : w * starRingEnd ℂ b = e * b) : False := by
  have key : starRingEnd ℂ a * b = starRingEnd ℂ b * a := by
    refine mul_left_cancel₀ hw ?_
    linear_combination b * h1 - a * h2
  have hre : starRingEnd ℂ (starRingEnd ℂ b * a) = starRingEnd ℂ b * a := by
    rw [map_mul, Complex.conj_conj, mul_comm, key]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hre
  have hb : b ≠ 0 := h.ne_zero 1
  have := LinearIndependent.pair_iff.1 h (Complex.normSq b) (-r) (by
    simp only [Complex.real_smul, Complex.ofReal_neg, neg_mul]
    rw [← Complex.mul_conj, ← hr]
    ring)
  exact hb (Complex.normSq_eq_zero.1 this.1)

section Pair

variable {g : SpecialLinearGroup (Fin 2) ℂ} {a b : ℂ} {t x y : UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- An isometry that acts on a pair of independent translations by a sign is a Möbius map that
acts on the horizontal planes as `z ↦ ± z + v`. -/
theorem exists_of_conj_eq_zpow (hab : LinearIndependent ℝ ![a, b]) (hx : IsShift g a x)
    (hy : IsShift g b y) {e : ℤˣ} (h1 : t * x * t⁻¹ = x ^ (e : ℤ))
    (h2 : t * y * t⁻¹ = y ^ (e : ℤ)) :
    (∃ A, t = moebius A) ∧
      ∃ v : ℂ, ∀ p, (g⁻¹ • t (g • p)).z = (e : ℤ) * p.z + v ∧ (g⁻¹ • t (g • p)).t = p.t := by
  obtain ⟨w, v, σ, hw, hσ, hT⟩ := hx.exists_similarity (g' := g) (hab.ne_zero 0)
    (h1 ▸ hx.zpow (e : ℤ))
  have ha : w * σ a = (e : ℤ) * a := (hx.conj hT).injective (h1 ▸ hx.zpow (e : ℤ))
  have hb : w * σ b = (e : ℤ) * b := (hy.conj hT).injective (h2 ▸ hy.zpow (e : ℤ))
  rcases hσ with ⟨rfl, hA⟩ | ⟨rfl, -⟩
  · have hwe : w = (e : ℤ) := mul_right_cancel₀ (hab.ne_zero 0) ha
    refine ⟨hA, v, fun p => ⟨by rw [(hT p).1, hwe]; rfl, ?_⟩⟩
    rw [(hT p).2, hwe]
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  · exact (false_of_conj_eq hab hw ha hb).elim

/-- An isometry that commutes with two independent translations is a translation. -/
theorem exists_isShift_of_commute (hab : LinearIndependent ℝ ![a, b]) (hx : IsShift g a x)
    (hy : IsShift g b y) (h1 : Commute t x) (h2 : Commute t y) : ∃ v, IsShift g v t := by
  obtain ⟨-, v, hv⟩ := exists_of_conj_eq_zpow (e := 1) hab hx hy
    (by rw [Units.val_one, zpow_one, h1.eq, mul_inv_cancel_right])
    (by rw [Units.val_one, zpow_one, h2.eq, mul_inv_cancel_right])
  refine ⟨v, fun p => ?_⟩
  rw [← smul_inv_smul g (t (g • p))]
  exact congrArg (g • ·) (UpperHalfSpace.ext (by rw [(hv p).1]; simp [shift]) (hv p).2)

/-- An isometry that inverts two independent translations is an involution. -/
theorem sq_eq_one_of_conj_eq_inv (hab : LinearIndependent ℝ ![a, b]) (hx : IsShift g a x)
    (hy : IsShift g b y) (h1 : t * x * t⁻¹ = x⁻¹) (h2 : t * y * t⁻¹ = y⁻¹) : t ^ 2 = 1 := by
  obtain ⟨-, v, hv⟩ := exists_of_conj_eq_zpow (e := -1) hab hx hy (by simpa using h1)
    (by simpa using h2)
  refine IsometryEquiv.ext fun p => ?_
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨_, smul_inv_smul g p⟩
  have h := hv (g⁻¹ • t (g • q))
  rw [smul_inv_smul, (hv q).1, (hv q).2] at h
  rw [pow_two, IsometryEquiv.mul_apply, ← smul_inv_smul g (t (t (g • q)))]
  exact congrArg (g • ·) (UpperHalfSpace.ext (by rw [h.1]; simp) h.2)

end Pair

/-- A lattice in the plane comes close to every vector. -/
theorem exists_norm_add_le {a b : ℂ} (hab : LinearIndependent ℝ ![a, b]) (v : ℂ) :
    ∃ r s : ℤ, ‖v + (r * a + s * b)‖ ≤ ‖a‖ + ‖b‖ := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, v = x * a + y * b := by
    let B := basisOfLinearIndependentOfCardEqFinrank hab (by simp [Complex.finrank_real_complex])
    refine ⟨B.repr v 0, B.repr v 1, ?_⟩
    have := B.sum_repr v
    simp only [Fin.sum_univ_two, Complex.real_smul, B, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact this.symm
  refine ⟨-⌊x⌋, -⌊y⌋, ?_⟩
  have e : (x * a + y * b + ((-⌊x⌋ : ℤ) * a + (-⌊y⌋ : ℤ) * b) : ℂ) =
      ((Int.fract x : ℝ) : ℂ) * a + ((Int.fract y : ℝ) : ℂ) * b := by
    simp only [Int.fract, Complex.ofReal_sub, Int.cast_neg, Complex.ofReal_intCast]
    ring
  have h : ∀ (r : ℝ) (c : ℂ), ‖((Int.fract r : ℝ) : ℂ) * c‖ ≤ ‖c‖ := fun r c => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg r)]
    exact mul_le_of_le_one_left (norm_nonneg c) (Int.fract_lt_one r).le
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (h x a) (h y b))

/-- A translation of a horoball that commutes with an isometry which moves the horoball off itself
is trivial. -/
theorem eq_one_of_disjoint {g : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    {e γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (he : IsShift g w e) (hcomm : γ * e * γ⁻¹ = e)
    (hdisj : Disjoint (γ '' horoball g) (horoball g)) : e = 1 := by
  suffices hw0 : w = 0 from (hw0 ▸ he).eq IsShift.one
  by_contra h0
  obtain ⟨ω, u, σ, hω, -, hT⟩ := he.exists_similarity (g' := g) h0 (hcomm.symm ▸ he)
  have hω' : 0 < ‖ω‖ := norm_pos_iff.2 hω
  have hpos : 0 < 2 / ‖ω‖ := by positivity
  set p := UpperHalfSpace.mk 0 (2 + 2 / ‖ω‖) (by positivity) with hp
  refine Set.disjoint_left.1 hdisj ⟨g • p, ⟨p, ?_, rfl⟩, rfl⟩
    ⟨g⁻¹ • γ (g • p), ?_, smul_inv_smul _ _⟩
  · change 1 < 2 + 2 / ‖ω‖
    linarith
  · change 1 < (g⁻¹ • γ (g • p)).t
    rw [(hT p).2]
    change 1 < ‖ω‖ * (2 + 2 / ‖ω‖)
    rw [mul_add, mul_div_cancel₀ _ hω'.ne']
    linarith

/-- The conjugates of an isometry by bounded translations of a horoball move one point by a bounded
distance. -/
theorem exists_forall_dist_le (g : SpecialLinearGroup (Fin 2) ℂ)
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (C : ℝ) :
    ∃ (q : UpperHalfSpace) (R : ℝ), ∀ (d : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ), ‖u‖ ≤ C →
      IsShift g u d → dist ((d * γ * d⁻¹) q) q ≤ R := by
  have hcont : Continuous fun z : ℂ =>
      dist (γ (g • UpperHalfSpace.mk z 1 one_pos)) (g • UpperHalfSpace.mk z 1 one_pos) := by
    have h := (continuous_mk_coordinates (f := fun z : ℂ => (z, (1 : ℝ))) (by fun_prop)
      fun _ => one_pos).const_smul g
    exact (γ.continuous.comp h).dist h
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) C).image hcont).bddAbove
  refine ⟨g • UpperHalfSpace.mk 0 1 one_pos, R, fun d u hu hd => ?_⟩
  have hp : d⁻¹ (g • UpperHalfSpace.mk 0 1 one_pos) = g • UpperHalfSpace.mk (-u) 1 one_pos := by
    rw [hd.inv]
    exact congrArg (g • ·) (UpperHalfSpace.ext (zero_add _) rfl)
  have hle := hR ⟨-u, by simpa only [mem_closedBall_zero_iff, norm_neg] using hu, rfl⟩
  refine le_of_eq_of_le ?_ hle
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hp, ← d⁻¹.dist_eq, hp]
  exact congrArg (dist · _) (d.symm_apply_apply _)

/-- **A symmetry that commutes with a cusp group has finite order modulo the group.**  Let `Γ` act
properly discontinuously with a cusp whose group consists of translations in a coordinate `g`, and
let `t` normalise `Γ` and commute with this group.  If `Γ` has an element that moves the horoball
of the cusp off itself, a power of `t` lies in `Γ`. -/
theorem exists_pow_mem {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ (c : UpperHalfSpace) (r : ℝ), {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      γ ∈ Γ ∧ (γ '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite)
    {g : SpecialLinearGroup (Fin 2) ℂ} {a b : ℂ} {t x y γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hab : LinearIndependent ℝ ![a, b]) (hx : IsShift g a x) (hy : IsShift g b y)
    (hxΓ : x ∈ Γ) (hyΓ : y ∈ Γ) (ht : ∀ δ ∈ Γ, t * δ * t⁻¹ ∈ Γ)
    (h1 : Commute t x) (h2 : Commute t y) (hγ : γ ∈ Γ)
    (hdisj : Disjoint (γ '' horoball g) (horoball g)) : ∃ p, 0 < p ∧ t ^ p ∈ Γ := by
  obtain ⟨v, hv⟩ := exists_isShift_of_commute hab hx hy h1 h2
  choose r s hrs using fun n : ℕ => exists_norm_add_le hab (n * v)
  have hd : ∀ n, IsShift g (n * v + (r n * a + s n * b)) (t ^ n * (x ^ r n * y ^ s n)) := fun n =>
    (hv.pow n).mul ((hx.zpow _).mul (hy.zpow _))
  have htn : ∀ (n : ℕ), ∀ δ ∈ Γ, t ^ n * δ * (t ^ n)⁻¹ ∈ Γ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact fun δ hδ => by simpa [pow_succ', mul_assoc] using ht _ (ih δ hδ)
  have hz : ∀ n, x ^ r n * y ^ s n ∈ Γ := fun n => mul_mem (zpow_mem hxΓ _) (zpow_mem hyΓ _)
  obtain ⟨q, R, hR⟩ := exists_forall_dist_le g γ (‖a‖ + ‖b‖)
  set d : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace := fun n => t ^ n * (x ^ r n * y ^ s n)
  have hmem : ∀ n, d n * γ * (d n)⁻¹ ∈ {δ : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      δ ∈ Γ ∧ (δ '' Metric.closedBall q R ∩ Metric.closedBall q R).Nonempty} := by
    intro n
    have hle := hR (d n) _ (hrs n) (hd n)
    refine ⟨?_, (d n * γ * (d n)⁻¹) q,
      Set.mem_image_of_mem _ (Metric.mem_closedBall_self (dist_nonneg.trans hle)), hle⟩
    have := htn n _ (mul_mem (mul_mem (hz n) hγ) (inv_mem (hz n)))
    simpa only [d, _root_.mul_inv_rev, mul_assoc] using this
  obtain ⟨n, n', hlt, heq⟩ := (hΓ q R).exists_lt_map_eq_of_forall_mem hmem
  have h3 : d n * γ * (d n)⁻¹ = d n' * γ * (d n')⁻¹ := heq
  have h4 : γ * ((d n)⁻¹ * d n') * γ⁻¹ = (d n)⁻¹ * d n' := by
    rw [mul_inv_eq_iff_eq_mul]
    refine eq_mul_inv_iff_mul_eq.1 ?_
    calc γ = (d n)⁻¹ * (d n * γ * (d n)⁻¹) * d n := by group
      _ = _ := by rw [h3]; group
  have h1 : t ^ n * (x ^ r n * y ^ s n) = t ^ n' * (x ^ r n' * y ^ s n') :=
    inv_mul_eq_one.1 (eq_one_of_disjoint ((hd n).inv.mul (hd n')) h4 hdisj)
  refine ⟨n' - n, Nat.sub_pos_of_lt hlt, ?_⟩
  have h6 : t ^ (n' - n) = (x ^ r n * y ^ s n) * (x ^ r n' * y ^ s n')⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← mul_right_inj (t ^ n), ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hlt.le, h1]
  rw [h6]
  exact mul_mem (hz n) (inv_mem (hz n'))

end FurtherProofs.HaydenSundberg

end
