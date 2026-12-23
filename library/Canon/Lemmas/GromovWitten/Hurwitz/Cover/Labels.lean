/-
Labels of the points of a framed cover over one value.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Loops
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.PoleEnds

/-!
# The labels of a fibre

The coordinates at the poles of a framed cover label the points over one large value: those in the
disc round the pole `i` are numbered in the order in which a large circle runs through them.

## Main definitions

* `GromovWitten.Anchor`: the value, the roots and the loops chosen once for all covers.
* `GromovWitten.FramedCover.label`: the labels.

## Main results

* `GromovWitten.FramedCover.monodromy_label`: the large circle rotates the labels of each pole.
-/

open Set Function Metric Topology Filter
open StableMappingClass.Moduli
open scoped Real

noncomputable section

namespace GromovWitten

variable {r n : ℕ} {b : Fin r → ℂ} {w : Fin n → ℕ}

/-- A large radius, a value outside of it, roots by which to normalise the discs round the poles and
to begin the numbering, and loops at the value, one round each of the points `b j`. -/
structure Anchor (b : Fin r → ℂ) (w : Fin n → ℕ) where
  /-- The radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  norm_lt : ∀ j, ‖b j‖ < radius
  /-- The value. -/
  base : ↥(range b)ᶜ
  lt_norm : radius < ‖(base : ℂ)‖
  /-- The scale of the coordinate at a pole. -/
  scale : Fin n → ℂ
  scale_pow : ∀ i, radius * scale i ^ w i = 1
  /-- The parameter of the first point in the disc round a pole. -/
  start : Fin n → ℂ
  start_pow : ∀ i, start i ^ w i = radius / base
  /-- The loops. -/
  loop : Fin r → FundamentalGroup ↥(range b)ᶜ base
  bijective_lift : Bijective (FreeGroup.lift loop)
  /-- The order in which their product is the large circle. -/
  order : Equiv.Perm (Fin r)
  prod_loop : ∀ c : Path base base,
    (∀ t, (c t : ℂ) = base * Complex.exp (2 * π * t * Complex.I)) →
      (List.ofFn fun k => loop (order k)).prod = FundamentalGroup.fromPath (.mk c)
  exists_circle : ∀ j, ∀ ε > (0 : ℝ), ∃ (η : ℂ) (y : ↥(range b)ᶜ)
    (δ : Path.Homotopic.Quotient base y), η ≠ 0 ∧ ‖η‖ < ε ∧ (y : ℂ) = b j + η ∧
    ∀ c : Path y y, (∀ t, (c t : ℂ) = b j + η * Complex.exp (2 * π * t * Complex.I)) →
      loop j = FundamentalGroup.fromPath ((δ.trans (.mk c)).trans δ.symm)

/-- There are such choices. -/
theorem nonempty_anchor (hb : Injective b) (hw : ∀ i, 0 < w i) : Nonempty (Anchor b w) := by
  obtain ⟨R, hR⟩ := (finite_range fun j => ‖b j‖).bddAbove
  have hR' : ∀ j, ‖b j‖ < max R 0 + 1 := fun j =>
    (hR ⟨j, rfl⟩).trans_lt ((le_max_left R 0).trans_lt (lt_add_one _))
  have hR0 : 0 < max R 0 + 1 := by positivity
  obtain ⟨z₀, g, σ, hz, hg, hprod, hcirc⟩ := exists_loops hb (L := max R 0 + 2) (by positivity)
    fun j => (hR' j).trans (by linarith)
  choose c hc using fun i =>
    IsAlgClosed.exists_pow_nat_eq (((max R 0 + 1 : ℝ) : ℂ)⁻¹) (hw i)
  choose v hv using fun i => IsAlgClosed.exists_pow_nat_eq (((max R 0 + 1 : ℝ) : ℂ) / z₀) (hw i)
  exact ⟨⟨_, hR0, hR', z₀, by rw [hz]; linarith, c, fun i => by
    rw [hc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hR0.ne')], v, hv, g, hg, σ, hprod, hcirc⟩⟩

/-- The root of unity by which the parameter turns when the value turns once. -/
def turn (k : ℕ) : ℂ := Complex.exp ((-(2 * π) / k : ℝ) * Complex.I)

/-- It is primitive. -/
theorem isPrimitiveRoot_turn {k : ℕ} (hk : k ≠ 0) : IsPrimitiveRoot (turn k) k := by
  have h := (Complex.isPrimitiveRoot_exp k hk).inv
  rwa [← Complex.exp_neg, show -(2 * π * Complex.I / k) = ((-(2 * π) / k : ℝ) * Complex.I) by
    push_cast; ring] at h

/-- One more turn leads to the next number. -/
theorem turn_pow_finRotate {k : ℕ} (m : Fin k) :
    turn k ^ (finRotate k m : ℕ) = turn k ^ (m : ℕ) * turn k := by
  have := m.neZero
  rw [finRotate_apply, ← pow_succ, Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod,
    ← pow_eq_pow_mod _ (isPrimitiveRoot_turn (NeZero.ne k)).pow_eq_one]

namespace Anchor

variable (B : Anchor b w)

/-- The value in the parameter. -/
theorem radius_div_base_mem_ring : (B.radius / B.base : ℂ) ∈ ring 0 1 := by
  have := B.radius_pos.trans B.lt_norm
  rw [ring, mem_ofPred, norm_div, Complex.norm_real, Real.norm_of_nonneg B.radius_pos.le]
  exact ⟨div_pos B.radius_pos this, (div_lt_one this).2 B.lt_norm⟩

/-- The large circle through the chosen value. -/
theorem exists_path : ∃ c : Path B.base B.base,
    ∀ t, (c t : ℂ) = B.base * Complex.exp (2 * π * t * Complex.I) := by
  have hmem : ∀ t : ℝ, B.base * Complex.exp (2 * π * t * Complex.I) ∈ (range b)ᶜ := by
    rintro t ⟨l, hl⟩
    have hn : ‖Complex.exp (2 * π * t * Complex.I)‖ = 1 := by
      exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * π * t)
    have h := (B.norm_lt l).trans B.lt_norm
    rw [hl, norm_mul, hn, mul_one] at h
    exact h.false
  exact ⟨{ toFun := fun t => ⟨_, hmem t⟩
           continuous_toFun := by fun_prop
           source' := Subtype.ext (by simp)
           target' := Subtype.ext (by simp) }, fun t => rfl⟩

/-- The large circle in the parameter. -/
theorem circle_eq {c : Path B.base B.base}
    (hc : ∀ t, (c t : ℂ) = B.base * Complex.exp (2 * π * t * Complex.I)) (t : unitInterval) :
    (c t : ℂ) = B.radius / (B.radius / B.base * Complex.exp ((-(2 * π) * t : ℝ) * Complex.I)) := by
  rw [hc, ← div_div, div_div_cancel₀ (Complex.ofReal_ne_zero.2 B.radius_pos.ne'), div_eq_mul_inv,
    ← Complex.exp_neg]
  congr 2
  push_cast
  ring

/-- The parameters of the points over the value. -/
theorem exists_equiv (i : Fin n) (hw : w i ≠ 0) :
    ∃ e : Fin (w i) ≃ {u : ℂ // u ^ w i = B.radius / B.base},
      ∀ m, (e m : ℂ) = B.start i * turn (w i) ^ (m : ℕ) := by
  have : NeZero (w i) := ⟨hw⟩
  have ht := isPrimitiveRoot_turn hw
  have hs : B.start i ≠ 0 := fun h => by
    have := B.start_pow i
    rw [h, zero_pow hw] at this
    exact ne_zero_of_mem_ring le_rfl B.radius_div_base_mem_ring this.symm
  refine ⟨Equiv.ofBijective (fun m => ⟨B.start i * turn (w i) ^ (m : ℕ), ?_⟩) ⟨?_, ?_⟩,
    fun m => rfl⟩
  · rw [mul_pow, B.start_pow, ← pow_mul, mul_comm (m : ℕ), pow_mul, ht.pow_eq_one, one_pow, mul_one]
  · intro m m' h
    exact Fin.ext (ht.pow_inj m.2 m'.2 (mul_left_cancel₀ hs (congrArg Subtype.val h)))
  · rintro ⟨u, hu⟩
    obtain ⟨m, hm, hmu⟩ := ht.eq_pow_of_pow_eq_one (ξ := u / B.start i) (by
      rw [div_pow, hu, B.start_pow,
        div_self (ne_zero_of_mem_ring le_rfl B.radius_div_base_mem_ring)])
    exact ⟨⟨m, hm⟩, Subtype.ext ((congrArg (B.start i * ·) hmu).trans (by field_simp))⟩

end Anchor

namespace FramedCover

variable (C : FramedCover b w) (B : Anchor b w)

/-- The points over the value are numbered. -/
theorem exists_label : ∃ ε : (Σ i, Fin (w i)) ≃ C.proj ⁻¹' {B.base},
    ∀ i A, C.IsPoleEnd B.radius (B.scale i) i A → ∀ m : Fin (w i),
      (ε ⟨i, m⟩ : C.body) = A (B.start i * turn (w i) ^ (m : ℕ)) := by
  have hR : (B.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 B.radius_pos.ne'
  have hw : ∀ i, w i ≠ 0 := fun i => (C.isSimpleCover.pos i).ne'
  have hbase := B.radius_div_base_mem_ring
  obtain ⟨A, P, hA⟩ := C.exists_isPoleEnd B.radius_pos B.norm_lt B.scale_pow
  obtain ⟨G, hG⟩ := P.exists_equiv hbase
    (fun u hu v hv h => by
      rw [div_eq_div_iff (ne_zero_of_mem_ring le_rfl hu) (ne_zero_of_mem_ring le_rfl hv)] at h
      exact (mul_left_cancel₀ hR h).symm) (y := B.base) (div_div_cancel₀ hR).symm
  choose e he using fun i => B.exists_equiv i (hw i)
  refine ⟨(Equiv.sigmaCongrRight e).trans G, fun i A' hA' m => ?_⟩
  rw [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, hG]
  simp only [he]
  refine ((hA i).1.eqOn hR (fun h => ?_) hA' (hA i).2 ?_).symm
  · have := B.scale_pow i
    rw [h, zero_pow (hw i), mul_zero] at this
    exact zero_ne_one this
  · rw [← he, ← pow_mem_ring_iff (C.isSimpleCover.pos i), (e i m).2]
    exact hbase

/-- The points over the value, numbered. -/
def label : (Σ i, Fin (w i)) ≃ C.proj ⁻¹' {B.base} := (C.exists_label B).choose

variable {C B}

/-- The numbers, in the disc round a pole. -/
theorem IsPoleEnd.label_eq {i : Fin n} {A : ℂ → C.body}
    (hA : C.IsPoleEnd B.radius (B.scale i) i A) (m : Fin (w i)) :
    (C.label B ⟨i, m⟩ : C.body) = A (B.start i * turn (w i) ^ (m : ℕ)) :=
  (C.exists_label B).choose_spec i A hA m

variable (C B)

/-- **The large circle rotates the numbers of each pole.** -/
theorem monodromy_label {c : Path B.base B.base}
    (hc : ∀ t, (c t : ℂ) = B.base * Complex.exp (2 * π * t * Complex.I)) (s : Σ i, Fin (w i)) :
    C.isCoveringMap_proj.monodromy (.mk c) (C.label B s) = C.label B (rotation w s) := by
  have hbase := B.radius_div_base_mem_ring
  obtain ⟨A, P, hA⟩ := C.exists_isPoleEnd B.radius_pos B.norm_lt B.scale_pow
  obtain ⟨i, m⟩ := s
  have : NeZero (w i) := m.neZero
  obtain ⟨e, he⟩ := B.exists_equiv i (NeZero.ne _)
  have hu : (e m : ℂ) ∈ ring 0 1 :=
    (pow_mem_ring_iff (C.isSimpleCover.pos i)).1 ((e m).2.symm ▸ hbase)
  have hl := (hA i).1.label_eq m
  rw [← he] at hl
  have hq : C.proj (A i (e m)) = B.base := (congrArg C.proj hl).symm.trans (C.label B ⟨i, m⟩).2
  rw [show C.label B ⟨i, m⟩ = ⟨A i (e m), hq⟩ from Subtype.ext hl]
  refine Subtype.ext ((P.monodromy_circle C.isCoveringMap_proj c (-(2 * π)) (B.circle_eq hc) hu
    (e m).2 hq).trans ((congrArg (A i) ?_).trans ((hA i).1.label_eq (finRotate (w i) m)).symm))
  rw [he, mul_assoc, turn_pow_finRotate]
  rfl

end FramedCover

end GromovWitten
