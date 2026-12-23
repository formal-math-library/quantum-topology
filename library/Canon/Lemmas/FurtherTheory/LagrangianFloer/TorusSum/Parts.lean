/-
The parts of the connected sum with a thickened torus.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Gluing

/-!
# The parts of the connected sum

A part of the connected sum is the union of two open pieces, one from the three-manifold and one from
the thickened torus.
-/

open Set Topology

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

variable {Y : Type*} {b : ℂ × ℝ → Y} {U : Set Y} {J : Set ℝ}

/-- The part `U` of the three-manifold and the part `J` of the interval agree in the ball. -/
def Fits (b : ℂ × ℝ → Y) (U : Set Y) (J : Set ℝ) : Prop :=
  ∀ x, x ≠ 0 → (b x ∈ U ↔ ((torusBall (evert x)).2 : ℝ) ∈ J)

theorem evert_snd_mem {x : ℂ × ℝ} (hx : x ≠ 0) :
    (((torusBall (evert x)).2 : ℝ) ≤ 1 / 2 ↔ x.2 ≤ 0) ∧
      (1 / 2 ≤ ((torusBall (evert x)).2 : ℝ) ↔ 0 ≤ x.2) := by
  have hpi := Real.pi_pos
  have hN := inv_pos.2 (normSq_add_sq_pos hx)
  rw [coe_torusBall_snd, show (evert x).2 = (Complex.normSq x.1 + x.2 ^ 2)⁻¹ * x.2 from rfl]
  generalize (Complex.normSq x.1 + x.2 ^ 2)⁻¹ = N at hN
  have h1 : Real.arctan (N * x.2) ≤ 0 ↔ x.2 ≤ 0 := by
    have := Real.arctan_strictMono.le_iff_le (a := N * x.2) (b := 0)
    rw [Real.arctan_zero] at this
    exact this.trans ⟨fun h => not_lt.1 fun h' => h.not_gt (mul_pos hN h'),
      mul_nonpos_of_nonneg_of_nonpos hN.le⟩
  have h2 : 0 ≤ Real.arctan (N * x.2) ↔ 0 ≤ x.2 := by
    have := Real.arctan_strictMono.le_iff_le (a := 0) (b := N * x.2)
    rw [Real.arctan_zero] at this
    exact this.trans (mul_nonneg_iff_of_pos_left hN)
  constructor
  · rw [← h1, add_le_iff_nonpos_right, div_le_iff₀ (by positivity), zero_mul]
  · rw [← h2, le_add_iff_nonneg_right, le_div_iff₀ (by positivity), zero_mul]

theorem fits_fst (h : ∀ x, b x ∈ U ↔ x.2 ≤ 0) : Fits b U (Iic (1 / 2)) := fun x hx =>
  (h x).trans (evert_snd_mem hx).1.symm

theorem fits_snd (h : ∀ x, b x ∈ U ↔ 0 ≤ x.2) : Fits b U (Ici (1 / 2)) := fun x hx =>
  (h x).trans (evert_snd_mem hx).2.symm

theorem fits_surface (h : ∀ x, b x ∈ U ↔ x.2 = 0) : Fits b U {1 / 2} := fun x hx => by
  rw [h, mem_singleton_iff, le_antisymm_iff, le_antisymm_iff, (evert_snd_mem hx).1,
    (evert_snd_mem hx).2]

theorem Fits.mem_iff (h : Fits b U J) {x : ℂ × ℝ} (hx : x ≠ 0) :
    b (evert x) ∈ U ↔ ((torusBall x).2 : ℝ) ∈ J := by
  rw [h _ (evert_ne_zero hx), evert_evert hx]

variable [TopologicalSpace Y] [T1Space Y]

/-- The two balls are glued with one of them turned inside out. -/
theorem inl_evert (hb : IsOpenEmbedding b) {x : ℂ × ℝ} (hx : x ≠ 0) :
    inl b ⟨b (evert x), hb.injective.ne (evert_ne_zero hx)⟩ =
      inr b ⟨torusBall x, isOpenEmbedding_torusBall.injective.ne hx⟩ :=
  ((facts hb).2.2 _ _).2 ⟨⟨evert x, evert_ne_zero hx⟩, rfl,
    Subtype.ext (congrArg torusBall (evert_evert hx).symm)⟩

/-- The part of the thickened torus. -/
def torusPart (J : Set ℝ) : Set ((Circle × Circle) × unitInterval) :=
  {q | q ≠ torusBall 0 ∧ q.1 ≠ -1 ∧ (q.2 : ℝ) ∈ J}

variable (b U J) in
/-- The inclusion of the part of the thickened torus. -/
def torusInclusion : C(torusPart J, part b U J) where
  toFun q := ⟨inr b ⟨q, q.2.1⟩, .inr ⟨_, q.2.2, rfl⟩⟩
  continuous_toFun := (continuous_quot_mk.comp (by fun_prop)).subtype_mk _

theorem isOpenEmbedding_inclusion (hb : IsOpenEmbedding b) (h : Fits b U J) :
    IsOpenEmbedding (inclusion b U J) := by
  obtain ⟨h1, -, h3⟩ := facts hb
  have he : IsEmbedding (Subtype.val ∘ inclusion b U J) :=
    h1.isEmbedding.comp (IsEmbedding.inclusion (s := U \ {b 0}) (t := {y | y ≠ b 0}) fun y hy => hy.2)
  refine ⟨.of_comp (map_continuous _) continuous_subtype_val he, ?_⟩
  have : range (inclusion b U J) = Subtype.val ⁻¹' range (inl b) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y', hy', hx⟩ | ⟨q, hq, hx⟩ := x.2
      · exact ⟨⟨y', hy', y'.2⟩, Subtype.ext hx⟩
      · obtain ⟨x', rfl, rfl⟩ := (h3 y q).1 (hy.trans hx.symm)
        exact ⟨⟨b x', (h x' x'.2).2 hq.2, (seamFst hb.injective x').2⟩, Subtype.ext hy⟩
  rw [this]
  exact h1.isOpen_range.preimage continuous_subtype_val

theorem isOpenEmbedding_torusInclusion (hb : IsOpenEmbedding b) (h : Fits b U J) :
    IsOpenEmbedding (torusInclusion b U J) := by
  obtain ⟨-, h2, h3⟩ := facts hb
  have he : IsEmbedding (Subtype.val ∘ torusInclusion b U J) :=
    h2.isEmbedding.comp (IsEmbedding.inclusion (s := torusPart J) (t := {q | q ≠ torusBall 0})
      fun q hq => hq.1)
  refine ⟨.of_comp (map_continuous _) continuous_subtype_val he, ?_⟩
  have : range (torusInclusion b U J) = Subtype.val ⁻¹' range (inr b) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨q, hq⟩
      obtain ⟨y, hy, hx⟩ | ⟨q', hq', hx⟩ := x.2
      · obtain ⟨x', rfl, rfl⟩ := (h3 y q).1 (hx.trans hq.symm)
        exact ⟨⟨torusBall (evert x'), (seamSnd x').2, torusBall_ne _, (h x' x'.2).1 hy⟩,
          Subtype.ext hq⟩
      · exact ⟨⟨q', q'.2, hq'⟩, Subtype.ext hx⟩
  rw [this]
  exact h2.isOpen_range.preimage continuous_subtype_val

end FurtherTheory.LagrangianFloer.TorusSum

end
