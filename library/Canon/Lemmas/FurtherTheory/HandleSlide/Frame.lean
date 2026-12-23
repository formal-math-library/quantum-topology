/-
Every cobordism contains a standard frame.
-/
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel
import Canon.Lemmas.FiniteTypeFoundations.Topology.SideReparam

/-!
# Frames of cobordisms

Far from the handles the boundary of a cobordism looks like the boundary of a cube.  In a collar of
the boundary it therefore contains a copy of the frame which is left of the cube `[-1, 1]³` when
the block `|x| < ℓ`, `|y| < 1/2` is taken out.  A point of the frame is found in the collar by
central projection of the cube.

## Main definitions

* `FurtherTheory.HandleSlide.frame ℓ`: the frame.
* `FurtherTheory.HandleSlide.IsFrame M ω C`: the frame `ω` of the cobordism `M`, with core `C`.

## Main results

* `FurtherTheory.HandleSlide.exists_isFrame`: every cobordism has a frame.
-/

open Set Function Topology TopManifold FiniteTypeFoundations
open scoped unitInterval

noncomputable section

namespace FurtherTheory.HandleSlide

variable {g f n : ℕ} {ℓ : ℝ}

/-- The largest absolute value of a coordinate. -/
def cubeNorm (q : Space) : ℝ :=
  max (max |q 0| |q 1|) |q 2|

@[fun_prop]
theorem continuous_cubeNorm : Continuous cubeNorm := by
  unfold cubeNorm; fun_prop

theorem cubeNorm_smul {c : ℝ} (hc : 0 ≤ c) (q : Space) : cubeNorm (c • q) = c * cubeNorm q := by
  simp [cubeNorm, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]

theorem cubeNorm_le_one_iff {q : Space} : cubeNorm q ≤ 1 ↔ |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1 := by
  simp [cubeNorm, and_assoc]

/-- A point whose first two coordinates are not both small. -/
def IsOuter (ℓ : ℝ) (q : Space) : Prop :=
  ℓ ≤ |q 0| ∨ 1 / 2 ≤ |q 1|

/-- The **frame**: the cube without the block `|x| < ℓ`, `|y| < 1/2`. -/
def frame (ℓ : ℝ) : Set Space :=
  {q | cubeNorm q ≤ 1 ∧ IsOuter ℓ q}

instance : CompactSpace (frame ℓ) := by
  have hc : IsClosed (frame ℓ) := (isClosed_le continuous_cubeNorm continuous_const).inter
    ((isClosed_le continuous_const (by fun_prop : Continuous fun q : Space => |q 0|)).union
      (isClosed_le continuous_const (by fun_prop : Continuous fun q : Space => |q 1|)))
  refine isCompact_iff_compactSpace.1
    ((isCompact_closedBall (0 : Space) 2).of_isClosed_subset hc fun q hq => ?_)
  obtain ⟨h0, h1, h2⟩ := cubeNorm_le_one_iff.1 hq.1
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_two,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2)]

/-- The handles of `F_n` do not reach the points with first coordinate `≥ ℓ`. -/
def IsWide (n : ℕ) (ℓ : ℝ) : Prop :=
  (1 - ℓ) * ((n : ℝ) + 1) ≤ 1

/-- Outer points lie on no handle. -/
theorem IsWide.lt_coreDistSq (h : IsWide n ℓ) {q : Space} (hq : IsOuter ℓ q) (i : Fin n) :
    (1 / 12) ^ 2 < coreDistSq n i q := by
  by_contra hc
  have hle := not_lt.1 hc
  obtain ⟨c0, c1⟩ := abs_le.1 (abs_handleCoord_le hle)
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  unfold handleCoord at c0 c1
  unfold IsWide at h
  rcases hq with hq | hq
  · rcases le_abs.1 hq with hq | hq
    · nlinarith [mul_le_mul_of_nonneg_right hq hn.le]
    · nlinarith [mul_le_mul_of_nonneg_right hq hn.le]
  · have h1 : q 1 ^ 2 ≤ (1 / 12) ^ 2 := (le_add_of_nonneg_left (sq_nonneg _)).trans hle
    linarith [abs_le_of_sq_le_sq h1 (by norm_num)]

/-- Surfaces are flat at their outer points. -/
theorem IsWide.apply_two_eq_zero (h : IsWide n ℓ) {q : Space} (hq : q ∈ standardSurface n)
    (ho : IsOuter ℓ q) : q 2 = 0 :=
  hq.2.2.2.elim And.left fun ⟨i, hi⟩ => absurd hi (h.lt_coreDistSq ho i).ne'

/-- The outer points of the square belong to the surface. -/
theorem IsWide.flat_mem (h : IsWide n ℓ) {q : Space} (hq : IsOuter ℓ q) (h0 : max |q 0| |q 1| ≤ 1) :
    (!₂[q 0, q 1, 0] : Space) ∈ standardSurface n :=
  ⟨(le_max_left _ _).trans h0, (le_max_right _ _).trans h0, le_rfl, Or.inl ⟨rfl, fun i =>
    (h.lt_coreDistSq (q := !₂[q 0, q 1, 0]) hq i).le⟩⟩

/-- **An outer point lies in the model surface if and only if it lies in the boundary of the
cube.** -/
theorem mem_modelSurface_iff (hg : IsWide g ℓ) (hf : IsWide f ℓ) {q : Space} (hq : IsOuter ℓ q) :
    q ∈ modelSurface g f ↔ cubeNorm q = 1 := by
  constructor
  · rintro ((⟨p, hp, rfl⟩ | h) | ⟨p, hp, rfl⟩)
    · have e := hg.apply_two_eq_zero hp (by simpa [IsOuter, vertical] using hq)
      simp [cubeNorm, vertical, e, hp.1, hp.2.1]
    · rw [cubeNorm, h.1, max_eq_left h.2]
    · have e := hf.apply_two_eq_zero hp (by simpa [IsOuter, vertical] using hq)
      simp [cubeNorm, vertical, e, hp.1, hp.2.1]
  · intro h
    have h0 : max |q 0| |q 1| ≤ 1 := (le_max_left _ _).trans h.le
    rcases max_choice (max |q 0| |q 1|) |q 2| with e | e
    · exact Or.inl (Or.inr ⟨e.symm.trans h, (le_max_right _ _).trans h.le⟩)
    · rcases (abs_eq zero_le_one).1 (e.symm.trans h) with e | e
      · exact Or.inl (Or.inl ⟨_, hg.flat_mem hq h0,
          space_ext (by simp [vertical]) (by simp [vertical]) (by simp [vertical, e])⟩)
      · exact Or.inr ⟨_, hf.flat_mem hq h0, space_ext (by simp [vertical]) (by simp [vertical])
          (by simp [vertical, e])⟩

/-- The map `ω` is a **frame** of the cobordism `M` with core `C`: it embeds the frame, it is the
parametrisation on the boundary, and the core is closed, covers the rest and meets the frame only
around the block. -/
structure IsFrame (M : Cobordism g f) (ω : C(frame ℓ, M.carrier)) (C : Set M.carrier) : Prop where
  injective : Injective ω
  isClosed : IsClosed C
  mem_or : ∀ m, m ∈ C ∨ m ∈ range ω
  le_of_mem : ∀ q, ω q ∈ C → |(q : Space) 0| ≤ ℓ ∧ |(q : Space) 1| ≤ 1 / 2
  eq_param : ∀ (q : frame ℓ) (p : modelSurface g f), (q : Space) = p → ω q = M.param p
  param_mem_iff : ∀ p : modelSurface g f,
    M.param p ∈ C ↔ |(p : Space) 0| ≤ ℓ ∧ |(p : Space) 1| ≤ 1 / 2

/-- **Every cobordism contains a frame.** -/
theorem exists_isFrame (M : Cobordism g f) (h0 : 0 < ℓ) (hg : IsWide g ℓ) (hf : IsWide f ℓ) :
    ∃ (ω : C(frame ℓ, M.carrier)) (C : Set M.carrier), IsFrame M ω C := by
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  obtain ⟨k, hk, hk0, -, hop⟩ := exists_boundaryCollar M.isTopologicalManifold
  let e : modelSurface g f ≃ₜ boundary 3 M.carrier :=
    M.isEmbedding_param.toHomeomorph.trans (Homeomorph.setCongr M.range_param)
  let K : C(modelSurface g f × I, M.carrier) :=
    k.comp ((e : C(modelSurface g f, boundary 3 M.carrier)).prodMap (ContinuousMap.id I))
  have hK : Injective K := hk.injective.comp (e.injective.prodMap injective_id)
  have hK0 : ∀ p, K (p, 0) = M.param p := fun p => hk0 (e p)
  -- the collar over the frame
  let V : Set (modelSurface g f × I) :=
    {s | ℓ < (1 - s.2) * |(s.1 : Space) 0| ∨ 1 / 2 < (1 - s.2) * |(s.1 : Space) 1|}
  have hV : IsOpen V := by
    have h : ∀ i : Fin 3, Continuous fun s : modelSurface g f × I =>
        (1 - (s.2 : ℝ)) * |(s.1 : Space) i| := fun i => by fun_prop
    exact (isOpen_lt continuous_const (h 0)).union (isOpen_lt continuous_const (h 1))
  have hout : ∀ {c : ℝ} {q : Space}, c ≤ 1 → ℓ < c * |q 0| ∨ 1 / 2 < c * |q 1| → IsOuter ℓ q :=
    fun {c q} hc h => h.imp
      (fun h => h.le.trans (mul_le_of_le_one_left (abs_nonneg _) hc))
      (fun h => h.le.trans (mul_le_of_le_one_left (abs_nonneg _) hc))
  have hV1 : ∀ s ∈ V, (s.2 : ℝ) < 1 := fun s hs => by
    by_contra h
    have e : 1 - (s.2 : ℝ) = 0 := by linarith [s.2.2.2]
    rcases hs with hs | hs <;> rw [e, zero_mul] at hs
    exacts [h0.not_gt hs, absurd hs (by norm_num)]
  have hop' : IsOpen (K '' V) := by
    obtain ⟨O, hO, hOV⟩ := (K.continuous.isClosedEmbedding hK).isInducing.isOpen_iff.1 hV
    have himg : K '' V = O ∩ k '' {q | (q.2 : ℝ) < 1} := by
      ext z
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨hOV.superset hs, (e s.1, s.2), hV1 s hs, rfl⟩
      · rintro ⟨hz, q, -, rfl⟩
        have hq : K (e.symm q.1, q.2) = k q := congrArg (fun y => k (y, q.2)) (e.apply_symm_apply _)
        exact ⟨_, hOV.subset (show K _ ∈ O from hq ▸ hz), hq⟩
    exact himg ▸ hO.inter hop
  have hpos : ∀ {q : Space}, IsOuter ℓ q → 0 < cubeNorm q := fun h => by
    rcases h with h | h
    · exact h0.trans_le (h.trans ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le
        (h.trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hproj : ∀ q : frame ℓ, (cubeNorm q)⁻¹ • (q : Space) ∈ modelSurface g f := fun q => by
    have h := hpos q.2.2
    have habs : ∀ i, |(q : Space) i| ≤ |((cubeNorm q)⁻¹ • (q : Space)) i| := fun i => by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h)]
      exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ h).2 q.2.1)
    exact (mem_modelSurface_iff hg hf (q.2.2.imp (·.trans (habs 0)) (·.trans (habs 1)))).2
      ((cubeNorm_smul (inv_pos.2 h).le _).trans (inv_mul_cancel₀ h.ne'))
  have hc : Continuous fun q : frame ℓ => (cubeNorm q)⁻¹ • (q : Space) :=
    ((continuous_cubeNorm.comp continuous_subtype_val).inv₀ fun q => (hpos q.2.2).ne').smul
      continuous_subtype_val
  let ω : C(frame ℓ, M.carrier) := K.comp
    ⟨fun q => (⟨(cubeNorm q)⁻¹ • (q : Space), hproj q⟩,
      ⟨1 - cubeNorm q, by linarith [q.2.1], by linarith [hpos q.2.2]⟩),
      (hc.subtype_mk _).prodMk (Continuous.subtype_mk (by fun_prop) _)⟩
  have hω : ∀ (q : frame ℓ) (s : modelSurface g f × I),
      (q : Space) = (1 - (s.2 : ℝ)) • (s.1 : Space) → cubeNorm q = 1 - s.2 → ω q = K s :=
    fun q s hq hs => by
      have h := hpos q.2.2
      refine congrArg K (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · show (cubeNorm q)⁻¹ • (q : Space) = s.1
        rw [hq, ← hq, hs, hq, inv_smul_smul₀ (hs ▸ h).ne']
      · show 1 - cubeNorm q = s.2
        linarith
  refine ⟨ω, (K '' V)ᶜ, fun q q' h => ?_, hop'.isClosed_compl, fun m => ?_, fun q hq => ?_,
    fun q p hqp => ?_, fun p => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hK h)
    have hN : cubeNorm q = cubeNorm q' := by linarith [congrArg Subtype.val e2]
    have e : (cubeNorm q)⁻¹ • (q : Space) = (cubeNorm q')⁻¹ • (q' : Space) :=
      congrArg Subtype.val e1
    rw [hN] at e
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (hpos q'.2.2).ne') e)
  · by_cases hm : m ∈ K '' V
    · obtain ⟨s, hs, rfl⟩ := hm
      have h1 : 0 ≤ 1 - (s.2 : ℝ) := by linarith [s.2.2.2]
      have hN : cubeNorm ((1 - (s.2 : ℝ)) • (s.1 : Space)) = 1 - s.2 := by
        rw [cubeNorm_smul h1, (mem_modelSurface_iff hg hf
          (hout (by linarith [s.2.2.1]) hs)).1 s.1.2, mul_one]
      refine Or.inr ⟨⟨(1 - (s.2 : ℝ)) • (s.1 : Space), hN.trans_le (by linarith [s.2.2.1]), ?_⟩,
        hω _ s rfl hN⟩
      simpa [IsOuter, abs_mul, abs_of_nonneg h1] using hs.imp le_of_lt le_of_lt
    · exact Or.inl hm
  · have h := hpos q.2.2
    have habs : ∀ i,
        (1 - (1 - cubeNorm q)) * |((cubeNorm q)⁻¹ • (q : Space)) i| = |(q : Space) i| :=
      fun i => by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h), sub_sub_cancel,
          mul_inv_cancel_left₀ h.ne']
    have hnot : ¬ (ℓ < |(q : Space) 0| ∨ 1 / 2 < |(q : Space) 1|) := fun hlt =>
      hq ⟨_, hlt.imp (·.trans_eq (habs 0).symm) (·.trans_eq (habs 1).symm), rfl⟩
    simpa only [not_or, not_lt] using hnot
  · have hN := (mem_modelSurface_iff hg hf q.2.2).1 (hqp ▸ p.2)
    exact (hω q (p, 0) (by simp [hqp]) (by simp [hN])).trans (hK0 p)
  · rw [← hK0, mem_compl_iff, hK.mem_set_image]
    simp [V]

end FurtherTheory.HandleSlide

end
