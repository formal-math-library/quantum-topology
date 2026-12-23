/-
The cylinder over the 2-sphere, cut along its middle sphere and capped off.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Links3.Manifold3.CircleSphereCut

/-!
# Cutting `S² × ℝ` along a sphere

The cylinder `S² × ℝ` without its middle sphere `S² × {0}` consists of two copies of `ℝ³` without
the origin, in polar coordinates.

## Main definition

* `Published3.cylinderToBalls`: the map to the two copies of `ℝ³`.
-/

open Metric Module Set Topology

namespace Published3

/-- The map from `S² × ℝ` to two copies of `ℝ³` that sends `(x, t)` to `t x` in the first copy if
`t` is positive, and to `-t x` in the second copy otherwise. -/
noncomputable def cylinderToBalls (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3) :=
  if 0 < p.2 then .inl (p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)))
  else .inr (-p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)))

/-- The upper half of the cylinder is the first punctured copy of `ℝ³`. -/
theorem cylinderToBalls_apply {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ} (ht : 0 < t) :
    cylinderToBalls (x, t) = .inl (t • (x : EuclideanSpace ℝ (Fin 3))) :=
  if_pos ht

/-- The lower half of the cylinder is the second punctured copy of `ℝ³`. -/
theorem cylinderToBalls_apply_neg {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {t : ℝ}
    (ht : 0 < t) : cylinderToBalls (x, -t) = .inr (t • (x : EuclideanSpace ℝ (Fin 3))) :=
  (if_neg (neg_neg_iff_pos.2 ht).not_gt).trans (by rw [neg_neg])

/-- Polar coordinates of `ℝ³` without the origin. -/
theorem isOpenEmbedding_exp_smul : IsOpenEmbedding
    fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2) × ℝ)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) _)
  have hc : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)) := by fun_prop
  have hi : Function.Injective fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ =>
      Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin 3)) := fun p q h => by
    have h' : Real.exp p.2 = Real.exp q.2 := by
      simpa [norm_smul] using congrArg norm h
    simp only [h'] at h
    exact Prod.ext (Subtype.ext (smul_right_injective _ (Real.exp_ne_zero _) h))
      (Real.exp_injective h')
  exact .of_continuous_injective_isOpenMap hc hi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (F := EuclideanSpace ℝ (Fin 3)) (by simp) continuous_id Function.injective_id
      (fun p => ⟨chartAt _ p, mem_chart_source _ p⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hc hi)

/-- The polar coordinates on the two halves of the cylinder. -/
private theorem exists_halves : ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ⊕
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
    IsOpenEmbedding φ ∧ range φ = {p | p.2 ≠ 0} ∧ IsOpenEmbedding (cylinderToBalls ∘ φ) ∧
      range (cylinderToBalls ∘ φ) = {.inl 0, .inr 0}ᶜ := by
  let P : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p => Real.exp p.2 • (p.1 : EuclideanSpace ℝ (Fin 3))
  have hP : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → ∃ p, P p = v := fun v hv =>
    ⟨(⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩, Real.log ‖v‖), by
      simp [P, Real.exp_log (norm_pos_iff.2 hv), smul_smul, hv]⟩
  have hP0 : ∀ p, P p ≠ 0 := fun p =>
    smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere p.1)
  have he : IsOpenEmbedding Real.exp :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal.comp Real.expOrderIso.toHomeomorph.isOpenEmbedding
  let φ : Bool → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    fun e p => (p.1, cond e (Real.exp p.2) (-Real.exp p.2))
  have hcomp : cylinderToBalls ∘ Sum.elim (φ true) (φ false) =
      Sum.elim (Sum.inl ∘ P) (Sum.inr ∘ P) := by
    rw [Sum.comp_elim]
    exact congrArg₂ Sum.elim (funext fun p => cylinderToBalls_apply (Real.exp_pos _))
      (funext fun p => cylinderToBalls_apply_neg (Real.exp_pos _))
  have hφ : ∀ e, IsOpenEmbedding (φ e) := fun e => by
    cases e
    exacts [IsOpenEmbedding.id.prodMap ((Homeomorph.neg ℝ).isOpenEmbedding.comp he),
      IsOpenEmbedding.id.prodMap he]
  refine ⟨Sum.elim (φ true) (φ false), (hφ true).sumElim (hφ false)
    ((hφ true).injective.sumElim (hφ false).injective fun p q h => ?_), ?_, ?_, ?_⟩
  · have h' : Real.exp p.2 = -Real.exp q.2 := congrArg Prod.snd h
    linarith [Real.exp_pos p.2, Real.exp_pos q.2]
  · rw [Sum.elim_range]
    ext ⟨x, t⟩
    refine ⟨?_, fun ht => (lt_or_gt_of_ne ht).symm.imp (fun h => ⟨(x, Real.log t), ?_⟩)
      fun h => ⟨(x, Real.log (-t)), ?_⟩⟩
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩) <;> rw [mem_ofPred_eq, ← hp]
      exacts [Real.exp_ne_zero _, neg_ne_zero.2 (Real.exp_ne_zero _)]
    · simp [φ, Real.exp_log h]
    · simp [φ, Real.exp_log_of_neg h]
  · rw [hcomp]
    exact (IsOpenEmbedding.inl.comp isOpenEmbedding_exp_smul).sumElim
      (IsOpenEmbedding.inr.comp isOpenEmbedding_exp_smul)
      ((Sum.inl_injective.comp isOpenEmbedding_exp_smul.injective).sumElim
        (Sum.inr_injective.comp isOpenEmbedding_exp_smul.injective) fun _ _ => Sum.inl_ne_inr)
  · rw [hcomp, Sum.elim_range]
    ext v
    refine ⟨?_, fun hv => ?_⟩
    · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩) <;> simp [hP0]
    · rcases v with v | v
      · obtain ⟨p, rfl⟩ := hP v (by simpa using hv)
        exact .inl ⟨p, rfl⟩
      · obtain ⟨p, rfl⟩ := hP v (by simpa using hv)
        exact .inr ⟨p, rfl⟩

/-- Without its middle sphere the cylinder is embedded as an open subset. -/
theorem isOpenEmbedding_domRestrict_cylinderToBalls :
    IsOpenEmbedding (domRestrict {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ | p.2 ≠ 0}
      cylinderToBalls) := by
  obtain ⟨φ, hφ, hr, hc, -⟩ := exists_halves
  exact isOpenEmbedding_domRestrict_of_comp hφ hr hc

/-- Only the two origins do not come from the cylinder. -/
theorem image_cylinderToBalls : cylinderToBalls '' {p | p.2 ≠ 0} = {.inl 0, .inr 0}ᶜ := by
  obtain ⟨φ, -, hr, -, hc⟩ := exists_halves
  rw [← hr, ← range_comp, hc]

end Published3
