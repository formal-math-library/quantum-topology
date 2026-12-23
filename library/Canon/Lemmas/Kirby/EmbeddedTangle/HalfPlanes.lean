/-
The half planes of framed tangles with the same image.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Basic
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStrands
import Canon.Lemmas.Kirby.EmbeddedTangle.FramedCarried
import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.FramedProductFreeIsotopy
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.Ribbon.BlackboardClasses
import Canon.Lemmas.Tangle.WordStack

/-!
# Half planes of framed tangles

A framed tangle is determined, up to its parametrisation and to the choice of the framing vectors in
their half planes, by its image and by one vector in each half plane.  In particular a Kirby tangle
in the cube is determined by its points and its disks, and an isotopy of the cube is an isotopy of
Kirby tangles as soon as it carries the points, the disks and the blackboard framing.

## Main results

* `Kirby.halfPlanes_eq_of_carrier_eq`: the half planes of two tangles with the same image.
* `Kirby.CubeTangle.isIsotopic_of_image_eq`: a criterion for isotopies of Kirby tangles.
-/

open Function Metric Set TangleB Manifold

noncomputable section

namespace Kirby

variable {a c a' c' : ℕ}

/-- Two tangles in one box with the same image have the same tangent lines. -/
theorem exists_smul_mem_orientedCarrier {T : TangleB a c} {T' : TangleB a' c'}
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hc : T.carrier = T'.carrier)
    {p v : ℝ × ℝ × ℝ} (h : (p, v) ∈ T.orientedCarrier) :
    ∃ s : ℝ, s ≠ 0 ∧ (p, s • v) ∈ T'.orientedCarrier := by
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hw hh hc
  obtain ⟨s, r, hR⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  rw [hR.orientedCarrier_eq]
  have hs : ∀ b : Bool, (if b then (-1 : ℝ) else 1) ≠ 0 ∧
      (if b then (-1 : ℝ) else 1) * (if b then (-1 : ℝ) else 1) = 1 := fun b => by cases b <;> simp
  rcases h with ⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨_, (hs (s i)).1, Or.inl ⟨i, revParam (s i) t, revParam_mem_Icc _ ht, k, hk, ?_⟩⟩
    refine Prod.ext (by rw [reverse_arc, revParam_revParam]) ?_
    show _ = k • deriv (fun t => T.arc i (revParam (s i) t)) _
    rw [deriv_comp_revParam _ ((T.arc_contDiff i).differentiable (by simp)), revParam_revParam,
      smul_comm]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨_, (hs (r j)).1, Or.inr ⟨j, negParam (r j) t, k, hk, ?_⟩⟩
    refine Prod.ext (by rw [reverse_circle, negParam_negParam]) ?_
    show _ = k • deriv (fun t => T.circle j (negParam (r j) t)) _
    rw [deriv_comp_negParam, negParam_negParam, smul_comm]

/-- A half plane is spanned by any of its vectors and the tangent line. -/
theorem mem_halfPlanes_iff {T : FramedTangleB a c} {p u v w : ℝ × ℝ × ℝ}
    (hu : (p, u) ∈ halfPlanes T)
    (hv : (p, v) ∈ T.orientedCarrier) :
    (p, w) ∈ halfPlanes T ↔ ∃ s r : ℝ, 0 < s ∧ w = s • u + r • v := by
  obtain ⟨ν, v', hν, hv', s, r, hs, hu⟩ := hu
  obtain ⟨k, hk, rfl⟩ := T.exists_pos_smul_eq_of_mem_orientedCarrier hv hv'
  obtain rfl : u = s • ν + r • k • v := hu
  constructor
  · rintro ⟨ν', v'', hν', hv'', s', r', hs', e⟩
    obtain ⟨k', hk', rfl⟩ := T.exists_pos_smul_eq_of_mem_orientedCarrier hv hv''
    obtain rfl : ν = ν' := congrArg Prod.snd (T.eq_of_mem_framing_of_fst_eq hν hν' rfl)
    refine ⟨s' / s, r' * k' - s' / s * (r * k), by positivity, ?_⟩
    obtain rfl : w = s' • ν + r' • k' • v := e
    have h : s' / s * s = s' := div_mul_cancel₀ _ hs.ne'
    conv_lhs => rw [← h]
    module
  · rintro ⟨s', r', hs', rfl⟩
    refine ⟨ν, v, hν, hv, s' * s, s' * (r * k) + r', by positivity, ?_⟩
    module

/-- **Framed tangles with the same image** have the same half planes if these have common
vectors. -/
theorem halfPlanes_eq_of_carrier_eq {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hc : T.carrier = T'.carrier)
    (h : ∀ p ∈ T.carrier, ∃ u, (p, u) ∈ halfPlanes T ∧ (p, u) ∈ halfPlanes T') :
    halfPlanes T = halfPlanes T' := by
  ext ⟨p, w⟩
  by_cases hp : p ∈ T.carrier
  · obtain ⟨u, hu, hu'⟩ := h p hp
    obtain ⟨v, hv⟩ : ∃ v, (p, v) ∈ T.orientedCarrier := by
      obtain ⟨ν, v, -, hv, -⟩ := hu
      exact ⟨v, hv⟩
    obtain ⟨k, hk, hv'⟩ := exists_smul_mem_orientedCarrier hw hh hc hv
    rw [mem_halfPlanes_iff hu hv, mem_halfPlanes_iff hu' hv']
    constructor
    · rintro ⟨s, r, hs, rfl⟩
      exact ⟨s, r / k, hs, by rw [smul_smul, div_mul_cancel₀ _ hk]⟩
    · rintro ⟨s, r, hs, rfl⟩
      exact ⟨s, r * k, hs, by rw [smul_smul]⟩
  · have key : ∀ {a c : ℕ} {S : FramedTangleB a c}, (p, w) ∈ halfPlanes S → p ∈ S.carrier := by
      rintro a c S ⟨ν, v, hν, -⟩
      exact S.fst_mem_carrier_of_mem_framing hν
    exact ⟨fun h => absurd (key h) hp, fun h => absurd (key h) (hc ▸ hp)⟩

/-- The half planes of a blackboard framing contain the vector `(0, -1, 0)`. -/
theorem mem_halfPlanes_of_isBlackboard {T : FramedTangleB a c} (hT : T.IsBlackboard)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) : (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ halfPlanes T := by
  have h : (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ T.framing := by
    rw [FramedTangleB.framing_eq_of_isBlackboard T hT]
    exact mem_image_of_mem _ hp
  obtain ⟨v, hv⟩ := T.exists_mem_orientedCarrier_of_mem_framing h
  exact ⟨_, v, h, hv, 1, 0, one_pos, by simp⟩

namespace CubeTangle

variable {X Y : Finset ℝ} {K K' : CubeTangle X Y}

/-- A Kirby tangle in the cube is determined, up to isotopy, by its points and its disks. -/
theorem isIsotopic_of_undotted_eq (h : K.undotted = K'.undotted) (hd : K.disks = K'.disks) :
    K.IsIsotopic K' := by
  refine ⟨fun _ p => p, .refl _, ?_, by simp [hd]⟩
  have e : pushPair (fun p : ℝ × ℝ × ℝ => p) = id := by
    ext1 q
    simp [pushPair]
  rw [e, image_id]
  exact halfPlanes_eq_of_carrier_eq (K.width_eq.trans K'.width_eq.symm)
    (K.height_eq.trans K'.height_eq.symm) h fun p hp =>
      ⟨_, mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hp,
        mem_halfPlanes_of_isBlackboard K'.toKirbyTangle.isBlackboard (h.subset hp)⟩

/-- **A criterion for isotopies**: an isotopy of the cube carries the points and the disks, and it
carries the half planes of the blackboard framing to half planes that contain `(0, -1, 0)`. -/
theorem isIsotopic_of_image_eq {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily (openBox 1 1) Θ) (hu : K'.undotted = Θ 1 '' K.undotted)
    (hd : K'.disks = (Θ 1 '' ·) '' K.disks)
    (hb : ∀ p ∈ K.undotted, (Θ 1 p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈
      pushPair (Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB) : K.IsIsotopic K' := by
  refine ⟨Θ, hΘ, ?_, hd⟩
  have hΘ' : IsSupportedFamily (openBox K.toKirbyTangle.width K.toKirbyTangle.height) Θ := by
    rwa [K.width_eq, K.height_eq]
  obtain ⟨T, hT, hf⟩ := exists_framedCarries (T := K.toKirbyTangle.toFramedTangleB) hΘ'
  have hc : T.carrier = Θ 1 '' K.undotted := by
    rw [← image_fst_orientedCarrier, hT.orientedCarrier_eq, image_image, undotted,
      ← image_fst_orientedCarrier, image_image]
    rfl
  have hp := image_halfPlanes (hΘ.bijective 1).1 hT.orientedCarrier_eq.symm hf.symm
  rw [hp]
  refine halfPlanes_eq_of_carrier_eq (hT.width_eq.trans (K.width_eq.trans K'.width_eq.symm))
    (hT.height_eq.trans (K.height_eq.trans K'.height_eq.symm)) (hc.trans hu.symm) fun p h => ?_
  have h' : p ∈ K'.undotted := hu.symm.subset (hc.subset h)
  rw [hc] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨_, hp ▸ hb q hq, mem_halfPlanes_of_isBlackboard K'.toKirbyTangle.isBlackboard h'⟩

end CubeTangle

end Kirby

end
