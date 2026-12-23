/-
A collar of a boundary circle and the capping disc make a disc around the centre.
-/
import Canon.Bridge.Proofs.QuantumRep.CappedBoundaryCurve
import Canon.Lemmas.FurtherNotions.MarkedPoints.PointClass
import Canon.Lemmas.FurtherNotions.Proofs.CappedBoundary.SkeinModule

/-!
# Discs around the centres of a capping

A collar of a boundary circle of a bordered surface, together with the disc that is glued to this
circle, is a disc of the capped surface around the centre of the glued disc.

## Main results

* `FurtherNotions.CappedBoundary.exists_disc_of_polar`: a disc given in polar coordinates.
* `FurtherNotions.CappedBoundary.exists_isPointDisc`: the disc of a collar.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open QuantumRep

noncomputable section

namespace FurtherNotions.CappedBoundary

/-- A map given in polar coordinates, constant at the radius zero and injective elsewhere, gives a
closed disc. -/
theorem exists_disc_of_polar {X : Type*} [TopologicalSpace X] {F : Circle × ℝ → X}
    (hF : ContinuousOn F (univ ×ˢ Icc 0 1)) {x₀ : X} (h0 : ∀ θ, F (θ, 0) = x₀)
    (hinj : InjOn F (univ ×ˢ Ioc 0 1)) (hne : ∀ θ, ∀ t ∈ Ioc (0 : ℝ) 1, F (θ, t) ≠ x₀) :
    ∃ D : ℂ → X, ContinuousOn D (closedBall 0 1) ∧ InjOn D (closedBall 0 1) ∧ D 0 = x₀ ∧
      D '' sphere 0 1 = F '' (univ ×ˢ {1}) ∧ D '' closedBall 0 1 = F '' (univ ×ˢ Icc 0 1) := by
  have hdir : ∀ z : ℂ, ∃ θ : Circle, z = ‖z‖ * θ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨1, by simp⟩
    · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      refine ⟨⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 ?_⟩, (mul_div_cancel₀ _ hn).symm⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
  choose dir hdir using hdir
  have hpol : ∀ (θ : Circle), ∀ t ∈ Icc (0 : ℝ) 1, F (dir (t * θ), ‖(t * θ : ℂ)‖) = F (θ, t) := by
    intro θ t ht
    have hn : ‖(t * θ : ℂ)‖ = t := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [hn]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, h0, h0]
    · have h1 := hdir (t * θ)
      rw [hn] at h1
      rw [← Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.ne') h1)]
  let D : ℂ → X := fun z => F (dir z, ‖z‖)
  have hD : ∀ z ∈ closedBall (0 : ℂ) 1, (dir z, ‖z‖) ∈ univ ×ˢ Icc (0 : ℝ) 1 := fun z hz =>
    ⟨trivial, norm_nonneg z, by simpa using hz⟩
  have hsurj : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ θ : Circle, ∃ t ∈ Icc (0 : ℝ) 1, z = t * θ :=
    fun z hz => ⟨dir z, ‖z‖, (hD z hz).2, hdir z⟩
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity, as polar coordinates are a quotient map
    let q : Circle × Icc (0 : ℝ) 1 → closedBall (0 : ℂ) 1 := fun p =>
      ⟨(p.2 : ℝ) * p.1, by simpa [abs_of_nonneg p.2.2.1, Circle.norm_coe] using p.2.2.2⟩
    have hq : Continuous q := Continuous.subtype_mk (by fun_prop) _
    have hqs : Surjective q := fun z => by
      obtain ⟨θ, t, ht, h⟩ := hsurj z z.2
      exact ⟨(θ, ⟨t, ht⟩), Subtype.ext h.symm⟩
    rw [continuousOn_iff_continuous_domRestrict,
      (hq.isClosedMap.isQuotientMap hq hqs).continuous_iff]
    refine (hF.comp_continuous (f := fun p : Circle × Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ)))
      (by fun_prop) fun p => ⟨trivial, p.2.2⟩).congr fun p => ?_
    exact (hpol p.1 p.2 p.2.2).symm
  · intro z hz w hw h
    rcases eq_or_ne z 0 with rfl | hz0
    · by_contra hw0
      refine hne (dir w) ‖w‖ ⟨norm_pos_iff.2 (Ne.symm hw0), (hD w hw).2.2⟩ ?_
      rw [← h0 (dir 0), ← show D w = F (dir w, ‖w‖) from rfl, ← h]
      simp [D]
    rcases eq_or_ne w 0 with rfl | hw0
    · refine absurd ?_ (hne (dir z) ‖z‖ ⟨norm_pos_iff.2 hz0, (hD z hz).2.2⟩)
      rw [← h0 (dir 0), ← show D z = F (dir z, ‖z‖) from rfl, h]
      simp [D]
    have h1 := hinj ⟨trivial, norm_pos_iff.2 hz0, (hD z hz).2.2⟩
      ⟨trivial, norm_pos_iff.2 hw0, (hD w hw).2.2⟩ h
    have h2 : dir z = dir w := congrArg Prod.fst h1
    have h3 : ‖z‖ = ‖w‖ := congrArg Prod.snd h1
    exact (hdir z).trans ((by rw [h2, h3] : (‖z‖ * dir z : ℂ) = ‖w‖ * dir w).trans (hdir w).symm)
  · show F (dir 0, ‖(0 : ℂ)‖) = x₀
    rw [norm_zero, h0]
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(dir z, ‖z‖), ⟨trivial, mem_sphere_zero_iff_norm.1 hz⟩, rfl⟩
    · rintro ⟨⟨θ, t⟩, ⟨-, rfl : t = 1⟩, rfl⟩
      exact ⟨((1 : ℝ) : ℂ) * θ, by simp [Circle.norm_coe], hpol θ 1 (by simp)⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(dir z, ‖z‖), hD z hz, rfl⟩
    · rintro ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨(t : ℂ) * θ, ?_, hpol θ t ht⟩
      simpa [abs_of_nonneg ht.1, Circle.norm_coe] using ht.2

variable {S X : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X] {n : ℕ}
  (κ : Capping S X n) [CompactSpace S]

/-- **The disc of a collar.**  A closed collar of the boundary circle of the disc `i`, without
marked points, and this disc make a closed disc of the capped surface around the centre of the disc
`i`, which contains no other marked point. -/
theorem exists_isPointDisc {C : Set S} {e : Circle × ℝ → S} (he : ContinuousOn e (univ ×ˢ Icc 0 1))
    (hinj : InjOn e (univ ×ˢ Icc 0 1)) (heC : Disjoint (e '' (univ ×ˢ Icc 0 1)) (closure C))
    {i : Fin n} (hi : κ.map '' (e '' (univ ×ˢ {0})) = κ.disc i '' sphere 0 1) :
    ∃ D : ℂ → X, MarkedPoints.IsPointDisc (cappedPoints κ C) (κ.disc i 0) D ∧
      D '' sphere 0 1 = κ.map '' (e '' (univ ×ˢ {1})) := by
  have hsrc : ∀ (θ : Circle) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (θ, t) ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    fun θ t ht => ⟨trivial, ht⟩
  -- the boundary circle read in the disc
  have hmem : ∀ θ : Circle, ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧
      κ.disc i w = κ.map (e (θ, 0)) := fun θ => by
    obtain ⟨w, hw, hwe⟩ := hi.subset ⟨e (θ, 0), ⟨(θ, 0), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
    exact ⟨w, mem_sphere_zero_iff_norm.1 hw, hwe⟩
  choose α hα1 hα using hmem
  have he0 : Continuous fun θ : Circle => e (θ, (0 : ℝ)) :=
    he.comp_continuous (continuous_id.prodMk continuous_const) fun θ => hsrc θ 0 (by simp)
  have hαc : Continuous α := by
    have hemb : IsClosedEmbedding fun w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => κ.disc i w :=
      ((κ.contMDiff_disc i).continuous.comp continuous_subtype_val).isClosedEmbedding
        fun _ _ h => Subtype.ext (κ.injective_disc i h)
    have h1 : Continuous fun θ : Circle =>
        (⟨α θ, mem_sphere_zero_iff_norm.2 (hα1 θ)⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [hemb.isInducing.continuous_iff]
      simp only [comp_def, hα]
      exact κ.contMDiff_map.continuous.comp he0
    exact continuous_subtype_val.comp h1
  have hαi : Injective α := fun θ θ' h => by
    have h1 : κ.map (e (θ, 0)) = κ.map (e (θ', 0)) := by rw [← hα, h, hα]
    exact congrArg Prod.fst (hinj (hsrc θ 0 (by simp)) (hsrc θ' 0 (by simp)) (κ.injective_map h1))
  -- the disc in polar coordinates
  let F : Circle × ℝ → X := fun p =>
    if p.2 ≤ 1 / 2 then κ.disc i ((2 * p.2) • α p.1) else κ.map (e (p.1, 2 * p.2 - 1))
  have hin : ∀ θ, ∀ t ≤ (1 / 2 : ℝ), F (θ, t) = κ.disc i ((2 * t) • α θ) := fun θ t ht => if_pos ht
  have hout : ∀ θ (t : ℝ), 1 / 2 ≤ t → F (θ, t) = κ.map (e (θ, 2 * t - 1)) := by
    intro θ t ht
    rcases ht.eq_or_lt with h | h
    · rw [hin θ t h.ge, ← h]
      norm_num [hα]
    · exact if_neg (not_le.2 h)
  have hF : ContinuousOn F (univ ×ˢ Icc 0 1) := by
    have hcov : (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 =
        univ ×ˢ Icc 0 (1 / 2) ∪ univ ×ˢ Icc (1 / 2) 1 := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod isClosed_Icc)
      (isClosed_univ.prod isClosed_Icc)
    · exact ((κ.contMDiff_disc i).continuous.comp ((continuous_const.mul continuous_snd).smul
        (hαc.comp continuous_fst))).continuousOn.congr fun p hp => hin p.1 p.2 hp.2.2
    · refine (κ.contMDiff_map.continuous.comp_continuousOn (he.comp
        (f := fun p : Circle × ℝ => (p.1, 2 * p.2 - 1)) (by fun_prop) fun p hp => ?_)).congr
        fun p hp => hout p.1 p.2 hp.2.1
      exact hsrc _ _ ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hcen : ∀ (x : S) (j : Fin n), κ.map x ≠ κ.disc j 0 := fun x j h =>
    map_notMem_centres κ x ⟨j, h.symm⟩
  have hα0 : ∀ θ, α θ ≠ 0 := fun θ h => by simpa [h] using hα1 θ
  have hFi : InjOn F (univ ×ˢ Ioc 0 1) := by
    have key : ∀ θ θ' (t t' : ℝ), 0 < t → t < 1 / 2 → 1 / 2 ≤ t' → F (θ, t) ≠ F (θ', t') := by
      intro θ θ' t t' h0 ht ht' h
      rw [hin θ t ht.le, hout θ' t' ht'] at h
      have := κ.one_le_norm_of_eq h.symm
      rw [norm_smul, hα1, mul_one, Real.norm_of_nonneg (by linarith)] at this
      linarith
    rintro ⟨θ, t⟩ ⟨-, ht0, ht1⟩ ⟨θ', t'⟩ ⟨-, ht0', ht1'⟩ h
    rcases lt_or_ge t (1 / 2) with ht | ht <;> rcases lt_or_ge t' (1 / 2) with ht' | ht'
    · rw [hin θ t ht.le, hin θ' t' ht'.le] at h
      have h1 := κ.injective_disc i h
      have h2 := congrArg norm h1
      have h0 : (0 : ℝ) < t := ht0
      have h0' : (0 : ℝ) < t' := ht0'
      rw [norm_smul, norm_smul, hα1, hα1, mul_one, mul_one, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by linarith)] at h2
      obtain rfl : t = t' := by linarith
      exact Prod.ext (hαi (smul_right_injective _ (by linarith : 2 * t ≠ 0) h1)) rfl
    · exact absurd h (key θ θ' t t' ht0 ht ht')
    · exact absurd h.symm (key θ' θ t' t ht0' ht' ht)
    · rw [hout θ t ht, hout θ' t' ht'] at h
      have h1 := hinj (hsrc _ _ ⟨by linarith, by linarith [show t ≤ 1 from ht1]⟩)
        (hsrc _ _ ⟨by linarith, by linarith [show t' ≤ 1 from ht1']⟩) (κ.injective_map h)
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
      exact Prod.ext h2 (by linarith [show 2 * t - 1 = 2 * t' - 1 from h3])
  have hFne : ∀ θ, ∀ t ∈ Ioc (0 : ℝ) 1, F (θ, t) ≠ κ.disc i 0 := by
    intro θ t ht
    rcases lt_or_ge t (1 / 2) with h | h
    · rw [hin θ t h.le]
      intro h1
      exact smul_ne_zero (by linarith [ht.1] : 2 * t ≠ 0) (hα0 θ) (κ.injective_disc i h1)
    · rw [hout θ t h]
      exact hcen _ i
  obtain ⟨D, hDc, hDi, hD0, hDs, hDb⟩ := exists_disc_of_polar hF (x₀ := κ.disc i 0)
    (fun θ => by rw [hin θ 0 (by norm_num), mul_zero, zero_smul]) hFi hFne
  refine ⟨D, ⟨hDc, hDi, hD0, ?_⟩, ?_⟩
  · rw [closure_cappedPoints, hDb]
    refine subset_antisymm ?_
      (singleton_subset_iff.2 ⟨⟨(1, 0), hsrc 1 0 (by simp), ?_⟩, Or.inl ⟨i, rfl⟩⟩)
    · rintro _ ⟨⟨⟨θ, t⟩, ⟨-, ht0, ht1⟩, rfl⟩, ⟨j, hj⟩ | ⟨x, hx, hj⟩⟩
      · rcases le_total t (1 / 2) with ht | ht
        · rw [hin θ t ht] at hj ⊢
          obtain ⟨rfl, h⟩ := κ.eq_of_disc_eq hj
          rw [← h]
          rfl
        · rw [hout θ t ht] at hj
          exact absurd hj.symm (hcen _ j)
      · have ht : 1 / 2 ≤ t := by
          by_contra! h
          have h1 := κ.one_le_norm_of_eq (hj.trans (hin θ t h.le))
          rw [norm_smul, hα1, mul_one, Real.norm_of_nonneg (mul_nonneg two_pos.le ht0)] at h1
          linarith
        rw [hout θ t ht] at hj
        exact (disjoint_left.1 heC ⟨_, hsrc _ _ ⟨by linarith, by linarith [show t ≤ 1 from ht1]⟩,
          (κ.injective_map hj).symm⟩ hx).elim
    · rw [hin 1 0 (by norm_num), mul_zero, zero_smul]
  · rw [hDs, ← image_comp]
    refine image_congr fun p hp => ?_
    obtain ⟨-, hp⟩ := hp
    rw [show p = (p.1, (1 : ℝ)) from Prod.ext rfl hp, hout p.1 1 (by norm_num)]
    norm_num

end FurtherNotions.CappedBoundary
