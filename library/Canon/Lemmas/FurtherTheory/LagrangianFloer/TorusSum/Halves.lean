/-
The fundamental group of a compression body without a line.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.SurfaceGroup

/-!
# The compression bodies

A homomorphism from the fundamental group of a compression body without the line over `w` can take any
values on the group of the handlebody without `z` and at the two loops along the factors of the torus.
-/

open Set Topology FundamentalGroup

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

variable {Y : Type*} {b : ℂ × ℝ → Y} {U : Set Y} {J : Set ℝ}

/-- The points of a half-space other than `0` form a simply connected set. -/
theorem isSimplyConnected_halfSpace {ε : ℝ} (hε : ε ≠ 0) :
    IsSimplyConnected {x : ℂ × ℝ | x ≠ 0 ∧ 0 ≤ ε * x.2} := by
  have h : StarConvex ℝ ((0, ε) : ℂ × ℝ) {x : ℂ × ℝ | x ≠ 0 ∧ 0 ≤ ε * x.2} := by
    rintro x ⟨hx, hx'⟩ s t hs ht hst
    have h2 : (s • ((0, ε) : ℂ × ℝ) + t • x).2 = s * ε + t * x.2 := rfl
    have hε2 := mul_self_pos.2 hε
    refine ⟨fun h0 => ?_, ?_⟩
    · rcases hs.eq_or_lt with rfl | hs
      · obtain rfl : t = 1 := by linarith
        simp only [zero_smul, one_smul, zero_add] at h0
        exact hx h0
      · have h3 : s * ε + t * x.2 = 0 := h2.symm.trans (congrArg Prod.snd h0)
        have h4 : s * (ε * ε) + t * (ε * x.2) = 0 := by linear_combination ε * h3
        linarith [mul_pos hs hε2, mul_nonneg ht hx']
    · rw [h2]
      nlinarith [mul_nonneg hs hε2.le, mul_nonneg ht hx']
  exact isSimplyConnected_of_starConvex h ⟨fun h => hε (congrArg Prod.snd h), (mul_self_pos.2 hε).le⟩

/-- One of the two halves of the interval. -/
def IsHalf (ε : ℝ) (J : Set ℝ) : Prop := ε ≠ 0 ∧ ∀ t, t ∈ J ↔ 0 ≤ ε * (t - 1 / 2)

theorem isHalf_Iic : IsHalf (-1) (Iic (1 / 2)) :=
  ⟨by norm_num, fun t => by rw [mem_Iic]; constructor <;> intro h <;> linarith⟩

theorem isHalf_Ici : IsHalf 1 (Ici (1 / 2)) :=
  ⟨by norm_num, fun t => by rw [mem_Ici]; constructor <;> intro h <;> linarith⟩

theorem IsHalf.half_mem {ε : ℝ} (h : IsHalf ε J) : 1 / 2 ∈ J := (h.2 _).2 (by simp)

/-- The half of the interval in the coordinates of the ball. -/
theorem IsHalf.torusBall_mem_iff {ε : ℝ} (h : IsHalf ε J) (x : ℂ × ℝ) :
    ((torusBall x).2 : ℝ) ∈ J ↔ 0 ≤ ε * x.2 := by
  have hpi := Real.pi_pos
  rw [h.2, coe_torusBall_snd, add_sub_cancel_left]
  have h1 := Real.arctan_strictMono.le_iff_le (a := 0) (b := x.2)
  have h2 := Real.arctan_strictMono.le_iff_le (a := x.2) (b := 0)
  rw [Real.arctan_zero] at h1 h2
  rcases h.1.lt_or_gt with hε | hε
  · have hneg : ∀ y, 0 ≤ ε * y ↔ y ≤ 0 := fun y =>
      ⟨fun hy => not_lt.1 fun hy' => (mul_neg_of_neg_of_pos hε hy').not_ge hy,
        fun hy => mul_nonneg_of_nonpos_of_nonpos hε.le hy⟩
    rw [hneg, hneg, ← h2, div_le_iff₀ (by positivity), zero_mul]
  · rw [mul_nonneg_iff_of_pos_left hε, mul_nonneg_iff_of_pos_left hε, ← h1, le_div_iff₀ (by positivity),
      zero_mul]

theorem isPathConnected_torusPart {ε : ℝ} (h : IsHalf ε J) : IsPathConnected (torusPart J) := by
  have hc : IsPathConnected ({-1}ᶜ : Set (Circle × Circle)) :=
    isPathConnected_compl rfl (by rintro _ rfl; rfl) isSimplyConnected_square_diff_singleton
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : unitInterval, 0 < ε * ((t₁ : ℝ) - 1 / 2) := by
    rcases h.1.lt_or_gt with hε | hε
    · exact ⟨0, mul_pos_of_neg_of_neg hε (by norm_num)⟩
    · exact ⟨1, mul_pos hε (by norm_num)⟩
  have hhalf : ((torusBall 0).2 : ℝ) = 1 / 2 := by rw [coe_torusBall_snd]; simp
  have hlevel : ∀ p : Circle × Circle, p ≠ -1 → (p, t₁) ∈ torusPart J := fun p hp => by
    refine ⟨fun h0 => ht₁.ne' ?_, hp, (h.2 _).2 ht₁.le⟩
    obtain rfl : t₁ = (torusBall 0).2 := (Prod.ext_iff.1 h0).2
    rw [hhalf, sub_self, mul_zero]
  have hdown : ∀ q ∈ torusPart J, JoinedIn (torusPart J) q (q.1, t₁) := fun q hq =>
    ⟨(Path.refl q.1).prod (unitInterval.straightPath q.2 t₁), fun s => by
      have hs0 := s.2.1
      have hs1 := s.2.2
      have hq2 := (h.2 _).1 hq.2.2
      have hv : ((unitInterval.straightPath q.2 t₁ s : unitInterval) : ℝ) = (1 - s) * q.2 + s * t₁ := by
        rw [unitInterval.straightPath_apply, Set.Icc.coe_convexComb]
      have h1 : ε * (((1 - s) * q.2 + s * t₁ : ℝ) - 1 / 2) =
          (1 - s) * (ε * (q.2 - 1 / 2)) + s * (ε * (t₁ - 1 / 2)) := by ring
      refine ⟨fun h0 => ?_, hq.2.1, (h.2 _).2 ?_⟩
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h0
        have e3 : ((1 - s) * q.2 + s * t₁ : ℝ) = 1 / 2 := by
          rw [← hv, ← hhalf]
          exact congrArg Subtype.val e2
        rw [e3, sub_self, mul_zero] at h1
        have hs : (s : ℝ) = 0 := by
          by_contra hs
          have := mul_pos (hs0.lt_of_ne' hs) ht₁
          linarith [mul_nonneg (sub_nonneg.2 hs1) hq2]
        rw [hs] at e3
        exact hq.1 (Prod.ext e1 (Subtype.ext (by rw [hhalf]; linarith)))
      · show 0 ≤ ε * (((unitInterval.straightPath q.2 t₁ s : unitInterval) : ℝ) - 1 / 2)
        rw [hv, h1]
        exact add_nonneg (mul_nonneg (by linarith) hq2) (mul_nonneg hs0 ht₁.le)⟩
  have h1 : (corner, corner) ≠ -1 := fun h => corner_ne.2 (congrArg Prod.fst h)
  refine ⟨((corner, corner), t₁), hlevel _ h1, fun {q} hq => .trans ?_ (hdown q hq).symm⟩
  obtain ⟨γ, hγ⟩ := hc.joinedIn _ h1 q.1 hq.2.1
  exact ⟨γ.prod (Path.refl t₁), fun s => hlevel _ (hγ s)⟩

variable [TopologicalSpace Y] [T1Space Y]

/-- **The fundamental group of a compression body without the line over `w`.**  There is a
homomorphism from it with any restriction to the group of the handlebody without `z`, and any values at
the two loops along the factors of the torus. -/
theorem exists_monoidHom_half (hb : IsOpenEmbedding b) (h : Fits b U J) {ε : ℝ} (hJ : IsHalf ε J)
    [PathConnectedSpace ↥(U \ {b 0})] {H : Type*} [Group H]
    (f : FundamentalGroup _ (nearBall hb h hJ.half_mem) →* H) (x y : H) :
    ∃ k : FundamentalGroup _ (inclusion b U J (nearBall hb h hJ.half_mem)) →* H,
      k.comp (FundamentalGroup.map (inclusion b U J) (nearBall hb h hJ.half_mem)) = f ∧
        k (gridClass hb h hJ.half_mem (fromPath (.mk rowLoop))) = x ∧
        k (gridClass hb h hJ.half_mem (fromPath (.mk columnLoop))) = y := by
  have hr : ∀ x, (x, corner) ∈ ({-1}ᶜ : Set (Circle × Circle)) := fun x h =>
    corner_ne.2 (congrArg Prod.snd h)
  have hc : ∀ y, (corner, y) ∈ ({-1}ᶜ : Set (Circle × Circle)) := fun y h =>
    corner_ne.2 (congrArg Prod.fst h)
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_mulEquiv_compl (Z := {-1}) rfl (by rintro _ rfl; rfl)
    isSimplyConnected_square_diff_singleton hr hc
  have : PathConnectedSpace (torusPart J) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_torusPart hJ)
  have hK : IsSimplyConnected {x : ℂ × ℝ | ∃ p, (ContinuousMap.id (torusPart J) p).1 = torusBall x} := by
    have : {x : ℂ × ℝ | ∃ p, (ContinuousMap.id (torusPart J) p).1 = torusBall x} =
        {x | x ≠ 0 ∧ 0 ≤ ε * x.2} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, ← hJ.torusBall_mem_iff]
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨fun h0 => p.2.1 (hp.trans (congrArg torusBall h0)), hp ▸ p.2.2.2⟩
      · rintro ⟨h0, hx⟩
        exact ⟨⟨torusBall x, isOpenEmbedding_torusBall.injective.ne h0, torusBall_ne x, hx⟩, rfl⟩
    rw [this]
    exact isSimplyConnected_halfSpace hJ.1
  let proj : C(torusPart J, ↥({-1}ᶜ : Set (Circle × Circle))) :=
    ⟨fun q => ⟨q.1.1, q.2.2.1⟩, by fun_prop⟩
  let c := level hJ.half_mem gridBase
  have hac : (torusInclusion b U J).comp (ContinuousMap.id _) c =
      inclusion b U J (nearBall hb h hJ.half_mem) := gridInclusion_gridBase hb h hJ.half_mem
  obtain ⟨k, ⟨hk1, hk2⟩, -⟩ := existsUnique_monoidHom_part hb h .id
    (fun q hq => absurd ⟨q, rfl⟩ hq) hK hac f
    (((FreeGroup.lift ![x, y]).comp ψ.toMonoidHom).comp (FundamentalGroup.map proj c))
  have key : ∀ (l : Path gridBase gridBase) (l' : Path _ _) (z : H), (∀ t, (l' t).1 = (l t).1) →
      FreeGroup.lift ![x, y] (ψ (fromPath (.mk l'))) = z →
      k (gridClass hb h hJ.half_mem (fromPath (.mk l))) = z := by
    intro l l' z hl hz
    have e1 : mapOfEq ((torusInclusion b U J).comp (.id _)) hac
        (fromPath (.mk (l.map (level hJ.half_mem).continuous))) =
        gridClass hb h hJ.half_mem (fromPath (.mk l)) := by
      refine (mapOfEq_fromPath _ hac _).trans (.trans ?_
        (mapOfEq_fromPath _ (gridInclusion_gridBase hb h hJ.half_mem) _).symm)
      exact congrArg (fun p => fromPath (.mk p)) (Path.ext (funext fun t => rfl))
    have e2 : FundamentalGroup.map proj c (fromPath (.mk (l.map (level hJ.half_mem).continuous))) =
        fromPath (.mk l') :=
      congrArg (fun p => fromPath (.mk p)) (Path.ext (funext fun t => Subtype.ext (hl t).symm))
    rw [← e1, ← hz, ← e2]
    exact DFunLike.congr_fun hk2 _
  exact ⟨k, hk1, key _ (rowLoopIn hr) x (fun t => rfl) (by rw [hψ1]; simp),
    key _ (columnLoopIn hc) y (fun t => rfl) (by rw [hψ2]; simp)⟩

end FurtherTheory.LagrangianFloer.TorusSum

end
