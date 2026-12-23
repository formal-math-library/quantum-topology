/-
A cylinder as a gluing of two cylinders.
-/
import Canon.Lemmas.FurtherNotions.PointAction.CylinderSeam
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.MappingCylinder

/-!
# A cylinder as a gluing of two cylinders

The cylinder over an extended surface is a gluing of itself with a second copy of itself, in such a
way that one of the two copies fills a part of a collar and keeps the points of the surface, and the
other one does not move the points off this collar.

## Main results

* `FurtherNotions.PointAction.exists_isGluing_cylinders`.
-/

open scoped Manifold ContDiff Topology
open BordismB Set

noncomputable section

namespace FurtherNotions.PointAction

open QuantumAction (cylinder)

/-- The profile of the collars of a cylinder, continued to an increasing function on the line. -/
def lineProfile (u : ℝ) : ℝ := u / (1 + 2 * |u|)

/-- From `0` on this is the profile of the collars. -/
theorem lineProfile_of_nonneg {u : ℝ} (hu : 0 ≤ u) : lineProfile u = collarProfile u := by
  rw [lineProfile, collarProfile, abs_of_nonneg hu]

/-- The profile is continuous. -/
theorem continuous_lineProfile : Continuous lineProfile :=
  continuous_id.div (by fun_prop) fun u => by positivity

/-- The profile is strictly increasing. -/
theorem strictMono_lineProfile : StrictMono lineProfile := by
  intro u v h
  have hu : 0 < 1 + 2 * |u| := by positivity
  have hv : 0 < 1 + 2 * |v| := by positivity
  rw [lineProfile, lineProfile, div_lt_div_iff₀ hu hv]
  rcases le_total 0 u with h0 | h0 <;> rcases le_total 0 v with h1 | h1
  · rw [abs_of_nonneg h0, abs_of_nonneg h1]
    linarith
  · linarith
  · rw [abs_of_nonpos h0, abs_of_nonneg h1]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h0 (neg_nonpos.2 h1)]
  · rw [abs_of_nonpos h0, abs_of_nonpos h1]
    linarith

/-- Near the boundary a twist along a shrunk collar moves the points along the collar. -/
theorem collarTwist_shrunkCollar_of_lt {N W : Type*} {c : EuclideanHalfSpace 1 × N → W}
    (hc : Function.Injective c) {δ : ℝ} (hδ : 0 < δ) (Φ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ico 0 (δ / 4))
    (y : N) : Manifold.collarTwist (Manifold.shrunkCollar c δ) Φ (c (Manifold.halfLineMk x, y)) =
      c (Manifold.halfLineMap (SmoothReparam.shrink δ)
        (Manifold.halfLineMap Φ (Manifold.halfLineMk x)), y) := by
  have h : Manifold.shrunkCollar c δ (Manifold.halfLineMk x, y) = c (Manifold.halfLineMk x, y) :=
    Manifold.shrunkCollar_of_lt hδ ((Manifold.halfLineCoord_mk_of_nonneg hx.1).trans_lt hx.2)
  rw [← h, Manifold.collarTwist_apply (Manifold.injective_shrunkCollar hc hδ)]
  rfl

/-- A twist along a shrunk collar keeps the other coordinate of the collar. -/
theorem snd_collarTwist {N W : Type*} {c : EuclideanHalfSpace 1 × N → W}
    (hc : Function.Injective c) {δ : ℝ} (hδ : 0 < δ) (Φ : ℝ → ℝ) {f : W → N}
    (hf : ∀ q, f (c q) = q.2) (w : W) :
    f (Manifold.collarTwist (Manifold.shrunkCollar c δ) Φ w) = f w := by
  have h : ∀ q, f (Manifold.shrunkCollar c δ q) = q.2 := fun q =>
    hf (Manifold.halfLineMap (SmoothReparam.shrink δ) q.1, q.2)
  by_cases hw : w ∈ range (Manifold.shrunkCollar c δ)
  · obtain ⟨q, rfl⟩ := hw
    rw [Manifold.collarTwist_apply (Manifold.injective_shrunkCollar hc hδ), h, h]
  · rw [Manifold.collarTwist_of_notMem_range hw]

/-- A height between the lowest and the highest tenth of the cylinder is one of the thickened
surface between `-4` and `4`. -/
theorem exists_sigmoid_eq {u : ℝ} (h0 : 1 / 10 ≤ u) (h1 : u ≤ 9 / 10) :
    ∃ τ : ℝ, |τ| < 4 ∧ Real.sigmoid τ = u := by
  obtain ⟨τ, rfl⟩ := Real.range_sigmoid.ge (⟨by linarith, by linarith⟩ : u ∈ Ioo (0 : ℝ) 1)
  have h2 := lt_sigmoid.trans (Real.sigmoid_lt (by norm_num : (9 / 4 : ℝ) < 4))
  have h3 := Real.sigmoid_neg 4
  exact ⟨τ, abs_lt.2 ⟨Real.sigmoid_lt_iff.1 (by linarith), Real.sigmoid_lt_iff.1 (by linarith)⟩,
    rfl⟩

/-- The height in the cylinder of the copy of the cylinder in its incoming collar. -/
def lowHeight (β : ℝ → ℝ) (t : ℝ) : ℝ := lineProfile (SmoothReparam.shrink (1 / 2) (β t))

section Height

variable {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
include hβ

/-- The height is continuous in the time. -/
theorem continuous_lowHeight : Continuous (lowHeight β) :=
  continuous_lineProfile.comp ((SmoothReparam.contDiff_shrink _).continuous.comp
    hβ.contDiff.continuous)

/-- The height is strictly increasing in the time. -/
theorem strictMono_lowHeight : StrictMono (lowHeight β) :=
  strictMono_lineProfile.comp ((SmoothReparam.strictMono_shrink (by norm_num)).comp hβ.strictMono)

/-- At time zero the height is zero. -/
theorem lowHeight_zero : lowHeight β 0 = 0 := by
  rw [lowHeight, hβ.apply_zero, SmoothReparam.shrink_zero (by norm_num), lineProfile, zero_div]

omit hβ in
/-- The height stays below one quarter. -/
theorem lowHeight_lt (t : ℝ) : lowHeight β t < 1 / 4 := by
  refine (strictMono_lineProfile (SmoothReparam.shrink_lt (by norm_num) _)).trans_eq ?_
  rw [lineProfile, abs_of_nonneg (by norm_num)]
  norm_num

/-- At time one the height is above one tenth. -/
theorem lt_lowHeight_one : 1 / 10 < lowHeight β 1 := by
  rw [lowHeight, hβ.apply_one]
  have h : (1 / 4 : ℝ) ≤ SmoothReparam.shrink (1 / 2) 1 := by
    rw [SmoothReparam.shrink_of_ge (by norm_num) (by norm_num)]
    have := Real.exp_le_one_iff.2 (show (-1 : ℝ) ≤ 0 by norm_num)
    linarith
  refine lt_of_lt_of_le ?_ (strictMono_lineProfile.monotone h)
  rw [lineProfile, abs_of_nonneg (by norm_num)]
  norm_num

end Height

section Gluing

variable {m : ℕ} {M : ClosedOrientedManifold m}

/-- The height of a point of the incoming collar of a cylinder. -/
theorem fst_cylinderDiffeomorph_inCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    ((cylinderDiffeomorph M ((BordismB.cylinder M).inCollar p)).1 : ℝ) =
      collarProfile (Manifold.halfLineCoord p.1) := cylinderInCollar_fst p

/-- The height of a point of the outgoing collar of a cylinder. -/
theorem fst_cylinderDiffeomorph_outCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    ((cylinderDiffeomorph M ((BordismB.cylinder M).outCollar p)).1 : ℝ) =
      1 - collarProfile (Manifold.halfLineCoord p.1) := cylinderOutCollar_fst p

variable {j₁ j₂ : (BordismB.cylinder M).carrier → (BordismB.cylinder M).carrier}
  (hg : BordismB.IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M) j₁ j₂)
  {α : ℝ → ℝ} (hα : Continuous α)
include hg hα

/-- In a gluing of two cylinders to a cylinder, the second one lies above the first one. -/
theorem le_height_right (h0 : α 0 = 0)
    (h : ∀ w, ((cylinderDiffeomorph M (j₁ w)).1 : ℝ) = α (cylinderDiffeomorph M w).1 ∧
      (cylinderDiffeomorph M (j₁ w)).2 = (cylinderDiffeomorph M w).2)
    (w : (BordismB.cylinder M).carrier) : α 1 ≤ (cylinderDiffeomorph M (j₂ w)).1 := by
  by_contra hlt
  obtain ⟨t, ht, htv⟩ := intermediate_value_Icc zero_le_one hα.continuousOn
    ⟨h0.trans_le (cylinderDiffeomorph M (j₂ w)).1.2.1, (not_le.1 hlt).le⟩
  set z := (cylinderDiffeomorph M).symm (⟨t, ht⟩, (cylinderDiffeomorph M (j₂ w)).2)
  have hz : cylinderDiffeomorph M z = (⟨t, ht⟩, (cylinderDiffeomorph M (j₂ w)).2) :=
    (cylinderDiffeomorph M).apply_symm_apply _
  obtain ⟨y, hy, -⟩ := (hg.eq_iff z w).1 <| (cylinderDiffeomorph M).injective <|
    Prod.ext (Subtype.ext ((h z).1.trans ((congrArg (fun p => α p.1) hz).trans htv)))
      ((h z).2.trans (congrArg (fun p => p.2) hz))
  have h1 := fst_cylinderDiffeomorph_outCollar (M := M) (Manifold.halfLineMk 0, y)
  rw [← hy, hz, Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero, sub_zero] at h1
  exact hlt ((congrArg α (h1 : t = 1)).symm.trans htv).le

/-- In a gluing of two cylinders to a cylinder, the first one lies below the second one. -/
theorem height_left_le (h1 : α 1 = 1)
    (h : ∀ w, ((cylinderDiffeomorph M (j₂ w)).1 : ℝ) = α (cylinderDiffeomorph M w).1 ∧
      (cylinderDiffeomorph M (j₂ w)).2 = (cylinderDiffeomorph M w).2)
    (w : (BordismB.cylinder M).carrier) : (cylinderDiffeomorph M (j₁ w)).1 ≤ α 0 := by
  by_contra hlt
  obtain ⟨t, ht, htv⟩ := intermediate_value_Icc zero_le_one hα.continuousOn
    ⟨(not_le.1 hlt).le, (cylinderDiffeomorph M (j₁ w)).1.2.2.trans_eq h1.symm⟩
  set z := (cylinderDiffeomorph M).symm (⟨t, ht⟩, (cylinderDiffeomorph M (j₁ w)).2)
  have hz : cylinderDiffeomorph M z = (⟨t, ht⟩, (cylinderDiffeomorph M (j₁ w)).2) :=
    (cylinderDiffeomorph M).apply_symm_apply _
  obtain ⟨y, -, hy⟩ := (hg.eq_iff w z).1 <| (cylinderDiffeomorph M).injective <|
    Prod.ext (Subtype.ext ((h z).1.trans ((congrArg (fun p => α p.1) hz).trans htv)).symm)
      ((h z).2.trans (congrArg (fun p => p.2) hz)).symm
  have h0 := fst_cylinderDiffeomorph_inCollar (M := M) (Manifold.halfLineMk 0, y)
  rw [← hy, hz, Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero] at h0
  exact hlt (htv.symm.trans (congrArg α (h0 : t = 0))).le

end Gluing

/-- **Two cylinders make a cylinder.**  The cylinder over a surface is a gluing of two copies of
itself.  The first one can be put into the lowest quarter, keeping the points of the surface, and
then the second one does not move the points above; and the same with the ends exchanged. -/
theorem exists_isGluing_cylinders (S : ExtendedSurface) :
    ∃ (α β : ℝ → ℝ) (κ κ' ν ν' : (cylinder S).toBordismB.carrier →
        (cylinder S).toBordismB.carrier),
      Continuous α ∧ StrictMono α ∧ Continuous β ∧ StrictMono β ∧
      (cylinder S).IsGluing (cylinder S) (cylinder S) κ κ' ∧
      (cylinder S).IsGluing (cylinder S) (cylinder S) ν' ν ∧
      (∀ w, ((cylinderDiffeomorph S.surface (κ w)).1 : ℝ) = α (cylinderDiffeomorph S.surface w).1 ∧
        (cylinderDiffeomorph S.surface (κ w)).2 = (cylinderDiffeomorph S.surface w).2) ∧
      (∀ w, ((cylinderDiffeomorph S.surface (ν w)).1 : ℝ) = β (cylinderDiffeomorph S.surface w).1 ∧
        (cylinderDiffeomorph S.surface (ν w)).2 = (cylinderDiffeomorph S.surface w).2) ∧
      (∀ w, 1 / 10 ≤ ((cylinderDiffeomorph S.surface (κ' w)).1 : ℝ)) ∧
      (∀ w, 1 / 4 ≤ ((cylinderDiffeomorph S.surface w).1 : ℝ) → κ' w = w) ∧
      (∀ w, ((cylinderDiffeomorph S.surface (ν' w)).1 : ℝ) ≤ 9 / 10) ∧
      (∀ w, ((cylinderDiffeomorph S.surface w).1 : ℝ) ≤ 3 / 4 → ν' w = w) ∧
      (∀ w, (cylinderDiffeomorph S.surface (κ' w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
        (cylinderDiffeomorph S.surface (ν' w)).2 = (cylinderDiffeomorph S.surface w).2) ∧
      (∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ |φ 0| < 4 ∧ 0 < deriv φ 0 ∧
        ∀ᶠ x in 𝓝 0, ∀ y, bicollar _ _ κ κ' (x, y) = QuantumAction.squeeze S.surface (y, φ x)) ∧
      ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ |φ 0| < 4 ∧ 0 < deriv φ 0 ∧
        ∀ᶠ x in 𝓝 0, ∀ y, bicollar _ _ ν' ν (x, y) = QuantumAction.squeeze S.surface (y, φ x) := by
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id one_pos
  have hg := QuantumAction.isGluing_cylinder_collar (cylinder S) hε hβ Φ hmono hΦ0
    fun t ht => hΦR t (by linarith)
  obtain ⟨σ, β', hβ', hg'⟩ := QuantumAction.exists_isGluing_cylinder_outCollar (cylinder S) hε
  have hshrink : ∀ q : EuclideanHalfSpace 1, collarProfile (Manifold.halfLineCoord
      (Manifold.halfLineMap (SmoothReparam.shrink (1 / 2)) q)) < 1 / 4 := fun q => by
    have h1 := Manifold.halfLineCoord_halfLineMap_shrink_lt hε q
    have h0 := Manifold.halfLineCoord_nonneg
      (Manifold.halfLineMap (SmoothReparam.shrink (1 / 2)) q)
    rw [collarProfile, div_lt_iff₀ (by positivity)]
    linarith
  have hcoord : ∀ t : ℝ, 0 ≤ t → collarProfile (Manifold.halfLineCoord (Manifold.halfLineMap
      (SmoothReparam.shrink (1 / 2)) (Manifold.halfLineMk t))) =
        lineProfile (SmoothReparam.shrink (1 / 2) t) := fun t ht => by
    have h0 := SmoothReparam.shrink_nonneg hε ht
    rw [Manifold.halfLineMap, Manifold.halfLineCoord_mk_of_nonneg ht,
      Manifold.halfLineCoord_mk_of_nonneg h0, lineProfile_of_nonneg h0]
  set d := cylinderDiffeomorph S.surface
  have hκ : ∀ w, ((d (QuantumAction.collarChart (cylinder S).toBordismB (1 / 2) β w)).1 : ℝ) =
      lowHeight β (d w).1 := fun w =>
    (fst_cylinderDiffeomorph_inCollar _).trans (hcoord _ (hβ.nonneg (d w).1.2.1))
  have hν : ∀ w, ((d ((cylinder S).toBordismB.outCollar (Manifold.halfLineMap
      (SmoothReparam.shrink (1 / 2)) (Manifold.halfLineMk (1 - β' (d w).1)), (d w).2))).1 : ℝ) =
        1 - lineProfile (SmoothReparam.shrink (1 / 2) (1 - β' (d w).1)) := fun w =>
    (fst_cylinderDiffeomorph_outCollar _).trans (congrArg (1 - ·)
      (hcoord _ (sub_nonneg.2 (hβ'.le_one (d w).1.2.2))))
  have hβc : Continuous fun t => 1 - lineProfile (SmoothReparam.shrink (1 / 2) (1 - β' t)) :=
    continuous_const.sub (continuous_lineProfile.comp
      ((SmoothReparam.contDiff_shrink _).continuous.comp
        (continuous_const.sub hβ'.contDiff.continuous)))
  have hβ1 : 1 - lineProfile (SmoothReparam.shrink (1 / 2) (1 - β' 1)) = 1 := by
    rw [hβ'.apply_one, sub_self, SmoothReparam.shrink_zero hε, lineProfile, zero_div, sub_zero]
  refine ⟨lowHeight β, fun t => 1 - lineProfile (SmoothReparam.shrink (1 / 2) (1 - β' t)), _, _, _,
    _, continuous_lowHeight hβ, strictMono_lowHeight hβ, hβc, ?_, hg, hg', fun w => ⟨hκ w, rfl⟩,
    fun w => ⟨hν w, rfl⟩, fun w => ?_, fun w hw => Manifold.collarTwist_of_notMem_range ?_ _,
    fun w => ?_, fun w hw => Manifold.collarTwist_of_notMem_range ?_ _, fun w =>
      ⟨snd_collarTwist (BordismB.cylinder S.surface).injective_inCollar hε _
        (f := fun w => (d w).2) (fun _ => rfl) w,
        snd_collarTwist (BordismB.cylinder S.surface).injective_outCollar hε _
          (f := fun w => (d w).2) (fun _ => rfl) w⟩, ?_, ?_⟩
  · intro s t h
    exact sub_lt_sub_left (strictMono_lineProfile (SmoothReparam.strictMono_shrink hε
      (sub_lt_sub_left (hβ'.strictMono h) _))) _
  · exact (lt_lowHeight_one hβ).le.trans (le_height_right hg.1 (continuous_lowHeight hβ)
      (lowHeight_zero hβ) (fun w => ⟨hκ w, rfl⟩) w)
  · rintro ⟨q, rfl⟩
    exact hw.not_gt ((fst_cylinderDiffeomorph_inCollar _).trans_lt (hshrink q.1))
  · refine (height_left_le hg'.1 hβc hβ1 (fun w => ⟨hν w, rfl⟩) w).trans ?_
    have h1 := lt_lowHeight_one hβ
    rw [lowHeight, hβ.apply_one] at h1
    rw [hβ'.apply_zero, sub_zero]
    linarith
  · rintro ⟨q, rfl⟩
    have h1 := sub_lt_sub_left (hshrink q.1) 1
    exact hw.not_gt ((by norm_num : (3 / 4 : ℝ) = 1 - 1 / 4).trans_lt (h1.trans_eq
      (fst_cylinderDiffeomorph_outCollar (Manifold.halfLineMap (SmoothReparam.shrink (1 / 2)) q.1,
        q.2)).symm))
  · obtain ⟨τ, hτ, hτ'⟩ := exists_sigmoid_eq (lt_lowHeight_one hβ).le
      ((lowHeight_lt _).le.trans (by norm_num))
    have h1 : ∀ x ∈ Ico (0 : ℝ) (1 / 8), ∀ y,
        ((d (QuantumAction.collarChart (cylinder S).toBordismB (1 / 2) β
          ((cylinder S).toBordismB.outCollar (Manifold.halfLineMk x, y)))).1 : ℝ) =
            lowHeight β (1 - collarProfile x) := fun x hx y =>
      (hκ _).trans (congrArg (lowHeight β) ((fst_cylinderDiffeomorph_outCollar _).trans (by
        rw [Manifold.halfLineCoord_mk_of_nonneg hx.1])))
    obtain ⟨φ, hφ, rfl, hφ', hφB⟩ := exists_seamHeight hg.1 (τ := τ)
      (fun w => (hκ w).trans_le
        (((strictMono_lowHeight hβ).monotone (d w).1.2.2).trans_eq hτ'.symm))
      (fun y => (h1 0 (by norm_num) y).trans (by rw [collarProfile_zero, sub_zero, hτ']))
      (δ := 1 / 8) (by norm_num) (fun x hx y => ⟨h1 x hx y, rfl⟩)
      (f₂ := fun x => collarProfile (Manifold.halfLineCoord (Manifold.halfLineMap
        (SmoothReparam.shrink (1 / 2)) (Manifold.halfLineMap Φ (Manifold.halfLineMk x)))))
      (fun x hx y => by
        have h2 := congrArg d (collarTwist_shrunkCollar_of_lt
          (BordismB.cylinder S.surface).injective_inCollar hε Φ ⟨hx.1, by linarith [hx.2]⟩ y)
        exact ⟨(congrArg (fun q => (q.1 : ℝ)) h2).trans (fst_cylinderDiffeomorph_inCollar _),
          congrArg Prod.snd h2⟩)
    exact ⟨φ, hφ, hτ, hφ', hφB⟩
  · have h0 : 1 / 10 < lineProfile (SmoothReparam.shrink (1 / 2) 1) := by
      have h1 := lt_lowHeight_one hβ
      rwa [lowHeight, hβ.apply_one] at h1
    have h0' : lineProfile (SmoothReparam.shrink (1 / 2) 1) < 1 / 4 := by
      have h1 := lowHeight_lt (β := β) 1
      rwa [lowHeight, hβ.apply_one] at h1
    obtain ⟨τ, hτ, hτ'⟩ := exists_sigmoid_eq
      (u := 1 - lineProfile (SmoothReparam.shrink (1 / 2) (1 - β' 0)))
      (by rw [hβ'.apply_zero, sub_zero]; linarith) (by rw [hβ'.apply_zero, sub_zero]; linarith)
    have h1 : ∀ x ∈ Ico (0 : ℝ) (1 / 8), ∀ y, ((d ((cylinder S).toBordismB.outCollar
        (Manifold.halfLineMap (SmoothReparam.shrink (1 / 2)) (Manifold.halfLineMk (1 - β' (d
          ((cylinder S).toBordismB.inCollar (Manifold.halfLineMk x, y))).1)),
            (d ((cylinder S).toBordismB.inCollar (Manifold.halfLineMk x, y))).2))).1 : ℝ) =
          1 - lineProfile (SmoothReparam.shrink (1 / 2) (1 - β' (collarProfile x))) :=
      fun x hx y => (hν _).trans (congrArg
        (fun t => 1 - lineProfile (SmoothReparam.shrink (1 / 2) (1 - β' t)))
          ((fst_cylinderDiffeomorph_inCollar _).trans (by
            rw [Manifold.halfLineCoord_mk_of_nonneg hx.1])))
    obtain ⟨φ, hφ, rfl, hφ', hφB⟩ := exists_seamHeight hg'.1 (τ := τ)
      (fun w => (height_left_le hg'.1 hβc hβ1 (fun w => ⟨hν w, rfl⟩) w).trans_eq hτ'.symm)
      (fun y => (congrArg (fun w => ((d w).1 : ℝ)) ((hg'.1.eq_iff _ _).2 ⟨y, rfl, rfl⟩)).trans
        ((h1 0 (by norm_num) y).trans (by rw [collarProfile_zero, hτ'])))
      (δ := 1 / 8) (by norm_num)
      (f₁ := fun x => 1 - collarProfile (Manifold.halfLineCoord (Manifold.halfLineMap
        (SmoothReparam.shrink (1 / 2)) (Manifold.halfLineMap σ (Manifold.halfLineMk x)))))
      (fun x hx y => by
        have h2 := congrArg d (collarTwist_shrunkCollar_of_lt
          (BordismB.cylinder S.surface).injective_outCollar hε σ ⟨hx.1, by linarith [hx.2]⟩ y)
        exact ⟨(congrArg (fun q => (q.1 : ℝ)) h2).trans (fst_cylinderDiffeomorph_outCollar _),
          congrArg Prod.snd h2⟩)
      (fun x hx y => ⟨h1 x hx y, rfl⟩)
    exact ⟨φ, hφ, hτ, hφ', hφB⟩

end FurtherNotions.PointAction
