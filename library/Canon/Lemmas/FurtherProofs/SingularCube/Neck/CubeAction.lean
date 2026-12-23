/-
The outside of a neck round three changes in one ball of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Complex
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.WithSteps
import Canon.Lemmas.FurtherProofs.SingularCube.Outer
import Canon.Lemmas.FurtherProofs.SingularCube.SliceCylinders
import Canon.Lemmas.FurtherProofs.SkeinTriangle.WallAction

/-!
# The outside of a neck in a cube

A neck in the cylinder over one slice of a cube goes round three changes in one ball. Off the other
balls this cylinder is also part of the cylinders over the other slices. So between any two links
before and after the three changes the outside of the neck acts with the same coefficients.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.hasNeckAction`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism SkeinTriangle

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N : ℕ} {X : SaddleCube N} (R : X.Realization 5) {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯}
  (hs : X.AreSteps s) {v : Fin N → Fin 6} {k : Fin N} {i : Fin 5} {y : S3}

/-- Off the other balls a link lies before the changes in a ball which its picture has not seen. -/
theorem graph_add_nine_le (hy : ∀ l ≠ k, y ∉ X.ball l '' ball 0 (3 / 2)) (hi : 1 ≤ (i : ℕ))
    (hv : i.succ ≤ v k) : (R.withSteps hs).graph v y + 9 ≤ eventTime k i := by
  have h1 := hs.mem_Icc k y
  rw [R.withSteps_graph_eq hs v hy]
  linarith [mul_nonneg h1.1 (sub_nonneg.2 (innerLevel_add_nine_le hv)),
    mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 (outerLevel_add_nine_le hi hv))]

/-- Off the other balls a link of the tower lies after the changes which its picture has seen. -/
theorem eventTime_add_ten_le_graph (hy : ∀ l ≠ k, y ∉ X.ball l '' ball 0 (3 / 2))
    (hvt : v ∈ tower 5 k) (hv : v k ≤ i.castSucc) :
    eventTime k i + 10 ≤ (R.withSteps hs).graph v y := by
  have h1 := hs.mem_Icc k y
  obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 hvt).2
  rw [R.withSteps_graph_eq hs v hy]
  linarith [mul_nonneg h1.1 (sub_nonneg.2 (eventTime_add_ten_le hv)), mul_nonneg
    (sub_nonneg.2 h1.2) (sub_nonneg.2 (eventTime_add_le h2 (fun l hl => (h3 l hl).le) hv))]

variable
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]

/-- **The outside of a neck round three changes** in one ball of a cube acts with the coefficients
of the neck, between any two links before and after these changes. -/
theorem SaddleCube.Realization.hasNeckAction
    -- the neck over the slice `p₀`
    {k : Fin N} {b : ℕ} {p₀ : Fin N → ZMod 3} (hp₀ : p₀ k = b) {J : FloerSlice}
    {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × (R.slice p₀).Space)}
    {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × (R.slice p₀).Space → ℝ} {β δ : ℝ}
    (h : IsInnerNeck (R.slice p₀) J c n f β δ) {K₀ : Set (R.slice p₀).Space} (hK₀ : IsCompact K₀)
    (hfK : ∀ t, ∀ z ∉ K₀, 1 ≤ f (t, z)) {O : Set S3} (hO : IsOpen O)
    (hOK : ∀ z ∈ K₀, R.homeo p₀ z ∈ O)
    (hd : ∀ l ≠ k, Disjoint O (X.ball l '' closedBall 0 (3 / 2)))
    {u : J.Generator → ℤ} {q : J.Generator → J.Generator → J.Generator → ℤ}
    (hup : ∀ {N' : FloerSlice} {κ : OpenPartialHomeomorph (R.slice p₀).Space N'.Space}
      {W : (R.slice p₀).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}, IsCopy (R.slice p₀) N' κ W K₀ →
        ∀ {B : Bordism (Sum.elim (fun _ : Unit => N') fun _ : Unit => J)
          (Sum.elim (fun _ : Unit => N') noSlice)} {r r' b},
          B.IsOuter (c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ))
            (fun p => (n p).trans (W (c p).2)) (copyLevel κ f) β →
          B.IsCount r r' b → IsNeckAction u q N'.boundary (neckMap b))
    -- it goes round the three changes
    {t₀ : ℝ} {i i' : Fin 5} (hi : (i : ℕ) = b) (hi' : (i' : ℕ) = b + 2)
    (hβ : eventTime k i' - 8 ≤ t₀ - β) (hβ' : t₀ + β ≤ eventTime k i + 9)
    (hfB : ∀ t, ∀ y ∈ X.ball k '' closedBall 0 1,
      t + t₀ ∈ Icc (eventTime k i') (eventTime k i + 1) → f (t, (R.homeo p₀).symm y) ≤ -1)
    -- a bundle for which it is a wall
    {r : ℝ} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4} {F : QuaternionBundle T}
    {V : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hT : T.IsPositive (R.frame.remodel c₀) (.refl _)) (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hF : (R.bundle.remodel c₀).IsCovered F.toMetricBundle (.refl _) V)
    (hVc : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun p => V ((c p).1 + t₀, R.homeo p₀ (c p).2)) (fun p => (n p).symm) {p | |p.1| < 1 / 8})
    {w : Wall F J.datum r}
    (hw : ∀ x, w.place (x.1 + t₀, R.homeo p₀ x.2) = 16 * (r + 4) * min (f x) 1)
    (hwc : ∀ x ∈ w.map.source, w.map x = ((c (1 / (16 * (r + 4)) * x.1, x.2)).1 + t₀,
      R.homeo p₀ (c (1 / (16 * (r + 4)) * x.1, x.2)).2))
    -- the links
    {v v' : Fin N → Fin 6} (hv : (v k : ℕ) = b + 3) (hv' : (v' k : ℕ) = b)
    (hvv' : ∀ l ≠ k, v l = v' l) (hvt : v' ∈ tower 5 k) {p : Fin N → ZMod 3} (hvp : pictures v = p)
    {K K' : Wall F (R.slice p).datum r}
    (hK : ∀ x : ℝ × S3, K.place x = 4 * (r + 4) * (x.1 - (R.withSteps hs).graph v x.2))
    (hKm : ∀ x : ℝ × (R.slice p).Space, K.map x =
      ((R.withSteps hs).graph v (R.homeo _ x.2) + 1 / (4 * (r + 4)) * x.1, R.homeo _ x.2))
    (hK' : ∀ x : ℝ × S3, K'.place x = 4 * (r + 4) * (x.1 - (R.withSteps hs).graph v' x.2))
    (hKm' : ∀ x : ℝ × (R.slice p).Space, K'.map x =
      ((R.withSteps hs).graph v' (R.homeo _ x.2) + 1 / (4 * (r + 4)) * x.1, R.homeo _ x.2))
    (hVK : ∀ x, x ∈ K.core ∨ x ∈ K'.core → V x = .refl ℝ ℍ[ℝ]) (hr : 0 ≤ r)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))) :
    HasNeckAction hM w K K' u q := by
  have hvp' : pictures v' = p := by
    rw [← hvp]
    refine funext fun l => ?_
    rcases eq_or_ne l k with rfl | hl
    · show ((v' l : ℕ) : ZMod 3) = ((v l : ℕ) : ZMod 3)
      rw [hv, hv', Nat.cast_add, ZMod.natCast_self, add_zero]
    · exact congrArg (fun a : Fin 6 => ((a : ℕ) : ZMod 3)) (hvv' l hl).symm
  have hpk : p₀ k = p k := by
    rw [hp₀, ← hvp']
    exact congrArg Nat.cast hv'.symm
  have hcopy := R.isCopy (by norm_num) hpk hO (fun l hl => (hd l hl).mono_right
    (image_mono (closedBall_subset_closedBall (by norm_num)))) hOK
  set κ : OpenPartialHomeomorph (R.slice p₀).Space (R.slice p).Space :=
    ((R.homeo p₀).trans (R.homeo p).symm).toOpenPartialHomeomorph.restrOpen _
      (hO.preimage (R.homeo p₀).continuous)
  have hκ (z : (R.slice p₀).Space) : R.homeo p (κ z) = R.homeo p₀ z :=
    (R.homeo p).apply_symm_apply _
  have hκ' (z : (R.slice p).Space) : κ ((R.homeo p₀).symm (R.homeo p z)) = z :=
    (R.homeo p).injective ((hκ _).trans ((R.homeo p₀).apply_symm_apply _))
  obtain ⟨φ, hφ, hφv, hφc⟩ := R.exists_agreesAlong_cylinder c₀ p t₀
  set g := (R.withSteps hs).graph v
  set g' := (R.withSteps hs).graph v'
  -- inside the neck
  have h1 (x : ℝ × (R.slice p).Space) (hx : copyLevel κ f x < 1) :
      x.1 + t₀ ∈ Icc (g (R.homeo p x.2) + 1) (g' (R.homeo p x.2) - 1) := by
    obtain ⟨z, hz, h1, h2⟩ := exists_of_copyLevel_lt hx
    have h3 := abs_lt.1 (h.abs_fst_lt (x.1, z) (h2 ▸ hx))
    have h4 : ∀ l ≠ k, R.homeo p x.2 ∉ X.ball l '' Metric.ball 0 (3 / 2) := fun l hl hy => by
      rw [← h1, hκ] at hy
      exact disjoint_left.1 (hd l hl) hz.2 (image_mono ball_subset_closedBall hy)
    have h5 := graph_add_nine_le R hs (v := v) (i := i') h4 (by omega)
      (Fin.le_def.2 (by simp; omega))
    have h6 := eventTime_add_ten_le_graph R hs (i := i) h4 hvt (Fin.le_def.2 (by simp; omega))
    constructor <;> linarith [h3.1, h3.2]
  -- off the three changes the orbifold is the cylinder
  have h2 (x : ℝ × (R.slice p).Space) (hx : -1 < copyLevel κ f x)
      (hx' : x.1 + t₀ ∈ Ioo (g (R.homeo p x.2) - 1 / 4) (g' (R.homeo p x.2) + 1 / 4)) :
      x ∈ φ.source := by
    set y := R.homeo p x.2
    rcases lt_or_ge (x.1 + t₀) (g y) with h3 | h3
    · exact hφv v hvp x ((R.withSteps hs).mem_stillRegion v (x.1 + t₀, y)
        (abs_le.2 ⟨by linarith [hx'.1], by linarith⟩))
    rcases lt_or_ge (g' y) (x.1 + t₀) with h4 | h4
    · exact hφv v' hvp' x ((R.withSteps hs).mem_stillRegion v' (x.1 + t₀, y)
        (abs_le.2 ⟨by linarith, by linarith [hx'.2]⟩))
    obtain h5 | ⟨h5, h6⟩ := (R.withSteps hs).mem_stillRegion_or hvv' (a := i') (b := i)
      (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)) (p := (x.1 + t₀, y)) ⟨h3, h4⟩
    · exact h5.elim (hφv v hvp x) (hφv v' hvp' x)
    · have h7 := hfB x.1 y h6 h5
      have h8 : (R.homeo p₀).symm y ∈ K₀ := by_contra fun h8 => by linarith [hfK x.1 _ h8]
      have h9 := copyLevel_apply (f := f) (hcopy.subset h8) x.1
      rw [hκ'] at h9
      exact (hx.not_ge (h9.trans_le ((min_le_left _ _).trans h7))).elim
  have hlt : v' < v := Pi.lt_def.2 ⟨fun l => by
    rcases eq_or_ne l k with rfl | hl
    · exact Fin.le_def.2 (by omega)
    · exact (hvv' l hl).ge, k, Fin.lt_def.2 (by omega)⟩
  have hr4 : 0 < 4 * (r + 4) := by linarith
  have h3 (t a : ℝ) (ht : |t - (a - t₀)| < 1 / 4) : |4 * (r + 4) * (t + t₀ - a)| < r + 4 := by
    rw [abs_mul, abs_of_pos hr4, show t + t₀ - a = t - (a - t₀) by ring]
    linarith [mul_lt_mul_of_pos_left ht hr4]
  let Φ : ℝ × (R.slice p).Space ≃ₜ
      Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) :=
    (Homeomorph.addRight t₀).prodCongr (R.homeo p)
  have hcn := h.copy hK₀ hcopy hfK
  refine hcn.hasNeckAction (Φ := Φ) (φ := φ) (F := R.bundle.remodel c₀)
    (g := fun z => g (R.homeo p z) - t₀) (g' := fun z => g' (R.homeo p z) - t₀)
    (fun h3 _ _ _ h4 => hup hcopy h3 h4) (fun x _ => hφ x) hφc
    (R.isSmoothFunction_comp p (f := fun y => g y - t₀) (g.contMDiff.sub contMDiff_const))
    (R.isSmoothFunction_comp p (f := fun y => g' y - t₀) (g'.contMDiff.sub contMDiff_const))
    (fun z => by linarith [(R.withSteps hs).graph_add_two_le v v' hlt (R.homeo p z)])
    (fun x hx => ?_) (fun x hx hx' => h2 x (by linarith) ?_) (fun x hx => ?_) hT hV hF ?_
    (fun x hx => hVK _ (hx.imp (fun hx => ?_) fun hx => ?_)) (fun x => ?_) (fun x hx => ?_)
    (fun x => ?_) (fun x _ => ?_) (fun x => ?_) (fun x _ => ?_) hr hM
  · have h4 := h1 x hx
    constructor <;> linarith [h4.1, h4.2]
  · constructor <;> linarith [hx'.1, hx'.2]
  · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ)).source,
        c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ) q = x :=
      ⟨_, OpenPartialHomeomorph.map_target _ hx, OpenPartialHomeomorph.right_inv _ hx⟩
    have h4 := (hcn.source_eq.le hq).1
    have h5 := hcn.apply_neck q.1 q.2 h4
    have h6 := h1 _ (h5.trans_lt h4.2)
    exact h2 _ (h4.1.trans_eq h5.symm) ⟨by linarith [h6.1], by linarith [h6.2]⟩
  · exact fun z hz hz' =>
      (congrArg (fun y => V ((c (proj z)).1 + t₀, y)) (hκ _)).trans (hVc z hz hz')
  · refine K.target_subset (K.mem_target_iff.2 ?_)
    exact (congrArg abs (hK _)).trans_lt (h3 _ _ hx)
  · refine K'.target_subset (K'.mem_target_iff.2 ?_)
    exact (congrArg abs (hK' _)).trans_lt (h3 _ _ hx)
  · have h4 : copyLevel κ f x = min (f (x.1, (R.homeo p₀).symm (R.homeo p x.2))) 1 := by
      by_cases hx : x.2 ∈ κ.target
      · exact if_pos hx
      · exact (if_neg hx).trans (min_eq_right (hfK x.1 _ fun h5 =>
          hx (hκ' x.2 ▸ κ.map_source (hcopy.subset h5)))).symm
    rw [h4, ← hw (x.1, _)]
    exact congrArg (fun y => w.place (x.1 + t₀, y)) ((R.homeo p₀).apply_symm_apply _).symm
  · exact (hwc x hx).trans (congrArg (Prod.mk _) (hκ _).symm)
  · exact (hK (x.1 + t₀, R.homeo p x.2)).trans (by ring)
  · exact (hKm x).trans (congrArg (·, R.homeo p x.2) (by ring :
      _ = g (R.homeo p x.2) - t₀ + 1 / (4 * (r + 4)) * x.1 + t₀))
  · exact (hK' (x.1 + t₀, R.homeo p x.2)).trans (by ring)
  · exact (hKm' x).trans (congrArg (·, R.homeo p x.2) (by ring :
      _ = g' (R.homeo p x.2) - t₀ + 1 / (4 * (r + 4)) * x.1 + t₀))

end FurtherProofs.SingularCube
