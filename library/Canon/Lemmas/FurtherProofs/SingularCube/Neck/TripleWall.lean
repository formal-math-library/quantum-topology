/-
A neck round three changes as a wall of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsReplicas
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.LiesIn
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeAction
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeWalls
import Canon.Lemmas.FurtherProofs.SingularCube.RestTimes
import Canon.Lemmas.FurtherProofs.SingularCube.TripleLinks
import Canon.Lemmas.FurtherProofs.SkeinTriangle.InnerNeck

/-!
# Necks round three changes as walls

A neck over one slice of a cube, which goes round three successive changes in one ball, is a wall of
the orbifold of all changes.  It acts between the links before and after the three changes.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.AreWalls.exists_neckWall`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube.SaddleCube.Realization

open Orbifold OrbifoldSpace Bordism SkeinTriangle

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section

variable {N : ℕ} {X : SaddleCube N} {v u : Fin N → Fin 6} {k : Fin N}

/-- A neck round three changes lies where the balls show the pictures before or after them. -/
private theorem mem_stillRegion_or_of_neck (hvu : (v k : ℕ) = u k + 3)
    {i i' : Fin 5} (hi : (i : ℕ) = u k) (hi' : (i' : ℕ) = u k + 2)
    {x : ℝ × S3} (hd : ∀ l ≠ k, x.2 ∉ X.ball l '' closedBall 0 1)
    (hx₁ : x.1 ∈ Ioo (eventTime k i' - 9) (eventTime k i + 10))
    (hx₂ : x.2 ∈ X.ball k '' closedBall 0 1 → x.1 ∉ Icc (eventTime k i') (eventTime k i + 1)) :
    x ∈ stillRegion X.ball v ∪ stillRegion X.ball u := by
  have h1 {w : Fin N → Fin 6} (h : x.2 ∈ X.ball k '' closedBall 0 1 → x.1 ∈ restTimes k (w k)) :
      x ∈ stillRegion X.ball w := fun l hl => by
    rcases eq_or_ne l k with rfl | hlk
    · exact h hl
    · exact absurd hl (hd l hlk)
  have h2 {j l : Fin 5} (hjl : (j : ℕ) < l) : eventTime k l + 20 ≤ eventTime k j := by
    linarith [eventTime_add_period_le (i := k) (Fin.lt_def.2 hjl), twenty_le_period 5 k]
  have h2' {j l : Fin 5} (hjl : (j : ℕ) ≤ l) : eventTime k l ≤ eventTime k j := by
    rcases hjl.eq_or_lt with h | h
    · rw [Fin.ext h]
    · linarith [h2 h]
  by_cases hxk : x.2 ∈ X.ball k '' closedBall 0 1
  · have h3 := hx₂ hxk
    rw [mem_Icc, not_and_or, not_le, not_le] at h3
    refine h3.imp (fun h3 => h1 fun _ j => ?_) fun h3 => h1 fun _ j => ?_ <;>
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    · exact ⟨fun hj => by linarith [@h2 i' j (by omega), hx₁.1], fun hj =>
        h3.trans_le (h2' (by omega))⟩
    · exact ⟨fun hj => (add_le_add_left (@h2' i j (by omega)) _).trans_lt h3, fun hj => by
        linarith [@h2 j i (by omega), hx₁.2]⟩
  · exact .inl (h1 fun h => absurd h hxk)

variable {R : X.Realization 5} {p₀ : Fin N → ZMod 3}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
    (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4} {F : QuaternionBundle T}
  {V : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **A neck round three changes becomes a wall** of the orbifold of all changes, if the bundle is
changed near it. -/
private theorem exists_wall_of_neck (hvu : (v k : ℕ) = u k + 3) (hvu' : ∀ l ≠ k, v l = u l)
    {i i' : Fin 5} (hi : (i : ℕ) = u k) (hi' : (i' : ℕ) = u k + 2) (hp₀ : pictures v = p₀)
    {J : FloerSlice} {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × (R.slice p₀).Space)}
    {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {g : ℝ × (R.slice p₀).Space → ℝ} {β δ : ℝ}
    (h : IsInnerNeck (R.slice p₀) J c n g β δ) {K₀ : Set (R.slice p₀).Space} (hK₀ : IsCompact K₀)
    (hgK : ∀ t, ∀ z ∉ K₀, 1 ≤ g (t, z))
    (hd : ∀ l ≠ k, ∀ z ∈ K₀, R.homeo p₀ z ∉ X.ball l '' closedBall 0 1) {t₀ : ℝ}
    (hβ : eventTime k i' - 9 ≤ t₀ - β) (hβ' : t₀ + β ≤ eventTime k i + 10)
    (hgB : ∀ t, ∀ y ∈ X.ball k '' closedBall 0 1,
      t + t₀ ∈ Icc (eventTime k i') (eventTime k i + 1) → g (t, (R.homeo p₀).symm y) ≤ -1)
    (hT : (R.frame.remodel c₀).IsPositive T (.refl _)) (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hF : (R.bundle.remodel c₀).IsCovered F.toMetricBundle (.refl _) V) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
        (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4)
      (F₁ : QuaternionBundle T₁)
      (V₁ : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (D : Set (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))) (hD : IsOpen D)
      (w : Wall F₁ J.datum r) (G : T.Stretch), T₁.IsPositive T (.refl _) ∧
      (∀ x p q, V₁ x (p * q) = V₁ x p * V₁ x q) ∧ F.IsReplica F₁ (.refl _) V₁ Dᶜ G ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => (V ((c p).1 + t₀, R.homeo p₀ (c p).2)).trans
        (V₁ ((c p).1 + t₀, R.homeo p₀ (c p).2))) (fun p => (n p).symm) {p | |p.1| < 1 / 8} ∧
      (∀ x, 1 / 2 ≤ |g x| → (x.1 + t₀, R.homeo p₀ x.2) ∈ D) ∧
      F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet D hD) ∧
      (∀ x, w.place (x.1 + t₀, R.homeo p₀ x.2) = 16 * (r + 4) * min (g x) 1) ∧
      (∀ x, (x.1 + t₀, R.homeo p₀ x.2) ∈ w.core → |g x| < 1 / 2) ∧
      ∀ x ∈ w.map.source, w.map x = ((c (1 / (16 * (r + 4)) * x.1, x.2)).1 + t₀,
        R.homeo p₀ (c (1 / (16 * (r + 4)) * x.1, x.2)).2) := by
  have hup : pictures u = p₀ := (pictures_eq_of_add_three hvu hvu').symm.trans hp₀
  obtain ⟨φ, hφ, hφs, hφa⟩ := R.exists_agreesAlong_cylinder c₀ p₀ t₀
  let Φ : ℝ × (R.slice p₀).Space ≃ₜ
      Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) :=
    (Homeomorph.addRight t₀).prodCongr (R.homeo p₀)
  have h0 (x) : |min (g x) 1| < 1 / 2 ↔ |g x| < 1 / 2 := by
    rcases le_total (g x) 1 with h0 | h0
    · rw [min_eq_left h0]
    · rw [min_eq_right h0, abs_one, abs_of_nonneg (zero_le_one.trans h0)]
      constructor <;> intro <;> linarith
  have hcs : c.target ⊆ φ.source := fun x hx => by
    have h1 : g x ∈ Ioo (-1) 1 := by
      have h1 : c.symm x ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set J.Space) := h.source_eq ▸ c.map_target hx
      rw [← c.right_inv hx, ← Prod.mk.eta (p := c.symm x), h.apply_neck _ _ h1.1]
      exact h1.1
    have h2 : x.2 ∈ K₀ := by_contra fun h3 => h1.2.not_ge (hgK x.1 x.2 h3)
    have h3 := abs_lt.1 (h.abs_fst_lt x h1.2)
    rcases mem_stillRegion_or_of_neck (X := X) (x := (x.1 + t₀, R.homeo p₀ x.2)) hvu hi hi'
      (fun l hl => hd l hl _ h2) ⟨by linarith, by linarith⟩ fun h4 h5 => (hgB _ _ h4 h5).not_gt
        (((R.homeo p₀).symm_apply_apply x.2).symm ▸ h1.1) with h4 | h4
    · exact hφs v hp₀ x h4
    · exact hφs u hup x h4
  obtain ⟨T₁, F₁, V₁, D, hD, w, hT₁, hV₁, hF₁, hVD, hVc, hgD, hFD, hw, hwc, hwm⟩ :=
    h.min_one.exists_wall (Φ := Φ) (fun p _ => hφ p) hφa hcs hT.symm hV hF (by linarith : -4 < r)
  have hDc : IsCompact Dᶜ := by
    refine ((isCompact_Icc (a := -β) (b := β)).prod hK₀).image Φ.continuous |>.of_isClosed_subset
      hD.isClosed_compl fun x hx => ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
    have h1 : |g (Φ.symm x)| < 1 / 2 := by
      by_contra! h1
      exact hx (Φ.apply_symm_apply x ▸ hgD _ (not_lt.1 fun h2 => h1.not_gt ((h0 _).1 h2)))
    have h2 : g (Φ.symm x) < 1 := by linarith [(abs_lt.1 h1).2]
    exact ⟨abs_le.1 (h.abs_fst_lt _ h2).le, by_contra fun h3 => h2.not_ge (hgK _ _ h3)⟩
  have hE := QuaternionBundle.isEquivalence_of_isCovered hT₁ hV₁ hF₁ hD hDc hVD hFD
  exact ⟨T₁, F₁, V₁, D, hD, w, _, hT₁, hV₁, hE.isReplica, hVc,
    fun x hx => hgD x (not_lt.1 fun h2 => hx.not_gt ((h0 x).1 h2)), hFD, hw,
    fun x hx => (h0 x).1 (hwc x hx), hwm⟩

end

variable {N : ℕ} {X : SaddleCube N} {R : X.Realization 5}
  {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : X.AreSteps s}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
    (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4} {F : QuaternionBundle T}
  {V : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r : ℝ}
  {K : ∀ v : Fin N → Fin 6, Wall F (R.slice (pictures v)).datum r} {P : Fin N → Set S3}
  {G : Fin N × Fin 4 → T.Stretch} {C : Fin N × Fin 4 → Set (ℝ × S3)}
  {f : Fin N × Fin 4 → ℝ × S3 → ℝ}

/-- **A neck round three changes becomes a wall** of the orbifold of all changes, if the bundle is
changed near it, and it acts between the links before and after these changes. -/
theorem AreWalls.exists_neckWall (hK : R.AreWalls hs P V K G C f) (hr : 0 ≤ r)
    -- the neck over the slice `p₀`
    {k : Fin N} {b : ℕ} {p₀ : Fin N → ZMod 3} {v₀ u₀ : Fin N → Fin 6} (hv₀ : (v₀ k : ℕ) = b + 3)
    (hu₀ : (u₀ k : ℕ) = b) (hvu : ∀ l ≠ k, v₀ l = u₀ l) (hp₀ : pictures v₀ = p₀) {J : FloerSlice}
    {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × (R.slice p₀).Space)}
    {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {g : ℝ × (R.slice p₀).Space → ℝ} {β δ : ℝ}
    (h : IsInnerNeck (R.slice p₀) J c n g β δ) {C₀ : Set (R.slice p₀).Space} (hC₀ : IsCompact C₀)
    (hgC : ∀ t, ∀ z ∉ C₀, 1 ≤ g (t, z)) {O : Set S3} (hO : IsOpen O)
    (hCO : ∀ z ∈ C₀, R.homeo p₀ z ∈ O)
    (hd : ∀ l ≠ k, Disjoint O (X.ball l '' closedBall 0 (3 / 2)))
    {a : J.Generator → ℤ} {q : J.Generator → J.Generator → J.Generator → ℤ}
    (hup : ∀ {N' : FloerSlice} {κ : OpenPartialHomeomorph (R.slice p₀).Space N'.Space}
      {W : (R.slice p₀).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}, IsCopy (R.slice p₀) N' κ W C₀ →
        ∀ {B : Bordism (Sum.elim (fun _ : Unit => N') fun _ : Unit => J)
          (Sum.elim (fun _ : Unit => N') noSlice)} {r r' b},
          B.IsOuter (c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ))
            (fun p => (n p).trans (W (c p).2)) (copyLevel κ g) β →
          B.IsCount r r' b → IsNeckAction a q N'.boundary (neckMap b))
    -- it goes round the three changes
    {t₀ : ℝ} {i i' : Fin 5} (hi : (i : ℕ) = b) (hi' : (i' : ℕ) = b + 2)
    (hβ : eventTime k i' - 6 ≤ t₀ - β) (hβ' : t₀ + β ≤ eventTime k i + 7)
    (hgB : ∀ t, ∀ y ∈ X.ball k '' closedBall 0 1,
      t + t₀ ∈ Icc (eventTime k i') (eventTime k i + 1) → g (t, (R.homeo p₀).symm y) ≤ -1)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))) :
    ∃ (T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
        (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) 4)
      (F₁ : QuaternionBundle T₁)
      (V₁ : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (D : Set (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))) (hD : IsOpen D)
      (w : Wall F₁ J.datum r) (Q : T.Stretch), T₁.IsPositive T (.refl _) ∧
      (∀ x p q, V₁ x (p * q) = V₁ x p * V₁ x q) ∧ F.IsReplica F₁ (.refl _) V₁ Dᶜ Q ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => (V ((c p).1 + t₀, R.homeo p₀ (c p).2)).trans
        (V₁ ((c p).1 + t₀, R.homeo p₀ (c p).2))) (fun p => (n p).symm) {p | |p.1| < 1 / 8} ∧
      (∀ x, 1 / 2 ≤ |g x| → (x.1 + t₀, R.homeo p₀ x.2) ∈ D) ∧
      F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet D hD) ∧
      (∀ x, w.place (x.1 + t₀, R.homeo p₀ x.2) = 16 * (r + 4) * min (g x) 1) ∧
      (∀ x, (x.1 + t₀, R.homeo p₀ x.2) ∈ w.core → |g x| < 1 / 2) ∧
      (∀ x ∈ w.map.source, w.map x = ((c (1 / (16 * (r + 4)) * x.1, x.2)).1 + t₀,
        R.homeo p₀ (c (1 / (16 * (r + 4)) * x.1, x.2)).2)) ∧
      -- the links before and after the changes
      ∀ {v u : Fin N → Fin 6}, (v k : ℕ) = b + 3 → (u k : ℕ) = b → (∀ l ≠ k, v l = u l) →
        u ∈ tower 5 k → ∀ {K' : Wall F (R.slice (pictures v)).datum r}, HEq K' (K u) →
          ∃ K₁ K₁' : Wall F₁ (R.slice (pictures v)).datum r, (K v).IsReplica K₁ (.refl _) Dᶜ ∧
            K'.IsReplica K₁' (.refl _) Dᶜ ∧ w.AreApart K₁ 1 (-1) ∧ w.AreApart K₁' 1 1 ∧
              HasNeckAction hM w K₁ K₁' a q := by
  obtain ⟨T₁, F₁, V₁, D, hD, w, Q, hT₁, hV₁, hF₁, hVc, hgD, hFD, hw, hwc, hwm⟩ :=
    exists_wall_of_neck (i := i) (i' := i') (r := r) (t₀ := t₀) (hv₀.trans (by rw [hu₀])) hvu
      (hi.trans hu₀.symm) (hi'.trans (by rw [hu₀])) hp₀ h hC₀ hgC
      (fun l hl z hz h => disjoint_left.1 (hd l hl) (hCO z hz)
        (image_mono (closedBall_subset_closedBall (by norm_num)) h)) (by linarith) (by linarith) hgB
      hK.isPositive hK.map_mul hK.isCovered hr
  refine ⟨T₁, F₁, V₁, D, hD, w, Q, hT₁, hV₁, hF₁, hVc, hgD, hFD, hw, hwc, hwm,
    fun {v u} hv hu hvu hut K' hK' => ?_⟩
  have hpu : pictures v = pictures u := pictures_eq_of_add_three (hv.trans (by rw [hu])) hvu
  obtain ⟨hKp', hKm', hKc', hKV'⟩ :
      (∀ x : ℝ × S3, K'.place x = 4 * (r + 4) * (x.1 - (R.withSteps hs).graph u x.2)) ∧
      (∀ x : ℝ × (R.slice (pictures v)).Space, K'.map x =
        ((R.withSteps hs).graph u (R.homeo _ x.2) + 1 / (4 * (r + 4)) * x.1, R.homeo _ x.2)) ∧
      (∀ x : ℝ × S3, x ∈ K'.core → |x.1 - (R.withSteps hs).graph u x.2| < 1) ∧
      ∀ x ∈ K'.core, V x = .refl ℝ ℍ[ℝ] := by
    have h1 := hK.place_eq u
    have h2 := hK.map_eq u
    have h3 := hK.abs_lt_one u
    have h4 := hK.eq_refl u
    revert hK' h1 h2 h3 h4
    generalize K u = Ku
    revert Ku
    rw [← hpu]
    rintro Ku h h1 h2 h3 h4
    obtain rfl := eq_of_heq h
    exact ⟨h1, h2, h3, h4⟩
  -- the place of the neck
  let Φ : ℝ × (R.slice p₀).Space ≃ₜ
      Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)) :=
    (Homeomorph.addRight t₀).prodCongr (R.homeo p₀)
  have hwg (p : ℝ × (R.slice p₀).Space) : w.place (Φ p) = 16 * (r + 4) * min (g p) 1 := hw p
  have hreg {p} (hp : g p < 1) : (R.withSteps hs).graph v (R.homeo p₀ p.2) + 3 ≤ p.1 + t₀ ∧
      p.1 + t₀ + 3 ≤ (R.withSteps hs).graph u (R.homeo p₀ p.2) := by
    have h0 : p.2 ∈ C₀ := by_contra fun h => hp.not_ge (hgC _ _ h)
    have h1 (l) (hl : l ≠ k) : R.homeo p₀ p.2 ∉ X.ball l '' Metric.ball 0 (3 / 2) := fun h =>
      disjoint_left.1 (hd l hl) (hCO _ h0) (image_mono ball_subset_closedBall h)
    have h2 := graph_add_nine_le R hs (i := i') (v := v) h1 (by omega)
      (Fin.le_def.2 (by simp; omega))
    have h3 := eventTime_add_ten_le_graph R hs (i := i) h1 hut (Fin.le_def.2 (by simp; omega))
    have h4 := abs_lt.1 (h.abs_fst_lt p hp)
    constructor <;> linarith
  have hwA : w.LiesIn (Φ '' {p | g p < 1}) := by
    refine .of_place_nonpos fun x hx => ?_
    obtain ⟨p, rfl⟩ := Φ.surjective x
    refine mem_image_of_mem _ ?_
    rcases hx with hx | hx
    · exact (abs_lt.1 (hwc p hx)).2.trans (by norm_num)
    · by_contra h1
      rw [hwg, min_eq_right (not_lt.1 h1)] at hx
      linarith
  have hKD {x : ℝ × S3} (hx : x ∈ (K v).core ∨ x ∈ K'.core) : x ∈ D := by
    by_contra h
    obtain ⟨p, rfl⟩ := Φ.surjective x
    have h1 : |g p| < 1 / 2 := not_le.1 fun h1 => h (hgD p h1)
    obtain ⟨h4, h5⟩ := hreg ((abs_lt.1 h1).2.trans (by norm_num))
    rcases hx with hx | hx
    · have h6 : |p.1 + t₀ - (R.withSteps hs).graph v (R.homeo p₀ p.2)| < 1 := hK.abs_lt_one v _ hx
      linarith [(abs_lt.1 h6).2]
    · have h6 : |p.1 + t₀ - (R.withSteps hs).graph u (R.homeo p₀ p.2)| < 1 := hKc' _ hx
      linarith [(abs_lt.1 h6).1]
  obtain ⟨K₁, hK₁c, hK₁p, hK₁m, -, hK₁r⟩ :=
    Wall.exists_isReplica_refl hFD (K v) fun x hx => hKD (.inl hx)
  obtain ⟨K₁', hK₁c', hK₁p', hK₁m', -, hK₁r'⟩ :=
    Wall.exists_isReplica_refl hFD K' fun x hx => hKD (.inr hx)
  refine ⟨K₁, K₁', hK₁r, hK₁r', hwA.areApart ?_, hwA.areApart ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := (hreg hp).1
    refine ⟨fun h2 => ?_, ?_⟩
    · rw [hK₁c] at h2
      have h3 : |p.1 + t₀ - (R.withSteps hs).graph v (R.homeo p₀ p.2)| < 1 := hK.abs_lt_one v _ h2
      linarith [(abs_lt.1 h3).2]
    · have h3 : K₁.place (Φ p) =
          4 * (r + 4) * (p.1 + t₀ - (R.withSteps hs).graph v (R.homeo p₀ p.2)) :=
        (congrFun hK₁p _).trans (hK.place_eq v _)
      rw [h3]
      nlinarith
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := (hreg hp).2
    refine ⟨fun h2 => ?_, ?_⟩
    · rw [hK₁c'] at h2
      have h3 : |p.1 + t₀ - (R.withSteps hs).graph u (R.homeo p₀ p.2)| < 1 := hKc' _ h2
      linarith [(abs_lt.1 h3).1]
    · have h3 : K₁'.place (Φ p) =
          4 * (r + 4) * (p.1 + t₀ - (R.withSteps hs).graph u (R.homeo p₀ p.2)) :=
        (congrFun hK₁p' _).trans (hKp' _)
      rw [h3]
      nlinarith
  have hp₀k : p₀ k = b := by
    rw [← hp₀]
    show ((v₀ k : ℕ) : ZMod 3) = (b : ZMod 3)
    rw [hv₀, Nat.cast_add]
    exact add_zero _
  refine R.hasNeckAction hs (V := fun x => (V x).trans (V₁ x)) hp₀k h hC₀ hgC hO hCO hd hup
    (t₀ := t₀) hi hi' (by linarith) (by linarith) hgB ?_ (fun x p q => ?_) ?_ hVc hw hwm hv hu hvu
    hut rfl (fun x => (congrFun hK₁p x).trans (hK.place_eq v x))
    (fun x => (hK₁m x).trans (hK.map_eq v x))
    (fun x => (congrFun hK₁p' x).trans (hKp' x)) (fun x => (hK₁m' x).trans (hKm' x))
    (fun x hx => ?_) hr hM
  · refine .of_forall fun x _ => ⟨_, ?_, ?_, hT₁.trans hK.isPositive.symm⟩
    exacts [⟨trivial, trivial⟩, .rfl]
  · exact (congrArg (V₁ x) (hK.map_mul x p q)).trans (hV₁ x _ _)
  · refine .of_forall fun x _ => ⟨_, .rfl, _, ?_, ?_, hK.isCovered.trans hF₁.isCovered⟩
    exacts [⟨trivial, trivial⟩, .rfl]
  · rw [hK₁c, hK₁c'] at hx
    have h1 : V x = .refl ℝ ℍ[ℝ] := hx.elim (hK.eq_refl v x) (hKV' x)
    exact congrArg₂ LinearIsometryEquiv.trans h1 (hF₁.lift_eq fun h => h (hKD hx))

end FurtherProofs.SingularCube.SaddleCube.Realization
