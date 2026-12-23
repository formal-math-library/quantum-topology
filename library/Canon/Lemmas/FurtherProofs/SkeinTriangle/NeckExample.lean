/-
The neighbourhood of a neck in the example of the skein triangle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.LiesIn
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckCopy
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusFloerSlice
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleStep
import Canon.Lemmas.FurtherProofs.SkeinTriangle.WallAction

/-!
# The neighbourhood of a neck in the example

In the quotient of the three-torus by a half turn the picture of a crossing is changed three times.
A neck goes round these changes.  If it also lies in another four-orbifold, then the bundle of the
example can be replaced by the bundle over this orbifold, near the neck and inside of it.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_neckBundle`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace Bordism

variable {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}

/-- On a neck the time lies between `-1` and `1`. -/
private theorem apply_mem_Ioo {N J : FloerSlice} {c n} {f : ℝ × N.Space → ℝ} {β δ : ℝ}
    (h : IsInnerNeck N J c n f β δ) {p : ℝ × N.Space} (hp : p ∈ c.target) : f p ∈ Ioo (-1) 1 := by
  have h1 := (h.source_eq.le (c.map_target hp)).1
  have h2 := h.apply_neck _ (c.symm p).2 h1
  rw [Prod.mk.eta, c.right_inv hp] at h2
  exact h2.symm ▸ h1

/-- The cylinder over the slice, off the ball or off the times of the changes, where the time is
moved by `t₀`. -/
private theorem exists_agreesAlong (hG : IsTripleStep Q B S τ G j) (t₀ : ℝ) :
    ∃ φ : OpenPartialHomeomorph (ℝ × torusFloer.Space) (Remodel c₀ (ConeManifold D)),
      torusFloer.bundle.cylinder.AgreesAlong (G.remodel c₀).toMetricBundle φ ∧
        (∀ p, φ p = ((p.1 + t₀, p.2) : ℝ × CircleSphere)) ∧
        ∀ p, (p.1 + t₀ ∈ Icc (τ 2) (τ 0 + 1) → p.2 ∉ B '' closedBall 0 1) → p ∈ φ.source :=
  ⟨_, ((torusFloer.bundle.toMetricBundle.isIdentification_translate t₀).trans
    (hG.isIdentification.trans (G.isIdentification_remodel c₀))).agreesAlong,
    fun _ => hG.apply_eq _, fun _ hp => ⟨trivial, hG.source_eq.ge hp, trivial⟩⟩

variable [MeasurableSpace (Remodel c₀ (ConeManifold D))] [BorelSpace (Remodel c₀ (ConeManifold D))]
  {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}

/-- **The neighbourhood of a neck in the example.**  In `M` the wall `w` is a neck in the cylinder
over the slice `N₀`, and near the neck and inside of it the bundle `F` over `M` is isomorphic to the
bundle `G` of the example.  Then `G` can be changed so that there it is the bundle `F`.  The outside
of the neck acts with the coefficients of the neck. -/
theorem IsTripleStep.exists_neckBundle (hG : IsTripleStep Q B S τ G j)
    -- the neck
    {N₀ J : FloerSlice} {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N₀.Space)}
    {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × N₀.Space → ℝ} {β δ : ℝ}
    (h : IsInnerNeck N₀ J c n f β δ) {K₀ : Set N₀.Space} (hK₀ : IsCompact K₀)
    (hfK : ∀ t, ∀ z ∉ K₀, 1 ≤ f (t, z)) {u : J.Generator → ℤ}
    {q : J.Generator → J.Generator → J.Generator → ℤ}
    {e : OpenPartialHomeomorph N₀.Space torusFloer.Space} {W : N₀.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (he : IsCopy N₀ torusFloer e W K₀)
    (hup : ∀ {B : Bordism (Sum.elim (fun _ : Unit => torusFloer) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => torusFloer) noSlice)} {r r' b},
      B.IsOuter (c.trans ((OpenPartialHomeomorph.refl ℝ).prod e))
        (fun p => (n p).trans (W (c p).2)) (copyLevel e f) β →
      B.IsCount r r' b → IsNeckAction u q torusFloer.boundary (neckMap b))
    -- the wall in `M`
    {Φ : ℝ × N₀.Space ≃ₜ M} {r : ℝ} (hr : 0 ≤ r) {w : Wall F J.datum r}
    (hw : ∀ p, w.place (Φ p) = 16 * (r + 4) * min (f p) 1) (hwc : ∀ p, Φ p ∈ w.core → |f p| < 1 / 2)
    (hwm : ∀ p ∈ w.map.source, w.map p = Φ (c (1 / (16 * (r + 4)) * p.1, p.2)))
    -- the isomorphism
    {i₀ : OpenPartialHomeomorph M (Remodel c₀ (ConeManifold D))} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hi₀ : T.IsPositive (R.remodel c₀) i₀) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : F.IsCovered (G.remodel c₀).toMetricBundle i₀ U) {t₀ a b : ℝ}
    (hi₀K : ∀ t ∈ Icc (-β) β, ∀ z ∈ K₀, Φ (t, z) ∈ i₀.source ∧ i₀ (Φ (t, z)) = (t + t₀, e z))
    (hUc : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => U (Φ (c p)))
      (fun p => (n p).trans (W (c p).2)) {p | |p.1| < 1 / 8})
    -- the neck goes round the three changes
    (hτ : ∀ t ∈ Icc (τ 2) (τ 0 + 1), ∀ y ∈ B '' closedBall 0 1,
      ∃ z ∈ K₀, e z = y ∧ f (t - t₀, z) ≤ -1)
    (hab : ∀ x ∈ i₀.source, (i₀ x).1 ∈ Ioo a b) (haβ : a ≤ t₀ - β) (hbβ : t₀ + β ≤ b)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D))) :
    ∃ (T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4)
      (F' : QuaternionBundle T') (V : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (O : Set (Remodel c₀ (ConeManifold D))) (hO : IsOpen O)
      (i : OpenPartialHomeomorph M (Remodel c₀ (ConeManifold D))) (w' : Wall F' J.datum r),
      -- the new bundle
      T'.IsPositive (R.remodel c₀) (.refl _) ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
      (G.remodel c₀).IsCovered F'.toMetricBundle (.refl _) V ∧ (∀ x ∈ O, V x = .refl ℝ ℍ[ℝ]) ∧
      (G.remodel c₀).toMetricBundle.IsIdentification F'.toMetricBundle (.ofSet O hO) ∧
      (∀ x : ℝ × CircleSphere, x.1 ∉ Ioo a b → x ∈ O) ∧
      -- the given bundle
      F.toMetricBundle.IsIdentification F'.toMetricBundle i ∧
      (∀ x ∈ i.source, x ∈ i₀.source ∧ i x = i₀ x) ∧
      (∀ t ∈ Icc (-β) β, ∀ z ∈ K₀, Φ (t, z) ∈ i.source) ∧
      -- the neck
      w.IsReplica w' i ∅ ∧ w'.LiesIn (i '' (Φ '' (Icc (-β) β ×ˢ K₀))) ∧
      ∀ {a' b' : ℝ}, a' + 1 ≤ a → b + 1 ≤ b' → ∀ {K K' : Wall F' torusFloer.datum r},
        (∀ x : ℝ × CircleSphere, K.place x = 4 * (r + 4) * (x.1 - a')) →
        (∀ x : ℝ × CircleSphere, K.map x = (a' + 1 / (4 * (r + 4)) * x.1, x.2)) →
        (∀ x : ℝ × CircleSphere, K'.place x = 4 * (r + 4) * (x.1 - b')) →
        (∀ x : ℝ × CircleSphere, K'.map x = (b' + 1 / (4 * (r + 4)) * x.1, x.2)) →
          HasNeckAction hM w' K K' u q := by
  have h0 {p : ℝ × N₀.Space} (hp : f p < 1) : p ∈ Icc (-β) β ×ˢ K₀ := by
    have h1 := abs_lt.1 (h.abs_fst_lt p hp)
    exact ⟨⟨h1.1.le, h1.2.le⟩, by_contra fun h2 => (hfK p.1 p.2 h2).not_gt hp⟩
  have hA : Φ '' (Icc (-β) β ×ˢ K₀) ⊆ i₀.source := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact (hi₀K t ht z hz).1
  have hC : IsClosed (i₀ '' (Φ '' (Icc (-β) β ×ˢ K₀))) :=
    (((isCompact_Icc.prod hK₀).image Φ.continuous).image_of_continuousOn
      (i₀.continuousOn.mono hA)).isClosed
  obtain ⟨T', F', V, s, hs, O, hO, hT', hV, hVF, hVO, hVs, hCs, hO', hF', hOF⟩ :=
    QuaternionBundle.exists_isIdentification_restrOpen hi₀ hU hF hC
      (image_subset_iff.2 fun x hx => i₀.map_source (hA hx))
  have hAs {x : M} (hx : x ∈ Φ '' (Icc (-β) β ×ˢ K₀)) : x ∈ (i₀.restrOpen s hs).source := by
    have h1 := (i₀.restrOpen s hs).map_target (hCs (mem_image_of_mem i₀ hx))
    have h2 : (i₀.restrOpen s hs).symm (i₀ x) = x := i₀.left_inv (hA hx)
    rwa [h2] at h1
  -- the time on the copy of the neck
  let L (y : ℝ × CircleSphere) : ℝ := copyLevel e f (y.1 - t₀, y.2)
  have hL : Continuous L := (continuous_copyLevel hK₀ he.subset h.continuous hfK).comp
    ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  have hLi {p : ℝ × N₀.Space} (hp : p ∈ Icc (-β) β ×ˢ K₀) : L (i₀ (Φ p)) = min (f p) 1 := by
    have h1 : L (i₀ (Φ p)) = copyLevel e f (p.1 + t₀ - t₀, e p.2) :=
      congrArg L (hi₀K _ hp.1 _ hp.2).2
    rw [h1, add_sub_cancel_right, copyLevel_apply (he.subset hp.2)]
  have hLt {y : ℝ × CircleSphere} (hy : L y < 1) :
      ∃ p ∈ Icc (-β) β ×ˢ K₀, i₀ (Φ p) = y ∧ f p = L y := by
    obtain ⟨z, -, h1, h2⟩ := exists_of_copyLevel_lt hy
    have h3 := h0 (h2.trans_lt hy)
    exact ⟨_, h3, (hi₀K _ h3.1 _ h3.2).2.trans (Prod.ext (sub_add_cancel _ _) h1), h2⟩
  -- the wall
  have hr4 : 0 < r + 4 := by linarith
  have hLr {y : ℝ × CircleSphere} (hy : 16 * (r + 4) * L y < r + 4) : L y < 1 := by nlinarith
  have hwA : w.core ⊆ Φ '' (Icc (-β) β ×ˢ K₀) := fun x hx => by
    obtain ⟨p, rfl⟩ := Φ.surjective x
    exact mem_image_of_mem Φ (h0 ((le_abs_self _).trans_lt ((hwc p hx).trans (by norm_num))))
  have hwL {p : ℝ × N₀.Space} (hp : p ∈ Icc (-β) β ×ˢ K₀) :
      16 * (r + 4) * L (i₀ (Φ p)) = w.place (Φ p) := by rw [hLi hp, hw]
  obtain ⟨w', h1, h2, h3, h4⟩ := w.exists_carry hF' (fun x hx => hAs (hwA hx))
    (g := fun y => 16 * (r + 4) * L y) (continuous_const.mul hL)
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hwA (w.target_subset hx)
      exact hwL hp) fun y hy => by
    obtain ⟨p, hp, rfl, -⟩ := hLt (hLr ((le_abs_self _).trans_lt hy))
    exact ⟨Φ p, w.mem_target_iff.2 (hwL hp ▸ hy), rfl⟩
  refine ⟨T', F', V, O, hO, i₀.restrOpen s hs, w', hT', hV, hVF, hVO, hOF, fun x hx => ?_, hF',
    fun x hx => ⟨hx.1, rfl⟩, fun t ht z hz => hAs (mem_image_of_mem Φ ⟨ht, hz⟩),
    Wall.isReplica_of_core_eq h1 (fun x hx => hAs (hwA hx)) (fun p _ => by rw [h3]; rfl)
      (fun x hx => ?_) (fun x hx => h4 x (hAs (hwA hx))) (empty_disjoint _),
    ⟨h1 ▸ image_mono hwA, fun {y} hy => ?_⟩, fun {a' b'} ha' hb' K K' hK hKm hK' hKm' => ?_⟩
  · refine hO' fun h5 => hx ?_
    have h6 := hab _ (i₀.map_target h5)
    rwa [i₀.right_inv h5] at h6
  · rw [h2]
    by_cases h5 : x ∈ Φ '' (Icc (-β) β ×ˢ K₀)
    · obtain ⟨p, hp, rfl⟩ := h5
      exact congrArg (min · (r + 4)) (hwL hp)
    · have h6 : r + 4 ≤ 16 * (r + 4) * L (i₀ x) := not_lt.1 fun h6 => by
        obtain ⟨p, hp, h7, -⟩ := hLt (hLr h6)
        exact h5 ⟨p, hp, i₀.injOn (hA (mem_image_of_mem Φ hp)) hx.1 h7⟩
      have h7 : r + 4 ≤ w.place x := not_lt.1 fun h7 => by
        obtain ⟨p, rfl⟩ := Φ.surjective x
        rw [hw] at h7
        refine h5 (mem_image_of_mem Φ (h0 (not_le.1 fun h8 => ?_)))
        rw [min_eq_right h8] at h7
        linarith
      exact (min_eq_right h6).trans (min_eq_right h7).symm
  · rw [h2] at hy
    obtain ⟨p, hp, rfl, -⟩ := hLt (hLr hy)
    exact ⟨Φ p, mem_image_of_mem Φ hp, rfl⟩
  · let Φ' : ℝ × torusFloer.Space ≃ₜ Remodel c₀ (ConeManifold D) :=
      ((Homeomorph.addRight t₀).prodCongr (Homeomorph.refl CircleSphere) :
        ℝ × CircleSphere ≃ₜ ℝ × CircleSphere)
    obtain ⟨φ, hφ, hφt, hφs⟩ := exists_agreesAlong (c₀ := c₀) hG t₀
    have hφf {p : ℝ × torusFloer.Space} (hp : -1 < copyLevel e f p) : p ∈ φ.source :=
      hφs p fun h5 h6 => by
        obtain ⟨z, hz, h7, h8⟩ := hτ _ h5 _ h6
        have h9 : copyLevel e f p = min (f (p.1, z)) 1 := by
          rw [← copyLevel_apply (he.subset hz)]
          exact congrArg (copyLevel e f) (Prod.ext rfl h7.symm)
        rw [add_sub_cancel_right] at h8
        exact (h9 ▸ hp).not_ge ((min_le_left _ _).trans h8)
    have hc := h.copy hK₀ he hfK
    have hβ := h.pos_left
    have h5 (x y : ℝ) : x + y = x - t₀ + y + t₀ := by ring
    refine hc.hasNeckAction (Φ := Φ') (fun hR _ _ _ hb => hup hR hb) (fun p _ => hφt p) hφ
      (g := fun _ => a' - t₀) (g' := fun _ => b' - t₀) (isSmoothFunction_const _)
      (isSmoothFunction_const _) (fun _ => by linarith) (fun p hp => ?_)
      (fun p hp _ => hφf (by linarith)) (fun p hp => hφf (apply_mem_Ioo hc hp).1) hT' hV hVF
      (fun z hz hzp => ?_) (fun p hp => hVO _ (hO' fun h5 => ?_)) (fun p => ?_) (fun p hp => ?_)
      (fun p => ?_) (fun p _ => ?_) (fun p => ?_) (fun p _ => ?_) hr hM
    · have h5 := abs_lt.1 (hc.abs_fst_lt p hp)
      constructor <;> linarith
    · have h5 : (proj z : ℝ × J.Space) ∈ Ioo (-1 : ℝ) 1 ×ˢ univ :=
        ⟨abs_lt.1 (lt_trans hzp (by norm_num)), trivial⟩
      have h6 := h0 (apply_mem_Ioo h (c.map_source (h.source_eq.ge h5))).2
      have h7 := (hi₀K _ h6.1 _ h6.2).2
      have h8 := (hc.isMark.isPositive.lift_mem_regular_iff (hc.source_eq.ge h5)).2
        (OrbifoldSpace.lift_mem_regular_iff.2 hz)
      rw [← hφ.isPositive.lift_mem_regular_iff (hφf (apply_mem_Ioo hc ((c.trans _).map_source
        (hc.source_eq.ge h5))).1), (hφt _).trans h7.symm,
          hi₀.lift_mem_regular_iff (hA (mem_image_of_mem Φ h6))] at h8
      exact (congrArg V h7.symm).trans ((hVs.apply (hAs (mem_image_of_mem Φ h6)).2 h8).trans
        (congrArg _ (hUc z hz hzp)))
    · have h6 := hab _ (i₀.map_target h5)
      rw [i₀.right_inv h5] at h6
      have h7 : p.1 + t₀ ∈ Ioo a b := h6
      rcases hp with hp | hp
      · linarith [(abs_lt.1 hp).2, h7.1]
      · linarith [(abs_lt.1 hp).1, h7.2]
    · rw [h2]
      show 16 * (r + 4) * copyLevel e f (p.1 + t₀ - t₀, p.2) = _
      rw [add_sub_cancel_right]
    · rw [h3] at hp ⊢
      have h6 : |1 / (16 * (r + 4)) * p.1| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity), one_div_mul_eq_div, div_lt_one (by positivity)]
        linarith [abs_lt.2 (w.source_eq.le hp.1).1]
      have h7 := h0 (apply_mem_Ioo h (c.map_source (x := (1 / (16 * (r + 4)) * p.1, p.2))
        (h.source_eq.ge ⟨abs_lt.1 h6, trivial⟩))).2
      exact (congrArg i₀ (hwm p hp.1)).trans (hi₀K _ h7.1 _ h7.2).2
    · exact (hK (p.1 + t₀, p.2)).trans (by ring)
    · exact (hKm p).trans (Prod.ext (h5 _ _) rfl)
    · exact (hK' (p.1 + t₀, p.2)).trans (by ring)
    · exact (hKm' p).trans (Prod.ext (h5 _ _) rfl)

end FurtherProofs.SkeinTriangle
