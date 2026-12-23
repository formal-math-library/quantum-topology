/-
Curves that no free homotopy moves to fewer crossings and the official minimal position.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Lemmas.Links2.Surface.CurvePosition
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.NormalCurveNull
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.CutDiagram

/-!
# Minimal position of smooth curves

`Canon.SimpleClosedCurve.IsMinimalWith` compares the curve `b` with all closed curves freely
homotopic to it, simple or not; the official `Published2.CurvePosition.InMinimalPosition` compares
two curves with the simple closed curves isotopic to them.

## Main result

* `Published2.Links.CurvePosition.isMinimalWith_iff`: on a closed connected oriented surface both
  notions agree for curves with finitely many common points.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace Published2.Links.CurvePosition

open Canon (SimpleClosedCurve)
open Published2.CurvePosition

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

omit [T2Space F] in
/-- The common points of a set with the image of a simple closed curve, counted by the parameters
of one period. -/
theorem encard_preimage (γ : SimpleClosedCurve (𝓡 2) F) {e : F → F} (he : Function.Injective e)
    (S : Set F) :
    (Ico (0 : ℝ) 1 ∩ (fun t => e (γ t)) ⁻¹' S).encard = (S ∩ e '' γ.range).encard := by
  have hinj : InjOn (fun t => e (γ t)) (Ico (0 : ℝ) 1) := fun s hs t ht hst =>
    γ.injOn_Ico 0 (by simpa using hs) (by simpa using ht) (he hst)
  have himg : (fun t => e (γ t)) '' Ico (0 : ℝ) 1 = e '' γ.range := by
    refine subset_antisymm (image_subset_iff.2 fun t _ => mem_image_of_mem e ⟨t, rfl⟩) ?_
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨s, hs, hst⟩ := γ.periodic.exists_mem_Ico₀ one_pos t
    exact ⟨s, hs, congrArg e hst.symm⟩
  rw [← (hinj.mono inter_subset_left).encard_image, image_inter_preimage, himg, inter_comm]

/-- A curve that no free homotopy moves to fewer crossings with another one is in minimal position
to it, if there are finitely many crossings. -/
theorem inMinimalPosition_of_isMinimalWith {a b : SimpleClosedCurve (𝓡 2) F}
    (hf : (a.range ∩ b.range).Finite) (h : a.IsMinimalWith b) :
    InMinimalPosition a.range b.range := by
  refine inMinimalPosition_iff_forall_le_right.2 ⟨Links.Surface.isSimpleClosedCurve_range a,
    Links.Surface.isSimpleClosedCurve_range b, hf, ?_⟩
  rintro _ ⟨k, hk, h0, -, rfl⟩
  have := h (fun t => k 1 (b t)) ⟨fun p => k (projIcc 0 1 zero_le_one p.1) (b p.2),
    hk.comp (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk
      (b.contMDiff_toFun.continuous.comp continuous_snd)), fun t => by simp [h0],
    fun t => by simp, fun u t => congrArg _ (b.periodic t)⟩
  rwa [encard_preimage b (k 1).injective, hf.cast_ncard_eq] at this

omit [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The points of a closed curve on a set, counted by the parameters of one period, are as many when
the curve is run backwards. -/
theorem encard_preimage_mul {ψ : ℝ → F} (hψ : Function.Periodic ψ 1) (S : Set F) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    (Ico (0 : ℝ) 1 ∩ (fun t => ψ (ε * t)) ⁻¹' S).encard = (Ico (0 : ℝ) 1 ∩ ψ ⁻¹' S).encard := by
  rcases hε with rfl | rfl
  · simp
  · have key : ∀ t : ℝ, ψ (Int.fract (-t)) = ψ (-1 * t) := fun t => by
      rw [neg_one_mul, ← hψ.sub_int_mul_eq ⌊-t⌋ (x := -t), mul_one, Int.fract]
    have hback : ∀ t ∈ Ico (0 : ℝ) 1, Int.fract (-Int.fract (-t)) = t := fun t ht => by
      rw [show -Int.fract (-t) = t + ⌊-t⌋ by rw [Int.fract]; ring, Int.fract_add_intCast,
        Int.fract_eq_self.2 ht]
    refine encard_congr (BijOn.equiv (fun t => Int.fract (-t)) ⟨fun t ht => ?_, ?_, fun t ht => ?_⟩)
    · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (mem_of_eq_of_mem (key t) ht.2 : ψ _ ∈ S)⟩
    · intro s hs t ht hst
      rw [← hback s hs.1, ← hback t ht.1]
      exact congrArg (fun x => Int.fract (-x)) hst
    · refine ⟨Int.fract (-t), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩, hback t ht.1⟩
      have h := key (Int.fract (-t))
      rw [hback t ht.1] at h
      exact (mem_of_eq_of_mem h.symm ht.2 : ψ _ ∈ S)

omit [T2Space F] in
/-- A diffeomorphism isotopic to the identity with compact support moves sets by an isotopy. -/
theorem isotopicWithCompactSupport_image {f : F → F} (hf : Canon.IsCompactlyIsotopicToId (𝓡 2) f)
    (S : Set F) : Surface.IsotopicWithCompactSupport S (f '' S) := by
  obtain ⟨Φ, hΦ, -, h0, rfl, K, hK, hsupp⟩ := hf
  refine ⟨fun t => (Φ t).toHomeomorph, hΦ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
    Homeomorph.ext h0, ⟨K, hK, fun t => hsupp t⟩, rfl⟩

variable [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F]

/-- Curves in minimal position, neither of them null-homotopic, have no more common points than a
closed curve freely homotopic to one of them has with the other. -/
theorem isMinimalWith_of_not_null (o : Canon.ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : ∀ z, ¬ Surface.LoopHomotopic a.toFun fun _ => z)
    (hb : ∀ z, ¬ Surface.LoopHomotopic b.toFun fun _ => z)
    (h : InMinimalPosition a.range b.range) : a.IsMinimalWith b := by
  obtain ⟨d, hd, hdc⟩ := SimpleClosedCurve.exists_isMinimalFamily o ![a, b] (by
    intro i
    fin_cases i
    · exact ha
    · exact hb)
  have hiso : ∀ {x y : SimpleClosedCurve (𝓡 2) F}, y.IsHomotopicTo x →
      (∀ z, ¬ Surface.LoopHomotopic x.toFun fun _ => z) →
      ∃ f : F → F, Canon.IsCompactlyIsotopicToId (𝓡 2) f ∧ f '' x.range = y.range := by
    intro x y hxy hx
    obtain ⟨f, hf, him⟩ := Canon.exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic
      o (x := fun _ : Fin 1 => x) (y := fun _ => y)
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (fun _ => hx)
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl) fun _ => hxy.symm
    exact ⟨f, hf, by simpa [iUnion_const] using him⟩
  obtain ⟨f, hf, hfa⟩ := hiso (hdc 0) ha
  obtain ⟨g, hg, hgb⟩ := hiso (hdc 1) hb
  intro ψ hψ
  obtain ⟨ε, hε, hbε⟩ := hdc 1
  obtain ⟨hfi, hfc⟩ : Function.Injective f ∧ Continuous f := by
    obtain ⟨Φ, -, -, -, rfl, -⟩ := hf
    exact ⟨(Φ 1).injective, (Φ 1).continuous⟩
  have hper : ∀ {α β : ℝ → F}, Surface.LoopHomotopic α β → Function.Periodic β 1 := by
    rintro α β ⟨H, -, -, h1, hp⟩ t
    rw [← h1, ← h1, hp]
  have hfψ : Surface.LoopHomotopic (d 1).toFun fun t => f (ψ (ε * t)) := by
    refine hbε.trans (.trans ?_ ((hψ.comp_mul hε).comp hfc))
    obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hf
    exact ⟨fun p => Φ p.1 (b (ε * p.2)), hΦ.continuous.comp (continuous_fst.prodMk
      (b.contMDiff_toFun.continuous.comp (by fun_prop))), fun t => h0 _, fun t => rfl,
      fun u t => congrArg (Φ u) (hper hbε t)⟩
  have hmin := hd.minimal (zero_ne_one (α := Fin 2)) _ hfψ
  have hpre : f ⁻¹' (d 0).range = a.range := by
    rw [← hfa]
    exact hfi.preimage_image _
  have hcount : (Ico (0 : ℝ) 1 ∩ (fun t => f (ψ (ε * t))) ⁻¹' (d 0).range).encard =
      (Ico (0 : ℝ) 1 ∩ ψ ⁻¹' a.range).encard := by
    rw [← encard_preimage_mul (hper hψ) a.range hε, ← hpre]
    rfl
  rw [hcount, (Canon.finite_inter_range o
    (hd.transverse (zero_ne_one (α := Fin 2)))).cast_ncard_eq] at hmin
  rw [h.finite_inter.cast_ncard_eq, h.encard_inter]
  refine (Surface.geometricIntersection_le_encard_inter (isotopicWithCompactSupport_image hf _)
    (isotopicWithCompactSupport_image hg _)).trans ?_
  rwa [show f '' a.range = _ from hfa, show g '' b.range = _ from hgb]

omit [CompactSpace F] [ConnectedSpace F] in
/-- A null-homotopic curve is the unit circle of a plane chart whose image contains the closed unit
disc. -/
theorem exists_chart_of_null (o : Canon.ManifoldOrientation (𝓡 2) F)
    (γ : SimpleClosedCurve (𝓡 2) F) {x : F} (h : Surface.LoopHomotopic γ.toFun fun _ => x) :
    ∃ e : OpenPartialHomeomorph F ℂ, closedBall 0 1 ⊆ e.target ∧
      γ.range = e.symm '' sphere 0 1 := by
  obtain ⟨M, _, _, _, _, _, o', ⟨Φ⟩⟩ := Canon.exists_overHalfSpace_two o
  obtain ⟨e, -, -, hball, hC⟩ : Surface.BoundsSmoothDisk (Φ '' γ.range) := by
    by_contra hγ
    have hs := Canon.isCurveSystem_comp Φ (z := fun _ : Fin 1 => γ)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (δ := fun _ => 1) fun _ => .inl rfl
    have hmulti : Surface.IsSmoothMulticurve (⋃ _i : Fin 1, Set.range fun s => Φ (γ (1 * s))) :=
      ⟨1, _, fun i => ⟨hs.isSmoothSimpleClosedCurve i, fun h => hγ (by
        rwa [γ.range_comp_mul _ (.inl rfl)] at h)⟩, hs.pairwise_disjoint_range, rfl⟩
    refine hs.not_nullHomotopic o' hmulti 0 (Φ x) ?_
    have := h.comp Φ.contMDiff.continuous
    simpa [Function.comp_def] using this
  let L := Complex.orthonormalBasisOneI.repr
  refine ⟨(Φ.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph L.symm.toHomeomorph,
    fun z hz => hball ?_, ?_⟩
  · change L z ∈ closedBall 0 1
    simpa using hz
  · have hL : L '' sphere 0 1 = sphere 0 1 := by simp [L.image_sphere]
    change γ.range = (fun z => Φ.symm (e.symm (L z))) '' sphere 0 1
    rw [← image_image (fun z => Φ.symm (e.symm z)) L, hL, ← image_image Φ.symm e.symm, ← hC,
      image_image]
    simp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] in
/-- The unit circle of a plane chart whose image contains the closed unit disc can be moved off a
closed set without interior points. -/
theorem exists_isotopic_disjoint (e : OpenPartialHomeomorph F ℂ) (he : closedBall 0 1 ⊆ e.target)
    {A : Set F} (hA : IsClosed A) (hd : Dense Aᶜ) :
    ∃ B, Surface.IsotopicWithCompactSupport (e.symm '' sphere 0 1) B ∧ Disjoint A B := by
  obtain ⟨η, hη, hηe⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    e.open_target he
  rw [cthickening_closedBall hη.le zero_le_one] at hηe
  -- a point off the set near the centre, with a small disc around it
  set m := min η 1 with hm
  have hm0 : 0 < m := lt_min hη one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmη : m ≤ η := min_le_left _ _
  have hsub : ball (0 : ℂ) (m / 4) ⊆ e.target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans he
  obtain ⟨_, ⟨x, hx, rfl⟩, hxA⟩ := hd.inter_open_nonempty (e.symm '' ball 0 (m / 4))
    (e.isOpen_image_symm_of_subset_target isOpen_ball hsub)
    ((nonempty_ball.2 (by linarith)).image _)
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1
    ((e.continuousAt_symm (hsub hx)).preimage_mem_nhds (hA.isOpen_compl.mem_nhds hxA))
  rw [mem_ball_zero_iff] at hx
  -- the unit circle, centred at this point, shrinks into the small disc
  let T : ℂ ≃ₜ ℂ := Homeomorph.addRight (-x)
  have hJ : Jordan.IsJordanCurve (T '' sphere 0 1) := (Jordan.isJordanCurve_sphere one_pos).image T
  set r := min δ (1 / 2) with hr
  have hr0 : 0 < r := lt_min hδ (by norm_num)
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have hrδ : r ≤ δ := min_le_left _ _
  obtain ⟨K, hK, hK0, hK1, -, hKfix⟩ := Surface.exists_isotopy_sphere_of_isJordanCurve hJ hr0
    (b := 1 + m / 2) (by
      rw [Jordan.inside_image, Jordan.inside_sphere one_pos]
      intro z hz
      refine ⟨z + x, ?_, by simp [T]⟩
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]
      linarith [norm_add_le z x]) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_ball_zero_iff]
      change ‖z + -x‖ < _
      linarith [norm_add_le z (-x), norm_neg x])
  let L : unitInterval → ℂ ≃ₜ ℂ := fun t => (T.trans (K t)).trans T.symm
  obtain ⟨h, hhc, hh0, hh⟩ := Jordan.exists_isotopy_conjugate (M := F) e.open_source
    e.continuousOn_symm e.continuousOn e.mapsTo_symm e.mapsTo (fun z hz => e.right_inv hz)
    (fun y hy => e.left_inv hy) (K := L)
    (T.symm.continuous.comp (hK.comp (continuous_fst.prodMk (T.continuous.comp continuous_snd))))
    (by ext z; simp [L, hK0]) (A := closedBall x (1 + m / 2)) (isCompact_closedBall _ _)
    (fun z hz => hηe (mem_closedBall_zero_iff.2 (by
      rw [mem_closedBall, dist_eq_norm] at hz
      linarith [norm_le_norm_add_norm_sub' z x])))
    fun t z hz => by
      rw [mem_closedBall, dist_eq_norm, not_le] at hz
      change T.symm (K t (T z)) = z
      rw [hKfix t (T z) hz.le, T.symm_apply_apply]
  refine ⟨h 1 '' (e.symm '' sphere 0 1), .of_family h hhc hh0 isCompact_univ
    (fun _ x hx => absurd (mem_univ x) hx) _, ?_⟩
  rw [hh 1 _ (sphere_subset_closedBall.trans he), disjoint_right]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hw : K 1 (T z) ∈ sphere (0 : ℂ) (17 * r / 18) :=
    hK1 ▸ mem_image_of_mem _ (mem_image_of_mem _ hz)
  rw [mem_sphere_zero_iff_norm] at hw
  refine hδA (?_ : T.symm (K 1 (T z)) ∈ ball x δ)
  rw [mem_ball, dist_eq_norm]
  change ‖K 1 (T z) + -(-x) - x‖ < δ
  rw [neg_neg, add_sub_cancel_right, hw]
  linarith

omit [ConnectedSpace F] in
/-- Curves in minimal position one of which is null-homotopic are disjoint. -/
theorem inter_eq_empty_of_null (o : Canon.ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (h : InMinimalPosition a.range b.range) {x : F}
    (hx : Surface.LoopHomotopic a.toFun (fun _ => x) ∨ Surface.LoopHomotopic b.toFun fun _ => x) :
    a.range ∩ b.range = ∅ := by
  have key : ∀ c d : SimpleClosedCurve (𝓡 2) F, Surface.LoopHomotopic d.toFun (fun _ => x) →
      Surface.geometricIntersection c.range d.range = 0 := fun c d hd => by
    obtain ⟨e, he, hde⟩ := exists_chart_of_null o d hd
    obtain ⟨B, hB, hcB⟩ := exists_isotopic_disjoint e he (A := c.range)
      (Surface.IsSimpleClosedCurve.isCompact
        (Links.Surface.isSimpleClosedCurve_range c)).isClosed (c.dense_compl_range o)
    rw [← hde] at hB
    refine nonpos_iff_eq_zero.1
      ((Surface.geometricIntersection_le_encard_inter (.refl _) hB).trans ?_)
    rw [hcB.inter_eq, encard_empty]
  rw [← encard_eq_zero, h.encard_inter]
  rcases hx with hx | hx
  · rw [Surface.geometricIntersection_comm]
    exact key b a hx
  · exact key a b hx

/-- **Minimal position by homotopies and by isotopies.**  Let `a` and `b` be smooth simple closed
curves with finitely many common points on a closed connected oriented surface.  No closed curve
freely homotopic to `b` has fewer points on `a` exactly when `a` and `b` are in minimal position in
the official sense. -/
theorem isMinimalWith_iff (o : Canon.ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (hf : (a.range ∩ b.range).Finite) :
    a.IsMinimalWith b ↔ InMinimalPosition a.range b.range := by
  refine ⟨inMinimalPosition_of_isMinimalWith hf, fun h => ?_⟩
  by_cases ha : ∃ z, Surface.LoopHomotopic a.toFun fun _ => z
  · intro ψ _
    rw [inter_eq_empty_of_null o h (.inl ha.choose_spec), ncard_empty]
    exact zero_le
  · by_cases hb : ∃ z, Surface.LoopHomotopic b.toFun fun _ => z
    · intro ψ _
      rw [inter_eq_empty_of_null o h (.inr hb.choose_spec), ncard_empty]
      exact zero_le
    · exact isMinimalWith_of_not_null o (not_exists.1 ha) (not_exists.1 hb) h

end Published2.Links.CurvePosition
