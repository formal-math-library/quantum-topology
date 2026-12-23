/-
The map by which two tubes are joined crosswise.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Fold
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# The crosswise gluing

The product of a closed manifold `S` and the punctured plane, without the unit circle, goes to the
complement of the slits of two tubes: the outside of the circle to the first tube, the inside to the
second one.  The join of the tubes is the complement of the slits, glued along this map to the
punctured first tube.

## Main definitions

* `FurtherProofs.InstantonKnot.Join.cross`: the map.
* `FurtherProofs.InstantonKnot.Join.IsCrossGluing`: the data of the gluing.

## Main results

* `FurtherProofs.InstantonKnot.Join.injOn_cross`,
  `FurtherProofs.InstantonKnot.Join.isLocalDiffeomorphAt_cross`,
  `FurtherProofs.InstantonKnot.Join.preservesAt_cross`: the map is injective, a local
  diffeomorphism and preserves orientation.
* `FurtherProofs.InstantonKnot.Join.IsTubePair.exists_isCrossGluing`: the data exist.
* `FurtherProofs.InstantonKnot.Join.IsCrossGluing.t2Space`: the glued space is Hausdorff.
-/

open scoped Manifold ContDiff Topology
open Set Topology Filter Function TopologicalSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S X Z : Type} [TopologicalSpace S] [ChartedSpace H' S] [TopologicalSpace X] [ChartedSpace H X]

/-- The first tube is injective. -/
theorem IsTubePair.injective_inl {Φ : (S ⊕ S) × ℂ → X} (hΦ : IsTubePair I J Φ) :
    Injective fun p : S × ℂ => Φ (.inl p.1, p.2) := fun p q h => by
  have h1 := Prod.ext_iff.1 (hΦ.isOpenEmbedding.injective h)
  exact Prod.ext (Sum.inl_injective h1.1) h1.2

/-- A local diffeomorphism of the model of the first tube is one of the tube. -/
theorem IsTubePair.isLocalDiffeomorphAt_comp_invFun [Nonempty S] {Φ : (S ⊕ S) × ℂ → X}
    (hΦ : IsTubePair I J Φ) [TopologicalSpace Z] [ChartedSpace H Z] {f : S × ℂ → Z} {p : S × ℂ}
    (hf : IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℂ)) I ∞ f p) :
    IsLocalDiffeomorphAt I I ∞ (fun x => f (invFun (fun p : S × ℂ => Φ (.inl p.1, p.2)) x))
      (Φ (.inl p.1, p.2)) :=
  Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (j := fun p : S × ℂ => Φ (.inl p.1, p.2)) (hΦ.isLocalDiffeomorph_inl p) hf
    (Eventually.of_forall fun q => congrArg f (leftInverse_invFun hΦ.injective_inl q))

/-- The covering, times the identity, is a local diffeomorphism outside the unit circle. -/
theorem isLocalDiffeomorphAt_prodMap_fold {p : S × ℂ} (hp : p.2 ≠ 0) (h : ‖p.2‖ ≠ 1) :
    IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℂ)) (J.prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map id fold : S × ℂ → S × ℂ) p :=
  ((Diffeomorph.refl J S ∞).isLocalDiffeomorph p.1).prodMap
    (Manifold.isLocalDiffeomorphAt_of_analyticAt (analyticAt_fold hp) (deriv_fold_ne_zero hp h))

/-- The map by which the punctured tube is glued to the complement of the slits. -/
def cross (Φ : (S ⊕ S) × ℂ → X) (p : S × ℂ) : X :=
  if 1 < ‖p.2‖ then Φ (.inl p.1, fold p.2) else Φ (.inr p.1, fold p.2)

/-- The crosswise map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_cross {Φ : (S ⊕ S) × ℂ → X} (hΦ : IsTubePair I J Φ) {p : S × ℂ}
    (hp : p.2 ≠ 0) (h : ‖p.2‖ ≠ 1) : IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℂ)) I ∞ (cross Φ) p := by
  have h1 := isLocalDiffeomorphAt_prodMap_fold (J := J) hp h
  have h2 : Continuous fun q : S × ℂ => ‖q.2‖ := continuous_snd.norm
  rcases h.lt_or_gt with h | h
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (h1.comp (g := fun q : S × ℂ => Φ (.inr q.1, q.2)) _ _ (hΦ.isLocalDiffeomorph_inr _)) ?_
    filter_upwards [h2.continuousAt.eventually_lt_const h] with q hq
    rw [cross, if_neg hq.not_gt]
    rfl
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (h1.comp (g := fun q : S × ℂ => Φ (.inl q.1, q.2)) _ _ (hΦ.isLocalDiffeomorph_inl _)) ?_
    filter_upwards [h2.continuousAt.eventually_const_lt h] with q hq
    rw [cross, if_pos hq]
    rfl

/-- The slits are compact. -/
theorem IsTubePair.isCompact_slits [CompactSpace S] {Φ : (S ⊕ S) × ℂ → X}
    (hΦ : IsTubePair I J Φ) : IsCompact (slits Φ) := by
  have h1 : IsCompact slit := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_eq Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const)) fun z hz => ?_
    rw [mem_closedBall_zero_iff, ← Complex.abs_im_eq_norm.2 hz.1]
    exact hz.2
  have h2 : {p : (S ⊕ S) × ℂ | p.2 ∈ slit} = univ ×ˢ slit := by
    ext p
    simp
  rw [slits, h2]
  exact (isCompact_univ.prod h1).image hΦ.isOpenEmbedding.continuous

/-- The crosswise map has values outside the slits. -/
theorem cross_notMem {Φ : (S ⊕ S) × ℂ → X} (hΦ : IsTubePair I J Φ) {p : S × ℂ} (hp : p.2 ≠ 0)
    (h : ‖p.2‖ ≠ 1) : cross Φ p ∉ slits Φ := by
  rw [cross]
  split_ifs <;>
  · rintro ⟨q, hq, hqp⟩
    obtain rfl := hΦ.isOpenEmbedding.injective hqp
    exact h ((fold_mem_slit_iff hp).1 hq)

/-- The crosswise map is injective. -/
theorem injOn_cross {Φ : (S ⊕ S) × ℂ → X} (hΦ : IsTubePair I J Φ) :
    InjOn (cross Φ) {p | p.2 ≠ 0 ∧ ‖p.2‖ ≠ 1} := by
  rintro ⟨s, u⟩ ⟨hu, hu1⟩ ⟨t, v⟩ ⟨hv, hv1⟩ h
  have hi := hΦ.isOpenEmbedding.injective
  have key : fold u = fold v → (1 < ‖u‖ ↔ 1 < ‖v‖) → u = v := by
    intro h1 h2
    refine ((fold_eq_fold_iff hu hv).1 h1).resolve_right fun h3 => ?_
    have h5 : ‖u‖ = ‖v‖⁻¹ := by rw [← norm_inv, ← norm_neg v⁻¹]; exact congrArg norm h3
    rw [h5, one_lt_inv₀ (norm_pos_iff.2 hv)] at h2
    rcases hv1.lt_or_gt with h4 | h4
    · exact (h2.1 h4).not_gt h4
    · exact (h2.2 h4).not_gt h4
  simp only [cross] at h
  split_ifs at h with h1 h2 h2
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hi h)
    exact Prod.ext (Sum.inl_injective h3) (key h4 ⟨fun _ => h2, fun _ => h1⟩)
  · exact absurd (Prod.ext_iff.1 (hi h)).1 Sum.inl_ne_inr
  · exact absurd (Prod.ext_iff.1 (hi h)).1 Sum.inr_ne_inl
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hi h)
    exact Prod.ext (Sum.inr_injective h3) (key h4 ⟨fun h => absurd h h1, fun h => absurd h h2⟩)

omit [TopologicalSpace S] [TopologicalSpace X] in
/-- Every point of the tubes outside the slits is a value of the crosswise map. -/
theorem exists_cross_eq {Φ : (S ⊕ S) × ℂ → X} (q : (S ⊕ S) × ℂ) (hq : Φ q ∉ slits Φ) :
    ∃ p : S × ℂ, p.2 ≠ 0 ∧ ‖p.2‖ ≠ 1 ∧ cross Φ p = Φ q := by
  obtain ⟨u, hu, huq⟩ := exists_fold_eq q.2
  have hu0 : u ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hu)
  have hu1 : ‖u‖ ≠ 1 := fun h => hq (mem_image_of_mem Φ (by
    change q.2 ∈ slit
    rw [← huq]
    exact (fold_mem_slit_iff hu0).2 h))
  have hu2 : 1 < ‖u‖ := lt_of_le_of_ne hu hu1.symm
  obtain ⟨s | s, z⟩ := q
  · exact ⟨(s, u), hu0, hu1, by rw [cross, if_pos hu2]; exact congrArg (fun z => Φ (_, z)) huq⟩
  · have h1 : ‖-u⁻¹‖ < 1 := by rw [norm_neg, norm_inv]; exact inv_lt_one_of_one_lt₀ hu2
    have h2 : -u⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hu0)
    refine ⟨(s, -u⁻¹), h2, h1.ne, ?_⟩
    rw [cross, if_neg h1.not_gt]
    exact congrArg (fun z => Φ (_, z)) (((fold_eq_fold_iff h2 hu0).2 (Or.inr rfl)).trans huq)

/-- Automorphisms whose determinants have the same sign carry an orientation to the same one. -/
private theorem map_map_eq {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ F)
    (x : _root_.Orientation ℝ F ι) (D D' B : F ≃ₗ[ℝ] F) (L : F →ₗ[ℝ] F)
    (hL : ∀ v, L v = B (D' v))
    (h : 0 < LinearMap.det L * LinearMap.det (D : F →ₗ[ℝ] F)) :
    _root_.Orientation.map ι B (_root_.Orientation.map ι D' x) =
      _root_.Orientation.map ι D x := by
  have hm : ∀ (e e' : F ≃ₗ[ℝ] F) (y : _root_.Orientation ℝ F ι),
      _root_.Orientation.map ι (e.trans e') y =
        _root_.Orientation.map ι e' (_root_.Orientation.map ι e y) :=
    fun e e' => Module.Ray.ind ℝ fun _ _ => rfl
  obtain ⟨e, he⟩ : ∃ e : F ≃ₗ[ℝ] F, D.trans e = D'.trans B :=
    ⟨D.symm.trans (D'.trans B), by ext v; simp⟩
  have h1 : LinearMap.det (e : F →ₗ[ℝ] F) * LinearMap.det (D : F →ₗ[ℝ] F) =
      LinearMap.det L := by
    rw [← LinearMap.det_comp]
    congr 1
    ext v
    exact (DFunLike.congr_fun he v).trans (hL v).symm
  have h2 : 0 < LinearMap.det (e : F →ₗ[ℝ] F) := by
    rw [← h1] at h
    by_contra hn
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn))
      (mul_self_nonneg (LinearMap.det (D : F →ₗ[ℝ] F)))]
  have h3 := (_root_.Orientation.map_eq_iff_det_pos (_root_.Orientation.map ι D x) e hι).2 h2
  rw [← hm, he, hm] at h3
  exact h3

/-- The differentials of a family at a point carry the orientation for every value of the parameter
as soon as they do so for one value. -/
private theorem map_eq_of_family {F G M ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace G M] [IsManifold K 1 M] [Fintype ι]
    (hι : Fintype.card ι = Module.finrank ℝ F) (ω₀ : M → _root_.Orientation ℝ F ι)
    (hω : ∀ x, ∀ᶠ y in 𝓝 x, ∃ B : F ≃ₗ[ℝ] F, (∀ v, B v = tangentCoordChange K y x y v) ∧
      _root_.Orientation.map ι B (ω₀ y) = ω₀ x)
    {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod K) K 1 (Function.uncurry f) (t, x₀))
    (D : ℝ → F ≃ₗ[ℝ] F) (hD : ∀ (t : ℝ) (v : F), mfderiv K K (f t) x₀ v = D t v) {t₀ : ℝ}
    (h₀ : _root_.Orientation.map ι (D t₀) (ω₀ x₀) = ω₀ (f t₀ x₀)) (t : ℝ) :
    _root_.Orientation.map ι (D t) (ω₀ x₀) = ω₀ (f t x₀) := by
  have hs : ∀ t₁, ∀ᶠ t in 𝓝 t₁, (_root_.Orientation.map ι (D t) (ω₀ x₀) = ω₀ (f t x₀) ↔
      _root_.Orientation.map ι (D t₁) (ω₀ x₀) = ω₀ (f t₁ x₀)) := by
    intro t₁
    obtain ⟨A, hAc, hA⟩ : ∃ A : ℝ → F →L[ℝ] F, ContinuousAt A t₁ ∧
        ∀ t, f t x₀ ∈ (chartAt G (f t₁ x₀)).source → ∀ v : F,
          A t v = tangentCoordChange K (f t x₀) (f t₁ x₀) (f t x₀) (D t v) := by
      refine ⟨inTangentCoordinates K K (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv K K (f t) x₀) t₁,
        (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf t₁) contMDiffAt_const
          le_rfl).continuousAt, fun t ht v => ?_⟩
      have key := inTangentCoordinates_eq (I := K) (I' := K) (fun _ : ℝ => x₀)
        (fun t => f t x₀) (fun t => mfderiv K K (f t) x₀) (x₀ := t₁) (x := t)
        (mem_chart_source G x₀) ht
      have h8 : tangentCoordChange K x₀ x₀ x₀ v = v :=
        tangentCoordChange_self (mem_extChartAt_source x₀)
      have h9 : inTangentCoordinates K K (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv K K (f t) x₀) t₁ t v =
          tangentCoordChange K (f t x₀) (f t₁ x₀) (f t x₀)
            (mfderiv K K (f t) x₀ (tangentCoordChange K x₀ x₀ x₀ v)) :=
        congrArg (fun L : F →L[ℝ] F => L v) key
      have h10 : tangentCoordChange K (f t x₀) (f t₁ x₀) (f t x₀)
            (mfderiv K K (f t) x₀ (tangentCoordChange K x₀ x₀ x₀ v)) =
          tangentCoordChange K (f t x₀) (f t₁ x₀) (f t x₀) (mfderiv K K (f t) x₀ v) :=
        congrArg (fun u : F => tangentCoordChange K (f t x₀) (f t₁ x₀) (f t x₀)
          (mfderiv K K (f t) x₀ u)) h8
      have h11 : tangentCoordChange K (f t x₀) (f t₁ x₀) (f t x₀) (mfderiv K K (f t) x₀ v) =
          tangentCoordChange K (f t x₀) (f t₁ x₀) (f t x₀) (D t v) :=
        congrArg (fun u : F => tangentCoordChange K (f t x₀) (f t₁ x₀) (f t x₀) u) (hD t v)
      exact h9.trans (h10.trans h11)
    have hc : ContinuousAt (fun t : ℝ => f t x₀) t₁ := by
      have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₁ := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
        (hf t₁).continuousAt h1
    have hA₁ : (A t₁ : F →ₗ[ℝ] F) = (D t₁ : F →ₗ[ℝ] F) := LinearMap.ext fun v =>
      (hA t₁ (mem_chart_source G _) v).trans (tangentCoordChange_self (mem_extChartAt_source _))
    have h1 : ContinuousAt (fun t => (A t).det) t₁ :=
      ContinuousLinearMap.continuous_det.continuousAt.comp hAc
    have h2 : ContinuousAt (fun t => (A t).det * LinearMap.det (D t₁ : F →ₗ[ℝ] F)) t₁ :=
      h1.mul continuousAt_const
    have h3 : 0 < (A t₁).det * LinearMap.det (D t₁ : F →ₗ[ℝ] F) := by
      have h4 : (A t₁).det = LinearMap.det (D t₁ : F →ₗ[ℝ] F) :=
        congrArg (fun L : F →ₗ[ℝ] F => LinearMap.det L) hA₁
      rw [h4]
      exact mul_self_pos.2 (LinearEquiv.isUnit_det' (D t₁)).ne_zero
    have h5 : ∀ᶠ t in 𝓝 t₁, f t x₀ ∈ (chartAt G (f t₁ x₀)).source :=
      hc.eventually ((chartAt G (f t₁ x₀)).open_source.mem_nhds (mem_chart_source G _))
    filter_upwards [h2.eventually_const_lt h3, h5, hc.eventually (hω (f t₁ x₀))] with t ht ht5 ht7
    obtain ⟨B, hB, hBω⟩ := ht7
    have h := map_map_eq hι (ω₀ x₀) (D t₁) (D t) B (A t : F →ₗ[ℝ] F)
      (fun v => (hA t ht5 v).trans (hB _).symm) ht
    rw [← h, ← hBω]
    exact (_root_.Orientation.map ι B).injective.eq_iff.symm
  have hcl : IsClopen {t | _root_.Orientation.map ι (D t) (ω₀ x₀) = ω₀ (f t x₀)} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t₁ h => ?_),
      isOpen_iff_mem_nhds.2 fun t₁ h => ?_⟩
    · filter_upwards [hs t₁] with t ht
      exact fun h' => h (ht.1 h')
    · filter_upwards [hs t₁] with t ht
      exact ht.2 h
  have hu := hcl.eq_univ ⟨t₀, h₀⟩
  have ht : t ∈ {t | _root_.Orientation.map ι (D t) (ω₀ x₀) = ω₀ (f t x₀)} := by
    rw [hu]
    exact mem_univ t
  exact ht

open Manifold in
/-- A jointly `C¹` family of maps which begins with the identity, with bijective differentials at a
point, preserves orientation there. -/
private theorem preservesAt_of_family {F G M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace G M] [IsManifold K 1 M] (o : Manifold.Orientation K M)
    {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod K) K 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv K K (f t) x₀)) (h₀ : f 0 = id) (t : ℝ) :
    o.PreservesAt o (f t) x₀ := by
  have hid : ∀ g : M → M, g = id → ∀ (x : M) (v : F), mfderiv K K g x v = v := by
    rintro _ rfl x v
    have h : mfderiv K K (id : M → M) x = ContinuousLinearMap.id ℝ (TangentSpace K x) :=
      mfderiv_id
    exact congrArg (fun L : F →L[ℝ] F => L v) h
  have hD' : ∀ t, ∃ e : F ≃ₗ[ℝ] F, ∀ v : F, mfderiv K K (f t) x₀ v = e v := fun t => by
    let L : F →L[ℝ] F := mfderiv K K (f t) x₀
    exact ⟨LinearEquiv.ofBijective (L : F →ₗ[ℝ] F) (hbij t), fun v => rfl⟩
  choose D hD using hD'
  have hD0 : D 0 = LinearEquiv.refl ℝ F :=
    LinearEquiv.ext fun v => (hD 0 v).symm.trans (hid _ h₀ x₀ v)
  let ω₀ : M → _root_.Orientation ℝ F (Fin (Module.finrank ℝ F)) := o.toFun
  have hω0 : _root_.Orientation.map _ (D 0) (ω₀ x₀) = ω₀ (f 0 x₀) := by
    rw [hD0, h₀, _root_.Orientation.map_refl]
    rfl
  have h1 := map_eq_of_family (K := K) (Fintype.card_fin _) ω₀ (fun x => by
    filter_upwards [o.locally_const x] with y hy
    obtain ⟨B, hB, hBo⟩ := hy
    exact ⟨B, hB, hBo⟩) hf D hD hω0 t
  exact CarriesOrientation.of_conj (E := F) (E' := F) (D t) (LinearEquiv.refl ℝ F) h1
    (by rw [_root_.Orientation.map_refl]; rfl)
    (Manifold.Orientation.preservesAt_id o (f t x₀))
    fun v => (hid id rfl (f t x₀) (D t v)).trans (hD t v).symm

/-- The product of the identity and a holomorphic map without branching preserves orientation. -/
theorem preservesAt_prodMap_of_analyticAt [FiniteDimensional ℝ E']
    [IsManifold (J.prod 𝓘(ℝ, ℂ)) 1 (S × ℂ)] (o : Manifold.Orientation (J.prod 𝓘(ℝ, ℂ)) (S × ℂ))
    {g : ℂ → ℂ} {p : S × ℂ} (hg : AnalyticAt ℂ g p.2) (h : deriv g p.2 ≠ 0) :
    o.PreservesAt o (Prod.map id g) p := by
  have hc := Complex.exp_log h
  let F : ℝ → ℂ → ℂ := fun t v => v + t * (g v - v) +
    (Complex.exp (t * Complex.log (deriv g p.2)) - 1 - t * (deriv g p.2 - 1)) * (v - p.2)
  have hF : ∀ t, AnalyticAt ℂ (F t) p.2 := fun t => by fun_prop
  have hF' : ∀ t : ℝ, deriv (F t) p.2 = Complex.exp (t * Complex.log (deriv g p.2)) := by
    intro t
    have h1 : HasDerivAt (F t) _ p.2 :=
      ((hasDerivAt_id p.2).add ((hg.differentiableAt.hasDerivAt.sub
        (hasDerivAt_id p.2)).const_mul (t : ℂ))).add
        (((hasDerivAt_id p.2).sub_const p.2).const_mul
          (Complex.exp (t * Complex.log (deriv g p.2)) - 1 - t * (deriv g p.2 - 1)))
    rw [h1.deriv]
    ring
  have hl : ∀ t, IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℂ)) (J.prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map id (F t) : S × ℂ → S × ℂ) p := fun t =>
    ((Diffeomorph.refl J S ∞).isLocalDiffeomorph p.1).prodMap
      (Manifold.isLocalDiffeomorphAt_of_analyticAt (hF t) (by
        rw [hF']
        exact Complex.exp_ne_zero _))
  have h0 : (Prod.map id (F 0) : S × ℂ → S × ℂ) = id := by
    funext q
    simp [F, Prod.map]
  have h1 : (Prod.map id (F 1) : S × ℂ → S × ℂ) = Prod.map id g := by
    funext q
    simp [F, Prod.map, hc]
  rw [← h1]
  refine preservesAt_of_family o (f := fun t => Prod.map id (F t))
    (fun t => ?_) (fun t => (hl t).bijective_mfderiv (by simp)) h0 1
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℂ => F q.1 q.2) (t, p.2) := by
    have h3 : ContDiffAt ℝ 1 g p.2 := hg.contDiffAt.restrict_scalars ℝ
    have h4 : ContDiffAt ℝ 1 (fun q : ℝ × ℂ => g q.2) (t, p.2) :=
      h3.comp (t, p.2) contDiffAt_snd
    have h5 : ContDiffAt ℝ 1 (fun q : ℝ × ℂ => (q.1 : ℂ)) (t, p.2) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    have h6 : ContDiffAt ℝ 1 (fun q : ℝ × ℂ => q.2) (t, p.2) := contDiffAt_snd
    exact (h6.add (h5.mul (h4.sub h6))).add ((((h5.mul contDiffAt_const).cexp.sub
      contDiffAt_const).sub (h5.mul contDiffAt_const)).mul (h6.sub contDiffAt_const))
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (J.prod 𝓘(ℝ, ℂ))) (J.prod 𝓘(ℝ, ℂ)) 1
      (Prod.snd : ℝ × (S × ℂ) → S × ℂ) (t, p) := contMDiffAt_snd
  exact ((contMDiffAt_fst (p := p)).comp (t, p) h3).prodMk (h2.contMDiffAt.comp (t, p)
    (contMDiffAt_fst.prodMk_space ((contMDiffAt_snd (p := p)).comp (t, p) h3)))

/-- The crosswise map preserves orientation. -/
theorem preservesAt_cross [FiniteDimensional ℝ E'] [IsManifold I 1 X]
    [IsManifold (J.prod 𝓘(ℝ, ℂ)) 1 (S × ℂ)] {Φ : (S ⊕ S) × ℂ → X} (hΦ : IsTubePair I J Φ)
    {o : Manifold.Orientation I X} {o' : Manifold.Orientation (J.prod 𝓘(ℝ, ℂ)) (S × ℂ)}
    (hl : o'.Preserves o fun p => Φ (.inl p.1, p.2))
    (hr : o'.Preserves o fun p => Φ (.inr p.1, p.2)) {p : S × ℂ} (hp : p.2 ≠ 0)
    (h : ‖p.2‖ ≠ 1) : o'.PreservesAt o (cross Φ) p := by
  have h1 := preservesAt_prodMap_of_analyticAt o' (analyticAt_fold hp) (deriv_fold_ne_zero hp h)
  have h2 : Continuous fun q : S × ℂ => ‖q.2‖ := continuous_snd.norm
  have h3 := (isLocalDiffeomorphAt_prodMap_fold (J := J) hp h).mdifferentiableAt (by simp)
  rcases h.lt_or_gt with h | h
  · refine ((hr _).comp h1 ((hΦ.isLocalDiffeomorph_inr _).mdifferentiableAt (by simp))
      h3).congr_of_eventuallyEq ?_
    filter_upwards [h2.continuousAt.eventually_lt_const h] with q hq
    rw [cross, if_neg hq.not_gt]
    rfl
  · refine ((hl _).comp h1 ((hΦ.isLocalDiffeomorph_inl _).mdifferentiableAt (by simp))
      h3).congr_of_eventuallyEq ?_
    filter_upwards [h2.continuousAt.eventually_const_lt h] with q hq
    rw [cross, if_pos hq]
    rfl

/-- The punctured tube `B` is glued to the complement `A` of the slits by the crosswise map. -/
structure IsCrossGluing (Φ : (S ⊕ S) × ℂ → X) {A B : Opens X}
    (D : Manifold.OpenGluing B A) : Prop where
  mem_left_iff : ∀ x, x ∈ A ↔ x ∉ slits Φ
  mem_right_iff : ∀ x, x ∈ B ↔ ∃ p : S × ℂ, p.2 ≠ 0 ∧ Φ (.inl p.1, p.2) = x
  mem_iff : ∀ (p : S × ℂ) (hp : Φ (.inl p.1, p.2) ∈ B), ⟨_, hp⟩ ∈ D.U ↔ ‖p.2‖ ≠ 1
  coe_apply : ∀ (p : S × ℂ) (hp : Φ (.inl p.1, p.2) ∈ B), ‖p.2‖ ≠ 1 →
    (D.σ ⟨_, hp⟩ : X) = cross Φ p

/-- The data for the gluing. -/
theorem IsTubePair.exists_isCrossGluing [CompactSpace S] [T2Space X] [Nonempty S]
    {Φ : (S ⊕ S) × ℂ → X} (hΦ : IsTubePair I J Φ) :
    ∃ (A B : Opens X) (D : Manifold.OpenGluing B A),
      IsCrossGluing Φ D ∧ D.IsSmooth I ∞ := by
  let T : S × ℂ → X := fun p => Φ (.inl p.1, p.2)
  have hinv : ∀ p, invFun T (T p) = p := leftInverse_invFun hΦ.injective_inl
  have hTo : IsOpenMap T := hΦ.isLocalDiffeomorph_inl.isOpenMap
  obtain ⟨A, hA'⟩ : ∃ A : Opens X, ∀ x, x ∈ A ↔ x ∉ slits Φ :=
    ⟨⟨_, hΦ.isCompact_slits.isClosed.isOpen_compl⟩, fun x => Iff.rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Opens X, ∀ x, x ∈ B ↔ ∃ p : S × ℂ, p.2 ≠ 0 ∧ T p = x :=
    ⟨⟨_, hTo _ (isOpen_ne_fun continuous_snd continuous_const)⟩, fun x => Iff.rfl⟩
  have hB' : ∀ b : B, ∃ p : S × ℂ, p.2 ≠ 0 ∧ T p = b := fun b => (hB b).1 b.2
  have s₀ : S := Classical.arbitrary S
  have : Nonempty B := ⟨⟨T (s₀, 1), (hB _).2 ⟨_, one_ne_zero, rfl⟩⟩⟩
  have hcA : ∀ p : S × ℂ, p.2 ≠ 0 → ‖p.2‖ ≠ 1 → cross Φ p ∈ A := fun p hp hp1 =>
    (hA' _).2 (cross_notMem hΦ hp hp1)
  have a₀ : A := ⟨_, hcA (s₀, 2) two_ne_zero (by norm_num)⟩
  classical
  let σ : B → A := fun b =>
    if h : cross Φ (invFun T b) ∈ A then ⟨_, h⟩ else a₀
  have hσ : ∀ b : B, ∀ p : S × ℂ, p.2 ≠ 0 → ‖p.2‖ ≠ 1 → T p = b → (σ b : X) = cross Φ p := by
    intro b p hp hp1 h
    have h1 : invFun T b = p := by rw [← h, hinv]
    have h2 : cross Φ (invFun T b) ∈ A := by rw [h1]; exact hcA p hp hp1
    simp only [σ, dif_pos h2, h1]
  have hU : IsOpen {b : B | ‖(invFun T b).2‖ ≠ 1} := by
    have h1 : {b : B | ‖(invFun T b).2‖ ≠ 1} =
        Subtype.val ⁻¹' (T '' {p | ‖p.2‖ ≠ 1}) := by
      ext b
      obtain ⟨p, hp, hpb⟩ := hB' b
      constructor
      · intro h
        exact ⟨_, h, by rw [← hpb, hinv]⟩
      · rintro ⟨q, hq, hqb⟩
        change ‖(invFun T b).2‖ ≠ 1
        rw [← hqb, hinv]
        exact hq
    rw [h1]
    exact (hTo _ (isOpen_ne_fun continuous_snd.norm continuous_const)).preimage
      continuous_subtype_val
  have hpair : ∀ b ∈ {b : B | ‖(invFun T b).2‖ ≠ 1}, ∃ p : S × ℂ, p.2 ≠ 0 ∧ ‖p.2‖ ≠ 1 ∧
      T p = b := fun b hb => by
    obtain ⟨p, hp, hpb⟩ := hB' b
    refine ⟨p, hp, ?_, hpb⟩
    have h : ‖(invFun T b).2‖ ≠ 1 := hb
    rwa [← hpb, hinv] at h
  have hinj : InjOn σ {b : B | ‖(invFun T b).2‖ ≠ 1} := by
    intro b hb c hc h
    obtain ⟨p, hp, hp1, hpb⟩ := hpair b hb
    obtain ⟨q, hq, hq1, hqc⟩ := hpair c hc
    have h1 := congrArg Subtype.val h
    rw [hσ b p hp hp1 hpb, hσ c q hq hq1 hqc] at h1
    obtain rfl := injOn_cross hΦ ⟨hp, hp1⟩ ⟨hq, hq1⟩ h1
    exact Subtype.ext (hpb.symm.trans hqc)
  have hloc : ∀ b ∈ {b : B | ‖(invFun T b).2‖ ≠ 1}, IsLocalDiffeomorphAt I I ∞ σ b := by
    intro b hb
    obtain ⟨p, hp, hp1, hpb⟩ := hpair b hb
    have h1 : IsLocalDiffeomorphAt I I ∞ (fun x => cross Φ (invFun T x)) (b : X) := by
      rw [← hpb]
      exact hΦ.isLocalDiffeomorphAt_comp_invFun (isLocalDiffeomorphAt_cross hΦ hp hp1)
    have h2 : IsLocalDiffeomorphAt I I ∞ (fun b => (σ b : X)) b := by
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Manifold.isLocalDiffeomorph_subtype_val B b).comp (g := fun x => cross Φ (invFun T x))
          _ _ h1) ?_
      filter_upwards [hU.mem_nhds hb] with c hc
      obtain ⟨q, hq, hq1, hqc⟩ := hpair c hc
      rw [hσ c q hq hq1 hqc, comp_apply, ← hqc, hinv]
    exact IsLocalDiffeomorphAt.of_comp_left
      (IsInducing.subtypeVal.continuousAt_iff.2 h2.contMDiffAt.continuousAt)
      (Manifold.isLocalDiffeomorph_subtype_val A _) h2
  obtain ⟨D, hDU, -, hDσ, hD⟩ :=
    Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt ⟨_, hU⟩ σ hinj hloc
  refine ⟨A, B, D, ⟨hA', hB, fun p hp => ?_, fun p hp h => ?_⟩, hD⟩
  · rw [hDU]
    change ‖(invFun T (T p)).2‖ ≠ 1 ↔ _
    rw [hinv]
  · rw [hDσ]
    obtain ⟨q, hq, hqp⟩ := hB' ⟨_, hp⟩
    obtain rfl := hΦ.injective_inl hqp
    exact hσ _ q hq h rfl

/-- The glued space is Hausdorff. -/
theorem IsCrossGluing.t2Space [CompactSpace S] [T2Space X] {Φ : (S ⊕ S) × ℂ → X}
    (hΦ : IsTubePair I J Φ) {A B : Opens X} {D : Manifold.OpenGluing B A}
    (h : IsCrossGluing Φ D) : T2Space D.Space := by
  refine D.t2Space fun b a hb ha => ?_
  obtain ⟨p, hp, hpb⟩ := (h.mem_right_iff b).1 b.2
  have hp1 : ‖p.2‖ = 1 := by
    by_contra h1
    have h2 := (h.mem_iff p (by rw [hpb]; exact b.2)).2 h1
    exact hb (by simpa only [hpb] using h2)
  have hK : IsCompact (Φ '' univ ×ˢ Metric.closedBall 0 2) :=
    (isCompact_univ.prod (isCompact_closedBall 0 2)).image hΦ.isOpenEmbedding.continuous
  have hV : IsOpen ((fun p : S × ℂ => Φ (.inl p.1, p.2)) '' {p | 2⁻¹ < ‖p.2‖ ∧ ‖p.2‖ < 2}) :=
    hΦ.isLocalDiffeomorph_inl.isOpenMap _ ((isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  refine ⟨_, _, hV.preimage continuous_subtype_val,
    hK.isClosed.isOpen_compl.preimage continuous_subtype_val, ⟨p, ?_, hpb⟩, ?_, ?_⟩
  · change 2⁻¹ < ‖p.2‖ ∧ ‖p.2‖ < 2
    rw [hp1]
    norm_num
  · rintro ⟨q, -, hqa⟩
    obtain ⟨p', hp', hp'1, h2⟩ := exists_cross_eq q (hqa ▸ (h.mem_left_iff a).1 a.2)
    have h3 := (h.mem_right_iff _).2 ⟨p', hp', rfl⟩
    have h4 : D.σ ⟨_, h3⟩ = a := Subtype.ext ((h.coe_apply p' h3 hp'1).trans (h2.trans hqa))
    rw [← h4] at ha
    exact ha (D.σ_mem _ ((h.mem_iff p' h3).2 hp'1))
  · rintro ⟨_, hb'⟩ ⟨q, ⟨hq, hq'⟩, rfl⟩ hqU h1
    refine h1 ?_
    rw [h.coe_apply q hb' ((h.mem_iff q hb').1 hqU), cross]
    have h2 : fold q.2 ∈ Metric.closedBall 0 2 := mem_closedBall_zero_iff.2 (norm_fold_le hq hq')
    split_ifs
    · exact ⟨_, ⟨trivial, h2⟩, rfl⟩
    · exact ⟨_, ⟨trivial, h2⟩, rfl⟩

end FurtherProofs.InstantonKnot.Join
