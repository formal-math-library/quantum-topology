/-
A field that runs along the tube and raises the height near the boundary of a piece.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.SurfaceRate
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The field of the tube continued over the manifold

The vectors of a tube against the bisector of a sector make a field near the surface.  It
continues over the manifold so that, pulled back by the map of the piece, it raises the height of
the model near the whole boundary.

* `HandleCalculus.IsSectorTube.exists_rate_radius`: positive rate in a thin tube.
* `HandleCalculus.IsSectorTube.exists_tubeField`: the field.
-/

open Set Function Topology Filter Trisection Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {T : Fin 3 → Set M} {Φ : S × EuclideanSpace ℝ (Fin 2) → M} {c : Fin 3} {k : ℕ}
  {f : EuclideanSpace ℝ (Fin 4) → M}

/-- The rate at which a tangent vector, pulled back by `P`, raises the height of the model. -/
def pullRate (k : ℕ) (P : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞)
    (v : TangentBundle (𝓡 4) M) : ℝ :=
  fderiv ℝ (Model.height k) (P.symm v.proj) (mfderiv (𝓡 4) (𝓡 4) P.symm v.proj v.2)

omit [T2Space M] in
/-- The pulled back rate is continuous over the target. -/
theorem continuousAt_pullRate (P : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞)
    {v : TangentBundle (𝓡 4) M} (hv : v.proj ∈ P.target) : ContinuousAt (pullRate k P) v := by
  have ho : IsOpen (Bundle.TotalSpace.proj ⁻¹' P.target : Set (TangentBundle (𝓡 4) M)) :=
    P.open_target.preimage (FiberBundle.continuous_proj _ _)
  refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hv)
  have h1 : ContinuousOn (fun v : TangentBundle (𝓡 4) M =>
      (tangentBundleModelSpaceHomeomorph (𝓡 4)
        (tangentMapWithin (𝓡 4) (𝓡 4) P.symm P.target v) :
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
      (Bundle.TotalSpace.proj ⁻¹' P.target) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 4)).continuous.comp_continuousOn
      (P.contMDiffOn_invFun.continuousOn_tangentMapWithin (by simp) P.open_target.uniqueMDiffOn)
  refine ((((Model.contDiff_height k).continuous_fderiv (by simp)).comp_continuousOn
    h1.fst).clm_apply h1.snd).congr fun w hw => ?_
  show _ = fderiv ℝ _ _ (mfderivWithin (𝓡 4) (𝓡 4) P.symm P.target w.proj w.2)
  rw [mfderivWithin_of_isOpen P.open_target hw]
  rfl

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The pulled back rate, for a preimage of the vector. -/
theorem pullRate_eq {P : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞}
    (hP : EqOn f P P.source) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ P.source)
    {v w : EuclideanSpace ℝ (Fin 4)} (hw : mfderiv (𝓡 4) (𝓡 4) f x w = v) :
    pullRate k P ⟨f x, v⟩ = fderiv ℝ (Model.height k) x w := by
  have hfP : f =ᶠ[𝓝 x] P := eventually_of_mem (P.open_source.mem_nhds hx) hP
  have hid : (P.symm ∘ P) =ᶠ[𝓝 x] id :=
    eventually_of_mem (P.open_source.mem_nhds hx) fun y hy => P.left_inv hy
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) P.symm (P x) :=
    (P.contMDiffOn_invFun.contMDiffAt
      (P.open_target.mem_nhds (P.map_source hx))).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt (𝓡 4) (𝓡 4) P x :=
    (P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have e := congrArg (fun L => L w)
    ((mfderiv_comp x hd hd').symm.trans (hid.mfderiv_eq.trans mfderiv_id))
  simp only [pullRate]
  rw [← hw, hfP.mfderiv_eq, hP hx]
  simp only [show P.symm (P x) = x from P.left_inv hx]
  exact congrArg (fderiv ℝ (Model.height k) x) e

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- Off the surface every vector at a point of the piece has exactly one preimage. -/
theorem IsPieceMap.bijective_mfderiv (hf : IsPieceMap T c k f) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ model k \ f ⁻¹' ⋂ c', T c') : Bijective (mfderiv (𝓡 4) (𝓡 4) f x) :=
  (hf.isLocalDiffeomorphOn ⟨x, hx⟩).bijective_mfderiv (by simp)

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The inverse of a tube is smooth on its range. -/
theorem IsSectorTube.contMDiffOn_symm (h : IsSectorTube T Φ) [Nonempty S] :
    ContMDiffOn (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ (h.isOpenEmbedding.toOpenPartialHomeomorph Φ).symm
      (range Φ) := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨Θ, hz, he⟩ := h.isLocalDiffeomorph z
  have hΘ : Φ z ∈ Θ.target := by rw [he hz]; exact Θ.map_source hz
  refine ((Θ.contMDiffOn_invFun.contMDiffAt (Θ.open_target.mem_nhds hΘ)).congr_of_eventuallyEq
    ?_).contMDiffWithinAt
  filter_upwards [Θ.open_target.mem_nhds hΘ] with p hp
  have h1 : Φ (Θ.symm p) = p := (he (Θ.map_target hp)).trans (Θ.right_inv hp)
  conv_lhs => rw [← h1]
  exact h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv

omit [CompactSpace S] [T2Space M] in
/-- The vectors of the tube make a smooth map to the tangent bundle. -/
theorem IsSectorTube.contMDiff_tubeVector (h : IsSectorTube T Φ) (c : Fin 3) :
    ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 4).tangent ∞
      fun z => (⟨Φ z, tubeVector Φ c z⟩ : TangentBundle (𝓡 4) M) := by
  have h1 : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2).tangent ∞ fun z : S × EuclideanSpace ℝ (Fin 2) =>
      (⟨z.1, 0⟩ : TangentBundle (𝓡 2) S) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 2) : S → Type _)).comp contMDiff_fst
  have hc : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ fun x : EuclideanSpace ℝ (Fin 2) =>
      (⟨x, outward c⟩ : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :=
    fun x => contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have h2 : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2).tangent ∞ fun z : S × EuclideanSpace ℝ (Fin 2) =>
      (⟨z.2, outward c⟩ : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :=
    hc.comp contMDiff_snd
  exact ((h.isLocalDiffeomorph.contMDiff (n := ∞)).contMDiff_tangentMap le_rfl).comp
    ((contMDiff_equivTangentBundleProd_symm (I := 𝓡 2) (M := S) (I' := 𝓡 2)
      (M' := EuclideanSpace ℝ (Fin 2)) (n := ∞)).comp (h1.prodMk h2))

omit [T2Space M] in
/-- **Positive rate in a thin tube**, at every point of the piece off the surface. -/
theorem IsSectorTube.exists_rate_radius (h : IsSectorTube T Φ) (hf : IsPieceMap T c k f) :
    ∃ R > 0, ∀ q ∈ model k \ f ⁻¹' ⋂ c', T c', ∀ z : S × EuclideanSpace ℝ (Fin 2), ‖z.2‖ ≤ R →
      f q = Φ z → ∀ w, mfderiv (𝓡 4) (𝓡 4) f q w = tubeVector Φ c z →
        0 < fderiv ℝ (Model.height k) q w := by
  choose V hV m hm hrate using h.exists_surface_rate hf
  obtain ⟨u, v, -, hvo, hu, h0, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 2))))
    (isOpen_iUnion fun y : S => isOpen_interior (s := V y)) (fun z hz => by
      obtain ⟨y, w⟩ := z
      obtain rfl : w = 0 := hz.2
      exact mem_iUnion.2 ⟨y, mem_interior_iff_mem_nhds.2 (hV y)⟩)
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hvo.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨R, hR, fun q hq z hz hqz w hw => ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.1 (huv ⟨hu (mem_univ z.1), hball (by simpa using hz)⟩)
  have : Nonempty S := ⟨y⟩
  obtain ⟨P, hqP, hP⟩ := hf.isLocalDiffeomorphOn ⟨q, hq⟩
  set E := h.isOpenEmbedding.toOpenPartialHomeomorph Φ
  have hEq : E.symm (f q) = z := by
    rw [hqz]; exact h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hfc : ContinuousAt f q :=
    ((hf.isLocalDiffeomorphOn ⟨q, hq⟩).contMDiffAt).continuousAt
  have hEc : ContinuousAt (fun x => E.symm (f x)) q :=
    (E.continuousAt_symm (show f q ∈ E.target by
      rw [show E.target = range Φ by simp [E]]; exact ⟨z, hqz.symm⟩)).comp hfc
  have hnear : ∀ᶠ x in 𝓝 q, x ∈ P.source ∧ E.symm (f x) ∈ interior (V y) ∧ f x ∈ range Φ :=
    (P.open_source.eventually_mem hqP).and
      ((hEc.eventually_mem (isOpen_interior.mem_nhds (hEq.symm ▸ hy))).and
        (hfc.eventually_mem (h.isOpenEmbedding.isOpen_range.mem_nhds ⟨z, hqz.symm⟩)))
  let ρ := fun x => pullRate k P
    (⟨Φ (E.symm (f x)), tubeVector Φ c (E.symm (f x))⟩ : TangentBundle (𝓡 4) M)
  have hρc : ContinuousAt ρ q :=
    ContinuousAt.comp (continuousAt_pullRate P (by
      show Φ (E.symm (f q)) ∈ P.target
      rw [hEq, ← hqz, hP hqP]; exact P.map_source hqP))
      ((h.contMDiff_tubeVector c).continuous.continuousAt.comp hEc)
  have hge : m y ≤ ρ q := by
    have : (𝓝[interior (model k)] q).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (Model.subset_closure_interior k hq.1)
    refine ge_of_tendsto (hρc.mono_left (nhdsWithin_le_nhds (s := interior (model k)))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with x hx ⟨hxP, hxV, ⟨z', hz'⟩⟩
    have hz'' : E.symm (f x) = z' := by
      rw [← hz']; exact h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
    obtain ⟨w', hw', hge'⟩ := hrate y x hx _ (interior_subset hxV) (by rw [hz'', hz'])
    show m y ≤ pullRate k P ⟨Φ (E.symm (f x)), _⟩
    rw [hz'', hz']
    exact hge'.trans_eq (pullRate_eq hP hxP (hw'.trans (by rw [hz'']))).symm
  have e : ρ q = fderiv ℝ (Model.height k) q w := by
    show pullRate k P ⟨Φ (E.symm (f q)), _⟩ = _
    rw [hEq, ← hqz]
    exact pullRate_eq hP hqP hw
  rw [← e]
  exact (hm y).trans_le hge

/-- **The field.**  It is the vector of the tube near the surface and raises the height of the
model near its boundary. -/
theorem IsSectorTube.exists_tubeField [CompactSpace M] (h : IsSectorTube T Φ)
    (hf : IsPieceMap T c k f) :
    ∃ r > 0, ∃ X : M → EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) M)) ∧
      (∀ z : S × EuclideanSpace ℝ (Fin 2), ‖z.2‖ ≤ r → X (Φ z) = tubeVector Φ c z) ∧
      ∃ η > 0, ∀ q ∈ model k \ f ⁻¹' ⋂ c', T c', -η ≤ Model.height k q →
        ∀ w, mfderiv (𝓡 4) (𝓡 4) f q w = X (f q) → 0 < fderiv ℝ (Model.height k) q w := by
  obtain ⟨R, hR, hrate⟩ := h.exists_rate_radius hf
  set r := R / 2
  have hr : 0 < r := half_pos hR
  set B := Φ '' (univ ×ˢ closedBall 0 r) with hB
  have hBc : IsClosed B :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image h.isOpenEmbedding.continuous).isClosed
  set U := Φ '' (univ ×ˢ ball 0 R)
  have hUo : IsOpen U := h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  set Z := {q | q ∈ model k ∧ Model.height k q = 0}
  have hZ : IsCompact Z :=
    (Model.isCompact_model k).inter_right (isClosed_eq (Model.continuous_height k) continuous_const)
  let t : ∀ p : M, Set (TangentSpace (𝓡 4) p) := fun p => {v |
    (∀ z : S × EuclideanSpace ℝ (Fin 2), ‖z.2‖ ≤ r → Φ z = p →
      (v : EuclideanSpace ℝ (Fin 4)) = tubeVector Φ c z) ∧
    ∀ q ∈ model k \ f ⁻¹' ⋂ c', T c', Model.height k q = 0 → f q = p →
      ∀ w, mfderiv (𝓡 4) (𝓡 4) f q w = (v : EuclideanSpace ℝ (Fin 4)) →
        0 < fderiv ℝ (Model.height k) q w}
  have ht : ∀ p, Convex ℝ (t p) := fun p v₁ ⟨h1, h2⟩ v₂ ⟨g1, g2⟩ a b ha hb hab => by
    refine ⟨fun z hz hzp => ?_, fun q hq hq0 hqp w hw => ?_⟩
    · rw [show v₁ = tubeVector Φ c z from h1 z hz hzp,
        show v₂ = tubeVector Φ c z from g1 z hz hzp]
      exact Convex.combo_self hab _
    · obtain ⟨w₁, hw₁⟩ : ∃ w₁ : EuclideanSpace ℝ (Fin 4), mfderiv (𝓡 4) (𝓡 4) f q w₁ = v₁ :=
        (hf.bijective_mfderiv hq).2 v₁
      obtain ⟨w₂, hw₂⟩ : ∃ w₂ : EuclideanSpace ℝ (Fin 4), mfderiv (𝓡 4) (𝓡 4) f q w₂ = v₂ :=
        (hf.bijective_mfderiv hq).2 v₂
      let A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 4) (𝓡 4) f q
      have e : w = a • w₁ + b • w₂ := (hf.bijective_mfderiv hq).1 (show A w = A _ from hw.trans (by
        rw [map_add, map_smul, map_smul, show A w₁ = v₁ from hw₁, show A w₂ = v₂ from hw₂]; rfl))
      have p1 := h2 q hq hq0 hqp w₁ hw₁
      have p2 := g2 q hq hq0 hqp w₂ hw₂
      rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab; subst hab; simpa using p2
      · have := mul_pos ha p1; nlinarith [mul_nonneg hb p2.le]
  have hloc : ∀ p₀ : M, ∃ W ∈ 𝓝 p₀, ∃ σ : (p : M) → TangentSpace (𝓡 4) p,
      (ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p, σ p⟩ : TangentBundle (𝓡 4) M)) W) ∧
      ∀ p ∈ W, σ p ∈ t p := by
    intro p₀
    by_cases hp₀ : p₀ ∈ U
    · obtain ⟨z₀, hz₀, hz₀e⟩ := hp₀
      have : Nonempty S := ⟨z₀.1⟩
      set E := h.isOpenEmbedding.toOpenPartialHomeomorph Φ
      refine ⟨U, hUo.mem_nhds ⟨z₀, hz₀, hz₀e⟩, fun p => tubeVector Φ c (E.symm p), ?_, ?_⟩
      · refine ((h.contMDiff_tubeVector c).comp_contMDiffOn
          (h.contMDiffOn_symm.mono (image_subset_range _ _))).congr ?_
        rintro _ ⟨z, -, rfl⟩
        show (⟨Φ z, tubeVector Φ c (E.symm (Φ z))⟩ : TangentBundle (𝓡 4) M) = ⟨Φ (E.symm (Φ z)), _⟩
        rw [h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
        show tubeVector Φ c (E.symm (Φ z)) ∈ t (Φ z)
        rw [h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
        exact ⟨fun z' _ e => by rw [h.isOpenEmbedding.injective e],
          fun q hq _ hqz => hrate q hq z (mem_ball_zero_iff.1 hz).le hqz⟩
    have hpB : p₀ ∉ B := fun hmem => hp₀ (image_mono
      (prod_mono_right (closedBall_subset_ball (half_lt_self hR))) hmem)
    by_cases hex : ∃ q ∈ Z, f q = p₀
    · obtain ⟨q₀, ⟨hqm, hq0⟩, rfl⟩ := hex
      have hqT : q₀ ∉ f ⁻¹' ⋂ c', T c' := fun hc => by
        obtain ⟨z, ⟨-, hz⟩, e⟩ := h.iInter_eq.subset hc
        exact hp₀ ⟨z, ⟨mem_univ _, by rw [mem_singleton_iff.1 hz]; exact mem_ball_self hR⟩, e⟩
      obtain ⟨P, hqP, hP⟩ := hf.isLocalDiffeomorphOn ⟨q₀, hqm, hqT⟩
      obtain ⟨w₀, hw₀⟩ : ∃ w, 0 < fderiv ℝ (Model.height k) q₀ w := by
        obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4)) |>.elim fun _ _ =>
          not_forall.1 fun hall : ∀ w, fderiv ℝ (Model.height k) q₀ w = 0 =>
            Model.fderiv_height_ne_zero hq0 (ContinuousLinearMap.ext hall)
        rcases lt_or_gt_of_ne hw with h' | h'
        · exact ⟨-w, by rw [map_neg]; linarith⟩
        · exact ⟨w, h'⟩
      set O := P.source ∩ {x | 0 < fderiv ℝ (Model.height k) x w₀}
      have hO : IsOpen O := P.open_source.inter (isOpen_lt continuous_const
        (((Model.contDiff_height k).continuous_fderiv (by simp)).clm_apply continuous_const))
      have hfar : IsClosed (f '' (Z \ O)) :=
        ((hZ.diff hO).image_of_continuousOn (hf.continuousOn.mono fun x hx => hx.1.1)).isClosed
      have hnot : f q₀ ∉ f '' (Z \ O) := by
        rintro ⟨q, ⟨⟨hq1, -⟩, hqO⟩, e⟩
        exact hqO (hf.injOn hq1 hqm e ▸ ⟨hqP, hw₀⟩)
      refine ⟨(P '' O \ B) \ f '' (Z \ O), ?_, fun p => mfderiv (𝓡 4) (𝓡 4) P (P.symm p) w₀, ?_, ?_⟩
      · refine ((((P.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO inter_subset_left).sdiff
          hBc).sdiff hfar)).mem_nhds ⟨⟨⟨q₀, ⟨hqP, hw₀⟩, (hP hqP).symm⟩, hpB⟩, hnot⟩
      · have hw₀s : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
            (⟨x, w₀⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
          fun x => contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
        have h1 : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun p => (⟨P.symm p, w₀⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) P.target :=
          hw₀s.comp_contMDiffOn P.contMDiffOn_invFun
        refine (((P.contMDiffOn_toFun.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
          P.open_source.uniqueMDiffOn).comp h1 fun p hp => P.map_target hp).mono ?_).congr ?_
        · rintro _ ⟨⟨⟨x, hx, rfl⟩, -⟩, -⟩; exact P.map_source hx.1
        · rintro _ ⟨⟨⟨x, hx, rfl⟩, -⟩, -⟩
          show (⟨P x, mfderiv (𝓡 4) (𝓡 4) P (P.symm (P x)) w₀⟩ : TangentBundle (𝓡 4) M) =
            ⟨P (P.symm (P x)),
            mfderivWithin (𝓡 4) (𝓡 4) P P.source (P.symm (P x)) w₀⟩
          rw [show P.symm (P x) = x from P.left_inv hx.1, mfderivWithin_of_isOpen P.open_source hx.1]
      · rintro p ⟨⟨-, hpB'⟩, hpfar⟩
        refine ⟨fun z hz e => absurd ⟨z, ⟨mem_univ _, by simpa using hz⟩, e⟩ hpB',
          fun q hq hqZ hqp w hw => ?_⟩
        have hqO : q ∈ O := not_not.1 fun hn => hpfar ⟨q, ⟨⟨hq.1, hqZ⟩, hn⟩, hqp⟩
        have hfP : f =ᶠ[𝓝 q] P := eventually_of_mem (P.open_source.mem_nhds hqO.1) hP
        have hsymm : P.symm p = q := by rw [← hqp, hP hqO.1]; exact P.left_inv hqO.1
        have : w = w₀ := (hf.bijective_mfderiv hq).1 (hw.trans (by
          show mfderiv (𝓡 4) (𝓡 4) P (P.symm p) w₀ = _
          rw [hsymm, hfP.mfderiv_eq]; rfl))
        rw [this]; exact hqO.2
    · refine ⟨(B ∪ f '' Z)ᶜ, (hBc.union (hZ.image_of_continuousOn
        (hf.continuousOn.mono fun x hx => hx.1)).isClosed).isOpen_compl.mem_nhds ?_, fun _ => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 4) : M → Type _)).contMDiffOn, ?_⟩
      · rintro (hb | ⟨q, hq, e⟩)
        · exact hpB hb
        · exact hex ⟨q, hq, e⟩
      · intro p hp
        exact ⟨fun z hz e => absurd (Or.inl ⟨z, ⟨mem_univ _, by simpa using hz⟩, e⟩) hp,
          fun q hq hq0 e => absurd (Or.inr ⟨q, ⟨hq.1, hq0⟩, e⟩) hp⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 4)
    (F_fiber := EuclideanSpace ℝ (Fin 4))
    (TangentSpace (𝓡 4) : M → Type _) t ht hloc
  refine ⟨r, hr, fun p => s p, s.contMDiff, fun z hz => (hs (Φ z)).1 z hz rfl, ?_⟩
  set Good := {x | x ∈ model k \ f ⁻¹' ⋂ c', T c' →
    ∀ w, mfderiv (𝓡 4) (𝓡 4) f x w = (s (f x) : EuclideanSpace ℝ (Fin 4)) →
      0 < fderiv ℝ (Model.height k) x w}
  have hZgood : ∀ q ∈ Z, q ∈ interior Good := fun q ⟨hqm, hq0⟩ => by
    rw [mem_interior_iff_mem_nhds]
    by_cases hqT : f q ∈ ⋂ c', T c'
    · obtain ⟨⟨y, w₀⟩, ⟨-, hw₀⟩, e⟩ := h.iInter_eq.subset hqT
      obtain rfl : w₀ = 0 := hw₀
      have hev : ∀ᶠ x in 𝓝[model k] q, f x ∈ Φ '' (univ ×ˢ ball 0 r) :=
        (hf.continuousOn q hqm).eventually_mem
          ((h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)).mem_nhds
            ⟨(y, 0), ⟨mem_univ _, mem_ball_self hr⟩, e⟩)
      filter_upwards [eventually_nhdsWithin_iff.1 hev] with x hx hxN w hw
      obtain ⟨z, ⟨-, hz⟩, hzx⟩ := hx hxN.1
      refine hrate x hxN z ?_ hzx.symm w (hw.trans ?_)
      · linarith [mem_ball_zero_iff.1 hz, show r ≤ R from half_le_self hR.le]
      · rw [← hzx]; exact (hs (Φ z)).1 z (mem_ball_zero_iff.1 hz).le rfl
    · obtain ⟨P, hqP, hP⟩ := hf.isLocalDiffeomorphOn ⟨q, hqm, hqT⟩
      have hfc : ContinuousAt f q :=
        ((hf.isLocalDiffeomorphOn ⟨q, hqm, hqT⟩).contMDiffAt).continuousAt
      obtain ⟨w, hw⟩ := (hf.bijective_mfderiv ⟨hqm, hqT⟩).2 (s (f q))
      have hpos : 0 < pullRate k P ⟨f q, s (f q)⟩ := by
        rw [pullRate_eq hP hqP hw]; exact (hs (f q)).2 q ⟨hqm, hqT⟩ hq0 rfl w hw
      have hcont : ContinuousAt (fun x => pullRate k P ⟨f x, s (f x)⟩) q :=
        ContinuousAt.comp (g := pullRate k P)
          (f := fun x => (⟨f x, s (f x)⟩ : TangentBundle (𝓡 4) M))
          (continuousAt_pullRate P (show f q ∈ P.target from hP hqP ▸ P.map_source hqP))
          (s.contMDiff.continuous.continuousAt.comp hfc)
      filter_upwards [P.open_source.mem_nhds hqP, hcont.eventually_const_lt hpos]
        with x hxP hx _ w hw
      rwa [pullRate_eq hP hxP hw] at hx
  obtain ⟨a, ha, hle⟩ := (((Model.isCompact_model k).diff isOpen_interior) :
      IsCompact (model k \ interior Good)).exists_forall_le'
    (f := fun q => -Model.height k q) (a := 0) (Model.continuous_height k).neg.continuousOn
    fun q hq => neg_pos.2 ((Model.mem_model_iff.1 hq.1).lt_of_ne fun h0 =>
      hq.2 (hZgood q ⟨hq.1, h0⟩))
  refine ⟨a / 2, half_pos ha, fun q hq hqa => ?_⟩
  have : q ∈ interior Good := not_not.1 fun hn => by linarith [hle q ⟨hq.1, hn⟩]
  exact interior_subset this hq


end HandleCalculus
