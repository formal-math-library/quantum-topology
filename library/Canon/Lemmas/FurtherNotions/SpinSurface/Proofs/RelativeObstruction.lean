/-
The values of a generalised spin structure on the meridians of a surgery, as an obstruction.
-/
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.RimFrames

/-!
# The relative obstruction of a generalised spin structure

Let `M` be the result of surgery on a framed link in the 3-sphere and the boundary of the
2-handlebody `W` of the link.  The obstruction to extending a generalised spin structure `σ` of `M`
over `W` has one coefficient for each cocore, a disc with rim in `M`: the value of `σ` on frames of
`M` over the rim that extend over the disc, behind a vector that points out of `W`.

The coefficient of the `i`-th cocore is the value of `σ` on the meridian of the `i`-th component of
the link, in the sense of `Manifold.GeneralisedSpinStructure.IsMeridianValue`, where `σ` is compared
with the structure of the sphere.  The structure `σ` extends over `W` if and only if all
coefficients are trivial.

## Main definition

* `FurtherNotions.SpinSurface.IsFramedCocore`: frames over a cocore that consist over the rim of a first
  vector and of frames of the boundary.

## Main results

* `FurtherNotions.SpinSurface.isMeridianValue_iff_isFramedCocore`: the values on the meridians are the
  coefficients of the cocores.
* `FurtherNotions.SpinSurface.exists_extension_iff`: the structures with trivial values on all meridians
  are those that extend over the handlebody.
-/

open scoped Manifold ContDiff
open Metric Module Manifold Set Topology TopologicalSpace FundamentalGroup
open Circle (toClosedBall nullhomotopic_of_extends_closedBall)

noncomputable section

namespace FurtherNotions.SpinSurface

open OrientedFrameBundle

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The differential of the inclusion of an open subset is injective. -/
theorem injective_tangentMap_coe (V : Opens W) :
    Function.Injective (tangentMap (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : V → W)) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  obtain rfl : x = y := Subtype.ext (congrArg Bundle.TotalSpace.proj h)
  have h1 := congrArg (fun t : TangentBundle (𝓡∂ 4) W => (t.2 : EuclideanSpace ℝ (Fin 4))) h
  change mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : V → W) x v =
    mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : V → W) x w at h1
  rw [mfderiv_opens_subtype_val] at h1
  exact congrArg _ h1

section Curves

variable [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {j : M → W}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

/-- The rim of the cocore of a handle, directed by the isometry `ε`, moves in the boundary inside
the handle. -/
theorem exists_rimHomotopy (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (hj : o.IsBoundary j oW)
    (i : Fin m) (ε : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ H : C(Circle × unitInterval, M),
      ∀ z : Circle × unitInterval, j (H z) = η i (((z.2 / 2 : ℝ) : ℂ), ε z.1) := by
  have h1 : ∀ z : Circle × unitInterval, ‖((z.2 / 2 : ℝ) : ℂ)‖ ≤ 1 := fun z => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [z.2.2.1])]
    linarith [z.2.2.2]
  have h2 : ∀ z : Circle × unitInterval, ‖ε z.1‖ = 1 := fun z => by
    rw [ε.norm_map, Circle.norm_coe]
  have hr : ∀ z : Circle × unitInterval, η i (((z.2 / 2 : ℝ) : ℂ), ε z.1) ∈ range j := fun z => by
    rw [hj.2.2.1]
    exact mem_boundary_handle hW i (h1 z) (h2 z)
  choose H hH using hr
  refine ⟨⟨H, hj.2.1.isInducing.continuous_iff.2 (Continuous.congr ?_ fun z => (hH z).symm)⟩, hH⟩
  refine ((isHandleMaps hW).continuousOn_handle i).comp_continuous ?_ fun z =>
    ⟨mem_closedBall_zero_iff.2 (h1 z), mem_closedBall_zero_iff.2 (h2 z).le⟩
  exact (Complex.continuous_ofReal.comp (by fun_prop)).prodMk
    (ε.continuous.comp (continuous_subtype_val.comp continuous_fst))

/-- Off the cocores the rim, moved into the handle, is homotopic to the positive meridian. -/
theorem exists_meridianHomotopy (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) (i : Fin m) {ε : ℂ ≃ₗᵢ[ℝ] ℂ}
    (hε : ∀ z : Circle, T.positiveMeridian i z = T i (0, 2 * ε z)) :
    ∃ H : C(Circle × unitInterval, M), (∀ z, j (H z) ∉ cocores η) ∧
      (∀ z, j (H (z, 0)) = η i (1 / 2, ε z)) ∧ ∀ z, H (z, 1) = g (T.positiveMeridian i z) := by
  have hcl := isClosed_cocores hW
  have hjb := hj.isBoundary
  let V : Opens M := ⟨j ⁻¹' (cocores η)ᶜ, hcl.isOpen_compl.preimage hjb.1.continuous⟩
  let f : Circle × unitInterval → EuclideanSpace ℝ (Fin 4) := fun z =>
    max 1 (2 - 2 * (z.2 : ℝ)) •
      (T i (0, ((max 1 (2 * (z.2 : ℝ)) : ℝ) : ℂ) * ε z.1) : EuclideanSpace ℝ (Fin 4))
  have hf : Continuous f := by
    have h1 : Continuous fun z : Circle × unitInterval => max 1 (2 - 2 * (z.2 : ℝ)) := by fun_prop
    refine h1.smul (continuous_subtype_val.comp
      ((T.contMDiff i).continuous.comp (continuous_const.prodMk (Continuous.mul ?_ ?_))))
    · exact Complex.continuous_ofReal.comp (by fun_prop)
    · exact ε.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hn : ∀ (r : ℝ) (z : Circle), 0 ≤ r → ‖(r : ℂ) * ε z‖ = r := fun r z hr => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, ε.norm_map, Circle.norm_coe, mul_one]
  have hfs : ∀ z, f z ∈ shell T := fun z => by
    rcases le_total (2 * (z.2 : ℝ)) 1 with h | h
    · refine Or.inr ⟨i, 0, _, max 1 (2 - 2 * (z.2 : ℝ)), ?_, le_max_left _ _, rfl⟩
      rw [max_eq_left h, hn _ _ zero_le_one]
    · refine Or.inl ⟨T i (0, ((max 1 (2 * (z.2 : ℝ)) : ℝ) : ℂ) * ε z.1),
        T.apply_mem_exterior_iff.2 ?_, ?_⟩
      · rw [hn _ _ (zero_le_one.trans (le_max_left _ _))]
        exact le_max_left _ _
      · show _ = f z
        simp only [f]
        rw [max_eq_left (by linarith : 2 - 2 * (z.2 : ℝ) ≤ 1), one_smul]
  obtain ⟨F, hF⟩ := exists_lift_shell (V := V) hW hjb rfl hf hfs
  refine ⟨⟨fun z => F z, continuous_subtype_val.comp F.continuous⟩, fun z => (F z).2, fun z => ?_,
    fun z => ?_⟩
  · have hq : ((1 / 2 : ℂ), ε z) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
      constructor
      · rw [mem_closedBall_zero_iff]
        norm_num
      · rw [mem_closedBall_zero_iff, ε.norm_map, Circle.norm_coe]
    refine injOn_coneMap hW (F (z, 0)).2 ?_ ?_
    · exact fun h => by simpa using (handle_mem_cocores_iff hW hq).1 h
    · refine (hF (z, 0)).trans ?_
      rw [coneMap_handle hW i hq]
      have ha : Complex.arg (1 / 2 : ℂ) = 0 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.arg_ofReal_of_nonneg (by norm_num)
      show f (z, 0) = ‖(1 / 2 : ℂ)‖⁻¹ •
        (T i (Complex.arg (1 / 2 : ℂ), ε z) : EuclideanSpace ℝ (Fin 4))
      rw [ha]
      simp [f]
  · refine hjb.2.1.injective (injOn_coneMap hW (F (z, 1)).2 ?_ ?_)
    · rw [hj.apply_eq _ (notMem_of_mem_exterior_scale (positiveMeridian_mem_exterior T i z))]
      exact ball_notMem_cocores hW (sphere_subset_closedBall (T.positiveMeridian i z).2)
    · refine (hF (z, 1)).trans ?_
      rw [hj.apply_eq _ (notMem_of_mem_exterior_scale (positiveMeridian_mem_exterior T i z)),
        coneMap_ball hW (sphere_subset_closedBall (T.positiveMeridian i z).2), hε]
      simp [f]

/-- **Frames that extend over a cocore.**  Frames over the rim of a cocore that extend over the
cocore are moved into the handle.  There they are trivial for every spin structure of the complement
of the cocores. -/
theorem apply_eq_one_of_cocoreFrames (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (i : Fin m)
    (ε : ℂ ≃ₗᵢ[ℝ] ℂ) {A : Opens W} [ConnectedSpace A] (hA : (A : Set W) = (cocores η)ᶜ)
    {q : OrientedFrameBundle (oW.restrictOpens A)} (s : SpinStructureB (oW.restrictOpens A) q)
    {Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW)} (hΔ : ∀ w, (Δ w).1.1 = η i (0, ε w))
    {K : C(Circle × unitInterval, OrientedFrameBundle oW)}
    (hK : ∀ z, (K z).1.1 = η i (((z.2 / 2 : ℝ) : ℂ), ε z.1))
    {k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))}
    (hK0 : ∀ z l, l ≠ k → (K (z, 0)).1.2 l = (Δ (toClosedBall z)).1.2 l)
    {γ : C(Circle, OrientedFrameBundle (oW.restrictOpens A))}
    (hγ : ∀ z, openFrames oW A (γ z) = K (z, 1))
    {a : FundamentalGroup (OrientedFrameBundle (oW.restrictOpens A)) q}
    (ha : RepresentsLoop a γ) : s.1 a = 1 := by
  have h := isHandleMaps hW
  let B : Opens W := ⟨η i '' (ball 0 1 ×ˢ (closedBall 0 1 ∩ univ)),
    isOpen_image_prod h i isOpen_ball subset_rfl isOpen_univ⟩
  let N : Opens W := ⟨η i '' ((ball 0 1 \ {0}) ×ˢ (closedBall 0 1 ∩ univ)),
    isOpen_image_prod h i (isOpen_ball.sdiff isClosed_singleton) sdiff_subset isOpen_univ⟩
  have hB : ∀ x, x ∈ B ↔ x ∈ η i '' (ball 0 1 ×ˢ closedBall 0 1) := fun x => by
    rw [← inter_univ (closedBall (0 : ℂ) 1)]
    rfl
  have hN : ∀ x, x ∈ N ↔ x ∈ η i '' ((ball 0 1 \ {0}) ×ˢ closedBall 0 1) := fun x => by
    rw [← inter_univ (closedBall (0 : ℂ) 1)]
    rfl
  have hNB : N ≤ B := image_mono (prod_mono sdiff_subset subset_rfl)
  have hNA : N ≤ A := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := (hN x).1 hx
    show η i w ∈ (A : Set W)
    rw [hA]
    exact fun hc => hw.1.2 ((handle_mem_cocores_iff hW
      ⟨ball_subset_closedBall hw.1.1, hw.2⟩).1 hc)
  have : ContractibleSpace B := contractibleSpace_handle h i hB
  have hNc : PathConnectedSpace N := isPathConnected_iff_pathConnectedSpace.1 (by
    rw [show (N : Set W) = _ from Set.ext hN]
    refine isPathConnected_image_handle h i
      (prod_mono (sdiff_subset.trans ball_subset_closedBall) subset_rfl) (IsPathConnected.prod ?_
        ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩))
    convert isPathConnected_norm_preimage (R := Ioo 0 1)
      ((convex_Ioo 0 1).isPathConnected ⟨1 / 2, by norm_num⟩) (fun r hr => hr.1) using 1
    ext w
    simp [and_comm])
  -- the frames over the handle
  have hε : ∀ w : closedBall (0 : ℂ) 1, ε w ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [mem_closedBall_zero_iff, ε.norm_map]
    exact mem_closedBall_zero_iff.1 w.2
  obtain ⟨ΔB, hΔB⟩ := exists_openFrames_eq (V := B) Δ fun w => by
    rw [hΔ, hB]
    exact ⟨_, ⟨by simp, hε w⟩, rfl⟩
  obtain ⟨KB, hKB⟩ := exists_openFrames_eq (V := B) K fun z => by
    rw [hK, hB]
    refine ⟨_, ⟨mem_ball_zero_iff.2 ?_, hε (toClosedBall z.1)⟩, rfl⟩
    show ‖((z.2 / 2 : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [z.2.2.1])]
    linarith [z.2.2.2]
  have hK1 : ∀ z, (K (z, 1)).1.1 = η i (1 / 2, ε z) := fun z => by
    rw [hK]
    simp
  have hmem : ∀ w : closedBall (0 : ℂ) 1, η i (1 / 2, ε w) ∈ N := fun w => by
    rw [hN]
    refine ⟨_, ⟨⟨mem_ball_zero_iff.2 ?_, ?_⟩, hε w⟩, rfl⟩
    · show ‖(1 / 2 : ℂ)‖ < 1
      norm_num
    · show ¬ (1 / 2 : ℂ) = 0
      norm_num
  obtain ⟨γN, hγN⟩ := exists_openFrames_eq (V := N)
    (K.comp ⟨fun z : Circle => (z, (1 : unitInterval)), by fun_prop⟩) fun z => by
      show (K (z, 1)).1.1 ∈ N
      rw [hK1]
      exact hmem (toClosedBall z)
  -- two spin structures over the handle without the cocore
  have := pathConnectedSpace_frames (γN 1)
  obtain ⟨τ⟩ := nonempty_spinStructureB_of_contractibleSpace (inclFrames (o := oW) hNB (γN 1))
  obtain ⟨t, ht⟩ := exists_isRestriction hNB (γN 1) τ
  obtain ⟨t', ht'⟩ := exists_isRestriction hNA (γN 1) s
  obtain ⟨n, hn⟩ := exists_representsLoop (γN 1) γN
  have e1 : (inclFrames hNA).comp γN = γ := ContinuousMap.ext fun z => injective_openFrames A
    ((openFrames_inclFrames hNA (γN z)).trans ((hγN z).trans (hγ z).symm))
  have e2 : ∀ z, inclFrames hNB (γN z) = KB (z, 1) := fun z => injective_openFrames B
    ((openFrames_inclFrames hNB (γN z)).trans ((hγN z).trans (hKB (z, 1)).symm))
  have hhom : ((inclFrames hNB).comp γN).Homotopic (ΔB.comp toClosedBall) := by
    refine ContinuousMap.Homotopic.trans (g := KB.comp ⟨fun z : Circle => (z, 0), by fun_prop⟩)
      (ContinuousMap.Homotopic.symm ⟨⟨KB.comp ⟨Prod.swap, continuous_swap⟩, fun _ => rfl,
        fun z => (e2 z).symm⟩⟩)
      (homotopic_of_eq_off _ _ k (fun z => Subtype.ext ?_) fun z l hl => ?_)
    · refine (congrArg (fun f : OrientedFrameBundle oW => f.1.1) (hKB (z, 0))).trans ?_
      refine Eq.trans ?_
        (congrArg (fun f : OrientedFrameBundle oW => f.1.1) (hΔB (toClosedBall z))).symm
      refine (hK _).trans (Eq.trans ?_ (hΔ _).symm)
      show η i (((0 / 2 : ℝ) : ℂ), ε z) = η i (0, ε z)
      simp
    · refine injective_tangentMap_coe B ?_
      refine (congrArg (fun f : OrientedFrameBundle oW => f.1.2 l) (hKB (z, 0))).trans
        ((hK0 z l hl).trans ?_)
      exact (congrArg (fun f : OrientedFrameBundle oW => f.1.2 l) (hΔB (toClosedBall z))).symm
  have hτ : τ.1 (FundamentalGroup.map (inclFrames hNB) (γN 1) n) = 1 := by
    have h1 := (hn.map (inclFrames hNB)).of_homotopic hhom
    rw [h1.eq_one_iff_nullhomotopic.2 (nullhomotopic_of_extends_closedBall ΔB), map_one]
  have hproj : FundamentalGroup.map proj (γN 1) n = 1 := by
    let D : C(closedBall (0 : ℂ) 1, N) := ⟨fun w => ⟨η i (1 / 2, ε w), hmem w⟩, by
      refine Continuous.subtype_mk
        ((h.continuousOn_handle i).comp_continuous ?_ fun w => ⟨?_, hε w⟩) _
      · exact continuous_const.prodMk (ε.continuous.comp continuous_subtype_val)
      · rw [mem_closedBall_zero_iff]
        norm_num⟩
    refine (hn.map proj).eq_one_iff_nullhomotopic.2 ?_
    convert nullhomotopic_of_extends_closedBall D using 1
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    exact (congrArg (fun f : OrientedFrameBundle oW => f.1.1) (hγN z)).trans (hK1 z)
  rw [← isRestriction_iff.1 ht' γN n a hn (e1 ▸ ha),
    SpinStructureB.apply_eq_of_map_proj_eq_one t' t hproj,
    isRestriction_iff.1 ht γN n _ hn (hn.map _), hτ]

end Curves

section Obstruction

variable [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {p : OrientedFrameBundle o}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {j : M → W}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {G : Type*} [CommGroup G] {c : G}

/-- The empty surface caps off the empty sublink. -/
theorem isCappingSurface_empty (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    IsCappingSurface L ∅ ∅ :=
  ⟨isCompact_empty, fun _ h => h.elim, by simp⟩

/-- An element of order at most two is the image of `-1` under a homomorphism. -/
theorem exists_signHom (hc : c * c = 1) : ∃ κ : ℤˣ →* G, κ (-1) = c :=
  ⟨{ toFun := fun u => if u = 1 then 1 else c
     map_one' := if_pos rfl
     map_mul' := fun u v => by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> simp [hc] }, by simp⟩

/-- A class on the frames of the sphere is trivial where its spin structure is. -/
theorem apply_eq_one_of_spin {q₀ : OrientedFrameBundle (sphereOrientation 3)} (hc : c * c = 1)
    {σ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* G}
    (hσ₀ : IsGeneralisedSpinClass c σ₀)
    {τ₀ : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀ →* ℤˣ}
    (hτ₀ : IsGeneralisedSpinClass (-1) τ₀)
    {u : FundamentalGroup (OrientedFrameBundle (sphereOrientation 3)) q₀} (hu : τ₀ u = 1) :
    σ₀ u = 1 := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨κ, hκ⟩ := exists_signHom hc
  have h1 := (Nat.card_eq_one_iff_unique.1 (SpinModular.natCard_sphereStructure hc q₀)).1
  have h2 := h1.elim ⟨σ₀, hσ₀⟩ ⟨κ.comp τ₀, fun x i k hik v hv => by
    rw [MonoidHom.comp_apply, hτ₀ x i k hik v hv, hκ]⟩
  have h3 : σ₀ = κ.comp τ₀ := congrArg Subtype.val h2
  rw [h3, MonoidHom.comp_apply, hu, map_one]

/-- **Frames that extend over a cocore measure the meridian.** -/
theorem apply_eq_of_cocoreFrames (hg : Kirby.IsSurgeryExterior L T M o g)
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (hj : IsBoundaryMap o oW T g b j)
    {σ : GeneralisedSpinStructure o p c} {i : Fin m} {a : G} (hσ : σ.IsMeridianValue g T i a)
    {ε : ℂ ≃ₗᵢ[ℝ] ℂ} (hε : ∀ z : Circle, T.positiveMeridian i z = T i (0, 2 * ε z))
    {Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW)} {γ : C(Circle, OrientedFrameBundle o)}
    (hΔ : ∀ w, (Δ w).1.1 = η i (0, ε w)) (hγ : ∀ z, StandsOn j (γ z) (Δ (toClosedBall z)))
    {u : FundamentalGroup (OrientedFrameBundle o) p} (hu : RepresentsLoop u γ) : σ.1 u = a := by
  have hjb := hj.isBoundary
  have hc : c * c = 1 := σ.mul_self_eq_one ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)
  obtain ⟨hd, F, hF⟩ := exists_outwardFrames hjb
  -- the frames move to the meridian
  obtain ⟨H, hH⟩ := exists_rimHomotopy hW hjb i ε
  obtain ⟨K, hK0, hK⟩ := HandleCalculus.exists_lift_homotopy_of_compactSpace
    (exists_isOpen_transport o) H γ fun z => hjb.2.1.injective (by
      rw [hH]
      refine (hγ z).proj_eq.symm.trans ?_
      refine (hΔ (toClosedBall z)).trans ?_
      show η i (0, ε z) = _
      simp)
  obtain ⟨H', hHc, hH0, hH1⟩ := exists_meridianHomotopy hW hj i hε
  let ι : unitInterval → C(Circle, Circle × unitInterval) := fun t => ⟨fun z => (z, t), by fun_prop⟩
  obtain ⟨K', hK0', hK'⟩ := HandleCalculus.exists_lift_homotopy_of_compactSpace
    (exists_isOpen_transport o) H' (K.comp (ι 1)) fun z => hjb.2.1.injective (by
      rw [hH0]
      refine (congrArg j (hK (z, 1))).trans ((hH (z, 1)).trans ?_)
      simp)
  have hhom : ∀ {X : Type} [TopologicalSpace X] (f : C(Circle × unitInterval, X)),
      (f.comp (ι 0)).Homotopic (f.comp (ι 1)) := fun f =>
    ⟨⟨f.comp ⟨Prod.swap, continuous_swap⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have e0 : K.comp (ι 0) = γ := ContinuousMap.ext hK0
  have e1 : K'.comp (ι 0) = K.comp (ι 1) := ContinuousMap.ext hK0'
  have hu' : RepresentsLoop u (K'.comp (ι 1)) :=
    (hu.of_homotopic (e0 ▸ hhom K)).of_homotopic (e1 ▸ hhom K')
  obtain ⟨c₀, hc₀, hi⟩ := exists_isImageLoop hg (γ' := K'.comp (ι 1)) (μ := T.positiveMeridian i)
    (fun z h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact notMem_of_mem_exterior_scale (positiveMeridian_mem_exterior T i z) k
        (image_mono (prod_mono_right (closedBall_subset_ball (by norm_num))) hk))
    fun z => (hK' (z, 1)).trans (hH1 z)
  have hsc : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨⟨q₀, σ₀, hσ₀, -⟩, hall⟩ := hσ
  have := pathConnectedSpace_frames q₀
  obtain ⟨u₀, hu₀⟩ := exists_representsLoop q₀ c₀
  rw [hall q₀ σ₀ hσ₀ c₀ _ hc₀ hi u₀ u hu₀ hu']
  obtain ⟨τ₀, hτ₀⟩ : GeneralisedSpinStructure (sphereOrientation 3) q₀ (-1 : ℤˣ) :=
    (Nat.card_eq_one_iff_unique.1 (SpinModular.natCard_sphereStructure (by simp) q₀)).2.some
  suffices h1 : τ₀ u₀ = 1 by rw [apply_eq_one_of_spin hc hσ₀ hτ₀ h1, mul_one]
  -- the complement of the cocores
  let A : Opens W := offCocores hW
  have hA : (A : Set W) = (closedSurface b η ∅ ∅ ∪ cocores η)ᶜ := by
    simp [closedSurface, A, offCocores]
  have hAc : ConnectedSpace A := isConnected_iff_connectedSpace.1
    (hA ▸ isConnected_compl_union_cocores hW (isCappingSurface_empty L.toLink))
  obtain ⟨y⟩ := hAc.toNonempty
  obtain ⟨q, -⟩ := exists_proj_eq (oW.restrictOpens A) (by simp) y
  obtain ⟨s, -, hval⟩ := exists_spin_ballPart hW (isCappingSurface_empty L.toLink) hA q
  have := pathConnectedSpace_frames q
  obtain ⟨E, hE⟩ := exists_openFrames_eq (V := A) (F.comp K') fun z => by
    show (F (K' z)).1.1 ∈ A
    rw [(hF (K' z)).1, show (K' z).1.1 = H' z from hK' z]
    exact hHc z
  obtain ⟨a', ha'⟩ := exists_representsLoop q (E.comp (ι 1))
  have h1 : s.1 a' = 1 := by
    refine apply_eq_one_of_cocoreFrames hW i ε rfl s hΔ (K := F.comp K) (k := ⟨0, by simp⟩)
      (fun z => ?_) (fun z l hl => ?_) (γ := E.comp (ι 0)) (fun z => ?_)
        (ha'.of_homotopic (hhom E).symm)
    · exact (hF (K z)).1.trans ((congrArg j (hK z)).trans (hH z))
    · exact StandsOn.snd_eq (j := j) (p := γ z) (hK0 z ▸ ⟨hd, fun l => ((hF _).2.2 l).trans (by
        rw [← totalSpaceMk_vec (K (z, 0))]
        rfl)⟩) (hγ z) hl
    · exact (hE (z, 0)).trans (congrArg F (hK0' z))
  let w : C(Circle, ClosedBall.PositiveFrames 4) :=
    ⟨fun z => ⟨ClosedBall.boundaryVectors 3 (c₀ z), ClosedBall.boundaryVectors_mem _⟩,
      ((ClosedBall.continuous_boundaryVectors 3).comp c₀.continuous).subtype_mk _⟩
  rw [← h1]
  symm
  refine apply_eq_of_eventually (hd := hd) (v := w) hg hW hj (fun z => by
      rw [hc₀]
      exact notMem_of_mem_exterior_scale (positiveMeridian_mem_exterior T i z)) hi
    (fun z => ⟨(congrArg (fun q => q.1.1) (hE (z, 1))).trans (hF (K' (z, 1))).1, fun i => ?_⟩)
    (fun _ _ => rfl) s ?_ ha'
  · have h1 := congrArg (fun t : TangentBundle (𝓡∂ 4) W => (t.2 : EuclideanSpace ℝ (Fin 4)))
      ((congrArg (fun q => q.1.2 (Fin.cast hd i.succ)) (hE (z, 1))).trans ((hF (K' (z, 1))).2.2 i))
    refine Eq.trans ?_ h1
    show _ = mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : A → W) _ _
    rw [mfderiv_opens_subtype_val]
    rfl
  · filter_upwards [hval i] with r hr δ hδ a ha
    simpa using hr c₀ δ hc₀ hδ a ha hτ₀ u₀ hu₀

/-- The frames `Δ` over the cocore of the `i`-th handle stand over its rim on the frames `γ` of the
boundary.  The cocore is directed so that its rim runs as the positive meridian. -/
structure IsFramedCocore (T : Knot.Tube L.toLink) (η : Fin m → ℂ × ℂ → W) (j : M → W) (i : Fin m)
    (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW)) (γ : C(Circle, OrientedFrameBundle o)) :
    Prop where
  /-- The frames lie over the cocore. -/
  exists_direction : ∃ ε : ℂ ≃ₗᵢ[ℝ] ℂ, (∀ z : Circle, T.positiveMeridian i z = T i (0, 2 * ε z)) ∧
    ∀ w, (Δ w).1.1 = η i (0, ε w)
  /-- Over the rim they stand on frames of the boundary. -/
  standsOn : ∀ z, StandsOn j (γ z) (Δ (toClosedBall z))

/-- Every cocore has such frames. -/
theorem exists_isFramedCocore (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : o.IsBoundary j oW) (p : OrientedFrameBundle o) (i : Fin m) :
    ∃ (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW)) (γ : C(Circle, OrientedFrameBundle o)),
      IsFramedCocore T η j i Δ γ := by
  classical
  have := simplyConnectedSpace hW
  obtain ⟨ε, hε⟩ : ∃ ε : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z : Circle, T.positiveMeridian i z = T i (0, 2 * ε z) := by
    by_cases h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves (sphereOrientation 3) (T i)
    · exact ⟨.refl ℝ ℂ, fun z => if_pos h⟩
    · exact ⟨Complex.conjLIE, fun z => if_neg h⟩
  obtain ⟨H, hH⟩ := exists_rimHomotopy hW hj i ε
  let f : C(closedBall (0 : ℂ) 1, W) := ⟨fun w => η i (0, ε w),
    ((isHandleMaps hW).continuousOn_handle i).comp_continuous
      (continuous_const.prodMk (ε.continuous.comp continuous_subtype_val)) fun w =>
        ⟨by simp, mem_closedBall_zero_iff.2
          ((ε.norm_map w).trans_le (mem_closedBall_zero_iff.1 w.2))⟩⟩
  obtain ⟨Δ, γ, hΔ, hγ⟩ := exists_disc_frames_standsOn hj p f
    ⟨fun z => H (z, 0), by fun_prop⟩ fun z => (hH (z, 0)).trans (by
      show η i (((0 / 2 : ℝ) : ℂ), ε z) = η i (0, ε z)
      simp)
  exact ⟨Δ, γ, ⟨ε, hε, hΔ⟩, hγ⟩

/-- **The value on a meridian is the coefficient of a cocore.**  The generalised spin structure `σ`
of the surgered manifold has the value `a` on the meridian of the `i`-th component if and only if it
has the value `a` on frames over the rim of the `i`-th cocore that extend over the cocore.  This is
the coefficient at the cocore of the obstruction to extending `σ` over the handlebody. -/
theorem isMeridianValue_iff_isFramedCocore (hg : Kirby.IsSurgeryExterior L T M o g)
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (hj : IsBoundaryMap o oW T g b j)
    (σ : GeneralisedSpinStructure o p c) (i : Fin m) (a : G) :
    σ.IsMeridianValue g T i a ↔
      ∃ (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW)) (γ : C(Circle, OrientedFrameBundle o))
        (u : FundamentalGroup (OrientedFrameBundle o) p),
        IsFramedCocore T η j i Δ γ ∧ RepresentsLoop u γ ∧ σ.1 u = a := by
  have := pathConnectedSpace_frames p
  refine ⟨fun hσ => ?_, ?_⟩
  · obtain ⟨Δ, γ, h⟩ := exists_isFramedCocore hW hj.isBoundary p i
    obtain ⟨u, hu⟩ := exists_representsLoop p γ
    obtain ⟨ε, hε, hΔ⟩ := h.exists_direction
    exact ⟨Δ, γ, u, h, hu, apply_eq_of_cocoreFrames hg hW hj hσ hε hΔ h.standsOn hu⟩
  · rintro ⟨Δ, γ, u, h, hu, rfl⟩
    obtain ⟨ε, hε, hΔ⟩ := h.exists_direction
    obtain ⟨d, hd, -⟩ := SpinModular.existsUnique_meridianValues hg
      (σ.mul_self_eq_one ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)) σ
    exact apply_eq_of_cocoreFrames hg hW hj (hd i) hε hΔ h.standsOn hu ▸ hd i

/-- The 2-handlebody of a link with even framings has a spin structure. -/
theorem nonempty_spinStructureB_of_even [ConnectedSpace W] (hg : Kirby.IsSurgeryExterior L T M o g)
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (hj : IsBoundaryMap o oW T g b j)
    (hL : ∀ i, 0 ≡ L.toLink.linkingMatrix L.framing i i [ZMOD 2]) (p : OrientedFrameBundle o)
    (q : OrientedFrameBundle oW) : Nonempty (SpinStructureB oW q) := by
  have := Kirby.Trace.t2Space (Kirby.attachingMap T) (Kirby.continuous_attachingMap T)
  have : T2Space W := φ.t2Space
  obtain ⟨_, hs, -⟩ := isBoundaryOf_iff_isMeridianValue p hg hW hj (C := ∅) (by simpa using hL)
    (isCappingSurface_empty L.toLink) (U := ⊤) (by simp [closedSurface])
  obtain ⟨R, hR⟩ := exists_openFrames_eq (V := (⊤ : Opens W))
    (ContinuousMap.id (OrientedFrameBundle oW)) fun _ => trivial
  obtain ⟨s, -⟩ := hs (R q)
  refine ⟨⟨s.1.comp (FundamentalGroup.map R q), fun x i k hik u hu => s.2 (R x) i k hik _ ?_⟩⟩
  have h1 : R.comp (rotationLoop x i k hik) = rotationLoop (R x) i k hik :=
    ContinuousMap.ext fun z => injective_openFrames ⊤ ((hR _).trans (Eq.symm
      ((DFunLike.congr_fun (pushMap_comp_rotationLoop (h := rfl) (R x) hik) z).trans
        (congrArg (fun y => rotationLoop y i k hik z) (hR x)))))
  exact h1 ▸ hu.map R

/-- **The structures that extend.**  A generalised spin structure `σ` of the surgered manifold is
the restriction of a structure `τ` of the handlebody if and only if its value on every meridian is
trivial.  The restriction is formed by a vector in front of the frames of the boundary. -/
theorem exists_extension_iff [ConnectedSpace W] (hg : Kirby.IsSurgeryExterior L T M o g)
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (hj : IsBoundaryMap o oW T g b j)
    (σ : GeneralisedSpinStructure o p c) :
    (∃ (q : OrientedFrameBundle oW) (τ : GeneralisedSpinStructure oW q c),
      ∀ (γ : C(Circle, OrientedFrameBundle o)) (Γ : C(Circle, OrientedFrameBundle oW)),
        (∀ z, StandsOn j (γ z) (Γ z)) → ∀ u v, RepresentsLoop u γ → RepresentsLoop v Γ →
          σ.1 u = τ.1 v) ↔ ∀ i, σ.IsMeridianValue g T i 1 := by
  have hc : c * c = 1 := σ.mul_self_eq_one ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)
  have key : ∀ (σ : GeneralisedSpinStructure o p c) (q : OrientedFrameBundle oW)
      (τ : GeneralisedSpinStructure oW q c), (∀ (γ : C(Circle, OrientedFrameBundle o))
        (Γ : C(Circle, OrientedFrameBundle oW)), (∀ z, StandsOn j (γ z) (Γ z)) → ∀ u v,
          RepresentsLoop u γ → RepresentsLoop v Γ → σ.1 u = τ.1 v) →
        ∀ i, σ.IsMeridianValue g T i 1 := fun σ q τ h i => by
    have := pathConnectedSpace_frames p
    have := pathConnectedSpace_frames q
    obtain ⟨Δ, γ, hΔ⟩ := exists_isFramedCocore hW hj.isBoundary p i
    obtain ⟨u, hu⟩ := exists_representsLoop p γ
    obtain ⟨v, hv⟩ := exists_representsLoop q (Δ.comp toClosedBall)
    refine (isMeridianValue_iff_isFramedCocore hg hW hj σ i 1).2 ⟨Δ, γ, u, hΔ, hu, ?_⟩
    rw [h γ _ hΔ.standsOn u v hu hv,
      hv.eq_one_iff_nullhomotopic.2 (nullhomotopic_of_extends_closedBall Δ), map_one]
  refine ⟨fun ⟨q, τ, h⟩ => key σ q τ h, fun hσ => ?_⟩
  obtain ⟨hd, F, hF⟩ := exists_outwardFrames hj.isBoundary
  -- a structure of the handlebody
  obtain ⟨τ⟩ : Nonempty (GeneralisedSpinStructure oW (F p) c) := by
    by_cases h1 : c = 1
    · exact ⟨⟨1, fun _ _ _ _ _ _ => h1.symm⟩⟩
    · have hL : ∀ i, 0 ≡ L.toLink.linkingMatrix L.framing i i [ZMOD 2] := fun i => by
        have h2 := SpinModular.prod_zpow_meridianValues hg hc σ (d := fun _ => 1) hσ i
        have h3 : orderOf c = 2 := orderOf_eq_prime (by rw [pow_two, hc]) h1
        rw [Int.modEq_comm, Int.modEq_zero_iff_dvd]
        have h4 := orderOf_dvd_iff_zpow_eq_one.2 (h2.symm.trans (by simp))
        rwa [h3] at h4
      obtain ⟨s⟩ := nonempty_spinStructureB_of_even hg hW hj hL p (F p)
      obtain ⟨κ, hκ⟩ := exists_signHom hc
      exact ⟨⟨κ.comp s.1, fun x i k hik v hv => by
        rw [MonoidHom.comp_apply, s.2 x i k hik v hv, hκ]⟩⟩
  -- its restriction to the boundary
  have hF' : ∀ p, StandsOn j p (F p) := fun p => ⟨hd, fun l => ((hF p).2.2 l).trans (by
    rw [← totalSpaceMk_vec p]
    rfl)⟩
  let σ' : GeneralisedSpinStructure o p c := ⟨τ.1.comp (FundamentalGroup.map F p),
    fun x i k hik u hu => τ.2 (F x) _ _ (by simpa using hik) _ ((hu.map F).of_homotopic
      (homotopic_comp_rotationLoop (hd := hd) (fun p => ⟨(hF p).1, (hF p).2.2⟩) x hik
        (by simpa using hik)))⟩
  have h : ∀ (γ : C(Circle, OrientedFrameBundle o)) (Γ : C(Circle, OrientedFrameBundle oW)),
      (∀ z, StandsOn j (γ z) (Γ z)) → ∀ u v, RepresentsLoop u γ → RepresentsLoop v Γ →
        σ'.1 u = τ.1 v := fun γ Γ hγ u v hu hv => by
    refine RepresentsLoop.map_eq τ.1 ((hu.map F).of_homotopic (homotopic_of_eq_off _ _ ⟨0, by simp⟩
      (fun z => (hF (γ z)).1.trans (hγ z).proj_eq.symm) fun z l hl => ?_)) hv
    exact (hF' (γ z)).snd_eq (hγ z) hl
  obtain ⟨s, hs, huniq⟩ := SpinModular.existsUnique_structure_meridianValues (p₀ := p) hg hc
    (fun _ => 1) (SpinModular.prod_zpow_meridianValues hg hc σ (d := fun _ => 1) hσ)
  have h1 : σ = σ' := (huniq σ hσ).trans (huniq σ' (key σ' (F p) τ h)).symm
  exact ⟨F p, τ, h1 ▸ h⟩

end Obstruction

end FurtherNotions.SpinSurface

end
