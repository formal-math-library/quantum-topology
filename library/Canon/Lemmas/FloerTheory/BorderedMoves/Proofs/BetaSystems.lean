/-
Diagrams whose β-circles bound in the same body are joined by moves.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Descent
import Canon.Lemmas.FloerTheory.BorderedMoves.CarriedIsotopy
import Canon.Lemmas.FloerTheory.BorderedMoves.Positioning
import Canon.Lemmas.FloerTheory.BorderedMoves.SurfaceSteps
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# β-systems on one surface

Let a match of two provincially admissible diagrams carry the α-curves to the α-curves and let the
β-circles of each kill those of the other on the surface without the puncture.  There the systems
are joined by isotopies and handleslides; each system of the chain is put in admissible general
position, so the diagrams are joined by moves through admissible diagrams.

## Main results

* `FloerTheory.BorderedMoves.isJoined_of_beta_killed`: the diagrams are joined.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer BorderedFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedMoves

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' H'' : AnalyticBorderedDiagram Z}

/-- The surface without the puncture. -/
def punctured (H : AnalyticBorderedDiagram Z) : TopologicalSpace.Opens H.Surface :=
  ⟨{H.puncture}ᶜ, isOpen_compl_singleton⟩

/-- A set without the puncture is that of its points in the punctured surface. -/
theorem image_val_preimage {S : Set H.Surface} (hS : H.puncture ∉ S) :
    Subtype.val '' (Subtype.val ⁻¹' S : Set (punctured H)) = S := by
  ext x
  exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw,
    fun hx => ⟨⟨x, fun e => hS ((mem_singleton_iff.1 e) ▸ hx)⟩, hx, rfl⟩⟩

/-- A circle of the punctured surface is smoothly embedded exactly when it is so in the surface. -/
theorem isSmoothEmbedding_val_comp_iff {c : Circle → punctured H} :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ c) ↔
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  rw [Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp),
    Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)]
  have hd : ∀ (_ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (u : Circle),
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (Subtype.val ∘ c) u = mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c u := fun hc u => by
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hc.mdifferentiableAt (by simp))]
    erw [Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ c) ↔ ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
    forall_congr' fun u => ContMDiffAt.subtypeVal_comp_iff _ _ _
  constructor
  · rintro ⟨h, hi, hj⟩
    exact ⟨hs.1 h, hi.of_comp, fun u => hd (hs.1 h) u ▸ hj u⟩
  · rintro ⟨h, hi, hj⟩
    exact ⟨hs.2 h, Subtype.val_injective.comp hi, fun u => (hd h u).symm ▸ hj u⟩

/-- **Complete systems of the punctured surface are families of β-circles.** -/
theorem exists_betaCurves {γ : Fin H.genus → Circle → punctured H}
    (h : Sutured.Slides.IsCompleteSystem γ) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ B : BetaCurves H r, ∀ j, B.beta j = Subtype.val ∘ γ j := by
  have hemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ γ j) := fun j =>
    isSmoothEmbedding_val_comp_iff.2 (h.isSmoothEmbedding j)
  set K : Set H.Surface := ⋃ j, range (Subtype.val ∘ γ j)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (hemb j).isEmbedding.continuous).isClosed
  have hpK : H.puncture ∉ K := fun hp => by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hp
    exact (γ j u).2 hu
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  have hnhds : H.endChart.symm ⁻¹' Kᶜ ∈ 𝓝 (0 : ℂ) := by
    refine (H.endChart.continuousAt_symm (by simp [htgt])).preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds ?_)
    rw [← hp0, H.endChart.left_inv hp]
    exact hpK
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 hnhds
  set r := min ε 1
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε one_pos, min_le_right _ _⟩
  have hdisc : Disjoint K (endDisc H r) := disjoint_left.2 fun x hx hxd => by
    obtain ⟨z, hz, rfl⟩ := hxd
    exact hεK (ball_subset_ball (min_le_left _ _) hz) hx
  have hball : ball (0 : ℂ) r ⊆ H.endChart.target := htgt ▸ ball_subset_ball hr.2
  -- every component reaches the punctured disc, which is connected
  set U : Set H.Surface := ({H.puncture} ∪ K)ᶜ with hU
  set P : Set H.Surface := endDisc H r \ {H.puncture}
  have hPU : P ⊆ U := fun x hx => by
    rw [hU, mem_compl_iff, mem_union]
    exact not_or.2 ⟨hx.2, disjoint_right.1 hdisc hx.1⟩
  have hPc : IsConnected P := by
    have h1 : IsConnected (ball (0 : ℂ) r \ {0}) := by
      have hpolar : ball (0 : ℂ) r \ {0} =
          (fun w : ℝ × ℝ => (w.1 : ℂ) * Complex.exp ((w.2 : ℂ) * Complex.I)) ''
            (Ioo 0 r ×ˢ univ) := by
        ext z
        constructor
        · rintro ⟨hz, hz0⟩
          exact ⟨(‖z‖, Complex.arg z), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, trivial⟩,
            Complex.norm_mul_exp_arg_mul_I z⟩
        · rintro ⟨w, ⟨hw, -⟩, rfl⟩
          exact ⟨by simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hw.1, hw.2],
            mul_ne_zero (Complex.ofReal_ne_zero.2 hw.1.ne') (Complex.exp_ne_zero _)⟩
      rw [hpolar]
      exact ((isConnected_Ioo hr.1).prod isConnected_univ).image _ (by fun_prop)
    have h2 : P = H.endChart.symm '' (ball (0 : ℂ) r \ {0}) := by
      rw [(H.endChart.symm.injOn.mono hball).image_sdiff_subset
        (singleton_subset_iff.2 (mem_ball_self hr.1)), image_singleton,
        show H.endChart.symm 0 = H.puncture by rw [← hp0, H.endChart.left_inv hp]]
      rfl
    exact h2 ▸ h1.image _ (H.endChart.symm.continuousOn.mono (sdiff_subset.trans hball))
  have hconn : IsConnected U := by
    refine ⟨hPc.nonempty.mono hPU, isPreconnected_of_forall_pair fun x hx y hy => ?_⟩
    have key : ∀ z ∈ U, ∃ C, C ⊆ U ∧ z ∈ C ∧ IsPreconnected C ∧ (C ∩ P).Nonempty := by
      intro z hz
      have hzp : z ∈ punctured H := fun e => hz (Or.inl e)
      set V : Set (punctured H) := (⋃ i, range (γ i))ᶜ
      have hzV : (⟨z, hzp⟩ : punctured H) ∈ V := fun hm => by
        obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
        exact hz (Or.inr (mem_iUnion.2 ⟨j, u, congrArg Subtype.val hu⟩))
      refine ⟨Subtype.val '' connectedComponentIn V ⟨z, hzp⟩, ?_,
        mem_image_of_mem _ (mem_connectedComponentIn hzV),
        isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩ (hwp | hwK)
        · exact w.2 hwp
        · obtain ⟨j, u, hu⟩ := mem_iUnion.1 hwK
          exact connectedComponentIn_subset V _ hw (mem_iUnion.2 ⟨j, u, Subtype.ext hu⟩)
      · -- otherwise the closure of the component is compact in the punctured surface
        by_contra hne
        refine h.reaches ⟨z, hzp⟩ hzV ?_
        set C := Subtype.val '' connectedComponentIn V ⟨z, hzp⟩
        have hp' : H.puncture ∉ closure C := fun hpc => by
          obtain ⟨w, hwd, hwC⟩ := mem_closure_iff_nhds.1 hpc _ (endDisc_mem_nhds hr)
          obtain ⟨w', -, rfl⟩ := id hwC
          exact hne ⟨_, hwC, hwd, w'.2⟩
        have hpre : IsCompact (Subtype.val ⁻¹' closure C : Set (punctured H)) :=
          Subtype.isCompact_iff.2 (by
            rw [image_val_preimage hp']
            exact isClosed_closure.isCompact)
        exact hpre.of_isClosed_subset isClosed_closure
          (closure_minimal (image_subset_iff.1 subset_closure)
            (isClosed_closure.preimage continuous_subtype_val))
    obtain ⟨C, hCU, hxC, hC, hCP⟩ := key x hx
    obtain ⟨D, hDU, hyD, hD, hDP⟩ := key y hy
    exact ⟨C ∪ P ∪ D, union_subset (union_subset hCU hPU) hDU, Or.inl (Or.inl hxC), Or.inr hyD,
      ((hC.union' hCP hPc.isPreconnected).union'
        (hDP.mono fun w hw => ⟨Or.inr hw.2, hw.1⟩) hD)⟩
  exact ⟨r, hr, ⟨fun j => Subtype.val ∘ γ j, ⟨fun j => ⟨hemb j,
    hdisc.mono_left (subset_iUnion (fun i => range (Subtype.val ∘ γ i)) j)⟩, fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective Subtype.val_injective (h.disjoint hij)⟩, hconn⟩,
    fun _ => rfl⟩

/-- **The β-circles of a diagram form a complete system of the punctured surface.** -/
theorem BetaCurves.exists_isCompleteSystem {r : ℝ} (B : BetaCurves H r) (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ γ : Fin H.genus → Circle → punctured H,
      Sutured.Slides.IsCompleteSystem γ ∧ ∀ j, Subtype.val ∘ γ j = B.beta j := by
  have hpr : ∀ j u, B.beta j u ∈ punctured H := fun j u e =>
    disjoint_left.1 (B.circle_spec.1 j).2 (mem_range_self u)
      ((mem_singleton_iff.1 e).symm ▸ puncture_mem_endDisc hr.1)
  refine ⟨fun j u => ⟨B.beta j u, hpr j u⟩, ⟨fun j => ?_, fun i j hij => ?_, fun x hx => ?_⟩,
    fun _ => rfl⟩
  · exact isSmoothEmbedding_val_comp_iff.1 (B.circle_spec.1 j).1
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (B.circle_spec.2 hij) ⟨u, rfl⟩ ⟨v, congrArg Subtype.val hv⟩
  · intro hK
    set V : Set (punctured H) := (⋃ j, range fun u => (⟨B.beta j u, hpr j u⟩ : punctured H))ᶜ
    set U : Set H.Surface := ({H.puncture} ∪ ⋃ j, range (B.beta j))ᶜ
    have hUV : U ⊆ Subtype.val '' connectedComponentIn V x := by
      have hpre : IsPreconnected (Subtype.val ⁻¹' U : Set (punctured H)) := by
        refine (Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image).1 ?_
        rw [image_val_preimage (S := U) fun h => h (Or.inl rfl)]
        exact B.connected.isPreconnected
      have hxU : x ∈ Subtype.val ⁻¹' U := by
        rintro (e | e)
        · exact x.2 e
        · obtain ⟨j, u, hu⟩ := mem_iUnion.1 e
          exact hx (mem_iUnion.2 ⟨j, u, Subtype.ext hu⟩)
      intro w hw
      refine ⟨⟨w, fun e => hw (Or.inl e)⟩, hpre.subset_connectedComponentIn hxU ?_ hw, rfl⟩
      intro v hv hv'
      obtain ⟨j, u, hu⟩ := mem_iUnion.1 hv'
      exact hv (Or.inr (mem_iUnion.2 ⟨j, u, congrArg Subtype.val hu⟩))
    have hc : IsClosed (Subtype.val '' closure (connectedComponentIn V x) : Set H.Surface) :=
      (hK.image continuous_subtype_val).isClosed
    have hpU : H.puncture ∈ closure U := by
      refine mem_closure_iff_nhds.2 fun t ht => ?_
      obtain ⟨w, hw, hwp⟩ := mem_closure_iff_nhds.1
        (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_singleton H.puncture) H.puncture)
        _ (inter_mem ht (endDisc_mem_nhds hr))
      refine ⟨w, hw.1, ?_⟩
      rintro (e | e)
      · exact hwp e
      · obtain ⟨j, hj⟩ := mem_iUnion.1 e
        exact disjoint_left.1 (B.circle_spec.1 j).2 hj hw.2
    obtain ⟨w, -, hw⟩ := closure_minimal (hUV.trans (image_mono subset_closure)) hc hpU
    exact w.2 hw

/-- A family of disjoint circles carried as sets to another one is carried along a renumbering. -/
theorem exists_equiv_of_range_eq {S : Type*} {n : ℕ} {f : Fin n → Set S}
    {c : Fin n → Circle → S} (hf : Injective f)
    (hc : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (h : range f = range (range ∘ c)) :
    ∃ π : Fin n ≃ Fin n, ∀ j, f j = range (c (π j)) :=
  have hinj := injective_range_of_pairwise_disjoint hc
  ⟨(Equiv.ofInjective f hf).trans ((Equiv.setCongr h).trans (Equiv.ofInjective _ hinj).symm),
    fun j => (Equiv.apply_ofInjective_symm hinj ((Equiv.setCongr h) ⟨f j, mem_range_self j⟩)).symm⟩

/-- A handleslide in the punctured surface is one in the surface off the puncture. -/
theorem isSmoothHandleslide_val {n m : ℕ} {γ : Fin n → Circle → punctured H}
    {δ : Fin m → Circle → punctured H} (h : IsSmoothHandleslide ∅ γ δ) :
    IsSmoothHandleslide {H.puncture} (fun i => Subtype.val ∘ γ i) fun i => Subtype.val ∘ δ i := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, -, hdis, hbd⟩ := h
  refine ⟨σ, i, j, hij, fun l hlj => ?_, U, Subtype.val ∘ P, hU, hsub,
    Subtype.val_injective.comp_injOn hinj, contMDiff_subtype_val.comp_contMDiffOn hP,
    fun ζ hζ => ?_, ?_, fun l hli hlj => ?_, ?_⟩
  · simp only [range_comp, hl l hlj]
  · rw [mfderiv_comp ζ ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (((hP ζ hζ).contMDiffAt (hU.mem_nhds hζ)).mdifferentiableAt (by simp))]
    erw [Manifold.mfderiv_opens_subtype_val]
    exact hdiff ζ hζ
  · rw [image_comp]
    exact disjoint_singleton_right.2 fun ⟨w, _, hw⟩ => w.2 hw
  · simp only [image_comp, range_comp]
    exact disjoint_image_of_injective Subtype.val_injective (hdis l hli hlj)
  · simp only [image_comp, range_comp]
    simpa only [image_insert_eq, image_singleton] using
      congrArg (fun A : Set (Set (punctured H)) => image Subtype.val '' A) hbd

/-- An isotopy in the punctured surface is made by an isotopy of the surface that fixes a
neighbourhood of the puncture. -/
theorem exists_ambientIsotopy_of_isotopy {n : ℕ} {γ δ : Fin n → Circle → punctured H}
    (hγ : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hδ : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j)))
    (h : IsSmoothCircleIsotopy ∅ γ δ) :
    ∃ N ∈ 𝓝 H.puncture, ∃ (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N) (π : Fin n ≃ Fin n),
      ∀ j, Ψ.map 1 '' range (Subtype.val ∘ γ j) = range (Subtype.val ∘ δ (π j)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  obtain ⟨F, hF, h0, h1, hall⟩ := h
  set T : Set H.Surface := ⋃ i, (Subtype.val ∘ F i) '' (Icc 0 1 ×ˢ univ)
  have hT : IsCompact T := isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_univ).image
    (continuous_subtype_val.comp (hF i).continuous)
  have hpT : H.puncture ∉ T := fun hp => by
    obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 hp
    exact (F i w).2 hw
  obtain ⟨N, hN, hNc, hNT⟩ := exists_mem_nhds_isClosed_subset
    (hT.isClosed.isOpen_compl.mem_nhds hpT)
  have hr : ∀ G : Fin n → Circle → punctured H,
      (range fun i => range fun u => (G i u : H.Surface)) =
        image Subtype.val '' range (range ∘ G) := fun G => by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp Subtype.val (G i))
  have hiso : IsSmoothCircleIsotopy N (fun i => Subtype.val ∘ γ i) fun i => Subtype.val ∘ δ i := by
    refine ⟨fun i => Subtype.val ∘ F i, fun i => contMDiff_subtype_val.comp (hF i),
      (hr fun i u => F i (0, u)).trans ((congrArg _ h0).trans (hr γ).symm),
      (hr fun i u => F i (1, u)).trans ((congrArg _ h1).trans (hr δ).symm),
      fun t ht => ⟨fun i => ⟨isSmoothEmbedding_val_comp_iff.2 ((hall t ht).1 i).1, ?_⟩,
        fun i j hij => ?_⟩⟩
    · exact disjoint_left.2 fun x ⟨u, hx⟩ hxN =>
        hNT hxN (mem_iUnion.2 ⟨i, (t, u), ⟨ht, mem_univ _⟩, hx⟩)
    · show Disjoint (range (Subtype.val ∘ fun u => F i (t, u)))
        (range (Subtype.val ∘ fun u => F j (t, u)))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective Subtype.val_injective ((hall t ht).2 hij)
  obtain ⟨Δ, hΔ, hΔ', hΔ0, hΔfix, hΔr⟩ :=
    BP.exists_diffeotopy_of_isSmoothCircleIsotopy hNc isCompact_univ (subset_univ _) hiso
  obtain ⟨π, hπ⟩ := exists_equiv_of_range_eq (f := fun i => Δ 1 '' range (Subtype.val ∘ γ i))
    (fun i j hij => injective_range_of_pairwise_disjoint hγ (by
      have hij' := (Δ 1).injective.image_injective hij
      simp only [range_comp] at hij'
      exact Subtype.val_injective.image_injective hij'))
    (c := fun i => Subtype.val ∘ δ i)
    (fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective Subtype.val_injective (hδ hij)) hΔr
  exact ⟨N, hN, ⟨Δ, hΔ, hΔ', hΔ0, hΔfix⟩, π, hπ⟩

/-- **β-systems on one surface.**  Provincially admissible diagrams with matched α-curves whose
β-circles kill each other in the punctured surface are joined by moves. -/
theorem isJoined_of_beta_killed (hH' : H'.IsProvinciallyAdmissible) (e : SurfaceMatch H H')
    (ha : e.MatchesAlpha) (hc : e.MatchesArcs)
    (hk : ∀ j, Sutured.Slides.IsKilledBy
      (fun i => (Subtype.val ⁻¹' range (H'.beta i) : Set (punctured H')))
      (Subtype.val ⁻¹' (e.map '' range (H.beta j))))
    (hk' : ∀ i, Sutured.Slides.IsKilledBy
      (fun j => (Subtype.val ⁻¹' (e.map '' range (H.beta j)) : Set (punctured H')))
      (Subtype.val ⁻¹' range (H'.beta i))) :
    IsJoinedOnSurface H H' := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H'.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real H'.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have : SecondCountableTopology H'.Surface := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  -- the two systems
  obtain ⟨τ, hτ⟩ := ha
  have hg : H.genus = H'.genus := by
    show k + H.alphaCount = k + H'.alphaCount
    rw [Fin.equiv_iff_eq.1 ⟨τ⟩]
  obtain ⟨r₀, hr₀', Bb, hBb⟩ := e.exists_betaCurves hg
  set b : Fin H'.genus → Circle → H'.Surface := Bb.beta
  have hbr : ∀ j, e.map '' range (H.beta j) = range (b (Fin.cast hg j)) := fun j => by
    simp [hBb, range_comp]
  obtain ⟨γ₀, hγ₀, hγ₀v⟩ := Bb.exists_isCompleteSystem hr₀'
  obtain ⟨δ₀, hδ₀, hδ₀v⟩ := (BetaCurves.self H').exists_isCompleteSystem ⟨one_pos, le_rfl⟩
  have hγr : ∀ j, (Subtype.val ⁻¹' range (b j) : Set (punctured H')) = range (γ₀ j) := fun j => by
    rw [show b j = Subtype.val ∘ γ₀ j from (hγ₀v j).symm, range_comp,
      preimage_image_eq _ Subtype.val_injective]
  have hδr : ∀ j, (Subtype.val ⁻¹' range (H'.beta j) : Set (punctured H')) = range (δ₀ j) :=
    fun j => by
      rw [show H'.beta j = Subtype.val ∘ δ₀ j from (hδ₀v j).symm, range_comp,
        preimage_image_eq _ Subtype.val_injective]
  simp only [hbr, hγr, hδr] at hk hk'
  obtain ⟨σ, hchain⟩ := Sutured.Slides.systemsJoined_of_killed hγ₀ hδ₀
    (fun i G _ φ hφ hA => hk' i G φ hφ fun j => hA (Fin.cast hg j))
    fun j => by simpa using hk (Fin.cast hg.symm j)
  -- every system of the chain has a diagram joined to the first
  let Good : (Fin H'.genus → Circle → punctured H') → Prop := fun γ =>
    ∃ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (B : BetaCurves H' s)
      (h : ((AlphaCurves.self H').shrink hs.1 hs.2).Crosses B),
      (((AlphaCurves.self H').shrink hs.1 hs.2).diagram B hs h).IsProvinciallyAdmissible ∧
      IsJoinedOnSurface H (((AlphaCurves.self H').shrink hs.1 hs.2).diagram B hs h) ∧
      ∃ N ∈ 𝓝 H'.puncture, ∃ Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
        ∀ j, Φ.map 1 '' range (Subtype.val ∘ γ j) = range (B.beta j)
  have hpos : ∀ {γ : Fin H'.genus → Circle → punctured H'},
      Sutured.Slides.IsCompleteSystem γ → ∃ (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (B : BetaCurves H' s)
      (h : ((AlphaCurves.self H').shrink hs.1 hs.2).Crosses B),
      (((AlphaCurves.self H').shrink hs.1 hs.2).diagram B hs h).IsProvinciallyAdmissible ∧
      ∃ N ∈ 𝓝 H'.puncture, ∃ Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N,
        ∀ j, Φ.map 1 '' range (Subtype.val ∘ γ j) = range (B.beta j) := by
    intro γ hγ
    obtain ⟨r, hr, Bγ, hBγ⟩ := exists_betaCurves hγ
    obtain ⟨s, hs, hsr, B, ⟨N, hN, Φ, hΦ⟩, hA⟩ :=
      exists_position hr (fun _ : Unit => (AlphaCurves.self H').shrink hr.1 hr.2) Bγ
    obtain ⟨h, hadm⟩ := hA ()
    exact ⟨s, hs, B, h, fun n hn _ hp => hadm n hn hp, N, hN, Φ,
      fun j => hBγ j ▸ hΦ j⟩
  have hmain : ∀ γ, Relation.ReflTransGen Sutured.Slides.IsSystemStep γ₀ γ → Good γ := by
    intro γ hγ
    induction hγ with
    | refl =>
      obtain ⟨s, hs, B, h, hadm, N, hN, Φ, hΦ⟩ := hpos hγ₀
      refine ⟨s, hs, B, h, hadm, .single ⟨hadm, Or.inl <| Or.inl ⟨e.trans (surfaceMatchOfSelf hs h),
        ⟨τ, fun i => hτ i⟩, fun i => hc i, N, hN, Φ, finCongr hg, fun j => ?_⟩⟩, N, hN, Φ, hΦ⟩
      show Φ.map 1 '' (e.map '' range (H.beta j)) = range (B.beta (Fin.cast hg j))
      rw [hbr, show b (Fin.cast hg j) = Subtype.val ∘ γ₀ (Fin.cast hg j) from (hγ₀v _).symm]
      exact hΦ _
    | @tail γ δ _ hstep ih =>
      obtain ⟨s, hs, B, h, hadm, hjoin, N, hN, Φ, hΦ⟩ := ih
      obtain ⟨s', hs', B', h', hadm', N', hN', Φ', hΦ'⟩ := hpos hstep.2.1
      refine ⟨s', hs', B', h', hadm', hjoin.tail ⟨hadm', Or.inl ?_⟩, N', hN', Φ', hΦ'⟩
      have hback : ∀ j, Φ.inv.map 1 '' range (B.beta j) = range (Subtype.val ∘ γ j) := fun j => by
        rw [← hΦ j, image_image]
        simp only [Φ.inv_map, image_id']
      rcases hstep.2.2 with hi | hsl
      · obtain ⟨N₀, hN₀, Ψ, π, hΨ⟩ :=
          exists_ambientIsotopy_of_isotopy hstep.1.disjoint hstep.2.1.disjoint hi
        set M := N ∩ N₀ ∩ N'
        obtain ⟨A₁, hA₁⟩ := Isotopy.AmbientIsotopy.exists_trans (subset_refl M)
          (Φ.inv.restrict (inter_subset_left.trans inter_subset_left))
          (Ψ.restrict (inter_subset_left.trans inter_subset_right))
        obtain ⟨A, hA⟩ := Isotopy.AmbientIsotopy.exists_trans (subset_refl M) A₁
          (Φ'.restrict inter_subset_right)
        refine Or.inl ⟨surfaceMatchOfChart hs hs' h h', ⟨Equiv.refl _, fun _ => image_id _⟩,
          fun _ => image_id _, M, inter_mem (inter_mem hN hN₀) hN', A, π, fun j => ?_⟩
        have hA' : ∀ x, A.map 1 x = Φ'.map 1 (Ψ.map 1 (Φ.inv.map 1 x)) := fun x =>
          (hA x).1.trans (congrArg (Φ'.map 1) (hA₁ x).1)
        have key : ∀ j : Fin H'.genus, A.map 1 '' range (B.beta j) = range (B'.beta (π j)) :=
          fun j => by
            rw [← hΦ' (π j), ← hΨ j, ← hback j, image_image, image_image]
            exact image_congr fun x _ => hA' x
        exact (congrArg (A.map 1 '' ·) (image_id _)).trans (key j)
      · obtain ⟨A, hA⟩ := Isotopy.AmbientIsotopy.exists_trans (subset_refl (N ∩ N'))
          (Φ.inv.restrict inter_subset_left) (Φ'.restrict inter_subset_right)
        refine Or.inr (Or.inr (Or.inl ⟨surfaceMatchOfChart hs hs' h h',
          ⟨Equiv.refl _, fun _ => image_id _⟩, fun _ => image_id _, N ∩ N', inter_mem hN hN', A,
          ?_⟩))
        have hsl' := MOV.isSmoothHandleslide_map (isSmoothHandleslide_val hsl) (Φ'.map 1)
        rw [image_singleton, Φ'.map_eq_self 1 _ (mem_of_mem_nhds hN')] at hsl'
        refine isSmoothHandleslide_reindex hsl' (Equiv.refl _) (Equiv.refl _) (fun j => ?_) fun j => ?_
        · show range (A.map 1 ∘ B.beta j) = range (Φ'.map 1 ∘ (Subtype.val ∘ γ j))
          rw [range_comp, range_comp (Φ'.map 1), ← hback j, image_image]
          exact image_congr fun x _ => (hA x).1
        · exact (hΦ' j).symm.trans (range_comp (Φ'.map 1) (Subtype.val ∘ δ j)).symm
  obtain ⟨s, hs, B, h, hadm, hjoin, N, hN, Φ, hΦ⟩ := hmain _ hchain
  refine hjoin.tail ⟨hH', Or.inr <| Or.inl ⟨surfaceMatchOfSelf hs h,
    ⟨Equiv.refl _, fun _ => image_id _⟩, fun _ => image_id _, N, hN, Φ, σ.symm, fun j => ?_⟩⟩
  have := hΦ (σ.symm j)
  simp only [comp_apply, σ.apply_symm_apply, hδ₀v] at this
  show Φ.map 1 '' (id '' range (H'.beta j)) = range (B.beta (σ.symm j))
  rw [image_id]
  exact this

end FloerTheory.BorderedMoves

end
