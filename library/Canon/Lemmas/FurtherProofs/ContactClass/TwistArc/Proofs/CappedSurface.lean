/-
A bordered surface cut along a circle and capped by two discs.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Lemmas.FloerApplications.Contact.SuperlevelSurface
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A bordered surface cut along a circle and capped

The part of a closed oriented surface where a regular function is not negative, cut along the core
of a band inside it and capped by two discs, is a compact oriented surface with the same boundary.

## Main results

* `FurtherProofs.ContactClass.exists_cappedSurface`: the capped surface.
-/

open Set Function Filter Topology Metric FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [T2Space X]

/-- **Cutting and capping a bordered surface.** -/
theorem exists_cappedSurface (R : Manifold.Orientation (𝓡 2) X) {h : X → ℝ}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y)) {e : ℝ × ℝ → X}
    (he : Canon.IsAnnularBand (𝓡 2) e) (hpos : ∀ q, 0 < h (e q)) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Manifold.Orientation (𝓡∂ 2) K) (i i' : EuclideanSpace ℝ (Fin 2) → K) (φ : K → X)
      (σ : X → K),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i ∧ Injective i ∧
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i' ∧ Injective i' ∧
      Disjoint (range i) (range i') ∧
      ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ φ {i 0, i' 0}ᶜ ∧
      ContinuousOn σ ({x | 0 ≤ h x} \ range fun t => e (t, 0)) ∧
      MapsTo φ {i 0, i' 0}ᶜ ({x | 0 ≤ h x} \ range fun t => e (t, 0)) ∧
      MapsTo σ ({x | 0 ≤ h x} \ range fun t => e (t, 0)) {i 0, i' 0}ᶜ ∧
      LeftInvOn σ φ {i 0, i' 0}ᶜ ∧ RightInvOn σ φ ({x | 0 ≤ h x} \ range fun t => e (t, 0)) ∧
      (∀ x, x ∈ (𝓡∂ 2).boundary K ↔ x ∉ ({i 0, i' 0} : Set K) ∧ h (φ x) = 0) ∧
      (∀ q : ℝ × ℝ, 0 < q.2 → φ (i (Canon.turnPolar q)) = e q) ∧
      (∀ q : ℝ × ℝ, 0 < q.2 → φ (i' (Canon.turnPolar q)) = e (q.1, -q.2)) ∧
      ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
        {J : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → K}
        {s : Set Z}, MapsTo g s {i 0, i' 0}ᶜ → ContMDiffOn J (𝓡 2) ∞ (φ ∘ g) s →
          ContMDiffOn J (𝓡∂ 2) ∞ g s := by
  let S : Canon.ClosedOrientedManifold 2 := { carrier := X, orientation := R.toOther }
  let γ : Canon.SimpleClosedCurve (𝓡 2) S.carrier :=
    { toFun := fun t => e (t, 0)
      contMDiff_toFun := he.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
      periodic := fun t => he.periodic t 0
      injective_mod := fun s t h => (he.injective_mod _ _ h).2
      immersion := fun t h => by
        have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t, (0 : ℝ))) t
            ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
          ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)).hasMFDerivAt
        have hc := (((he.contMDiff (t, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
          hd).mfderiv
        rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => e (t, 0)) t = _ from hc] at h
        have := (he.bijective_mfderiv (t, 0)).1 (h.trans (map_zero _).symm)
        exact one_ne_zero (congrArg Prod.fst this : (1 : ℝ) = 0) }
  obtain ⟨c, hc⟩ := γ.exists_cutAndCap_band (S := S) he fun t => rfl
  classical
  have hγ : ∀ q : ℝ × ℝ, q.2 ≠ 0 → e q ∈ γ.rangeᶜ := by
    rintro q hq ⟨t, ht⟩
    exact hq (he.injective_mod _ _ ht).1.symm
  have hd₁ : ∀ q : ℝ × ℝ, 0 < q.2 → c.invFun (c.disc₁ (Canon.turnPolar q)) = e q := fun q hq => by
    rw [← c.toFun_band_pos q hq, hc]
    exact c.leftInvOn (hγ q hq.ne')
  have hd₂ : ∀ q : ℝ × ℝ, 0 < q.2 →
      c.invFun (c.disc₂ (Canon.turnPolar q)) = e (q.1, -q.2) := fun q hq => by
    have h1 := c.toFun_band_neg (q.1, -q.2) (neg_neg_of_pos hq)
    rw [neg_neg] at h1
    rw [← h1, hc]
    exact c.leftInvOn (hγ _ (neg_ne_zero.2 hq.ne'))
  have hpolar : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ∃ q : ℝ × ℝ, 0 < q.2 ∧
      Canon.turnPolar q = v := fun v hv => ⟨_, norm_pos_iff.2 hv, Canon.turnPolar_arg v⟩
  have hh₁ : ∀ v ≠ 0, 0 < h (c.invFun (c.disc₁ v)) := fun v hv => by
    obtain ⟨q, hq, rfl⟩ := hpolar v hv
    rw [hd₁ q hq]
    exact hpos q
  have hh₂ : ∀ v ≠ 0, 0 < h (c.invFun (c.disc₂ v)) := fun v hv => by
    obtain ⟨q, hq, rfl⟩ := hpolar v hv
    rw [hd₂ q hq]
    exact hpos _
  -- the height of the capped surface
  have ho₁ := c.isLocalDiffeomorph_disc₁.isOpenMap
  have ho₂ := c.isLocalDiffeomorph_disc₂.isOpenMap
  have hc₁ := c.isLocalDiffeomorph_disc₁.contMDiff
  have hc₂ := c.isLocalDiffeomorph_disc₂.contMDiff
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 2)
    (s := (c.disc₁ '' ball 0 2 ∪ c.disc₂ '' ball 0 2)ᶜ)
    (t := c.disc₁ '' closedBall 0 1 ∪ c.disc₂ '' closedBall 0 1)
    ((ho₁ _ isOpen_ball).union (ho₂ _ isOpen_ball)).isClosed_compl
    (((isCompact_closedBall _ _).image hc₁.continuous).union
      ((isCompact_closedBall _ _).image hc₂.continuous)).isClosed
    (disjoint_compl_left_iff_subset.2 (union_subset_union
      (image_mono (closedBall_subset_ball one_lt_two))
      (image_mono (closedBall_subset_ball one_lt_two))))
  let H : c.surface.carrier → ℝ := fun y => χ y + (1 - χ y) * h (c.invFun y)
  have hone : ∀ y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier), H =ᶠ[𝓝 y] fun _ => 1 := by
    intro y hy
    have hy' : y ∈ c.disc₁ '' closedBall 0 1 ∪ c.disc₂ '' closedBall 0 1 := by
      rcases hy with rfl | rfl
      exacts [Or.inl ⟨0, by simp, rfl⟩, Or.inr ⟨0, by simp, rfl⟩]
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) y hy'] with z hz
    simp [H, hz]
  have hinv : ∀ y ∉ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier),
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.invFun y := fun y hy =>
    c.contMDiffOn_invFun.contMDiffAt ((toFinite _).isClosed.isOpen_compl.mem_nhds hy)
  have hHs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H := fun y => by
    by_cases hy : y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hone y hy)
    · exact (χ.contMDiff y).add ((contMDiffAt_const.sub (χ.contMDiff y)).mul
        ((hh _).comp y (hinv y hy)))
  have hcap : ∀ y ∈ range c.disc₁ ∪ range c.disc₂, 0 < H y ∧
      (y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier) ∨ 0 < h (c.invFun y)) := by
    intro y hy
    have key : y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier) ∨ 0 < h (c.invFun y) := by
      rcases hy with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> rcases eq_or_ne v 0 with rfl | hv
      exacts [Or.inl (Or.inl rfl), Or.inr (hh₁ v hv), Or.inl (Or.inr rfl), Or.inr (hh₂ v hv)]
    refine ⟨key.elim (fun hy => (hone y hy).self_of_nhds ▸ one_pos) fun hy => ?_, key⟩
    rcases eq_or_lt_of_le (hχ y).1 with h0 | h0
    · simpa [H, ← h0] using hy
    · exact add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_nonneg.2 (hχ y).2) hy.le)
  have hoff : ∀ y ∉ range c.disc₁ ∪ range c.disc₂, H =ᶠ[𝓝 y] h ∘ c.invFun := fun y hy => by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ0) y fun hy' =>
      hy (union_subset_union (image_subset_range _ _) (image_subset_range _ _) hy')] with z hz
    simp [H, hz]
  have hcentre : ∀ y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier),
      y ∈ range c.disc₁ ∪ range c.disc₂ := by
    rintro y (rfl | rfl)
    exacts [Or.inl ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩]
  have hHnonneg : ∀ y, 0 ≤ H y ↔
      y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier) ∨ 0 ≤ h (c.invFun y) := fun y => by
    by_cases hy : y ∈ range c.disc₁ ∪ range c.disc₂
    · exact iff_of_true (hcap y hy).1.le ((hcap y hy).2.imp_right le_of_lt)
    · rw [(hoff y hy).self_of_nhds, comp_apply, or_iff_right fun h => hy (hcentre y h)]
  have hHzero : ∀ y, H y = 0 ↔
      y ∉ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier) ∧ h (c.invFun y) = 0 := fun y => by
    by_cases hy : y ∈ range c.disc₁ ∪ range c.disc₂
    · exact iff_of_false (hcap y hy).1.ne' fun h => (hcap y hy).2.elim h.1 fun h' => h'.ne' h.2
    · rw [(hoff y hy).self_of_nhds, comp_apply, and_iff_right fun h => hy (hcentre y h)]
  have hHreg : ∀ y, H y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) H y) := by
    intro y hy
    have hyD : y ∉ range c.disc₁ ∪ range c.disc₂ := fun h => (hcap y h).1.ne' hy
    obtain ⟨hyC, hy0⟩ := (hHzero y).1 hy
    have hx : c.invFun y ∈ γ.rangeᶜ := c.mapsTo_invFun hyC
    have h1 := c.contMDiffOn_toFun.contMDiffAt (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)
    have h2 : c.invFun ∘ c.toFun =ᶠ[𝓝 (c.invFun y)] id := by
      filter_upwards [γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx] with x hx
        using c.leftInvOn hx
    have h3 : Surjective (mfderiv (𝓡 2) (𝓡 2) c.invFun y) := by
      have h4 := mfderiv_comp (c.invFun y) (g := c.invFun) (f := c.toFun)
        (by rw [c.rightInvOn hyC]; exact (hinv y hyC).mdifferentiableAt (by simp))
        (h1.mdifferentiableAt (by simp))
      rw [h2.mfderiv_eq, mfderiv_id, c.rightInvOn hyC] at h4
      exact fun w => ⟨_, (DFunLike.congr_fun h4 w).symm⟩
    rw [(hoff y hyD).mfderiv_eq, mfderiv_comp y ((hh _).mdifferentiableAt (by simp))
      ((hinv y hyC).mdifferentiableAt (by simp))]
    exact (hreg _ hy0).comp h3
  obtain ⟨_, _, hval, hbij, hbd, ⟨oK⟩, hfac⟩ := exists_superlevelSurface
    (Manifold.Orientation.ofOther c.surface.orientation) hHs hHreg
  let K : Set c.surface.carrier := {y | 0 ≤ H y}
  let i : EuclideanSpace ℝ (Fin 2) → K := fun v => ⟨c.disc₁ v, (hcap _ (Or.inl ⟨v, rfl⟩)).1.le⟩
  let i' : EuclideanSpace ℝ (Fin 2) → K := fun v => ⟨c.disc₂ v, (hcap _ (Or.inr ⟨v, rfl⟩)).1.le⟩
  have hlocal : ∀ {f : EuclideanSpace ℝ (Fin 2) → K}, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
      (Subtype.val ∘ f) → IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ f := by
    intro f hf v
    have hfs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ f := contMDiffOn_univ.1 (hfac hf.contMDiff.contMDiffOn)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun w => hfs w) ?_
    have h1 := ((hf v).mfderivToContinuousLinearEquiv (by simp)).bijective
    have h2 := mfderiv_comp v ((hval (f v)).mdifferentiableAt (by simp))
      ((hfs v).mdifferentiableAt (by simp))
    have h3 : Bijective (mfderiv (𝓡 2) (𝓡 2) (Subtype.val ∘ f) v) := h1
    rw [h2] at h3
    exact (Function.Bijective.of_comp_iff' (hbij (f v)) _).1 h3
  have hmem : ∀ x : K, x ∉ ({i 0, i' 0} : Set K) ↔
      (x : c.surface.carrier) ∉ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier) := fun x =>
    not_congr (or_congr Subtype.ext_iff Subtype.ext_iff)
  have hK : ∀ x ∈ {x | 0 ≤ h x} \ γ.range, 0 ≤ H (c.toFun x) := fun x hx =>
    (hHnonneg _).2 (Or.inr ((c.leftInvOn hx.2).symm ▸ hx.1))
  let σ : X → K := fun x => if hx : 0 ≤ H (c.toFun x) then ⟨c.toFun x, hx⟩ else i 0
  have hσ : ∀ x ∈ {x | 0 ≤ h x} \ γ.range, (σ x : c.surface.carrier) = c.toFun x := fun x hx =>
    congrArg Subtype.val (dif_pos (hK x hx))
  have hφ : ∀ x : K, x ∉ ({i 0, i' 0} : Set K) → c.invFun x ∈ {x | 0 ≤ h x} \ γ.range :=
    fun x hx => ⟨((hHnonneg x).1 x.2).resolve_left ((hmem x).1 hx),
      c.mapsTo_invFun ((hmem x).1 hx)⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance,
    isCompact_iff_compactSpace.1 (isClosed_le continuous_const hHs.continuous).isCompact,
    inferInstance, oK, i, i', fun x => c.invFun x, σ, hlocal c.isLocalDiffeomorph_disc₁,
    fun v w h => c.injective_disc₁ (congrArg Subtype.val h), hlocal c.isLocalDiffeomorph_disc₂,
    fun v w h => c.injective_disc₂ (congrArg Subtype.val h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hd₁, hd₂, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 c.disjoint_discs ⟨v, rfl⟩ ⟨w, congrArg Subtype.val hw⟩
  · exact c.contMDiffOn_invFun.comp hval.contMDiffOn fun x hx => (hmem x).1 hx
  · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (c.contMDiffOn_toFun.continuousOn.mono fun x hx => hx.2).congr hσ
  · exact hφ
  · exact fun x hx => (hmem _).2 (hσ x hx ▸ c.mapsTo_toFun hx.2)
  · exact fun x hx => Subtype.ext ((hσ _ (hφ x hx)).trans (c.rightInvOn ((hmem x).1 hx)))
  · exact fun x hx => (congrArg c.invFun (hσ x hx)).trans (c.leftInvOn hx.2)
  · intro x
    rw [hbd, hmem]
    exact hHzero x
  · intro E H' Z _ _ _ J _ _ g s hgs hg
    exact hfac ((c.contMDiffOn_toFun.comp hg fun z hz => (hφ _ (hgs hz)).2).congr fun z hz =>
      (c.rightInvOn ((hmem _).1 (hgs hz))).symm)

end FurtherProofs.ContactClass
