/-
Pairs of disjoint discs of a layer and weakly reducible splittings of manifolds with boundary.
-/
import Canon.Lemmas.KZ.PuncturedPlane
import Canon.Lemmas.Links2.Proofs.Manifold3.SplittingDiscs

/-!
# Weakly reducible splittings of layers

A layer of a closed three-manifold is a piece `f₀ ≤ 0 ≤ f₂` with boundary, split by the surface
`h = 0`.  The proof of Waldhausen's theorem says that it has a pair when two disjoint essential
two-sided curves of the surface span singular discs, one in the lower and one in the upper part.
The official notion is by essential embedded discs, and a manifold with boundary enters it through
its interior.  The two notions agree.

## Main results

* `Published2.Links.Manifold3.hasPair_iff_isWeaklyReducibleSplitting`
-/

open Set Metric Filter Function Topology WaldhausenSphere TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f₀ h f₂ : N → ℝ}

/-- The interior of a layer, as an open submanifold. -/
def layerInterior (hl : IsLayer f₀ h f₂) : Opens N :=
  ⟨{x | f₀ x < 0 ∧ 0 < f₂ x}, (isOpen_lt hl.contMDiff₀.continuous continuous_const).inter
    (isOpen_lt continuous_const hl.contMDiff₂.continuous)⟩

/-- The surface that splits a layer lies in its interior. -/
theorem mem_layerInterior (hl : IsLayer f₀ h f₂) {x : N} (hx : h x = 0) : x ∈ layerInterior hl :=
  ⟨not_le.1 fun h0 => (hl.pos_of_nonneg₀ x h0).ne' hx, hl.pos_of_nonneg x hx.ge⟩

section Opens

variable {U : Opens N}

/-- A smooth function with regular zeros restricts to one on an open subset. -/
theorem regular_restrict (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : U => h x) ∧
      ∀ x : U, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x : U => h x) x ≠ 0 := by
  refine ⟨hh.comp contMDiff_subtype_val, fun x hx h0 => hreg x hx ?_⟩
  exact (KZ.hasMFDerivAt_comp_subtype_val U
    (hh.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv.symm.trans h0

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- An essential band of the surface `h = 0` that spans a singular disc where the regular function
`H` is nonnegative is the boundary of an essential disc of a piece of the open submanifold `U`, when
`H` vanishes on the surface and is positive only in the piece. -/
theorem exists_isEssentialDiscIn_opens {H : N → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    (hsub : ∀ x, h x = 0 → H x = 0) {K : Set U} (hS : frontier K = {x : U | h x = 0})
    (hU : ∀ x, h x = 0 → ∃ y : U, y ∈ K ∧ (y : N) = x)
    (hK : ∀ x, 0 < H x → h x ≠ 0 ∧ ∃ y : U, y ∈ K ∧ (y : N) = x) {A : Set N}
    (hA : ∀ x ∈ A, 0 ≤ H x) {a : Band h} (ha : a.IsEssential) (hn : a.IsNullIn A) :
    ∃ D : Set U, Manifold3.IsEssentialDiscIn K D ∧ Subtype.val '' (D ∩ frontier K) = a.core := by
  classical
  obtain ⟨F, hF, hFA, hFa⟩ := hn
  obtain ⟨e, he, he', hsrc, hsign, hrim⟩ := Canon.Chartwise.exists_meridianChart_of_isCompact_zeros
    hH hreg (isClosed_eq hH.continuous continuous_const).isCompact (r := 1 / 2) (R := 2)
    (by norm_num) (by norm_num) one_lt_two a.contMDiffOn a.injOn a.exists_leftInverse
    (fun z hz => hsub _ (a.map_eq_zero z hz)) hF (fun z hz => hA _ (hFA hz))
    fun z hz => hFa (mem_sphere_zero_iff_norm.2 hz)
  set f : ℂ → N := fun z => e (z, 0)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ e.source := fun z hz => hsrc ⟨hz, rfl⟩
  have hincl : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ fun z : ℂ => (z, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hcore : ∀ z ∈ sphere (0 : ℂ) 1, h (f z) = 0 := fun z hz =>
    a.core_subset (hrim.subset (mem_image_of_mem f hz))
  have hfK : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ y : U, y ∈ K ∧ (y : N) = f z := by
    intro z hz
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · exact (hK _ ((hsign _ (hmem z hz)).1.2 hlt)).2
    · exact hU _ (hcore z (mem_sphere_zero_iff_norm.2 heq))
  have hfU : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ U := fun z hz => by
    obtain ⟨y, -, hy⟩ := hfK z hz
    exact hy ▸ y.2
  -- the disc as a map into the open submanifold
  let g : ℂ → U := fun z => if hz : f z ∈ U then ⟨f z, hz⟩
    else ⟨f 0, hfU 0 (mem_closedBall_self zero_le_one)⟩
  have hg : ∀ z, f z ∈ U → (g z : N) = f z := fun z hz => by simp only [g, dif_pos hz]
  set V : Set ℂ := {z | (z, (0 : ℝ)) ∈ e.source ∧ f z ∈ U}
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f {z | (z, (0 : ℝ)) ∈ e.source} :=
    he.comp hincl.contMDiffOn fun z hz => hz
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage
    (e.open_source.preimage hincl.continuous) U.isOpen
  have hVb : closedBall 0 1 ⊆ V := fun z hz => ⟨hmem z hz, hfU z hz⟩
  have hgV : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g V := fun z hz =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U g V z).1
      ((hf.mono fun w hw => hw.1).congr (fun w hw => hg w hw.2) z hz)
  have hinj : InjOn g (closedBall 0 1) := fun z hz w hw hzw => by
    have h1 : f z = f w := by rw [← hg z (hfU z hz), hzw, hg w (hfU w hw)]
    exact congrArg Prod.fst (e.injOn (hmem z hz) (hmem w hw) h1)
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g z) := by
    intro z hz
    have hzV := hVb hz
    have hP : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x : U => (e.symm x).1) (g z) := by
      refine (contDiff_fst.contMDiff.contMDiffAt).comp _ (ContMDiffAt.comp _ ?_
        contMDiff_subtype_val.contMDiffAt)
      rw [hg z hzV.2]
      exact he'.contMDiffAt (e.open_target.mem_nhds (e.map_source hzV.1))
    have hid : (fun x : U => (e.symm x).1) ∘ g =ᶠ[𝓝 z] id := by
      filter_upwards [hV.mem_nhds hzV] with w hw
      simp [hg w hw.2, f, e.left_inv hw.1]
    have h1 := mfderiv_comp z (hP.mdifferentiableAt (by simp))
      ((hgV.contMDiffAt (hV.mem_nhds hzV)).mdifferentiableAt (by simp))
    rw [hid.mfderiv_eq, mfderiv_id] at h1
    intro u v huv
    exact (congrArg (fun L => L u) h1).trans
      ((congrArg _ huv).trans (congrArg (fun L => L v) h1).symm)
  have hcirc : g '' closedBall 0 1 ∩ frontier K = g '' sphere 0 1 := by
    rw [hS]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hz0⟩
      rw [mem_ofPred_eq, hg z (hfU z hz)] at hz0
      exact ⟨z, mem_sphere_zero_iff_norm.2 ((hsign _ (hmem z hz)).2.1 (hsub _ hz0)), rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := sphere_subset_closedBall hz
      exact ⟨mem_image_of_mem g hz', by rw [mem_ofPred_eq, hg z (hfU z hz'), hcore z hz]⟩
  have hval : Subtype.val '' (g '' sphere 0 1) = a.core := by
    rw [image_image]
    exact (image_congr fun z hz => hg z (hfU z (sphere_subset_closedBall hz))).trans hrim
  refine ⟨g '' closedBall 0 1, ⟨⟨g, ⟨V, hV, hVb, hgV⟩, hinj, hd, rfl, hcirc.symm⟩, ?_, ?_⟩,
    by rw [hcirc, hval]⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hfK z hz
    have : y = g z := Subtype.ext (hyz.trans (hg z (hfU z hz)).symm)
    exact this ▸ hy
  intro hb
  -- the band as a map into the open submanifold
  have haU : ∀ z ∈ sphere (0 : ℂ) 1, a.toFun z ∈ U := fun z hz => by
    obtain ⟨y, -, hy⟩ := hU _ (a.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)))
    exact hy ▸ y.2
  let b : ℂ → U := fun z => if hz : a.toFun z ∈ U then ⟨a.toFun z, hz⟩ else g z
  have hba : ∀ z ∈ sphere (0 : ℂ) 1, (b z : N) = a.toFun z := fun z hz => by
    simp only [b, dif_pos (haU z hz)]
  obtain ⟨G, hG, hGS, hGb⟩ := CassonGordon.exists_disc_of_boundsDisk hb (a := b)
    (IsInducing.subtypeVal.continuousOn_iff.2 ((a.contMDiffOn.continuousOn.mono fun z hz =>
      Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)).congr hba))
    (fun z hz => by
      obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := hval.superset (mem_image_of_mem a.toFun hz)
      have : g w = b z := Subtype.ext (hy.trans (hba z hz).symm)
      exact ⟨w, sphere_subset_closedBall hw, this⟩)
    (fun z hz => by
      rw [hS, mem_ofPred_eq, hba z hz]
      exact a.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)))
  rw [hS] at hGS
  exact ha ((nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) a.loop).2
    ⟨fun z => G z, continuous_subtype_val.comp_continuousOn hG, fun z hz => hGS hz, fun u => by
      have hu : (u : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
      exact (congrArg Subtype.val (hGb hu)).trans (hba u hu)⟩)

omit [CompactSpace N] in
/-- An essential disc of a piece of the open submanifold `U` is a singular disc of the manifold
whose rim spans none in the surface `h = 0`. -/
theorem exists_singularDisc_of_opens (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hU : ∀ x, h x = 0 → x ∈ U) {K D : Set U}
    (hS : frontier K = {x : U | h x = 0}) (hD : Manifold3.IsEssentialDiscIn K D) :
    ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) (Subtype.val '' K) ∧
      MapsTo F (sphere 0 1) {x | h x = 0} ∧ F '' sphere 0 1 = Subtype.val '' (D ∩ frontier K) ∧
      ¬ ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
        MapsTo G (closedBall 0 1) {x | h x = 0} ∧ EqOn G F (sphere 0 1) := by
  classical
  obtain ⟨hh', hreg'⟩ := regular_restrict (U := U) hh hreg
  obtain ⟨F, hF, hFK, hFS, hFD, hno⟩ := CassonGordon.exists_singularDisc hh' hreg' hS hD
  refine ⟨fun z => F z, continuous_subtype_val.comp_continuousOn hF,
    fun z hz => mem_image_of_mem _ (hFK hz), fun z hz => hFS hz, by rw [← hFD, image_image], ?_⟩
  rintro ⟨G, hG, hGS, hGF⟩
  let G' : ℂ → U := fun z => if hz : G z ∈ U then ⟨G z, hz⟩ else F z
  have hG' : ∀ z ∈ closedBall (0 : ℂ) 1, (G' z : N) = G z := fun z hz => by
    simp only [G', dif_pos (hU _ (hGS hz))]
  refine hno ⟨G', IsInducing.subtypeVal.continuousOn_iff.2 (hG.congr hG'), fun z hz => ?_,
    fun z hz => Subtype.ext ((hG' z (sphere_subset_closedBall hz)).trans (hGF hz))⟩
  rw [mem_ofPred_eq, hG' z hz]
  exact hGS hz

end Opens

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- **Layers with a pair.**  A layer of a closed three-manifold has a pair, as in the proof of
Waldhausen's theorem, exactly when its splitting is weakly reducible in the official sense: in its
interior, essential discs of the two pieces have disjoint boundary circles. -/
theorem hasPair_iff_isWeaklyReducibleSplitting (hl : IsLayer f₀ h f₂) :
    HasPair f₀ h f₂ ↔ Manifold3.IsWeaklyReducibleSplitting
      {x : layerInterior hl | 0 ≤ h x} {x : layerInterior hl | h x ≤ 0} := by
  obtain ⟨hh, hreg⟩ := regular_restrict (U := layerInterior hl) hl.contMDiff hl.regular
  have h₁ := frontier_nonneg hh hreg
  have h₂ := frontier_nonpos hh hreg
  constructor
  · rintro ⟨a, b, ha, hb, han, hbn, hab⟩
    obtain ⟨D, hD, hDa⟩ := exists_isEssentialDiscIn_opens
      (hl.contMDiff₀.mul hl.contMDiff).neg (mfderiv_neg_mul_ne_zero hl.contMDiff₀ hl.contMDiff
        hl.regular₀ hl.regular hl.pos_of_nonneg₀) (fun x hx => by simp [hx]) h₁
      (fun x hx => ⟨⟨x, mem_layerInterior hl hx⟩, hx.ge, rfl⟩)
      (fun x hx => by
        obtain ⟨h0, h1⟩ := (pos_neg_mul_iff hl.pos_of_nonneg₀ x).1 hx
        exact ⟨h1.ne', ⟨x, h0, hl.pos_of_nonneg x h1.le⟩, h1.le, rfl⟩)
      (fun x hx => (nonneg_neg_mul_iff hl.pos_of_nonneg₀ x).2 hx) ha han
    obtain ⟨E, hE, hEb⟩ := exists_isEssentialDiscIn_opens
      (hl.contMDiff.mul hl.contMDiff₂).neg (mfderiv_neg_mul_ne_zero hl.contMDiff hl.contMDiff₂
        hl.regular hl.regular₂ hl.pos_of_nonneg) (fun x hx => by simp [hx]) h₂
      (fun x hx => ⟨⟨x, mem_layerInterior hl hx⟩, hx.le, rfl⟩)
      (fun x hx => by
        obtain ⟨h0, h1⟩ := (pos_neg_mul_iff hl.pos_of_nonneg x).1 hx
        exact ⟨h0.ne, ⟨x, not_le.1 fun h' => (hl.pos_of_nonneg₀ x h').not_gt h0, h1⟩, h0.le, rfl⟩)
      (fun x hx => (nonneg_neg_mul_iff hl.pos_of_nonneg x).2 hx) hb hbn
    refine ⟨D, E, hD, hE, (disjoint_image_iff Subtype.val_injective).1 ?_⟩
    rwa [hDa, hEb]
  · rintro ⟨D, E, hD, hE, hDE⟩
    obtain ⟨F, hF, hFK, hFS, hFD, hFno⟩ := exists_singularDisc_of_opens hl.contMDiff hl.regular
      (fun x hx => mem_layerInterior hl hx) h₁ hD
    obtain ⟨G, hG, hGK, hGS, hGE, hGno⟩ := exists_singularDisc_of_opens hl.contMDiff hl.regular
      (fun x hx => mem_layerInterior hl hx) h₂ hE
    refine hasPair_of_discs hl hF (fun z hz => ?_) hFS hFno hG (fun z hz => ?_) hGS hGno ?_
    · obtain ⟨y, hy, hyz⟩ := hFK hz
      exact hyz ▸ ⟨y.2.1.le, hy⟩
    · obtain ⟨y, hy, hyz⟩ := hGK hz
      exact hyz ▸ ⟨hy, y.2.2.le⟩
    · rw [hFD, hGE]
      exact (disjoint_image_iff Subtype.val_injective).2 hDE

end Published2.Links.Manifold3
