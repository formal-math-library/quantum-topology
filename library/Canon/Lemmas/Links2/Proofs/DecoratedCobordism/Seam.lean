/-
Cobordisms that meet in a seam, in the proofs and officially.
-/
import Canon.Bordism.TwoGluing
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Bordism.MorseGluing
import Canon.Lemmas.Bordism.SeamTopology
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.GluedDiffeomorphism

/-!
# Cobordisms that meet in a seam

A cobordism `N` is glued from two halves that meet in a closed surface.  In the proofs
(`Canon.DecoratedCobordism.IsSeamed`) collars of the surface in the halves make up a bicollar in `N`
below some height.  The official version is `BordismB.IsSeamGluing`, for the same inclusions and the
same collars.

## Main results

* `Published2.Links.DecoratedCobordism.isSeamGluing_iff`: two halves are an official gluing exactly
  when they meet in a seam, for some bicollar and some height.
-/

noncomputable section

open Set Filter Function Topology Manifold
open Canon (collarModel)
open BordismB (IsFaceCollar IsSeamGluing seamBicollar)
open scoped Manifold ContDiff

namespace Published2.Links.DecoratedCobordism

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E'] in
/-- A smooth map with bijective differentials between open sets and a continuous inverse of it are
local diffeomorphisms. -/
theorem isLocalDiffeomorphOn_of_inverse {f : M → N} {g : N → M} {s : Set M} {t : Set N}
    (hs : IsOpen s) (ht : IsOpen t) (hf : ContMDiffOn I J ∞ f s) (hg : ContinuousOn g t)
    (hfs : MapsTo f s t) (hgt : MapsTo g t s) (hl : LeftInvOn g f s) (hr : RightInvOn g f t)
    (hbij : ∀ x ∈ s, Bijective (mfderiv I J f x)) :
    IsLocalDiffeomorphOn I J ∞ f s ∧ IsLocalDiffeomorphOn J I ∞ g t := by
  let Φ : PartialDiffeomorph I J M N ∞ :=
    { toFun := f
      invFun := g
      source := s
      target := t
      map_source' := hfs
      map_target' := hgt
      left_inv' := hl
      right_inv' := hr
      open_source := hs
      open_target := ht
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := Canon.contMDiffOn_of_rightInvOn hs ht hf hg hgt hr
        fun y hy => hbij _ (hgt hy) }
  exact ⟨fun x => ⟨Φ, x.2, fun _ _ => rfl⟩, fun y => ⟨Φ.symm, y.2, fun _ _ => rfl⟩⟩

end Inverse

section Side

variable {F A X : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace A]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) A]
  [TopologicalSpace X]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) X]

/-- A map which continues a collar to a bicollar is an immersion along the face. -/
theorem bijective_mfderiv_of_bicollar {j : A → X}
    (hj : ContMDiff (collarModel 2) (collarModel 2) ∞ j) {c : EuclideanHalfSpace 1 × F → A}
    {σ : ℝ × F → X} {y : F}
    (hσ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ σ (0, y))
    (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) ∞ c (halfLineMk 0, y))
    (h : ∀ q, j (c q) = σ (halfLineCoord q.1, q.2)) :
    Bijective (mfderiv (collarModel 2) (collarModel 2) j (c (halfLineMk 0, y))) := by
  have he : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (Prod.map halfLineCoord (id : F → F)) (halfLineMk 0, y) :=
    ((contMDiff_halfLineCoord (n := 1) _).mdifferentiableAt one_ne_zero).prodMap'
      mdifferentiableAt_id
  have h0 : Prod.map halfLineCoord (id : F → F) (halfLineMk 0, y) = (0, y) :=
    Prod.ext (halfLineCoord_mk_of_nonneg le_rfl) rfl
  have hσ' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ σ
      (Prod.map halfLineCoord (id : F → F) (halfLineMk 0, y)) := h0 ▸ hσ
  have h1 : j ∘ c = σ ∘ Prod.map halfLineCoord (id : F → F) := funext h
  have h2 := mfderiv_comp (halfLineMk 0, y) (hσ'.mdifferentiableAt (by simp)) he
  rw [← h1, mfderiv_comp (halfLineMk 0, y) (hj.mdifferentiable (by simp) _)
    (hc.mdifferentiableAt (by simp))] at h2
  refine (Bijective.of_comp_iff _ (hc.bijective_mfderiv (by simp))).1 ?_
  rw [← ContinuousLinearMap.coe_comp, h2]
  exact (hσ'.bijective_mfderiv (by simp)).comp (bijective_mfderiv_prodMap_halfLineCoord _)

/-- The reflection of a bicollar is a bicollar. -/
theorem isLocalDiffeomorphAt_neg {σ : ℝ × F → X} {q : ℝ × F}
    (hσ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ σ (-q.1, q.2)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ (fun q => σ (-q.1, q.2)) q :=
  (((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr
    (Diffeomorph.refl (𝓡 2) F ∞)).isLocalDiffeomorph q).comp _ _ hσ

variable [IsManifold (collarModel 2) ∞ A] [IsManifold (collarModel 2) ∞ X]

/-- An immersion that preserves orientation off some boundary points preserves orientation. -/
theorem preserves_of_boundary {oA : Manifold.Orientation (collarModel 2) A}
    {oX : Manifold.Orientation (collarModel 2) X} {j : A → X}
    (hj : ContMDiff (collarModel 2) (collarModel 2) ∞ j) {D : Set A}
    (hD : D ⊆ (collarModel 2).boundary A)
    (hb : ∀ p ∈ D, Bijective (mfderiv (collarModel 2) (collarModel 2) j p))
    (h : ∀ p ∉ D, oA.PreservesAt oX j p) : oA.Preserves oX j := by
  intro p
  by_cases hp : p ∈ D
  · refine Manifold.Orientation.preservesAt_of_mem_closure ((hj p).of_le (by simp)) (hb p hp) ?_
    refine closure_mono (fun q hq => h q fun hqD => ?_) ((collarModel 2).dense_interior p)
    exact disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (M := A)) hq (hD hqD)
  · exact h p hp

variable [CompactSpace F] [IsManifold (𝓡 2) ∞ F] [T2Space A] [CompactSpace A] [T2Space X]

omit [IsManifold (collarModel 2) ∞ X] [IsManifold (𝓡 2) ∞ F] in
/-- A bicollar is injective near the surface. -/
theorem exists_injOn_bicollar {σ : ℝ × F → X}
    (hσ : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ σ (0, y))
    (hi : Injective fun y => σ (0, y)) : ∃ b, 0 < b ∧ InjOn σ {q | |q.1| < b} := by
  obtain ⟨T, hT, hTi⟩ := InjOn.exists_mem_nhdsSet (f := σ) (s := {0} ×ˢ univ)
    (by
      rintro ⟨_, y⟩ ⟨rfl, -⟩ ⟨_, y'⟩ ⟨rfl, -⟩ hy
      exact Prod.ext rfl (hi hy)) (isCompact_singleton.prod isCompact_univ)
    (by
      rintro ⟨_, y⟩ ⟨rfl, -⟩
      exact (hσ y).contMDiffAt.continuousAt)
    (by
      rintro ⟨_, y⟩ ⟨rfl, -⟩
      exact (hσ y).exists_injOn)
  obtain ⟨b, hb, hbT⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t (y : F) => (t, y) ∈ T) fun y _ => mem_nhdsSet_iff_forall.1 hT (0, y)
        ⟨rfl, mem_univ _⟩)
  exact ⟨b, hb, hTi.mono fun q hq => hbT (y := q.1) (by simpa using hq) q.2 (mem_univ _)⟩

omit [IsManifold (collarModel 2) ∞ X] in
/-- One side of a bicollar is a collar. -/
theorem isFaceCollar_of_bicollar {j : A → X} (hj : ContMDiff (collarModel 2) (collarModel 2) ∞ j)
    (hji : Injective j) (hjb : ∀ p, Bijective (mfderiv (collarModel 2) (collarModel 2) j p))
    {c : EuclideanHalfSpace 1 × F → A} {σ : ℝ × F → X} {b : ℝ} (hb : 0 < b)
    (hσ : ∀ q, |q.1| < b → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ σ q)
    (hσi : InjOn σ {q | |q.1| < b})
    (hc : ∀ q, halfLineCoord q.1 < b → j (c q) = σ (halfLineCoord q.1, q.2))
    (hside : ∀ p q, |q.1| < b → j p = σ q → 0 ≤ q.1) :
    IsFaceCollar (collarModel 2) (𝓡 2) c := by
  let e : EuclideanHalfSpace 1 × F → ℝ × F := fun q => (halfLineCoord q.1, q.2)
  have he : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ e :=
    (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
  have hei : Injective e := fun q q' h =>
    Prod.ext (halfLine_ext (congrArg (fun z : ℝ × F => z.1) h)) (congrArg (fun z : ℝ × F => z.2) h)
  have hV : IsOpen {q : ℝ × F | |q.1| < b} := isOpen_lt continuous_fst.abs continuous_const
  let U : Set (EuclideanHalfSpace 1 × F) := {q | halfLineCoord q.1 < b}
  have hU : IsOpen U := isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have heU : ∀ q ∈ U, |(e q).1| < b := fun q hq => by
    rwa [abs_of_nonneg (halfLineCoord_nonneg q.1)]
  have h0U : ∀ y : F, ((halfLineMk 0, y) : EuclideanHalfSpace 1 × F) ∈ U := fun y => by
    simpa [U] using hb
  have hcU : ContinuousOn c U :=
    (hj.continuous.isClosedEmbedding hji).isInducing.continuousOn_iff.2 fun q hq =>
      (((hσ _ (heU q hq)).contMDiffAt.continuousAt.comp (f := e)
        he.continuous.continuousAt).continuousWithinAt).congr (fun q hq => hc q hq) (hc q hq)
  have hcI : InjOn c U := fun q hq q' hq' h => hei (hσi (heU q hq) (heU q' hq') (by
    show σ (e q) = σ (e q')
    rw [← hc q hq, ← hc q' hq', h]))
  refine ⟨?_, U, hU, h0U, hcI, ?_⟩
  · refine Continuous.isClosedEmbedding (hcU.comp_continuous (by fun_prop) h0U) fun y y' h => ?_
    exact congrArg Prod.snd (hcI (h0U y) (h0U y') h)
  · rintro ⟨q₀, hq₀⟩
    obtain ⟨Φ, h0, hΦ⟩ := hσ (e q₀) (heU q₀ hq₀)
    let O : Set X := Φ.target ∩ Φ.symm ⁻¹' {q | |q.1| < b}
    have hO : IsOpen O :=
      Φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_target hV
    have hΦO : ∀ x ∈ O, Φ.symm x ∈ Φ.source ∧ σ (Φ.symm x) = x := fun x hx =>
      have h1 : Φ.symm x ∈ Φ.source := Φ.toPartialEquiv.map_target hx.1
      ⟨h1, (hΦ h1).trans (Φ.toPartialEquiv.right_inv hx.1)⟩
    let f : A → EuclideanHalfSpace 1 × F := fun p =>
      (halfLineMk (Φ.symm (j p)).1, (Φ.symm (j p)).2)
    have hef : ∀ p ∈ j ⁻¹' O, e (f p) = Φ.symm (j p) := fun p hp =>
      Prod.ext (halfLineCoord_mk_of_nonneg (hside p _ hp.2 (hΦO _ hp).2.symm)) rfl
    have hΦj : ContMDiffOn (collarModel 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (Φ.symm ∘ j) (j ⁻¹' O) :=
      Φ.symm.contMDiffOn.comp hj.contMDiffOn fun p hp => hp.1
    have hf : ContMDiffOn (collarModel 2) ((𝓡∂ 1).prod (𝓡 2)) ∞ f (j ⁻¹' O) := by
      refine ContMDiffOn.prodMk ?_ (contMDiff_snd.comp_contMDiffOn hΦj)
      rw [contMDiffOn_iff_halfLineCoord_comp]
      exact (contMDiff_fst.comp_contMDiffOn hΦj).congr fun p hp => congrArg Prod.fst (hef p hp)
    have hs : IsOpen (j ⁻¹' O) := hO.preimage hj.continuous
    have ht : IsOpen (U ∩ e ⁻¹' Φ.source) := hU.inter (Φ.open_source.preimage he.continuous)
    have hct : ∀ q ∈ U ∩ e ⁻¹' Φ.source, j (c q) ∈ O ∧ Φ.symm (j (c q)) = e q := by
      rintro q ⟨hq, hqΦ⟩
      have h1 : j (c q) = Φ (e q) := (hc q hq).trans (hΦ hqΦ)
      have h2 : Φ.symm (j (c q)) = e q := by
        rw [h1]
        exact Φ.toPartialEquiv.left_inv hqΦ
      refine ⟨⟨h1 ▸ Φ.toPartialEquiv.map_source hqΦ, ?_⟩, h2⟩
      show |(Φ.symm (j (c q))).1| < b
      rw [h2]
      exact heU q hq
    have hfc : ∀ p ∈ j ⁻¹' O, f p ∈ U ∩ e ⁻¹' Φ.source := fun p hp => by
      refine ⟨?_, ?_⟩
      · exact (congrArg Prod.fst (hef p hp)).trans_lt ((le_abs_self _).trans_lt hp.2)
      · rw [mem_preimage, hef p hp]
        exact (hΦO _ hp).1
    have hσf : ∀ p ∈ j ⁻¹' O, σ (e (f p)) = j p := fun p hp => by
      rw [hef p hp]
      exact (hΦO _ hp).2
    refine (isLocalDiffeomorphOn_of_inverse (f := f) hs ht hf (hcU.mono inter_subset_left) hfc
      (fun q hq => (hct q hq).1) (fun p hp => hji ?_) (fun q hq => hei ?_) fun p hp => ?_).2
        ⟨q₀, hq₀, h0⟩
    · exact (hc _ (hfc p hp).1).trans (hσf p hp)
    · exact (hef _ (hct q hq).1).trans (hct q hq).2
    · have hfd := (hf.contMDiffAt (hs.mem_nhds hp)).mdifferentiableAt (by simp)
      have hσd := ((hσ _ (heU _ (hfc p hp).1)).mdifferentiableAt (by simp)).comp (f p)
        (he.mdifferentiable (by simp) (f p))
      have h1 : (σ ∘ e) ∘ f =ᶠ[𝓝 p] j := eventually_of_mem (hs.mem_nhds hp) hσf
      have h2 := hjb p
      rw [← h1.mfderiv_eq, mfderiv_comp p hσd hfd] at h2
      let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
        (mfderiv (collarModel 2) ((𝓡∂ 1).prod (𝓡 2)) f p).toLinearMap
      have h3 : Injective L := Injective.of_comp h2.1
      have h4 : Surjective L :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h3
      exact ⟨h3, h4⟩

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] [T2Space A] in
/-- Off a closed set an injective immersion that covers the rest is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_cover {j : A → X}
    (hj : ContMDiff (collarModel 2) (collarModel 2) ∞ j) (hji : Injective j)
    (hjb : ∀ p, Bijective (mfderiv (collarModel 2) (collarModel 2) j p)) {C : Set X}
    (hC : IsClosed C) (hcov : Cᶜ ⊆ range j) {p : A} (hp : j p ∉ C) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ j p := by
  have : Nonempty A := ⟨p⟩
  have hinv : ∀ x ∈ Cᶜ, j (invFun j x) = x := fun x hx => invFun_eq (hcov hx)
  exact (isLocalDiffeomorphOn_of_inverse (f := j) (g := invFun j)
    (hC.isOpen_compl.preimage hj.continuous) hC.isOpen_compl hj.contMDiffOn
    ((hj.continuous.isClosedEmbedding hji).isInducing.continuousOn_iff.2
      (continuousOn_id.congr hinv)) (fun _ h => h) (fun x hx => by rwa [mem_preimage, hinv x hx])
    (fun x _ => leftInverse_invFun hji x) hinv fun x _ => hjb x).1 ⟨p, hp⟩

end Side

/-- The points of a collar on its face. -/
theorem image_face {F A : Type} {c : F × EuclideanHalfSpace 1 → A} {f : F → A}
    (h : ∀ y, c (y, 0) = f y) : (c ∘ Prod.swap) '' {p | p.1.1 0 = 0} = range f := by
  ext p
  constructor
  · rintro ⟨⟨t, y⟩, ht, rfl⟩
    obtain rfl : t = 0 := halfLine_ext ht
    exact ⟨y, (h y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(0, y), rfl, h y⟩

section Seam

variable {r : ℕ} [r.AtLeastTwo] {S T U : Canon.DecoratedSurface r}
  {M₁ : Canon.DecoratedCobordism S T} {M₂ : Canon.DecoratedCobordism T U}
  {N : Canon.DecoratedCobordism S U} {j₁ : M₁.Carrier → N.Carrier} {j₂ : M₂.Carrier → N.Carrier}
  {c₁ : T.surface.Collar → M₁.Carrier} {c₂ : T.surface.Collar → M₂.Carrier}

/-- The halves of an official gluing meet in a seam. -/
theorem exists_isSeamed (h₁ : ∀ y, c₁ (y, 0) = M₁.bordism.outFace y)
    (h₂ : ∀ y, c₂ (y, 0) = M₂.bordism.inFace y)
    (h : IsSeamGluing (collarModel 2) (𝓡 2) (c₁ ∘ Prod.swap) (c₂ ∘ Prod.swap)
        (.ofOther M₁.bordism.orientation) (.ofOther M₂.bordism.orientation)
        (.ofOther N.bordism.orientation) j₁ j₂) :
    ∃ a, Canon.DecoratedCobordism.IsSeamed M₁ M₂ N j₁ j₂ c₁ c₂
      (seamBicollar (c₁ ∘ Prod.swap) (c₂ ∘ Prod.swap) j₁ j₂ ∘ Prod.swap) a := by
  have hσ := h.2.2.2.2.2.1
  have h0 : halfLineMk 0 = 0 := halfLine_ext (halfLineCoord_mk_of_nonneg le_rfl)
  have hf₁ (y) : (c₁ ∘ Prod.swap) (halfLineMk 0, y) = M₁.bordism.outFace y := h0 ▸ h₁ y
  have hf₂ (y) : (c₂ ∘ Prod.swap) (halfLineMk 0, y) = M₂.bordism.inFace y := h0 ▸ h₂ y
  have hface (y) : j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y) :=
    (h.2.2.1.2 _ _).2 ⟨y, (hf₁ y).symm, (hf₂ y).symm⟩
  obtain ⟨a, ha, hσa⟩ := Metric.eventually_nhds_iff.1
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t (y : T.surface.carrier) => IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2))
        (collarModel 2) ∞ (seamBicollar (c₁ ∘ Prod.swap) (c₂ ∘ Prod.swap) j₁ j₂) (t, y))
      fun y _ => by
        obtain ⟨Φ, hy, hΦ⟩ := hσ y
        exact eventually_of_mem (Φ.open_source.mem_nhds hy) fun q hq => ⟨Φ, hq, hΦ⟩)
  refine ⟨a, ⟨h.contMDiff_left, h.contMDiff_right, h.2.1.1, h.2.1.2, ?_, ?_, h.2.2.1.1, ?_,
    hface, h₁, h₂, ha, fun q hq => ?_, fun q _ => ⟨?_, ?_⟩⟩⟩
  · rw [← Manifold.Orientation.preserves_ofOther_iff]
    refine preserves_of_boundary h.contMDiff_left (D := range M₁.bordism.outFace)
      (range_subset_iff.2 M₁.bordism.outFace_mem_boundary) ?_ fun p hp =>
        (h.2.2.2.1 p (image_face h₁ ▸ hp)).2
    rintro _ ⟨y, rfl⟩
    rw [← hf₁]
    exact bijective_mfderiv_of_bicollar h.contMDiff_left
      (σ := fun q => seamBicollar (c₁ ∘ Prod.swap) (c₂ ∘ Prod.swap) j₁ j₂ (-q.1, q.2))
      (isLocalDiffeomorphAt_neg (by simpa using hσ y)) (h.2.2.2.2.2.2.1.isLocalDiffeomorphAt y)
      fun q => (BordismB.seamBicollar_neg_coord _ _ _ _ q).symm
  · rw [← Manifold.Orientation.preserves_ofOther_iff]
    refine preserves_of_boundary h.contMDiff_right (D := range M₂.bordism.inFace)
      (range_subset_iff.2 M₂.bordism.inFace_mem_boundary) ?_ fun p hp =>
        (h.2.2.2.2.1 p (image_face h₂ ▸ hp)).2
    rintro _ ⟨y, rfl⟩
    rw [← hf₂]
    exact bijective_mfderiv_of_bicollar h.contMDiff_right (hσ y)
      (h.2.2.2.2.2.2.2.isLocalDiffeomorphAt y) fun q => (h.seamBicollar_coord q).symm
  · ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, q, hq⟩
      obtain ⟨y, rfl, -⟩ := (h.2.2.1.2 p q).1 hq.symm
      exact ⟨_, ⟨y, rfl⟩, congrArg j₁ (hf₁ y).symm⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, _, (hface y).symm⟩
  · exact ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) T.surface.carrier ℝ ∞).isLocalDiffeomorph q).comp
      _ _ (hσa (y := q.2) (by simpa using hq) q.1 (mem_univ _))
  · exact (BordismB.seamBicollar_neg_coord (c₁ ∘ Prod.swap) (c₂ ∘ Prod.swap) j₁ j₂ q.swap).symm
  · exact (h.seamBicollar_coord q.swap).symm

/-- Halves that meet in a seam are an official gluing. -/
theorem isSeamGluing_of_isSeamed {σ : T.surface.carrier × ℝ → N.Carrier} {a : ℝ}
    (h : Canon.DecoratedCobordism.IsSeamed M₁ M₂ N j₁ j₂ c₁ c₂ σ a) :
    IsSeamGluing (collarModel 2) (𝓡 2) (c₁ ∘ Prod.swap) (c₂ ∘ Prod.swap)
        (.ofOther M₁.bordism.orientation) (.ofOther M₂.bordism.orientation)
        (.ofOther N.bordism.orientation) j₁ j₂ := by
  have h0 : halfLineMk 0 = 0 := halfLine_ext (halfLineCoord_mk_of_nonneg le_rfl)
  have hf₁ (y) : (c₁ ∘ Prod.swap) (halfLineMk 0, y) = M₁.bordism.outFace y := h0 ▸ h.collar₁ y
  have hf₂ (y) : (c₂ ∘ Prod.swap) (halfLineMk 0, y) = M₂.bordism.inFace y := h0 ▸ h.collar₂ y
  have hmeet : ∀ p q, j₁ p = j₂ q → ∃ y, p = M₁.bordism.outFace y ∧ q = M₂.bordism.inFace y := by
    intro p q hpq
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := h.inter.le ⟨mem_range_self p, hpq ▸ mem_range_self q⟩
    exact ⟨y, (h.injective₁ hy).symm, h.injective₂ (hpq.symm.trans (hy.symm.trans (h.face y)))⟩
  have hb₁ := fun p => (h.preserves₁ p).bijective
  have hb₂ := fun p => (h.preserves₂ p).bijective
  have hσ : ∀ q : ℝ × T.surface.carrier, |q.1| < a →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ (σ ∘ Prod.swap) q := fun q hq =>
    ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ T.surface.carrier ∞).isLocalDiffeomorph q).comp
      _ _ (h.isLocalDiffeomorphAt q.swap hq)
  have hσ0 : ∀ y, σ (y, 0) = j₁ (M₁.bordism.outFace y) := fun y => by
    have := (h.rel (y, 0) h.pos).1
    rw [h.collar₁] at this
    simpa using this.symm
  obtain ⟨b, hb, hba, hσi⟩ : ∃ b, 0 < b ∧ b ≤ a ∧ InjOn (σ ∘ Prod.swap)
      {q : ℝ × T.surface.carrier | |q.1| < b} := by
    obtain ⟨b, hb, hbi⟩ := exists_injOn_bicollar (fun y => hσ (0, y) (by simpa using h.pos))
      fun y y' hy => M₁.bordism.injective_outFace
        (h.injective₁ ((hσ0 y).symm.trans (hy.trans (hσ0 y'))))
    exact ⟨min a b, lt_min h.pos hb, min_le_left _ _,
      hbi.mono fun q (hq : |q.1| < min a b) => hq.trans_le (min_le_right _ _)⟩
  have hside₁ : ∀ q : EuclideanHalfSpace 1 × T.surface.carrier, halfLineCoord q.1 < b →
      j₁ ((c₁ ∘ Prod.swap) q) = σ (q.2, -halfLineCoord q.1) := fun q hq =>
    (h.rel q.swap (hq.trans_le hba)).1
  have hside₂ : ∀ q : EuclideanHalfSpace 1 × T.surface.carrier, halfLineCoord q.1 < b →
      j₂ ((c₂ ∘ Prod.swap) q) = σ (q.2, halfLineCoord q.1) := fun q hq =>
    (h.rel q.swap (hq.trans_le hba)).2
  refine ⟨⟨h.contMDiff₁.continuous, h.contMDiff₂.continuous⟩, ⟨h.injective₁, h.injective₂⟩,
    ⟨h.union, fun p q => ⟨fun hpq => ?_, ?_⟩⟩, fun p hp => ⟨?_, ?_⟩, fun p hp => ⟨?_, ?_⟩,
    fun y => ?_, ?_, ?_⟩
  · obtain ⟨y, rfl, rfl⟩ := hmeet p q hpq
    exact ⟨y, (hf₁ y).symm, (hf₂ y).symm⟩
  · rintro ⟨y, rfl, rfl⟩
    rw [hf₁, hf₂, h.face]
  · refine isLocalDiffeomorphAt_of_cover h.contMDiff₁ h.injective₁ hb₁
      (isCompact_range h.contMDiff₂.continuous).isClosed
      (compl_subset_iff_union.2 (union_comm _ _ ▸ h.union)) ?_
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl, -⟩ := hmeet p q hq.symm
    exact hp (image_face h.collar₁ ▸ mem_range_self y)
  · exact (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 h.preserves₁ p
  · refine isLocalDiffeomorphAt_of_cover h.contMDiff₂ h.injective₂ hb₂
      (isCompact_range h.contMDiff₁.continuous).isClosed
      (compl_subset_iff_union.2 h.union) ?_
    rintro ⟨q, hq⟩
    obtain ⟨y, -, rfl⟩ := hmeet q p hq
    exact hp (image_face h.collar₂ ▸ mem_range_self y)
  · exact (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 h.preserves₂ p
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hσ (0, y) (by simpa using h.pos)) ?_
    filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds
      (show |((0 : ℝ), y).1| < b by simpa using hb)] with q hq
    have hq' : |q.1| < b := hq
    unfold seamBicollar
    split_ifs with hq0
    · have hm : halfLineCoord (halfLineMk (-q.1)) = -q.1 :=
        halfLineCoord_mk_of_nonneg (neg_nonneg.2 hq0)
      rw [hside₁ _ (by rw [hm]; exact (neg_le_abs _).trans_lt hq'), hm, neg_neg]
      rfl
    · have hm : halfLineCoord (halfLineMk q.1) = q.1 :=
        halfLineCoord_mk_of_nonneg (not_le.1 hq0).le
      rw [hside₂ _ (by rw [hm]; exact (le_abs_self _).trans_lt hq'), hm]
      rfl
  · have habs : ∀ q : ℝ × T.surface.carrier, |q.1| < b → |(-q.1, q.2).1| < b := fun q hq =>
      (abs_neg q.1).trans_lt hq
    refine isFaceCollar_of_bicollar (σ := fun q => (σ ∘ Prod.swap) (-q.1, q.2)) h.contMDiff₁
      h.injective₁ hb₁ hb
      (fun q hq => isLocalDiffeomorphAt_neg (hσ (-q.1, q.2) ((habs q hq).trans_le hba)))
      (fun q hq q' hq' hqq => ?_) hside₁ fun p q hq hpq => not_lt.1 fun hq0 => ?_
    · have := hσi (habs q hq) (habs q' hq') hqq
      exact Prod.ext (neg_injective (congrArg Prod.fst this)) (congrArg (fun z => z.2) this)
    · have hm : halfLineCoord (halfLineMk (-q.1)) = -q.1 :=
        halfLineCoord_mk_of_nonneg (neg_nonneg.2 hq0.le)
      have h1 : j₂ ((c₂ ∘ Prod.swap) (halfLineMk (-q.1), q.2)) = σ (q.2, -q.1) := by
        rw [hside₂ _ (by rw [hm]; exact (neg_le_abs _).trans_lt hq), hm]
      obtain ⟨y, rfl, -⟩ := hmeet p _ (hpq.trans h1.symm)
      exact (neg_pos.2 hq0).ne' (congrArg Prod.fst
        (hσi (habs q hq) (by simpa using hb : ((0 : ℝ), y) ∈ _) (hpq.symm.trans (hσ0 y).symm)))
  · refine isFaceCollar_of_bicollar h.contMDiff₂ h.injective₂ hb₂ hb
      (fun q hq => hσ q (hq.trans_le hba)) hσi hside₂ fun p q hq hpq => not_lt.1 fun hq0 => ?_
    have hm : halfLineCoord (halfLineMk (-q.1)) = -q.1 :=
      halfLineCoord_mk_of_nonneg (neg_nonneg.2 hq0.le)
    have h1 : j₁ ((c₁ ∘ Prod.swap) (halfLineMk (-q.1), q.2)) = σ (q.2, q.1) := by
      rw [hside₁ _ (by rw [hm]; exact (neg_le_abs _).trans_lt hq), hm, neg_neg]
    obtain ⟨y, hy, -⟩ := hmeet _ p (h1.trans hpq.symm)
    exact hq0.ne (congrArg Prod.fst (hσi hq (by simpa using hb : ((0 : ℝ), y) ∈ _)
      (h1.symm.trans ((congrArg j₁ hy).trans (hσ0 y).symm))))

/-- **Halves that meet in a seam.**  Let `c₁` and `c₂` extend the parametrisations of the common
surface of two cobordisms.  The cobordism `N`, with the maps `j₁` and `j₂`, is an official gluing of
the two along the germs of `c₁` and `c₂` exactly when the two are halves of `N` which meet in a
seam, for some bicollar and some height. -/
theorem isSeamGluing_iff (h₁ : ∀ y, c₁ (y, 0) = M₁.bordism.outFace y)
    (h₂ : ∀ y, c₂ (y, 0) = M₂.bordism.inFace y) :
    IsSeamGluing (collarModel 2) (𝓡 2) (c₁ ∘ Prod.swap) (c₂ ∘ Prod.swap)
        (.ofOther M₁.bordism.orientation) (.ofOther M₂.bordism.orientation)
        (.ofOther N.bordism.orientation) j₁ j₂ ↔
      ∃ σ a, Canon.DecoratedCobordism.IsSeamed M₁ M₂ N j₁ j₂ c₁ c₂ σ a :=
  ⟨fun h => ⟨_, exists_isSeamed h₁ h₂ h⟩, fun ⟨_, _, h⟩ => isSeamGluing_of_isSeamed h⟩

end Seam

end Published2.Links.DecoratedCobordism

end
