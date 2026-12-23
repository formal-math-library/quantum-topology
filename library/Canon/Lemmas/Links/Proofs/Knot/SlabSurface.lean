/-
Surfaces between two links as zero sets of sections, and link cobordisms of a given genus.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.TrackOrientation
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.SlabEuler
import Canon.Lemmas.LevineTristram.CobordismSection
import Canon.Lemmas.LevineTristram.SlabLevelFunction
import Canon.Published.LinkCobordism.HasGenus

/-!
# Slab surfaces and link cobordisms

A surface of genus `g` between two links of `ℝ³` is described twice.  `Knot.SlabSurface L₀ L₁ g` is
the zero set of a section with simple zeros, whose zeros at the heights `0` and `1` are the points
of the two links; `Published.LinkCobordism.HasGenus` says that an oriented link cobordism, a product
near both ends, is connected of genus `g`.

The two describe the same surfaces, with two differences.  A slab surface need not be a product near
its ends; it becomes one when its heights are slowed down there.  And it depends on the two links
only through their sets of points, not on the directions of their components.

## Main results

* `Published.Links.SlabSurface.nonempty_slabSurface_iff`: there is a slab surface of genus `g`
  exactly when there is a link cobordism of genus `g`, for some directions of the components.
* `Published.Links.SlabSurface.exists_linkCobordism`: the cobordism of a slab surface.
* `Published.Links.SlabSurface.exists_slabSurface`: a cobordism is the zero set of a slab surface.
* `Published.Links.SlabSurface.exists_slabSurface_reverse`: the directions of the links matter to
  cobordisms only.
-/

open Set Lasagna.GlTwo
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

namespace Published.Links.SlabSurface

variable {n n₀ n₁ g : ℕ} {L₀ : Knot.Link (𝓡 3) R3 n₀} {L₁ : Knot.Link (𝓡 3) R3 n₁}

/-! ### The directions of a level -/

/-- A link that runs along the level of a family over a regular parameter becomes the level link
after some of its components have been reversed. -/
theorem exists_isLevelLink_reorient {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {W : LevelFamily Q} {q : Q} (hq : W.IsRegular q) (L : Knot.Link (𝓡 3) R3 n)
    (hL : L.carrier = {x | (q, x) ∈ W.carrier}) :
    ∃ ε : Fin n → Bool, W.IsLevelLink q ⟨n, L.reorient ε⟩ := by
  obtain ⟨⟨m, c⟩, hc, hpos⟩ := LevelFamily.exists_isLevelLink hq
  obtain rfl : n = m := L.eq_of_carrier_eq c (hL.trans hc.symm)
  obtain ⟨σ, hσ⟩ := Knot.Link.exists_perm_range_subset_of_carrier_eq c L (hc.trans hL.symm)
  have hex : ∀ i, ∃ t r : ℝ, L i 0 = c (σ i) t ∧ r ≠ 0 ∧ deriv (L i) 0 = r • deriv (c (σ i)) t :=
    fun i => Knot.Link.exists_ne_zero_smul_deriv_of_range_subset (c.contDiff _) (c.periodic _)
      (c.deriv_ne_zero _) (fun _ _ h => (c.injective h).2) (L.contDiff i) (hσ i)
      (L.deriv_ne_zero i 0)
  choose τ r hval hr hd using hex
  set ε : Fin n → Bool := fun i => decide (r i < 0)
  have hφ : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
        ∀ t, (L.reorient ε) i t = c (σ i) (φ t) := fun i => by
    refine Knot.Link.exists_reparam_of_range_subset (c.contDiff _) (c.periodic _)
      (c.deriv_ne_zero _) (fun _ _ h => (c.injective h).2) ((L.reorient ε).contDiff i)
      ((L.reorient ε).periodic i) ((L.reorient ε).deriv_ne_zero i)
      (fun _ _ h => ((L.reorient ε).injective h).2) ?_ ⟨0, τ i, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact hσ i ⟨_, rfl⟩
    · by_cases hneg : r i < 0
      · have hfun : (L.reorient ε) i = fun t => L i (-t) := by
          funext t
          simp [ε, Knot.Link.flip, hneg]
        rw [hfun, deriv_comp_neg]
        simp only [neg_zero]
        exact ⟨hval i, -r i, by linarith, by rw [hd, neg_smul]⟩
      · have hfun : (L.reorient ε) i = L i := by
          funext t
          simp [ε, Knot.Link.flip, hneg]
        rw [hfun]
        exact ⟨hval i, r i, lt_of_le_of_ne (not_lt.1 hneg) (hr i).symm, hd i⟩
  choose φ hφ hφpos _ hφc using hφ
  refine ⟨ε, (Knot.Link.carrier_reorient L ε).trans hL, fun U g hg i s hU a b ha hb => ?_⟩
  have hds : deriv ((L.reorient ε) i) s = deriv (φ i) s • deriv (c (σ i)) (φ i s) := by
    rw [show ((L.reorient ε) i : ℝ → R3) = c (σ i) ∘ φ i from funext (hφc i)]
    exact ((((c.contDiff _).differentiable (by simp)).differentiableAt.hasDerivAt).scomp s
      (((hφ i).differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
  have hp : 0 < planeDet (deriv (c (σ i)) (φ i s)) a b := by
    have e : (L.reorient ε) i s = c (σ i) (φ i s) := hφc i s
    refine hpos U g hg (σ i) (φ i s) ?_ a b ?_ ?_
    · exact e ▸ hU
    · exact e ▸ ha
    · exact e ▸ hb
  change 0 < planeDet (deriv ((L.reorient ε) i) s) a b
  have hmul : planeDet (deriv ((L.reorient ε) i) s) a b =
      deriv (φ i) s * planeDet (deriv (c (σ i)) (φ i s)) a b := by
    rw [hds]
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hmul]
  exact mul_pos (hφpos i s) hp

/-! ### The family of the levels of a function -/

/-- The linear map that puts the height last. -/
def heightLast : (PUnit.{1} × ℝ) × R3 →L[ℝ] R3 × ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The derivative of the equation of the levels of a function. -/
theorem fderiv_equation {u : R3 × ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (p v : (PUnit.{1} × ℝ) × R3) :
    fderiv ℝ (Complex.equivRealProdCLM ∘ u ∘ heightLast) p v =
      Complex.equivRealProdCLM (fderiv ℝ u (heightLast p) (heightLast v)) := by
  have h : HasFDerivAt (u ∘ heightLast) ((fderiv ℝ u (heightLast p)).comp heightLast) p :=
    (hu.differentiable (by simp) _).hasFDerivAt.comp p heightLast.hasFDerivAt
  rw [(Complex.equivRealProdCLM.hasFDerivAt.comp p h).fderiv]
  rfl

/-- The zeros of a complex function on `ℝ³ × ℝ`, regular and bounded in space, as a family of
levels over the heights. -/
def zeroFamily {u : R3 × ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hfar : ∃ R, ∀ x t, R ≤ ‖x‖ → u (x, t) = 1)
    (hreg : ∀ p, u p = 0 → Function.Surjective (fderiv ℝ u p)) :
    LevelFamily (PUnit.{1} × ℝ) where
  dom := univ
  isOpen_dom' := isOpen_univ
  carrier := {y | u (heightLast y) = 0}
  proper' K _ hK := by
    obtain ⟨R, hR⟩ := hfar
    refine (hK.prod (isCompact_closedBall (0 : R3) R)).of_isClosed_subset
      ((isClosed_eq (hu.continuous.comp heightLast.continuous) continuous_const).inter
        (hK.isClosed.prod isClosed_univ)) ?_
    rintro ⟨q, x⟩ ⟨hx, hq, -⟩
    refine ⟨hq, mem_closedBall_zero_iff.2 (le_of_not_gt fun h => ?_)⟩
    have h1 : u (x, q.2) = 0 := hx
    rw [hR x q.2 h.le] at h1
    exact one_ne_zero h1
  IsEquation U g := U = univ ∧ g = Complex.equivRealProdCLM ∘ u ∘ heightLast
  isEquation' := by
    rintro U g ⟨rfl, rfl⟩
    refine ⟨isOpen_univ, (Complex.equivRealProdCLM.contDiff.comp
      (hu.comp heightLast.contDiff)).contDiffOn, fun p _ => ?_, fun p hp => ?_⟩
    · simp [Complex.ext_iff]
    · intro y
      obtain ⟨⟨v, r⟩, h⟩ := hreg _ hp.2 (Complex.equivRealProdCLM.symm y)
      refine ⟨((⟨⟩, r), v), (fderiv_equation hu p _).trans ?_⟩
      rw [show heightLast ((⟨⟩, r), v) = (v, r) from rfl, h,
        ContinuousLinearEquiv.apply_symm_apply]
  exists_equation' := fun p _ _ => ⟨univ, _, ⟨rfl, rfl⟩, trivial⟩
  compatible' := by
    rintro U g U' g' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ p - - - a b ha hb
    rw [ha, hb]
    simp [pairDet]

/-- A height is a regular parameter when the function is regular at the zeros of its slice. -/
theorem isRegular_zeroFamily {u : R3 × ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hfar : ∃ R, ∀ x t, R ≤ ‖x‖ → u (x, t) = 1)
    (hreg : ∀ p, u p = 0 → Function.Surjective (fderiv ℝ u p)) {t : ℝ}
    (ht : ∀ x, u (x, t) = 0 → Function.Surjective (fderiv ℝ (fun y => u (y, t)) x)) :
    (zeroFamily hu hfar hreg).IsRegular (⟨⟩, t) := by
  refine ⟨trivial, ?_⟩
  rintro U g ⟨rfl, rfl⟩ x ⟨-, hx⟩ y
  obtain ⟨v, hv⟩ := ht x hx (Complex.equivRealProdCLM.symm y)
  refine ⟨v, (fderiv_equation hu _ _).trans ?_⟩
  have hd : fderiv ℝ (fun y => u (y, t)) x = _ :=
    ((hu.differentiable (by simp) (x, t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
  rw [hd] at hv
  exact (congrArg _ hv).trans (ContinuousLinearEquiv.apply_symm_apply _ _)

/-- **A slab surface is a link cobordism**, once its heights have been slowed down near the ends:
for suitable directions of the two links. -/
theorem exists_linkCobordism (T : Knot.SlabSurface L₀ L₁ g) :
    ∃ (ε₀ : Fin n₀ → Bool) (ε₁ : Fin n₁ → Bool)
      (S : Knot.LinkCobordism (L₀.reorient ε₀) (L₁.reorient ε₁)),
      S.carrier = {z | T.sect (z.1, restProfile z.2) = 0} ∧ LinkCobordism.HasGenus S g := by
  obtain ⟨u, hu, hu0, hlo, hhi, hfar, hreg⟩ := T.exists_function
  set W := zeroFamily hu hfar hreg
  have hmem : ∀ t x, (((⟨⟩, t), x) : (PUnit.{1} × ℝ) × R3) ∈ W.carrier ↔ T.sect (x, t) = 0 :=
    fun t x => hu0 (x, t)
  have h0 : W.IsRegular (⟨⟩, 0) := isRegular_zeroFamily hu hfar hreg fun x hx =>
    Knot.surjective_fderiv_slice hu (uniqueDiffWithinAt_Iic 0) (fun y t ht => hlo y t ht)
      (hreg _ hx)
  have h1 : W.IsRegular (⟨⟩, 1) := isRegular_zeroFamily hu hfar hreg fun x hx =>
    Knot.surjective_fderiv_slice hu (uniqueDiffWithinAt_Ici 1) (fun y t ht => hhi y t ht)
      (hreg _ hx)
  obtain ⟨ε₀, hε₀⟩ := exists_isLevelLink_reorient h0 L₀
    (Set.ext fun x => (T.sect_zero_eq_zero_iff x).symm.trans (hmem 0 x).symm)
  obtain ⟨ε₁, hε₁⟩ := exists_isLevelLink_reorient h1 L₁
    (Set.ext fun x => (T.sect_one_eq_zero_iff x).symm.trans (hmem 1 x).symm)
  set γ : ℝ → PUnit.{1} × ℝ := fun t => (⟨⟩, 0 + restProfile t * (1 - 0))
  have hγt : ∀ t, γ t = (⟨⟩, restProfile t) := fun t => by simp [γ]
  have hγ : W.IsTransversal γ := by
    have h := LevelFamily.isTransversal_restPath (W := W) (⟨⟩, 0) (⟨⟩, 1) (fun _ _ => trivial) h0 h1
      (by
        rintro r - U g ⟨rfl, rfl⟩ x ⟨-, hx⟩ y
        obtain ⟨v, hv⟩ := hreg _ hx (Complex.equivRealProdCLM.symm y)
        refine ⟨v, (fderiv_equation hu _ _).trans ?_⟩
        rw [← ContinuousLinearEquiv.eq_symm_apply, ← hv]
        congr 1
        simp [heightLast])
    convert h using 1
    funext t
    simp [γ]
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism hγ
    (L := ⟨n₀, L₀.reorient ε₀⟩) (M := ⟨n₁, L₁.reorient ε₁⟩)
    (by rwa [hγt, restProfile_of_le (by norm_num)]) (by rwa [hγt, restProfile_of_ge (by norm_num)])
  have hcar : S.carrier = {z | T.sect (z.1, restProfile z.2) = 0} := by
    rw [hS.1]
    ext z
    rw [mem_ofPred_eq, pathPoint, hγt, hmem]
    rfl
  refine ⟨ε₀, ε₁, S, hcar, ?_⟩
  obtain ⟨e⟩ := LevelFamily.exists_timeSlab_homeomorph_between (W := W) zero_lt_one h0 h1
    fun _ _ => trivial
  have hsurf : S.surface = W.timeSlab ⟨⟩ fun t => 0 + restProfile t * (1 - 0) := by
    rw [Knot.LinkCobordism.surface, hS.1]
    rfl
  have hbet : W.between ⟨⟩ 0 1 = {p | T.sect p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} :=
    Set.ext fun p => and_congr (hmem p.2 p.1) Iff.rfl
  exact T.isOfType.of_homeomorph
    (((Homeomorph.setCongr hsurf).trans e).trans (Homeomorph.setCongr hbet)).symm

/-- **The surface of a link cobordism is a slab surface**, for any choice of directions of the two
links: it is the zero set of a section. -/
theorem exists_slabSurface {M₀ : Knot.Link (𝓡 3) R3 n₀} {M₁ : Knot.Link (𝓡 3) R3 n₁}
    (h₀ : M₀.carrier = L₀.carrier) (h₁ : M₁.carrier = L₁.carrier) (S : Knot.LinkCobordism M₀ M₁)
    (hg : LinkCobordism.HasGenus S g) :
    ∃ T : Knot.SlabSurface L₀ L₁ g, ∀ p, T.sect p = 0 ↔ p ∈ S.carrier := by
  obtain ⟨δ, hδ, hδ1, hrad, hbot, htop⟩ := S.exists_radius
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', ht⟩ := S.top'
  obtain ⟨r, hr, hrδ, hrε, hrε'⟩ : ∃ r > 0, r ≤ δ ∧ r < ε ∧ r < ε' :=
    ⟨min δ (min (ε / 2) (ε' / 2)), by positivity, min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)⟩
  have hdom : ∀ y, ∀ z ∈ S.carrier, ‖y - z‖ ≤ r → y ∈ S.domain := fun y z hz h =>
    hrad y z hz (h.trans hrδ)
  have hsq : 2 * r ^ 2 ≤ 2 * δ ^ 2 := by gcongr
  have hlo : ∀ x t, t < ε → ((x, t) ∈ S.carrier ↔ x ∈ L₀.carrier) := fun x t h =>
    h₀ ▸ (hb t h).1 x
  have hhi : ∀ x t, 1 - ε' < t → ((x, t) ∈ S.carrier ↔ x ∈ L₁.carrier) := fun x t h =>
    h₁ ▸ (ht t h).1 x
  have hzero := fun p => S.section'_eq_zero_iff hr p
  -- the surface is bounded in space
  obtain ⟨R, hR⟩ := (S.isCompact'.image continuous_fst).isBounded.exists_norm_le
  have hbd : ∀ z ∈ S.carrier, ‖z.1‖ ≤ R := fun z hz => by
    rcases lt_or_ge z.2 0 with h0 | h0
    · exact hR _ ⟨(z.1, 0), ⟨(hlo z.1 0 hε).2 ((hlo z.1 z.2 (h0.trans hε)).1 hz), le_rfl,
        zero_le_one⟩, rfl⟩
    rcases le_or_gt z.2 1 with h1 | h1
    · exact hR _ ⟨z, ⟨hz, h0, h1⟩, rfl⟩
    · exact hR _ ⟨(z.1, 1), ⟨(hhi z.1 1 (by linarith)).2 ((hhi z.1 z.2 (by linarith)).1 hz),
        zero_le_one, le_rfl⟩, rfl⟩
  refine ⟨{
    sect := S.section' r
    contDiff_sect := S.contDiff_section' hr hdom
    sect_of_nonpos := fun x t h => S.section'_eq_of_product hr hdom
      (fun hd hc => hbot x hd (hc.trans hsq) t (by linarith))
      (fun hd hc => (hbot x hd (hc.trans hsq) 0 (by linarith)).2.1)
      fun z hz hzt => (hlo z.1 0 hε).2 ((hlo z.1 z.2 (by linarith [(abs_le.1 hzt).1])).1 hz)
    sect_of_one_le := fun x t h => S.section'_eq_of_product hr hdom
      (fun hd hc => htop x hd (hc.trans hsq) t (by linarith))
      (fun hd hc => (htop x hd (hc.trans hsq) 1 (by linarith)).2.1)
      fun z hz hzt => (hhi z.1 1 (by linarith)).2
        ((hhi z.1 z.2 (by linarith [(abs_le.1 hzt).2])).1 hz)
    exists_sect_eq := ⟨Knot.lastUnit, R + 1, by simp [Knot.lastUnit], fun x t hx => ?_⟩
    exists_local := fun p hp => S.exists_local_section' hr ((hzero p).1 hp)
    sect_zero_eq_zero_iff := fun x => (hzero _).trans (hlo x 0 hε)
    sect_one_eq_zero_iff := fun x => (hzero _).trans (hhi x 1 (by linarith))
    isOfType := ?_ }, hzero⟩
  · have hc : S.cutoff r (x, t) = 0 := by
      by_contra hne
      obtain ⟨z, hz, hxz, -⟩ := S.exists_near_of_cutoff_ne_zero hr hne
      have h1 : ‖x - z.1‖ ≤ 3 / 4 * r := (norm_fst_le (((x, t) : R3 × ℝ) - z)).trans hxz
      linarith [hbd z hz, norm_le_norm_add_norm_sub' x z.1]
    rw [Knot.LinkCobordism.section', hc, zero_smul, zero_add, sub_zero, one_smul]
  · exact (Set.ext fun p => and_congr (hzero p) Iff.rfl :
      {p : R3 × ℝ | S.section' r p = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1} = S.surface) ▸ hg

/-- **Slab surfaces and link cobordisms.**  There is a surface `Knot.SlabSurface` of genus `g`
between two links exactly when, for some directions of the components of the two links, a link
cobordism between them has genus `g` in the sense of `Published.LinkCobordism.HasGenus`. -/
theorem nonempty_slabSurface_iff : Nonempty (Knot.SlabSurface L₀ L₁ g) ↔
    ∃ (ε₀ : Fin n₀ → Bool) (ε₁ : Fin n₁ → Bool)
      (S : Knot.LinkCobordism (L₀.reorient ε₀) (L₁.reorient ε₁)), LinkCobordism.HasGenus S g := by
  constructor
  · rintro ⟨T⟩
    obtain ⟨ε₀, ε₁, S, -, hS⟩ := exists_linkCobordism T
    exact ⟨ε₀, ε₁, S, hS⟩
  · rintro ⟨ε₀, ε₁, S, hS⟩
    obtain ⟨T, -⟩ := exists_slabSurface (Knot.Link.carrier_reorient L₀ ε₀)
      (Knot.Link.carrier_reorient L₁ ε₁) S hS
    exact ⟨T⟩

/-! ### Slab surfaces do not see the directions of the links -/

/-- The cylinder over a knot has genus zero. -/
theorem hasGenus_cylinder (K : Knot.Link (𝓡 3) R3 1) :
    LinkCobordism.HasGenus (Knot.LinkCobordism.cylinder K) 0 := by
  obtain ⟨e⟩ := K.nonempty_homeomorph_carrier
  have hS : K.carrier ×ˢ Icc (0 : ℝ) 1 = (Knot.LinkCobordism.cylinder K).surface := rfl
  exact Surface.isOfType_cylinder.of_homeomorph
    ((((Homeomorph.uniqueProd _ _).symm.trans e).prodCongr (Homeomorph.refl _)).trans
      ((Homeomorph.Set.prod _ _).symm.trans (Homeomorph.setCongr hS)))

/-- **Separation.**  The cylinder over a knot is a slab surface from the knot to its reverse, but
no link cobordism from the knot to its reverse. -/
theorem exists_slabSurface_reverse (K : Knot.Link (𝓡 3) R3 1) :
    (∃ T : Knot.SlabSurface K K.reverse 0, ∀ p, T.sect p = 0 ↔ p.1 ∈ K.carrier) ∧
      ¬ ∃ S : Knot.LinkCobordism K K.reverse, ∀ p, p ∈ S.carrier ↔ p.1 ∈ K.carrier := by
  refine ⟨exists_slabSurface rfl (Knot.Link.carrier_reverse K).symm _ (hasGenus_cylinder K), ?_⟩
  rintro ⟨S, hS⟩
  have h := Knot.LinkCobordism.wedge_coframe_traceMap_pos S (Φ := fun _ => K)
    (fun i => (K.contDiff i).comp contDiff_snd) (fun t x => hS (x, t)) (fun _ _ => rfl) 0 (0, 2)
  obtain ⟨ε, hε, ht⟩ := S.top'
  have hrev : (K.reverse 0 : ℝ → R3) = fun s => K 0 (-s) := funext (K.reverse_apply 0)
  have hc : S.coframe (K 0 0, 2) = Knot.collarCoframe (-deriv (K 0) 0) := by
    simpa [hrev, deriv_comp_neg] using (ht 2 (by linarith)).2 0 0
  rw [K.fderiv_cylinderMap_fst, K.fderiv_cylinderMap_snd] at h
  change 0 < Knot.wedge (S.coframe (K 0 0, 2)) (deriv (K 0) 0, 0) (0, 1) at h
  have hw : Knot.wedge (Knot.collarCoframe (-deriv (K 0) 0)) (deriv (K 0) 0, 0) (0, 1) =
      -‖deriv (K 0) 0‖ ^ 2 := by simp [Knot.wedge, Knot.collarCoframe]
  rw [hc, hw] at h
  linarith [sq_nonneg ‖deriv (K 0) 0‖]

end Published.Links.SlabSurface

end
