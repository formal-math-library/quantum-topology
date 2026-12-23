/-
The piece of a trisection from the smooth domain that its corner closes.
-/
import Canon.HandleCalculus.Trisection
import Canon.Lemmas.HandleCalculus.Corner.SectorTube

/-!
# Pieces with corners from smooth domains

Let `Φ` be a sector tube for the sets `T`.  Opening the corner of `T c` by `sectorFamily c` gives
a domain which is the half plane near the surface.  A diffeomorphism of the model onto this
domain, followed by the closing, is the map that `HandleCalculus.IsTrisection` asks of the piece.

* `HandleCalculus.planesEquiv`: four-space as the product of two planes.
* `HandleCalculus.openedPiece`: the domain.
* `HandleCalculus.IsSectorTube.piece_map_spec`: the piece clause of a trisection.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- Four-space as the product of the planes of the first two and of the last two coordinates. -/
def planesEquiv :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (!₂[v 0, v 1], !₂[v 2, v 3])
      invFun := fun p => !₂[p.1 0, p.1 1, p.2 0, p.2 1]
      map_add' := fun a b => by refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
      map_smul' := fun c a => by refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun p => by refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp }

theorem planesEquiv_apply (v : EuclideanSpace ℝ (Fin 4)) :
    planesEquiv v = (!₂[v 0, v 1], !₂[v 2, v 3]) := rfl

/-- The closing map of the definition in the two planes. -/
theorem planesEquiv_cornerMap (c : Fin 3) {x : EuclideanSpace ℝ (Fin 4)} :
    planesEquiv (cornerMap c x) = ((planesEquiv x).1,
      Trisection.polar ‖(planesEquiv x).2‖
        (2 * π * (c : ℝ) / 3 + 2 * (planeEquiv.symm (planesEquiv x).2).arg / 3)) := by
  have e : planeEquiv.symm (planesEquiv x).2 = ⟨x 2, x 3⟩ := by
    apply planeEquiv.injective
    rw [LinearIsometryEquiv.apply_symm_apply, planesEquiv_apply]
    ext i
    fin_cases i <;> simp [planeEquiv]
  have hn : ‖(planesEquiv x).2‖ = ‖(⟨x 2, x 3⟩ : ℂ)‖ := by
    rw [← e, LinearIsometryEquiv.norm_map]
  rw [planesEquiv_apply (cornerMap c x), e, hn]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [cornerMap, planesEquiv_apply,
    Trisection.polar]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- A map that is injective and a local diffeomorphism on a compact set is so on an open set about
it, with open image. -/
theorem exists_isOpen_injOn_superset [T2Space M] {K : Set (EuclideanSpace ℝ (Fin 4))}
    (hK : IsCompact K) {g : EuclideanSpace ℝ (Fin 4) → M}
    (hg : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g K) (hgi : InjOn g K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn g U ∧ IsOpen (g '' U) ∧
      ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g x := by
  choose Ψ hΨ using fun x : K => hg x
  obtain ⟨U, hUo, hUk, hUi⟩ := hgi.exists_isOpen_superset hK
    (fun x hx => (hg ⟨x, hx⟩).contMDiffAt.continuousAt) fun x hx =>
      ⟨(Ψ ⟨x, hx⟩).source, (Ψ ⟨x, hx⟩).open_source.mem_nhds (hΨ ⟨x, hx⟩).1,
        (Ψ ⟨x, hx⟩).toPartialEquiv.injOn.congr (hΨ ⟨x, hx⟩).2.symm⟩
  have hV : ∀ x ∈ U ∩ ⋃ i, (Ψ i).source, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g x := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
    exact ⟨Ψ i, hi, (hΨ i).2⟩
  have hUo' : IsOpen (U ∩ ⋃ i, (Ψ i).source) :=
    hUo.inter (isOpen_iUnion fun i => (Ψ i).open_source)
  refine ⟨_, hUo', fun x hx => ⟨hUk hx, mem_iUnion.2 ⟨⟨x, hx⟩, (hΨ ⟨x, hx⟩).1⟩⟩,
    hUi.mono inter_subset_left, isOpen_iff_mem_nhds.2 ?_, hV⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Θ, h1, h2⟩ := hV x hx
  rw [h2 h1]
  refine Filter.mem_of_superset ((Θ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (hUo'.inter Θ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨hx, h1⟩, rfl⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.1, h2 hz.2⟩

/-- An open embedding of four-space into the image of such an open set lifts to one into the
set. -/
theorem exists_openEmbedding_lift {g : EuclideanSpace ℝ (Fin 4) → M}
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hUo : IsOpen U) (hUi : InjOn g U)
    (hUg : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g x)
    {φ : EuclideanSpace ℝ (Fin 4) → M} (hφe : IsOpenEmbedding φ)
    (hφl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ φ) (hmem : ∀ x, φ x ∈ g '' U) :
    ∃ b, IsOpenEmbedding b ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ b ∧
      ∀ x, b x ∈ U ∧ g (b x) = φ x := by
  choose b hbU hb using hmem
  have hbl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ b := fun x => by
    obtain ⟨Ψ, h1, h2⟩ := hUg _ (hbU x)
    have h3 : Ψ.toPartialEquiv (b x) = φ x := (h2 h1).symm.trans (hb x)
    have hd : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Ψ.symm (φ x) :=
      ⟨Ψ.symm, h3 ▸ Ψ.map_source h1, fun _ _ => rfl⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (hφl x) hd) ?_
    have hy' : ∀ᶠ z in 𝓝 x, φ z ∈ Ψ.toPartialEquiv '' (U ∩ Ψ.source) :=
      hφe.continuous.continuousAt.eventually_mem
        ((Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hUo.inter Ψ.open_source)
          inter_subset_right).mem_nhds ⟨b x, ⟨hbU x, h1⟩, h3⟩)
    filter_upwards [hy'] with z ⟨u, ⟨huU, hu⟩, e⟩
    rw [comp_apply, ← e]
    exact (Ψ.left_inv hu).trans (hUi huU (hbU z) ((h2 hu).trans (e.trans (hb z).symm)))
  exact ⟨b, IsOpenEmbedding.of_continuous_injective_isOpenMap hbl.isLocalHomeomorph.continuous
    (fun x x' e => hφe.injective (by rw [← hb x, e, hb x'] : φ x = φ x'))
    hbl.isLocalHomeomorph.isOpenMap, hbl, fun x => ⟨hbU x, hb x⟩⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [T2Space M] {T : Fin 3 → Set M} {Φ : S × EuclideanSpace ℝ (Fin 2) → M}

/-- The piece `c` with its corner opened along the tube. -/
def openedPiece (Φ : S × EuclideanSpace ℝ (Fin 2) → M) (T : Fin 3 → Set M) (c : Fin 3) : Set M :=
  tubeBend Φ (sectorFamily c) ⁻¹' T c

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [CompactSpace S] [T2Space M] [TopologicalSpace M]
  [TopologicalSpace S] in
theorem mem_openedPiece_iff (hpre : ∀ c, Φ ⁻¹' T c = univ ×ˢ Trisection.sector c) (hΦ : Injective Φ)
    (c : Fin 3) {y : S} {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ≤ 1) :
    Φ (y, w) ∈ openedPiece Φ T c ↔ 0 ≤ w 1 := by
  rw [openedPiece, mem_preimage, tubeBend_apply _ hΦ, ← mem_preimage, hpre c]
  simpa using bendPlane_mem_sector_iff c hw

omit [CompactSpace S] [T2Space M] in
/-- A translation followed by an inverse chart, on a small disc. -/
theorem isLocalDiffeomorphAt_chart_symm_shrink (y : S) {ρ : ℝ} (hρ : 0 < ρ)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : chartAt (EuclideanSpace ℝ (Fin 2)) y y + shrink ρ u ∈
      (chartAt (EuclideanSpace ℝ (Fin 2)) y).target) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
      (fun u => (chartAt (EuclideanSpace ℝ (Fin 2)) y).symm
        (chartAt (EuclideanSpace ℝ (Fin 2)) y y + shrink ρ u)) u := by
  set cy := chartAt (EuclideanSpace ℝ (Fin 2)) y
  let sh : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := Equiv.addLeft (cy y)
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := by simpa using (contDiff_const.add contDiff_id).contMDiff }
  refine IsLocalDiffeomorphAt.comp (f := fun u => cy y + shrink ρ u) (g := cy.symm) (𝓡 2) S
    (IsLocalDiffeomorphAt.comp (f := shrink ρ) (g := sh) (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (isLocalDiffeomorph_shrink hρ u) (sh.isLocalDiffeomorph _)) ?_
  exact ⟨{ toPartialEquiv := cy.toPartialEquiv.symm
           open_source := cy.open_target
           open_target := cy.open_source
           contMDiffOn_toFun := contMDiffOn_chart_symm
           contMDiffOn_invFun := contMDiffOn_chart }, hu, fun _ _ => rfl⟩

/-- The point of the tube over a small chart of the surface about `y`. -/
def tubePoint (y : S) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    S × EuclideanSpace ℝ (Fin 2) :=
  ((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm
      (chartAt (EuclideanSpace ℝ (Fin 2)) y y + shrink ρ (planesEquiv x).1),
    shrink ρ (planesEquiv x).2)

omit [CompactSpace S] [T2Space M] in
/-- Small trisection charts at the points of the surface. -/
theorem IsSectorTube.exists_chart (h : IsSectorTube T Φ) (y : S) {W : Set M} (hW : IsOpen W)
    (hy : Φ (y, 0) ∈ W) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ IsTrisectionChart T (Φ ∘ tubePoint y ρ) ∧
      ∀ x, Φ (tubePoint y ρ x) ∈ W := by
  set cy := chartAt (EuclideanSpace ℝ (Fin 2)) y
  have hV : IsOpen {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      p.1 ∈ cy.target ∧ (cy.symm p.1, p.2) ∈ Φ ⁻¹' W} :=
    ((cy.continuousOn_symm.comp continuousOn_fst fun p hp => hp).prodMk
      continuousOn_snd).isOpen_inter_preimage (cy.open_target.preimage continuous_fst)
      (hW.preimage h.isOpenEmbedding.continuous)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hV (cy y, 0)
    ⟨cy.map_source (mem_chart_source _ y), by
      rw [mem_preimage, cy.left_inv (mem_chart_source _ y)]; exact hy⟩
  set ρ := min ρ₀ 1
  have hρ : 0 < ρ := lt_min hρ₀ one_pos
  have hmem : ∀ x, cy y + shrink ρ (planesEquiv x).1 ∈ cy.target ∧ Φ (tubePoint y ρ x) ∈ W :=
    fun x => @hball (cy y + shrink ρ (planesEquiv x).1, shrink ρ (planesEquiv x).2) (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_eq_norm] using
          (norm_shrink_lt hρ (planesEquiv x).1).trans_le (min_le_left _ _),
        by simpa [dist_eq_norm] using
          (norm_shrink_lt hρ (planesEquiv x).2).trans_le (min_le_left _ _)⟩)
  have hιi : Injective (tubePoint y ρ) := fun x x' e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact planesEquiv.injective (Prod.ext ((isOpenEmbedding_shrink hρ).injective
      (add_left_cancel (cy.symm.injOn (hmem x).1 (hmem x').1 e1)))
      ((isOpenEmbedding_shrink hρ).injective e2))
  have hL : IsLocalDiffeomorph (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞
      (planesEquiv : EuclideanSpace ℝ (Fin 4) → _) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact planesEquiv.toDiffeomorph.isLocalDiffeomorph
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (Φ ∘ tubePoint y ρ) := fun x => by
    refine IsLocalDiffeomorphAt.comp (f := tubePoint y ρ) (g := Φ) (𝓡 4) M ?_
      (h.isLocalDiffeomorph _)
    exact IsLocalDiffeomorphAt.comp (f := planesEquiv)
      (g := Prod.map (fun u => cy.symm (cy y + shrink ρ u)) (shrink ρ)) _ _ (hL x)
      (IsLocalDiffeomorphAt.prodMap (isLocalDiffeomorphAt_chart_symm_shrink y hρ (hmem x).1)
        (isLocalDiffeomorph_shrink hρ _))
  refine ⟨ρ, hρ, min_le_right _ _, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    hl.isLocalHomeomorph.continuous (h.isOpenEmbedding.injective.comp hιi)
    hl.isLocalHomeomorph.isOpenMap, hl, fun i => Set.ext fun x => ?_⟩, fun x => (hmem x).2⟩
  rw [preimage_comp, h.preimage_eq, mem_preimage]
  simp only [tubePoint, mem_prod, mem_univ, true_and, sectorBlock, mem_ofPred_eq,
    planesEquiv_apply]
  exact smul_mem_sector_iff (by positivity)

theorem im_planeEquiv_symm (v : EuclideanSpace ℝ (Fin 2)) : (planeEquiv.symm v).im = v 1 := by
  conv_rhs => rw [← planeEquiv.apply_symm_apply v]
  simp [planeEquiv]

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖Trisection.polar r θ‖ = r := by
  rw [← planeEquiv_exp, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- On the half plane, closing commutes with shrinking. -/
theorem bendPlane_shrink (c : Fin 3) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 1) :
    (sectorFamily c).bendPlane (shrink ρ v) = shrink ρ (Trisection.polar ‖v‖
      (2 * π * (c : ℝ) / 3 + 2 * (planeEquiv.symm v).arg / 3)) := by
  set θ := (planeEquiv.symm v).arg with hθ
  have hθ' : θ ∈ Icc 0 π :=
    ⟨Complex.arg_nonneg_iff.2 (by rwa [im_planeEquiv_symm]), Complex.arg_le_pi _⟩
  have hvp : Trisection.polar ‖v‖ θ = v := by
    rw [← planeEquiv_exp, ← LinearIsometryEquiv.norm_map planeEquiv.symm v,
      Complex.norm_mul_exp_arg_mul_I, LinearIsometryEquiv.apply_symm_apply]
  have hs : shrink ρ v = Trisection.polar (ρ * (√(1 + ‖v‖ ^ 2))⁻¹ * ‖v‖) θ := by
    rw [shrink, ← smul_polar, hvp]
  have hn : ρ * (√(1 + ‖v‖ ^ 2))⁻¹ * ‖v‖ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have h1 := (norm_shrink_lt hρ v).le.trans hρ₁
    rwa [hs, norm_polar (by positivity)] at h1
  rw [hs, bendPlane_sectorFamily c hn hθ', shrink, norm_polar (norm_nonneg v), smul_polar]

omit [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space M] in
/-- A map onto an opened piece lifts every small chart at the surface to a boundary chart of the
model, in which the bent map closes the straight angle to the sector. -/
theorem IsSectorTube.exists_lift (h : IsSectorTube T Φ) {k : ℕ} (c : Fin 3)
    {g : EuclideanSpace ℝ (Fin 4) → M} (hgD : g '' Trisection.model k = openedPiece Φ T c)
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hUo : IsOpen U) (hUk : Trisection.model k ⊆ U)
    (hUi : InjOn g U) (hUg : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g x) {y : S} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hφ : IsTrisectionChart T (Φ ∘ tubePoint y ρ))
    (hmem : ∀ x, Φ (tubePoint y ρ x) ∈ g '' U) :
    ∃ b, IsOpenEmbedding b ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ b ∧ g (b 0) = Φ (y, 0) ∧
      b 0 ∈ U ∧ b ⁻¹' Trisection.model k = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
      ∀ x, 0 ≤ x 3 → tubeBend Φ (sectorFamily c) (g (b x)) =
        Φ (tubePoint y ρ (cornerMap c x)) := by
  set P := sectorFamily c with hP
  have hinj := h.isOpenEmbedding.injective
  obtain ⟨b, hbe, hbl, hb⟩ := exists_openEmbedding_lift hUo hUi hUg hφ.1 hφ.2.1 hmem
  refine ⟨b, hbe, hbl, (hb 0).2.trans ?_, (hb 0).1, ?_, fun x hx => ?_⟩
  · simp [tubePoint, HandleCalculus.shrink, (chartAt (EuclideanSpace ℝ (Fin 2)) y).left_inv
      (mem_chart_source _ y)]
  · ext x
    have e : b x ∈ Trisection.model k ↔ Φ (tubePoint y ρ x) ∈ openedPiece Φ T c := by
      rw [← hgD]
      exact ⟨fun hx => ⟨b x, hx, (hb x).2⟩,
        fun ⟨u, hu, e⟩ => (hUi (hUk hu) (hb x).1 (e.trans (hb x).2.symm)) ▸ hu⟩
    rw [mem_preimage, e, tubePoint, mem_openedPiece_iff h.preimage_eq hinj c
      ((norm_shrink_lt hρ _).le.trans hρ₁), mem_ofPred_eq, planesEquiv_apply]
    simp only [HandleCalculus.shrink, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact mul_nonneg_iff_of_pos_left (by positivity)
  · rw [(hb x).2, comp_apply, tubeBend_apply P hinj, tubePoint,
      tubePoint, hP, bendPlane_shrink c hρ hρ₁ (by simpa [planesEquiv_apply] using hx),
      planesEquiv_cornerMap]

/-- **The piece clause.**  A diffeomorphism of the model onto the opened piece bent back is a map of
the model onto the piece which is a local diffeomorphism off the surface and closes the straight
angle to the sector along it. -/
theorem IsSectorTube.piece_map_spec (h : IsSectorTube T Φ) {k : ℕ} (c : Fin 3)
    (hk : IsCompact (Trisection.model k)) {g : EuclideanSpace ℝ (Fin 4) → M}
    (hg : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k))
    (hgi : InjOn g (Trisection.model k)) (hgD : g '' Trisection.model k = openedPiece Φ T c) :
    let f : EuclideanSpace ℝ (Fin 4) → M := tubeBend Φ (sectorFamily c) ∘ g
    ContinuousOn f (Trisection.model k) ∧ InjOn f (Trisection.model k) ∧
      f '' Trisection.model k = T c ∧
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model k \ f ⁻¹' ⋂ c', T c') ∧
      ∀ q ∈ Trisection.model k, f q ∈ ⋂ c', T c' →
        ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
          a ⁻¹' Trisection.model k = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
          IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x) := by
  intro f
  set P := sectorFamily c with hP
  set β := tubeBend Φ P with hβ
  have hinj := h.isOpenEmbedding.injective
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_tubeBend P h.isOpenEmbedding).comp_continuousOn
      fun x hx => ((hg ⟨x, hx⟩).contMDiffAt.continuousAt).continuousWithinAt
  · exact fun x hx y hy e => hgi hx hy ((tubeBendHomeomorph P h.isOpenEmbedding).injective e)
  · rw [image_comp, hgD, openedPiece, image_preimage_eq]
    exact (tubeBendHomeomorph P h.isOpenEmbedding).surjective
  · rintro ⟨x, hx, hx'⟩
    have hcore : g x ∉ Φ '' (univ ×ˢ {0}) := fun h0 => hx' (by
      show β (g x) ∈ ⋂ c', T c'
      rw [h.iInter_eq]
      exact (tubeBend_mem_core_iff P hinj).2 h0)
    exact IsLocalDiffeomorphAt.comp (𝓡 4) M (hg ⟨x, hx⟩)
      (isLocalDiffeomorphAt_tubeBend P h.isOpenEmbedding h.isLocalDiffeomorph hcore)
  intro q hq hq'
  rw [h.iInter_eq, show f q = β (g q) from rfl, hβ, tubeBend_mem_core_iff P hinj] at hq'
  obtain ⟨⟨y, w₀⟩, ⟨-, rfl : w₀ = 0⟩, hy⟩ := hq'
  obtain ⟨U, hUo, hUk, hUi, hgU, hUg⟩ := exists_isOpen_injOn_superset hk hg hgi
  obtain ⟨ρ, hρ, hρ₁, hφ, hmem⟩ := h.exists_chart y hgU ⟨q, hUk hq, hy.symm⟩
  obtain ⟨b, hbe, hbl, hb0, hbU, hbk, hbc⟩ :=
    h.exists_lift c hgD hUo hUk hUi hUg hρ hρ₁ hφ hmem
  exact ⟨b, Φ ∘ tubePoint y ρ, hbe, hbl, hUi hbU (hUk hq) (hb0.trans hy), hbk, hφ,
    fun x hx => hbc x hx⟩

end HandleCalculus

end
