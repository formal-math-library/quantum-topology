/-
Lemmas only: a slab-like sheet extends so that on every small rounding it is joined to itself.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.BandEnds
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.MixedEdge
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.PushedEnds
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.PushedMargin
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.TurnedPath
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Twin

/-!
# Slab-like sheets on small roundings

There is one bound less than one on the balance such that a sheet that is slab-like where the rim is
balanced within it extends over the collar to a map that is on every small rounding a sheet on a
path from the given one, and straight where faces of both signs meet.  All the way to a small
rounding, the lines of the field from the pushed sutures end where the balance is within the bound,
so there the map turns at a steady rate along an axis out of the overlap.

## Main results

* `FloerLinks.Lattice.surjective_triple_of_middleSlab`
* `FloerLinks.Lattice.exists_extendedSheet_small`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree toSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- More balance allowed keeps a point balanced. -/
theorem IsBalancedWithin.mono {c c' : ℝ} {y : Space} (h : IsBalancedWithin N κ L c y)
    (hc : c ≤ c') : IsBalancedWithin N κ L c' y :=
  le_trans h (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => faceWeight_nonneg))

/-- In the open region the field of the sector at a point is the field between the sheets. -/
theorem spaceField_eq_collarSpaceField (hac : ∀ u, IsAcuteAt L.sheets u) {y : Space}
    (hy : y ∈ openRegion N L.sheets c₀) :
    spaceField N L.sheets (vertexNear N y) (octantOf N y) y = collarSpaceField N L.sheets y := by
  have hsub : cubesAt (latticeCoords N y) ⊆
      sectorCubes L.sheets (vertexNear N y) (octantOf N y) := by
    intro c hc
    obtain ⟨a, rfl⟩ := exists_octant_of_isNear (isNear_nearestVertex _) hc
    rw [openRegion_eq hac] at hy
    exact ⟨a, sameSector_of_pairwise hac hy.2 (nearOctant_mem _) hc, rfl⟩
  rw [collarSpaceField, collarField_eq_mixedField hac (pairwise_sectorCubes hac) hsub, spaceField]

/-- A point of the region at fifteen sixteenths is read on the edge. -/
theorem readHeight_eq_zero_of_spaceValue (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hm : IsModel N κ L c₀ P e) {y : Space} (hy : y ∈ openRegion N L.sheets c₀)
    (hv : spaceValue N κ L.sheets y = 15 / 16) : readHeight P e y = 0 := by
  have hmem : y ∈ roundedPart N κ L.sheets c₀ := by
    rw [openRegion_eq hac] at hy
    exact (mem_roundedPart_iff_cellValue hac hm.pos hm.le_one).2 ⟨hy, hv.ge⟩
  have h := (toSphereThree_mem_frontier_roundedSide_iff hac hm.pos hm.le_one).2
    ((mem_frontier_roundedPart_iff hN hac hm.pos hm.le_one).2 ⟨hmem, hv⟩)
  rw [← hm.edge] at h
  obtain ⟨x, hx, hxy⟩ := h
  show P.height _ = 0
  rw [← hxy, e.symm_apply_apply]
  exact hx

/-- **A suture in a middle slab.**  A function that on the edge near such a point turns at a steady
rate along the axis is transversal to the sutures there. -/
theorem surjective_triple_of_middleSlab (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (hm : IsModel N κ L c₀ P e) {y : Space} {q : Plane} (hq : y ∈ middleSlab N q)
    (hy : readHeight P e y = 0) (hs : readSign P e y = 0) {k : Space → ℝ}
    (hk : ContDiffAt ℝ ∞ k y) {a t : ℝ} (ha : a ≠ 0)
    (hcos : Real.cos (a * (y (axisIndex q) - t)) = 1)
    (hev : ∀ᶠ z in 𝓝 y, readHeight P e z = 0 → k z = Real.sin (a * (z (axisIndex q) - t))) :
    Surjective (fderiv ℝ (fun z => (readHeight P e z, readSign P e z, k z)) y) := by
  obtain ⟨-, hedge⟩ := readHeight_spaceValue hN hac hm
  obtain ⟨hyU, -, hker⟩ := hedge y hy
  have hxy : toSphereThree y = e (e.symm (toSphereThree y)) := (e.apply_symm_apply _).symm
  have hn : ∀ b, ¬IsPureAt N κ L y b := fun b hp => by
    cases b
    · exact (hm.sign_pos _ hy y hxy hp).ne' hs
    · exact (hm.sign_neg _ hy y hxy hp).ne hs
  obtain ⟨w, hws, hwF, hwS, -⟩ := hm.transverse _ hy y hxy (hn true) (hn false)
  have hdF : fderiv ℝ (spaceValue N κ L.sheets) y =
      fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y :=
    (eventually_spaceValue_eq hac hm.pos hm.le_one hyU).fderiv_eq
  have hov := not_isInOverlap_of_mem_middleSlab hm.pos hm.le_one hq
  have hd : ∀ p, p ≠ q → (EuclideanSpace.single (axisIndex q) (1 : ℝ)) (axisIndex p) = 0 :=
    fun p hp => by
      have : axisIndex p ≠ axisIndex q := fun h => hp (by cases p <;> cases q <;>
        first | rfl | simp [axisIndex] at h)
      simp [this]
  -- on the tangents of the edge the differential is the multiple of the coordinate
  have hsin : HasStrictFDerivAt (fun z : Space => Real.sin (a * (z (axisIndex q) - t)))
      (a • (EuclideanSpace.proj (axisIndex q) : Space →L[ℝ] ℝ)) y := by
    have := ((((EuclideanSpace.proj (axisIndex q) : Space →L[ℝ] ℝ).hasStrictFDerivAt
      (x := y)).sub_const t).const_mul a).sin
    simpa [hcos] using this
  have hext : IsLocalExtrOn (fun z => k z - Real.sin (a * (z (axisIndex q) - t)))
      {z | readHeight P e z = readHeight P e y} y := by
    refine Or.inl ?_
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z hz hzs
    rw [hz (hzs.trans hy), hev.self_of_nhds hy, sub_self, sub_self]
  obtain ⟨c₁, c₂, hne, hcomb⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d
    (contDiff_readHeight.contDiffAt.hasStrictFDerivAt (by simp))
    ((hk.hasStrictFDerivAt (by simp)).sub hsin)
  have hc₂ : c₂ ≠ 0 := by
    rintro rfl
    have hc₁ : c₁ ≠ 0 := fun h => hne (by simp [h])
    rw [zero_smul, add_zero, smul_eq_zero] at hcomb
    exact fderiv_readHeight_ne_zero hy (hcomb.resolve_left hc₁)
  have hkv : ∀ v : Space, fderiv ℝ (readHeight P e) y v = 0 →
      fderiv ℝ k y v = a * v (axisIndex q) := fun v hv => by
    have h := congrArg (fun A : Space →L[ℝ] ℝ => A v) hcomb
    simp [hv, hc₂, sub_eq_zero] at h
    exact h
  have hh := (contDiff_readHeight (P := P) (e := e)).differentiable (by simp) y
  have hs' := (contDiff_readSign (P := P) (e := e)).differentiable (by simp) y
  have hk' : DifferentiableAt ℝ k y := hk.differentiableAt (by simp)
  rw [hh.fderiv_prodMk (hs'.prodMk hk'), hs'.fderiv_prodMk hk']
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 (fderiv_readHeight_ne_zero hy)
  have hε : fderiv ℝ (readHeight P e) y (EuclideanSpace.single (axisIndex q) 1) = 0 :=
    hker _ (hdF ▸ fderiv_sectorValue_eq_zero_of_not_isInOverlap (hac _) hov hd)
  have hw₀ := hker w (hdF ▸ hwF)
  refine surjective_prod_prod_of_ne_zero _ _ _ (v := w)
    (w := EuclideanSpace.single (axisIndex q) 1) hu hw₀ hwS.ne' ?_ hε ?_
  · rw [hkv w hw₀, hws q hov, mul_zero]
  · rw [hkv _ hε]
    simpa using ha

/-- **A slab-like sheet is one on every small rounding after extension.**  There is a bound less
than one such that for every twin of the piece a carried sheet that is slab-like where the rim is
balanced within it extends over the collar, up to a level as high as wished, to a map with its
values along the lines of the field that is on every small rounding joined to it, with no value
`-1` if it has none, and straight where faces of both signs meet. -/
theorem exists_extendedSheet_small (hN : 0 < N) (hreg : L.IsRegular) (hL : L.HasThirdPlanes)
    (hm : IsModel N κ L c₀ P e) (hκ₁ : κ ≤ 1 / 16) (hfill : P.filled = ∅) :
    ∃ c : ℝ, c < 1 ∧ ∀ (P₂ : Piece SphereThree) (φ : SphereThree → ℂ)
      (e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (g : Space → ℂ) (W : Set Space),
      IsTwin P P₂ → P₂.IsSheet φ → IsCarriedSheet N κ L c₀ P₂ φ e' g → EqOn e' e P.edge →
        IsOpen W → {y | readHeight P e y = 0 ∧ IsBalancedWithin N κ L c y} ⊆ W →
        IsSlabLike N g W → ∀ low : ℝ, low < 15 / 16 →
        ∃ (b : ℝ) (g₂ : Space → ℂ), low ≤ b ∧ 7 / 8 < b ∧ b < 15 / 16 ∧
          IsExtendedSheet N κ L c₀ P₂ φ e' g₂ ∧
          (∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y ≤ b →
            fderiv ℝ g₂ y (collarSpaceField N L.sheets y) = 0) ∧
          (∃ (r : Space → ℝ × ℝ × ℝ) (d : ℝ), ContDiffOn ℝ ∞ r (openRegion N L.sheets c₀) ∧
            (∀ y ∈ openRegion N L.sheets c₀,
              sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ b →
                cellValue L.sheets κ (r y) = d) ∧
            ∀ y ∈ openRegion N L.sheets c₀,
              sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ 15 / 16 →
                ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = latticeCoords N y ∧ γ τ = r y ∧
                  (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} ∧
                    ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
                  b ≤ cellValue L.sheets κ (γ τ) ∧ cellValue L.sheets κ (γ τ) ≤ 15 / 16 ∧
                  ∀ z, latticeCoords N z = γ τ → g₂ y = unitValue (g z)) ∧
          ((∀ x ∈ P₂.side, φ x ≠ -1) → (∀ y ∈ openRegion N L.sheets c₀, g₂ y ≠ -1) ∧
            ∀ v o (G : Space → ℂ), SameRegion L.sheets c₀ (octantCube v o) → Continuous G →
              EqOn G g₂ (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀) →
                ∀ y ∈ sectorBox N L.sheets v o, G y ≠ -1) ∧
          IsStraightAtMixed N L c₀ g₂ ∧
          ∃ ν : ℝ, 0 < ν ∧ ∀ κ' ∈ Ioc 0 ν,
            ∃ (e'' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (Φ : ℝ → SphereThree → ℂ),
              IsModel N κ' L c₀ P₂ e'' ∧ P₂.IsSheetPath Φ ∧ Φ 0 = φ ∧
                ((∀ x ∈ P₂.side, φ x ≠ -1) →
                  ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P₂.side, Φ u x ≠ -1) ∧
                ∀ x ∈ P₂.side, ∀ y, toSphereThree y = e'' x → g₂ y = Φ 1 x := by
  have hac := hreg.acute
  have hκ := hm.pos
  have hκ1 := hm.le_one
  obtain ⟨S, hS⟩ := exists_shrinkFamily L hN hκ hκ1
  obtain ⟨hSs, -, -, hScoord, hSb⟩ := id hS
  obtain ⟨c₁, hc₁, O, hO, hsutO, hmargin⟩ := exists_pushedMargin hN hac hm hκ₁ hSs fun b hb => by
    obtain ⟨Φ, H, -, -, -, -, hvo, hev, hpart, -, hpure, -⟩ := hSb b hb
    exact ⟨Φ, H, hvo, hev, hpart, hpure⟩
  obtain ⟨hshrunk, -⟩ := exists_shrunk_bound hN hac hm one_pos le_rfl hSs fun b hb => by
    obtain ⟨Φ, H, -, -, -, -, hvo, hev, hpart, -⟩ := hSb b hb
    exact ⟨Φ, H, hvo, hev, hpart⟩
  obtain ⟨c₂, hc₂, hmixed⟩ := exists_balance_isStraightAtMixed
  refine ⟨max c₁ c₂, max_lt hc₁ hc₂, fun P₂ φ e' g W htwin hφ hg heq hW hsub hslab low hlow => ?_⟩
  set U := openRegion N L.sheets c₀ with hUdef
  set F := spaceValue N κ L.sheets with hFdef
  have hU : IsOpen U := isOpen_openRegion hac
  -- both models read the edge and the sutures alike
  have hread : ∀ y, readHeight P₂ e' y = 0 →
      readHeight P e y = 0 ∧ (readSign P₂ e' y = 0 → readSign P e y = 0) := fun y hy => by
    have hedge : e'.symm (toSphereThree y) ∈ P.edge := htwin.edge_eq ▸ hy
    have hx : e.symm (toSphereThree y) = e'.symm (toSphereThree y) :=
      (congrArg e.symm ((heq hedge).symm.trans (e'.apply_symm_apply _))).symm.trans
        (e.symm_apply_apply _)
    unfold readHeight readSign
    rw [hx]
    exact ⟨hedge, (htwin.2.2 _ hedge).2.1⟩
  -- the band below the rounding
  obtain ⟨b₁, hb₁7, hb₁15, K, hKc, hKW, hK0, ℓ, hℓ, hlen, hnear⟩ :=
    exists_bandEnds (c₀ := c₀) hN hac hκ hκ1 (c := max c₁ c₂) hW hg.contDiff.continuous
      fun y hy hv hb => by
        refine ⟨hsub ⟨readHeight_eq_zero_of_spaceValue hN hac hm hy hv, hb⟩, fun h0 => ?_⟩
        rw [openRegion_eq hac] at hy
        have := hg.norm_eq_one y ((mem_roundedPart_iff_cellValue hac hκ hκ1).2 ⟨hy, hv.ge⟩)
        simp [h0] at this
  obtain ⟨b, g₂, hb₀, hb7, hb15, hext, hinv, hends, hne⟩ :=
    exists_isExtendedSheet hN hreg hg (b₀ := max low ((b₁ + 15 / 16) / 2))
      (max_lt hlow (by linarith))
  obtain ⟨r, -, hr, -, hend⟩ := id hends
  have hb : b₁ < b := by linarith [le_max_right low ((b₁ + 15 / 16) / 2)]
  obtain ⟨δ, hδ, hδev⟩ := exists_eventually_eq_exp hN hac hL hslab hg.contDiff.continuous
    hKc hKW hK0 (g₂ := g₂) hr.continuousOn fun y hy hv => by
      obtain ⟨τ, γ, h₁, h₂, h₃, h₄, -, -, h₅⟩ := hend y hy hv
      exact ⟨τ, γ, h₁, h₂, h₃, h₄, h₅⟩
  have hinv' : ∀ y ∈ U, F y ≤ b → fderiv ℝ g₂ y (collarSpaceField N L.sheets y) = 0 :=
    fun y hy hle => spaceField_eq_collarSpaceField hac hy ▸ hinv y hy hle
  refine ⟨b, g₂, (le_max_left _ _).trans hb₀, hb7, hb15, hext, hinv', hends, hne,
    hmixed (b := b₁) hN hac hκ hκ₁ hδ (fun y hy hv => ?_) (fun z hz hzv hzb => ?_) hδev, ?_⟩
  · obtain ⟨τ, γ, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := hend y hy hv
    exact ⟨τ, γ, h₁, h₂, h₃, h₄, hb.le.trans h₅, h₆⟩
  · refine hnear z hz hzv (hzb.mono (le_max_right _ _)) z hz hzv ?_
    rw [dist_self]
    have : (0 : ℝ) ≤ 15 / 16 - b₁ := by linarith
    positivity
  obtain ⟨ν, hν, hmotion⟩ := exists_collarMotion hN hac hext hb7 hb15 hinv' hS
  refine ⟨ν, hν, fun κ' hκ' => ?_⟩
  obtain ⟨H, e'', hH, ⟨C, hC, hfix⟩, hH0, he'', he''H, hmaps, hpair, hpush⟩ := hmotion κ' hκ'
  have heq₂ : ∀ y, 0 ≤ readHeight P₂ e' y → g₂ y = φ (e'.symm (toSphereThree y)) := fun y hy =>
    hext.eq_sheet _ hy y (e'.apply_symm_apply _).symm
  have hpole : SphereThree.northPole ∉ e' '' P₂.edge := by
    rw [hext.model.edge]
    exact northPole_notMem_frontier_roundedSide hN hac hκ hκ1 L.squares.finite_toSet
  obtain ⟨Φ, hΦ, hΦ0, hΦv, hΦp⟩ := exists_sheetPath_of_motion (e := e') hφ (htwin.2.1.trans hfill)
      hU
    hext.contDiffOn hext.norm_eq_one hext.regular heq₂ hpole hH hC hfix hH0
    (fun u hu y hy => (hmaps u hu y hy).1) (fun u hu y hy => (hmaps u hu y hy).2) hpair
    fun u hu y hy hs h1 => by
      obtain ⟨D, b', s, hb', hs0, hHu, hD, hD0, hmove⟩ := hpush u hu
      obtain ⟨Φb, Hb, -, -, -, -, -, -, -, -, -, hback, -⟩ := hSb b' hb'
      have hGc : Continuous (S b') := hSs.continuous.comp (continuous_const.prodMk continuous_id)
      obtain ⟨hy₀, hs₀⟩ := hread y hy
      obtain ⟨q, hq, a, t, ha, hev⟩ := exists_eventually_eq_pushed (E := {x | readHeight P₂ e' x =
          0})
        (c := max c₁ c₂) hN hac hL hκ hκ1 hb hlen hnear hext.contDiffOn hinv'
        (fun y hy hv => by
          obtain ⟨τ, γ, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := hend y hy hv
          exact ⟨τ, γ, h₁, h₂, h₃, h₄, h₅, h₆⟩)
        hδev hδ hGc
        (fun x p h => hScoord b' x _ (h.elim id (hback x _))) hD hD0 hmove hs0 hy
        (by
          filter_upwards [hO.mem_nhds (hsutO ⟨hy₀, hs₀ hs⟩)] with x hx hxE
          obtain ⟨hv, hbal⟩ := hmargin b' hb' x hx (hread x hxE).1
          exact ⟨(hshrunk b' hb' x (hread x hxE).1).1, hv, fun γ τ h₁ h₂ h₃ h₄ z hz =>
            (hbal γ τ h₁ h₂ h₃ h₄ z hz).mono (le_max_left _ _)⟩)
        ((hHu y) ▸ h1)
      have h1' : Complex.exp ((a * (y (axisIndex q) - t) : ℝ) * Complex.I) = 1 := by
        rw [← hev.self_of_nhds hy, ← hHu, h1]
      refine surjective_triple_of_middleSlab hN hac hext.model hq hy hs ?_ ha (t := t) ?_ ?_
      · exact Complex.imCLM.contDiff.contDiffAt.comp y
          ((hext.contDiffOn.contDiffAt (hU.mem_nhds (hmaps u hu y hy.ge).1)).comp y
            (hH.comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
      · have := congrArg Complex.re h1'
        rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
      · filter_upwards [hev] with x hx hx0
        rw [hHu x, hx hx0, Complex.exp_ofReal_mul_I_im]
  -- the last model moves the point at infinity to itself
  have hfar : e'' (e'.symm SphereThree.northPole) = SphereThree.northPole := by
    have hc : Continuous fun z => e'' (e'.symm z) := e''.continuous.comp e'.symm.continuous
    refine tendsto_nhds_unique ((hc.tendsto _).comp Canon.tendsto_toSphereThree_cocompact)
      (Canon.tendsto_toSphereThree_cocompact.congr' ?_)
    filter_upwards [hC.compl_mem_cocompact] with z hz
    rw [comp_apply, he''H, hfix 1 z hz]
  refine ⟨e'', Φ, he'', hΦ, hΦ0, fun hne' u hu x hx => ?_, fun x hx y hy => ?_⟩
  · by_cases hp : e' x = SphereThree.northPole
    · rw [hΦp u x hp]
      exact hne' x hx
    have hto := Canon.toSphereThree_ofSphereThree hp
    rw [hΦv u hu x hx _ hto]
    refine (hne hne').1 _ (hmaps u hu _ ?_).1
    show 0 ≤ P₂.height _
    rw [hto, e'.symm_apply_apply]
    exact hx
  · have hp : e' x ≠ SphereThree.northPole := fun hp => by
      rw [← e'.symm_apply_apply x, hp, hfar] at hy
      exact Canon.toSphereThree_ne_northPole y hy
    have hto := Canon.toSphereThree_ofSphereThree hp
    rw [hΦv 1 (right_mem_Icc.2 zero_le_one) x hx _ hto]
    have h := he''H (Canon.ofSphereThree (e' x))
    rw [hto, e'.symm_apply_apply, ← hy] at h
    have h' := congrArg Canon.ofSphereThree h
    rw [Canon.ofSphereThree_toSphereThree, Canon.ofSphereThree_toSphereThree] at h'
    rw [← h']

end FloerLinks.Lattice

end
