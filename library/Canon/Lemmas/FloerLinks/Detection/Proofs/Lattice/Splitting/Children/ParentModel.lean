/-
The cut parent on a subdivided lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Refinement
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Assembly
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SheetClose
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.ParentPiece

/-!
# The parent model

A model of a piece in a coarse lattice, with a path of sheets that ends in a map given in space,
becomes a piece in the subdivided lattice with a given height for the same rounding, with the end
map as sheet and with a given function as sign near the sheet: one with the signs of the faces
that grows along the tangents of the band without moving the map.  Its cuts of small width are
carried to the cut of the piece.

## Main results

* `FloerLinks.Lattice.exists_parentModel`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Grid.Cubical FloerLinks.Detection
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- Two functions equal where a third is positive have one differential at its regular zeros. -/
theorem fderiv_eq_of_eqOn_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : Space → F} {h : Space → ℝ} {y : Space} {U : Set Space} (hU : IsOpen U) (hy : y ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hf' : ContDiffOn ℝ ∞ f' U) (hh : ContDiff ℝ ∞ h) (h0 : h y = 0)
    (hreg : fderiv ℝ h y ≠ 0) (heq : ∀ z ∈ U, 0 < h z → f z = f' z) :
    fderiv ℝ f y = fderiv ℝ f' y := by
  obtain ⟨X, hX⟩ : ∃ X, fderiv ℝ h y X = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ h y v ≠ 0 := by
      by_contra! hall
      exact hreg (ContinuousLinearMap.ext hall)
    exact ⟨(fderiv ℝ h y v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  have hline : HasDerivAt (fun t : ℝ => y + t • X) X 0 := by
    simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add y
  have hd : HasDerivAt (fun t : ℝ => h (y + t • X)) 1 0 := by
    have := ((hh.differentiable (by simp)) (y + (0 : ℝ) • X)).hasFDerivAt.comp_hasDerivAt 0 hline
    rwa [zero_smul, add_zero, hX] at this
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < h (y + t • X) := by
    have := ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono 0 fun t (ht : 0 < t) => ne_of_gt ht)).eventually (lt_mem_nhds zero_lt_one)
    filter_upwards [this, self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field, zero_smul, add_zero, h0, sub_zero, sub_zero] at ht
    have := mul_pos ht ht'
    rwa [div_mul_cancel₀ _ (ne_of_gt ht')] at this
  have hlim : Tendsto (fun t : ℝ => y + t • X) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have := hline.continuousAt.tendsto
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    (((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hy)).tendsto.comp
      hlim)
    (((hf'.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hy)).tendsto.comp
      hlim) ?_
  filter_upwards [hpos, hlim.eventually (hU.mem_nhds hy)] with t ht htU
  exact (eventuallyEq_of_mem ((hU.inter (isOpen_lt continuous_const hh.continuous)).mem_nhds
    ⟨htU, ht⟩) fun z hz => heq z hz.1 hz.2).fderiv_eq

/-- **The parent in the subdivided lattice.** -/
theorem exists_parentModel {N M : ℕ} {κ γ ε : ℝ} {L : Layout} {c₀ : Vertex}
    {P : Piece SphereThree} {φ : SphereThree → ℂ}
    {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {Φ : ℝ → SphereThree → ℂ} {g : Space → ℂ}
    {H σ : SphereThree → ℝ} (hN : 0 < N) (hM : 0 < M) (hac : ∀ v, IsAcuteAt L.sheets v)
    (hκ : 0 < κ)
    (hκM : κ * M ≤ 1) (hf : P.filled = ∅) (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε)
    (hmodel : IsModel N κ L c₀ P e) (hΦ : P.IsSheetPath Φ) (h0 : Φ 0 = φ)
    (hg : ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e x → g y = Φ 1 x)
    (hgs : ContDiffOn ℝ ∞ g (openRegion N L.sheets c₀))
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hH0 : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    (hside : {x | 0 ≤ H x} = roundedSide N κ L.sheets c₀) (hγ : 0 < γ)
    (hσpure : ∀ y, H (Canon.toSphereThree y) = 0 → Complex.normSq (g y - 1) < γ →
      (IsPureAt (N * M) (κ * M) (L.refined M) y true → σ (Canon.toSphereThree y) < -1) ∧
        (IsPureAt (N * M) (κ * M) (L.refined M) y false → 1 < σ (Canon.toSphereThree y)))
    (hband : ∀ y, H (Canon.toSphereThree y) = 0 → Complex.normSq (g y - 1) < γ →
      ¬IsPureAt N κ L y true → ¬IsPureAt N κ L y false →
      ∀ w : Space, (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) →
        fderiv ℝ (fun z => H (Canon.toSphereThree z)) y w = 0 →
        0 < fderiv ℝ (fun z => P.sign (e.symm (Canon.toSphereThree z))) y w →
        0 < fderiv ℝ (fun z => σ (Canon.toSphereThree z)) y w ∧ fderiv ℝ g y w = 0) :
    ∃ P₁ : Piece SphereThree, P₁.height = H ∧ P₁.IsSheet (Φ 1 ∘ e.symm) ∧
      (∀ y, 0 ≤ H (Canon.toSphereThree y) → (Φ 1 ∘ e.symm) (Canon.toSphereThree y) = g y) ∧
      (∀ x, Piece.cutGauge (Φ 1 ∘ e.symm) x < γ / 8 → P₁.sign x = σ x) ∧
      (∀ y, H (Canon.toSphereThree y) = 0 →
        (IsPureAt (N * M) (κ * M) (L.refined M) y true →
          P₁.sign (Canon.toSphereThree y) < 0) ∧
        (IsPureAt (N * M) (κ * M) (L.refined M) y false →
          0 < P₁.sign (Canon.toSphereThree y)) ∧
        (¬IsPureAt (N * M) (κ * M) (L.refined M) y true →
          ¬IsPureAt (N * M) (κ * M) (L.refined M) y false → ∃ w : Space,
            (∀ q, ¬IsInOverlap (N * M) (κ * M) y q → w (axisIndex q) = 0) ∧
            (∀ r, ¬OnCoarse M (vertexNear (N * M) y) r → w (axisIndex r) = 0) ∧
            fderiv ℝ (fun z => H (Canon.toSphereThree z)) y w = 0 ∧
            0 < fderiv ℝ (fun z => P₁.sign (Canon.toSphereThree z)) y w ∧
            0 ≤ balanceSlope (N * M) (κ * M) (L.refined M) y w)) ∧
      ∃ δ₀ > (0 : ℝ), P₁.IsAdmissibleWidth (Φ 1 ∘ e.symm) δ₀ ∧
        ∀ δ ∈ Ioc 0 δ₀, ∃ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
          CarriesSide D (P₁.cutHeight (Φ 1 ∘ e.symm) δ) (P₁.cutSign (Φ 1 ∘ e.symm))
            (P.cutHeight φ ε) (P.cutSign φ) ∧
          ((∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ t x ≠ -1) →
            KeepsPositiveInside D (P₁.cutHeight (Φ 1 ∘ e.symm) δ)
              (fun x => (Φ 1 (e.symm x)).im) fun x => (φ x).im) := by
  set ψ : SphereThree → ℂ := Φ 1 ∘ e.symm with hψdef
  set G := Piece.cutGauge ψ
  have hκ₁ : κ ≤ 1 := (le_mul_of_one_le_right hκ.le (by exact_mod_cast hM)).trans hκM
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ :=
    (hΦ.isSheet 1 (right_mem_Icc.2 zero_le_one)).contMDiff.comp e.symm.contMDiff
  have hside' : e '' P.side = {x | 0 ≤ H x} := hmodel.side.trans hside.symm
  have hcs : Canon.Chartwise.IsCompactSide H :=
    ⟨hH, hH0, (isClosed_le continuous_const hH.continuous).isCompact⟩
  have hfront : ∀ x, H x = 0 → x ∈ frontier (roundedSide N κ L.sheets c₀) := fun x hx => by
    rw [← hside, frontier, (isClosed_le continuous_const hH.continuous).closure_eq,
      hcs.interior_eq]
    exact ⟨show 0 ≤ H x from hx.ge, fun h => (show 0 < H x from h).ne' hx⟩
  have hspace : ∀ x, H x = 0 → ∃ y, Canon.toSphereThree y = x := fun x hx => by
    have : x ∈ range Canon.toSphereThree := by
      rw [Canon.range_toSphereThree]
      exact fun h => northPole_notMem_frontier_roundedSide hN hac hκ hκ₁
        L.squares.finite_toSet (h ▸ hfront x hx)
    exact this
  have hedge : ∀ y, H (Canon.toSphereThree y) = 0 →
      e.symm (Canon.toSphereThree y) ∈ P.edge := fun y hy => by
    obtain ⟨x, hx, hxe⟩ := hmodel.edge.ge (hfront _ hy)
    rwa [← hxe, e.symm_apply_apply]
  have heq : ∀ y, 0 ≤ H (Canon.toSphereThree y) → ψ (Canon.toSphereThree y) = g y := fun y hy => by
    obtain ⟨x, hx, hxe⟩ := hside'.ge (show Canon.toSphereThree y ∈ {x | 0 ≤ H x} from hy)
    rw [hg x hx y hxe.symm, ← hxe]
    simp [ψ]
  have hopn : ∀ y, H (Canon.toSphereThree y) = 0 → y ∈ openRegion N L.sheets c₀ := fun y hy => by
    refine roundedPart_subset_openRegion hac hκ hκ₁ ?_
    exact (toSphereThree_mem_roundedSide_iff hac hκ hκ₁).1 (hside.le hy.ge)
  -- the differential of the end map at the edge
  have hderiv : ∀ y, H (Canon.toSphereThree y) = 0 →
      fderiv ℝ (fun z => ψ (Canon.toSphereThree z)) y = fderiv ℝ g y := fun y hy => by
    refine fderiv_eq_of_eqOn_pos (isOpen_openRegion hac) (hopn y hy)
      (hψ.comp Canon.contMDiff_toSphereThree).contDiff.contDiffOn hgs
      (hH.comp Canon.contMDiff_toSphereThree).contDiff hy (fun hd => hH0 _ hy ?_)
      fun z _ hz => heq z hz.le
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        pushForward y).toLinearMap)).1 (Canon.mfderiv_toSphereThree_injective y) v
    show mvfderiv (𝓡 3) H (Canon.toSphereThree y) (pushForward y w) = 0
    rw [← fderiv_comp_toSphereThree hH]
    exact congrArg (fun D : Space →L[ℝ] ℝ => D w) hd
  have hGy : ∀ y, H (Canon.toSphereThree y) = 0 →
      G (Canon.toSphereThree y) = Complex.normSq (g y - 1) := fun y hy => by
    simp only [G, Piece.cutGauge, heq y hy.ge]
  have hext : L.IsExtension (L.refined M) M c₀ := isExtension_refined hM
  have hpure : ∀ y b, IsPureAt (N * M) (κ * M) (L.refined M) y b ↔ IsPureAt N κ L y b :=
    fun y b => isPureAt_refine_iff hext hac hκ hκM (.inr rfl) b
  let Neg : Set SphereThree := {x | ∃ y, Canon.toSphereThree y = x ∧ IsPureAt N κ L y true}
  let Pos : Set SphereThree := {x | ∃ y, Canon.toSphereThree y = x ∧ IsPureAt N κ L y false}
  let V : (x : SphereThree) → Set (TangentSpace (𝓡 3) x) := fun x => {v |
    ∃ y w, Canon.toSphereThree y = x ∧ (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) ∧
      (pushForward y w : EuclideanSpace ℝ (Fin 3)) = v ∧ 0 ≤ balanceSlope N κ L y w}
  have hinj := Canon.isOpenEmbedding_toSphereThree.injective
  obtain ⟨P₁, hheight, hsheet, hnear, hedge₁, hcuts⟩ := exists_parentPiece (H := H) (σ := σ)
    (γ := γ) (Neg := Neg) (Pos := Pos) (V := V) hf hφ hε e hΦ h0 hγ hH hσ hH0 hside'
    (fun x hx hxn => by
      obtain ⟨y, rfl, hy⟩ := hxn
      refine ⟨hmodel.sign_neg _ (hedge y hx) y (e.apply_symm_apply _).symm hy, fun hG => ?_⟩
      exact (hσpure y hx (hGy y hx ▸ hG)).1 ((hpure y true).2 hy))
    (fun x hx hxn => by
      obtain ⟨y, rfl, hy⟩ := hxn
      refine ⟨hmodel.sign_pos _ (hedge y hx) y (e.apply_symm_apply _).symm hy, fun hG => ?_⟩
      exact (hσpure y hx (hGy y hx ▸ hG)).2 ((hpure y false).2 hy))
    fun x hx hn hp => by
      obtain ⟨y, rfl⟩ := hspace x hx
      have hn' : ¬IsPureAt N κ L y true := fun h => hn ⟨y, rfl, h⟩
      have hp' : ¬IsPureAt N κ L y false := fun h => hp ⟨y, rfl, h⟩
      obtain ⟨w, hw, hwU, hwT, hbal⟩ :=
        hmodel.transverse _ (hedge y hx) y (e.apply_symm_apply _).symm hn' hp'
      have hwH : fderiv ℝ (fun z => H (Canon.toSphereThree z)) y w = 0 := by
        have hmem : y ∈ roundedPart N κ L.sheets c₀ :=
          (toSphereThree_mem_roundedSide_iff hac hκ hκ₁).1 (hside.le hx.ge)
        have hU : sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y = 15 / 16 :=
          ((mem_frontier_roundedPart_iff hN hac hκ hκ₁).1
            ((toSphereThree_mem_frontier_roundedSide_iff hac hκ hκ₁).1 (hfront _ hx))).2
        -- the share is positive inside, so its differential gives that of the height
        set U := fun z => sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) z - 15 / 16
        have hUs : ContDiff ℝ ∞ U := contDiff_sectorValue.sub contDiff_const
        have hUreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) U y ≠ 0 := fun hd => by
          rw [mfderiv_eq_fderiv] at hd
          obtain ⟨d, hd'⟩ := exists_fderiv_sectorValue_neg hN hκ (hac (vertexNear N y))
            (o := octantOf N y) (y := y) (by rw [hU]; norm_num) (by rw [hU]; norm_num)
          rw [← fderiv_sub_const (15 / 16 : ℝ), show fderiv ℝ _ y = 0 from hd, zero_apply] at hd'
          exact lt_irrefl _ hd'
        obtain ⟨c, -, hc⟩ := Canon.Chartwise.exists_nonneg_smul_fderiv_eq (f := U)
          (g := fun z => H (Canon.toSphereThree z)) (y := y)
          ((hUs.differentiable (by simp)) y).mdifferentiableAt
          (((hH.comp Canon.contMDiff_toSphereThree).contDiff.differentiable (by simp)) y
            ).mdifferentiableAt
          (sub_eq_zero.2 hU) hx hUreg ((eventually_mem_roundedPart_iff hac hκ hκ₁ hmem).mono
            fun z hz hlt => hside.ge
              ((toSphereThree_mem_roundedSide_iff hac hκ hκ₁).2 (hz.1.2 (sub_nonneg.1 hlt.le))))
        rw [chartAt_self_eq] at hc
        change fderiv ℝ (fun z => H (Canon.toSphereThree z)) y = c • fderiv ℝ U y at hc
        rw [hc, smul_apply, show fderiv ℝ U y = _ from fderiv_sub_const _, hwU, smul_zero]
      refine ⟨_, ⟨y, w, rfl, hw, rfl, hbal⟩, ?_, ?_, fun hG => ?_⟩
      · rwa [← fderiv_comp_toSphereThree hH]
      · rw [← fderiv_comp_toSphereThree (f := fun z => P.sign (e.symm z))
          (P.contMDiff_sign.comp e.symm.contMDiff)]
        exact hwT
      · obtain ⟨hσw, hgw⟩ := hband y hx (hGy y hx ▸ hG) hn' hp' w hw hwH hwT
        have hψw : fderiv ℝ (fun z => ψ (Canon.toSphereThree z)) y w = 0 := by
          rw [hderiv y hx, hgw]
        have hdψ : DifferentiableAt ℝ (fun z => ψ (Canon.toSphereThree z)) y :=
          ((hψ.comp Canon.contMDiff_toSphereThree).contDiff.differentiable (by simp)) y
        have hchain : ∀ {F : ℂ → ℝ}, ContDiff ℝ ∞ F →
            fderiv ℝ (fun z => F (ψ (Canon.toSphereThree z))) y w = 0 := fun {F} hF => by
          rw [fderiv_fun_comp y ((hF.differentiable (by simp)) _) hdψ,
            ContinuousLinearMap.comp_apply, hψw, map_zero]
        refine ⟨by rwa [← fderiv_comp_toSphereThree hσ], ?_, ?_⟩
        · rw [← fderiv_comp_toSphereThree (Piece.contMDiff_cutGauge hψ)]
          have hq : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - 1) := by
            simp_rw [Complex.normSq_eq_norm_sq]
            exact (contDiff_id.sub contDiff_const).norm_sq ℝ
          exact hchain hq
        · rw [← fderiv_comp_toSphereThree (f := fun z => (Φ 1 (e.symm z)).im)
            (Complex.imCLM.contDiff.contMDiff.comp hψ)]
          exact hchain Complex.imCLM.contDiff
  refine ⟨P₁, hheight, hsheet, heq, hnear, fun y hy => ?_, hcuts⟩
  obtain ⟨hn, hp, hm⟩ := hedge₁ _ hy
  refine ⟨fun h => hn ⟨y, rfl, (hpure y true).1 h⟩, fun h => hp ⟨y, rfl, (hpure y false).1 h⟩,
    fun h h' => ?_⟩
  obtain ⟨v, ⟨y', w, hy', hw, hwv, hbal⟩, hvH, hvT⟩ := hm
    (fun ⟨z, hz, hz'⟩ => h ((hpure y true).2 (hinj hz ▸ hz')))
    fun ⟨z, hz, hz'⟩ => h' ((hpure y false).2 (hinj hz ▸ hz'))
  obtain rfl := hinj hy'
  refine ⟨w, fun q hq => hw q fun ho => hq (isInOverlap_refine hext hκ hκM ho), fun r hr =>
    hw r fun ho => ?_, ?_, ?_, by rwa [balanceSlope_refine hext hac hκ hκM (.inr rfl)]⟩
  · have hd : ¬(M : ℤ) ∣ normalCoord r (vertexNear (N * M) y') := by
      cases r <;> exact hr
    have hq := quarter_lt_abs hκ hκM hM hd
    unfold IsInOverlap at ho
    rw [magnified_sub, abs_lt] at ho
    split_ifs at hq <;> linarith
  · rw [fderiv_comp_toSphereThree hH, show (pushForward y' w) = v from hwv]
    exact hvH
  · rw [fderiv_comp_toSphereThree P₁.contMDiff_sign, show (pushForward y' w) = v from hwv]
    exact hvT

end FloerLinks.Lattice

end
