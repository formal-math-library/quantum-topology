/-
Lemmas only: a sheet of a modelled piece stretched away from the sutures.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Field
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CarriedSheet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.SlideCrossings
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.SignBalance
import Canon.Lemmas.FloerLinks.Detection.Stretch

/-!
# The stretch

Where both signs are near, the sign of a modelled piece grows along directions that do not lower
the balance, so a motion along these directions takes every part of the rim that is away from the
crossings with the sutures to balances near one in size, along a path of sheets.

## Main results

* `FloerLinks.Lattice.exists_sheetPath_stretch`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree toSphereThree ofSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {y : Space}

/-- Off the overlap on an axis the share of a sector does not change along it. -/
theorem fderiv_sectorValue_eq_zero_of_not_isInOverlap (hac : IsAcuteAt L.sheets (vertexNear N y))
    {p : Plane} (hp : ¬IsInOverlap N κ y p) {o : Octant} {w : Space}
    (hw : ∀ q, q ≠ p → w (axisIndex q) = 0) :
    fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) o) y w = 0 := by
  obtain ⟨d, hd⟩ := hac.exists_direction o
  have hc : ∀ q, pointCoord q (κ⁻¹ • latticeCoords N w) = κ⁻¹ * (w (axisIndex q) * N) := fun q => by
    cases q <;> rfl
  rw [fderiv_sectorValue, fderiv_sectorFun_axis hd (q := p) fun r hr => by rw [hc, hw r hr]; simp,
    deriv_step_eq_zero (not_lt.1 hp)]
  simp

/-- Being in the overlap on an axis depends on that coordinate alone. -/
theorem isInOverlap_iff_exists (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (p : Plane) :
    IsInOverlap N κ y p ↔ ∃ n : ℤ, |y (axisIndex p) * N - n| < κ / 4 := by
  have key : pointCoord p (magnified N κ (vertexNear N y) y) - normalCoord p (vertexNear N y) =
      (y (axisIndex p) * N - normalCoord p (vertexNear N y)) / κ := by
    cases p <;> simp [magnified, pointCoord, normalCoord, axisIndex]
  rw [IsInOverlap, key, abs_div, abs_of_pos hκ, div_lt_iff₀ hκ]
  refine ⟨fun h => ⟨normalCoord p (vertexNear N y), by linarith⟩, fun ⟨n, hn⟩ => ?_⟩
  have h : |y (axisIndex p) * N - normalCoord p (vertexNear N y)| ≤ 1 / 2 :=
    pointCoord_latticeCoords p y ▸ abs_sub_nearestVertex (latticeCoords N y) p
  obtain rfl : n = normalCoord p (vertexNear N y) := by
    have h₁ := abs_lt.1 hn
    have h₂ := abs_le.1 h
    have e₁ : (n : ℝ) < normalCoord p (vertexNear N y) + 1 := by linarith
    have e₂ : (normalCoord p (vertexNear N y) : ℝ) < n + 1 := by linarith
    have e₁' : n < normalCoord p (vertexNear N y) + 1 := by exact_mod_cast e₁
    have e₂' : normalCoord p (vertexNear N y) < n + 1 := by exact_mod_cast e₂
    omega
  linarith

/-- **The stretch.**  Where both signs are near let the sign grow along vectors that do not lower
the balance.  Then for every `c < 1` a path of sheets, made by diffeomorphisms that keep the height,
both parts of the edge, the sutures pointwise and the coordinates that are off the overlap at
either end, ends at a sheet
whose rim has balance at most `c` in size only where it came from a given open set that contains
the crossings with the sutures. -/
theorem exists_sheetPath_stretch (hN : 0 < N) (hreg : L.IsRegular) (hm : IsModel N κ L c₀ P e)
    (hφ : P.IsSheet φ)
    {c : ℝ} (hc : c < 1) {U : Set Space} (hU : IsOpen U)
    (hcross : ∀ y, readHeight P e y = 0 → readSign P e y = 0 →
      φ (e.symm (toSphereThree y)) = 1 → y ∈ U) :
    ∃ D : ℝ → (SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree),
      P.IsSheetPath (fun u => φ ∘ D u) ∧ (∀ x, D 0 x = x) ∧
      (∀ u x, P.height (D u x) = P.height x ∧ (0 < P.sign (D u x) ↔ 0 < P.sign x) ∧
        (P.sign x = 0 → D u x = x)) ∧
      (∀ u y z, e (D u (e.symm (toSphereThree y))) = toSphereThree z →
        ∀ p, ¬IsInOverlap N κ y p ∨ ¬IsInOverlap N κ z p → z (axisIndex p) = y (axisIndex p)) ∧
      ∀ y, readHeight P e y = 0 → φ (D 1 (e.symm (toSphereThree y))) = 1 →
        |signBalance N κ L y| ≤ c →
        ∃ z ∈ U, e (D 1 (e.symm (toSphereThree y))) = toSphereThree z := by
  have hκ := hm.pos
  have hκ₁ := hm.le_one
  have hac := hreg.acute
  set H := readHeight P e
  set S := readSign P e
  set β := signBalance N κ L
  set Z : Set Space := {y | H y = 0}
  have hpole : SphereThree.northPole ∉ e '' P.edge := by
    rw [hm.edge]
    exact northPole_notMem_frontier_roundedSide hN hac hκ hκ₁ L.squares.finite_toSet
  have hZe : ∀ y, H y = 0 → toSphereThree y ∈ e '' P.edge := fun y hy =>
    ⟨_, hy, e.apply_symm_apply _⟩
  have hZF : ∀ y, H y = 0 → y ∈ roundedPart N κ L.sheets c₀ ∧
      sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y = 15 / 16 := fun y hy => by
    have h := hZe y hy
    rw [hm.edge] at h
    exact (mem_frontier_roundedPart_iff hN hac hκ hκ₁).1
      ((toSphereThree_mem_frontier_roundedSide_iff hac hκ hκ₁).1 h)
  have hZc : IsCompact Z := by
    have e₁ : Z = toSphereThree ⁻¹' (e '' P.edge) := Set.ext fun y => ⟨hZe y, fun ⟨x, hx, hxy⟩ => by
      show P.height (e.symm (toSphereThree y)) = 0
      rw [← hxy, e.symm_apply_apply]
      exact hx⟩
    rw [e₁]
    refine Canon.isOpenEmbedding_toSphereThree.isInducing.isCompact_preimage'
      (P.isCompact_edge.image e.continuous) ?_
    rw [Canon.range_toSphereThree]
    exact fun q hq h => hpole (h ▸ hq)
  have hF78 : ∀ y, H y = 0 → 7 / 8 <
      sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y := fun y hy => by
    rw [(hZF y hy).2]; norm_num
  have hF1 : ∀ y, H y = 0 →
      sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y < 1 := fun y hy => by
    rw [(hZF y hy).2]; norm_num
  have hEpos : ∀ y, H y = 0 → 0 < faceShare L.sheets (vertexNear N y) (octantOf N y)
      (magnified N κ (vertexNear N y) y) := fun y hy =>
    faceShare_pos ((by norm_num : (0 : ℝ) < 7 / 8).trans (hF78 y hy)) (hF1 y hy)
  -- the balance near the edge
  set O : Set Space := {y | ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ β z}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hβ : ContDiffOn ℝ ∞ β O := fun y hy => (Eventually.self_of_nhds hy).contDiffWithinAt
  have hZO : Z ⊆ O := fun y hy => (fderiv_signBalance hκ hκ₁ hac (hF78 y hy) (hF1 y hy)).1
  have hβZ : ContinuousOn β Z := hβ.continuousOn.mono hZO
  have hSsign : ∀ y, H y = 0 → |β y| = 1 → 0 < S y * β y := fun y hy h => by
    obtain ⟨h₁, h₂⟩ := signBalance_eq_one_iff (hEpos y hy)
    have hx : e.symm (toSphereThree y) ∈ P.edge := hy
    have hxy : toSphereThree y = e (e.symm (toSphereThree y)) := (e.apply_symm_apply _).symm
    rcases (abs_eq (zero_le_one' ℝ)).1 h with h | h
    · rw [show β y = 1 from h, mul_one]
      exact hm.sign_pos _ hx y hxy (h₁.1 h)
    · rw [show β y = -1 from h, mul_neg_one, neg_pos]
      exact hm.sign_neg _ hx y hxy (h₂.1 h)
  have hβ1 : ∀ y, H y = 0 → |β y| ≤ 1 := fun y hy => abs_signBalance_le_one (hEpos y hy)
  -- beyond some balance the sign is that of the balance
  obtain ⟨b, hcb, hb1, hside⟩ : ∃ b, c < b ∧ b < 1 ∧
      ∀ y, H y = 0 → b < |β y| → 0 < S y * β y := by
    set K := Z ∩ (fun y => S y * β y) ⁻¹' Iic 0
    have hK : IsCompact K := hZc.of_isClosed_subset
      ((contDiff_readSign.continuous.continuousOn.mul hβZ).preimage_isClosed_of_isClosed
        hZc.isClosed isClosed_Iic) inter_subset_left
    obtain ⟨m, hm1, hmax⟩ : ∃ m < (1 : ℝ), ∀ y ∈ K, |β y| ≤ m := by
      rcases K.eq_empty_or_nonempty with h0 | hne
      · exact ⟨0, zero_lt_one, by simp [h0]⟩
      obtain ⟨z, ⟨hz, hzK⟩, hmax⟩ := hK.exists_isMaxOn hne
        ((hβZ.mono inter_subset_left).abs)
      exact ⟨|β z|, (hβ1 z hz).lt_of_ne fun h => (hSsign z hz h).not_ge hzK,
        fun y hy => hmax hy⟩
    refine ⟨(max m c + 1) / 2, ?_, ?_, fun y hy hb => ?_⟩
    · linarith [le_max_right m c]
    · linarith [max_lt hm1 hc]
    · by_contra! hle
      linarith [hmax y ⟨hy, hle⟩, le_max_left m c, max_lt hm1 hc]
  have hband : IsCompact {y | H y = 0 ∧ |β y| ≤ b} :=
    hZc.of_isClosed_subset (hβZ.abs.preimage_isClosed_of_isClosed hZc.isClosed isClosed_Iic)
      inter_subset_left
  -- directions in the band
  set J : Set ℝ := {t | ∃ n : ℤ, |t * N - n| < κ / 4}
  have hJ : IsOpen J := by
    rw [show J = ⋃ n : ℤ, {t : ℝ | |t * N - n| < κ / 4} from Set.ext fun t => by simp [J]]
    exact isOpen_iUnion fun n => isOpen_lt (by fun_prop) continuous_const
  have hJi : ∀ y p, y (axisIndex p) ∉ J ↔ ¬IsInOverlap N κ y p := fun y p =>
    not_congr (isInOverlap_iff_exists hκ hκ₁ p).symm
  have haxis : ∀ i : Fin 3, ∃ p, axisIndex p = i := fun i => by
    fin_cases i
    exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
  have hdir : ∀ y, H y = 0 → |β y| ≤ b → ∃ u w : Space,
      (∀ i, y i ∉ J → u i = 0) ∧ fderiv ℝ H y u ≠ 0 ∧ (∀ i, y i ∉ J → w i = 0) ∧
        fderiv ℝ H y w = 0 ∧ 0 < fderiv ℝ S y w ∧ 0 ≤ fderiv ℝ β y w := by
    intro y hy hb
    obtain ⟨h₁, h₂⟩ := signBalance_eq_one_iff (hEpos y hy)
    have hnot : ∀ t : ℝ, |t| = 1 → β y ≠ t := fun t ht h => by
      rw [h, ht] at hb
      linarith
    obtain ⟨w, hw, hFw, hSw, hbal⟩ := hm.transverse _ hy y (e.apply_symm_apply _).symm
      (fun h => hnot (-1) (by norm_num) (h₂.2 h)) (fun h => hnot 1 abs_one (h₁.2 h))
    set F := sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)
    obtain ⟨k, hk⟩ : ∃ k : ℝ, fderiv ℝ H y = k • fderiv ℝ F y := by
      refine exists_eq_smul_of_eventually_nonneg (a := 15 / 16)
        (contDiff_sectorValue.differentiable (by simp) y).hasFDerivAt
        (contDiff_readHeight.differentiable (by simp) y).hasFDerivAt (hZF y hy).2 hy
        (fun h0 => ?_) ?_
      · obtain ⟨u, hu⟩ := exists_fderiv_sectorValue_neg hN hκ (hac (vertexNear N y))
          (o := octantOf N y) (y := y) ((by norm_num : (0 : ℝ) < 7 / 8).trans (hF78 y hy))
          (hF1 y hy)
        rw [h0] at hu
        exact lt_irrefl _ hu
      · filter_upwards [eventually_mem_roundedPart_iff hac hκ hκ₁ (hZF y hy).1] with z hz hzF
        have hzs := (toSphereThree_mem_roundedSide_iff (c₀ := c₀) hac hκ hκ₁).2 (hz.1.2 hzF)
        rw [← hm.side] at hzs
        obtain ⟨x, hx, hxz⟩ := hzs
        show 0 ≤ P.height (e.symm (toSphereThree z))
        rw [← hxz, e.symm_apply_apply]
        exact hx
    have hne := fderiv_readHeight_ne_zero hy
    rw [hk] at hne
    obtain ⟨p, hp, hFp⟩ : ∃ p, IsInOverlap N κ y p ∧
        fderiv ℝ F y (EuclideanSpace.single (axisIndex p) 1) ≠ 0 := by
      by_contra! hall
      refine right_ne_zero_of_smul hne (ContinuousLinearMap.ext fun x => ?_)
      rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨p, rfl⟩ := haxis i
      rw [map_smul, EuclideanSpace.basisFun_apply]
      by_cases hp : IsInOverlap N κ y p
      · rw [hall p hp, smul_zero]
      · rw [fderiv_sectorValue_eq_zero_of_not_isInOverlap (hac _) hp fun q hq => ?_, smul_zero]
        cases p <;> cases q <;> simp [axisIndex] at hq ⊢
    refine ⟨EuclideanSpace.single (axisIndex p) 1, w, fun i hi => ?_, ?_, fun i hi => ?_, ?_, hSw,
      (fderiv_signBalance hκ hκ₁ hac (hF78 y hy) (hF1 y hy)).2 w hbal⟩
    · have hne' : i ≠ axisIndex p := fun h => (hJi y p).1 (h ▸ hi) hp
      simp [hne']
    · rw [hk, smul_apply, smul_eq_mul]
      exact mul_ne_zero (left_ne_zero_of_smul hne) hFp
    · obtain ⟨q, rfl⟩ := haxis i
      exact hw q ((hJi y q).1 hi)
    · rw [hk, smul_apply, hFw, smul_zero]
  obtain ⟨θ, hθ, h0, hadd, ⟨C, hC, hfix⟩, hθH, hθS0, hθS, hθJ, hreach⟩ :=
    Detection.exists_stretchFlow (J := fun _ => J) contDiff_readHeight contDiff_readSign hZc hO hβ
      hcb (fun _ => hJ) hband (fun y hy => hZO hy.1) hside hdir
  -- the rim away from the crossings
  have hgc : Continuous fun z => φ (e.symm (toSphereThree z)) :=
    hφ.contMDiff.continuous.comp (e.symm.continuous.comp Canon.continuous_toSphereThree)
  set R := (Z ∩ {z | φ (e.symm (toSphereThree z)) = 1}) \ U
  obtain ⟨T, hT⟩ := hreach R
    ((hZc.inter_right (isClosed_eq hgc continuous_const)).diff hU)
    fun z hz => ⟨hz.1.1, fun h => hz.2 (hcross z hz.1.1 h hz.1.2)⟩
  obtain ⟨E, hE, hEy, hEfix⟩ := exists_diffeomorph_family_of_motion hθ h0 hadd hC hfix
  let D : ℝ → (SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) := fun u =>
    (e.trans (E (-(u * T)))).trans e.symm
  have hread : ∀ x, e x ≠ SphereThree.northPole → ∃ y, x = e.symm (toSphereThree y) := fun x hx =>
    ⟨ofSphereThree (e x), by rw [Canon.toSphereThree_ofSphereThree hx, e.symm_apply_apply]⟩
  have hval : ∀ u y, D u (e.symm (toSphereThree y)) =
      e.symm (toSphereThree (θ (-(u * T)) y)) := fun u y => by simp [D, hEy]
  have hpoleD : ∀ u x, e x = SphereThree.northPole → D u x = x := fun u x hx => by
    have : e x ∉ toSphereThree '' C := fun ⟨y, _, hy⟩ =>
      Canon.toSphereThree_ne_northPole y (hy.trans hx)
    simp [D, hEfix _ _ this]
  have hkeep : ∀ u x, P.height (D u x) = P.height x ∧ (0 < P.sign (D u x) ↔ 0 < P.sign x) ∧
      (P.sign x = 0 → D u x = x) := fun u x => by
    by_cases hx : e x = SphereThree.northPole
    · rw [hpoleD u x hx]
      exact ⟨rfl, Iff.rfl, fun _ => rfl⟩
    · obtain ⟨y, rfl⟩ := hread x hx
      rw [hval]
      exact ⟨hθH _ y, (hθS _ y).1, fun h => by rw [hθS0 _ y h]⟩
  have hzero : ∀ u x, P.sign (D u x) = 0 ↔ P.sign x = 0 := fun u x => by
    refine ⟨fun h => ?_, fun h => by rw [(hkeep u x).2.2 h, h]⟩
    by_cases hx : e x = SphereThree.northPole
    · rwa [hpoleD u x hx] at h
    · obtain ⟨y, rfl⟩ := hread x hx
      rw [hval] at h
      exact (hθS _ y).2.1 h
  have hsets : ∀ u, P.HasSameSets (P.comap (D u)) := fun u => by
    have hs : ∀ x, (0 ≤ P.sign (D u x) ↔ 0 ≤ P.sign x) ∧
        (P.sign (D u x) ≤ 0 ↔ P.sign x ≤ 0) := fun x => by
      constructor
      · rw [le_iff_eq_or_lt, le_iff_eq_or_lt, eq_comm, hzero, (hkeep u x).2.1, eq_comm]
      · rw [← not_lt, ← not_lt, (hkeep u x).2.1]
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · show 0 ≤ P.height (D u x) ↔ 0 ≤ P.height x
      rw [(hkeep u x).1]
    · show P.height (D u x) = 0 ∧ 0 ≤ P.sign (D u x) ↔ P.height x = 0 ∧ 0 ≤ P.sign x
      rw [(hkeep u x).1, (hs x).1]
    · show P.height (D u x) = 0 ∧ P.sign (D u x) ≤ 0 ↔ P.height x = 0 ∧ P.sign x ≤ 0
      rw [(hkeep u x).1, (hs x).2]
    · show D u x ∈ P.filled ↔ x ∈ P.filled
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rwa [(hkeep u x).2.2 ((hzero u x).1 (P.filled_subset h).2)] at h
      · rwa [(hkeep u x).2.2 (P.filled_subset h).2]
  have hDs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × SphereThree => D p.1 p.2 :=
    e.symm.contMDiff.comp (hE.comp
      ((((contDiff_id.mul contDiff_const).neg).contMDiff.comp contMDiff_fst).prodMk
        (e.contMDiff.comp contMDiff_snd)))
  refine ⟨D, ⟨hφ.contMDiff.comp hDs, fun u _ => (hsets u).isSheet_iff.1 (hφ.comap (D u))⟩,
    fun x => ?_, hkeep, fun u y z hz p hp => ?_, fun y hy h1 hb => ?_⟩
  · by_cases hx : e x = SphereThree.northPole
    · exact hpoleD 0 x hx
    · obtain ⟨y, rfl⟩ := hread x hx
      rw [hval, zero_mul, neg_zero, h0]
  · rw [hval, e.apply_symm_apply] at hz
    rw [← Canon.isOpenEmbedding_toSphereThree.injective hz] at hp ⊢
    rcases hp with hp | hp
    · exact hθJ _ y _ ((hJi y p).2 hp)
    · have h := hθJ (u * T) _ _ ((hJi _ p).2 hp)
      rw [← hadd, add_neg_cancel, h0] at h
      exact h.symm
  · rw [hval] at h1
    refine ⟨θ (-(1 * T)) y, ?_, by rw [hval, e.apply_symm_apply]⟩
    by_contra hnot
    have h := hT T le_rfl _ ⟨⟨(hθH _ y).trans hy, h1⟩, hnot⟩
    rw [← hadd, one_mul, add_neg_cancel, h0] at h
    exact h.not_ge hb

end FloerLinks.Lattice

end
