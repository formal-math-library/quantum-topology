/-
Lemmas only: a sheet of a model with straight crossings with the sutures.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Linearise
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.PathValues
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.StraightMeet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Stretched

/-!
# Straight crossings

The crossings of a sheet with the sutures of a model slide into given open sets where one
axis is out of the overlap, so the sutures are transverse to its planes, and the sheet becomes,
along a path of sheets, a turn linear in that coordinate near each crossing.

## Main results

* `FloerLinks.Lattice.IsModel.exists_straightenedSheet`
-/

noncomputable section

open Set Function Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree toSphereThree ofSphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {y : Space}

/-- A vector that keeps the share of the sector keeps the height. -/
theorem IsModel.fderiv_readHeight_apply_eq_zero (h : IsModel N κ L c₀ P e) (hN : 0 < N)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hy : readHeight P e y = 0) {v : Space}
    (hv : fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y v = 0) :
    fderiv ℝ (readHeight P e) y v = 0 := by
  set F := sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) with hF
  obtain ⟨hyR, hFy⟩ := (mem_frontier_roundedPart_iff hN hac h.pos h.le_one).1
    ((h.readHeight_eq_zero_iff hac).1 hy)
  obtain ⟨u, hu⟩ := exists_fderiv_sectorValue_neg hN h.pos (hac (vertexNear N y))
    (o := octantOf N y) (y := y) (by rw [hFy]; norm_num) (by rw [hFy]; norm_num)
  obtain ⟨k, hk⟩ := exists_eq_smul_of_eventually_nonneg (a := 15 / 16)
    (contDiff_sectorValue.differentiable (by simp) y).hasFDerivAt
    (contDiff_readHeight.differentiable (by simp) y).hasFDerivAt hFy hy
    (fun h0 => by rw [h0] at hu; exact lt_irrefl _ hu) (by
      filter_upwards [eventually_mem_roundedPart_iff hac h.pos h.le_one hyR] with z hz hzF
      have hzs := (toSphereThree_mem_roundedSide_iff (c₀ := c₀) hac h.pos h.le_one).2 (hz.1.2 hzF)
      rw [← h.side] at hzs
      obtain ⟨x, hx, hxz⟩ := hzs
      show 0 ≤ P.height (e.symm (toSphereThree z))
      rw [← hxz, e.symm_apply_apply]
      exact hx)
  rw [hk, smul_apply, ← hF, hv, smul_zero]

/-- **Straight crossings.**  Let open sets, one for each axis and out of the overlap on it, meet
every component of the sutures.  Then a path of sheets ends at a sheet that has its crossings with
the sutures in them and is near each a turn linear in the coordinate of its axis; it takes no
value `-1` on the piece if the first sheet takes none. -/
theorem IsModel.exists_straightenedSheet (h : IsModel N κ L c₀ P e) (hN : 0 < N)
    (hreg : L.IsRegular) (hφ : P.IsSheet φ) (hf : P.filled = ∅) {S : Plane → Set Space}
    (hSo : ∀ q, IsOpen (S q)) (hS : ∀ q, ∀ y ∈ S q, ¬IsInOverlap N κ y q)
    (hmeet : ∀ y, readHeight P e y = 0 → readSign P e y = 0 →
      (connectedComponentIn {z | readHeight P e z = 0 ∧ readSign P e z = 0} y ∩
        ⋃ q, S q).Nonempty) :
    ∃ Φ : ℝ → SphereThree → ℂ, P.IsSheetPath Φ ∧ Φ 0 = φ ∧
      ((∀ x ∈ P.side, φ x ≠ -1) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ u x ≠ -1) ∧
      ∀ y, readHeight P e y = 0 → readSign P e y = 0 → Φ 1 (e.symm (toSphereThree y)) = 1 →
        ∃ (q : Plane) (a : ℝ), a ≠ 0 ∧ y ∈ S q ∧
          ∀ᶠ z in 𝓝 y, Φ 1 (e.symm (toSphereThree z)) =
            Complex.exp ((a * (z (axisIndex q) - y (axisIndex q)) : ℝ) * Complex.I) := by
  classical
  have hac := hreg.acute
  have hpole : SphereThree.northPole ∉ e '' P.edge := by
    rw [h.edge]
    exact northPole_notMem_frontier_roundedSide hN hac h.pos h.le_one L.squares.finite_toSet
  obtain ⟨D, hD, hD0, hDk, -, hDin⟩ := exists_sheetPath_slide hφ hf hpole
    (isOpen_iUnion hSo) isOpen_univ (subset_univ _) hmeet
  set φ₁ : SphereThree → ℂ := φ ∘ D 1
  have hφ₁ : P.IsSheet φ₁ := hD.isSheet 1 ⟨zero_le_one, le_rfl⟩
  set π : Space → SphereThree := fun z => e.symm (toSphereThree z)
  have hin : ∀ y, readHeight P e y = 0 → readSign P e y = 0 → φ₁ (π y) = 1 →
      y ∈ ⋃ q, S q := fun y hh hs h1 => by
    obtain ⟨z, hz, hze⟩ := hDin (π y) ⟨hh, hs⟩ h1
    rw [e.apply_symm_apply] at hze
    exact Canon.isOpenEmbedding_toSphereThree.injective hze ▸ hz
  have hfin : ((fun x => ofSphereThree (e x)) '' (P.rim φ₁ ∩ P.sutures)).Finite :=
    hφ₁.finite_rim_inter_sutures.image _
  have hcross : ∀ y, y ∈ hfin.toFinset ↔
      readHeight P e y = 0 ∧ readSign P e y = 0 ∧ φ₁ (π y) = 1 := fun y => by
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, fun ⟨hh, hs, h1⟩ => ⟨π y, ⟨⟨hh, h1⟩, hh, hs⟩, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have hne : e x ≠ SphereThree.northPole := fun h' => hpole ⟨x, hx.2.1, h'⟩
      simpa [readHeight, readSign, π, Canon.toSphereThree_ofSphereThree hne, e.symm_apply_apply]
        using And.intro hx.2.1 ⟨hx.2.2, hx.1.2⟩
    · show ofSphereThree (e (π y)) = y
      rw [e.apply_symm_apply, Canon.ofSphereThree_toSphereThree]
  -- at a crossing the coordinate is a parameter of the suture
  set g : Space → ℝ := fun z => (φ₁ (π z)).im
  have hlin : ∀ y ∈ hfin.toFinset, ∃ (q : Plane) (a : ℝ), a ≠ 0 ∧
      y ∈ S q ∧
      ∀ v, fderiv ℝ (readHeight P e) y v = 0 → fderiv ℝ (readSign P e) y v = 0 →
        a * v (axisIndex q) = fderiv ℝ g y v := by
    intro y hy
    obtain ⟨hh, hs, h1⟩ := (hcross y).1 hy
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hin y hh hs h1)
    have hnot : ¬IsInOverlap N κ y q := hS q y hq
    obtain ⟨w, hw₀, hwF, hwS, -⟩ := h.transverse _ hh y (e.apply_symm_apply _).symm
      (fun hb => h.readSign_ne_zero hh hb hs) (fun hb => h.readSign_ne_zero hh hb hs)
    change 0 < fderiv ℝ (readSign P e) y w at hwS
    set u : Space := EuclideanSpace.single (axisIndex q) 1
    set v := u + (-(fderiv ℝ (readSign P e) y u) / fderiv ℝ (readSign P e) y w) • w with hv
    have hvq : v (axisIndex q) = 1 := by simp [hv, u, hw₀ q hnot]
    have hvS : fderiv ℝ (readSign P e) y v = 0 := by
      rw [hv, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hwS.ne', add_neg_cancel]
    have hvH : fderiv ℝ (readHeight P e) y v = 0 := by
      refine h.fderiv_readHeight_apply_eq_zero hN hac hh ?_
      rw [hv, map_add, map_smul, hwF, smul_zero, add_zero]
      exact fderiv_sectorValue_eq_zero_of_not_isInOverlap (hac _) hnot fun p hp => by
        cases p <;> cases q <;> simp [u, axisIndex] at hp ⊢
    -- the three functions are coordinates at a crossing
    have hc : ContDiff ℝ ∞ g := (Detection.comp_toSphereThree
      ((Complex.imCLM.contDiff.contMDiff.comp hφ₁.contMDiff).comp e.symm.contMDiff)).1
    have hT : Surjective ((fderiv ℝ (readHeight P e) y).prod
        ((fderiv ℝ (readSign P e) y).prod (fderiv ℝ g y))) := by
      have hd := surjective_fderiv_comp_symm
        (f := fun x => (P.height x, P.sign x, (φ₁ x).im))
        (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
          (Complex.imCLM.contDiff.contMDiff.comp hφ₁.contMDiff))) e
        (x := π y) (y := y) (e.apply_symm_apply _).symm (hφ₁.transverse_sutures _ hh hs h1)
      have e₁ := (contDiff_readHeight (P := P) (e := e)).differentiable (by simp) y
      have e₂ := (contDiff_readSign (P := P) (e := e)).differentiable (by simp) y
      have e₃ := hc.differentiable (by simp) y
      rw [← (e₁.hasFDerivAt.prodMk (e₂.hasFDerivAt.prodMk e₃.hasFDerivAt)).fderiv]
      exact hd
    have hinj : Injective ((fderiv ℝ (readHeight P e) y).prod
        ((fderiv ℝ (readSign P e) y).prod (fderiv ℝ g y))).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hT
    have hzero : ∀ v', fderiv ℝ (readHeight P e) y v' = 0 → fderiv ℝ (readSign P e) y v' = 0 →
        fderiv ℝ g y v' = 0 → v' = 0 := fun v' h₁ h₂ h₃ =>
      hinj (by simp [h₁, h₂, h₃])
    set a := fderiv ℝ g y v
    have ha : a ≠ 0 := fun h0 => by
      have := congrArg (fun x : Space => x (axisIndex q)) (hzero v hvH hvS h0)
      simp [hvq] at this
    refine ⟨q, a, ha, hq, fun v' h₁ h₂ => ?_⟩
    have h0 := hzero (v' - (fderiv ℝ g y v' / a) • v) (by simp [h₁, hvH]) (by simp [h₂, hvS])
      (by simp [a, div_mul_cancel₀ _ ha])
    have := congrArg (fun x : Space => x (axisIndex q)) (sub_eq_zero.1 h0)
    simp only [PiLp.smul_apply, hvq, smul_eq_mul, mul_one] at this
    rw [this, mul_div_cancel₀ _ ha]
  have : Nonempty Plane := ⟨.xy⟩
  choose! q a ha hq hA using hlin
  obtain ⟨Ψ, hΨ, hΨ0, -, hΨre, hΨsut, hΨlin⟩ := exists_linearisedSheets hφ₁ e hfin.toFinset
    (fun y => a y • EuclideanSpace.proj (𝕜 := ℝ) (axisIndex (q y)))
    (fun y hy => ⟨((hcross y).1 hy).1, ((hcross y).1 hy).2.1, ((hcross y).1 hy).2.2,
      fun v h₁ h₂ => by
        simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]
        exact hA y hy v h₁ h₂⟩)
    (W := fun _ => univ) fun _ _ => univ_mem
  obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘval⟩ := exists_joinedPath hD hΨ hΨ0.symm
  refine ⟨Θ, hΘ, hΘ0.trans (funext fun x => by simp [hD0]), fun hne u huI x hx => ?_,
    fun y hh hs h1 => ?_⟩
  · have hside : ∀ v, φ (D v x) ≠ -1 := fun v =>
      hne _ (show 0 ≤ P.height (D v x) from (hDk v x).1.symm ▸ hx)
    obtain ⟨v, hv, hu | hu⟩ := hΘval u huI <;> rw [hu]
    · exact hside v
    · intro h1
      by_cases hch : Ψ v x = φ₁ x
      · exact hside 1 (hch.symm.trans h1)
      · have := hΨre v hv x hch
        rw [h1] at this
        norm_num at this
  · rw [hΘ1] at h1 ⊢
    have hy : y ∈ hfin.toFinset := (hcross y).2 ⟨hh, hs,
      (hΨsut 1 ⟨zero_le_one, le_rfl⟩ _ ⟨hh, hs⟩).1 h1⟩
    refine ⟨q y, a y, ha y hy, hq y hy, (hΨlin y hy).mono ?_⟩
    intro z hz
    rw [hz]
    simp

end FloerLinks.Lattice

end
