/-
Lemmas only: every carried sheet extends over the collar.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Extension
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.ExtendedSheet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CarriedSheet

/-!
# Carried sheets extend over the collar

In the coordinates of the lattice the open region, the closed sectors and the rounding are those of
the extension over the collar, so a carried sheet extends: invariant along the field up to a level
as high as wished below fifteen sixteenths, with the values in the collar carried along the curves
of the field, and never `-1` if the sheet never is.

## Main results

* `FloerLinks.Lattice.openRegion_eq`, `FloerLinks.Lattice.sectorBox_eq`: the dictionary.
* `FloerLinks.Lattice.exists_isExtendedSheet`: the extended sheet.
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {sheets : Set Square} {c₀ v : Vertex} {o : Octant}

/-- Space in the coordinates of the lattice. -/
theorem exists_latticeEquiv (hN : 0 < N) : ∃ T : Space ≃L[ℝ] ℝ × ℝ × ℝ,
    ⇑T = latticeCoords N ∧ ∀ w, T.symm w = (N : ℝ)⁻¹ • !₂[w.2.1, w.1, w.2.2] := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  have hinv : ∀ w, T ((N : ℝ)⁻¹ • !₂[w.2.1, w.1, w.2.2]) = w := fun w => by
    rw [hT]
    simp [latticeCoords]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    rw [hT] at hy
    simp [latticeCoords, Prod.ext_iff, hN'] at hy
    ext i
    fin_cases i
    exacts [hy.2.1, hy.1, hy.2.2]
  let T' := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hinj, fun w => ⟨_, hinv w⟩⟩).toContinuousLinearEquiv
  refine ⟨T', by rw [← hT]; rfl, fun w => ?_⟩
  apply T'.injective
  rw [T'.apply_symm_apply]
  exact (hinv w).symm

/-- The closed cube of an octant in the coordinates of the lattice. -/
theorem mem_octantBox_iff {y : Space} :
    y ∈ octantBox N v o ↔ octantCube v o ∈ cubesAt (latticeCoords N y) := by
  refine forall_congr' fun q => ?_
  rw [normalCoord_octantCube, pointCoord_latticeCoords]
  cases o.side q <;> simp only [Bool.false_eq_true, if_true, if_false, Set.mem_Icc, Int.cast_sub,
    Int.cast_one, sub_zero] <;>
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The open region in the coordinates of the lattice. -/
theorem openRegion_eq (hac : ∀ u, IsAcuteAt sheets u) :
    openRegion N sheets c₀ =
      latticeCoords N ⁻¹' openCells sheets {c | SameRegion sheets c₀ c} := by
  ext y
  constructor
  · intro h
    have hv := isNear_nearestVertex (latticeCoords N y)
    refine ⟨fun c hc => ?_, fun c hc c' hc' _ => ?_⟩
    · obtain ⟨a, rfl⟩ := exists_octant_of_isNear hv hc
      exact (h _ a (mem_octantBox_iff.2 hc)).1
    · obtain ⟨a, rfl⟩ := exists_octant_of_isNear hv hc
      obtain ⟨a', rfl⟩ := exists_octant_of_isNear hv hc'
      exact (inSector_iff hac).2 ((h _ a (mem_octantBox_iff.2 hc)).2 a' (mem_octantBox_iff.2 hc'))
  · exact fun h v o ho => ⟨h.1 (mem_octantBox_iff.1 ho), fun o' ho' =>
      sameSector_of_pairwise hac h.2 (mem_octantBox_iff.1 ho) (mem_octantBox_iff.1 ho')⟩

/-- The open region is open. -/
theorem isOpen_openRegion (hac : ∀ u, IsAcuteAt sheets u) :
    IsOpen (openRegion N sheets c₀) := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  rw [openRegion_eq hac, ← hT]
  exact (isOpen_openCells _ _).preimage T.continuous

/-- The closure of a sector in the coordinates of the lattice. -/
theorem sectorBox_eq :
    sectorBox N sheets v o = latticeCoords N ⁻¹' closedSector sheets v o := by
  ext y
  simp only [sectorBox, Set.mem_iUnion₂, Set.mem_ofPred_eq, mem_octantBox_iff, Set.mem_preimage,
    closedSector, sectorCubes, Set.exists_mem_image]
  simp only [exists_prop]

/-- The rounded part in the coordinates of the lattice. -/
theorem mem_roundedPart_iff_cellValue (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {y : Space} :
    y ∈ roundedPart N κ sheets c₀ ↔
      latticeCoords N y ∈ openCells sheets {c | SameRegion sheets c₀ c} ∧
        15 / 16 ≤ cellValue sheets κ (latticeCoords N y) := by
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨h.1.1 (nearOctant_mem _), h.2⟩⟩
  have := roundedPart_subset_openRegion hac hκ hκ₁ h
  rwa [openRegion_eq hac] at this

variable {L : Layout} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}

/-- **Every carried sheet extends over the collar.** -/
theorem exists_isExtendedSheet (hN : 0 < N) (hreg : L.IsRegular)
    (h : IsCarriedSheet N κ L c₀ P φ e g) {b₀ : ℝ} (hb₀ : b₀ < 15 / 16) :
    ∃ (b : ℝ) (g' : Space → ℂ), b₀ ≤ b ∧ 7 / 8 < b ∧ b < 15 / 16 ∧
      IsExtendedSheet N κ L c₀ P φ e g' ∧
      (∀ y ∈ openRegion N L.sheets c₀,
        sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ b →
          fderiv ℝ g' y (spaceField N L.sheets (vertexNear N y) (octantOf N y) y) = 0) ∧
      (∃ (r : Space → ℝ × ℝ × ℝ) (c : ℝ), ContDiffOn ℝ ∞ r (openRegion N L.sheets c₀) ∧
        (∀ y ∈ openRegion N L.sheets c₀,
          sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ b →
            cellValue L.sheets κ (r y) = c) ∧
        ∀ y ∈ openRegion N L.sheets c₀,
        sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ 15 / 16 →
          ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = latticeCoords N y ∧ γ τ = r y ∧
            (∀ t ∈ Icc 0 τ, γ t ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} ∧
              ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField L.sheets (γ t)) t) ∧
            b ≤ cellValue L.sheets κ (γ τ) ∧ cellValue L.sheets κ (γ τ) ≤ 15 / 16 ∧
            ∀ z, latticeCoords N z = γ τ → g' y = unitValue (g z)) ∧
      ((∀ x ∈ P.side, φ x ≠ -1) → (∀ y ∈ openRegion N L.sheets c₀, g' y ≠ -1) ∧
        ∀ v o (G : Space → ℂ), SameRegion L.sheets c₀ (octantCube v o) → Continuous G →
          EqOn G g' (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀) →
            ∀ y ∈ sectorBox N L.sheets v o, G y ≠ -1) := by
  obtain ⟨T, hT, hTs⟩ := exists_latticeEquiv hN
  have hκ := h.model.pos
  have hκ₁ := h.model.le_one
  set R := {c | SameRegion L.sheets c₀ c}
  have hR : ∀ s : Square, s ∉ L.sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R) := fun s hs =>
    ⟨fun ht => Relation.ReflTransGen.tail ht ⟨s, hs, true, rfl, rfl⟩,
      fun hf => Relation.ReflTransGen.tail hf ⟨s, hs, false, rfl, rfl⟩⟩
  set γ := fun p => g (T.symm p) with hγ
  have hγs : ContDiff ℝ ∞ γ := h.contDiff.comp T.symm.contDiff
  have hpart : ∀ {p}, T.symm p ∈ roundedPart N κ L.sheets c₀ ↔
      p ∈ openCells L.sheets R ∧ 15 / 16 ≤ cellValue L.sheets κ p := fun {p} => by
    rw [mem_roundedPart_iff_cellValue hreg.acute hκ hκ₁, ← hT, T.apply_symm_apply]
  -- derivatives are carried by the linear change of coordinates
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : ℝ × ℝ × ℝ → F) (y : Space),
      fderiv ℝ (fun z => G (T z)) y = (fderiv ℝ G (T y)).comp (T : Space →L[ℝ] ℝ × ℝ × ℝ) :=
    fun {F} _ _ G y => T.comp_right_fderiv (f := G) (x := y)
  have hd' : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Space → F) (y : Space),
      fderiv ℝ (fun q => G (T.symm q)) (T y) =
        (fderiv ℝ G y).comp (T.symm : ℝ × ℝ × ℝ →L[ℝ] Space) := fun {F} _ _ G y => by
    have := T.symm.comp_right_fderiv (f := G) (x := T y)
    rwa [T.symm_apply_apply] at this
  -- the pair of the value and the imaginary part in the two coordinate systems
  have hpair : ∀ (G : ℝ × ℝ × ℝ → ℂ) (y : Space), T y ∈ openCells L.sheets R →
      fderiv ℝ (fun z => (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) z, (G (T z)).im))
        y = (fderiv ℝ (fun q => (cellValue L.sheets κ q, (G q).im)) (T y)).comp
          (T : Space →L[ℝ] ℝ × ℝ × ℝ) := fun G y hy => by
    rw [← hd]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [T.continuous.continuousAt.eventually (eventually_cellValue_eq hreg.acute hκ hκ₁
      hy (isNear_nearestVertex _) (nearOctant_mem _))] with z hz
    rw [hz, hT]
    rfl
  obtain ⟨r, γ₀, hγ₀, hr⟩ := h.bounded
  obtain ⟨b, g', hb, hb7, hb15, hg'i, ⟨rr, cl, hrr, hrlev, hg'c⟩, hg'ne, hg's, hg'eq, hg'n, hg'r,
      hg'b, hg't, hsec⟩ :=
    exists_collarExtension hreg.acute L.squares.finite_toSet hR hκ hκ₁ hγs
      (fun p hp hf => h.norm_eq_one _ (hpart.2 ⟨hp, hf⟩))
      (fun p hp hf h1 h0 => h.regular _ (hpart.2 ⟨hp, hf⟩) h1 (by
        obtain ⟨y, rfl⟩ := T.surjective p
        rw [hd' (fun z => (g z).im) y] at h0
        refine ContinuousLinearMap.ext fun w => ?_
        simpa using congrArg (fun A => A (T w)) h0))
      ⟨‖(T : Space →L[ℝ] ℝ × ℝ × ℝ)‖ * max r 0, γ₀, hγ₀, fun p hp hf hlt =>
        hr _ (hpart.2 ⟨hp, hf⟩) (by
          by_contra! hn
          refine hlt.not_ge ?_
          calc ‖p‖ = ‖(T : Space →L[ℝ] ℝ × ℝ × ℝ) (T.symm p)‖ := by simp
            _ ≤ ‖(T : Space →L[ℝ] ℝ × ℝ × ℝ)‖ * ‖T.symm p‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ ≤ _ := by gcongr; exact hn.trans (le_max_left _ _))⟩
      (fun p hp hf h1 => by
        obtain ⟨y, rfl⟩ := T.surjective p
        have hy : y ∈ roundedPart N κ L.sheets c₀ := by
          rw [← T.symm_apply_apply y]; exact hpart.2 ⟨hp, hf.ge⟩
        have hfr : y ∈ frontier (roundedPart N κ L.sheets c₀) :=
          (mem_frontier_roundedPart_iff hN hreg.acute hκ hκ₁).2 ⟨hy, by rw [hT] at hf; exact hf⟩
        have hs := h.transverse y hfr (by simpa [γ] using h1)
        have e₁ := hpair γ y hp
        simp only [γ, T.symm_apply_apply] at e₁
        rw [e₁] at hs
        exact fun w => (hs w).elim fun u hu => ⟨T u, hu⟩) hb₀
  have hreg' : ∀ {y}, y ∈ openRegion N L.sheets c₀ → T y ∈ openCells L.sheets R := fun {y} hy => by
    rw [openRegion_eq hreg.acute, ← hT] at hy
    exact hy
  refine ⟨b, fun y => g' (T y), hb, hb7, hb15,
    ⟨h.model, fun x hx y hy => ?_, ?_, ?_, ?_, ?_, ?_, fun v o ho => ?_⟩,
    fun y hy hle => ?_,
    ⟨fun y => rr (T y), cl, hrr.comp T.contDiff.contDiffOn fun y hy => hreg' hy,
      fun y hy hle => hrlev _ (hreg' hy) (by rw [hT]; exact hle), fun y hy hle => ?_⟩, fun hφ => ?_⟩
  · have hy' : T.symm (T y) ∈ roundedPart N κ L.sheets c₀ := by
      rw [T.symm_apply_apply, ← toSphereThree_mem_roundedSide_iff hreg.acute hκ hκ₁, hy,
        ← h.model.side]
      exact mem_image_of_mem e hx
    obtain ⟨hy₁, hy₂⟩ := hpart.1 hy'
    rw [hg'eq _ hy₁ hy₂, hγ]
    simp [h.eq_sheet x y hy]
  · rw [openRegion_eq hreg.acute, ← hT]
    exact hg's.comp T.contDiff.contDiffOn fun y hy => hy
  · rw [openRegion_eq hreg.acute, ← hT]
    exact fun y hy => hg'n _ hy
  · rw [openRegion_eq hreg.acute, ← hT]
    intro y hy h1 h0
    rw [hd (fun q => (g' q).im) y] at h0
    refine hg'r _ hy h1 (ContinuousLinearMap.ext fun w => ?_)
    simpa using congrArg (fun A => A (T.symm w)) h0
  · obtain ⟨ρ, γ₁, hγ₁, hρ⟩ := hg'b
    refine ⟨‖(T.symm : ℝ × ℝ × ℝ →L[ℝ] Space)‖ * max ρ 0, γ₁, hγ₁, fun y hy hlt => hρ _ ?_ ?_⟩
    · rw [openRegion_eq hreg.acute, ← hT] at hy
      exact hy
    · by_contra! hn
      refine hlt.not_ge ?_
      calc ‖y‖ = ‖(T.symm : ℝ × ℝ × ℝ →L[ℝ] Space) (T y)‖ := by simp
        _ ≤ ‖(T.symm : ℝ × ℝ × ℝ →L[ℝ] Space)‖ * ‖T y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := by gcongr; exact hn.trans (le_max_left _ _)
  · rw [openRegion_eq hreg.acute, ← hT]
    intro y hy h1 hle
    rw [hpair g' y hy]
    exact (hg't _ hy h1 (by rw [hT]; exact hle)).comp T.surjective
  · obtain ⟨G, hGs, hGg, hGn, -, hGf, hGk⟩ := hsec v o ho
    refine ⟨fun y => G (T y), hGs.comp T.contDiff, ?_, ?_, fun a q ha hex y hy h1 => ?_,
      fun y hy hyU => ?_⟩
    · rw [sectorBox_eq, openRegion_eq hreg.acute, ← hT]
      exact fun y hy => hGg hy
    · rw [sectorBox_eq, ← hT]
      exact fun y hy => hGn _ hy
    · obtain ⟨w, hw, hw'⟩ := hGf a q ha hex (T y)
        (by rw [hT]; exact mem_octantBox_iff.1 hy.1)
        (by rw [hT, pointCoord_latticeCoords]; exact hy.2) h1
      refine ⟨T.symm w, ?_, ?_⟩
      · have e₂ : pointCoord q (latticeCoords N (T.symm w)) = 0 := by
          rw [← hT, T.apply_symm_apply]; exact hw
        rw [pointCoord_latticeCoords, mul_eq_zero] at e₂
        exact e₂.resolve_right (Nat.cast_ne_zero.2 hN.ne')
      · rw [hd (fun p => (G p).im) y]
        simpa using hw'
    · rw [sectorBox_eq, ← hT] at hy ⊢
      rw [openRegion_eq hreg.acute, ← hT] at hyU
      filter_upwards [T.continuous.continuousAt.eventually (hGk _ hy hyU)] with z hz hzB
      rw [hd G z]
      have e₂ : T (spaceField N L.sheets v o z) =
          mixedField L.sheets (sectorCubes L.sheets v o) (T z) := by
        rw [← T.symm.injective.eq_iff, T.symm_apply_apply, hTs]
        simp only [spaceField, hT]
      simpa [e₂] using hz hzB
  · have hsub : cubesAt (T y) ⊆ sectorCubes L.sheets (vertexNear N y) (octantOf N y) := by
      intro c hc
      rw [hT] at hc
      obtain ⟨a, rfl⟩ := exists_octant_of_isNear (isNear_nearestVertex _) hc
      exact ⟨a, sameSector_of_pairwise hreg.acute (hT ▸ hreg' hy).2 (nearOctant_mem _) hc, rfl⟩
    have e₁ : T (spaceField N L.sheets (vertexNear N y) (octantOf N y) y) =
        collarField L.sheets (T y) := by
      rw [← T.symm.injective.eq_iff, T.symm_apply_apply, hTs,
        collarField_eq_mixedField hreg.acute (pairwise_sectorCubes hreg.acute) hsub]
      simp only [spaceField, hT]
    rw [hd g' y]
    simpa [e₁] using hg'i _ (hreg' hy) (by rw [hT]; exact hle)
  · obtain ⟨τ, γ', hτ, hγ0, hγe, hγc, hlo, hhi, hval⟩ := hg'c _ (hreg' hy) (by rw [hT]; exact hle)
    refine ⟨τ, γ', hτ, by rw [hγ0, hT], hγe, hγc, hlo, hhi, fun z hz => ?_⟩
    show g' (T y) = _
    rw [hval, ← hz, ← hT, hγ]
    simp
  · have hne : ∀ p ∈ openCells L.sheets R, g' p ≠ -1 := hg'ne fun p hp hf => by
      have hy : Canon.toSphereThree (T.symm p) ∈ e '' P.side := by
        rw [h.model.side, toSphereThree_mem_roundedSide_iff hreg.acute hκ hκ₁]
        exact hpart.2 ⟨hp, hf⟩
      obtain ⟨x, hx, hxe⟩ := hy
      simpa [hγ, h.eq_sheet x _ hxe.symm] using hφ x hx
    refine ⟨fun y hy => hne _ (hreg' hy), fun v o G ho hG hGg y hy => ?_⟩
    obtain ⟨G', hG's, hG'g, -, hG'v, -⟩ := hsec v o ho
    rw [sectorBox_eq, ← hT] at hy
    obtain ⟨c, hc, hcp⟩ := id hy
    obtain ⟨x, hx, hxv⟩ := hG'v _ hy
    -- the two extensions agree at the inner points of the cube, hence on its closure
    have he : EqOn (fun p => G (T.symm p)) G' (openCube c) := fun p hp => by
      have hpB : p ∈ closedSector L.sheets v o := ⟨c, hc, by rw [cubesAt_of_mem_openCube hp]; rfl⟩
      have hpU : p ∈ openCells L.sheets R := by
        refine openCube_subset_openCells ?_ hp
        obtain ⟨a, ha, rfl⟩ := hc
        exact mem_of_sameSector hR ha ho
      rw [hG'g ⟨hpB, hpU⟩]
      simpa using hGg (x := T.symm p) ⟨by rw [sectorBox_eq, ← hT]; simpa using hpB,
        by rw [openRegion_eq hreg.acute, ← hT]; simpa using hpU⟩
    have := he.closure (hG.comp T.symm.continuous) hG's.continuous (mem_closure_openCube hcp)
    simp only [T.symm_apply_apply] at this
    rw [this, hxv]
    exact hne x hx

end FloerLinks.Lattice

end
