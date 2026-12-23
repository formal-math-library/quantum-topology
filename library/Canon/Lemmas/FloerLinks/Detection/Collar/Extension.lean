/-
Lemmas only: a map of a rounding extended over its collar, in the coordinates of the lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Band
import Canon.Lemmas.FloerLinks.Detection.Collar.Sectors

/-!
# The extension over the collar

A smooth complex map that is on the circle over the rounding of a region between finitely many
sheets, with a regular bounded zero set that is transversal to the level of the rounding, is
composed with the retraction of the collar.  The result is defined on the whole region and is
transversal at its zeros to the levels below the rounding; over the closure of each sector it
extends smoothly, transversal to the faces, and near the boundary with the field against the
directions in the kernel of its differential.  Below a level `b`, which may be as high as wished,
the result is invariant along the field; each of its values below the rounding is the radial
retraction of a value in the band above `b` at the end of a curve of the field, which depends
continuously on the point; and it avoids `-1`
if the given map does so on the rounding.

## Main results

* `FloerLinks.Lattice.exists_collarExtension`: the extension.
-/

open Grid.Cubical Finset Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {κ : ℝ} {v : Vertex} {o : Octant}

/-- A linear map that fixes an open half space is the identity. -/
theorem eq_of_forall_pos {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {ℓ : E →ₗ[ℝ] ℝ} {A B : E →ₗ[ℝ] F} {u : E} (hu : 0 < ℓ u) (h : ∀ x, 0 < ℓ x → A x = B x) :
    A = B := by
  refine LinearMap.ext fun x => ?_
  have e := h (x + ((|ℓ x| + 1) / ℓ u) • u) (by
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu.ne']
    linarith [neg_abs_le (ℓ x)])
  rwa [map_add, map_add, map_smul, map_smul, h u hu, add_left_inj] at e

/-- **The extension over the collar.** -/
theorem exists_collarExtension (hac : ∀ u, IsAcuteAt sheets u) (hfin : sheets.Finite)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R))
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {g : ℝ × ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hnorm : ∀ p ∈ openCells sheets R, 15 / 16 ≤ cellValue sheets κ p → ‖g p‖ = 1)
    (hreg : ∀ p ∈ openCells sheets R, 15 / 16 ≤ cellValue sheets κ p → g p = 1 →
      fderiv ℝ (fun q => (g q).im) p ≠ 0)
    (hbd : ∃ ρ γ : ℝ, 0 < γ ∧ ∀ p ∈ openCells sheets R, 15 / 16 ≤ cellValue sheets κ p →
      ρ < ‖p‖ → γ ≤ ‖g p - 1‖)
    (htr : ∀ p ∈ openCells sheets R, cellValue sheets κ p = 15 / 16 → g p = 1 →
      Function.Surjective (fderiv ℝ (fun q => (cellValue sheets κ q, (g q).im)) p))
    {b₀ : ℝ} (hb₀ : b₀ < 15 / 16) :
    ∃ (b : ℝ) (g' : ℝ × ℝ × ℝ → ℂ), b₀ ≤ b ∧ 7 / 8 < b ∧ b < 15 / 16 ∧
      (∀ p ∈ openCells sheets R, cellValue sheets κ p ≤ b →
        fderiv ℝ g' p (collarField sheets p) = 0) ∧
      (∃ (r : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (c : ℝ), ContDiffOn ℝ ∞ r (openCells sheets R) ∧
        (∀ p ∈ openCells sheets R, cellValue sheets κ p ≤ b → cellValue sheets κ (r p) = c) ∧
        ∀ p ∈ openCells sheets R, cellValue sheets κ p ≤ 15 / 16 →
        ∃ (τ : ℝ) (γ : ℝ → ℝ × ℝ × ℝ), 0 ≤ τ ∧ γ 0 = p ∧ γ τ = r p ∧
          (∀ t ∈ Set.Icc 0 τ, γ t ∈ openCells sheets R ∧
            ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t) ∧
          b ≤ cellValue sheets κ (γ τ) ∧ cellValue sheets κ (γ τ) ≤ 15 / 16 ∧
          g' p = unitValue (g (γ τ))) ∧
      ((∀ p ∈ openCells sheets R, 15 / 16 ≤ cellValue sheets κ p → g p ≠ -1) →
        ∀ p ∈ openCells sheets R, g' p ≠ -1) ∧
      ContDiffOn ℝ ∞ g' (openCells sheets R) ∧
      (∀ p ∈ openCells sheets R, 15 / 16 ≤ cellValue sheets κ p → g' p = g p) ∧
      (∀ p ∈ openCells sheets R, ‖g' p‖ = 1) ∧
      (∀ p ∈ openCells sheets R, g' p = 1 → fderiv ℝ (fun q => (g' q).im) p ≠ 0) ∧
      (∃ ρ γ : ℝ, 0 < γ ∧ ∀ p ∈ openCells sheets R, ρ < ‖p‖ → γ ≤ ‖g' p - 1‖) ∧
      (∀ p ∈ openCells sheets R, g' p = 1 → cellValue sheets κ p ≤ 15 / 16 →
        Function.Surjective (fderiv ℝ (fun q => (cellValue sheets κ q, (g' q).im)) p)) ∧
      ∀ v o, octantCube v o ∈ R → ∃ G : ℝ × ℝ × ℝ → ℂ, ContDiff ℝ ∞ G ∧
        Set.EqOn G g' (closedSector sheets v o ∩ openCells sheets R) ∧
        (∀ p ∈ closedSector sheets v o, ‖G p‖ = 1) ∧
        (∀ p ∈ closedSector sheets v o, ∃ x ∈ openCells sheets R, G p = g' x) ∧
        (∀ a q, SameSector sheets v o a → IsExposed sheets v a q →
          ∀ p, octantCube v a ∈ cubesAt p → pointCoord q p = normalCoord q v → G p = 1 →
            ∃ w, pointCoord q w = 0 ∧ fderiv ℝ (fun z => (G z).im) p w ≠ 0) ∧
        ∀ p ∈ closedSector sheets v o, p ∉ openCells sheets R →
          ∀ᶠ z in 𝓝 p, z ∈ closedSector sheets v o →
            fderiv ℝ G z (mixedField sheets (sectorCubes sheets v o) z) = 0 := by
  classical
  set U := openCells sheets R with hU_def
  set f := cellValue sheets κ with hf_def
  have hUo : IsOpen U := isOpen_openCells sheets R
  obtain ⟨b₁, hb₁, hb₁c, hband₁⟩ := exists_band hac hfin hR hκ hκ₁ (c := 15 / 16) (by norm_num)
    (by norm_num) hg (fun p hp he => hnorm p hp he.ge) htr
  obtain ⟨b, hbb₀, hbb₁, hbc⟩ : ∃ b, b₀ ≤ b ∧ b₁ ≤ b ∧ b < 15 / 16 :=
    ⟨max b₀ b₁, le_max_left _ _, le_max_right _ _, max_lt hb₀ hb₁c⟩
  have hband := fun p hp (h : b < f p) => hband₁ p hp (hbb₁.trans_lt h)
  obtain ⟨ψ, r, hψm, -, hψflat, hbψ, -, hrs, hrfix, hr⟩ :=
    exists_regionRetraction hac hfin hR hκ hκ₁ hbc (by norm_num : (15 : ℝ) / 16 < 1)
  have hlo : ∀ p ∈ U, f p < 15 / 16 → b < f (r p) := fun p hp h => by
    rw [show f (r p) = ψ (f p) from (hr p hp h).2.1]
    rcases le_or_gt (f p) b with hle | hlt
    · rwa [hψflat _ hle]
    · exact hbψ.trans_le (hψm hlt.le)
  -- the values of the retraction lie in the rounding or in the band
  have hrU : ∀ p ∈ U, r p ∈ U ∧ g (r p) ≠ 0 := fun p hp => by
    rcases le_or_gt (15 / 16) (f p) with h | h
    · rw [hrfix p hp h]
      exact ⟨hp, fun e => by simpa [e] using hnorm p hp h⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ := hr p hp h
      exact ⟨h₁, (hband _ h₁ (hlo p hp h) (h₂.trans_lt h₃).le).1⟩
  set U' := U ∩ g ⁻¹' {(0 : ℂ)}ᶜ
  set u := fun q => unitValue (g q) with hu_def
  have hus : ContDiffOn ℝ ∞ u U' := contDiffOn_unitValue hg.contDiffOn fun p hp => hp.2
  have hU'o : IsOpen U' := hUo.inter (isOpen_compl_singleton.preimage hg.continuous)
  set g' := fun p => u (r p) with hg'_def
  have hg's : ContDiffOn ℝ ∞ g' U := hus.comp hrs fun p hp => hrU p hp
  have heq : ∀ p ∈ U, 15 / 16 ≤ f p → g' p = g p := fun p hp h => by
    simp only [hg'_def, hu_def, hrfix p hp h]
    exact unitValue_eq_self (hnorm p hp h)
  have hg'n : ∀ p ∈ U, ‖g' p‖ = 1 := fun p hp => norm_unitValue (hrU p hp).2
  have hfd : ∀ p ∈ U, DifferentiableAt ℝ f p := fun p hp =>
    ((contDiffOn_cellValue hac hκ hκ₁).contDiffAt (hUo.mem_nhds hp)).differentiableAt (by simp)
  have hrd : ∀ p ∈ U, DifferentiableAt ℝ r p := fun p hp =>
    (hrs.contDiffAt (hUo.mem_nhds hp)).differentiableAt (by simp)
  have hud : ∀ p ∈ U', DifferentiableAt ℝ (fun q => (u q).im) p := fun p hp =>
    ((Complex.imCLM.contDiff.comp_contDiffOn hus).contDiffAt (hU'o.mem_nhds hp)).differentiableAt
      (by simp)
  have hchain : ∀ p ∈ U, fderiv ℝ (fun q => (g' q).im) p =
      (fderiv ℝ (fun q => (u q).im) (r p)).comp (fderiv ℝ r p) := fun p hp =>
    fderiv_comp p (hud _ (hrU p hp)) (hrd p hp)
  have htrans : ∀ p ∈ U, g' p = 1 → f p ≤ 15 / 16 →
      Function.Surjective (fderiv ℝ (fun q => (f q, (g' q).im)) p) := by
    intro p hp h1 hle
    have hg'd : DifferentiableAt ℝ (fun q => (g' q).im) p := (hud _ (hrU p hp)).comp p (hrd p hp)
    have hpos := fderiv_cellValue_collarField_pos hac hκ hκ₁ hp (show f p < 1 by linarith)
    rw [(hfd p hp).fderiv_prodMk hg'd]
    rcases hle.lt_or_eq with h | h
    · obtain ⟨h₁, h₂, h₃, htan, -⟩ := hr p hp h
      have hs := (hband _ h₁ (hlo p hp h) (h₂.trans_lt h₃).le).2.1 h1
      rw [(hfd _ h₁).fderiv_prodMk (hud _ (hrU p hp))] at hs
      obtain ⟨z, hz⟩ := hs (0, 1)
      obtain ⟨w, hw, hwz⟩ := htan z (congrArg Prod.fst hz)
      have hw1 : fderiv ℝ (fun q => (g' q).im) p w = 1 := by
        rw [hchain p hp, ContinuousLinearMap.comp_apply, hwz]
        exact congrArg Prod.snd hz
      rintro ⟨α, β⟩
      set n := (fderiv ℝ f p (collarField sheets p))⁻¹ • collarField sheets p with hn
      have hn1 : fderiv ℝ f p n = 1 := by
        rw [hn, map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
      replace hw : fderiv ℝ f p w = 0 := hw
      refine ⟨α • n + (β - α * fderiv ℝ (fun q => (g' q).im) p n) • w, Prod.ext ?_ ?_⟩ <;>
        simp [hn1, hw, hw1]
    · -- on the level itself the retraction has the identity as differential
      have hdr : fderiv ℝ r p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
        refine ContinuousLinearMap.coe_injective
          (eq_of_forall_pos (ℓ := (fderiv ℝ f p).toLinearMap) hpos fun x hx => ?_)
        have hl : HasDerivAt (fun t : ℝ => p + t • x) x 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add p
        have h₁ := (hrd p hp).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
        have hf₁ := (hfd p hp).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
        have hup : ∀ᶠ t in 𝓝[>] (0 : ℝ), 15 / 16 ≤ f (p + t • x) := by
          have he := (hasDerivAt_iff_tendsto_slope.1 hf₁).eventually (lt_mem_nhds hx)
          filter_upwards [he.filter_mono (nhdsWithin_mono (0 : ℝ) fun t (ht : 0 < t) =>
              ne_of_gt ht),
            self_mem_nhdsWithin] with t ht ht0
          have ht0' : (0 : ℝ) < t := ht0
          simp only [slope_def_field, Function.comp_apply, zero_smul, add_zero, sub_zero] at ht
          rw [lt_div_iff₀ ht0', zero_mul] at ht
          linarith
        have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • x ∈ U :=
          nhdsWithin_le_nhds (hl.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by simpa using hp)))
        have h₂ : HasDerivWithinAt (fun t : ℝ => r (p + t • x)) x (Set.Ioi 0) 0 :=
          hl.hasDerivWithinAt.congr_of_eventuallyEq
            ((hup.and hin).mono fun t ht => hrfix _ ht.2 ht.1)
            (by simpa using hrfix p hp h.ge)
        exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h₁.hasDerivWithinAt h₂
      have hg1 : g p = 1 := (heq p hp h.ge).symm.trans h1
      have hs := htr p hp h hg1
      have hgd : DifferentiableAt ℝ (fun q => (g q).im) p :=
        (Complex.imCLM.contDiff.comp hg).differentiable (by simp) p
      rw [(hfd p hp).fderiv_prodMk hgd] at hs
      rw [hchain p hp, hdr, hrfix p hp h.ge, ContinuousLinearMap.comp_id, hu_def,
        fderiv_im_unitValue hg.contDiffAt hg1]
      exact hs
  have hreg' : ∀ p ∈ U, g' p = 1 → fderiv ℝ (fun q => (g' q).im) p ≠ 0 := fun p hp h1 => by
    rcases le_or_gt (f p) (15 / 16) with h | h
    · intro h0
      obtain ⟨z, hz⟩ := htrans p hp h1 h (0, 1)
      have hd : DifferentiableAt ℝ (fun q => (g' q).im) p := (hud _ (hrU p hp)).comp p (hrd p hp)
      rw [(hfd p hp).fderiv_prodMk hd, h0] at hz
      simpa using congrArg Prod.snd hz
    · have hev : (fun q => (g' q).im) =ᶠ[𝓝 p] fun q => (g q).im := by
        filter_upwards [hUo.mem_nhds hp,
            ((contDiffOn_cellValue hac hκ hκ₁).continuousOn.continuousAt
          (hUo.mem_nhds hp)).eventually (lt_mem_nhds h)] with q hq hq'
        rw [heq q hq hq'.le]
      rw [hev.fderiv_eq]
      exact hreg p hp h.le ((heq p hp h.le).symm.trans h1)
  have hinv : ∀ x ∈ U, f x ≤ b → fderiv ℝ g' x (collarField sheets x) = 0 := fun x hx hxb => by
    obtain ⟨-, -, -, -, hkill, -⟩ := hr x hx (hxb.trans_lt hbc)
    rw [show g' = u ∘ r from rfl, fderiv_comp x ((hus.contDiffAt
      (hU'o.mem_nhds (hrU x hx))).differentiableAt (by simp)) (hrd x hx),
      ContinuousLinearMap.comp_apply, hkill hxb, map_zero]
  refine ⟨b, g', hbb₀, by linarith, hbc, hinv, ⟨r, ψ b, hrs,
      fun p hp hle => (hr p hp (hle.trans_lt hbc)).2.1.trans (hψflat _ hle), fun p hp hle => ?_⟩,
    fun hne p hp => ?_, hg's, heq,
    hg'n, hreg', ?_, htrans, fun v o ho => ?_⟩
  · rcases hle.lt_or_eq with h | h
    · obtain ⟨h₁, h₂, h₃, -, -, -, τ, γ, hτ, hγ0, hγτ, hγ⟩ := hr p hp h
      refine ⟨τ, γ, hτ, hγ0, hγτ, hγ, ?_, ?_, by rw [hγτ]⟩
      · rw [hγτ]; exact (hlo p hp h).le
      · rw [hγτ]; exact (h₂.trans_lt h₃).le
    · refine ⟨0, fun _ => p, le_rfl, rfl, (hrfix p hp h.ge).symm, fun t _ => ⟨hp, 0, le_rfl, ?_⟩,
        hbc.le.trans_eq h.symm,
        h.le, by simp only [hg'_def, hu_def, hrfix p hp h.ge]⟩
      simpa using hasDerivAt_const t p
  · rcases le_or_gt (15 / 16) (f p) with h | h
    · rw [heq p hp h]; exact hne p hp h
    · obtain ⟨h₁, h₂, h₃, -⟩ := hr p hp h
      exact (hband _ h₁ (hlo p hp h) (h₂.trans_lt h₃).le).2.2 fun q hq he => hne q hq he.ge
  · obtain ⟨ρ₀, -, hρ₀⟩ := exists_radius hfin
    obtain ⟨ρ, γ, hγ, hρ⟩ := hbd
    refine ⟨max ρ₀ ρ, γ, hγ, fun p hp hn => ?_⟩
    have hf1 : f p = 1 := (far_from_sheets (κ := κ) (hρ₀ p ((le_max_left _ _).trans_lt hn))).2
    have h : 15 / 16 ≤ f p := by rw [hf1]; norm_num
    rw [heq p hp h]
    exact hρ p hp h ((le_max_right _ _).trans_lt hn)
  set S := sectorCubes sheets v o with hS_def
  set B := closedSector sheets v o
  have hS : S.Pairwise (InSector sheets) := pairwise_sectorCubes hac
  have hSR : S ⊆ R := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_of_sameSector hR ha ho
  -- the local extensions at the points of the boundary
  have hpush : ∀ p, p ∉ U → ∀ c ∈ S, c ∈ cubesAt p → ∃ O, IsOpen O ∧ p ∈ O ∧
      ∃ h : ℝ × ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ h O ∧ Set.EqOn h g' (O ∩ (B ∩ U)) ∧
        (∀ z ∈ O, ‖h z‖ = 1) ∧ (∀ z ∈ O, ∃ x ∈ U, h z = g' x) ∧
        (∀ z ∈ O, z ∈ B → fderiv ℝ h z (mixedField sheets S z) = 0) ∧
        ∀ z ∈ O, h z = 1 → fderiv ℝ (fun q => (h q).im) z ≠ 0 := by
    intro p hpU c hcS hcp
    obtain ⟨o', hocube⟩ := exists_octant_of_isNear (isNear_nearestVertex p) hcp
    subst hocube
    obtain ⟨O, hO, P, hP, hPU, hPd, hPS⟩ := exists_boundaryPush hac hR hκ hκ₁
      (b := b) (by linarith) (isNear_nearestVertex p) hcp (hSR hcS) hpU
    set O' := interior (O ∩ {z | cubesAt z ⊆ cubesAt p}) with hO'_def
    have hO' : ∀ z ∈ O', z ∈ O ∧ cubesAt z ⊆ cubesAt p := fun z hz =>
      interior_subset (s := O ∩ {z | cubesAt z ⊆ cubesAt p}) hz
    have hin : ∀ z ∈ O', z ∈ B → ∃ a, SameSector sheets (nearestVertex p) o' a ∧
        octantCube (nearestVertex p) a ∈ S ∧ octantCube (nearestVertex p) a ∈ cubesAt z := by
      rintro z hz ⟨c', hc', hcz⟩
      obtain ⟨a, rfl⟩ := exists_octant_of_isNear (isNear_nearestVertex p) ((hO' z hz).2 hcz)
      obtain ⟨a₀, ha₀, e₀⟩ := hcS
      obtain ⟨a₁, ha₁, e₁⟩ := hc'
      exact ⟨a, sameSector_of_octantCube_eq (hac v) (SameSector.symm ha₀ |>.trans ha₁) e₀ e₁,
        ⟨a₁, ha₁, e₁⟩, hcz⟩
    have hinv : ∀ x ∈ U, f x < b → fderiv ℝ g' x (collarField sheets x) = 0 :=
      fun x hx hxb => hinv x hx hxb.le
    refine ⟨O', isOpen_interior, mem_interior_iff_mem_nhds.2
      (Filter.inter_mem hO (eventually_cubesAt_subset p)), fun z => g' (P z),
      hg's.comp hP.contDiffOn fun z hz => (hPU z (hO' z hz).1).1, ?_,
      fun z hz => hg'n _ (hPU z (hO' z hz).1).1,
      fun z hz => ⟨_, (hPU z (hO' z hz).1).1, rfl⟩, fun z hz hzB => ?_, fun z hz h1 => ?_⟩
    · rintro z ⟨hz, hzB, hzU⟩
      obtain ⟨a, ha, -, haz⟩ := hin z hz hzB
      exact ((hPS z (hO' z hz).1 a ha haz).2 g' (hg's.differentiableOn (by simp)) hinv).2 hzU
    · obtain ⟨a, ha, haS, haz⟩ := hin z hz hzB
      have h := ((hPS z (hO' z hz).1 a ha haz).2 g' (hg's.differentiableOn (by simp)) hinv).1
      rwa [mixedField_congr hac (pairwise_sectorCubes hac) hS (c := octantCube (nearestVertex p) a)
        ⟨a, ha, rfl⟩ haS haz] at h
    · have hPz := (hPU z (hO' z hz).1).1
      intro h0
      refine hreg' _ hPz h1 (ContinuousLinearMap.ext fun w => ?_)
      obtain ⟨w', rfl⟩ := (hPd z).2 w
      have hc := fderiv_comp z (g := fun q => (g' q).im) (f := P)
        ((hud _ (hrU _ hPz)).comp _ (hrd _ hPz)) (hP.differentiable (by simp) z)
      rw [show ((fun q => (g' q).im) ∘ P) = fun q => ((fun z => g' (P z)) q).im from rfl, h0] at hc
      exact (congrArg (fun T => T w') hc).symm
  obtain ⟨G, hGs, hGg, hGloc⟩ := exists_sectorExtension (g := g') hSR fun p hp => by
    by_cases hpU : p ∈ U
    · exact ⟨U, hUo.mem_nhds hpU, g', hg's, fun z _ => rfl⟩
    · obtain ⟨c, hcS, hcp⟩ := hp
      obtain ⟨O, hO, hpO, h, hh, heq', -⟩ := hpush p hpU c hcS hcp
      exact ⟨O, hO.mem_nhds hpO, h, hh, heq'⟩
  refine ⟨G, hGs, hGg, fun p hp => ?_, fun p hp => ?_, fun a q ha hex p hap hpq h1 => ?_,
    fun p hp hpU => ?_⟩
  · by_cases hpU : p ∈ U
    · rw [hGg ⟨hp, hpU⟩]; exact hg'n p hpU
    · obtain ⟨c, hcS, hcp⟩ := hp
      obtain ⟨O, hO, hpO, h, hh, heq', hn, -⟩ := hpush p hpU c hcS hcp
      rw [(hGloc O h hO hh heq' p ⟨hpO, c, hcS, hcp⟩).1]
      exact hn p hpO
  · by_cases hpU : p ∈ U
    · exact ⟨p, hpU, hGg ⟨hp, hpU⟩⟩
    · obtain ⟨c, hcS, hcp⟩ := hp
      obtain ⟨O, hO, hpO, h, hh, heq', -, hval, -⟩ := hpush p hpU c hcS hcp
      rw [(hGloc O h hO hh heq' p ⟨hpO, c, hcS, hcp⟩).1]
      exact hval p hpO
  · -- a point of an exposed face is not between the sheets
    have hflip : octantCube v (a.flip q) ∈ cubesAt p := fun r => by
      have h := hap r
      rw [normalCoord_octantCube] at h ⊢
      rcases eq_or_ne r q with rfl | hr'
      · rw [hpq, Octant.side_flip_self]
        cases a.side r <;> simp
      · rwa [Octant.side_flip_of_ne _ hr']
    have hpU : p ∉ U := fun hp => by
      have := sameSector_of_pairwise hac hp.2 hap hflip
      exact (hac v).sameSector_flip_iff.1 this hex
    have hcS : octantCube v a ∈ S := ⟨a, ha, rfl⟩
    obtain ⟨O, hO, hpO, h, hh, heq', -, -, hker, hne⟩ := hpush p hpU _ hcS hap
    have hpB : p ∈ B := ⟨_, hcS, hap⟩
    obtain ⟨hv1, hv2⟩ := hGloc O h hO hh heq' p ⟨hpO, hpB⟩
    set W := mixedField sheets S p
    have hWq : pointCoord q W ≠ 0 := by
      set v' := nearestVertex p
      obtain ⟨a', ha'⟩ := exists_octant_of_isNear (isNear_nearestVertex p) hap
      have hq' : normalCoord q v' = normalCoord q v := by
        have h := abs_sub_nearestVertex p q
        rw [hpq, ← Int.cast_sub, ← Int.cast_abs] at h
        have : |normalCoord q v - normalCoord q v'| < 1 := by
          have : ((|normalCoord q v - normalCoord q v'| : ℤ) : ℝ) < 1 := by linarith
          exact_mod_cast this
        rw [abs_lt] at this
        omega
      have hside : a'.side q = a.side q := by
        have e := congrArg (normalCoord q) ha'
        rw [normalCoord_octantCube, normalCoord_octantCube, hq'] at e
        cases h₁ : a.side q <;> cases h₂ : a'.side q <;> simp [h₁, h₂] at e <;>
          first | rfl | omega
      have hflip' : octantCube v' (a'.flip q) = octantCube v (a.flip q) :=
        ext_normalCoord fun r => by
          have e := congrArg (normalCoord r) ha'
          rw [normalCoord_octantCube, normalCoord_octantCube] at e ⊢
          rcases eq_or_ne r q with rfl | hr'
          · rw [Octant.side_flip_self, Octant.side_flip_self, hq', hside]
          · rwa [Octant.side_flip_of_ne _ hr', Octant.side_flip_of_ne _ hr']
      have hex' : IsExposed sheets v' a' q := by
        rwa [IsExposed, octantFace_eq_of_cubes ha' hflip']
      obtain ⟨d, hd⟩ := (hac v').exists_direction a'
      have hW : pointCoord q W = -d q :=
        pointCoord_mixedField hac hS (isNear_nearestVertex p) (ha' ▸ hcS) (ha' ▸ hap) hd .refl
          hex' (by rw [hpq, hq', sub_self, abs_zero]; norm_num) fun r hr' => by
            have h := (ha' ▸ hap : octantCube v' a' ∈ cubesAt p) r
            rw [normalCoord_octantCube] at h
            cases hs : a'.side r <;> simp only [hs, if_true, Bool.false_eq_true, if_false,
              Int.cast_sub, Int.cast_one, sub_zero, sub_add_cancel] at h
            · refine iff_of_false (by simp) fun hle => ?_
              rcases le_abs.1 hr' with h' | h' <;> linarith [h.2]
            · exact iff_of_true (by trivial) h.1
      rw [hW, hd.2 a' q .refl hex']
      cases a'.side q <;> simp
    have hGi : ∀ z, fderiv ℝ (fun q => (G q).im) p z = (fderiv ℝ G p z).im := fun z => by
      have e := fderiv_comp p (g := fun w : ℂ => w.im) (f := G) Complex.imCLM.differentiableAt
        (hGs.differentiable (by simp) p)
      rw [show (fun q => (G q).im) = (fun w : ℂ => w.im) ∘ G from rfl, e,
        show fderiv ℝ (fun w : ℂ => w.im) (G p) = Complex.imCLM from Complex.imCLM.fderiv]
      rfl
    have hhd : DifferentiableAt ℝ h p :=
      (hh.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 (hne p hpO (hv1 ▸ h1))
    refine ⟨z - (pointCoord q z / pointCoord q W) • W, ?_, ?_⟩
    · have e : ∀ (x y : ℝ × ℝ × ℝ) (t : ℝ),
          pointCoord q (x - t • y) = pointCoord q x - t * pointCoord q y := fun x y t => by
        cases q <;> rfl
      rw [e, div_mul_cancel₀ _ hWq, sub_self]
    · have hkz : fderiv ℝ G p W = 0 := by rw [hv2]; exact hker p hpO hpB
      rw [hGi, map_sub, map_smul, hkz, smul_zero, sub_zero, hv2]
      intro h0
      refine hz ?_
      have e := fderiv_comp p (g := fun w : ℂ => w.im) (f := h) Complex.imCLM.differentiableAt hhd
      rw [show (fun q => (h q).im) = (fun w : ℂ => w.im) ∘ h from rfl, e,
        show fderiv ℝ (fun w : ℂ => w.im) (h p) = Complex.imCLM from Complex.imCLM.fderiv]
      exact h0
  · obtain ⟨c, hcS, hcp⟩ := hp
    obtain ⟨O, hO, hpO, h, hh, heq', -, -, hker, -⟩ := hpush p hpU c hcS hcp
    filter_upwards [hO.mem_nhds hpO] with z hz hzB
    rw [(hGloc O h hO hh heq' z ⟨hz, hzB⟩).2]
    exact hker z hz hzB

end FloerLinks.Lattice
