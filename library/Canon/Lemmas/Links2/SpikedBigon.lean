/-
The disks between the unit circle and the real axis with a spike, in the first symmetric product of
the plane.
-/
import Canon.Lemmas.FloerTheory.StripExamples.SymBigonTransverse
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.StripObstruction

/-!
# The bigon below a spike

The real axis with a segment of the imaginary axis through the origin and the unit circle without
`-i` meet in `-1` and `1`.  In the first symmetric product of the plane, with its complex
structure, the holomorphic disks from a point to itself are constant, and the classes from a point
to the other one cover the point `3i/4`.  The bigon of the real axis and the circle is one of the
disks; it has no frame along its boundary, as the first set has two branches at the origin.

For the real axis met by itself all holomorphic disks are constant, and at them the linearised
equation is not onto.

## Main results

* `Published2.SpikedBigon.eq_of_spiked`, `Published2.SpikedBigon.eq_of_axis`: the constant disks.
* `Published2.SpikedBigon.eq_of_isWFree`: the classes that avoid `3i/4`.
* `Published2.SpikedBigon.exists_not_isOver`: the bigon without a frame.
* `Published2.SpikedBigon.not_isTransverseStripFamily_axis`: the equation that is not onto.
-/

open Set Metric HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis FloerAnalysis.Orientation
  FloerTheory.StripExamples
open scoped Manifold ContDiff

noncomputable section

namespace Published2.SpikedBigon

/-- Around `3i/4` a disk between the two sets turns as often as for the real axis. -/
theorem hasWinding_sub {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ spikedAxis 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → f z ∈ arc 0) {n : ℤ}
    (hn : f Complex.I - f (-Complex.I) = 2 * n) :
    ModelDisk.HasWinding (fun z => f z - 3 / 4 * Complex.I) n := by
  set ρ : ℂ → ℂ := fun v => ⟨v.re, v.im * max 0 (2 * ‖v‖ - 1)⟩ with hρ
  have hρc : Continuous ρ := by
    have : ρ = fun v => (v.re : ℂ) + (v.im * max 0 (2 * ‖v‖ - 1) : ℝ) * Complex.I := by
      funext v
      exact (Complex.mk_eq_add_mul_I _ _)
    rw [this]
    fun_prop
  have hone : ∀ v ∈ arc 0, ρ v = v := fun v hv => by
    refine Complex.ext rfl ?_
    simp only [hρ, hv.1]
    norm_num
  have hspike : ∀ v ∈ spikedAxis 0, (ρ v).im = 0 := fun v hv => by
    rcases hv with h | ⟨h, h'⟩
    · simp [hρ, h]
    · have : ‖v‖ ≤ 1 / 2 := by
        refine (Complex.norm_le_abs_re_add_abs_im v).trans ?_
        rw [h, abs_zero, zero_add]
        exact h'
      simp only [hρ]
      rw [max_eq_left (by linarith), mul_zero]
  have hI : ‖Complex.I‖ = 1 := by simp
  have hI' : ‖-Complex.I‖ = 1 := by simp
  have hgc : ContinuousOn (fun z => ρ (f z)) (sphere 0 1) := hρc.comp_continuousOn hc
  have hg := ModelDisk.hasWinding_sub_of_im_pos (f := fun z => ρ (f z)) hgc
    (fun z hz hre => hspike _ (hα z hz hre))
    (fun z hz hre => by
      simp only [hone _ (hβ z hz hre)]
      exact hβ z hz hre) (w₀ := 3 / 4 * Complex.I) (by norm_num) (by norm_num) (n := n)
    (by simp only [hone _ (hβ _ hI (by simp)), hone _ (hβ _ hI' (by simp)), hn])
  refine MultiplicityUnique.hasWinding_of_re_div_pos hg (hgc.sub continuousOn_const)
    (hc.sub continuousOn_const) fun z hz => ?_
  have hsame : ρ (f z) = f z →
      0 < ((f z - 3 / 4 * Complex.I) / (ρ (f z) - 3 / 4 * Complex.I)).re := by
    intro h
    have hne := hg.ne_zero hz
    simp only [h] at hne ⊢
    rw [div_self hne]
    exact one_pos
  rcases le_total 0 z.re with h | h
  · rcases hα z hz h with h1 | ⟨h1, h2⟩
    · exact hsame (Complex.ext rfl (by simp [hρ, h1]))
    · have h0 : ρ (f z) = 0 := Complex.ext h1 (hspike _ (Or.inr ⟨h1, h2⟩))
      have hf : f z = ((f z).im : ℂ) * Complex.I := Complex.ext (by simp [h1]) (by simp)
      have : (f z - 3 / 4 * Complex.I) / (ρ (f z) - 3 / 4 * Complex.I) =
          ((1 - 4 / 3 * (f z).im : ℝ) : ℂ) := by
        rw [h0, hf]
        field_simp
        simp
        ring
      rw [this, Complex.ofReal_re]
      linarith [abs_le.1 h2]
  · exact hsame (hone _ (hβ z hz h))

variable {A B : Fin 1 → Set ℂ} {x y : SymmetricProductSpace ℂ 1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}

/-- A map into the first symmetric product of the plane, as a map into the plane. -/
def planar (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)) : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => symPlane.symm (u z) 0,
    (continuous_apply 0).comp (symPlane.symm.continuous.comp u.continuous)⟩

/-- The points of a torus in the first symmetric product are those of the curve. -/
theorem symm_mem (h : x ∈ torus A) : symPlane.symm x 0 ∈ A 0 :=
  FirstPower.mem_torus_model_iff.1
    (MaslovTransport.mapsTo_symm_torus symPlane.toHomeomorph (fun _ => rfl) A h)

/-- A point of the first symmetric product is determined by its value in the plane. -/
theorem eq_of_symm_eq (h : symPlane.symm x 0 = symPlane.symm y 0) : x = y :=
  symPlane.symm.injective (funext fun k => Subsingleton.elim k 0 ▸ h)

/-- The values of the disk in the plane. -/
theorem diskExtension_planar {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (planar u) z = symPlane.symm (u ⟨z, hz⟩) 0 :=
  diskExtension_of_mem _ hz

/-- The boundary of a Whitney disk, in the plane. -/
theorem boundary_planar (h : IsWhitneyDisk (torus A) (torus B) x y u) :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → diskExtension (planar u) z ∈ A 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → diskExtension (planar u) z ∈ B 0) ∧
      diskExtension (planar u) (-Complex.I) = symPlane.symm x 0 ∧
      diskExtension (planar u) Complex.I = symPlane.symm y 0 := by
  have hm : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  refine ⟨fun z hz hre => ?_, fun z hz hre => ?_, ?_, ?_⟩
  · rw [diskExtension_planar (hm z hz)]
    exact symm_mem (h.2.2.1 ⟨z, hm z hz⟩ hz hre)
  · rw [diskExtension_planar (hm z hz)]
    exact symm_mem (h.2.2.2 ⟨z, hm z hz⟩ hz hre)
  · rw [diskExtension_planar (hm _ (by simp)), h.1 _ rfl]
  · rw [diskExtension_planar (hm _ (by simp)), h.2.1 _ rfl]

/-- A disk that is holomorphic for the complex structure is holomorphic in the plane. -/
theorem differentiableOn_planar (h : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (symFamily 0) u) :
    DifferentiableOn ℂ (diskExtension (planar u)) (ball 0 1) := by
  set v : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ) :=
    (symPlane.toHomeomorph.symm : C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp u
  have hv : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure v :=
    ModuliTransport.isHolomorphicDisk_comp (ModuliTransport.intertwines_smul_I symPlane).symm h
  rw [← planeDisk_eval v] at hv
  exact (isHolomorphicDisk_planeDisk_iff _).1 hv

/-- **A holomorphic disk from a point to itself is constant**, for the real axis with a spike. -/
theorem eq_of_spiked (h : IsWhitneyDisk (torus spikedAxis) (torus arc) x x u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (symFamily 0) u) (z z' : closedBall (0 : ℂ) 1) :
    u z = u z' := by
  obtain ⟨h1, h2, h3, h4⟩ := boundary_planar h
  have key := eq_of_corner (A := spikedAxis 0) (fun w hw => hw.imp id And.left)
    (continuousOn_diskExtension (planar u)) (differentiableOn_planar hh) h1 h2 (h4.trans h3.symm)
  refine eq_of_symm_eq ?_
  rw [← diskExtension_planar z.2, ← diskExtension_planar z'.2, key z z.2, key z' z'.2]

/-- **A holomorphic disk with boundary on the real axis is constant.** -/
theorem eq_of_axis (h : IsWhitneyDisk (torus axis) (torus axis) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (symFamily 0) u) (z z' : closedBall (0 : ℂ) 1) :
    u z = u z' := by
  obtain ⟨h1, h2, -, -⟩ := boundary_planar h
  have key := eqOn_const_of_im_eq_zero_of_norm_eq_one (continuousOn_diskExtension (planar u))
    (differentiableOn_planar hh) fun z hz => (le_total 0 z.re).elim (h1 z hz) (h2 z hz)
  refine eq_of_symm_eq ?_
  rw [← diskExtension_planar z.2, ← diskExtension_planar z'.2, key z z.2, key z' z'.2]

/-- **A class that avoids `3i/4` joins a point to itself**, for the real axis with a spike. -/
theorem eq_of_isWFree (hx : x ∈ torus spikedAxis ∩ torus arc)
    (hy : y ∈ torus spikedAxis ∩ torus arc)
    {φ : WhitneyClass (torus spikedAxis) (torus arc) x y}
    (h : IsWFree spikedAxis arc (fun _ : Fin 1 => 3 / 4 * Complex.I) φ) : x = y := by
  obtain ⟨u, hu, -, hm⟩ := (h 0 0).2 rfl
  have hcorner : ∀ p : SymmetricProductSpace ℂ 1, p ∈ torus spikedAxis ∩ torus arc →
      symPlane.symm p 0 = 1 ∨ symPlane.symm p 0 = -1 := fun p hp => by
    have hn := (symm_mem hp.2).1
    refine ModelDisk.eq_one_or_eq_neg_one_of_im_eq_zero ?_ hn
    refine (symm_mem hp.1).resolve_right fun ⟨h0, h1⟩ => ?_
    have := Complex.norm_le_abs_re_add_abs_im (symPlane.symm p 0)
    rw [hn, h0, abs_zero, zero_add] at this
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := boundary_planar hu
  have hw := hasWinding_of_hasMultiplicity_eval ((ComplexTransport.hasMultiplicity_comp_iff
    (f := (symPlane.toHomeomorph.symm : C(_, _))) (q := SymmetricProductSpace.mk)
    (q' := fun p : Fin 1 → ℂ => p) symPlane.toHomeomorph.symm.injective
    (fun p => symPlane.toHomeomorph.symm_apply_apply p) _ u 0).2 hm)
  have hturn := fun n hn => hw.unique (hasWinding_sub (n := n)
    ((continuousOn_diskExtension (planar u)).mono sphere_subset_closedBall) h1 h2 hn)
  rw [h3, h4] at hturn
  refine eq_of_symm_eq ?_
  rcases hcorner x hx with hx | hx <;> rcases hcorner y hy with hy | hy <;> rw [hx, hy] at hturn ⊢
  · exact absurd (hturn (-1) (by norm_num)) (by norm_num)
  · exact absurd (hturn 1 (by norm_num)) (by norm_num)

/-- The first symmetric product of the plane, mapped to the plane and conjugated. -/
def conjChart :
    SymmetricProductSpace ℂ 1 ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ (Fin 1 → ℂ) :=
  (ModuliTransport.realDiffeomorph symPlane).symm.trans conjPlane

/-- Conjugated once more it is the inverse of the quotient map. -/
theorem conjPlane_conjChart (p : SymmetricProductSpace ℂ 1) :
    conjPlane (conjChart p) = symPlane.symm p :=
  funext fun _ => Complex.conj_conj _

/-- **The bigon has no frame** when the real axis has a spike. -/
theorem exists_not_isOver :
    ∃ x ∈ torus spikedAxis ∩ torus arc, ∃ y ∈ torus spikedAxis ∩ torus arc,
      ∃ φ : WhitneyClass (torus spikedAxis) (torus arc) x y,
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (symFamily 0) (torus spikedAxis) (torus arc) x y φ,
          (∃ z z', u z ≠ u z') ∧ ∀ r : StripRep 1 (SymmetricProductSpace ℂ 1), r.IsOver φ →
            ¬ ∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p) := by
  obtain ⟨hW, hno⟩ := exists_bigon_spiked_not_isOver
  set e := symPlane.toHomeomorph
  set w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1) :=
    (e : C(Fin 1 → ℂ, SymmetricProductSpace ℂ 1)).comp (planeDisk bigonDisk)
  have hww : IsWhitneyDisk (torus spikedAxis) (torus arc) (e (single (-1))) (e (single 1)) w :=
    MaslovTransport.isWhitneyDisk_comp _ (MaslovTransport.mapsTo_torus e (fun _ => rfl) spikedAxis)
      (MaslovTransport.mapsTo_torus e (fun _ => rfl) arc) rfl rfl hW
  have hhol := ModuliTransport.isHolomorphicDisk_comp (ModuliTransport.intertwines_smul_I symPlane)
    isHolomorphicDisk_planeDisk_bigonDisk
  have hI : ‖-Complex.I‖ = 1 := by simp
  have hI' : ‖Complex.I‖ = 1 := by simp
  set i : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  set i' : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  refine ⟨_, ⟨hww.1 i' rfl ▸ hww.2.2.1 i' hI (by simp [i']), hww.1 i' rfl ▸
    hww.2.2.2 i' hI (by simp [i'])⟩, _, ⟨hww.2.1 i rfl ▸ hww.2.2.1 i hI' (by simp [i]),
    hww.2.1 i rfl ▸ hww.2.2.2 i hI' (by simp [i])⟩, Quot.mk _ ⟨w, hww⟩, w,
    ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hww, rfl, hhol⟩, ⟨i', i, fun h => ?_⟩,
    fun r hr hmap => ?_⟩
  · rw [hww.1 _ rfl, hww.2.1 _ rfl] at h
    have := congrFun (e.injective h) 0
    norm_num at this
  · have himage : ∀ A : Fin 1 → Set ℂ,
        conjPlane.toHomeomorph '' (conjChart.toHomeomorph '' torus A) =
          torus.model (fun p : Fin 1 → ℂ => p) A := fun A => by
      rw [← image_comp]
      refine (image_congr fun p _ => conjPlane_conjChart p).trans ?_
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact MaslovTransport.mapsTo_symm_torus e (fun _ => rfl) A hq
      · exact fun hp => ⟨symPlane p, MaslovTransport.mapsTo_torus e (fun _ => rfl) A hp,
          symPlane.symm_apply_apply p⟩
    have h := Conjugation.isOver_conjRep (Φ := conjPlane) (himage spikedAxis) (himage arc)
      (Conjugation.isOver_conjRep (Φ := conjChart) rfl rfl hr)
    have hends : ∀ c : ℂ,
        conjPlane.toHomeomorph (conjChart.toHomeomorph (e (single c))) = single c :=
      fun c => (conjPlane_conjChart _).trans (symPlane.symm_apply_apply _)
    have hmap' : ∀ p ∈ HeegaardFloer.strip, (Conjugation.conjRep conjPlane
        (Conjugation.conjRep conjChart r)).map p =
          diskExtension (planeDisk bigonDisk) (stripPoint p) := fun p hp => by
      have hrr : Conjugation.reflectStrip (Conjugation.reflectStrip p) = p := by
        simp [Conjugation.reflectStrip]
      refine (conjPlane_conjChart (r.map (Conjugation.reflectStrip
        (Conjugation.reflectStrip p)))).trans ?_
      rw [hrr, hmap p hp, MaslovTransport.diskExtension_comp]
      exact symPlane.symm_apply_apply _
    exact hno _ ⟨⟨_, hW, rfl, hmap'⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      hends (-1) ▸ h.2.2.2.2.2.1, hends 1 ▸ h.2.2.2.2.2.2⟩ hmap'

/-- **At the constant disks on the real axis the linearised equation is not onto.** -/
theorem not_isTransverseStripFamily_axis :
    ¬ IsTransverseStripFamily symFamily (torus axis) (torus axis) := by
  intro ht
  set K : ℝ → ℝ → ∀ x : Fin 1 → ℂ,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
    fun s _ => standardStructure s
  have hK : IsAlmostComplexFamily 𝓘(ℝ, Fin 1 → ℂ) K :=
    ⟨fun s hs _ => isAlmostComplexPath_standardStructure.1 s hs,
      isAlmostComplexPath_standardStructure.2.comp
        (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
          (f := fun c : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => (c.1.1, c.2)))
        fun c hc => ⟨hc.1.1, mem_univ _⟩⟩
  have h : Conjugation.IntertwinesConjugateFamily conjChart symFamily K := fun t s hs p v => by
    have hchain : ∀ w : Fin 1 → ℂ, mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) conjChart p w =
        fun k => (starRingEnd ℂ) (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
          (ModuliTransport.realDiffeomorph symPlane).symm p w k) := fun w => by
      show mfderiv _ _ (conjPlane ∘ (ModuliTransport.realDiffeomorph symPlane).symm) p w = _
      rw [mfderiv_comp p (conjPlane.contMDiff.mdifferentiable (by simp) _)
        ((ModuliTransport.realDiffeomorph symPlane).symm.contMDiff.mdifferentiable (by simp) _),
        mfderiv_eq_fderiv]
      exact DFunLike.congr_fun
        (ContinuousLinearEquiv.piCongrRight fun _ : Fin 1 => Complex.conjCLE).fderiv _
    refine (hchain _).trans (Eq.trans ?_
      (congrArg (fun w : Fin 1 → ℂ => -(Complex.I • w)) (hchain v)).symm)
    rw [(ModuliTransport.intertwines_smul_I symPlane).symm s p v]
    funext k
    show (starRingEnd ℂ) (Complex.I * _) = -(Complex.I * _)
    rw [map_mul, Complex.conj_I, neg_mul]
    rfl
  have himage : conjChart.toHomeomorph '' torus axis = realAxisTorus := by
    have hconj : ∀ p ∈ realAxisTorus, conjPlane p = p := fun p hp => funext fun k =>
      Complex.conj_eq_iff_im.2 (Subsingleton.elim k 0 ▸ FirstPower.mem_torus_model_iff.1 hp)
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' := MaslovTransport.mapsTo_symm_torus symPlane.toHomeomorph (fun _ => rfl) axis hq
      exact (hconj _ hq').symm ▸ hq'
    · exact fun hp => ⟨symPlane p, MaslovTransport.mapsTo_torus symPlane.toHomeomorph (fun _ => rfl)
        axis hp, (congrArg conjPlane (symPlane.symm_apply_apply p)).trans (hconj p hp)⟩
  obtain ⟨-, h1, h2, h3⟩ := StripObstruction.const_mem_moduliSpace
  have h0 : (0 : Fin 1 → ℂ) ∈ realAxisTorus := h1.1 ⟨-Complex.I, by simp⟩ rfl ▸
    h1.2.2.1 ⟨-Complex.I, by simp⟩ (by simp) (by simp)
  obtain ⟨r, hr, hmap, hlin, hs⟩ := Conjugation.isTransverseStripFamily_of_intertwines h
    isAlmostComplexFamily_symFamily hK himage himage ht 0 ⟨h0, h0⟩ 0 ⟨h0, h0⟩ _ _ ⟨hK, h1, h2, h3⟩
  exact StripObstruction.not_surjOn_operator r hr
    (fun p hp => (hmap p hp).trans (by simp [diskExtension])) hlin hs

end Published2.SpikedBigon
