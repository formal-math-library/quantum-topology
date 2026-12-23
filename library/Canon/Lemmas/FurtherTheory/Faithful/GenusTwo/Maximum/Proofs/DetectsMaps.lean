/-
The quantum representations of genus two, rank two and degree zero detect the maps of the moduli
space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Clauses
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Identity
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.IrreducibleClass
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Comparison
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Cutoff
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.SlowMaxima
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Peaks
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Tip
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Proofs.Conclusion
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.RapidConcentration

/-!
# Flat sections over genus two detect the maps of the moduli space

Let automorphisms of the extended surface group fix the flat sections of infinitely many levels and
act on the moduli space by one map `β`.  If `β` moved an irreducible class at which holomorphic
sections have peaks, sections of high level that concentrate near this class would extend to flat
sections which concentrate near its preimage at the translate of the marking; but their largest
values with and without a weight that separates the two classes keep almost the same proportion.

## Main result

* `FurtherTheory.Faithful.HasSlowMaxima.detectsMaps`
-/

open Bundle Filter FlatConnection Manifold Set QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- **Flat sections detect the maps of the moduli space of genus two**, if their largest values with
two weights move slowly. -/
theorem HasSlowMaxima.detectsMaps {Q : QuantumModuli 2 2 0} {N : ℕ} {C : TeichmullerCoordinates 2 N}
    (hS : HasSlowMaxima Q C) (hQ : HasFlatVerlindeBundles Q)
    (hP : ∀ h hh, Nonempty (ProjectiveFrame Q h hh 4))
    (hχ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ))) :
    DetectsMaps Q := by
  intro u hu K hK α Ψ hΨT hKα k₁ hk₁
  -- sections with peaks
  have := nonempty_irrTotal Q
  let h := C.lift 0
  have hh : IsTeichmullerPoint h := C.isTeichmullerPoint_lift 0
  obtain ⟨P⟩ := hP h hh
  choose A hA using fun χ => P.exists_twistMatrix rfl (hχ χ).some
  obtain ⟨V, hV, ⟨x₁, hx₁⟩, hVi, hpeak⟩ := P.exists_peaks rfl fun p q a => P.proj_eq_of_smul hA
  -- it is enough to look at a class at which there are peaks
  have := Tip.preconnectedSpace_irreducibleModuli
  have := t2Space_moduli (g := 2) (n := 2) (d := 0)
  have hd := Tip.dense_irreducibleModuli
  refine smul_eq_of_isOpen hd hV ⟨x₁, hx₁, hVi hx₁⟩ fun x₀ hx₀ => ?_
  by_contra hβx
  have : CompactSpace (SpecialUnitaryModuli 2 2 0) :=
    ⟨by simpa only [Q.isQuotientMap_proj.surjective.range_eq] using
      isCompact_range Q.isQuotientMap_proj.continuous⟩
  let β : SpecialUnitaryModuli 2 2 0 ≃ₜ SpecialUnitaryModuli 2 2 0 :=
    (isHomeomorph_smul (α k₁)).homeomorph
  -- a weight that separates the class from its preimage
  obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation
    (show x₀ ≠ β.symm x₀ from fun e => hβx (((β.symm_apply_eq).1 e.symm).symm))
  obtain ⟨f, L, hf, hf01, hf1, ⟨Z, hZ, hZc, hfZ⟩, hfs, hfL⟩ := exists_cutoff Q
    (hA.inter (hB.preimage β.symm.continuous)) ⟨hxA, hxB⟩ (hVi hx₀)
  obtain ⟨U, hUf, hU, hxU⟩ := eventually_nhds_iff.1 hf1
  have hfβ : ∀ x, β x ∈ U → f x = 0 := fun x hx => hfZ x fun hxZ => by
    have h1 : β x ∈ Z := by
      by_contra h0
      simpa [hfZ _ h0] using hUf _ hx
    exact hAB.le_bot ⟨(hZ hxZ).1.1, by simpa using (hZ h1).1.2⟩
  -- concentrated sections
  obtain ⟨k₀, F₀, hF₀, x, r, ⟨hxU', hxV⟩, hr0, hr, hrU⟩ := hpeak U hU ⟨x₀, hxU, hx₀⟩
  have hdp : Dense {p | Q.proj p ∈ irreducibleModuli 2 2 0} := hd.preimage (isOpenMap_proj Q)
  obtain ⟨V', hV', hxV', hconc⟩ := exists_concentrated_globalSections Q
    (isAmple_of_projectiveFrame Q hP hχ) hdp hF₀ hr0 hr hrU
  obtain ⟨η, hη, hconc⟩ := exists_isConcentrated_exp (𝒮 := fun k => Q.globalSections k h hh)
    (fun k l F hF G hG => ⟨hF.1.mul hG.1, mul_mem_verlindeFibre hF.2 hG.2⟩) hconc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hconc
  -- the path
  set y := C.coord h with hy
  set v := C.coord (h.comp (α k₁).1.toMonoidHom) - y with hv
  obtain ⟨c, hc⟩ := hS y v f L hfL hfs fun m hm =>
    (hZc.isOpen_compl.eventually_mem fun h => hm (hZ h).2).mono hfZ
  refine false_of_peaks β hf Tip.continuous_kink hf01 hUf hfβ (mul_pos two_pos hη) (c := c)
    fun ε hε ζ hζ => ?_
  obtain ⟨A', hA'⟩ := hc ε hε ζ hζ
  refine ⟨A', frequently_atTop.2 fun M => ?_⟩
  obtain ⟨k, hk, hkM⟩ : ∃ k ∈ K, max N₀ ⟨M + 1, M.succ_pos⟩ < k := hK.exists_gt _
  obtain ⟨F, hF, c₁, hc₁, hFV, hFU⟩ := hN₀ k ((le_max_left _ _).trans hkM.le)
  have hMk : M + 1 < k := (le_max_right _ _).trans_lt hkM
  refine ⟨k, by omega, ?_⟩
  -- the flat section through a concentrated section, at both ends of the path
  have hFx : 0 < ‖F x‖ := hc₁.trans_le (hFV x hxV')
  obtain ⟨T, hTf, hTh, hTs⟩ := hQ.hasSmoothFlatSections (hu k) h hh _ hF.2 fun h0 =>
    norm_pos_iff.1 hFx (congrFun h0 ⟨x, hVi hxV⟩)
  obtain ⟨a₀, ha₀, e₀⟩ := exists_eq_smul_of_sameMarkedStructure Q hTf
    (Marking.sameMarkedStructure_symm (C.same_lift_coord h hh))
  have hh₁ := ((hKα k₁ hk₁ k₁ hk₁).2 h hh).1
  obtain ⟨a₁, ha₁, e₁⟩ := exists_eq_smul_of_sameMarkedStructure Q hTf
    (Marking.sameMarkedStructure_symm (C.same_lift_coord _ hh₁))
  obtain ⟨a₂, ha₂, e₂⟩ := exists_eq_smul_of_sameMarkedStructure Q hTf ((hKα k hk k₁ hk₁).2 h hh)
  obtain ⟨b, e₃⟩ := hΨT k hk T hTf h hh
  have hb : b ≠ 0 := fun h0 => (hTf.1 _ ((hKα k hk k hk).2 h hh).1).2 (by rw [e₃, h0, zero_smul])
  have ha : a₁ * (a₂ * b) ≠ 0 := mul_ne_zero ha₁ (mul_ne_zero ha₂ hb)
  -- the norms as functions on the moduli space
  let n : SpecialUnitaryModuli 2 2 0 → ℝ := fun m =>
    ‖F (Function.surjInv Q.isQuotientMap_proj.surjective m)‖ ^ 2
  have hn : ∀ p, n (Q.proj p) = ‖F p‖ ^ 2 := fun p => by
    simp only [n, norm_eq_of_proj_eq hdp hF (Function.surjInv_eq Q.isQuotientMap_proj.surjective _)]
  have hnc : Continuous n := Q.isQuotientMap_proj.continuous_iff.2
    ((hF.1.norm.pow 2).congr fun p => (hn p).symm)
  refine ⟨fun m => ‖a₀‖ ^ 2 * n m, fun m => ‖a₁ * (a₂ * b)‖ ^ 2 * n (β m),
    ‖a₁ * (a₂ * b)‖ ^ 2 / ‖a₀‖ ^ 2, by fun_prop, by fun_prop, fun m => by positivity,
    ⟨Q.proj x, hxU', by simpa only [hn] using mul_pos (by positivity) (pow_pos hFx 2),
      fun m hm => ?_⟩, by positivity,
    fun m => by field_simp, fun M₀ M₀' M₁ M₁' h₀ h₀' h₁ h₁' => hA' k (u k) (hu k) T hTf
      (hTs _ ⟨fun t => C.isTeichmullerPoint_lift _, fun x i j => (C.contDiff_lift x i j).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))⟩) _ _ (by fun_prop) (by fun_prop)
      (fun p => ?_) (fun p => ?_) M₀ M₀' M₁ M₁' h₀ h₀' h₁ h₁'⟩
  · obtain ⟨p, rfl⟩ := Q.isQuotientMap_proj.surjective m
    have h1 : ‖F p‖ ^ 2 ≤ (Real.exp (-(η * k)) * ‖F x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((hFU p hm).trans (mul_le_mul_of_nonneg_left (hFV x hxV') (Real.exp_pos _).le)) 2
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    simp only [hn]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) (by positivity)
    congr 2
    push_cast
    ring
  · simp only [hn]
    rw [e₀, hTh, Pi.smul_apply, norm_smul, mul_pow]
    rfl
  · have h1 : β (Q.proj p.1) = Q.proj ((Ψ k).restrict p).1 := by
      rw [(Ψ k).restrict_apply, (Ψ k).rel_proj]
      exact ((hKα k hk k₁ hk₁).1 _).symm
    simp only [h1, hn]
    rw [hv, add_sub_cancel, e₁, e₂, e₃, hTh]
    simp only [Pi.smul_apply, Function.comp_apply, norm_smul, norm_mul, mul_pow, mul_assoc]

end FurtherTheory.Faithful

end
