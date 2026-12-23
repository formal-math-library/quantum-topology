/-
Comparisons of vacua with sections over the whole moduli space.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Families
import Canon.Lemmas.FurtherProofs.LaszloSection.SectionFamilies

/-!
# Comparisons over the whole moduli space

Two comparisons of the vacua with sections near a class differ by a function of the parameter, so
that comparisons near every class fit together to one over the whole moduli space.

## Main results

* `FurtherProofs.LaszloSection.IsComparisonOn.exists_isMultipleAt`: the uniqueness.
* `FurtherProofs.LaszloSection.exists_isComparisonOn_univ`: the global comparison.
-/

open FurtherTheory.Faithful FlatConnection LaszloLoops LaszloRoute QuantumRep.SUn
open Filter Set Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {Q : QuantumModuli g N 0}
  {k : ℕ+} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ t, IsTeichmullerPoint (h t)}
  {U V : Set T} {O O' : Set (SpecialUnitaryModuli g N 0)} {F F' : T → Q.Total → ℂ}

/-- The quotients of two families of sections of consecutive levels are a frame. -/
theorem isFrameAt_div (hU : IsOpen U) (hO : IsOpen O) (hF : IsSectionFamilyOn Q k h hh U O F)
    (hF' : IsSectionFamilyOn Q (k + 1) h hh U O F')
    (h0 : ∀ t ∈ U, ∀ p, Q.proj p ∈ O → F t p ≠ 0 ∧ F' t p ≠ 0)
    {c c' : T → irreducibleModuli g N 0 → EuclideanSpace ℝ (Fin (moduliDim g N)) → ℂ}
    (hc : ∀ t ∈ U, ∀ p : IrrTotal Q, Q.proj p.1 ∈ O → ∀ v,
      Q.cov k (fun q => F t q.1) p v = -(c t (Q.projIrr p) (Q.dproj p v) * F t p.1) ∧
      Q.cov (k + 1) (fun q => F' t q.1) p v = -(c' t (Q.projIrr p) (Q.dproj p v) * F' t p.1))
    {y : SpecialUnitaryModuli g N 0} (hy : y ∈ O) :
    IsFrameAt Q (0 : Fin 1) (fun _ => ∅) (fun _ _ _ => 1) (fun t m v => c t m v - c' t m v) U
      (fun t p _ => F' t p / F t p) y := by
  have hπ (u : Circle) (p : Q.Total) : Q.proj (u • p) = Q.proj p :=
    ((Q.proj_eq_iff p _).2 ⟨u, rfl⟩).symm
  have hcont : ∀ t ∈ U, ∀ p, Q.proj p ∈ O →
      ContinuousAt (fun q : T × Q.Total => F' q.1 q.2 / F q.1 q.2) (t, p) := fun t ht p hp =>
    (hF'.1.continuousAt (prod_preimage_mem_nhds hU hO ht hp)).div
      (hF.1.continuousAt (prod_preimage_mem_nhds hU hO ht hp)) (h0 t ht p hp).1
  have hsm : ∀ t ∈ U, ∀ p : IrrTotal Q, Q.proj p.1 ∈ O →
      ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : T × IrrTotal Q => F' q.1 q.2.1 / F q.1 q.2.1) (t, p) := fun t ht p hp => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2⁻¹) (F' t p.1, F t p.1) :=
      contDiffAt_fst.mul (contDiffAt_snd.inv (h0 t ht p.1 hp).1)
    simp only [div_eq_mul_inv]
    exact h1.contMDiffAt.comp (t, p)
      ((hF'.contMDiffAt t ht p hp).prodMk_space (hF.contMDiffAt t ht p hp))
  refine ⟨fun t ht => ⟨fun p hp => ?_, fun u p hp => ?_, fun p hp h => ?_, fun _ _ h => h.elim,
    fun p hp _ => ?_, fun p hp _ v => ?_⟩, fun t ht p hp =>
      continuousAt_pi.2 fun _ => hcont t ht p (hp ▸ hy), fun t ht p hp =>
      contMDiffAt_pi_space.2 fun _ => hsm t ht p (hp ▸ hy), fun t ht v p hp => ?_⟩
  · exact continuousAt_pi.2 fun _ => (hcont t ht p (hp ▸ hy)).comp (f := fun p => (t, p))
      (Continuous.prodMk_right t).continuousAt
  · funext
    have hy' : Q.proj p ∈ O := hp ▸ hy
    have h1 := (h0 t ht (u • p) (by rwa [hπ])).1
    have h2 := u.coe_ne_zero
    rw [← hF.smul_mul t ht u p hy', ← hF'.smul_mul t ht u p hy', PNat.add_coe, PNat.one_coe]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · exact div_ne_zero (h0 t ht p (hp ▸ hy)).2 (h0 t ht p (hp ▸ hy)).1 (congrFun h 0)
  · funext
    simp
  · have hp' : Q.proj p.1 ∈ O := hp ▸ hy
    have h1 := (h0 t ht p.1 hp').1
    have h2 : (fun q : IrrTotal Q => F' t q.1) =ᶠ[𝓝 p]
        (fun q => F t q.1) * fun q => F' t q.1 / F t q.1 := by
      filter_upwards [((hO.preimage Q.isQuotientMap_proj.continuous).preimage
        continuous_subtype_val).mem_nhds hp'] with q hq
      exact (mul_div_cancel₀ _ (h0 t ht q.1 hq).1).symm
    have h3 := (hF.contMDiffAt_right ht hp').mdifferentiableAt (by simp)
    have h4 : MDifferentiableAt (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ)
        (fun q : IrrTotal Q => F' t q.1 / F t q.1) p :=
      ContMDiffAt.mdifferentiableAt ((hsm t ht p hp').comp p
        (contMDiffAt_const.prodMk contMDiffAt_id)) (by simp)
    have h5 := (Disproofs.covDeriv_congr Q.θ h2 (k + 1) v).trans
      (covDeriv_mul Q.θ k 1 h3 h4 v)
    have h6 : -(c' t (Q.projIrr p) (Q.dproj p v) * F' t p.1) =
        -(c t (Q.projIrr p) (Q.dproj p v) * F t p.1) * (F' t p.1 / F t p.1) +
          F t p.1 * Q.cov 1 (fun q => F' t q.1 / F t q.1) p v := by
      rw [← (hc t ht p hp' v).1, ← (hc t ht p hp' v).2]
      exact h5
    field_simp at h6 ⊢
    linear_combination -h6
  · have h1 := prod_preimage_mem_nhds hU hO ht (hp ▸ hy)
    have h2 : Tendsto (fun q : IrrTotal Q => (t, q.1)) (comap Subtype.val (𝓝 p)) (𝓝 (t, p)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_comap
    refine ⟨fun _ => (fderiv ℝ (fun t => F' t p) t v - F' t p / F t p *
      fderiv ℝ (fun t => F t p) t v) / F t p, tendsto_pi_nhds.2 fun i => ?_⟩
    refine Tendsto.congr' ?_ (((((hF'.5.continuousAt h1).clm_apply continuousAt_const).sub
      ((hcont t ht p (hp ▸ hy)).mul ((hF.5.continuousAt h1).clm_apply continuousAt_const))).div
        (hF.1.continuousAt h1) (h0 t ht p (hp ▸ hy)).1).tendsto.comp h2)
    filter_upwards [h2.eventually h1] with q hq
    have h3 : DifferentiableAt ℝ (fun t => F' t q.1 / F t q.1) t :=
      ((hsm t ht q hq.2).comp t
        (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
    have h4 := (hF.contDiffAt ht (p := q) hq.2).differentiableAt (by simp)
    have h5 : (fun t => F' t q.1) =ᶠ[𝓝 t] fun t => F t q.1 * (F' t q.1 / F t q.1) := by
      filter_upwards [hU.mem_nhds ht] with s hs
      exact (mul_div_cancel₀ _ (h0 s hs q.1 hq.2).1).symm
    have h6 : HasFDerivAt (fun t (_ : Fin 1) => F' t q.1 / F t q.1)
        (ContinuousLinearMap.pi fun _ => fderiv ℝ (fun t => F' t q.1 / F t q.1) t) t :=
      hasFDerivAt_pi.2 fun _ => h3.hasFDerivAt
    rw [h6.fderiv]
    change (fderiv ℝ (fun t => F' t q.1) t v - F' t q.1 / F t q.1 *
      fderiv ℝ (fun t => F t q.1) t v) / F t q.1 = fderiv ℝ (fun t => F' t q.1 / F t q.1) t v
    rw [h5.fderiv_eq, fderiv_fun_mul h4 h3, div_eq_iff (h0 t ht q.1 hq.2).1]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

/-- **Comparisons over the whole moduli space** from local ones that differ by functions of the
parameter. -/
theorem isComparisonOn_univ_of_forall {hN : 2 ≤ N}
    (hglue : ∀ t (ρ : Rep g N), ∃ w, Glues (h t) ρ w)
    {κ : T → Q.Total → List (RootFactor N) → ℂ} (hκ : ∀ x, ∃ O κ', ∃ a : smoothUnits U,
      IsOpen O ∧ x ∈ O ∧ IsComparisonOn Q hN h hh U O κ' ∧ ∀ t ∈ U, ∀ (ρ : Rep g N) w p,
        Glues (h t) ρ w → Q.proj p = ρ.toModuli → ρ.toModuli ∈ O → κ t p w = a.1 t * κ' t p w) :
    IsComparisonOn Q hN h hh U univ κ := by
  choose O κ' a hO hx hc he using hκ
  refine ⟨fun t ht ρ w p hw hp _ => ?_, fun k V φ hV hVU hφ => ?_⟩
  · rw [he _ t ht ρ w p hw hp (hx _)]
    exact mul_ne_zero (Units.ne_zero _) ((hc _).ne_zero t ht ρ w p hw hp (hx _))
  choose F hF hFκ hFc using fun x => (hc x).exists_section k V φ hV hVU hφ
  let G : T → Q.Total → ℂ := fun t p => ((a (Q.proj p)).1 t : ℂ) ^ (k : ℕ) * F (Q.proj p) t p
  have hG (x) (t) (ht : t ∈ V) (ρ : Rep g N) (w) (p) (hw : Glues (h t) ρ w)
      (hp : Q.proj p = ρ.toModuli) (hpx : ρ.toModuli ∈ O x) :
      ((a x).1 t : ℂ) ^ (k : ℕ) * F x t p = κ t p w ^ (k : ℕ) * φ t (loopOrbitVector hN k w) := by
    rw [hFκ x t ht ρ w p hw hp hpx, he x t (hVU ht) ρ w p hw hp hpx, mul_pow, mul_assoc]
  have hGF (x) (t) (ht : t ∈ V) (p) (hp : Q.proj p ∈ O x) :
      G t p = ((a x).1 t : ℂ) ^ (k : ℕ) * F x t p := by
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Rep g N, ρ.toModuli = Q.proj p :=
      isOpenQuotientMap_mk.surjective (Q.proj p)
    obtain ⟨w, hw⟩ := hglue t ρ
    exact (hG _ t ht ρ w p hw hρ.symm (hρ ▸ hx _)).trans (hG x t ht ρ w p hw hρ.symm (hρ ▸ hp)).symm
  refine ⟨G, isSectionFamilyOn_of_forall hV fun x _ => ⟨O x, F x,
    fun t => ((a x).1 t : ℂ) ^ (k : ℕ), hO x, hx x, hF x, fun t ht => ((a x).2.1 t (hVU ht)).pow _,
      hGF x⟩,
    fun t ht ρ w p hw hp _ => hG _ t ht ρ w p hw hp (hp ▸ hx _), fun t ht p _ hp v => ?_⟩
  have h1 : (fun q : IrrTotal Q => G t q.1) =ᶠ[𝓝 p]
      fun q => ((a (Q.proj p.1)).1 t : ℂ) ^ (k : ℕ) * F (Q.proj p.1) t q.1 := by
    filter_upwards [(((hO (Q.proj p.1)).preimage Q.isQuotientMap_proj.continuous).preimage
      continuous_subtype_val).mem_nhds (hx _)] with q hq using hGF _ t ht _ hq
  have h2 := (Disproofs.covDeriv_congr Q.θ h1 k v).trans (covDeriv_const_mul Q.θ _ _
    (((hF _).contMDiffAt_right ht (hx (Q.proj p.1))).mdifferentiableAt (by simp)) v)
  refine h2.trans ?_
  rw [show covDeriv (𝓡 (moduliDim g N + 1)) Q.θ k (fun q : IrrTotal Q => F (Q.proj p.1) t q.1) p v =
    _ from hFc _ t ht p (hx _) (right_ne_zero_of_mul hp) v]
  simp only [G]
  ring

/-- A comparison over the whole moduli space is a family of comparisons. -/
theorem IsComparisonOn.isComparisonFamily {hN : 2 ≤ N}
    {κ : T → Q.Total → List (RootFactor N) → ℂ} (hκ : IsComparisonOn Q hN h hh U univ κ)
    (hU : IsOpen U) : IsComparisonFamily Q hN h hh U κ := by
  refine ⟨hU, fun t ht ρ w p hw hp => hκ.ne_zero t ht ρ w p hw hp (mem_univ _),
    fun k V φ hV hVU hφ hs => ?_⟩
  obtain ⟨F, hF, hFκ, -⟩ := hκ.exists_section k V φ hV hVU ⟨hφ, hs⟩
  exact ⟨F, fun t ht => hF.mem_globalSections hV ht,
    fun t ht ρ w p hw hp => hFκ t ht ρ w p hw hp (mem_univ _),
    fun q hq => (hF.contMDiffAt q.1 hq.1 q.2 (mem_univ _)).contMDiffWithinAt,
    fun t ht e => hF.hasContinuousExtension hV ht e⟩

/-- Vacua for fewer parameters. -/
theorem IsVacuaFamily.mono {hN : 2 ≤ N} {K : ℕ} {φ : T → Module.Dual ℂ (vacuumModule hN K)}
    (hφ : IsVacuaFamily hN K h U φ) (hV : V ⊆ U) : IsVacuaFamily hN K h V φ :=
  ⟨fun t ht => hφ.mem t (hV ht), fun v => (hφ.contDiffOn v).mono hV⟩

/-- Comparisons over smaller sets. -/
theorem IsComparisonOn.mono {hN : 2 ≤ N} {κ : T → Q.Total → List (RootFactor N) → ℂ}
    (hκ : IsComparisonOn Q hN h hh U O κ) (hV : V ⊆ U) (hO : O' ⊆ O) :
    IsComparisonOn Q hN h hh V O' κ :=
  ⟨fun t ht ρ w p hw hp hρ => hκ.ne_zero t (hV ht) ρ w p hw hp (hO hρ), fun k W φ hW hWV hφ => by
    obtain ⟨F, hF, hFκ, hFc⟩ := hκ.exists_section k W φ hW (hWV.trans hV) hφ
    exact ⟨F, hF.mono Subset.rfl hO, fun t ht ρ w p hw hp hρ => hFκ t ht ρ w p hw hp (hO hρ),
      fun t ht p hp => hFc t ht p (hO hp)⟩⟩

/-- A comparison and two vacua of consecutive levels without zeros give a frame of the line
bundle. -/
theorem IsComparisonOn.exists_isFrameAt {hN : 2 ≤ N} {κ : T → Q.Total → List (RootFactor N) → ℂ}
    (hκ : IsComparisonOn Q hN h hh U O κ) (hU : IsOpen U) (hO : IsOpen O)
    (hglue : ∀ t (ρ : Rep g N), ∃ w, Glues (h t) ρ w) {m : ℕ+}
    {Ψ : T → Module.Dual ℂ (vacuumModule hN m)}
    {Ψ' : T → Module.Dual ℂ (vacuumModule hN (m + 1 : ℕ+))} (hΨ : IsVacuaFamily hN m h U Ψ)
    (hΨ' : IsVacuaFamily hN (m + 1 : ℕ+) h U Ψ')
    (h0 : ∀ t ∈ U, ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O →
      Ψ t (loopOrbitVector hN m w) ≠ 0 ∧ Ψ' t (loopOrbitVector hN (m + 1 : ℕ+) w) ≠ 0) :
    ∃ s : T → Q.Total → Fin 1 → ℂ, (∀ y ∈ O, IsFrameAt Q 0 (fun _ => ∅) (fun _ _ _ => 1)
      (fun t m v => connectionForm Q hN (h t) (Ψ t) m v - connectionForm Q hN (h t) (Ψ' t) m v)
        U s y) ∧ ∀ t ∈ U, ∀ (ρ : Rep g N) w p, Glues (h t) ρ w → Q.proj p = ρ.toModuli →
          ρ.toModuli ∈ O → s t p 0 * Ψ t (loopOrbitVector hN m w) =
            κ t p w * Ψ' t (loopOrbitVector hN (m + 1 : ℕ+) w) := by
  obtain ⟨F, hF, hFκ, hFc⟩ := hκ.exists_section m U Ψ hU Subset.rfl hΨ
  obtain ⟨F', hF', hFκ', hFc'⟩ := hκ.exists_section (m + 1) U Ψ' hU Subset.rfl hΨ'
  have hne : ∀ t ∈ U, ∀ p, Q.proj p ∈ O → F t p ≠ 0 ∧ F' t p ≠ 0 := fun t ht p hp => by
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Rep g N, ρ.toModuli = Q.proj p :=
      isOpenQuotientMap_mk.surjective (Q.proj p)
    obtain ⟨w, hw⟩ := hglue t ρ
    have h1 := hκ.ne_zero t ht ρ w p hw hρ.symm (hρ ▸ hp)
    rw [hFκ t ht ρ w p hw hρ.symm (hρ ▸ hp), hFκ' t ht ρ w p hw hρ.symm (hρ ▸ hp)]
    exact ⟨mul_ne_zero (pow_ne_zero _ h1) (h0 t ht ρ w hw (hρ ▸ hp)).1,
      mul_ne_zero (pow_ne_zero _ h1) (h0 t ht ρ w hw (hρ ▸ hp)).2⟩
  refine ⟨_, fun y hy => isFrameAt_div hU hO hF hF' hne (fun t ht p hp v =>
    ⟨hFc t ht p hp (hne t ht _ hp).1 v, hFc' t ht p hp (hne t ht _ hp).2 v⟩) hy,
    fun t ht ρ w p hw hp hρ => ?_⟩
  have h1 := hκ.ne_zero t ht ρ w p hw hp hρ
  have h2 := (h0 t ht ρ w hw hρ).1
  have h3 : κ t p w ^ ((m + 1 : ℕ+) : ℕ) = κ t p w ^ (m : ℕ) * κ t p w := pow_succ _ _
  rw [hFκ t ht ρ w p hw hp hρ, hFκ' t ht ρ w p hw hp hρ, h3]
  field_simp

/-- The numbers `κ` are those of `κ'` at the class `y`, multiplied by `a`. -/
def IsMultipleAt (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) (a : smoothUnits U)
    (κ κ' : T → Q.Total → List (RootFactor N) → ℂ) (y : SpecialUnitaryModuli g N 0) : Prop :=
  ∀ t ∈ U, ∀ (ρ : Rep g N) w p, Glues (h t) ρ w → Q.proj p = ρ.toModuli → ρ.toModuli = y →
    κ t p w = a.1 t * κ' t p w

/-- Multiples of multiples. -/
theorem IsMultipleAt.mul {a b : smoothUnits U} {κ κ' κ'' : T → Q.Total → List (RootFactor N) → ℂ}
    {y : SpecialUnitaryModuli g N 0} (ha : IsMultipleAt h a κ κ' y)
    (hb : IsMultipleAt h b κ' κ'' y) : IsMultipleAt h (a * b) κ κ'' y :=
  fun t ht ρ w p hw hp hρ => by
    rw [ha t ht ρ w p hw hp hρ, hb t ht ρ w p hw hp hρ, ← mul_assoc]
    rfl

/-- The factor of a multiple is unique. -/
theorem IsMultipleAt.eq {hN : 2 ≤ N} {a b : smoothUnits U}
    {κ κ' : T → Q.Total → List (RootFactor N) → ℂ} {y : SpecialUnitaryModuli g N 0}
    (ha : IsMultipleAt h a κ κ' y) (hb : IsMultipleAt h b κ κ' y)
    (hκ' : IsComparisonOn Q hN h hh U O κ') (hglue : ∀ t (ρ : Rep g N), ∃ w, Glues (h t) ρ w)
    (hy : y ∈ O) : a = b := Subtype.ext <| funext fun t => by
  by_cases ht : t ∈ U
  · obtain ⟨ρ, rfl⟩ : ∃ ρ : Rep g N, ρ.toModuli = y := isOpenQuotientMap_mk.surjective y
    obtain ⟨w, hw⟩ := hglue t ρ
    obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective ρ.toModuli
    refine Units.ext (mul_right_cancel₀ (hκ'.ne_zero t ht ρ w p hw hp hy) ?_)
    rw [← ha t ht ρ w p hw hp rfl, hb t ht ρ w p hw hp rfl]
  · rw [a.2.2 t ht, b.2.2 t ht]

/-- Two comparisons differ near every class by a function of the parameter. -/
theorem IsComparisonOn.exists_isMultipleAt {hN : 2 ≤ N}
    {κ κ' : T → Q.Total → List (RootFactor N) → ℂ}
    (hκ : IsComparisonOn Q hN h hh U O κ) (hκ' : IsComparisonOn Q hN h hh U O' κ') (hU : IsOpen U)
    (hO : IsOpen O) (hO' : IsOpen O')
    (hglue : ∀ t (ρ : Rep g N), ∃ w, Glues (h t) ρ w) {m : ℕ+}
    {Ψ : T → Module.Dual ℂ (vacuumModule hN m)}
    {Ψ' : T → Module.Dual ℂ (vacuumModule hN (m + 1 : ℕ+))} (hΨ : IsVacuaFamily hN m h U Ψ)
    (hΨ' : IsVacuaFamily hN (m + 1 : ℕ+) h U Ψ')
    (h0 : ∀ t ∈ U, ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O →
      Ψ t (loopOrbitVector hN m w) ≠ 0 ∧ Ψ' t (loopOrbitVector hN (m + 1 : ℕ+) w) ≠ 0)
    {x : SpecialUnitaryModuli g N 0} (hx : x ∈ O) (hx' : x ∈ O') :
    ∃ a : smoothUnits U, ∀ᶠ y in 𝓝 x, IsMultipleAt h a κ κ' y := by
  have hcone := LaszloCone.hasConeCharts (d := 0) Q.two_le_genus Q.rank_pos
  have := hcone.locallyConnectedSpace
  obtain ⟨C, hC, hCo, hxC, hCc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance x _ ((hO.inter hO').mem_nhds ⟨hx, hx'⟩)
  obtain ⟨s, hs, hsκ⟩ := (hκ.mono Subset.rfl fun y hy => (hC hy).1).exists_isFrameAt hU hCo hglue
    hΨ hΨ' fun t ht ρ w hw hρ => h0 t ht ρ w hw (hC hρ).1
  obtain ⟨s', hs', hsκ'⟩ := (hκ'.mono Subset.rfl fun y hy => (hC hy).2).exists_isFrameAt hU hCo
    hglue hΨ hΨ' fun t ht ρ w hw hρ => h0 t ht ρ w hw (hC hρ).1
  obtain ⟨a, ha⟩ := exists_smoothUnits hU hcone.dense hcone.extendsConstants (by simp) hCo hCc
    hs hs'
  refine ⟨a, ?_⟩
  filter_upwards [hCo.mem_nhds hxC] with y hy t ht ρ w p hw hp hρ
  subst hρ
  have h1 := congrFun (ha t ht p (hp ▸ hy)) 0
  refine mul_right_cancel₀ (h0 t ht ρ w hw (hC hy).1).2 ?_
  rw [← hsκ t ht ρ w p hw hp hy, h1, mul_assoc, ← hsκ' t ht ρ w p hw hp hy, Pi.smul_apply,
    smul_eq_mul, mul_assoc]

/-- **Comparisons over the whole moduli space** from comparisons near every class. -/
theorem exists_isComparisonOn_univ (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hh : ∀ t, IsTeichmullerPoint (h t))
    (hglue : ∀ t (ρ : Rep g N), ∃ w, Glues (h t) ρ w) {t₀ : T}
    (hloc : ∀ x : SpecialUnitaryModuli g N 0, ∃ U O κ, IsOpen U ∧ t₀ ∈ U ∧ IsOpen O ∧ x ∈ O ∧
      IsComparisonOn Q hN h hh U O κ ∧ ∃ (m : ℕ+) (Ψ : T → Module.Dual ℂ (vacuumModule hN m))
        (Ψ' : T → Module.Dual ℂ (vacuumModule hN (m + 1 : ℕ+))), IsVacuaFamily hN m h U Ψ ∧
          IsVacuaFamily hN (m + 1 : ℕ+) h U Ψ' ∧
            ∀ t ∈ U, ∀ (ρ : Rep g N) w, Glues (h t) ρ w → ρ.toModuli ∈ O →
              Ψ t (loopOrbitVector hN m w) ≠ 0 ∧ Ψ' t (loopOrbitVector hN (m + 1 : ℕ+) w) ≠ 0) :
    ∃ W κ, IsOpen W ∧ t₀ ∈ W ∧ IsComparisonOn Q hN h hh W univ κ := by
  have : CompactSpace (SpecialUnitaryModuli g N 0) := compactSpace_moduli
  have : T2Space (SpecialUnitaryModuli g N 0) := t2Space_moduli
  have := (LaszloCone.hasConeCharts (d := (0 : ZMod N)) Q.two_le_genus
    Q.rank_pos).locallyConnectedSpace
  choose V O' κ' hV htV hO' hxO' hκ' m' Ψ Ψ' hΨ hΨ' h0' using hloc
  obtain ⟨S, -, hS⟩ := isCompact_univ.elim_nhds_subcover O' fun x _ => (hO' x).mem_nhds (hxO' x)
  set U := ⋂ x ∈ S, V x
  have hU : IsOpen U := isOpen_biInter_finset fun x _ => hV x
  have hsel (x) : ∃ y, x ∈ O' y ∧ U ⊆ V y := by
    obtain ⟨y, hy, hx⟩ := mem_iUnion₂.1 (hS (mem_univ x))
    exact ⟨y, hx, biInter_subset_of_mem hy⟩
  choose σ hσ hσU using hsel
  let O := fun x => O' (σ x)
  let κ := fun x => κ' (σ x)
  have hκ (x) : IsComparisonOn Q hN h hh U (O x) (κ x) := (hκ' (σ x)).mono (hσU x) Subset.rfl
  have key (x y z) (hx : z ∈ O x) (hy : z ∈ O y) :
      ∃ a : smoothUnits U, ∀ᶠ z in 𝓝 z, IsMultipleAt h a (κ x) (κ y) z :=
    (hκ x).exists_isMultipleAt (hκ y) hU (hO' _) (hO' _) hglue ((hΨ _).mono (hσU x))
      ((hΨ' _).mono (hσU x)) (fun t ht => h0' (σ x) t (hσU x ht)) hx hy
  have hex (x y) (hy : y ∈ O x) : ∃ a : smoothUnits U, IsMultipleAt h a (κ x) (κ y) y :=
    (key x y y hy (hσ y)).imp fun a ha => ha.self_of_nhds
  choose! r hr using hex
  have hr' (x y z) (hz : z ∈ O x ∩ O y) : ∀ᶠ q in 𝓝 z, r x q / r y q = r x z / r y z := by
    obtain ⟨a, ha⟩ := key x y z hz.1 hz.2
    have h1 : ∀ᶠ q in 𝓝 z, r x q / r y q = a := by
      filter_upwards [ha, (hO' _).mem_nhds hz.1, (hO' _).mem_nhds hz.2] with q hq hqx hqy
      exact div_eq_iff_eq_mul.2 ((hr x q hqx).eq (hq.mul (hr y q hqy)) (hκ q) hglue (hσ q))
    filter_upwards [h1] with q hq
    rw [hq, h1.self_of_nhds]
  obtain ⟨b, hb⟩ := exists_flatSection (isFlatAcyclic_moduli Q.two_le_genus Q.rank_pos)
    (fun x => hO' (σ x)) hσ hr'
  refine ⟨U, fun t p w => (b (Q.proj p)).1 t * κ (Q.proj p) t p w, hU,
    mem_iInter₂.2 fun x _ => htV x, isComparisonOn_univ_of_forall hglue fun x => ?_⟩
  obtain ⟨C, hC, hCo, hxC⟩ := eventually_nhds_iff.1
    ((hb x x (hσ x)).and ((hO' _).mem_nhds (hσ x)))
  refine ⟨C, κ x, b x / r x x, hCo, hxC, (hκ x).mono Subset.rfl fun y hy => (hC y hy).2,
    fun t ht ρ w p hw hp hρ => ?_⟩
  rw [hr x _ (hC _ hρ).2 t ht ρ w p hw hp rfl, ← (hC _ hρ).1, ← mul_assoc, hp]
  congr 1
  exact congrArg (fun a : smoothUnits U => (a.1 t : ℂ)) (div_mul_cancel _ _).symm

end FurtherProofs.LaszloSection
