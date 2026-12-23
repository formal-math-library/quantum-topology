/-
The gradients of functions of holonomies in boxes as fields that depend on a connection, with
constants in a growth class.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoxLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.LoopMajorant
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum

/-!
# Fields in boxes

In a box, the gradient of an invariant function of the holonomies along one of the loops is a smooth
field of one-forms on the manifold that depends on the connection.  Its majorant is a multiple of
the average over the loops.  For a family of systems of loops whose estimates have constants in a
growth class the constants of these fields lie in this class, too.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.IsEstimated.exists_sliceField`: the fields.
* `FurtherProofs.InstantonKnot.LoopSystem.IsTempered.exists_sliceField`: tempered families.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [BoundarylessManifold I N]
  [SigmaCompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {Λ : Type*}
  {ι : Λ → Type} [∀ α, Fintype (ι α)] [∀ α, DecidableEq (ι α)] {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)}
  {S : ∀ α, LoopSystem F (ι α)} {f : ∀ α, (ι α → ℍ[ℝ]) → ℝ} {k : ∀ α, ι α}
  {b : ∀ α, Box T ((S α).loop (k α))} {χ : Λ → ℝ × Plane → ℝ}

/-- **The gradients in boxes** are smooth slice fields, with averages in the solid tori and with
constants in the growth class. -/
theorem IsEstimated.exists_sliceField (h : IsEstimated D S f k) (hb : IsTemperedBox D b χ)
    (hχ : ∃ C ∈ D, ∀ α, ∀ p ∈ tsupport (χ α), 1 ≤ C α * (1 - ‖p.2‖)) :
    ∃ P : Λ → SliceField F, (∀ α, (P α).IsSmoothTerm ∧ DependsOn (P α).majorant.toFun (S α).tori ∧
      ∀ A, (P α).toFun A = (S α).spread (b α) fun p => χ α p • (S α).field (f α) (k α) A p) ∧
        ∀ m, ∃ C ∈ D, ∀ α, (P α).IsBound m (C α) := by
  obtain ⟨C₁, hC₁, h₁⟩ := IsEstimated.exists_loopMajorant hb h
  choose J hJC hJ hJm using h₁
  obtain ⟨C₂, hC₂, h₂⟩ := IsEstimated.exists_eLpNorm_six_le hb h hχ F.cylinder.forms
  obtain ⟨C₃, hC₃, h₃⟩ := IsEstimated.exists_loop_average_le hb h hχ F.cylinder.forms
  choose K hK hKf using h.exists_forall_isFormBound
  choose L hL hLf using h.hasUniformDerivs_fieldMap
  obtain ⟨M, hM, hMf⟩ := h.exists_norm_mul_carried_sub_le
  obtain ⟨U, hU, hUs⟩ := hb.exists_spread_le
  choose V hV hVs using hb.exists_orderSize_spread_le
  let c : Λ → ℝ≥0 := fun α => Fintype.card (ι α)
  have hc : c ∈ D := h.card_mem
  -- the factor of the majorants
  obtain ⟨Q, hQ, hQle⟩ := exists_growth_ge (D := D) (s := {1, U * (L 1 * K 0), U * (L 2 * K 0 ^ 2),
    U * (L 3 * K 0 ^ 3), U * (M * (1 + c) * K 0)}) (toFinite _) (by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨D.one_mem, D.mul_mem hU (D.mul_mem (hL 1) (hK 0)), D.mul_mem hU (D.mul_mem (hL 2)
        (D.pow_mem (hK 0) 2)), D.mul_mem hU (D.mul_mem (hL 3) (D.pow_mem (hK 0) 3)),
          D.mul_mem hU (D.mul_mem (D.mul_mem hM (D.add_mem D.one_mem hc)) (hK 0))⟩)
  -- the bounds of the fields
  obtain ⟨R, hR, hRle⟩ := exists_growth_ge (D := D) (s := {U * L 0,
    Q * (c * fun _ => (5 * Real.pi).toNNReal), Q * (C₂ * 5), Q * C₁, Q * C₃}) (toFinite _) (by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨D.mul_mem hU (hL 0), D.mul_mem hQ (D.mul_mem hc (const_mem_growth _)),
        D.mul_mem hQ (D.mul_mem hC₂ (D.natCast_mem 5)), D.mul_mem hQ hC₁, D.mul_mem hQ hC₃⟩)
  have hχt (α) (p) (hp : p ∈ tsupport (χ α)) := hb.mem_Icc α hp
  have hχS (α) (p) (hp : p ∈ tsupport (χ α)) := hb.mem_core α hp
  have hS (α : Λ) : tsupport (χ α) ⊆ (S α).domain := fun p hp => (S α).mem_domain
    ⟨(neg_nonpos.2 (S α).width_pos.le).trans (Real.pi_pos.le.trans (hχt α p hp).1),
      (hχt α p hp).2⟩ (hχS α p hp)
  have hQ1 (α : Λ) : 1 ≤ (Q α : ℝ≥0∞) := ENNReal.one_le_coe_iff.2 (hQle 1 (by simp) α)
  have key (α : Λ) : ∃ P : SliceField F,
      (∀ A, P.toFun A = (S α).spread (b α) fun p => χ α p • (S α).field (f α) (k α) A p) ∧
      (∀ A a, P.deriv A a =
        (S α).spread (b α) fun p => χ α p • (S α).fieldDeriv (f α) (k α) A a p) ∧
      (∀ g x, P.majorant.toFun g x = Q α * (S α).average (b α) (χ α) g x) ∧
      P.majorant.bound ≤ R α ∧ P.bound = R α := by
    have hsmooth {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnectionPath A) :
        F.forms.IsSmoothFamily univ A := fun k => (hA.isSmooth k).mono fun z hz => hz.2
    have hQJ (g x) : (Q α • J α).toFun g x = Q α * (S α).average (b α) (χ α) g x := by
      rw [PropertyP.Majorant.smul_toFun, hJ]
    have hQ' {g x} : (S α).average (b α) (χ α) g x ≤ (Q α • J α).toFun g x :=
      (le_mul_of_one_le_left' (hQ1 α)).trans_eq (hQJ g x).symm
    have hQc {q : Λ → ℝ≥0} (hq : q ≤ Q) {g x} : q α * (S α).average (b α) (χ α) g x ≤
        (Q α • J α).toFun g x :=
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (hq α)) _).trans_eq (hQJ g x).symm
    refine ⟨{
      toFun := fun A => (S α).spread (b α) fun p => χ α p • (S α).field (f α) (k α) A p
      deriv := fun A a => (S α).spread (b α) fun p => χ α p • (S α).fieldDeriv (f α) (k α) A a p
      majorant := Q α • J α
      bound := R α
      isConnectionPath := fun hA => (S α).isConnectionPath_spread_smul (b α) (hb.contDiff α)
        (hb.hasCompactSupport α) (hb.tsupport_subset α) (hS α)
          ((S α).contDiff_field (k α) (h.contDiff α) (hsmooth hA)) fun t => (S α).re_field _ _ _
      isConnectionPath_deriv := fun hA ha => (S α).isConnectionPath_spread_smul (b α)
        (hb.contDiff α) (hb.hasCompactSupport α) (hb.tsupport_subset α) (hS α)
          ((S α).contDiff_fieldDeriv (k α) (h.contDiff α) (hsmooth hA) (hsmooth ha))
            fun t => (S α).re_fieldDeriv _ (h.contDiff α) _ _
      hasDerivAt := fun t x hA => (S α).hasDerivAt_spread (b α) (fun p =>
        ((S α).hasDerivAt_field (k α) (h.contDiff α) (hsmooth hA) p t).const_smul (χ α p)) x
      deriv_add := fun hA ha hb => funext fun x => by
        rw [Pi.add_apply, ← (S α).spread_add]
        simp only [(S α).fieldDeriv_add (k α) ha.1 hb.1, smul_add]
      deriv_smul := fun c hA ha => funext fun x => by
        rw [Pi.smul_apply, ← (S α).spread_smul]
        simp only [(S α).fieldDeriv_smul (k α) c ha.1, smul_comm c]
      enorm_le := fun x _ => (hUs α _ (L 0 α) x fun p _ _ => enorm_le_coe.2
        ((hLf 0 α).nnnorm_apply_le _)).trans ((ENNReal.coe_mul _ _).symm.trans_le
          (ENNReal.coe_le_coe.2 (hRle (U * L 0) (by simp) α)))
      enorm_mul_sub_le := fun x hA hB hg => ((S α).enorm_mul_spread_field_sub_le (b α)
        (hb.tsupport_subset α) (hχt α) (hχS α) (hKf 0 α 0 le_rfl) (hUs α) (hMf α) hA hB hg x).trans
          (hQc (hQle (U * (M * (1 + c) * K 0)) (by simp)))
      enorm_deriv_le := fun x _ ha => ((S α).enorm_spread_fieldDeriv_le (b α)
        (hb.tsupport_subset α) (hχt α) (hKf 0 α 0 le_rfl) (hUs α) (hLf 1 α) ha.1 x).trans
          (hQc (hQle (U * (L 1 * K 0)) (by simp)))
      enorm_deriv_sub_le := fun x hA ha hu => ((S α).enorm_spread_fieldDeriv_sub_le (b α)
        (hb.tsupport_subset α) (hχt α) (hKf 0 α 0 le_rfl) (hUs α) (hLf 2 α) hA.1 ha.1 hu.1 x).trans
          ((mul_assoc _ _ _).symm.trans_le (mul_le_mul'
            (hQc (hQle (U * (L 2 * K 0 ^ 2)) (by simp))) hQ'))
      enorm_secondDifference_le := fun x hA ha hu hv => ((S α).enorm_spread_secondDifference_le
        (b α) (hb.tsupport_subset α) (hχt α) (hKf 0 α 0 le_rfl) (hUs α) (hLf 3 α) hA.1 ha.1 hu.1
          hv.1 x).trans (le_trans (le_of_eq (by rw [← mul_assoc, ← mul_assoc]; rfl))
            (mul_le_mul' (mul_le_mul' (hQc (hQle (U * (L 3 * K 0 ^ 3)) (by simp))) hQ') hQ'))
      measurable_majorant := fun hg => (hJm α _ hg).const_mul _
      majorant_one_le := fun x => by
        have h4 : (S α).average (b α) (χ α) (fun _ => 1) x ≤
            (c α * (5 * Real.pi).toNNReal : ℝ≥0) := by
          refine (indicator_le_self' (fun _ _ => zero_le) x).trans ?_
          simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
            one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.coe_mul]
          exact mul_le_mul' (by simp [c]) (ENNReal.ofReal_le_ofReal (by linarith [(S α).width_le]))
        exact (hQJ _ x).trans_le ((mul_le_mul_right h4 _).trans ((ENNReal.coe_mul _ _).symm.trans_le
          (ENNReal.coe_le_coe.2 (hRle (Q * (c * fun _ => (5 * Real.pi).toNNReal)) (by simp) α))))
      eLpNorm_six_le := fun {a} ha => by
        refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := Q α)
          (g := fun p : ℝ × N => (S α).average (b α) (χ α) (fun y => ‖a (p.1, y)‖ₑ) p.2)
            (ae_of_all _ fun p => (hQJ _ p.2).le) 6).trans ?_
        rw [ENNReal.smul_def, smul_eq_mul]
        refine (mul_le_mul_right ((h₂ α a ha.1).trans (mul_le_mul_right
          (eLpNorm_add_sum_deriv_le F.cylinder.forms a 2) _)) _).trans (le_trans (le_of_eq ?_)
            (mul_le_mul_left (ENNReal.coe_le_coe.2 (hRle (Q * (C₂ * 5)) (by simp) α)) _))
        show _ = ((Q α * (C₂ α * 5) : ℝ≥0) : ℝ≥0∞) * _
        push_cast
        rw [show (4 : ℝ≥0∞) + 1 = 5 by norm_num]
        ring
      orderSize_le := fun m => ⟨_, fun A t x R hA hR h' => (S α).orderSize_spread_field_le (b α)
        (hb.tsupport_subset α) (hχt α) (h.contDiff α) (hKf m α) (hVs m α) hA.isSmooth hR
          (fun i hi hi' => hQ'.trans (h' i hi hi')) (hLf m α)⟩
      orderSize_deriv_le := fun m => ⟨_, fun A a t x R B hA ha hR h' h'' =>
        (S α).orderSize_spread_fieldDeriv_le (b α) (hb.tsupport_subset α) (hχt α) (h.contDiff α)
          (hKf m α) (hVs m α) hA.isSmooth hR (fun i hi hi' => hQ'.trans (h' i hi hi'))
            (hLf (m + 1) α) ha.isSmooth fun i hi => hQ'.trans (h'' i hi)⟩ },
      fun A => rfl, fun A a => rfl, hQJ, (mul_le_mul_right (hJC α) _).trans
        (hRle (Q * C₁) (by simp) α), rfl⟩
  choose P hP hP' hPm hPJ hPb using key
  have hPA (α : Λ) {g x} : (S α).average (b α) (χ α) g x ≤ (P α).majorant.toFun g x :=
    (le_mul_of_one_le_left' (hQ1 α)).trans_eq (hPm α g x).symm
  -- the bounds of each order
  have hB (m : ℕ) : ∃ C ∈ D, ∀ α, (P α).IsBound m (C α) := by
    obtain ⟨C, hC, hCle⟩ := exists_growth_ge (D := D) (s := {R,
      V m * (m.factorial * L m * (1 + 5 * 2 ^ m * K m) ^ m),
      V m * (2 ^ m * (m.factorial * L (m + 1) * (1 + 5 * 2 ^ m * K m) ^ (m + 1))),
      U * (L (m + 1) * K 0 ^ (m + 1)),
      V 1 * (L (m + 2) * (m + 1) * K 1 ^ m * (1 + 10 * K 1) * (1 + K 1)) + 1}) (toFinite _) (by
        have hq : 1 + 5 * 2 ^ m * K m ∈ D := D.add_mem D.one_mem (D.mul_mem (D.mul_mem
          (ofNat_mem D 5) (D.pow_mem (ofNat_mem D 2) m)) (hK m))
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hR, D.mul_mem (hV m) (D.mul_mem (D.mul_mem (D.natCast_mem _) (hL m))
          (D.pow_mem hq m)), D.mul_mem (hV m) (D.mul_mem (D.pow_mem (ofNat_mem D 2) m)
            (D.mul_mem (D.mul_mem (D.natCast_mem _) (hL _)) (D.pow_mem hq _))),
          D.mul_mem hU (D.mul_mem (hL _) (D.pow_mem (hK 0) _)), D.add_mem (D.mul_mem (hV 1)
            (D.mul_mem (D.mul_mem (D.mul_mem (D.mul_mem (hL _) (D.add_mem (D.natCast_mem m)
              D.one_mem)) (D.pow_mem (hK 1) m)) (D.add_mem D.one_mem (D.mul_mem (ofNat_mem D 10)
                (hK 1)))) (D.add_mem D.one_mem (hK 1)))) D.one_mem⟩)
    refine ⟨C, hC, fun α =>
      { majorant_bound_le := (hPJ α).trans (hCle R (by simp) α)
        bound_le := (hPb α).trans_le (hCle R (by simp) α)
        majorant_le := fun p ha => ?_
        orderSize_le := fun t x _ hA hR h' => ?_
        orderSize_deriv_le := fun t x _ _ hA ha hR h' h'' => ?_
        iteratedDeriv_le := fun x hA ha => ?_
        gradient_iteratedDeriv_le := fun t x hA ha => ?_ }⟩
    · rw [hPm]
      refine (mul_le_mul_right (h₃ α _ ha.1 p) _).trans ?_
      rw [← mul_assoc, ← ENNReal.coe_mul]
      exact mul_le_mul_left (ENNReal.coe_le_coe.2 ((hRle (Q * C₃) (by simp) α).trans
        (hCle R (by simp) α))) _
    · simp only [hP]
      refine ((S α).orderSize_spread_field_le (b α) (hb.tsupport_subset α) (hχt α) (h.contDiff α)
        (hKf m α) (hVs m α) hA.isSmooth hR (fun i hi hi' => (hPA α).trans (h' i hi hi'))
          (hLf m α)).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 (hCle (V m * (m.factorial * L m *
            (1 + 5 * 2 ^ m * K m) ^ m)) (by simp) α)) _)
    · simp only [hP']
      refine ((S α).orderSize_spread_fieldDeriv_le (b α) (hb.tsupport_subset α) (hχt α)
        (h.contDiff α) (hKf m α) (hVs m α) hA.isSmooth hR (fun i hi hi' => (hPA α).trans
          (h' i hi hi')) (hLf (m + 1) α) ha.isSmooth fun i hi => (hPA α).trans (h'' i hi)).trans
            (mul_le_mul_left (mul_le_mul_left (ENNReal.coe_le_coe.2 (hCle (V m * (2 ^ m *
              (m.factorial * L (m + 1) * (1 + 5 * 2 ^ m * K m) ^ (m + 1)))) (by simp) α)) _) _)
    · simp only [hP]
      exact ((S α).enorm_iteratedDeriv_spread_field_le (b α) (h.contDiff α) (hb.tsupport_subset α)
        (hχt α) (hKf 0 α 0 le_rfl) (hUs α) (hLf (m + 1) α) hA ha x).trans (mul_le_mul'
          (ENNReal.coe_le_coe.2 (hCle (U * (L (m + 1) * K 0 ^ (m + 1))) (by simp) α))
            (pow_le_pow_left' (hPA α) _))
    · simp only [hP]
      exact ((S α).enorm_gradient_iteratedDeriv_spread_field_le (b α) (h.contDiff α)
        (hb.tsupport_subset α) (hχt α) (hKf 1 α) (hVs 1 α) (hLf (m + 2) α) hA ha t x).trans
          (mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 (hCle (V 1 * (L (m + 2) * (m + 1) *
            K 1 ^ m * (1 + 10 * K 1) * (1 + K 1)) + 1) (by simp) α)) (pow_le_pow_left' (hPA α) _))
              (add_le_add (hPA α) (mul_le_mul' (hPA α) (hPA α))))
  choose C hC hB using hB
  exact ⟨P, fun α => ⟨
    { isSmoothFamily := fun {d A} hA _ => by
        simp only [hP]
        exact (S α).isSmoothFamily_spread_smul (b α) (hb.contDiff α) (hb.hasCompactSupport α)
          (hb.tsupport_subset α) (hS α) ((S α).contDiff_field (k α) (h.contDiff α) hA)
      exists_iteratedDeriv_le := fun m => ⟨_, fun A a x => (hB m α).iteratedDeriv_le x⟩
      exists_gradient_iteratedDeriv_le := fun m => ⟨_, fun A a t x =>
        (hB m α).gradient_iteratedDeriv_le t x⟩
      exists_majorant_le := ⟨_, fun a p => (hB 0 α).majorant_le p⟩ },
    fun g g' hg => funext fun x => by
      rw [hPm, hPm, (S α).dependsOn_average (b α) (hb.tsupport_subset α) (hχS α) hg], hP α⟩,
    fun m => ⟨C m, hC m, hB m⟩⟩

/-- **Tempered families of systems of loops.** -/
theorem IsTempered.exists_sliceField (h : IsTempered D S f) (hb : IsTemperedBox D b χ) :
    ∃ P : Λ → SliceField F, (∀ α, (P α).IsSmoothTerm ∧ DependsOn (P α).majorant.toFun (S α).tori ∧
      ∀ A, (P α).toFun A = (S α).spread (b α) fun p => χ α p • (S α).field (f α) (k α) A p) ∧
        ∀ m, ∃ C ∈ D, ∀ α, (P α).IsBound m (C α) := by
  obtain ⟨C, hC, h'⟩ := h.exists_core_le
  exact (h.isEstimated k).exists_sliceField hb ⟨C, hC, fun α p hp => h' α p.2 (hb.mem_core α hp)⟩

end FurtherProofs.InstantonKnot.LoopSystem
