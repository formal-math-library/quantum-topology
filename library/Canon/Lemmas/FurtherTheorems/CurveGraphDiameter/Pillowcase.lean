/-
The pillowcase: the sphere as the torus modulo the inversion, covered by the plane.
-/
import Canon.Lemmas.BranchedCover.EvenlyCovered
import Canon.Lemmas.BranchedCover.Models
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.FibreChart
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.HalfTranslation
import Canon.Lemmas.Surface.BirmanHilden.Descent
import Canon.Lemmas.Surface.SphereType
import Canon.Lemmas.Surface.TorusEigenFoliation
import Canon.Lemmas.Surface.TorusInvolution
import Canon.Lemmas.Topology.SphereMappingClass.Model

/-!
# The pillowcase

The torus modulo the inversion is a sphere.  The plane covers it with half turns at the four points
of order at most two, and the linear maps of the torus descend to it.

## Main results

* `FurtherTheorems.CurveGraphDiameter.exists_pillowcase`: the quotient map onto the sphere.
* `FurtherTheorems.CurveGraphDiameter.isHalfTranslationCover_pillowcase`: the covering by the plane.
* `FurtherTheorems.CurveGraphDiameter.exists_homeomorph_pillowcase`: linear maps on the sphere.
-/

open Complex Filter Function Metric Set Topology

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

/-- A quotient map of the torus onto the sphere with the pairs `{a, a⁻¹}` as fibres. -/
theorem exists_pillowcase : ∃ Q : Circle × Circle → OnePoint ℂ, IsQuotientMap Q ∧
    ∀ a b, Q a = Q b ↔ b = a ∨ b = a⁻¹ := by
  let s : Setoid (Circle × Circle) :=
    { r := fun a b => b = a ∨ b = a⁻¹
      iseqv := ⟨fun _ => Or.inl rfl, by rintro a b (rfl | rfl) <;> simp, by
        rintro a b c (rfl | rfl) (rfl | rfl) <;> simp⟩ }
  have hq : IsQuotientMap (Quotient.mk s) := isQuotientMap_quot_mk
  have hker : ∀ a b, Quotient.mk s a = Quotient.mk s b ↔ b = a ∨ b = a⁻¹ := fun a b =>
    Quotient.eq
  have ho : IsOpenQuotientMap (Quotient.mk s) := ⟨hq.surjective, hq.continuous,
    isOpenMap_of_involution hq continuous_inv inv_inv hker⟩
  have : T2Space (Quotient s) := by
    rw [t2Space_iff_of_isOpenQuotientMap ho]
    simp only [hker]
    exact (isClosed_eq continuous_snd continuous_fst).union
      (isClosed_eq continuous_snd continuous_fst.inv)
  obtain ⟨e⟩ := (Surface.isOfType_sphere_of_inversion hq hker).nonempty_homeomorph_sphere
  obtain ⟨e', -⟩ := SphereMappingClass.exists_homeomorph_sphere_onePoint
  exact ⟨fun a => e' (e (Quotient.mk s a)), (e.trans e').isQuotientMap.comp hq, fun a b => by
    rw [e'.injective.eq_iff, e.injective.eq_iff, hker]⟩

variable {Q : Circle × Circle → OnePoint ℂ} {L : ℂ ≃ₜ ℂ}

/-- **The plane covers the pillowcase.**  In linear coordinates `L` of the plane, the plane covers
the torus modulo the inversion with half turns over the points of order at most two. -/
theorem isHalfTranslationCover_pillowcase (hQ : IsQuotientMap Q)
    (hker : ∀ a b, Q a = Q b ↔ b = a ∨ b = a⁻¹) (hL : ∀ a b, L (a + b) = L a + L b) :
    IsHalfTranslationCover (fun z => Q (Torus.planeCover (L.symm z))) (Q '' {a | a⁻¹ = a}) := by
  set P : ℂ → Circle × Circle := fun z => Torus.planeCover (L.symm z)
  have hL' : ∀ a b, L.symm (a + b) = L.symm a + L.symm b := fun a b =>
    L.injective (by simp [hL])
  have hP : IsLocalHomeomorph P := Torus.isLocalHomeomorph_planeCover.comp L.symm.isLocalHomeomorph
  have hadd : ∀ z w, P (z + w) = P z * P w := fun z w => by
    simp [P, hL', Torus.planeCover, Circle.exp_add]
  have h0 : P 0 = 1 := by simpa using hadd 0 0
  have hneg : ∀ z, P (-z) = (P z)⁻¹ := fun z =>
    eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, h0])
  have hQo : IsOpenMap Q := isOpenMap_of_involution hQ continuous_inv inv_inv hker
  refine ⟨hQ.surjective.comp (Torus.surjective_planeCover.comp L.symm.surjective),
    fun z w h => ?_, fun z₀ => ?_⟩
  · rcases (hker _ _).1 h with h | h
    · refine ⟨1, w - z, by simp, fun v => congrArg Q ?_⟩
      change P _ = P _
      rw [Units.val_one, Int.cast_one, one_mul, hadd, sub_eq_add_neg, hadd, hneg]
      rw [show P w = P z from h, mul_inv_cancel, mul_one]
    · refine ⟨-1, w + z, by simp, fun v => ((hker _ _).2 (Or.inr ?_)).symm⟩
      change P _ = (P _)⁻¹
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, hadd, hadd, hneg]
      rw [show P w = (P z)⁻¹ from h, inv_mul_cancel, mul_one]
  obtain ⟨e, hze, he⟩ := hP z₀
  have hQP : IsOpenMap fun z => Q (P z) := hQo.comp hP.isOpenMap
  have hQPc : Continuous fun z => Q (P z) := hQ.continuous.comp hP.continuous
  by_cases hc : (P z₀)⁻¹ = P z₀
  · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 e.open_source z₀ hze
    have hinj : ∀ a ∈ ball z₀ r, ∀ b ∈ ball z₀ r, P a = P b → a = b := fun a ha b hb' h =>
      e.injOn (hb ha) (hb hb') (by rw [← he]; exact h)
    obtain ⟨k, hks, -, hk⟩ := exists_openPartialHomeomorph_of_fibres hQPc hQP
      (s := fun z => (z - z₀) ^ 2) (by fun_prop)
      (BranchedCover.isOpenMap_sq.comp (Homeomorph.subRight z₀).isOpenMap)
      (isOpen_ball (x := z₀) (ε := r)) fun a ha b hb => by
        have h1 : (P a)⁻¹ = P (z₀ + z₀ + -a) := by
          rw [hadd, hadd, hneg, ← hc]
          nth_rw 2 [hc]
          rw [inv_mul_cancel, one_mul]
        have h2 : z₀ + z₀ + -a ∈ ball z₀ r := by
          rw [mem_ball, dist_eq_norm] at ha ⊢
          rwa [← norm_neg, show -(z₀ + z₀ + -a - z₀) = a - z₀ by ring]
        rw [hker, sq_eq_sq_iff_eq_or_eq_neg, h1]
        refine or_congr ⟨fun h => by rw [hinj b hb a ha h], fun h => by rw [sub_left_inj.1 h]⟩
          ⟨fun h => ?_, fun h => ?_⟩
        · rw [hinj b hb _ h2 h]; ring
        · congr 1
          linear_combination h
    exact ⟨r, k, 2, hr, hks, hk, Or.inl ⟨⟨_, hc, rfl⟩, rfl⟩⟩
  · obtain ⟨u, v, hu, hv, hzu, hzv, huv⟩ := t2_separation hc
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ((e.open_source.inter
      ((hv.preimage hP.continuous).inter (hu.preimage hP.continuous.inv)))) z₀ ⟨hze, hzv, hzu⟩
    obtain ⟨k, hks, -, hk⟩ := exists_openPartialHomeomorph_of_fibres hQPc hQP
      (s := fun z => (z - z₀) ^ 1) (by fun_prop)
      (by simpa using (Homeomorph.subRight z₀).isOpenMap)
      (isOpen_ball (x := z₀) (ε := r)) fun a ha b hb' => by
        rw [hker, pow_one, pow_one, sub_left_inj]
        refine ⟨fun h => ?_, fun h => Or.inl (by rw [h])⟩
        rcases h with h | h
        · exact e.injOn (hb ha).1 (hb hb').1 (by rw [← he]; exact h.symm)
        · exact absurd (hb hb').2.1 (disjoint_left.1 huv (show P b ∈ u from h ▸ (hb ha).2.2))
    refine ⟨r, k, 1, hr, hks, hk, Or.inr ⟨?_, rfl⟩⟩
    rintro ⟨a, ha, h⟩
    rcases (hker _ _).1 h with h | h
    · exact hc (by rw [show P z₀ = a from h]; exact ha)
    · exact hc (by rw [show P z₀ = a⁻¹ from h, inv_inv]; exact ha.symm)

/-- A matrix of determinant one acts on the pillowcase. -/
theorem exists_homeomorph_pillowcase (hQ : IsQuotientMap Q)
    (hker : ∀ a b, Q a = Q b ↔ b = a ∨ b = a⁻¹) {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = 1) :
    ∃ ψ : OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ a, ψ (Q a) = Q (Torus.monomialMap A a) := by
  let h : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := Torus.monomialMap A
      invFun := Torus.monomialMap A.adjugate
      left_inv := fun a => by
        rw [← ContinuousMap.comp_apply, ← Torus.monomialMap_mul, Matrix.adjugate_mul, hA, one_smul,
          Torus.monomialMap_one, ContinuousMap.id_apply]
      right_inv := fun a => by
        rw [← ContinuousMap.comp_apply, ← Torus.monomialMap_mul, Matrix.mul_adjugate, hA, one_smul,
          Torus.monomialMap_one, ContinuousMap.id_apply]
      continuous_toFun := map_continuous _
      continuous_invFun := map_continuous _ }
  have hinv : ∀ a, h a⁻¹ = (h a)⁻¹ := fun a => by
    show Torus.monomialMap A a⁻¹ = (Torus.monomialMap A a)⁻¹
    simp [Torus.monomialMap_apply, mul_comm]
  exact Surface.BirmanHilden.exists_descend hQ.continuous hQ.surjective hker h hinv

/-- **Anosov maps of the pillowcase with many fixed points.**  For every `K` some stretching map of
the pillowcase fixes the cone points and at least `K` points in all. -/
theorem exists_pillowcase_stretch (K : ℕ) :
    ∃ (π : ℂ → OnePoint ℂ) (C F : Set (OnePoint ℂ)) (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ) (c : ℝ)
      (σ τ : ℤˣ), IsHalfTranslationCover π C ∧ 1 < c ∧
        (∀ z, ψ (π z) = π ⟨(σ : ℤ) * c * z.re, (τ : ℤ) * c⁻¹ * z.im⟩) ∧ C ⊆ F ∧ C.ncard ≤ 4 ∧
          F.Finite ∧ K ≤ F.ncard ∧ ∀ y ∈ F, ψ y = y := by
  obtain ⟨Q, hQ, hker⟩ := exists_pillowcase
  let N : ℕ := 2 * (K + 1)
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![1 + N ^ 2, N; N, 1]
  have hA : A.det = 1 := by
    simp [A, Matrix.det_fin_two]
    ring
  have htr : 2 < |A.trace| := by
    have h : A.trace = 2 + (N : ℤ) ^ 2 := by
      rw [Matrix.trace_fin_two]
      simp [A]
      ring
    rw [h, abs_of_pos (by positivity), lt_add_iff_pos_right]
    positivity
  obtain ⟨L, c, σ, τ, hL, hc, hLA⟩ := Torus.exists_eigenCoordinates (Or.inl ⟨hA, htr⟩)
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_pillowcase hQ hker hA
  have hfix : ∀ a : Circle × Circle, a ^ N = 1 → ψ (Q a) = Q a := fun a ha => by
    have h1 : a.1 ^ N = 1 := congrArg Prod.fst ha
    have h2 : a.2 ^ N = 1 := congrArg Prod.snd ha
    rw [hψ, Torus.monomialMap_apply]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [A, zpow_add, sq, zpow_mul, h1, h2]
  -- the points of order at most two
  have hinv : ∀ u : Circle, u⁻¹ = u → u = 1 ∨ u = -1 := fun u hu => by
    have h : (u : ℂ) * u = 1 := by
      rw [← Circle.coe_mul]
      nth_rw 1 [← hu]
      rw [inv_mul_cancel, Circle.coe_one]
    exact (mul_self_eq_one_iff.1 h).imp (fun h => Circle.ext h) fun h => Circle.ext (by simp [h])
  have hC : {a : Circle × Circle | a⁻¹ = a} ⊆ ({1, -1} : Set Circle) ×ˢ ({1, -1} : Set Circle) :=
    fun a ha => ⟨hinv _ (congrArg Prod.fst ha), hinv _ (congrArg Prod.snd ha)⟩
  have hCf : (({1, -1} : Set Circle) ×ˢ ({1, -1} : Set Circle)).Finite :=
    (toFinite _).prod (toFinite _)
  -- further fixed points
  let f : Fin K → OnePoint ℂ := fun j => Q (Circle.exp (Real.pi * j / (K + 1)), 1)
  have hf : Injective f := fun i j hij => by
    have hre : ∀ t : ℝ, (Circle.exp t : ℂ).re = Real.cos t := fun t => by
      rw [Circle.coe_exp, exp_ofReal_mul_I_re]
    have hcos : Real.cos (Real.pi * i / (K + 1)) = Real.cos (Real.pi * j / (K + 1)) := by
      rw [← hre, ← hre]
      rcases (hker _ _).1 hij with h | h
      · exact congrArg (fun a : Circle × Circle => (a.1 : ℂ).re) h.symm
      · rw [show Circle.exp (Real.pi * j / (K + 1)) = (Circle.exp (Real.pi * i / (K + 1)))⁻¹ from
          congrArg Prod.fst h, Circle.coe_inv_eq_conj, conj_re]
    have hmem : ∀ k : Fin K, Real.pi * k / (K + 1) ∈ Icc 0 Real.pi := fun k => by
      have hk : (k : ℝ) ≤ K + 1 := by exact_mod_cast k.2.le.trans K.le_succ
      refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
      exact mul_le_mul_of_nonneg_left hk Real.pi_pos.le
    have h := Real.injOn_cos (hmem i) (hmem j) hcos
    have hK : (K : ℝ) + 1 ≠ 0 := by positivity
    rw [div_left_inj' hK, mul_right_inj' Real.pi_ne_zero] at h
    exact Fin.ext (by exact_mod_cast h)
  have hFf : (Q '' {a | a⁻¹ = a} ∪ range f).Finite :=
    ((hCf.subset hC).image Q).union (finite_range f)
  refine ⟨_, _, Q '' {a | a⁻¹ = a} ∪ range f, ψ, c, σ, τ,
    isHalfTranslationCover_pillowcase hQ hker hL, hc, fun z => ?_, subset_union_left, ?_, hFf,
    ?_, ?_⟩
  · have h := hLA (L.symm z)
    rw [L.apply_symm_apply] at h
    rw [hψ, ← Torus.planeCover_planeAct, ← h, L.symm_apply_apply]
  · refine (ncard_image_le (hCf.subset hC)).trans ((ncard_le_ncard hC hCf).trans ?_)
    have h : ({1, -1} : Set Circle).ncard ≤ 2 :=
      (ncard_insert_le _ _).trans (by rw [ncard_singleton])
    rw [ncard_prod]
    exact Nat.mul_le_mul h h
  · calc K = (range f).ncard := by rw [ncard_range_of_injective hf, Nat.card_fin]
      _ ≤ _ := ncard_le_ncard subset_union_right hFf
  · rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · refine hfix a ?_
      have h : a ^ 2 = 1 := by
        rw [sq]
        nth_rw 1 [← show a⁻¹ = a from ha]
        exact inv_mul_cancel a
      rw [pow_mul, h, one_pow]
    · refine hfix _ (Prod.ext ?_ (one_pow N))
      show Circle.exp (Real.pi * j / (K + 1)) ^ N = 1
      rw [← Circle.exp_natCast_mul, ← Circle.exp_int_mul_two_pi j]
      congr 1
      simp only [N]
      push_cast
      field_simp

end FurtherTheorems.CurveGraphDiameter

end
