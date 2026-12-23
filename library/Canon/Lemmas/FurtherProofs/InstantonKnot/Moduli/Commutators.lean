/-
Commutators of integrals over trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ConstantSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExactEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OperatorEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SurfaceSums

/-!
# Commutators of integrals over trajectories

Closed forms on the irreducible connections over a three-manifold have matrices, their integrals
over the trajectories.  The matrices of forms of even degree commute with the numbers of
trajectories, and with the matrices of surfaces and of a point up to boundaries.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.IsCounted.finsum_mul_integral`: closed forms.
* `FurtherProofs.InstantonKnot.SliceDatum.IsCounted.exists_integral_surfaceForm`: surfaces.
* `FurtherProofs.InstantonKnot.SliceDatum.IsCounted.exists_integral_pointForm`: points.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Function Filter Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

variable {N : SliceDatum J}

omit [J.Boundaryless] in
private theorem update_limits_inl {_ : DecidableEq (Fin 1 ⊕ Fin 1)} (s t u : N.CriticalClass)
    (i : Fin 1) : update (limits s t) (.inl i) u = limits u t := by
  funext k
  rcases k with k | k
  · obtain rfl := Subsingleton.elim k i
    exact update_self _ _ _
  · exact update_of_ne (by simp) _ _

omit [J.Boundaryless] in
private theorem update_limits_inr {_ : DecidableEq (Fin 1 ⊕ Fin 1)} (s t u : N.CriticalClass)
    (i : Fin 1) : update (limits s t) (.inr i) u = limits s u := by
  funext k
  rcases k with k | k
  · exact update_of_ne (by simp) _ _
  · obtain rfl := Subsingleton.elim k i
    exact update_self _ _ _

variable (d : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass → ZMod 2)
  (A : N.CriticalClass → N.CriticalClass → ℂ)
  (φ : (∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass) → ℂ)
  (s t : N.CriticalClass) (i : Fin 1)

omit [J.Boundaryless] in
private theorem changeSign_cylinder (x k u) :
    ((N.cylinder.changeSign (fun _ => 0) d x k u : ℤ) : ℂ) = 1 := by
  simp [QuaternionBundle.Ends.changeSign]

omit [J.Boundaryless] in
/-- Matrices act from the left on the incoming limits of a cylinder. -/
theorem act_cylinder_inl : N.cylinder.act (fun _ => 0) d (.inl i) A φ (limits s t) =
    ∑ᶠ u, A s u * φ (limits u t) :=
  finsum_congr fun (u : N.CriticalClass) => congrArg₂ (· * ·)
    ((congrArg₂ (· * ·) (changeSign_cylinder d _ (.inl i) u) (if_neg (by norm_num))).trans
      (one_mul _)) (congrArg φ (update_limits_inl s t u i))

omit [J.Boundaryless] in
/-- Matrices act from the right on the outgoing limits of a cylinder. -/
theorem act_cylinder_inr : N.cylinder.act (fun _ => 0) d (.inr i) A φ (limits s t) =
    ∑ᶠ u, φ (limits s u) * A u t :=
  finsum_congr fun (u : N.CriticalClass) => (congrArg₂ (· * ·)
    ((congrArg₂ (· * ·) (changeSign_cylinder d _ (.inr i) u) (if_pos rfl)).trans
      (one_mul _)) (congrArg φ (update_limits_inr s t u i))).trans (mul_comm _ _)

omit [J.Boundaryless] in
/-- Sums over the two ends of a cylinder. -/
theorem sum_act_cylinder (B : N.CriticalClass → N.CriticalClass → ℂ)
    {A' : ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass →
      (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass → ℂ}
    (hA : A' (.inl 0) = A) (hB : A' (.inr 0) = B) (a : Fin 1 ⊕ Fin 1 → ℂ) :
    ∑ e, a e * N.cylinder.act (fun _ => 0) d e (A' e) φ (limits s t) =
      a (.inl 0) * ∑ᶠ u, A s u * φ (limits u t) + a (.inr 0) * ∑ᶠ u, φ (limits s u) * B u t := by
  subst hA hB
  exact (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·)
    ((Fin.sum_univ_one _).trans (congrArg (a (.inl 0) * ·) (act_cylinder_inl d _ φ s t 0)))
    ((Fin.sum_univ_one _).trans (congrArg (a (.inr 0) * ·) (act_cylinder_inr d _ φ s t 0))))

variable {N : SliceDatum J} {d : N.CriticalClass → ZMod 2} {o : N.Signs}
  {n : N.CriticalClass → N.CriticalClass → ℂ} {m : ℕ}

/-- Signs on a cylinder. -/
theorem IsCounted.cylinder (h : N.IsCounted o n) (ho : IsCoherent d o)
    (hm : N.cylinder.IsRegularUpTo N.perturbation m) :
    N.cylinder.IsCounted N.perturbation m (fun _ => 0) (fun | .inl _ => d | .inr _ => d)
      (fun | .inl _ => o | .inr _ => o) o where
  isRegularUpTo := hm
  isSmoothTerm := h.isSmoothTerm
  isCoherent := ho
  exists_time_pos :=
    have : ConnectedSpace N.Slice := (hm.isMorse (.inr 0)).connectedSpace
    N.exists_time_pos

/-- **Integrals of closed forms of even degree** commute with the numbers of trajectories. -/
theorem IsCounted.finsum_mul_integral (h : N.IsCounted o n) (ho : IsCoherent d o)
    (hm : N.cylinder.IsRegularUpTo N.perturbation m) (hE' : finrank ℝ E' = 3) (hm' : m ≤ 7) {k : ℕ}
    (hk : Even k) (hkm : k + 1 ≤ m) {Ψ : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    (hΨ : N.bundle.forms.IsExtDeriv N.bundle.irreducibles Ψ 0)
    (hΨb : N.bundle.IsBasic N.bundle.irreducibles Ψ) (s t : N.CriticalClass) :
    ∑ᶠ u, n s u * SliceDatum.integral o Ψ u t = ∑ᶠ u, SliceDatum.integral o Ψ s u * n u t := by
  have hE : finrank ℝ (ℝ × E') = 4 := by rw [finrank_prod, finrank_self, hE']
  obtain ⟨c, hc, h1⟩ := (h.cylinder ho hm).exists_forall_integral_eq
    (n := fun | .inl _ => n | .inr _ => n) (Sum.rec (fun _ => h) fun _ => h) hE hE' hm' hkm
  have h2 := h1 (isIntegrand_slice hm hΨ hΨb ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ 0)
    (limits s t)
  have h3 := sum_act_cylinder (fun | .inl _ => d | .inr _ => d) n
    (fun y => N.cylinder.integral (o y) (Ψ.comap (QuaternionBundle.sliceForm id 0))) s t n
    (A' := fun | .inl _ => n | .inr _ => n) rfl rfl
    fun e => if (Sum.elim (fun _ => -1) (fun _ => 1) e : ℝ) = 1 then 1 else (-1) ^ (k + 1)
  have h5 := (mul_eq_zero.1 (h2.symm.trans (N.cylinder.integral_zero _))).resolve_left hc
  have h6 := h3.symm.trans h5
  simp only [Sum.elim_inl, Sum.elim_inr, if_true, hk.add_one.neg_one_pow, one_mul,
    show ¬((-1 : ℝ) = 1) by norm_num, if_false] at h6
  refine neg_add_eq_zero.1 ?_
  rw [← neg_one_mul]
  exact h6

/-- **Commutators of integrals** of closed forms are boundaries, if the difference of one of the
forms at late and at early times is exact. -/
theorem IsCounted.exists_integral_mul_sub (h : N.IsCounted o n) (ho : IsCoherent d o)
    (hm : N.cylinder.IsRegularUpTo N.perturbation m) (hE' : finrank ℝ E' = 3) (hm' : m ≤ 7)
    {k l : ℕ} (hk : Even k) (hl : Odd l) (hkl : k + l + 1 ≤ m)
    {Ω : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    (hΩ : N.bundle.forms.IsExtDeriv N.bundle.irreducibles Ω 0)
    (hΩb : N.bundle.IsBasic N.bundle.irreducibles Ω)
    {Ψ : ∀ e : Fin 1 ⊕ Fin 1, SectionForm (Sum.elim (fun _ => N) (fun _ => N) e).Slice
      (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (l + 1)}
    (hΨ : ∀ e, (Sum.elim (fun _ => N) (fun _ => N) e).bundle.forms.IsExtDeriv
      (Sum.elim (fun _ => N) (fun _ => N) e).bundle.irreducibles (Ψ e) 0)
    (hΨb : ∀ e, (Sum.elim (fun _ => N) (fun _ => N) e).bundle.IsBasic
      (Sum.elim (fun _ => N) (fun _ => N) e).bundle.irreducibles (Ψ e)) {a : Fin 1 ⊕ Fin 1 → ℝ}
    (ha : a (.inl 0) = -1) (ha' : a (.inr 0) = 1)
    (hβ : ∀ᶠ t : ℝ in atTop, ∃ β : SectionForm (ℝ × N.Slice) FormSpace l,
      N.bundle.cylinder.IsIntegrand (N.cylinder.solutions N.perturbation) β
        (∑ e : Fin 1 ⊕ Fin 1, a e • (Ψ e).comap (QuaternionBundle.sliceForm (N.cylinder.endAt e).map
            (Sum.elim (fun _ => -1) (fun _ => 1) e * t)))) :
    ∃ φ : N.CriticalClass → N.CriticalClass → ℂ, ∀ s t,
      ∑ᶠ u, SliceDatum.integral o Ω s u * SliceDatum.integral (N := N) o (Ψ (.inr 0)) u t -
        ∑ᶠ u, SliceDatum.integral (N := N) o (Ψ (.inl 0)) s u * SliceDatum.integral o Ω u t =
          ∑ᶠ u, n s u * φ u t + ∑ᶠ u, φ s u * n u t := by
  have hE : finrank ℝ (ℝ × E') = 4 := by rw [finrank_prod, finrank_self, hE']
  refine Exists.elim ((h.cylinder ho hm).exists_act_eq (n := fun | .inl _ => n | .inr _ => n)
    (Sum.rec (fun _ => h) fun _ => h) hE hE' hm' hk hl hkl
    (isIntegrand_slice hm hΩ hΩb ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ 0) hΨ hΨb a hβ)
    fun φ hφ => ⟨fun s t => φ (limits s t), fun s t => ?_⟩
  have h1 := sum_act_cylinder (fun | .inl _ => d | .inr _ => d)
    (SliceDatum.integral (N := N) o (Ψ (.inl 0)))
    (fun y => N.cylinder.integral (o y) (Ω.comap (QuaternionBundle.sliceForm id 0))) s t
    (SliceDatum.integral (N := N) o (Ψ (.inr 0)))
    (A' := fun e => SliceDatum.integral
      ((fun | .inl _ => o | .inr _ => o : ∀ e : Fin 1 ⊕ Fin 1,
        (Sum.elim (fun _ => N) (fun _ => N) e).Signs) e) (Ψ e)) rfl rfl fun e => a e
  have h2 := sum_act_cylinder (fun | .inl _ => d | .inr _ => d) n φ s t n
    (A' := fun | .inl _ => n | .inr _ => n) rfl rfl fun e => 1
  have h3 := h1.symm.trans (hφ (limits s t))
  simp only [one_mul] at h2
  have h4 := h3.trans h2
  rw [ha, ha', Complex.ofReal_neg, Complex.ofReal_one, one_mul, neg_one_mul, neg_add_eq_sub] at h4
  exact h4

open Classical in
/-- **The integral of the constant one** is the unit matrix. -/
theorem IsCounted.integral_one (h : N.IsCounted o n) (ho : IsCoherent d o)
    (hm : N.cylinder.IsRegularUpTo N.perturbation m) (hE' : finrank ℝ E' = 3)
    (s t : N.CriticalClass) :
    SliceDatum.integral o (.ofFunction fun _ => 1) s t = if s = t then 1 else 0 := by
  have : ConnectedSpace N.Slice := (hm.isMorse (.inr 0)).connectedSpace
  have hE : finrank ℝ (ℝ × E') = 4 := by rw [finrank_prod, finrank_self, hE']
  have h1 := (hm.of_le (by positivity)).integral_one h.isSmoothTerm hE N.exists_time_pos
    (h.isInvariant s t)
  have h2 := SliceDatum.IsCoherent.number_eq ho
    (fun b v => (hm.isMorse (.inr 0)).isRegular b.1 b.2 v) s t
  refine h1.trans ((congrArg Int.cast h2).trans ?_)
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- **Homotopic maps to the circle** have the same integrals, up to boundaries. -/
theorem IsCounted.exists_integral_surfaceForm_sub (h : N.IsCounted o n) (ho : IsCoherent d o)
    (hm : N.cylinder.IsRegularUpTo N.perturbation m) (hE' : finrank ℝ E' = 3) (hm' : m ≤ 7)
    (h2 : 2 ≤ m) {f g : N.Slice → ℂ} {θ : ℝ × N.Slice → ℂ} (hf : ContMDiff J 𝓘(ℝ, ℂ) ∞ f)
    (hf' : ∀ y, ‖f y‖ = 1) (hg : ContMDiff J 𝓘(ℝ, ℂ) ∞ g) (hg' : ∀ y, ‖g y‖ = 1)
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℂ) ∞ θ) (hθ' : ∀ p, ‖θ p‖ = 1)
    (hfθ : ∀ t < 0, ∀ y, θ (t, y) = f y) (hgθ : ∀ t > 1, ∀ y, θ (t, y) = g y) :
    ∃ φ : N.CriticalClass → N.CriticalClass → ℂ, ∀ s t,
      SliceDatum.integral o (N.surfaceForm g) s t - SliceDatum.integral o (N.surfaceForm f) s t =
        ∑ᶠ u, n s u * φ u t + ∑ᶠ u, φ s u * n u t := by
  classical
  refine Exists.elim (h.exists_integral_mul_sub ho hm hE' hm' (k := 0) (l := 1) (by decide)
    odd_one h2 (Ω := .ofFunction fun _ => 1) ?_ ?_
    (Ψ := fun e => (Sum.elim (fun _ => N) (fun _ => N) e).surfaceForm
      ((fun | .inl _ => f | .inr _ => g : ∀ e : Fin 1 ⊕ Fin 1,
        (Sum.elim (fun _ => N) (fun _ => N) e).Slice → ℂ) e))
    (Sum.rec (fun _ => isExtDeriv_surfaceForm hf hf') fun _ => isExtDeriv_surfaceForm hg hg')
    (Sum.rec (fun _ => isBasic_surfaceForm hf hf') fun _ => isBasic_surfaceForm hg hg')
    (a := Sum.elim (fun _ => -1) fun _ => 1) rfl rfl
    (hm.exists_surfacePrimitive (θ := θ) hθ hθ' (Sum.rec (fun _ => hf) fun _ => hg)
      (Sum.rec (fun _ => hf') fun _ => hg') (a := 0) ?_)) fun φ hφ => ⟨φ, fun s t => ?_⟩
  · exact MetricBundle.isExtDeriv_ofFunction fun _ _ =>
      ⟨0, contDiff_const, fun p => ⟨hasFDerivAt_const _ _, fun _ => rfl⟩⟩
  · exact ⟨fun _ _ _ _ => rfl, fun {_ _ _ i} => i.elim0⟩
  · rintro (k | k) p hp
    · exact hfθ _ (by change 0 < -1 * p.1 at hp; linarith : p.1 + -1 < 0) p.2
    · exact hgθ _ (by change 0 < 1 * p.1 at hp; linarith : p.1 + 1 > 1) p.2
  · have h3 := hφ s t
    simp only [h.integral_one ho hm hE', ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero] at h3
    rw [finsum_eq_single _ s fun u hu => if_neg hu.symm,
      finsum_eq_single _ t fun u hu => if_neg hu, if_pos rfl, if_pos rfl] at h3
    exact h3

/-- **The integrals for a null-homotopic map to the circle** are boundaries. -/
theorem IsCounted.exists_integral_surfaceForm_exp (h : N.IsCounted o n) (ho : IsCoherent d o)
    (hm : N.cylinder.IsRegularUpTo N.perturbation m) (hE' : finrank ℝ E' = 3) (hm' : m ≤ 7)
    (h2 : 2 ≤ m) {f : N.Slice → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f) :
    ∃ φ : N.CriticalClass → N.CriticalClass → ℂ, ∀ s t,
      SliceDatum.integral o (N.surfaceForm fun y => Complex.exp (f y * .I)) s t =
        ∑ᶠ u, n s u * φ u t + ∑ᶠ u, φ s u * n u t := by
  have h3 {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type _} [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} {M : Type _} [TopologicalSpace M] [ChartedSpace H M] {g : M → ℝ}
      (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => Complex.exp (g y * .I) :=
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff.comp hg
  refine Exists.elim (h.exists_integral_surfaceForm_sub ho hm hE' hm' h2 (f := fun _ => 1)
    (θ := fun p => Complex.exp ((Real.smoothTransition p.1 * f p.2 : ℝ) * .I)) contMDiff_const
    (fun _ => norm_one) (h3 hf) (fun y => Complex.norm_exp_ofReal_mul_I _)
    (h3 ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul (hf.comp contMDiff_snd)))
    (fun p => Complex.norm_exp_ofReal_mul_I _) (fun t ht y => ?_) fun t ht y => ?_)
    fun φ hφ => ⟨φ, fun s t => ?_⟩
  · simp [Real.smoothTransition.zero_of_nonpos ht.le]
  · simp [Real.smoothTransition.one_of_one_le (le_of_lt ht)]
  · rw [← hφ, N.surfaceForm_one]
    exact (sub_eq_self.2 (N.cylinder.integral_zero _)).symm

/-- **Integrals of closed forms** are additive. -/
theorem IsCounted.integral_add (h : N.IsCounted o n)
    (hm : N.cylinder.IsRegularUpTo N.perturbation m) (hE' : finrank ℝ E' = 3) (hm' : m ≤ 7) {k : ℕ}
    (hk : k ≤ m) {Ψ Ψ' : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    (hΨ : N.bundle.forms.IsExtDeriv N.bundle.irreducibles Ψ 0)
    (hΨb : N.bundle.IsBasic N.bundle.irreducibles Ψ)
    (hΨ' : N.bundle.forms.IsExtDeriv N.bundle.irreducibles Ψ' 0)
    (hΨb' : N.bundle.IsBasic N.bundle.irreducibles Ψ') (s t : N.CriticalClass) :
    SliceDatum.integral o (Ψ + Ψ') s t =
      SliceDatum.integral o Ψ s t + SliceDatum.integral o Ψ' s t := by
  have : ConnectedSpace N.Slice := (hm.isMorse (.inr 0)).connectedSpace
  have hE : finrank ℝ (ℝ × E') = 4 := by rw [finrank_prod, finrank_self, hE']
  have h3 {Ψ : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
      (hΨ : N.bundle.forms.IsExtDeriv N.bundle.irreducibles Ψ 0)
      (hΨb : N.bundle.IsBasic N.bundle.irreducibles Ψ) :
      N.cylinder.IsIntegrable (P := N.perturbation) (o (limits s t))
        (Ψ.comap (QuaternionBundle.sliceForm id 0)) :=
    (hm.of_le (by exact_mod_cast hk)).integrable_value h.isSmoothTerm hE N.exists_time_pos
      (h.isInvariant s t) (isIntegrand_slice hm hΨ hΨb ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ 0)
      (hk.trans hm') hE'
  exact (h3 hΨ hΨb).integral_add (h3 hΨ' hΨb')

/-- **The integrals for surfaces** commute with the integrals of closed forms, up to boundaries. -/
theorem IsCounted.exists_integral_surfaceForm (h : N.IsCounted o n) (ho : IsCoherent d o)
    (hm : N.cylinder.IsRegularUpTo N.perturbation m) (hE' : finrank ℝ E' = 3) (hm' : m ≤ 7) {k : ℕ}
    (hk : Even k) (hkm : k + 2 ≤ m) {Ω : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    (hΩ : N.bundle.forms.IsExtDeriv N.bundle.irreducibles Ω 0)
    (hΩb : N.bundle.IsBasic N.bundle.irreducibles Ω) {f : N.Slice → ℂ}
    (hf : ContMDiff J 𝓘(ℝ, ℂ) ∞ f) (hf' : ∀ y, ‖f y‖ = 1) :
    ∃ φ : N.CriticalClass → N.CriticalClass → ℂ, ∀ s t,
      ∑ᶠ u, SliceDatum.integral o Ω s u * SliceDatum.integral o (N.surfaceForm f) u t -
        ∑ᶠ u, SliceDatum.integral o (N.surfaceForm f) s u * SliceDatum.integral o Ω u t =
          ∑ᶠ u, n s u * φ u t + ∑ᶠ u, φ s u * n u t :=
  h.exists_integral_mul_sub ho hm hE' hm' hk odd_one hkm hΩ hΩb
    (Ψ := fun e => (Sum.elim (fun _ => N) (fun _ => N) e).surfaceForm
      ((fun | .inl _ => f | .inr _ => f : ∀ e : Fin 1 ⊕ Fin 1,
        (Sum.elim (fun _ => N) (fun _ => N) e).Slice → ℂ) e))
    (Sum.rec (fun _ => isExtDeriv_surfaceForm hf hf') fun _ => isExtDeriv_surfaceForm hf hf')
    (Sum.rec (fun _ => isBasic_surfaceForm hf hf') fun _ => isBasic_surfaceForm hf hf')
    (a := Sum.elim (fun _ => -1) fun _ => 1) rfl rfl
    (hm.exists_surfacePrimitive (θ := fun p : ℝ × N.Slice => f p.2)
      (hf.comp contMDiff_snd) (fun p => hf' p.2) (Sum.rec (fun _ => hf) fun _ => hf)
      (Sum.rec (fun _ => hf') fun _ => hf') (a := 0) (Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl))

/-- **The integrals for points** commute with the integrals of closed forms, up to boundaries. -/
theorem IsCounted.exists_integral_pointForm (h : N.IsCounted o n) (ho : IsCoherent d o)
    (hm : N.cylinder.IsRegularUpTo N.perturbation m) (hE' : finrank ℝ E' = 3) (hm' : m ≤ 7) {k : ℕ}
    (hk : Even k) (hkm : k + 4 ≤ m) {Ω : SectionForm N.Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) k}
    (hΩ : N.bundle.forms.IsExtDeriv N.bundle.irreducibles Ω 0)
    (hΩb : N.bundle.IsBasic N.bundle.irreducibles Ω) :
    ∃ φ : N.CriticalClass → N.CriticalClass → ℂ, ∀ s t,
      ∑ᶠ u, SliceDatum.integral o Ω s u * SliceDatum.integral o N.pointForm u t -
        ∑ᶠ u, SliceDatum.integral o N.pointForm s u * SliceDatum.integral o Ω u t =
          ∑ᶠ u, n s u * φ u t + ∑ᶠ u, φ s u * n u t := by
  have : ConnectedSpace N.Slice := (hm.isMorse (.inr 0)).connectedSpace
  have h8 := isExtDeriv_pointForm (N := N)
  have h9 := isBasic_pointForm (N := N)
  obtain ⟨y⟩ := (inferInstance : Nonempty N.Slice)
  refine h.exists_integral_mul_sub ho hm hE' hm' hk (l := 3) (by decide) hkm hΩ hΩb
    (Ψ := fun e => (Sum.elim (fun _ => N) (fun _ => N) e).pointForm)
    (Sum.rec (fun _ => h8) fun _ => h8) (Sum.rec (fun _ => h9) fun _ => h9)
    (a := Pi.single (.inr 0) 1 - Pi.single (.inl 0) 1) ?_ ?_
    (hm.exists_pointPrimitive (x := (2, y)) (y := (-2, y)) ?_ ?_ ?_)
  · rw [Pi.sub_apply, Pi.single_eq_of_ne Sum.inl_ne_inr, Pi.single_eq_same, zero_sub]
  · rw [Pi.sub_apply, Pi.single_eq_of_ne Sum.inr_ne_inl, Pi.single_eq_same, sub_zero]
  · exact (N.frame.mem_target_cylinderEnd (ε := 1) (by norm_num) (2, y)).2 (by norm_num)
  · exact (N.frame.mem_target_cylinderEnd (ε := -1) (by norm_num) (-2, y)).2 (by norm_num)
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

end FurtherProofs.InstantonKnot.SliceDatum
