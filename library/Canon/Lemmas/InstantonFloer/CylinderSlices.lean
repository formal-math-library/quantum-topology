/-
The slices of the cylinder over a link as a cobordism.
-/
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.InstantonFloer.ProductCobordism

/-!
# The cylinder with its ends at any times

The cylinder over a link with an arc, with an orbifold metric that joins the metrics of two
auxiliary data, satisfies the conditions on the data of a cobordism with cylindrical ends.

## Main results

* `SingularInstanton.IsOrbifoldMetric.warped`: orbifold metrics `dt² + r G` on the cylinder.
* `exists_cylinder_slices`: the conditions on the slices.
-/

open SingularInstanton
open scoped ContDiff Quaternion

namespace Supplements.InstantonFamilies

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- An orbifold metric of a link whose size changes is an orbifold metric of the cylinder. -/
theorem _root_.SingularInstanton.IsOrbifoldMetric.warped {G : Gram} (h : IsOrbifoldMetric Γ G)
    {r : ℝ → ℍ[ℝ] → ℝ} (hr : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => r p.1 p.2) (h0 : ∀ t x, 0 < r t x) :
    IsOrbifoldMetricAlong Γ.linkCylinder fun t x => productGram (r t x • G x) := by
  obtain ⟨ζ, hζ, hsym, Q, hQ, hhom, hgram, hpos⟩ := h
  have hsd (t : ℝ) (x : ℍ[ℝ]) (c : Fin 4 → ℝ) : surfaceDeriv (fun _ : ℝ => ζ) (t, x) c =
      ∑ a, c a.succ • frameDeriv a ζ x := by simp [surfaceDeriv]
  refine ⟨fun t x hx hS => ?_, fun t₀ x₀ _ => ⟨Set.univ, fun _ => ζ, fun p => p.2.1 ^ 2 +
    r p.1.1 p.1.2.1 * Q ((p.1.2.1, p.1.2.2), (p.2.2.1, p.2.2.2)), trivial,
    ArcLink.isSurfaceFunctionOn_linkCylinder hζ, ?_, fun p ξ s => ?_, ?_, ?_⟩⟩
  · have hz := hsym x hx fun e => hS ((hζ.2.1 x hx).1 e)
    refine Matrix.ext fun μ ν => ?_
    refine Fin.cases (Fin.cases rfl (fun k => ?_) ν) (fun k => Fin.cases ?_ (fun l => ?_) ν) μ
    · simp [productGram]
    · simp [productGram]
    · simp [productGram, hz.apply k l]
  · exact ((contDiff_fst.comp contDiff_snd).pow 2).add ((hr.comp (contDiff_fst.fst.prodMk
      contDiff_fst.snd.fst)).mul (hQ.comp ((contDiff_fst.snd.fst.prodMk contDiff_fst.snd.snd).prodMk
        (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd))))
  · change (s • ξ).1 ^ 2 + _ * Q ((p.2.1, p.2.2), s • (ξ.2.1, ξ.2.2)) = _
    rw [hhom, Prod.smul_fst, smul_eq_mul]
    ring
  · rintro t x w ⟨hx, -, hw⟩ hw0 c
    change _ = c 0 ^ 2 + r t x * Q ((x, w), (∑ k : Fin 3, c k.succ • (x * imUnit k),
      surfaceDeriv (fun _ : ℝ => ζ) (t, x) c / (2 * w)))
    rw [hsd, ← hgram x w hx hw hw0 fun a => c a.succ]
    simp [Fin.sum_univ_succ (n := 3), productGram, sq, Finset.mul_sum, mul_assoc]
  · rintro t x w ⟨hx, -, hw⟩ c z hz hne
    change 0 < c 0 ^ 2 + r t x * Q ((x, w), (∑ k : Fin 3, c k.succ • (x * imUnit k), z))
    by_cases hc : (fun a => c a.succ) ≠ (0 : Fin 3 → ℝ) ∨ z ≠ 0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (h0 t x)
        (hpos x w hx hw (fun a => c a.succ) z (hsd t x c ▸ hz) hc))
    · rw [not_or, not_not, not_not] at hc
      have hc0 : c 0 ≠ 0 := fun e0 => hne.elim
        (fun h1 => h1 (funext fun μ => Fin.cases e0 (fun a => congrFun hc.1 a) μ)) fun h1 => h1 hc.2
      have h1 : (∑ k : Fin 3, c k.succ • (x * imUnit k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [show c k.succ = 0 from congrFun hc.1 k, zero_smul]
      have h2 : Q ((x, w), (0 : ℍ[ℝ] × ℂ)) = 0 := by simpa using hhom (x, w) 0 0
      rw [h1, hc.2, show Q ((x, w), (0, 0)) = 0 from h2, mul_zero, add_zero]
      positivity

/-- **The cylinder** over a link, with its two ends at any times: the perturbations of the ends are
switched on from half a unit to one unit of time into each end.  Between the ends the orbifold
metric is arbitrary. -/
theorem exists_cylinder_slices (a₁ a₀ : AuxData Γ M) {s₁ s₀ : ℝ} (h : s₁ < s₀) {G : Gram4}
    (hG : IsOrbifoldMetricAlong Γ.linkCylinder G)
    (h₁ : ∀ t, t ≤ s₁ → G t = fun x => productGram (a₁.metric x))
    (h₀ : ∀ t, s₀ ≤ t → G t = fun x => productGram (a₀.metric x)) :
    let P (t : ℝ) (B : Form) : Form := endCutoff (s₁ - t) •
        starTwo a₁.metric (variation Γ.complement a₁.perturbation B) +
      endCutoff (t - s₀) • starTwo a₀.metric (variation Γ.complement a₀.perturbation B)
    let IsSlice (a : AuxData Γ M) (f : Form → ℝ) (s t : ℝ) (R : Set (ℝ × ℍ[ℝ])) : Prop :=
      Prod.mk t ⁻¹' Γ.linkCylinder = {x | ∃ i θ, x = toQuaternion (Γ.link i θ)} ∧
        Prod.mk t ⁻¹' R = {x | ∃ r ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (Γ.arcCoe r)} ∧
        ∀ x ∈ Γ.complement, (G t x = productGram (a.metric x) ∧ (0 : ℍ[ℝ]) = 0 ∧
          ∀ k, M k x = M k x) ∧ ∀ B k, P t B k x = starTwo a.metric
            (endCutoff s • variation Γ.complement a.perturbation B +
              endBump s • variation Γ.complement f B) k x
    ∃ (R : Set (ℝ × ℍ[ℝ])) (f₁ f₀ : Form → ℝ),
      (s₁ < s₀ ∧ (fun _ => Γ.complement) = sliceComplement Γ.linkCylinder R) ∧
      (IsSurface Γ.linkCylinder ∧ IsSheet Γ.linkCylinder R ∧
        IsSingularModelAlong Γ.linkCylinder R (fun _ => (0, M)) ∧
          IsOrbifoldMetricAlong Γ.linkCylinder G) ∧
      (IsHolonomyPerturbation Γ.complement a₁.metric M f₁ ∧
        IsHolonomyPerturbation Γ.complement a₀.metric M f₀) ∧
      ∀ t, (t ≤ s₁ → IsSlice a₁ f₁ (s₁ - t) t R) ∧ (s₀ ≤ t → IsSlice a₀ f₀ (t - s₀) t R) ∧
        (s₁ < t → t < s₀ → ∀ B k, ∀ x ∈ Γ.complement, P t B k x = 0) := by
  intro P IsSlice
  obtain ⟨ζ, hζ, -⟩ := a₁.isAdmissible.2.2.1
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hf := isHolonomyPerturbation_zero_of_isOpen hU Γ.complement_eq_inter
  have hc {s : ℝ} (hs : s ≤ 0) : endCutoff s = 0 := Real.smoothTransition.zero_of_nonpos
    (by linarith)
  have hQ (a : AuxData Γ M) (r s : ℝ) (B : Form) :
      r • starTwo a.metric (variation Γ.complement a.perturbation B) =
        starTwo a.metric (r • variation Γ.complement a.perturbation B +
          s • variation Γ.complement (fun _ => 0) B) := by
    rw [variation_const hU Γ.complement_eq_inter]
    funext k x
    simp [starTwo, Finset.smul_sum, smul_comm r]
  refine ⟨Γ.arcCylinder, _, _, ⟨h, funext fun t => (Γ.sliceComplement_cylinder t).symm⟩,
    ⟨ArcLink.isSurface_linkCylinder hζ, Γ.isSheet_arcCylinder,
      a₁.isAdmissible.2.2.2.2.2.1.cylinder hζ, hG⟩, ⟨hf a₁.metric M, hf a₀.metric M⟩, fun t =>
    ⟨fun ht => ⟨rfl, rfl, fun x hx =>
      ⟨⟨congrFun (h₁ t ht) x, rfl, fun _ => rfl⟩, fun B k => ?_⟩⟩,
    fun ht => ⟨rfl, rfl, fun x hx =>
      ⟨⟨congrFun (h₀ t ht) x, rfl, fun _ => rfl⟩, fun B k => ?_⟩⟩,
    fun h1 h2 B k x hx => ?_⟩⟩
  · dsimp only [P]
    rw [hc (s := t - s₀) (by linarith), zero_smul, add_zero, hQ]
  · dsimp only [P]
    rw [hc (s := s₁ - t) (by linarith), zero_smul, zero_add, hQ]
  · dsimp only [P]
    rw [hc (s := t - s₀) (by linarith), hc (s := s₁ - t) (by linarith), zero_smul, zero_smul,
      add_zero]
    rfl

end Supplements.InstantonFamilies
