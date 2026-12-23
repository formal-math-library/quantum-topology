/-
Families of metrics over the cylinder over a link.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.InstantonFloer.ClosedBalls
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.InstantonFloer.ProductCobordism

/-!
# The cylinder as a family

The cylinder over a link, with metrics and perturbations that move with pieces in balls, is a family
of cobordisms from the link to itself, where the auxiliary data of the two ends may differ.

## Main results

* `SingularInstanton.IsOrbifoldMetric.warped`: orbifold metrics `dt² + r G` on the cylinder.
* `SingularInstanton.AuxData.isSingularCobordism_cylinder`: the cylinder with its ends at any two
  times and any orbifold metric between them.
* `SingularInstanton.AuxData.cylinderCobordism`: the data of this cobordism.
* `SingularInstanton.AuxData.isFamilyBetween_cylinder`
* `SingularInstanton.AuxData.isRegularModuli_cylinder`,
  `SingularInstanton.AuxData.isRegularModuli_unperturbed`: the moduli spaces if there are no
  critical points.
-/

open SingularInstanton TranslationFamily Supplements.InstantonFamilies
open scoped ContDiff Quaternion

noncomputable section

namespace SingularInstanton

/-- A connection that does not depend on the time and has no `dt` component is not changed by
pushing forward. -/
theorem TranslationFamily.slide_static (h : ℍ[ℝ] → ℝ) (B : Form) :
    slide h (fun _ => (0, B)) = fun _ => (0, B) := by
  funext t
  refine Prod.ext rfl (funext fun k => funext fun x => ?_)
  simp [slide]

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- The time has no critical points on the cylinder over a link. -/
theorem not_isTimeCritical_linkCylinder (p : ℝ × ℍ[ℝ]) : ¬IsTimeCritical Γ.linkCylinder p :=
  fun ⟨hp, h⟩ => one_ne_zero (h (fun s => (p.1 + s, p.2)) (1, 0) (by simp) (fun _ => hp)
    (((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const _ _)))

/-- An orbifold metric of a link whose size changes is an orbifold metric of the cylinder. -/
theorem IsOrbifoldMetric.warped {G : Gram} (h : IsOrbifoldMetric Γ G) {r : ℝ → ℍ[ℝ] → ℝ}
    (hr : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => r p.1 p.2) (h0 : ∀ t x, 0 < r t x) :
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

namespace AuxData

variable (a₁ a₀ : AuxData Γ M)

/-- **The cylinder** over a link, with its two ends at any times: the perturbations of the ends are
switched on from half a unit to one unit of time into each end.  Between the ends the orbifold
metric is arbitrary. -/
theorem isSingularCobordism_cylinder {s₁ s₀ : ℝ} (h : s₁ < s₀) {G : Gram4}
    (hG : IsOrbifoldMetricAlong Γ.linkCylinder G)
    (h₁ : ∀ t, t ≤ s₁ → G t = fun x => productGram (a₁.metric x))
    (h₀ : ∀ t, s₀ ≤ t → G t = fun x => productGram (a₀.metric x)) :
    IsSingularCobordism (fun _ => Γ.complement) G
      (fun t B => endCutoff (s₁ - t) •
          starTwo a₁.metric (variation Γ.complement a₁.perturbation B) +
        endCutoff (t - s₀) • starTwo a₀.metric (variation Γ.complement a₀.perturbation B))
      (fun _ => (0, M)) Γ.linkCylinder s₁ s₀ a₁ a₀ := by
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
  · dsimp only
    rw [hc (s := t - s₀) (by linarith), zero_smul, add_zero, hQ]
  · dsimp only
    rw [hc (s := s₁ - t) (by linarith), zero_smul, zero_add, hQ]
  · dsimp only
    rw [hc (s := t - s₀) (by linarith), hc (s := s₁ - t) (by linarith), zero_smul, zero_smul,
      add_zero]
    rfl

/-- The cylinder over a link between different auxiliary data, for an orbifold metric that joins
their metrics and for secondary perturbations `p₁` and `p₀`. -/
def cylinderCobordism {G : Gram4} (hG : IsOrbifoldMetricAlong Γ.linkCylinder G)
    (h₁ : ∀ t, t ≤ 0 → G t = fun x => productGram (a₁.metric x))
    (h₀ : ∀ t, 1 ≤ t → G t = fun x => productGram (a₀.metric x)) {p₁ p₀ : Form → ℝ}
    (hp₁ : IsHolonomyPerturbation Γ.complement a₁.metric M p₁)
    (hp₀ : IsHolonomyPerturbation Γ.complement a₀.metric M p₀) :
    CobordismData Γ.linkCylinder a₁ a₀ :=
  { a₁.productCobordism with
    metric := G
    secondary₁ := p₁
    secondary₀ := p₀
    isOrbifoldMetricAlong := hG
    metric_ends := ⟨fun t ht x _ _ => congrFun (h₁ t ht) x, fun t ht x _ _ => congrFun (h₀ t ht) x⟩
    isHolonomyPerturbation₁ := hp₁
    isHolonomyPerturbation₀ := hp₀ }

variable {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty) {G : (Fin N → ℝ) → Gram4}
  {P : (Fin N → ℝ) → ℝ → Form → Form}
  (hG : ∀ τ, IsOrbifoldMetricAlong Γ.linkCylinder (G τ))
  (h₁ : ∀ τ t, t ≤ lower I hI τ → G τ t = fun x => productGram (a₁.metric x))
  (h₀ : ∀ τ t, upper I hI τ ≤ t → G τ t = fun x => productGram (a₀.metric x))
  (hB : ∃ B : Fin N → Set ℍ[ℝ], (∀ i ∈ I, IsClosedBall (B i)) ∧
    (I : Set (Fin N)).PairwiseDisjoint B ∧ IsProductOutsidePieces B I Γ.linkCylinder (G 0) ∧
      ∀ τ t, ∀ x ∈ Γ.complement, G τ t x = movedGram B I (G 0) τ t x)
  (hP : ∀ τ t, (t ∈ Set.Ioo (lower I hI τ) (upper I hI τ) ∧
      ∀ B k, ∀ x ∈ Γ.complement, P τ t B k x = 0) ∨
    ∃ (b : AuxData Γ M) (f : Form → ℝ), (G τ t = fun x => productGram (b.metric x)) ∧
      IsHolonomyPerturbation Γ.complement b.metric M f ∧
      (t ≤ lower I hI τ - 1 → f = a₁.perturbation) ∧
      (upper I hI τ + 1 ≤ t → f = a₀.perturbation) ∧
      ∀ B k, ∀ x ∈ Γ.complement, P τ t B k x = starTwo b.metric (variation Γ.complement f B) k x)
  (hm : ∀ τ c t b k, ∀ x ∈ Γ.complement, P (translate I c τ) (t + c) b k x = P τ t b k x)
  (hs : ∀ τ t, IsSmoothTermAt (fun _ _ => Γ.complement) G P τ t)
include hG h₁ h₀ hB hP hm hs

/-- **The cylinder** over a link is a family of cobordisms, for metrics that move with the pieces.
The perturbations in the cylinders between the pieces are any that vary smoothly and move with
them. -/
theorem isFamilyBetween_cylinder :
    IsFamilyBetween I hI (fun _ _ => Γ.complement) G P (fun _ _ => (0, M)) a₁ a₀ := by
  obtain ⟨B, hB, hd, hg, hBg⟩ := hB
  have hlt : ∀ τ : Fin N → ℝ, lower I hI τ < upper I hI τ := fun τ => by
    obtain ⟨i, hi⟩ := id hI
    exact ((Finset.inf'_le τ hi).trans (Finset.le_sup' τ hi)).trans_lt (lt_add_one _)
  refine ⟨B, Γ.linkCylinder, ⟨hB, hd, hg⟩, .inr fun _ => not_isTimeCritical_linkCylinder,
    fun τ => ⟨funext fun t => (Γ.sliceComplement_cylinder t).symm, hBg τ⟩, fun τ =>
      ⟨_, isSingularCobordism_cylinder a₁ a₀ (hlt τ) (hG τ) (h₁ τ) (h₀ τ), fun t => ?_⟩, hm, hs⟩
  have hlt := hlt τ
  have hc {s : ℝ} (hs : s ≤ 0) : endCutoff s = 0 := Real.smoothTransition.zero_of_nonpos
    (by linarith)
  rcases hP τ t with h | ⟨b, f, hg, hf, hf₁, hf₀, h⟩
  · refine .inl fun B k x hx => (h.2 B k x hx).trans ?_
    rw [hc (by linarith [h.1.1]), hc (by linarith [h.1.2]), zero_smul, zero_smul, add_zero]
    rfl
  by_cases ht : t ∈ Set.Ioo (lower I hI τ - 1) (upper I hI τ + 1)
  · exact .inr ⟨ht, n, Γ, M, b, rfl, f, Submodule.subset_span hf,
      fun x hx => ⟨congrFun hg x, fun B k => h B k x hx⟩⟩
  · refine .inl fun B k x hx => (h B k x hx).trans ?_
    have he {s : ℝ} (hs : 1 ≤ s) : endCutoff s = 1 := Real.smoothTransition.one_of_one_le
      (by linarith)
    have key {a : AuxData Γ M} (ha : G τ t = fun x => productGram (a.metric x))
        (hfa : f = a.perturbation) : starTwo b.metric (variation Γ.complement f B) k x =
          starTwo a.metric (variation Γ.complement a.perturbation B) k x := by
      have e : b.metric x = a.metric x := Matrix.ext fun i j =>
        congrFun (congrFun ((congrFun hg x).symm.trans (congrFun ha x)) i.succ) j.succ
      rw [hfa]
      simp only [starTwo, e]
    rcases le_or_gt t (lower I hI τ - 1) with h1 | h1
    · rw [he (by linarith), hc (s := t - upper I hI τ) (by linarith), one_smul, zero_smul, add_zero]
      exact key (h₁ τ t (by linarith)) (hf₁ h1)
    · have h2 : upper I hI τ + 1 ≤ t := not_lt.1 fun h2 => ht ⟨h1, h2⟩
      rw [he (s := t - upper I hI τ) (by linarith), hc (by linarith), one_smul, zero_smul, zero_add]
      exact key (h₀ τ t (by linarith)) (hf₀ h2)

/-- If there are no critical points the moduli spaces are empty. -/
theorem isRegularModuli_cylinder (hc : criticalSet Γ.complement a₁.metric M a₁.perturbation = ∅)
    (χ : Fin N → ℍ[ℝ] → ℝ) (d : WithTop ℤ) :
    IsRegularModuli I hI (fun _ _ => Γ.complement) G P (fun _ _ => (0, M)) χ a₁ a₀ d :=
  ⟨isFamilyBetween_cylinder a₁ a₀ hI hG h₁ h₀ hB hP hm hs,
    fun _ _ _ _ ⟨_, _, h, _⟩ => (hc.subset h.1).elim⟩

omit hG h₁ h₀ hB hP hm hs in
/-- The cylinder over a link without critical points, with its own metric and no perturbations, is a
family whose moduli spaces are regular. -/
theorem isRegularModuli_unperturbed {a : AuxData Γ M} (ha : a.perturbation = fun _ => 0)
    (hc : criticalSet Γ.complement a.metric M a.perturbation = ∅)
    (hP : ∀ τ t B k, ∀ x ∈ Γ.complement, P τ t B k x = 0) (χ : Fin N → ℍ[ℝ] → ℝ) (d : WithTop ℤ) :
    IsRegularModuli I hI (fun _ _ => Γ.complement) (fun _ _ x => productGram (a.metric x)) P
      (fun _ _ => (0, M)) χ a a d := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  obtain ⟨B, hB, hd⟩ := exists_isClosedBall_pairwise_disjoint N
  refine isRegularModuli_cylinder a a hI (fun _ => a.isAdmissible.2.2.1.cylinder)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ⟨B, fun i _ => hB i, hd.set_pairwise _,
      ⟨a.metric, a.metric, fun _ _ _ => ⟨fun _ => ⟨Iff.rfl, fun _ => rfl⟩,
        fun _ => ⟨Iff.rfl, fun _ => rfl⟩⟩⟩, fun _ _ _ _ => rfl⟩
    (fun τ t => .inr ⟨a, fun _ => 0, rfl,
      isHolonomyPerturbation_zero_of_isOpen hU Γ.complement_eq_inter _ _, fun _ => ha.symm,
      fun _ => ha.symm, fun B k x hx => ?_⟩) (fun τ c t b k x hx =>
        (hP _ _ b k x hx).trans (hP _ _ b k x hx).symm)
    (fun _ _ => .inl (.of_forall fun q => hP q.1 q.2)) hc χ d
  rw [hP _ _ _ _ _ hx, variation_const hU Γ.complement_eq_inter]
  simp [starTwo]

end AuxData

end SingularInstanton
