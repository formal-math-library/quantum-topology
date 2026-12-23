import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.ConstantDegree
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Composition
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.FamilyExtension
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.FamilyGradings

/-!
# Comparison of graded submanifolds of two members of a family

Two graded Lagrangian submanifolds move over a path in the base of a tame family.  A family of exact
diffeomorphisms that carries the first one along brings the second one back to a path in one member,
and it keeps the degrees of the common points.

## Main results

* `FurtherTheory.SymplecticKhovanov.IsExactFamily.hasMaslovDegree_iff`
* `FurtherTheory.SymplecticKhovanov.IsExactFamily.exists_isGradedPath`
* `FurtherTheory.SymplecticKhovanov.AreJoined.change`
-/

open Set Function Module EmbeddedKahler SeidelSmith SeidelSmith.Transport
open Real (smoothTransition)
open scoped ContDiff InnerProductSpace unitInterval

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B} {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {b : ℝ → B} {γ γ' : ℝ → E → E} {L L₀ L₁ : Set E}

/-- Exact diffeomorphisms carry the tangent spaces of compact submanifolds. -/
theorem IsExactFamily.tangent_image {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set P}
    {Y Y' : P → Set E} {g g' : P → E → E} (h : IsExactFamily S Y Y' g g') (hc : IsCompact L)
    (hL : HigherBord.IsSubmanifold d L) (p : P) {y : E} (hy : y ∈ L) :
    tangent (g p '' L) (g p y) = (tangent L y).map (fderiv ℝ (g p) y : E →ₗ[ℝ] E) :=
  (isSubmanifold_image hc hL (h.contDiff_map p) (h.leftInverse p).injective.injOn
    fun y _ v _ hv => by rw [← h.fderiv_fderiv p y v, hv, map_zero]).2 y hy

/-- Exact diffeomorphisms carry the common tangent vectors of compact submanifolds. -/
theorem IsExactFamily.tangent_inf_image {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {Y Y' : P → Set E} {g g' : P → E → E} (h : IsExactFamily S Y Y' g g')
    (hc₀ : IsCompact L₀) (h₀ : HigherBord.IsSubmanifold d L₀) (hc₁ : IsCompact L₁)
    (h₁ : HigherBord.IsSubmanifold d L₁) (p : P) {y : E} (hy₀ : y ∈ L₀) (hy₁ : y ∈ L₁) :
    tangent (g p '' L₀) (g p y) ⊓ tangent (g p '' L₁) (g p y) = ⊥ ↔
      tangent L₀ y ⊓ tangent L₁ y = ⊥ := by
  have hi : Injective (fderiv ℝ (g p) y : E →ₗ[ℝ] E) := fun v w hvw => by
    rw [← h.fderiv_fderiv p y v, ← h.fderiv_fderiv p y w]
    exact congrArg _ hvw
  rw [h.tangent_image hc₀ h₀ p hy₀, h.tangent_image hc₁ h₁ p hy₁, ← Submodule.map_inf _ hi]
  exact (Submodule.map_injective_of_injective hi).eq_iff' (Submodule.map_bot _)

/-- The symplectic form vanishes on the tangent spaces of exact Lagrangians. -/
theorem IsExactPath.symplecticForm_eq_zero {F : ℝ → Set E} {f : ℝ → E → E}
    (h : IsExactPath d F L f) {y v w : E} (hy : y ∈ L) (hv : v ∈ tangent L y)
    (hw : w ∈ tangent L y) : symplecticForm v w = 0 := by
  obtain ⟨k, hk, hke⟩ := h.exists_primitive
  simpa using symplecticForm_eq_zero_of_exact h.isSubmanifold contDiff_id hk
    (fun y hy v hv => by simpa using (hke y hy v hv).symm) hy hv hw

/-- **Families of exact diffeomorphisms keep the degrees** of common points. -/
theorem IsExactFamily.hasMaslovDegree_iff
    (h : IsExactFamily (Icc 0 1) (fun _ => level G (b 0)) (fun r => level G (b r)) γ γ')
    (h0 : ∀ y, γ 0 y = y) (hG : IsTameFamily G O) (hd : finrank ℂ E = d + finrank ℂ W)
    (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O)
    (hL₀ : IsExactPath d (fun _ => level G (b 0)) L₀ fun _ => id)
    (hL₁ : IsExactPath d (fun _ => level G (b 0)) L₁ fun _ => id) {A₀ A₁ : E → ℝ → ℝ}
    (hA₀ : IsGradingAlong η L₀ γ A₀) (hA₁ : IsGradingAlong η L₁ γ A₁) {x : E} (hx₀ : x ∈ L₀)
    (hx₁ : x ∈ L₁) (ht : tangent L₀ x ⊓ tangent L₁ x = ⊥) (k : ℤ) :
    HasMaslovDegree (level G (b 0)) x (tangent L₀ x) (A₀ x 0) (tangent L₁ x) (A₁ x 0) k ↔
      HasMaslovDegree (level G (b 1)) (γ 1 x) (tangent (γ 1 '' L₀) (γ 1 x)) (A₀ x 1)
        (tangent (γ 1 '' L₁) (γ 1 x)) (A₁ x 1) k := by
  classical
  have hγ0 : γ 0 '' L₀ = L₀ ∧ γ 0 '' L₁ = L₁ :=
    ⟨(image_congr fun y _ => h0 y).trans (image_id' _), (image_congr fun y _ => h0 y).trans
      (image_id' _)⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm : ∀ {L}, IsExactPath d (fun _ => level G (b 0)) L (fun _ => id) → ∀ s ∈ Icc (0 : ℝ) 1,
      IsExactPath d (fun _ => level G (b s)) (γ s '' L) fun _ => id := fun hL s hs =>
    (h.isExactPath h0 hL).member hs
  -- degrees exist at all times
  have hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k, HasMaslovDegree (level G (b s)) (γ s x)
      (tangent (γ s '' L₀) (γ s x)) (A₀ x s) (tangent (γ s '' L₁) (γ s x)) (A₁ x s) k := by
    intro s hs
    have hY := hG.isRegularFibre (hO s hs)
    have hy : γ s x ∈ level G (b s) := h.mapsTo s hs (hL₀.mapsTo 0 h01 hx₀)
    have hle : ∀ {L}, IsExactPath d (fun _ => level G (b 0)) L (fun _ => id) →
        tangent (γ s '' L) (γ s x) ≤ tangent (level G (b s)) (γ s x) := fun hL =>
      Submodule.span_mono (tangentConeAt_mono ((hm hL s hs).mapsTo 0 h01))
    refine exists_hasMaslovDegree (hY.finrank_ker hd hy) (SetLike.ext fun v =>
      (hY.mem_tangent_iff hy).symm) (hle hL₀) (hle hL₁)
      (fun v hv w hw => (hm hL₀ s hs).symplecticForm_eq_zero (mem_image_of_mem _ hx₀) hv hw)
      (fun v hv w hw => (hm hL₁ s hs).symplecticForm_eq_zero (mem_image_of_mem _ hx₁) hv hw) ?_
      (hA₀.hasSquaredPhase x hx₀ s hs) (hA₁.hasSquaredPhase x hx₁ s hs)
    exact (h.tangent_inf_image hL₀.isCompact hL₀.isSubmanifold hL₁.isCompact hL₁.isSubmanifold s hx₀
      hx₁).2 ht
  -- they are constant
  have hfr : ∀ {L}, IsExactPath d (fun _ => level G (b 0)) L (fun _ => id) → x ∈ L →
      ∃ v : I → Fin d → E, Continuous v ∧ (∀ s, LinearIndependent ℝ (v s)) ∧
        ∀ s : I, Submodule.span ℝ (range (v s)) = tangent (γ s '' L) (γ s x) := fun {L} hL hx => by
    obtain ⟨v, -, hv⟩ := exists_frame_tangent hL.isSubmanifold ⟨x, hx⟩
    obtain ⟨hvi, hvs⟩ := hv.self_of_nhds
    refine ⟨fun s i => fderiv ℝ (γ s) x (v ⟨x, hx⟩ i), continuous_pi fun i =>
      (h.continuous_fderiv.comp (f := fun s : I => ((s : ℝ), x)) (by fun_prop)).clm_apply
        continuous_const, fun s => hvi.map_injOn (fderiv ℝ (γ s) x : E →ₗ[ℝ] E)
          fun v _ w _ hvw => by
            rw [← h.fderiv_fderiv s x v, ← h.fderiv_fderiv s x w]
            exact congrArg _ hvw, fun s => ?_⟩
    rw [h.tangent_image hL.isCompact hL.isSubmanifold s hx, ← hvs, Submodule.map_span, ← range_comp]
    rfl
  obtain ⟨v₀, hv₀, hi₀, hs₀⟩ := hfr hL₀ hx₀
  obtain ⟨v₁, hv₁, -, hs₁⟩ := hfr hL₁ hx₁
  have key : ∀ k₀ k₁, HasMaslovDegree (level G (b 0)) x (tangent L₀ x) (A₀ x 0) (tangent L₁ x)
      (A₁ x 0) k₀ → HasMaslovDegree (level G (b 1)) (γ 1 x) (tangent (γ 1 '' L₀) (γ 1 x)) (A₀ x 1)
        (tangent (γ 1 '' L₁) (γ 1 x)) (A₁ x 1) k₁ → k₀ = k₁ := by
    intro k₀ k₁ hk₀ hk₁
    have hκ : ∀ s : I, ∃ k, HasMaslovDegree (level G (b s)) (γ s x)
        (tangent (γ s '' L₀) (γ s x)) (A₀ x s) (tangent (γ s '' L₁) (γ s x)) (A₁ x s) k ∧
          (s = 0 → k = k₀) ∧ (s = 1 → k = k₁) := by
      intro s
      by_cases hs0 : s = 0
      · refine ⟨k₀, ?_, fun _ => rfl, fun h1 => (zero_ne_one (hs0.symm.trans h1)).elim⟩
        rwa [hs0, Icc.coe_zero, h0, hγ0.1, hγ0.2]
      by_cases hs1 : s = 1
      · exact ⟨k₁, hs1 ▸ hk₁, fun h => (hs0 h).elim, fun _ => rfl⟩
      · obtain ⟨k, hk⟩ := hex s s.2
        exact ⟨k, hk, fun h => (hs0 h).elim, fun h => (hs1 h).elim⟩
    choose κ hκ hκ0 hκ1 using hκ
    rw [← hκ0 0 rfl, ← hκ1 1 rfl]
    exact maslovDegree_eq hκ
      (hA₀.continuousOn.comp_continuous (f := fun s : I => (x, (s : ℝ))) (by fun_prop)
        fun s => ⟨hx₀, s.2⟩)
      (hA₁.continuousOn.comp_continuous (f := fun s : I => (x, (s : ℝ))) (by fun_prop)
        fun s => ⟨hx₁, s.2⟩) hv₀ hv₁ hi₀ hs₀ hs₁ 0 1
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨k', hk'⟩ := hex 1 (right_mem_Icc.2 zero_le_one)
    rwa [key k k' hk hk']
  · obtain ⟨k', hk'⟩ := hex 0 h01
    rw [h0, hγ0.1, hγ0.2] at hk'
    rwa [← key k' k hk' hk]

omit [FiniteDimensional ℂ E] in
/-- A grading over a set of parameters gives one along each curve in it. -/
theorem isGradingAlong_comp {P : Type*} [TopologicalSpace P] {S : Set P} {M : P → E → E}
    {Θ : E → P → ℝ} (hΘ : ContinuousOn (uncurry Θ) (L ×ˢ S))
    (h : ∀ y ∈ L, ∀ p ∈ S, HasSquaredPhase (η (M p y)) (tangent (M p '' L) (M p y))
      (Circle.exp (2 * Real.pi * Θ y p))) {u : ℝ → P} (hu : Continuous u)
    (hm : MapsTo u (Icc 0 1) S) : IsGradingAlong η L (fun s => M (u s)) fun y s => Θ y (u s) :=
  ⟨hΘ.comp (f := fun q : E × ℝ => (q.1, u q.2)) (by fun_prop) fun q hq => ⟨hq.1, hm hq.2⟩,
    fun y hy s hs => h y hy _ (hm hs)⟩

omit [FiniteDimensional ℂ E] in
/-- The grading along maps of a submanifold, on the image of the submanifold. -/
theorem IsGradingAlong.image {f : ℝ → E → E} {A : E → ℝ → ℝ} (h : IsGradingAlong η L f A)
    {k k' : E → E} (hk' : Continuous k') (hk : LeftInverse k' k) :
    IsGradingAlong η (k '' L) (fun s z => f s (k' z)) fun z s => A (k' z) s := by
  refine ⟨h.continuousOn.comp (f := fun q : E × ℝ => (k' q.1, q.2)) (by fun_prop) ?_, ?_⟩
  · rintro ⟨_, s⟩ ⟨⟨y, hy, rfl⟩, hs⟩
    exact ⟨show k' (k y) ∈ L from (hk y).symm ▸ hy, hs⟩
  · rintro _ ⟨y, hy, rfl⟩ s hs
    rw [image_image]
    simp only [hk y, hk _]
    exact h.hasSquaredPhase y hy s hs

/-- **The path in one member.**  A path of graded Lagrangian submanifolds is carried back to one
member by a family of exact diffeomorphisms. -/
theorem IsExactFamily.exists_isGradedPath [FiniteDimensional ℝ B]
    (h : IsExactFamily (Icc 0 1) (fun _ => level G (b 0)) (fun r => level G (b r)) γ γ')
    (h0 : ∀ y, γ 0 y = y) (hG : IsTameFamily G O) (hη : IsVolumeFamily G O η)
    (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O) {f : ℝ → E → E} {θ : E → ℝ → ℝ}
    (hf : IsGradedPath η (fun r => level G (b r)) L f θ) :
    ∃ (F : ℝ → E → E) (Θ A : E → ℝ → ℝ), IsGradedPath η (fun _ => level G (b 0)) L F Θ ∧
      (∀ y ∈ L, Θ y 0 = θ y 0) ∧ (∀ y ∈ L, γ 1 (F 1 y) = f 1 y) ∧
      IsGradingAlong η (F 1 '' L) γ A ∧ ∀ y ∈ L, A (F 1 y) 0 = Θ y 1 ∧ A (F 1 y) 1 = θ y 1 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0' : ∀ y, γ' 0 y = y := fun y => (congrArg (γ' 0) (h0 y).symm).trans (h.leftInverse 0 y)
  have hF := h.symm.isExactPath h0' hf.toIsExactPath
  obtain ⟨Q, Q', hQ, hQ0, hQf⟩ := hF.exists_isExactFamily hG (b := fun _ => b 0) contDiff_const
    fun _ _ => hO 0 h01
  have hM := (hQ.reparametrise (u := fun p : ℝ × ℝ => p.2) (T := Icc 0 1 ×ˢ Icc 0 1) contDiff_snd
    fun p hp => hp.2).trans (h.reparametrise (u := fun p : ℝ × ℝ => p.1) contDiff_fst
      fun p hp => hp.1)
  have hγQ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, γ s (Q s y) = f s y := fun s hs y hy => by
    rw [hQf s hs y hy, h.rightInverse]
  obtain ⟨Θ, hΘ, hΘ0, hΘp⟩ := hM.exists_grading hG hη (fun p hp => hO _ hp.1) hf.start
    (((convex_Icc 0 1).prod (convex_Icc 0 1)).starConvex ⟨h01, h01⟩) ⟨h01, h01⟩
    (a := fun y => θ y 0) (hf.continuousOn.comp (f := fun y => (y, (0 : ℝ))) (by fun_prop)
      fun y hy => ⟨hy, h01⟩) fun y hy => by
        have h1 : EqOn (fun y => γ 0 (Q 0 y)) (f 0) L := hγQ 0 h01
        have h2 := hf.hasSquaredPhase y hy 0 h01
        rw [← h1.image_eq, ← h1 hy] at h2
        exact h2
  have h1 : ∀ y ∈ L, Θ y (1, 1) = θ y 1 := fun y hy =>
    (isGradingAlong_comp hΘ hΘp (u := fun s => (s, s)) (by fun_prop) fun s hs => ⟨hs, hs⟩).eq
      (IsGradingAlong.congr ⟨hf.continuousOn, hf.hasSquaredPhase⟩ hγQ) hΘ0 hy h11
  have h2 : IsGradingAlong η L (fun r y => γ' r (f r y)) fun y r => Θ y (0, r) :=
    (isGradingAlong_comp hΘ hΘp (u := fun r => (0, r)) (by fun_prop) fun r hr => ⟨h01, hr⟩).congr
      fun r hr y hy => ((h0 _).trans (hQf r hr y hy)).symm
  have h3 : ∀ y ∈ L, Q' 1 (γ' 1 (f 1 y)) = y := fun y hy => by
    rw [← hQf 1 h11 y hy, hQ.leftInverse]
  have h4 : (fun y => γ' 1 (f 1 y)) '' L = Q 1 '' L := image_congr fun y hy => (hQf 1 h11 y hy).symm
  refine ⟨_, _, fun x s => Θ (Q' 1 x) (s, 1), ⟨hF, h2.continuousOn, h2.hasSquaredPhase⟩, hΘ0,
    fun y _ => h.rightInverse 1 _, ?_, fun y hy => ?_⟩
  · rw [h4]
    exact ((isGradingAlong_comp hΘ hΘp (u := fun s => (s, 1)) (by fun_prop)
      fun s hs => ⟨hs, h11⟩).image (hQ.contDiff_map_inv 1).continuous (hQ.leftInverse 1)).congr
        fun s _ z _ => congrArg (γ s) (hQ.rightInverse 1 z).symm
  · beta_reduce
    rw [h3 y hy, h1 y hy]
    exact ⟨rfl, rfl⟩

/-- The end of a path of graded Lagrangian submanifolds is joined to itself. -/
theorem AreJoined.right {F : ℝ → Set E} {L' : Set E} {a a' : E → ℝ}
    (h : AreJoined η F L a L' a') : AreJoined η (fun _ => F 1) L' a' L' a' := by
  obtain ⟨f, θ, hf, -, rfl, -⟩ := id h
  exact areJoined_self (hf.toIsExactPath.member (right_mem_Icc.2 zero_le_one)) h.isGrading_right

/-- **Change of the ends.**  If two graded Lagrangian submanifolds are joined, so are those to which
they are joined in their members. -/
theorem AreJoined.change [FiniteDimensional ℝ B] (hG : IsTameFamily G O)
    (hη : IsVolumeFamily G O η) (hb : ContDiff ℝ ∞ b) (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O)
    {L' N N' : Set E} {a a' c c' : E → ℝ} (h : AreJoined η (fun r => level G (b r)) L a L' a')
    (h₀ : AreJoined η (fun _ => level G (b 0)) L a N c)
    (h₁ : AreJoined η (fun _ => level G (b 1)) L' a' N' c') :
    AreJoined η (fun r => level G (b r)) N c N' c' := by
  let u : ℝ → ℝ := fun r => smoothTransition (2 * smoothTransition (2 * r) - 1)
  have hu : ContDiff ℝ ∞ u := smoothTransition.contDiff.comp
    ((contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const)
  have hu0 : u 0 = 0 := by simp [u, smoothTransition.zero_of_nonpos]
  have hu1 : ∀ r, 1 / 2 ≤ r → u r = 1 := fun r hr => by
    simp only [u, smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * r)]
    norm_num
  have h2 : AreJoined η (fun r => level G (b (u r))) N c N' c' :=
    (h₀.symm.trans h (F'' := fun r => level G (b (smoothTransition (2 * r - 1)))) (fun r hr => by
      rw [smoothTransition.zero_of_nonpos (by linarith [hr.2])]) fun _ _ => rfl).trans h₁
        (fun _ _ => rfl) fun r hr => by rw [hu1 r hr.1]
  have h3 := AreJoined.of_square (b := fun p => b ((1 - p.2) * u p.1 + p.2 * p.1)) hG hη
    (hb.comp (((contDiff_const.sub contDiff_snd).mul (hu.comp contDiff_fst)).add
      (contDiff_snd.mul contDiff_fst))) (fun r hr s hs => hO _ (convex_Icc 0 1
        (smoothTransition_mem _) hr (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)))
    (fun s _ => by simp [hu0]) (fun s _ => by simp [hu1 1 (by norm_num)]) (by simpa using h2)
  simpa using h3

end FurtherTheory.SymplecticKhovanov
