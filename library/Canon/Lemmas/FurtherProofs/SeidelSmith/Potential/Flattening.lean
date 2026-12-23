import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.MoserPath

/-!
# Flat copies of submanifolds that are exact for a potential

Moser's theorem turns a compact submanifold that is exact for a potential into one that is exact for
the flat form.  Up to isotopy the result does not depend on the potential, and a path of such
submanifolds joins the results at its ends.

## Main definitions and results

* `SeidelSmith.IsFlatCopy`
* `SeidelSmith.IsFlatCopy.areExactIsotopic`: uniqueness.
* `SeidelSmith.exists_isExactPath_of_isPotentialPath`
-/

open EmbeddedKahler Function Set Topology SeidelSmith.Transport FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

section Families

variable {P P' B E W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {G : B × E → W} {b : P → B} {S : Set P} {N : ℝ} {Φ Φ' : P → E → ℝ}

/-- A family of potentials depending on other parameters. -/
theorem IsPotentialFamily.comp (h : IsPotentialFamily G b S N Φ) {ι : P' → P} (hι : ContDiff ℝ ∞ ι)
    {S' : Set P'} (hS : MapsTo ι S' S) : IsPotentialFamily G (b ∘ ι) S' N (Φ ∘ ι) := by
  obtain ⟨R, hR⟩ := h.flat
  exact ⟨h.contDiff.comp ((hι.comp contDiff_fst).prodMk contDiff_snd),
    fun p hp => h.levi_pos (ι p) (hS hp), h.pos, R, fun p hp => hR (ι p) (hS hp)⟩

/-- The flat potential. -/
theorem isPotentialFamily_flat (hN : 0 < N) :
    IsPotentialFamily G b S N fun _ y => N * ‖y‖ ^ 2 / 4 := by
  refine ⟨(contDiff_const.mul ((contDiff_norm_sq ℂ).comp contDiff_snd)).div_const 4,
    fun p _ y _ v _ hv => ?_, hN, 0, fun _ _ _ _ _ => rfl⟩
  rw [show (fun y : E => N * ‖y‖ ^ 2 / 4) = fun y => N / 4 * ‖y‖ ^ 2 from funext fun y => by ring,
    levi_const_mul (contDiff_norm_sq ℂ), levi_norm_sq]
  have := norm_pos_iff.2 hv
  positivity

/-- Potentials form a convex set. -/
theorem IsPotentialFamily.convex (h : IsPotentialFamily G b S N Φ)
    (h' : IsPotentialFamily G b S N Φ') {a : P → ℝ} (ha : ContDiff ℝ ∞ a)
    (haS : MapsTo a S (Icc 0 1)) :
    IsPotentialFamily G b S N fun p y => (1 - a p) * Φ p y + a p * Φ' p y := by
  obtain ⟨R, hR⟩ := h.flat
  obtain ⟨R', hR'⟩ := h'.flat
  have ha' : ContDiff ℝ ∞ fun q : P × E => a q.1 := ha.comp contDiff_fst
  refine ⟨((contDiff_const.sub ha').mul h.contDiff).add (ha'.mul h'.contDiff),
    fun p hp y hy v hv hv0 => ?_, h.pos, max R R', fun p hp y hy hy' => ?_⟩
  · have h1 : ContDiff ℝ 2 (Φ p) := contDiff_infty.1 (h.contDiff.comp (contDiff_prodMk_right p)) 2
    have h2 : ContDiff ℝ 2 (Φ' p) := contDiff_infty.1 (h'.contDiff.comp (contDiff_prodMk_right p)) 2
    rw [levi_add (contDiff_const.mul h1) (contDiff_const.mul h2), levi_const_mul h1,
      levi_const_mul h2]
    exact convex_Ioi (0 : ℝ) (h.levi_pos p hp y hy v hv hv0) (h'.levi_pos p hp y hy v hv hv0)
      (sub_nonneg.2 (haS hp).2) (haS hp).1 (sub_add_cancel 1 _)
  · rw [hR p hp y hy ((le_max_left _ _).trans hy'), hR' p hp y hy ((le_max_right _ _).trans hy')]
    ring

end Families

variable {B E W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] {d : ℕ} {G : B × E → W} {b₀ : B}
  {N : ℝ} {K L L' : Set E}

/-- The members of a path of submanifolds that are exact for potentials. -/
theorem IsPotentialPath.member [FiniteDimensional ℂ E] {F : ℝ → Set E} {Φ : ℝ → E → ℝ}
    {f : ℝ → E → E} (hf : IsPotentialPath d F Φ K f) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsPotentialPath d (fun _ => F r) (fun _ => Φ r) (f r '' K) fun _ => id := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨k, hk, h⟩ := hf.exact
  obtain ⟨ρ', hρ', hρf'⟩ := SeidelSmith.exists_leftInverse hf.isCompact hf.isSubmanifold
    (isClosed_Icc (a := (0 : ℝ)) (b := 1)) hf.contDiff hf.injOn fun s hs y hy v hv h => by
      refine hf.injective_fderiv s hs y hy v (Submodule.subset_span hv) ?_
      rwa [← fderiv_section (hf.contDiff.differentiable (by simp) (s, y)) v] at h
  let ρ : E → E := fun z => ρ' (r, z)
  have hρ : ContDiff ℝ ∞ ρ := hρ'.comp (contDiff_prodMk_right r)
  have hρf : ∀ y ∈ K, ρ (f r y) = y := hρf' r hr
  have hfr : ContDiff ℝ ∞ (f r) := hf.contDiff.comp (contDiff_prodMk_right r)
  have hkr : ContDiff ℝ ∞ (k r) := hk.comp (contDiff_prodMk_right r)
  obtain ⟨hS, hT⟩ := isSubmanifold_image hf.isCompact hf.isSubmanifold hfr (hf.injOn r hr)
    (hf.injective_fderiv r hr)
  refine ⟨hf.isCompact.image hfr.continuous, hS, contDiff_snd, fun _ _ => rfl,
    fun _ _ => (hf.mapsTo r hr).image_subset, fun _ _ => injOn_id _, fun _ _ y _ v _ hv => ?_,
    fun _ z => k r (ρ z), (hkr.comp hρ).comp contDiff_snd, ?_⟩
  · simpa using hv
  · rintro s - _ ⟨y, hy, rfl⟩ w hw
    rw [hT y hy] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have h1 : fderiv ℝ (fun z => k r (ρ z)) (f r y) = _ :=
      fderiv_comp (f r y) (hkr.differentiable (by simp) _) (hρ.differentiable (by simp) _)
    rw [h1, hρf y hy, fderiv_id, ContinuousLinearMap.comp_apply]
    change potentialForm (Φ r) (f r y) (fderiv ℝ (f r) y v) =
      fderiv ℝ (k r) y (fderiv ℝ ρ (f r y) (fderiv ℝ (f r) y v))
    rw [fderiv_leftInverse hfr hρ hρf hy hv, h r hr y hy v hv]

/-- The potentials between the flat one and `Φ`. -/
def potentialSegment (N : ℝ) (Φ : E → ℝ) (r : ℝ) (y : E) : ℝ :=
  (1 - r) * (N * ‖y‖ ^ 2 / 4) + r * Φ y

/-- The compact submanifold `K` of dimension `d` of the member over `b₀` is exact for the potential
`Φ`, and Moser's theorem for the potentials between the flat one and `Φ` turns it into `L`. -/
def IsFlatCopyOf (d : ℕ) (G : B × E → W) (b₀ : B) (N : ℝ) (Φ : E → ℝ) (K L : Set E) : Prop :=
  IsPotentialFamily G (fun _ : ℝ => b₀) (Icc 0 1) N (fun _ => Φ) ∧
    IsPotentialPath d (fun _ => level G b₀) (fun _ => Φ) K (fun _ => id) ∧
    ∃ g g', IsMoserFamily G (fun _ => b₀) (Icc 0 1) N (potentialSegment N Φ) g g' ∧
      EqOn (g 0) id (level G b₀) ∧ g' 1 '' K = L

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] {O : Set B} {Φ : E → ℝ}

/-- Flat copies are exact for the flat form. -/
theorem IsFlatCopyOf.isExactPath (h : IsTameFamily G O) (hb₀ : b₀ ∈ O)
    (hL : IsFlatCopyOf d G b₀ N Φ K L) : IsExactPath d (fun _ => level G b₀) L fun _ => id := by
  obtain ⟨hΦ, hK, g, g', hg, -, rfl⟩ := hL
  have h1 : IsMoserFamily G (fun _ : ℝ => b₀) (Icc 0 1) N (fun _ => Φ) (fun _ => g 1)
      fun _ => g' 1 := (hg.comp (ι := fun _ : ℝ => (1 : ℝ)) contDiff_const
    fun _ _ => right_mem_Icc.2 zero_le_one).congr (fun _ _ => rfl) fun r _ => funext fun y => by
      simp [potentialSegment]
  exact (h1.isExactPath h (fun _ _ => hb₀) hΦ.pos.ne' hK).start

/-- Two flat copies by means of one potential. -/
theorem IsFlatCopyOf.areExactIsotopic (h : IsTameFamily G O) (hb₀ : b₀ ∈ O)
    (hL : IsFlatCopyOf d G b₀ N Φ K L) (hL' : IsFlatCopyOf d G b₀ N Φ K L') :
    AreExactIsotopic d (level G b₀) L L' := by
  have hf := hL.isExactPath h hb₀
  obtain ⟨k, hk, hθ⟩ := hf.exists_primitive
  obtain ⟨hΦ, hK, g, g', hg, hg0, rfl⟩ := hL
  obtain ⟨-, -, g₁, g₁', hg₁, hg₁0, rfl⟩ := hL'
  exact (h.isRegularFibre hb₀).exists_isExactPath hf.isCompact hf.isSubmanifold hk hθ
    (hg.areHamiltonianIsotopic hg₁ h hb₀ hΦ.pos.ne' (hg0.trans hg₁0.symm) hK.isCompact
      (hK.mapsTo 0 (left_mem_Icc.2 zero_le_one)))

/-- A path of submanifolds that are exact for potentials gives a path of flat copies. -/
theorem exists_isFlatCopyOf (h : IsTameFamily G O) {b : ℝ → B} (hb : ContDiff ℝ ∞ b)
    (hbO : MapsTo b (Icc 0 1) O) {Φ : ℝ → E → ℝ} (hΦ : IsPotentialFamily G b (Icc 0 1) N Φ)
    {f : ℝ → E → E} (hf : IsPotentialPath d (fun r => level G (b r)) Φ K f) :
    ∃ L g, IsFlatCopyOf d G (b 0) N (Φ 0) K L ∧ IsExactPath d (fun r => level G (b r)) L g ∧
      IsFlatCopyOf d G (b 1) N (Φ 1) (f 1 '' K) (g 1 '' L) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΨ : IsPotentialFamily G (b ∘ Prod.fst) (Icc 0 1 ×ˢ Icc 0 1) N
      fun p : ℝ × ℝ => potentialSegment N (Φ p.1) p.2 :=
    (isPotentialFamily_flat hΦ.pos).convex (hΦ.comp contDiff_fst fun p hp => hp.1) contDiff_snd
      fun p hp => hp.2
  obtain ⟨g, g', hg, hfix⟩ := hΨ.exists_isMoserFamily h (hb.comp contDiff_fst)
    (isCompact_Icc.prod isCompact_Icc) fun p hp => hbO hp.1
  have hg1 : IsMoserFamily G b (Icc 0 1) N Φ (fun r => g (r, 1)) fun r => g' (r, 1) :=
    (hg.comp (ι := fun r : ℝ => (r, (1 : ℝ))) (contDiff_prodMk_left 1) fun r hr => ⟨hr, h1⟩).congr
      (fun _ _ => rfl) fun r _ => funext fun y => by simp [potentialSegment]
  have key : ∀ r ∈ Icc (0 : ℝ) 1,
      IsFlatCopyOf d G (b r) N (Φ r) (f r '' K) (g' (r, 1) '' (f r '' K)) := fun r hr =>
    ⟨hΦ.comp (ι := fun _ : ℝ => r) contDiff_const fun _ _ => hr, hf.member hr, fun s => g (r, s),
      fun s => g' (r, s), hg.comp (ι := fun s : ℝ => (r, s)) (contDiff_prodMk_right r)
        fun s hs => ⟨hr, hs⟩, hfix (r, 0) ⟨hr, h0⟩ fun y _ => by simp [potentialSegment], rfl⟩
  have e0 : f 0 '' K = K := (image_congr hf.zero).trans (image_id' K)
  refine ⟨g' (0, 1) '' K, _, e0 ▸ key 0 h0, hg1.isExactPath h hbO hΦ.pos.ne' hf, ?_⟩
  rw [image_image]
  simp only [hg.right_inverse]
  rw [← image_image (g' (1, 1))]
  exact key 1 h1

/-- The compact submanifold `K` is exact for some potential and gives the flat copy `L`. -/
def IsFlatCopy (d : ℕ) (G : B × E → W) (b₀ : B) (N : ℝ) (K L : Set E) : Prop :=
  ∃ Φ, IsFlatCopyOf d G b₀ N Φ K L

/-- **Uniqueness of flat copies.** -/
theorem IsFlatCopy.areExactIsotopic (h : IsTameFamily G O) (hb₀ : b₀ ∈ O)
    (hL : IsFlatCopy d G b₀ N K L) (hL' : IsFlatCopy d G b₀ N K L') :
    AreExactIsotopic d (level G b₀) L L' := by
  obtain ⟨Φ, hL⟩ := hL
  obtain ⟨Φ', hL'⟩ := hL'
  obtain ⟨k, hk, hθ⟩ := hL.2.1.exact
  obtain ⟨k', hk', hθ'⟩ := hL'.2.1.exact
  have hΨ := hL.1.convex hL'.1 contDiff_id fun _ hr => hr
  have hK : IsPotentialPath d (fun _ => level G b₀) (fun r y => (1 - id r) * Φ y + id r * Φ' y) K
      fun _ => id := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hd : ∀ {Ψ : E → ℝ}, IsPotentialFamily G (fun _ : ℝ => b₀) (Icc 0 1) N (fun _ => Ψ) →
        Differentiable ℝ Ψ := fun h =>
      (h.contDiff.comp (contDiff_prodMk_right (0 : ℝ))).differentiable (by simp)
    refine { hL.2.1 with
      exact := ⟨fun r y => (1 - r) * k 0 y + r * k' 0 y, ?_, fun r _ y hy v hv => ?_⟩ }
    · have hk0 : ∀ {k : ℝ → E → ℝ}, ContDiff ℝ ∞ (uncurry k) →
          ContDiff ℝ ∞ fun q : ℝ × E => k 0 q.2 := fun hk =>
        hk.comp (contDiff_const.prodMk contDiff_snd)
      exact ((contDiff_const.sub contDiff_fst).mul (hk0 hk)).add (contDiff_fst.mul (hk0 hk'))
    · have h1 : HasFDerivAt (fun y => (1 - r) * Φ y + r * Φ' y) _ y :=
        ((hd hL.1 y).hasFDerivAt.const_mul (1 - r)).add ((hd hL'.1 y).hasFDerivAt.const_mul r)
      have h2 : HasFDerivAt (fun y => (1 - r) * k 0 y + r * k' 0 y) _ y :=
        ((differentiable_of_uncurry hk 0 y).hasFDerivAt.const_mul (1 - r)).add
          ((differentiable_of_uncurry hk' 0 y).hasFDerivAt.const_mul r)
      have h3 := hθ 0 h0 y hy v hv
      have h4 := hθ' 0 h0 y hy v hv
      simp only [potentialForm, fderiv_id, id, ContinuousLinearMap.id_apply] at h3 h4 ⊢
      rw [h1.fderiv, h2.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ← h3, ← h4]
      ring
  obtain ⟨L₁, g, h1, h2, h3⟩ := exists_isFlatCopyOf h (b := fun _ => b₀) contDiff_const
    (fun _ _ => hb₀) hΨ hK
  have hY := h.isRegularFibre hb₀
  simp only [id, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, image_id'] at h1 h3
  exact ((hL.areExactIsotopic h hb₀ h1).trans hY ⟨g, h2, rfl⟩).trans hY
    (h3.areExactIsotopic h hb₀ hL')

/-- **Paths of flat copies.**  A path of submanifolds that are exact for potentials joins any flat
copies of its ends by a path of flat exact submanifolds. -/
theorem exists_isExactPath_of_isPotentialPath [FiniteDimensional ℝ B] (h : IsTameFamily G O)
    {b : ℝ → B}
    (hb : ContDiff ℝ ∞ b) (hbO : MapsTo b (Icc 0 1) O) {Φ : ℝ → E → ℝ}
    (hΦ : IsPotentialFamily G b (Icc 0 1) N Φ) {f : ℝ → E → E}
    (hf : IsPotentialPath d (fun r => level G (b r)) Φ K f) (hL : IsFlatCopy d G (b 0) N K L)
    (hL' : IsFlatCopy d G (b 1) N (f 1 '' K) L') :
    ∃ g, IsExactPath d (fun r => level G (b r)) L g ∧ g 1 '' L = L' := by
  obtain ⟨L₁, g, h1, h2, h3⟩ := exists_isFlatCopyOf h hb hbO hΦ hf
  exact exists_isExactPath_of_isotopic h hb hbO h2
    (IsFlatCopy.areExactIsotopic h (hbO (left_mem_Icc.2 zero_le_one)) ⟨_, h1⟩ hL)
    (IsFlatCopy.areExactIsotopic h (hbO (right_mem_Icc.2 zero_le_one)) ⟨_, h3⟩ hL')

/-- A flat exact submanifold is a copy of itself. -/
theorem isFlatCopy_self (h : IsTameFamily G O) (hb₀ : b₀ ∈ O) (hN : 0 < N)
    (hK : IsExactPath d (fun _ => level G b₀) K fun _ => id) : IsFlatCopy d G b₀ N K K := by
  have hf : ∀ y ∈ level G b₀, ∀ v, slope G (b₀, y) v = 0 →
      potentialForm (fun y => N * ‖y‖ ^ 2 / 4) y v = N * liouvilleForm y v := fun y hy v hv =>
    potentialForm_of_flat h hb₀ (((contDiff_const.mul (contDiff_norm_sq ℂ)).div_const
      4).differentiable (n := 1) (by simp) y) hy (.of_forall fun _ => rfl) hv
  obtain ⟨k, hk, hθ⟩ := hK.exact
  refine ⟨fun y => N * ‖y‖ ^ 2 / 4, isPotentialFamily_flat hN, { hK with
    exact := ⟨fun r y => N * k r y, contDiff_const.mul hk, fun r hr y hy v hv => ?_⟩ },
    fun _ => id, fun _ => id, ⟨contDiff_snd, contDiff_snd, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => mapsTo_id _, fun _ _ => mapsTo_id _, fun _ _ => 0, contDiff_const,
      fun r _ y hy v hv => ?_⟩, fun _ _ => rfl, image_id K⟩
  · have hm := hK.mapsTo r hr
    have h1 := hθ r hr y hy v hv
    have h2 : HasFDerivAt (fun y => N * k r y) _ y :=
      (differentiable_of_uncurry hk r y).hasFDerivAt.const_mul N
    simp only [fderiv_id, id, ContinuousLinearMap.id_apply] at h1 ⊢
    rw [hf y (hm hy) v ((h.mem_tangent_iff hb₀ (hm hy) v).1
      (Submodule.span_mono (tangentConeAt_mono hm) hv)), h2.fderiv, h1]
    rfl
  · have e : potentialSegment N (fun y : E => N * ‖y‖ ^ 2 / 4) r = fun y => N * ‖y‖ ^ 2 / 4 :=
      funext fun y => by
        rw [potentialSegment]
        ring
    simp only [e, fderiv_id, id, ContinuousLinearMap.id_apply, hf y hy v hv, fderiv_const_apply,
      zero_apply, add_zero]

end SeidelSmith
