import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Comparison
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.TotallyReal
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked

/-!
# Paths of submanifolds that are exact for potentials with flat ends

A path of graded submanifolds that are exact for potentials, the first and the last of which are the
flat one, joins its ends: Moser's theorem makes it a path of exact Lagrangian submanifolds.

## Main results

* `SeidelSmith.exists_phase_of_exact`
* `SeidelSmith.IsGradedPotentialPath.areJoined`
-/

open Set Function EmbeddedKahler SeidelSmith.Transport FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {B E W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B} {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {N : ℝ} {L : Set E}

/-- The squared phases of a family of submanifolds that are exact for potentials are continuous. -/
theorem exists_phase_of_exact {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set P}
    {b : P → B} {Ψ : P → E → ℝ} {M : P → E → E} {k : P → E → ℝ} (hG : IsTameFamily G O)
    (hη : IsVolumeFamily G O η) (hb : ∀ p ∈ S, b p ∈ O) (hΨ : IsPotentialFamily G b S N Ψ)
    (hc : IsCompact L) (hL : HigherBord.IsSubmanifold d L) (hM : ContDiff ℝ ∞ (uncurry M))
    (hm : ∀ p ∈ S, MapsTo (M p) L (level G (b p))) (hi : ∀ p ∈ S, InjOn (M p) L)
    (him : ∀ p ∈ S, ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ (M p) y v = 0 → v = 0)
    (hk : ∀ p, ContDiff ℝ ∞ (k p)) (he : ∀ p ∈ S, ∀ y ∈ L, ∀ v ∈ tangent L y,
      potentialForm (Ψ p) (M p y) (fderiv ℝ (M p) y v) = fderiv ℝ (k p) y v) :
    ∃ F : C(S × L, Circle), ∀ q, HasSquaredPhase (η (M q.1 q.2))
      (tangent (M q.1 '' L) (M q.1 q.2)) (F q) := by
  have hMp : ∀ p, ContDiff ℝ ∞ (M p) := fun p => hM.comp (contDiff_prodMk_right p)
  refine exists_continuousMap_phase_image (X := S) hc hL (f := fun p => M p) (fun p => hMp p)
    (fun p => hi p p.2) (fun p => him p p.2)
    (hM.continuous.comp (f := fun q : S × L => ((q.1 : P), (q.2 : E))) (by fun_prop))
    ?_ hη.continuousOn fun p y hy w hw hwt => ?_
  · exact (ContDiff.fderiv (f := fun (p : P × E) y => M p.1 y) (m := ∞) (n := 0)
      (hM.comp (f := fun q : (P × E) × E => (q.1.1, q.2)) (by fun_prop))
      contDiff_snd (by simp)).continuous.comp (f := fun q : S × L => ((q.1 : P), (q.2 : E)))
        (by fun_prop)
  · choose v hv hvw using hwt
    have h1 := hm p p.2 hy
    have h2 : ∀ i, slope G (b p, M p y) (w i) = 0 := fun i => by
      rw [← hvw]
      exact (hG.mem_tangent_iff (hb p p.2) h1 _).1
        (fderiv_mem_tangent ((hMp p).differentiable (by simp) y) (hm p p.2) (hv i))
    refine ⟨⟨_, hb p p.2, h1, h2⟩, hη.ne_zero_of_symm (hb p p.2) h1 h2 (hΨ.levi_pos p p.2 _ h1) hw
      fun i j => ?_⟩
    rw [← hvw, ← hvw]
    exact fderiv_fderiv_symm_of_exact hL (hMp p) (hΨ.contDiff.comp (contDiff_prodMk_right (p : P)))
      (hk p) (he p p.2) hy (hv i) (hv j)

variable {c : ℝ → B} {Φ : ℝ → E → ℝ} {f : ℝ → E → E} {θ : E → ℝ → ℝ}

/-- **Paths with flat ends** join the graded submanifolds at their ends. -/
theorem IsGradedPotentialPath.areJoined
    (hf : IsGradedPotentialPath η (fun r => level G (c r)) Φ L f θ) (hG : IsTameFamily G O)
    (hη : IsVolumeFamily G O η) (hc : ContDiff ℝ ∞ c) (hO : MapsTo c (Icc 0 1) O)
    (hΦ : IsPotentialFamily G c (Icc 0 1) N Φ) (h0 : ∀ y, Φ 0 y = N * ‖y‖ ^ 2 / 4)
    (h1 : ∀ y, Φ 1 y = N * ‖y‖ ^ 2 / 4) {a a' : E → ℝ} (ha : ∀ y ∈ L, θ y 0 = a y)
    (ha' : ∀ y ∈ L, a' (f 1 y) = θ y 1) :
    AreJoined η (fun r => level G (c r)) L a (f 1 '' L) a' := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΨ : IsPotentialFamily G (c ∘ Prod.fst) (Icc 0 1 ×ˢ Icc 0 1) N
      fun p : ℝ × ℝ => potentialSegment N (Φ p.1) p.2 :=
    (isPotentialFamily_flat hΦ.pos).convex (hΦ.comp contDiff_fst fun p hp => hp.1) contDiff_snd
      fun p hp => hp.2
  obtain ⟨g, g', hg, hfix⟩ := hΨ.exists_isMoserFamily hG (hc.comp contDiff_fst)
    (isCompact_Icc.prod isCompact_Icc) fun p hp => hO hp.1
  -- the maps of the flat members are trivial
  have hfix' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 →
      ∀ y ∈ level G (c p.1), g p y = y := fun p hp h => hfix p hp fun y _ => by
    rw [potentialSegment]
    rcases h with h | h | h
    · rw [h, h0]
      ring
    · rw [h, h1]
      ring
    · rw [h]
      ring
  have hfixi : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 →
      ∀ y ∈ level G (c p.1), g' p y = y := fun p hp h y hy =>
    (congrArg (g' p) (hfix' p hp h y hy).symm).trans (hg.left_inverse p y)
  have hLY : L ⊆ level G (c 0) := fun y hy => hf.zero y hy ▸ hf.mapsTo 0 h01 hy
  -- the path of exact Lagrangian submanifolds
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → E → E, ∀ r y, γ r y = g' (r, 1) (f r (g (0, 1) y)) :=
    ⟨_, fun _ _ => rfl⟩
  have hE : IsExactPath d (fun r => level G (c r)) L γ := by
    have h2 : IsMoserFamily G c (Icc 0 1) N Φ (fun r => g (r, 1)) fun r => g' (r, 1) :=
      (hg.comp (ι := fun r : ℝ => (r, (1 : ℝ))) (contDiff_prodMk_left 1) fun r hr =>
        ⟨hr, h11⟩).congr (fun _ _ => rfl) fun r _ => funext fun y => by simp [potentialSegment]
    have h3 := h2.isExactPath hG hO hΦ.pos.ne' hf.toIsPotentialPath
    rw [(image_congr fun y hy => hfixi (0, 1) ⟨h01, h11⟩ (.inl rfl) y (hLY hy) :
      g' (0, 1) '' L = _), image_id'] at h3
    rwa [show γ = _ from funext fun r => funext (hγ r)]
  have hγ' : ∀ r, ∀ y ∈ L, γ r y = g' (r, 1) (f r y) := fun r y hy => by
    rw [hγ, hfix' (0, 1) ⟨h01, h11⟩ (.inl rfl) y (hLY hy)]
  have hγ1 : ∀ y ∈ L, γ 1 y = f 1 y := fun y hy =>
    (hγ' 1 y hy).trans (hfixi (1, 1) ⟨h11, h11⟩ (.inr (.inl rfl)) _ (hf.mapsTo 1 h11 hy))
  let M : ℝ × ℝ → E → E := fun p y => g p (γ p.1 y)
  obtain ⟨F, hF⟩ : ∃ F : C(↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) × L, Circle), ∀ q,
      HasSquaredPhase (η (M q.1 q.2)) (tangent (M q.1 '' L) (M q.1 q.2)) (F q) := by
    obtain ⟨κ, hκ, hθ⟩ := hg.exact
    obtain ⟨k, hk, hke⟩ := hE.exact
    have hγd := differentiable_of_uncurry hE.contDiff
    have hgc : ∀ p, ContDiff ℝ ∞ (g p) := fun p => hg.contDiff.comp (contDiff_prodMk_right p)
    have hgc' : ∀ p, ContDiff ℝ ∞ (g' p) := fun p =>
      hg.contDiff_inverse.comp (contDiff_prodMk_right p)
    have hκc : ∀ p, ContDiff ℝ ∞ (κ p) := fun p => hκ.comp (contDiff_prodMk_right p)
    have hγc : ∀ r, ContDiff ℝ ∞ (γ r) := fun r => hE.contDiff.comp (contDiff_prodMk_right r)
    have hMd : ∀ p y v, fderiv ℝ (M p) y v = fderiv ℝ (g p) (γ p.1 y) (fderiv ℝ (γ p.1) y v) :=
      fun p y v => by
        rw [fderiv_fun_comp y ((hgc p).differentiable (by simp) _) (hγd p.1 y)]
        rfl
    refine exists_phase_of_exact hG hη (fun p hp => hO hp.1) hΨ hE.isCompact hE.isSubmanifold
      (k := fun p y => N * k p.1 y + κ p (γ p.1 y)) ?_
      (fun p hp => (hg.mapsTo p hp).comp (hE.mapsTo p.1 hp.1))
      (fun p hp => (LeftInverse.injective (hg.left_inverse p)).comp_injOn (hE.injOn p.1 hp.1))
      (fun p hp y hy v hv h => hE.injective_fderiv p.1 hp.1 y hy v hv ?_)
      (fun p => (contDiff_const.mul (hk.comp (contDiff_prodMk_right p.1))).add
        ((hκc p).comp (hγc p.1))) fun p hp y hy v hv => ?_
    · exact hg.contDiff.comp (contDiff_fst.prodMk (hE.contDiff.comp
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))
    · rw [hMd] at h
      have h2 := fderiv_fderiv_of_leftInverse ((hgc' p).differentiable (by simp))
        ((hgc p).differentiable (by simp)) (hg.left_inverse p) (γ p.1 y) (fderiv ℝ (γ p.1) y v)
      rw [← h2, h, map_zero]
    · have hm := hE.mapsTo p.1 hp.1
      have h2 := (hG.mem_tangent_iff (hO hp.1) (hm hy) _).1 (fderiv_mem_tangent (hγd p.1 y) hm hv)
      have h3 : HasFDerivAt (fun y => N * k p.1 y + κ p (γ p.1 y)) _ y :=
        ((differentiable_of_uncurry hk p.1 y).hasFDerivAt.const_mul N).add
          (((hκc p).differentiable (by simp) _).hasFDerivAt.comp y (hγd p.1 y).hasFDerivAt)
      rw [hMd, hθ p hp _ (hm hy) _ h2, hke p.1 hp.1 y hy v hv, h3.fderiv]
      rfl
  have h00 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨h01, h01⟩
  have e0 : ∀ r ∈ Icc (0 : ℝ) 1, EqOn (γ r) (M (r, 0)) L := fun r hr y hy =>
    (hfix' (r, 0) ⟨hr, h01⟩ (.inr (.inr rfl)) _ (hE.mapsTo r hr hy)).symm
  have e1 : ∀ r ∈ Icc (0 : ℝ) 1, EqOn (M (r, 1)) (f r) L := fun r hr y hy =>
    (congrArg (g (r, 1)) (hγ' r y hy)).trans (hg.right_inverse _ _)
  have h01' : ∀ {r : ℝ}, r = 0 ∨ r = 1 → r ∈ Icc (0 : ℝ) 1 := by
    rintro r (rfl | rfl) <;> assumption
  have e2 : ∀ r, r = 0 ∨ r = 1 → ∀ u ∈ Icc (0 : ℝ) 1, EqOn (M (r, u)) (γ r) L :=
    fun r h u hu y hy =>
      hfix' (r, u) ⟨h01' h, hu⟩ (or_assoc.1 (.inl h)) _ (hE.mapsTo r (h01' h) hy)
  have hM0 : EqOn (f 0) (M 0) L := fun y hy =>
    ((hf.zero y hy).trans (hE.zero y hy).symm).trans (e0 0 h01 hy)
  obtain ⟨Θ, hΘ, hΘ0, hΘp⟩ := exists_grading_of_phase hF
    (((convex_Icc 0 1).prod (convex_Icc 0 1)).starConvex h00) h00 (a := fun y => θ y 0)
    (hf.continuousOn.comp (f := fun y => (y, (0 : ℝ))) (by fun_prop) fun y hy => ⟨hy, h01⟩)
    fun y hy => by
      rw [← hM0.image_eq, ← hM0 hy]
      exact hf.hasSquaredPhase y hy 0 h01
  -- the grading is constant where the submanifold rests
  have h2 : ∀ r, r = 0 ∨ r = 1 → ∀ y ∈ L, Θ y (r, 1) = Θ y (r, 0) := fun r h y hy =>
    (isGradingAlong_comp hΘ hΘp (u := fun u => (r, u)) (by fun_prop) fun u hu => ⟨h01' h, hu⟩).eq
      ((isGradingAlong_comp hΘ hΘp (u := fun _ => (r, 0)) continuous_const fun _ _ =>
        ⟨h01' h, h01⟩).congr fun u hu y hy => (e2 r h u hu hy).trans (e2 r h 0 h01 hy).symm)
      (fun _ _ => rfl) hy h11
  have h3 : ∀ y ∈ L, Θ y (1, 1) = θ y 1 := fun y hy =>
    (isGradingAlong_comp hΘ hΘp (u := fun r => (r, 1)) (by fun_prop) fun r hr => ⟨hr, h11⟩).eq
      (IsGradingAlong.congr ⟨hf.continuousOn, hf.hasSquaredPhase⟩ e1)
      (fun y hy => (h2 0 (.inl rfl) y hy).trans (hΘ0 y hy)) hy h11
  have h4 := (isGradingAlong_comp hΘ hΘp (u := fun r => (r, 0)) (by fun_prop)
    fun r hr => ⟨hr, h01⟩).congr e0
  exact ⟨γ, fun y r => Θ y (r, 0), ⟨hE, h4.continuousOn, h4.hasSquaredPhase⟩,
    fun y hy => (hΘ0 y hy).trans (ha y hy), image_congr hγ1, fun y hy => by
      rw [hγ1 y hy, ha' y hy, ← h3 y hy, h2 1 (.inr rfl) y hy]⟩

end SeidelSmith
