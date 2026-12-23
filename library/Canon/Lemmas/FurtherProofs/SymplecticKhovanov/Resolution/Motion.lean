/-
Motions of resolutions through the members of a family.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.MovedTrace
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.PlaneFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.TracePhases

/-!
# Motions of resolutions

Diffeomorphisms that carry the first member of a family to the others, and the one-form of a
potential there to those of potentials on the others, carry graded resolutions to such.

## Main definitions and results

* `SymplecticKhovanov.IsPotentialMotion G b Φ f f'`: such diffeomorphisms.
* `SymplecticKhovanov.IsPotentialResolution`: resolutions that are exact for a potential.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Module Set
open SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

variable {B E W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] {d N : ℕ}

/-- The diffeomorphisms `f r`, with the inverses `f' r`, begin with the identity and carry, for `r`
in `[0, 1]`, the member over `b 0` of a family to that over `b r`, and the one-form of the potential
`Φ 0` to that of `Φ r`, up to differentials. -/
structure IsPotentialMotion (G : B × E → W) (b : ℝ → B) (Φ : ℝ → E → ℝ) (f f' : ℝ → E → E) :
    Prop where
  contDiff : ContDiff ℝ ∞ (uncurry f)
  contDiff_inverse : ContDiff ℝ ∞ (uncurry f')
  left_inverse : ∀ r, LeftInverse (f' r) (f r)
  right_inverse : ∀ r, LeftInverse (f r) (f' r)
  zero : ∀ y, f 0 y = y
  mapsTo : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (f r) (level G (b 0)) (level G (b r))
  exact : ∃ κ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry κ) ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (b 0),
    ∀ v, slope G (b 0, y) v = 0 → potentialForm (Φ r) (f r y) (fderiv ℝ (f r) y v) =
      potentialForm (Φ 0) y v + fderiv ℝ (κ r) y v

/-- The submanifold `V` has the shape of a resolution with the compact parts `K` and `L S`, and the
grading `θ`, and it is exact for the potential `Φ + M |ζ|² / 4`. -/
structure IsPotentialResolution (Y : Set E) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (Φ : E → ℝ) (M : ℝ)
    (K : Set E) (a : E → ℝ) (L : (Fin N → Bool) → Set E) (b : (Fin N → Bool) → E → ℝ)
    (V : Set (PlaneSpace E N)) (θ : PlaneSpace E N → ℝ) (r : ℝ) : Prop
    extends IsTrace d K L V r, IsTraceGrading K a L b θ r where
  subset : V ⊆ overPlanes Y N
  isExactFor : IsExactFor (planePotential Φ M) V
  isGrading : IsGrading (planeVolume N η) V θ
  part : IsCompact K ∧ HigherBord.IsSubmanifold d K
  parts : ∀ S, IsCompact (L S) ∧ HigherBord.IsSubmanifold d (L S)

variable {G : B × E → W} {O : Set B} {b : ℝ → B} {Φ : ℝ → E → ℝ} {f f' : ℝ → E → E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {V : Set (PlaneSpace E N)} {M : ℝ}

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]

/-- The tangent vectors of a submanifold of a product with planes are so in the first factor. -/
theorem slope_eq_zero_of_mem_tangent (h : IsTameFamily G O) {c : B} (hc : c ∈ O)
    (hV : V ⊆ overPlanes (level G c) N) {p v : PlaneSpace E N} (hp : p ∈ V) (hv : v ∈ tangent V p) :
    slope G (c, p.fst) v.fst = 0 := by
  refine (h.mem_tangent_iff hc (hV hp) _).1 ?_
  have h2 := (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt (x := p)
  have h3 := fderiv_mem_tangent h2.differentiableAt (B := level G c) (fun q hq => hV hq) hv
  rwa [h2.fderiv] at h3

/-- Submanifolds stay exact. -/
theorem IsPotentialMotion.exists_exact (hf : IsPotentialMotion G b Φ f f')
    (h : IsTameFamily G O) (hb : b 0 ∈ O) (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hV : V ⊆ overPlanes (level G (b 0)) N) (he : IsExactFor (planePotential (Φ 0) M) V) :
    ∃ k : ℝ → PlaneSpace E N → ℝ, ContDiff ℝ ∞ (uncurry k) ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≠ 0 →
      ∀ p ∈ V, ∀ v ∈ tangent V p, potentialForm (planePotential (Φ r) (M / t ^ 2))
        (planesMap (f r) t p) (fderiv ℝ (planesMap (f r) t) p v) = fderiv ℝ (k r) p v := by
  obtain ⟨κ, hκ, hf'⟩ := hf.exact
  obtain ⟨k, hk, he⟩ := he
  have h1 := contDiff_withLp_fst (E := E) (V := EuclideanSpace ℂ (Fin N))
  refine ⟨fun r p => k p + κ r p.fst, (hk.comp contDiff_snd).add
    (hκ.comp (contDiff_fst.prodMk (h1.comp contDiff_snd))), fun r hr t ht p hp v hv => ?_⟩
  have h2 := slope_eq_zero_of_mem_tangent h hb hV hp hv
  have h3 := differentiable_of_uncurry hκ r p.fst
  have h4 : HasFDerivAt (fun p : PlaneSpace E N => k p + κ r p.fst) _ p :=
    (hk.differentiable (by simp) p).hasFDerivAt.add (h3.hasFDerivAt.comp p
      (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt)
  rw [h4.fderiv, fderiv_planesMap t (differentiable_of_uncurry hf.contDiff r _),
    potentialForm_planePotential (differentiable_of_uncurry hΦ r)]
  have h5 := he p hp v hv
  rw [potentialForm_planePotential (differentiable_of_uncurry hΦ 0)] at h5
  have h6 : liouvilleForm (t • p.snd) (t • v.snd) = t ^ 2 * liouvilleForm p.snd v.snd := by
    simp only [liouvilleForm, symplecticForm, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.im_ofReal_mul]
    ring
  refine (congrArg₂ (· + ·) (hf' r hr p.fst (hV hp) v.fst h2)
    ((congrArg (M / t ^ 2 * ·) h6).trans ?_ : _ = M * liouvilleForm p.snd v.snd)).trans ?_
  · rw [← mul_assoc, div_mul_cancel₀ M (pow_ne_zero 2 ht)]
  · rw [add_right_comm, h5]
    rfl

variable {K : Set E} {a : E → ℝ}
  {L : (Fin N → Bool) → Set E} {β : (Fin N → Bool) → E → ℝ} {θ : PlaneSpace E N → ℝ} {ρ N' : ℝ}

/-- The gradings of resolutions continue. -/
theorem IsPotentialMotion.exists_grading (hf : IsPotentialMotion G b Φ f f') (h : IsTameFamily G O)
    (hd : finrank ℂ E = d + finrank ℂ W) (hη : IsVolumeFamily G O η)
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O) (hΦ : IsPotentialFamily G b (Icc 0 1) N' Φ) (hM : 0 < M)
    (hV : IsPotentialResolution (level G (b 0)) η (Φ 0) M K a L β V θ ρ) {t : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ t) (ht' : ∀ r, 0 < t r) (ht0 : t 0 = 1) :
    ∃ Θ : PlaneSpace E N → ℝ → ℝ, ContinuousOn (uncurry Θ) (V ×ˢ Icc 0 1) ∧
      (∀ p ∈ V, Θ p 0 = θ p) ∧ ∀ p ∈ V, ∀ r ∈ Icc (0 : ℝ) 1,
        HasSquaredPhase (planeVolume N η (planesMap (f r) (t r) p))
          (tangent (planesImage (f r) (t r) V) (planesMap (f r) (t r) p))
          (Circle.exp (2 * Real.pi * Θ p r)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨k, hk, he⟩ := hf.exists_exact h (hb 0 h0) hΦ.contDiff hV.subset hV.isExactFor
  let g (r : ℝ) : PlaneSpace E N → PlaneSpace E N := planesMap (f r) (t r)
  have hg : ContDiff ℝ ∞ (uncurry g) := contDiff_planesMap ht hf.contDiff
  have hfr (r : ℝ) : ContDiff ℝ ∞ (f r) := hf.contDiff.comp (contDiff_prodMk_right r)
  have hfr' (r : ℝ) : ContDiff ℝ ∞ (f' r) := hf.contDiff_inverse.comp (contDiff_prodMk_right r)
  have hT (r : ℝ) (p : PlaneSpace E N) (hp : p ∈ V) : tangent (g r '' V) (g r p) =
      (tangent V p).map (fderiv ℝ (g r) p : PlaneSpace E N →ₗ[ℝ] PlaneSpace E N) :=
    (hV.isSubmanifold_image (hfr r) (hfr' r) (hf.left_inverse r) (hf.right_inverse r)
      (ht' r)).2.2 p hp
  have hg0 (p : PlaneSpace E N) : g 0 p = p :=
    WithLp.ofLp_injective 2 (Prod.ext (hf.zero _)
      ((congrArg (· • p.snd) ht0).trans (one_smul ℝ p.snd)))
  refine exists_continued_grading_of_tangent hV.isSubmanifold zero_le_one
    (fun r _ p _ v _ => eq_zero_of_fderiv_planesMap (ht' r).ne' (hfr r) (hfr' r)
      (hf.left_inverse r)) (fun r _ => hT r) hg.continuous.continuousOn
    (ContDiff.fderiv (f := fun (p : ℝ × PlaneSpace E N) y => g p.1 y) (m := ∞) (n := 0)
      (hg.comp (f := fun q : (ℝ × PlaneSpace E N) × PlaneSpace E N => (q.1.1, q.2)) (by fun_prop))
      contDiff_snd (by simp)).continuous.continuousOn
    (isVolumeFamily_planeVolume h hd hη).continuousOn (fun r hr p hp v hv hvt => ?_) hV.isGrading.1
    fun p hp => ?_
  · have hm : g r p ∈ overPlanes (level G (b r)) N := hf.mapsTo r hr (hV.subset hp)
    have hs (w) (hw : w ∈ tangent (g r '' V) (g r p)) :
        slope (fun q : B × PlaneSpace E N => G (q.1, q.2.fst)) (b r, g r p) w = 0 :=
      (slope_planes h _ _ _).trans (slope_eq_zero_of_mem_tangent h (hb r hr) (V := g r '' V) (by
        rintro _ ⟨q, hq, rfl⟩
        exact hf.mapsTo r hr (hV.subset hq)) (mem_image_of_mem _ hp) hw)
    have hΦr : ContDiff ℝ ∞ (Φ r) := hΦ.contDiff.comp (contDiff_prodMk_right r)
    refine ⟨⟨b r, hb r hr, hm, fun i => hs _ (hvt i)⟩,
      (isVolumeFamily_planeVolume h hd hη).ne_zero_of_symm (Φ := planePotential (Φ r) (M / t r ^ 2))
        (hb r hr) hm (fun i => hs _ (hvt i)) (fun w hw hw0 => ?_) hv fun i j => ?_⟩
    · rw [slope_planes h] at hw
      rw [levi_planePotential hΦr]
      have hMr : 0 < M / t r ^ 2 := div_pos hM (pow_pos (ht' r) 2)
      rcases eq_or_ne w.fst 0 with h1 | h1
      · have h2 : w.snd ≠ 0 := fun h2 => hw0 (WithLp.ofLp_injective 2 (Prod.ext h1 h2))
        have h3 := norm_pos_iff.2 h2
        rw [h1, levi, map_zero, smul_zero, map_zero, add_zero, zero_add]
        positivity
      · exact add_pos_of_pos_of_nonneg (hΦ.levi_pos r hr _ hm _ hw h1) (by positivity)
    · obtain ⟨v', hv', h3⟩ := hT r p hp ▸ hvt i
      obtain ⟨w', hw', h4⟩ := hT r p hp ▸ hvt j
      rw [← h3, ← h4]
      exact fderiv_fderiv_symm_of_exact hV.isSubmanifold (hg.comp (contDiff_prodMk_right r))
        (contDiff_planePotential hΦr _) (hk.comp (contDiff_prodMk_right r))
        (he r hr (t r) (ht' r).ne') hp hv' hw'
  · have h1 : g 0 '' V = V := (image_congr fun q _ => hg0 q).trans (image_id V)
    change HasSquaredPhase (planeVolume N η (g 0 p)) (tangent (g 0 '' V) (g 0 p)) _
    rw [h1, hg0]
    exact hV.isGrading.2 p hp

/-- The parts of resolutions move. -/
theorem IsPotentialMotion.isGradedPotentialPath (hf : IsPotentialMotion G b Φ f f')
    (h : IsTameFamily G O) (hb : b 0 ∈ O) (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hV : V ⊆ overPlanes (level G (b 0)) N) (he : IsExactFor (planePotential (Φ 0) M) V) {A : Set E}
    (hA : IsCompact A ∧ HigherBord.IsSubmanifold d A) {ζ : Fin N → ℂ}
    (hAV : ∀ y ∈ A, planePoint y ζ ∈ V) {Θ : PlaneSpace E N → ℝ → ℝ}
    (hΘ : ContinuousOn (uncurry Θ) (V ×ˢ Icc 0 1)) {α : ℝ} (hp : ∀ y ∈ A, ∀ r ∈ Icc (0 : ℝ) 1,
      HasSquaredPhase (η (f r y)) (tangent (f r '' A) (f r y))
        (Circle.exp (2 * Real.pi * (Θ (planePoint y ζ) r - α)))) :
    IsGradedPotentialPath η (fun r => level G (b r)) Φ A f fun y r => Θ (planePoint y ζ) r - α := by
  obtain ⟨k, hk, he⟩ := hf.exists_exact h hb hΦ hV he
  have hj : ContDiff ℝ ∞ fun y : E => (planePoint y ζ : PlaneSpace E N) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const)
  have hd := differentiable_of_uncurry hf.contDiff
  refine ⟨⟨hA.1, hA.2, hf.contDiff, fun y _ => hf.zero y, fun r hr y hy => hf.mapsTo r hr
    (hV (hAV y hy)), fun r _ => (hf.left_inverse r).injective.injOn, fun r _ y _ v _ hv => ?_,
    fun r y => k r (planePoint y ζ), hk.comp (contDiff_fst.prodMk (hj.comp contDiff_snd)),
    fun r hr y hy v hv => ?_⟩, ?_, hp⟩
  · rw [← fderiv_fderiv_of_leftInverse (differentiable_of_uncurry hf.contDiff_inverse r) (hd r)
      (hf.left_inverse r) y v, hv, map_zero]
  · have h1 := he r hr 1 one_ne_zero _ (hAV y hy) _ (mem_tangent_of_planePoint hAV hv)
    rw [potentialForm_planePotential (differentiable_of_uncurry hΦ r),
      fderiv_planesMap 1 (hd r _)] at h1
    have h2 : liouvilleForm ((1 : ℝ) • WithLp.toLp 2 ζ) ((1 : ℝ) • (0 : EuclideanSpace ℂ (Fin N))) =
      0 := by simp [liouvilleForm, symplecticForm]
    have h3 := (differentiable_of_uncurry hk r _).hasFDerivAt.comp y (hasFDerivAt_planePoint ζ y)
    refine Eq.trans ?_ (h1.trans (DFunLike.congr_fun h3.fderiv v).symm)
    exact (add_zero _).symm.trans
      (congrArg (_ + ·) ((mul_zero _).symm.trans (congrArg (_ * ·) h2.symm)))
  · exact (hΘ.comp (f := fun q : E × ℝ => (planePoint q.1 ζ, q.2)) ((hj.continuous.comp
      continuous_fst).prodMk continuous_snd).continuousOn fun q hq => ⟨hAV _ hq.1, hq.2⟩).sub
        continuousOn_const

/-- **Motions carry graded resolutions** to such, and their parts move through submanifolds that are
exact for the potentials. -/
theorem IsPotentialMotion.exists_isPotentialResolution (hf : IsPotentialMotion G b Φ f f')
    (h : IsTameFamily G O) (hd : finrank ℂ E = d + finrank ℂ W) (hη : IsVolumeFamily G O η)
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O) (hΦ : IsPotentialFamily G b (Icc 0 1) N' Φ) (hM : 0 < M)
    (hV : IsPotentialResolution (level G (b 0)) η (Φ 0) M K a L β V θ ρ) {s : ℝ} (hs : 0 < s) :
    ∃ a' β' θ', IsPotentialResolution (level G (b 1)) η (Φ 1) (M / s ^ 2) (f 1 '' K) a'
        (fun S => f 1 '' L S) β' (planesImage (f 1) s V) θ' (s * ρ) ∧
      (∃ A, IsGradedPotentialPath η (fun r => level G (b r)) Φ K f A ∧ (∀ y ∈ K, A y 0 = a y) ∧
        ∀ y ∈ K, a' (f 1 y) = A y 1) ∧
      ∀ S, ∃ A, IsGradedPotentialPath η (fun r => level G (b r)) Φ (L S) f A ∧
        (∀ y ∈ L S, A y 0 = β S y) ∧ ∀ y ∈ L S, β' S (f 1 y) = A y 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let t (r : ℝ) : ℝ := Real.exp (r * Real.log s)
  have ht0 : t 0 = 1 := by simp [t]
  have ht1 : t 1 = s := by simp [t, Real.exp_log hs]
  have ht (r : ℝ) : 0 < t r := Real.exp_pos _
  obtain ⟨Θ, hΘ, hΘ0, hΘp⟩ := hf.exists_grading h hd hη hb hΦ hM hV
    (t := t) (contDiff_id.mul contDiff_const).exp ht ht0
  have hfr (r : ℝ) : ContDiff ℝ ∞ (f r) := hf.contDiff.comp (contDiff_prodMk_right r)
  have hfr' (r : ℝ) : ContDiff ℝ ∞ (f' r) := hf.contDiff_inverse.comp (contDiff_prodMk_right r)
  have himg (r : ℝ) := hV.toIsTrace.image (hfr r) (hfr' r) (hf.left_inverse r)
    (hf.right_inverse r) (ht r)
  have hsub {A : Set E} (hA : IsCompact A ∧ HigherBord.IsSubmanifold d A) (r : ℝ) :
      IsCompact (f r '' A) ∧ HigherBord.IsSubmanifold d (f r '' A) :=
    ⟨hA.1.image (hfr r).continuous, (FurtherTheory.SymplecticKhovanov.isSubmanifold_image hA.1 hA.2
      (hfr r) (hf.left_inverse r).injective.injOn fun y _ v _ hv => by
        rw [← fderiv_fderiv_of_leftInverse (differentiable_of_uncurry hf.contDiff_inverse r)
          (differentiable_of_uncurry hf.contDiff r) (hf.left_inverse r) y v, hv, map_zero]).1⟩
  let θ' (q : PlaneSpace E N) : ℝ := Θ (planesMap (f' 1) s⁻¹ q) 1
  have hi := planesMap_planesMap (N := N) hs.ne' (hf.left_inverse 1)
  have hθ' (p : PlaneSpace E N) : θ' (planesMap (f 1) s p) = Θ p 1 := congrArg (Θ · 1) (hi p)
  have hg' := contDiff_planesMap_const (N := N) s⁻¹ (hfr' 1)
  have hT := hV.isSubmanifold_image (hfr 1) (hfr' 1) (hf.left_inverse 1) (hf.right_inverse 1) hs
  refine ⟨fun z => θ' (planePoint z 0) - N / 4, fun S z => θ' (planePoint z (corner (s * ρ) S)) -
    ∑ k, if S k then 0 else 1 / 2, θ', ⟨ht1 ▸ himg 1, ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_,
      ?_, hsub hV.part 1, fun S => hsub (hV.parts S) 1⟩,
    ⟨fun y r => Θ (planePoint y 0) r - N / 4, ?_, ?_, ?_⟩,
    fun S => ⟨fun y r => Θ (planePoint y (corner ρ S)) r - ∑ k, if S k then 0 else 1 / 2,
      ?_, ?_, ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hf.mapsTo 1 h1 (hV.subset hp)
  · obtain ⟨k, hk, he⟩ := hf.exists_exact h (hb 0 h0) hΦ.contDiff hV.subset hV.isExactFor
    refine ⟨fun q => k 1 (planesMap (f' 1) s⁻¹ q), hk.comp (contDiff_const.prodMk hg'), ?_⟩
    rintro _ ⟨p, hp, rfl⟩ v hv
    rw [hT.2.2 p hp] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    have h2 := (differentiable_of_uncurry hk 1 _).hasFDerivAt.comp (planesMap (f 1) s p)
      (hg'.differentiable (by simp) _).hasFDerivAt
    refine (he 1 h1 s hs.ne' p hp v hv).trans (Eq.trans ?_ (DFunLike.congr_fun h2.fderiv _).symm)
    rw [ContinuousLinearMap.comp_apply, hi]
    exact congrArg _ (fderiv_fderiv_of_leftInverse (hg'.differentiable (by simp))
      ((contDiff_planesMap_const s (hfr 1)).differentiable (by simp)) hi p v).symm
  · refine ⟨hΘ.comp (f := fun q => (planesMap (f' 1) s⁻¹ q, (1 : ℝ)))
      (hg'.continuous.prodMk continuous_const).continuousOn ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(congrArg (· ∈ V) (hi p)).mpr hp, h1⟩
    · rintro _ ⟨p, hp, rfl⟩
      rw [hθ', ← ht1]
      exact hΘp p hp 1 h1
  · refine hf.isGradedPotentialPath h (hb 0 h0) hΦ.contDiff hV.subset hV.isExactFor hV.part
      (fun y hy => (hV.mem_zero_iff y).2 hy) hΘ fun y hy r hr => ?_
    have h2 := hΘp _ ((hV.mem_zero_iff y).2 hy) r hr
    rw [planesMap_planePoint, smul_zero] at h2
    exact (himg r).hasSquaredPhase_zero (hsub hV.part r).2 (mem_image_of_mem _ hy) h2
  · exact fun y hy => (congrArg (· - _) (hΘ0 _ ((hV.mem_zero_iff y).2 hy))).trans
      (hV.grading_zero y hy).symm
  · intro y _
    have h2 := hθ' (planePoint y 0)
    rw [planesMap_planePoint, smul_zero] at h2
    exact congrArg (· - _) h2
  · refine hf.isGradedPotentialPath h (hb 0 h0) hΦ.contDiff hV.subset hV.isExactFor (hV.parts S)
      (fun y hy => (hV.mem_corner_iff S y).2 hy) hΘ fun y hy r hr => ?_
    have h2 := hΘp _ ((hV.mem_corner_iff S y).2 hy) r hr
    rw [planesMap_planePoint, smul_corner] at h2
    exact (himg r).hasSquaredPhase_corner (hsub (hV.parts S) r).2 (mem_image_of_mem _ hy) h2
  · exact fun y hy => (congrArg (· - _) (hΘ0 _ ((hV.mem_corner_iff S y).2 hy))).trans
      (hV.grading_corner S y hy).symm
  · intro y _
    have h2 := hθ' (planePoint y (corner ρ S))
    rw [planesMap_planePoint, smul_corner] at h2
    exact congrArg (· - _) h2

end SymplecticKhovanov
