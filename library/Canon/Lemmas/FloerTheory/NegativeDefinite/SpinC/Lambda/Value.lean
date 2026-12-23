/-
The end primitives of a Chern cocycle along the boundary of a periodic domain.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.SectionTurn

/-!
# The value of the end primitives from turns and indices

For a structure with a field `T` let a surface be mapped to an end, with a field `u` independent
of `T` over the structure off finitely many points.  On a circle that bounds a disc in the domain
of a reading the primitive by pairs differs from that of the end by minus the turns of `u` against
a lift to spinors over the disc; along a band from a circle to one of the other end it changes by
the cocycle.  The cocycle of the punctured surface that this leaves has, by the relation of the
circles of a domain, the same sum on the circles weighted by the jumps as round the points
weighted by the values: the differences of the end primitives are the turns less the indices.

## Main results

* `FloerTheory.NegativeDefinite.IsPairPrimitive.loopValue_sub_primitive_eq_neg_turns`: a disc.
* `FloerTheory.NegativeDefinite.IsPairPrimitive.defect_eq_across`: a band to the other end.
* `FloerTheory.NegativeDefinite.IsPairPrimitive.sum_jump_value_eq`: the value.
* `FloerTheory.NegativeDefinite.winds_normal_re_add_im`: the turns of a tangent velocity.
-/

open Module Set Function Metric Filter AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass
  EulerVect PoleDegree Bundle HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **The turns of a combination of a tangent field and its quarter turn.** -/
theorem winds_normal_re_add_im {s : ℝ → ℂ × ℂ} {y y' : ℝ → ℝ × ℂ} {r : ℝ → ℂ}
    (hs : Continuous s) (hsp : Periodic s (2 * π)) (hy : Continuous y)
    (hyp : Periodic y (2 * π)) (hy' : Continuous y') (hyp' : Periodic y' (2 * π))
    (hr : Continuous r) (hrp : Periodic r (2 * π))
    (hpos : ∀ θ, 0 < (normal (s θ) (y' θ) / normal (s θ) (y θ)).im) {k m : ℤ}
    (hk : Winds r k) (hm : Winds (fun θ => normal (s θ) (y θ)) m) :
    Winds (fun θ => normal (s θ) ((r θ).re • y θ + (r θ).im • y' θ)) (k + m) := by
  have hν0 : ∀ θ, normal (s θ) (y θ) ≠ 0 := fun θ => by
    obtain ⟨l, -, hle, -⟩ := hm
    exact fun e => Complex.exp_ne_zero (l θ) ((hle θ).trans e)
  have hcn : ∀ {f : ℝ → ℝ × ℂ}, Continuous f → Continuous fun θ => normal (s θ) (f θ) :=
    fun {f} hf => Continuous.comp' (f := fun θ : ℝ => (s θ, f θ))
      (g := fun q : (ℂ × ℂ) × (ℝ × ℂ) => normal q.1 q.2) continuous_normal (hs.prodMk hf)
  have h := (winds_re_add_im_mul ((hcn hy').div (hcn hy) hν0)
    (fun θ => by simp only [Pi.div_apply, hsp θ, hyp θ, hyp' θ]) hpos hr hrp hk).mul hm
  refine (funext fun θ => ?_ : (fun θ => normal (s θ) ((r θ).re • y θ + (r θ).im • y' θ)) = _) ▸ h
  have hadd : ∀ A B : ℝ × ℂ, normal (s θ) (A + B) = normal (s θ) A + normal (s θ) B :=
    fun A B => by simp [normal, map_add]
  rw [hadd, normal_smul, normal_smul]
  have := hν0 θ
  simp only [Pi.div_apply]
  field_simp

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}
  {ψ : singularCochain X ℚ 2} {η : singularCochain S.Pairs ℚ 1}
  {Y : Type} [TopologicalSpace Y] {T : ∀ x : X, TangentSpace (𝓡∂ 4) x}
  {R : SpinC.OrbitReading X Y T}

/-- The reading of the image of the field has no zero. -/
theorem read_J_ne_zero {x : X} (hx : x ∈ R.domain) (hp : x ∉ S.punctures) (hT : T x ≠ 0) :
    R.read x (S.J x (T x)) ≠ 0 := fun e => by
  obtain ⟨c, hc⟩ := R.exists_eq_add x hx (S.J x (T x))
  rw [e, map_zero, zero_add] at hc
  have h2 : (c * c + 1) • T x = 0 := by
    have := S.J_J hp (T x)
    rw [hc, map_smul, hc, smul_smul] at this
    rw [add_smul, one_smul, this, neg_add_cancel]
  nlinarith [(smul_eq_zero.1 h2).resolve_right hT, mul_self_nonneg c]

/-- A vector with a normal coordinate is independent of the field over the structure. -/
theorem linearIndependent_of_normal_ne_zero {x : X} (hx : x ∈ R.domain) (hp : x ∉ S.punctures)
    (hT : T x ≠ 0) {s : ℂ × ℂ} (hs : IsSpinor (R.read x (S.J x (T x))) s)
    {u : TangentSpace (𝓡∂ 4) x} (hu : normal s (R.read x u) ≠ 0) :
    LinearIndependent ℝ ![T x, S.J x (T x), u, S.J x u] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
  have hg' := congrArg (S.J x) hg
  simp only [map_add, map_smul, S.J_J hp, map_zero] at hg'
  have hcd : g 2 = 0 ∧ g 3 = 0 := by
    refine mul_self_add_mul_self_eq_zero.1 ?_
    by_contra hne
    refine hu ?_
    have e : (g 2 * g 2 + g 3 * g 3) • u = (-(g 2 * g 0 + g 3 * g 1)) • T x +
        (-(g 2 * g 1 - g 3 * g 0)) • S.J x (T x) := by
      linear_combination (norm := module) g 2 • hg - g 3 • hg'
    have e' := congrArg (R.read x) e
    simp only [map_add, map_smul, R.read_T x hx, smul_zero, zero_add] at e'
    have hz : normal s (R.read x (S.J x (T x))) = 0 := by
      have hn := hs
      obtain ⟨h1, h2⟩ := hn
      set n := R.read x (S.J x (T x))
      have c1 := congrArg conj h1
      have c2 := congrArg conj h2
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at c1 c2
      rw [normal_eq]
      push_cast at h1 h2
      linear_combination s.1 * h2 - s.2 * h1
    have := congrArg (normal s) e'
    rw [normal_smul, normal_smul, hz, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 hne)
  obtain ⟨h2, h3⟩ := hcd
  have hab : (g 0 * g 0 + g 1 * g 1) • T x = 0 := by
    rw [h2, h3] at hg hg'
    linear_combination (norm := module) g 0 • hg - g 1 • hg'
  obtain ⟨h0, h1⟩ := mul_self_add_mul_self_eq_zero.1 ((smul_eq_zero.1 hab).resolve_right hT)
  intro i
  fin_cases i <;> assumption

/-- **Over a disc the primitive by pairs differs from that of the end by minus the turns.** -/
theorem IsPairPrimitive.loopValue_sub_primitive_eq_neg_turns (h : IsPairPrimitive S ψ η)
    (hR : R.IsPositive oX) {p : closedBall (0 : ℂ) 1 → X} (hdom : ∀ a, p a ∈ R.domain)
    (hp : ∀ a, p a ∉ S.punctures) (hT0 : ∀ a, T (p a) ≠ 0)
    (hT : Continuous fun a => (⟨p a, T (p a)⟩ : TangentBundle (𝓡∂ 4) X))
    {M : Type} [TopologicalSpace M] {j : C(M, X)} {ζ : singularCochain M ℚ 1}
    (hζ : singularCoboundary ℚ M ℚ 1 ζ = singularCochainMap ℚ ℚ 2 j ψ)
    {i : C(closedBall (0 : ℂ) 1, M)} (hi : ∀ a, p a = j (i a))
    {s : closedBall (0 : ℂ) 1 → ℂ × ℂ} (hs : Continuous s)
    (hsn : ∀ a, IsSpinor (R.read (p a) (S.J (p a) (T (p a)))) (s a) ∧ s a ≠ 0)
    {u : ∀ z : Circle, TangentSpace (𝓡∂ 4) (p (discRim z))}
    (hu : Continuous fun z => (⟨p (discRim z), u z⟩ : TangentBundle (𝓡∂ 4) X)) {m : ℤ}
    (hm : Winds (fun θ => normal (s (discRim (Circle.exp θ)))
      (R.read (p (discRim (Circle.exp θ))) (u (Circle.exp θ)))) m) :
    loopValue η (pairSection S (p := fun z => p (discRim z)) (u := fun z => T (p (discRim z)))
        (w := u) (hT.comp discRim.continuous) hu fun _ => hp _) -
      loopValue ζ (i.comp discRim) = -(m : ℚ) := by
  have hpc : Continuous p := (FiberBundle.continuous_proj _ _).comp hT
  set w : ∀ a, TangentSpace (𝓡∂ 4) (p a) := fun a => R.push (p a) (spinorRotation (s a) (0, 1))
    with hw
  have hrot : Continuous fun a => spinorRotation (s a) (0, 1) := by
    simp only [spinorRotation_apply]
    fun_prop
  have hwc : Continuous fun a => (⟨p a, w a⟩ : TangentBundle (𝓡∂ 4) X) :=
    R.continuousOn_push.comp_continuous (f := fun a => (p a, spinorRotation (s a) (0, 1)))
      (hpc.prodMk hrot) fun a => ⟨hdom a, mem_univ _⟩
  set N : closedBall (0 : ℂ) 1 → ℝ := fun a =>
    (Complex.normSq (s a).1 + Complex.normSq (s a).2) ^ 2 with hN
  have hnw : ∀ a, normal (s a) (R.read (p a) (w a)) = (N a : ℂ) := fun a => by
    rw [hw, R.read_push _ (hdom a), normal, spinorRotation_conj]
    simp [N, Complex.real_smul]
  have hN0 : ∀ a, 0 < N a := fun a => pow_pos (normSq_add_pos (hsn a).2) 2
  have hliw : ∀ a, LinearIndependent ℝ ![T (p a), S.J (p a) (T (p a)), w a, S.J (p a) (w a)] :=
    fun a => linearIndependent_of_normal_ne_zero (hdom a) (hp a) (hT0 a) (hsn a).1
      (by rw [hnw]; exact Complex.ofReal_ne_zero.2 (hN0 a).ne')
  obtain ⟨l, hl, hle, hln⟩ := hm
  have hliu : ∀ z, LinearIndependent ℝ ![T (p (discRim z)),
      S.J (p (discRim z)) (T (p (discRim z))), u z, S.J (p (discRim z)) (u z)] := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact linearIndependent_of_normal_ne_zero (hdom _) (hp _) (hT0 _) (hsn _).1
      (fun e => Complex.exp_ne_zero _ ((hle θ).trans e))
  have hc : Continuous fun θ : ℝ => s (discRim (Circle.exp θ)) :=
    hs.comp (discRim.continuous.comp Circle.exp.continuous)
  have hNc : Continuous fun θ : ℝ => N (discRim (Circle.exp θ)) := by
    simp only [hN, Complex.normSq_apply]
    fun_prop
  have h0 : Winds (fun θ => normal (s (discRim (Circle.exp θ)))
      (R.read (p (discRim (Circle.exp θ))) (w (discRim (Circle.exp θ))))) 0 := by
    refine ⟨fun θ => (Real.log (N (discRim (Circle.exp θ))) : ℂ),
      Complex.continuous_ofReal.comp (hNc.log fun θ => (hN0 _).ne'), fun θ => ?_, ?_⟩
    · simp only []
      rw [hnw, ← Complex.ofReal_exp, Real.exp_log (hN0 _)]
    · simp
  have hturn := h.loopValue_sub_eq_turns hR (p := fun z => p (discRim z)) (fun z => hdom _)
    (fun z => hp _) (hT.comp discRim.continuous) (u := u) (w := fun z => w (discRim z)) hu
    (hwc.comp discRim.continuous) hliu hc
    (fun θ => by simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]) (fun θ => hsn _)
    ⟨l, hl, hle, hln⟩ h0
  have hdisc := h.loopValue_disc (s := pairSection S (u := fun a => T (p a)) (w := w) hT hwc hp)
    hliw hζ (i := i) hi
  have e : (pairSection S (p := fun z => p (discRim z)) (u := fun z => T (p (discRim z)))
      (w := fun z => w (discRim z)) (hT.comp discRim.continuous)
      (hwc.comp discRim.continuous) fun z => hp _) =
        (pairSection S (u := fun a => T (p a)) (w := w) hT hwc hp).comp discRim := rfl
  rw [e, hdisc] at hturn
  push_cast at hturn
  linarith

/-- **A band to a circle of the other end.**  If the section over a chain `C` with boundary the
loop `l₁` less the loop `l₀` has on `l₁` the primitive of the other end less `m`, then on `l₀` it
differs from the first end's by the difference of the ends' primitives along `C`, less `m`. -/
theorem IsPairPrimitive.defect_eq_across (h : IsPairPrimitive S ψ η) {A : Type}
    [TopologicalSpace A] (s : C(A, S.Pairs)) (hs : ∀ a, s a ∈ S.independentPairs)
    {l₀ l₁ : C(Circle, A)} {C : singularChain A 2}
    (hC : singularChainBoundary A 2 C = Finsupp.single (SingularSimplex.ofPath (loopPath l₁)) 1 -
      Finsupp.single (SingularSimplex.ofPath (loopPath l₀)) 1)
    {z₀ z₁ : ℚ} {m : ℤ} (h₁ : loopValue η (s.comp l₁) - z₁ = -(m : ℚ)) :
    loopValue η (s.comp l₀) - z₀ =
      z₁ - z₀ - Finsupp.linearCombination ℤ ψ (singularChainPush 2 ((pairPoint S).comp s) C) -
        (m : ℚ) := by
  have hb := h.linearCombination_boundary s hs C
  rw [hC, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul] at hb
  change loopValue _ l₁ - loopValue _ l₀ = _ at hb
  rw [loopValue_map, loopValue_map] at hb
  linarith

variable {F : Type} [TopologicalSpace F] [ChartedSpace ℂ F] [RiemannSurface F]

open scoped Classical in
/-- **The value of the end primitives.**  If along each circle the section differs from the end by
`Λ i` less `m i` and round each point by minus the index, the jumps times `Λ` sum to the jumps
times `m` less the values of the domain times the indices. -/
theorem IsPairPrimitive.sum_jump_value_eq (h : IsPairPrimitive S ψ η) [CompactSpace F]
    {ι : Type*} [Fintype ι] {c : ι → Circle → F} (hc : IsArrangement c) {g : F → ℤ}
    (hg : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, g z = g p) {A : ι → ℤ}
    (hA : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) → HasJump g (c i) θ (A i))
    {P : Finset F} {r : F → ℝ}
    (hr : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target)
    (hdisj : (P : Set F).PairwiseDisjoint
      fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
    (hdc : ∀ q ∈ P, ∀ i,
      Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)) (range (c i)))
    {M : Type} [TopologicalSpace M] {j : C(M, X)} {ζ : singularCochain M ℚ 1}
    (hζ : singularCoboundary ℚ M ℚ 1 ζ = singularCochainMap ℚ ℚ 2 j ψ)
    {i₀ : C(↥(P : Set F)ᶜ, M)} {s : C(↥(P : Set F)ᶜ, S.Pairs)}
    (hs : ∀ a, s a ∈ S.independentPairs) (hsi : ∀ a, (s a).1.proj = j (i₀ a))
    {γ : ι → C(Circle, ↥(P : Set F)ᶜ)} (hγ : ∀ i z, (γ i z : F) = c i z)
    {ρ : P → C(Circle, ↥(P : Set F)ᶜ)}
    (hρ : ∀ (q : P) z, (ρ q z : F) = coordCircle (q : F) (r q) z)
    {ind : P → ℤ} (hind : ∀ q, loopValue η (s.comp (ρ q)) - loopValue ζ (i₀.comp (ρ q)) =
      -(ind q : ℚ))
    {m : ι → ℤ} {Λ : ι → ℚ}
    (hm : ∀ i, loopValue η (s.comp (γ i)) - loopValue ζ (i₀.comp (γ i)) = Λ i - m i) :
    ∑ i, (A i : ℚ) * Λ i = (∑ i, A i * m i - ∑ q : P, g q * ind q : ℤ) := by
  set φ : singularCochain ↥(P : Set F)ᶜ ℚ 1 :=
    singularCochainMap ℚ ℚ 1 s η - singularCochainMap ℚ ℚ 1 i₀ ζ with hφdef
  have e : (pairPoint S).comp s = j.comp i₀ := ContinuousMap.ext hsi
  have hφ : singularCoboundary ℚ _ ℚ 1 φ = 0 := by
    rw [hφdef, map_sub, h.coboundary s hs, ← singularCochainMap_singularCoboundary, hζ, e,
      singularCochainMap_comp, LinearMap.comp_apply, sub_self]
  have hv : ∀ f : C(Circle, ↥(P : Set F)ᶜ),
      loopValue φ f = loopValue η (s.comp f) - loopValue ζ (i₀.comp f) := fun f => by
    rw [← loopValue_map (R := ℚ) η, ← loopValue_map (R := ℚ) ζ]
    rfl
  have hrel := sum_jump_loopValue_eq hc hg hA hr hdisj hdc hφ hγ hρ
  simp only [hv, hm, hind, zsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_neg,
    Finset.sum_neg_distrib] at hrel
  push_cast
  linarith

end FloerTheory.NegativeDefinite

end
