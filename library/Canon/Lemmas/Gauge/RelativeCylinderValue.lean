/-
Values of a pair of cochains on paths of classifying maps over a manifold with a marked curve.
-/
import Canon.Lemmas.Gauge.CylinderValue
import Canon.Lemmas.Geometry.Manifold.PairCylinderCochain

/-!
# Paths of classifying maps relative to a section over the boundary

In the setting of paths of maps that pull `Θ` back to `A`, let in addition `s` be a lift to `Q`
of a map `j : S → Y`, let `η` be a three-form on `P` that pulls back to zero along the restrictions
of such families to `s`, and let `β` be a homomorphism on two-chains of `P` with
`β (∂c) = h (π c) - ∫_c η` modulo the integers. For a chain `y` of `Y` with boundary `j z` a path
has the value of `h` on the cylinder over `y` plus the value of `β` on the cylinder over `z`. This
value depends only on the ends, is additive, and changes with the chain by the values at the ends.

## Main results

* `PrincipalBundle.cochain_pair_closed_eq_zero`: a closed path has value zero.
* `PrincipalBundle.cochain_pair_eq_of_ends`: paths with the same ends have the same value.
* `PrincipalBundle.cochain_pair_add`: the values of the three paths of a triangle add up.
* `PrincipalBundle.cochain_pair_change_cycle`: the change of the chain.
* `PrincipalBundle.cochain_pair_transition_add`: transitions compose.
-/

open Bundle MulOpposite Set Manifold Manifold.SmoothSimplex
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]
  {ES : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type} [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S : Type} [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IS ∞ S]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {Θ : ∀ x : P.E, TangentSpace IP x →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ x : Q.E, TangentSpace IQ x →L[ℝ] GroupLieAlgebra I G}
  {j : S → Y} {sec : S → Q.E}

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] [IsManifold IS ∞ S] in
/-- The restriction of a family to a lift of a map is smooth. -/
theorem contMDiff_comp_lift (hsec : ContMDiff IS IQ ∞ sec) {K : X × Q.E → P.E}
    (hK : ContMDiff (IX.prod IQ) IP ∞ K) :
    ContMDiff (IX.prod IS) IP ∞ fun w : X × S => K (w.1, sec w.2) :=
  hK.comp (contMDiff_fst.prodMk (hsec.comp contMDiff_snd))

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] [IsManifold IS ∞ S] [IsManifold IB ∞ B]
  [IsManifold IY ∞ Y] [TopologicalSpace S] [TopologicalSpace X] in
/-- The base of a family restricted to a lift. -/
theorem proj_comp_lift (hsecj : ∀ x, Q.proj (sec x) = j x) {K : X × Q.E → P.E} {k : X × Y → B}
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q))) (t : X) (x : S) :
    P.proj (K (t, sec x)) = k (t, j x) := by
  rw [← hkK, hsecj]

variable [LieGroup I ∞ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ EY]
  {pol : LieGroup.invariantForms I G 2} {Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ}
  {η : (p : P.E) → TangentSpace IP p [⋀^Fin 3]→L[ℝ] ℝ}
  (hdim : Module.finrank ℝ EY < 4) (hP : P.IsSmooth IB I IP) (hQ : Q.IsSmooth IY I IQ)
  (hΘ : P.IsConnection I IP hP Θ)
  (hΩ : Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ)
  (hsec : ContMDiff IS IQ ∞ sec) (hsecj : ∀ x, Q.proj (sec x) = j x) (hj : ContMDiff IS IY ∞ j)
  (hη : ∀ {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    (IX : ModelWithCorners ℝ EX HX) {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] (K : X × Q.E → P.E), PullsBackToProd IX Θ A K →
      Manifold.pullback (IX.prod IS) IP (fun w : X × S => K (w.1, sec w.2)) η = 0)
  {h : (SmoothSimplex IB B 3 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  {β : (SmoothSimplex IP P.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  (hh : ∀ C : SmoothSimplex IB B 4 →₀ ℤ,
    h (chainBoundary 3 C) = (chainIntegral IB Ω C : AddCircle (1 : ℝ)))
  (hβ : ∀ c : SmoothSimplex IP P.E 3 →₀ ℤ, β (chainBoundary 2 c) =
    h (pushChain hP.contMDiff_proj 3 c) - (chainIntegral IP η c : AddCircle (1 : ℝ)))
  (hY₃ : ∀ x : SmoothSimplex IY Y 3 →₀ ℤ, chainBoundary 2 x = 0 → ∃ D, chainBoundary 3 D = x)
  (hS₂ : ∀ x : SmoothSimplex IS S 2 →₀ ℤ, chainBoundary 1 x = 0 → ∃ d, chainBoundary 2 d = x)
  (hplane : ∃ L : ℂ × Q.E → P.E, PullsBackToProd 𝓘(ℝ, ℂ) Θ A L)
  (hcircle : ∀ L L' : Circle × Q.E → P.E, PullsBackToProd (𝓡 1) Θ A L →
    PullsBackToProd (𝓡 1) Θ A L' → ∃ T : (ℝ × Circle) × Q.E → P.E,
      PullsBackToProd (𝓘(ℝ, ℝ).prod (𝓡 1)) Θ A T ∧
        (∀ z q, T ((0, z), q) = L (z, q)) ∧ ∀ z q, T ((1, z), q) = L' (z, q))

include hdim hQ hΘ hΩ hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle in
/-- The value on the cylinders of a loop over a relative cycle and a cycle of the circle is
zero. -/
theorem cochain_pair_circle_eq_zero {L : Circle × Q.E → P.E}
    (hL : PullsBackToProd (𝓡 1) Θ A L) {kL : Circle × Y → B}
    (hkL : ContMDiff ((𝓡 1).prod IY) IB ∞ kL)
    (hkLL : ∀ x q, kL (x, Q.proj q) = P.proj (L (x, q)))
    {s : SmoothSimplex (𝓡 1) Circle 1 →₀ ℤ} (hs : chainBoundary 0 s = 0)
    {y : SmoothSimplex IY Y 2 →₀ ℤ} {z : SmoothSimplex IS S 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hj 1 z) (hz : chainBoundary 0 z = 0) :
    h (pushChain hkL 3 (crossOne 2 s y)) +
      β (pushChain (contMDiff_comp_lift hsec hL.1) 2 (crossOne 1 s z)) = 0 := by
  obtain ⟨L', hLp⟩ := hplane
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) := by
    have := finrank_real_complex_fact'
    exact contMDiff_coe_sphere (E := ℂ) (n := 1)
  obtain ⟨T, hT, hT0, hT1⟩ := hcircle _ _ hL (hLp.reparam hc)
  obtain ⟨kp, hkp, hkpL, hkp0⟩ := hLp.exists_base hdim hP hQ hΘ hΩ
  obtain ⟨kT, hkT, hkTT, hkT0⟩ := hT.exists_base hdim hP hQ hΘ hΩ
  let ρ : ℝ × (Circle × Y) → (ℝ × Circle) × Y := fun w => ((w.1, w.2.1), w.2.2)
  let ρ' : ℝ × (Circle × S) → (ℝ × Circle) × S := fun w => ((w.1, w.2.1), w.2.2)
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod IY)) ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod IY) ∞ ρ :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hρ' : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod IS)) ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod IS) ∞ ρ' :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hTs := contMDiff_comp_lift hsec hT.1
  exact cochain_pair_loop_eq_zero hh hβ hY₃ hS₂ hj hc hkp hkp0 (contMDiff_comp_lift hsec hLp.1)
    (hη _ _ hLp) (proj_comp_lift hsecj hkpL) (hkT.comp hρ)
    (by rw [Manifold.pullback_comp (hkT.mdifferentiable (by simp))
      (hρ.mdifferentiable (by simp)), hkT0, Manifold.pullback_zero])
    (hTs.comp hρ')
    (by rw [Manifold.pullback_comp (hTs.mdifferentiable (by simp))
      (hρ'.mdifferentiable (by simp)), hη _ _ hT, Manifold.pullback_zero])
    (fun t p => proj_comp_lift hsecj hkTT (t, p.1) p.2)
    hkL (fun p => by
      obtain ⟨x, y⟩ := p
      obtain ⟨q, rfl⟩ := Q.surjective_proj y
      simp [ρ, hkTT, hT0, hkLL])
    (fun p => by
      obtain ⟨x, y⟩ := p
      obtain ⟨q, rfl⟩ := Q.surjective_proj y
      simp [ρ, hkTT, hT1, hkpL])
    (contMDiff_comp_lift hsec hL.1) (fun p => hT0 p.1 (sec p.2)) (fun p => hT1 p.1 (sec p.2))
    hs hy hz

include hdim hQ hΘ hΩ hsecj hj hη hh hβ in
/-- The values on the sides of a square swept by a family with two parameters. -/
theorem cochain_pair_square
    {T : (ℝ × ℝ) × Q.E → P.E} (hT : PullsBackToProd (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) Θ A T)
    {K₀ K₁ L₀ L₁ : ℝ × Q.E → P.E} (hK₀ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K₀)
    (hK₁ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K₁) (hL₀ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A L₀)
    (hL₁ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A L₁)
    (a₀ : ∀ t q, T ((0, t), q) = K₀ (t, q)) (a₁ : ∀ t q, T ((1, t), q) = K₁ (t, q))
    (b₀ : ∀ t q, T ((t, 0), q) = L₀ (t, q)) (b₁ : ∀ t q, T ((t, 1), q) = L₁ (t, q))
    {k₀ k₁ l₀ l₁ : ℝ × Y → B}
    (hk₀ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k₀) (hk₁ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k₁)
    (hl₀ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l₀) (hl₁ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l₁)
    (hk₀K : ∀ t q, k₀ (t, Q.proj q) = P.proj (K₀ (t, q)))
    (hk₁K : ∀ t q, k₁ (t, Q.proj q) = P.proj (K₁ (t, q)))
    (hl₀L : ∀ t q, l₀ (t, Q.proj q) = P.proj (L₀ (t, q)))
    (hl₁L : ∀ t q, l₁ (t, Q.proj q) = P.proj (L₁ (t, q)))
    {y : SmoothSimplex IY Y 2 →₀ ℤ} {z : SmoothSimplex IS S 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hj 1 z) (hz : chainBoundary 0 z = 0) :
    (h (pushChain hl₁ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        β (pushChain (contMDiff_comp_lift hsec hL₁.1) 2 (crossOne 1 (Finsupp.single unitPath 1) z))) -
      (h (pushChain hl₀ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        β (pushChain (contMDiff_comp_lift hsec hL₀.1) 2
          (crossOne 1 (Finsupp.single unitPath 1) z))) =
    (h (pushChain hk₁ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        β (pushChain (contMDiff_comp_lift hsec hK₁.1) 2 (crossOne 1 (Finsupp.single unitPath 1) z))) -
      (h (pushChain hk₀ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        β (pushChain (contMDiff_comp_lift hsec hK₀.1) 2
          (crossOne 1 (Finsupp.single unitPath 1) z))) := by
  obtain ⟨kT, hkT, hkTT, hkT0⟩ := hT.exists_base hdim hP hQ hΘ hΩ
  let ρ : ℝ × (ℝ × Y) → (ℝ × ℝ) × Y := fun w => ((w.1, w.2.1), w.2.2)
  let ρ' : ℝ × (ℝ × S) → (ℝ × ℝ) × S := fun w => ((w.1, w.2.1), w.2.2)
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IY)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod IY) ∞ ρ :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hρ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IS)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod IS) ∞ ρ' :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hTs := contMDiff_comp_lift hsec hT.1
  have hJ : ContMDiff (𝓘(ℝ, ℝ).prod IS) (𝓘(ℝ, ℝ).prod IY) ∞ (Prod.map (id : ℝ → ℝ) j) :=
    contMDiff_id.prodMap hj
  have e := cochain_pair_homotopy hh hβ hJ (hkT.comp hρ)
    (by rw [Manifold.pullback_comp (hkT.mdifferentiable (by simp))
      (hρ.mdifferentiable (by simp)), hkT0, Manifold.pullback_zero])
    (hTs.comp hρ')
    (by rw [Manifold.pullback_comp (hTs.mdifferentiable (by simp))
      (hρ'.mdifferentiable (by simp)), hη _ _ hT, Manifold.pullback_zero])
    (fun t p => proj_comp_lift hsecj hkTT (t, p.1) p.2)
    (crossOne 2 (Finsupp.single unitPath 1) y) (crossOne 1 (Finsupp.single unitPath 1) z)
  have hid : ∀ c : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 →₀ ℤ,
      pushChain (f := id) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id 1 c = c :=
    pushChain_eq_self contMDiff_id (fun _ => rfl) 1
  have hC := chainBoundary_crossOne_two (I := 𝓘(ℝ, ℝ)) (J := IY) unitPath y
  rw [hy, ← hid (Finsupp.single unitPath 1), crossOne_pushChain, hid] at hC
  have hc := chainBoundary_crossOne_one (I := 𝓘(ℝ, ℝ)) (J := IS) unitPath z
  rw [hz, map_zero, add_zero] at hc
  have sideY : ∀ (t : ℝ) (l : ℝ × Y → B) (hl : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l),
      (∀ u x, kT ((u, t), x) = l (u, x)) →
      pushChain (hkT.comp hρ) 3 (crossOne 2 (Finsupp.single unitPath 1)
          (pushChain (J := 𝓘(ℝ, ℝ).prod IY) (f := fun x => (t, x))
            (contMDiff_const.prodMk contMDiff_id) 2 y)) =
        pushChain hl 3 (crossOne 2 (Finsupp.single unitPath 1) y) := by
    intro t l hl hgl
    rw [pushChain_crossOne_pushChain]
    exact pushChain_congr _ _ (fun p : ℝ × Y => hgl p.1 p.2) 3 _
  have sideS : ∀ (t : ℝ) (L : ℝ × Q.E → P.E) (hL : PullsBackToProd 𝓘(ℝ, ℝ) Θ A L),
      (∀ u q, T ((u, t), q) = L (u, q)) →
      pushChain (hTs.comp hρ') 2 (crossOne 1 (Finsupp.single unitPath 1)
          (pushChain (J := 𝓘(ℝ, ℝ).prod IS) (f := fun x => (t, x))
            (contMDiff_const.prodMk contMDiff_id) 1 z)) =
        pushChain (contMDiff_comp_lift hsec hL.1) 2 (crossOne 1 (Finsupp.single unitPath 1) z) := by
    intro t L hL hgl
    rw [pushChain_crossOne_pushChain]
    exact pushChain_congr _ _ (fun p : ℝ × S => hgl p.1 (sec p.2)) 2 _
  have hl : ∀ (t : ℝ) (L : ℝ × Q.E → P.E) (l : ℝ × Y → B),
      (∀ u q, T ((u, t), q) = L (u, q)) → (∀ u q, l (u, Q.proj q) = P.proj (L (u, q))) →
      ∀ u x, kT ((u, t), x) = l (u, x) := by
    intro t L l hTL hlL u x
    obtain ⟨q, rfl⟩ := Q.surjective_proj x
    rw [hkTT, hTL, hlL]
  rw [hC, hc] at e
  simp only [map_sub] at e
  rw [sideY _ l₁ hl₁ (by simpa [unitPath_vertex_one] using hl 1 L₁ l₁ b₁ hl₁L),
    sideY _ l₀ hl₀ (by simpa [unitPath_vertex_zero] using hl 0 L₀ l₀ b₀ hl₀L),
    sideS _ L₁ hL₁ (by simpa [unitPath_vertex_one] using b₁),
    sideS _ L₀ hL₀ (by simpa [unitPath_vertex_zero] using b₀)] at e
  rw [pushChain_congr (f := fun x => (kT ∘ ρ) (1, x)) (f' := k₁) _ hk₁ (fun p => by
      obtain ⟨t, x⟩ := p
      obtain ⟨q, rfl⟩ := Q.surjective_proj x
      show kT (((1 : ℝ), t), Q.proj q) = _
      rw [hkTT, a₁, hk₁K]),
    pushChain_congr (f := fun x => (kT ∘ ρ) (0, x)) (f' := k₀) _ hk₀ (fun p => by
      obtain ⟨t, x⟩ := p
      obtain ⟨q, rfl⟩ := Q.surjective_proj x
      show kT (((0 : ℝ), t), Q.proj q) = _
      rw [hkTT, a₀, hk₀K]),
    pushChain_congr (f := fun x => ((fun w : (ℝ × ℝ) × S => T (w.1, sec w.2)) ∘ ρ') (1, x))
      (f' := fun w : ℝ × S => K₁ (w.1, sec w.2)) _
      (contMDiff_comp_lift hsec hK₁.1) (fun p => a₁ p.1 (sec p.2)),
    pushChain_congr (f := fun x => ((fun w : (ℝ × ℝ) × S => T (w.1, sec w.2)) ∘ ρ') (0, x))
      (f' := fun w : ℝ × S => K₀ (w.1, sec w.2)) _
      (contMDiff_comp_lift hsec hK₀.1) (fun p => a₀ p.1 (sec p.2))] at e
  rw [← e]
  abel

include hdim hQ hΘ hΩ hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle in
/-- The value of a closed path is zero. -/
theorem cochain_pair_closed_eq_zero {K : ℝ × Q.E → P.E}
    (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K) (hclosed : ∀ q, K (0, q) = K (1, q)) {k : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    {y : SmoothSimplex IY Y 2 →₀ ℤ} {z : SmoothSimplex IS S 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hj 1 z) (hz : chainBoundary 0 z = 0) :
    h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
      β (pushChain (contMDiff_comp_lift hsec hK.1) 2
        (crossOne 1 (Finsupp.single unitPath 1) z)) = 0 := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := Real.exists_flat_ends
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun w : ℝ × ℝ => (1 - w.1) * φ w.2 + w.1 * w.2 := by
    have hc : ContDiff ℝ ∞ fun w : ℝ × ℝ => (1 - w.1) * φ w.2 + w.1 * w.2 :=
      ((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
        (contDiff_fst.mul contDiff_snd)
    exact hc.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hend : PullsBackToProd 𝓘(ℝ, ℝ) Θ A fun z : ℝ × Q.E => K (0, z.2) :=
    hK.reparam (f := fun _ : ℝ => (0 : ℝ)) contMDiff_const
  have hKφ := hK.reparam hφ.contMDiff
  have hkφ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ fun p : ℝ × Y => k (φ p.1, p.2) :=
    hk.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hcc : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ fun p : ℝ × Y => k (0, p.2) :=
    hk.comp (contMDiff_const.prodMk contMDiff_snd)
  have e := cochain_pair_square hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ
    (hK.reparam hσ) hKφ hK hend hend (fun t q => by simp) (fun t q => by simp)
    (fun t q => by simp [hφ0 0 (by norm_num)])
    (fun t q => by simp [hφ1 1 (by norm_num), hclosed])
    hkφ hk hcc hcc (fun t q => hkK _ q) hkK (fun _ q => hkK _ q) (fun _ q => hkK _ q) hy hz
  rw [sub_self, eq_comm, sub_eq_zero] at e
  rw [e]
  obtain ⟨ψ, hψ, hloc, hψe⟩ := Circle.exists_contMDiff_of_flat_ends hKφ.1 (F := fun q => K (0, q))
    (fun t ht q => by simp [hφ0 t ht]) (fun t ht q => by simp [hφ1 t ht, hclosed])
  have hL : PullsBackToProd (𝓡 1) Θ A fun p : Circle × Q.E => K (φ (ψ p.1), p.2) := by
    refine ⟨hψ, fun g x q => hK.2.1 g _ q, fun p => ?_⟩
    obtain ⟨ψ', hψ', hev⟩ := hloc p.1
    have hd : (fun w : Circle × Q.E => K (φ (ψ w.1), w.2)) =ᶠ[𝓝 p]
        fun w => K (φ (ψ' w.1), w.2) := by
      filter_upwards [(continuous_fst.tendsto p).eventually hev] with r hr
      exact hr r.2
    rw [hd.mfderiv_eq]
    have hv : K (φ (ψ p.1), p.2) = K (φ (ψ' p.1), p.2) := hd.self_of_nhds
    have key := comp_mfderiv_reparam hKφ.1 hKφ.2.2 (f := ψ') (z := p)
      (hψ'.mdifferentiableAt (by simp))
    have hΘv : (Θ (K (φ (ψ p.1), p.2)) : EP →L[ℝ] GroupLieAlgebra I G) =
        Θ (K (φ (ψ' p.1), p.2)) := by rw [hv]
    exact (congrArg (fun l : EP →L[ℝ] GroupLieAlgebra I G =>
      l ∘L (mfderiv ((𝓡 1).prod IQ) IP (fun w : Circle × Q.E => K (φ (ψ' w.1), w.2)) p :
        (EuclideanSpace ℝ (Fin 1) × EQ) →L[ℝ] EP)) hΘv).trans key
  obtain ⟨kL, hkL, hkLL, -⟩ := hL.exists_base hdim hP hQ hΘ hΩ
  let s : SmoothSimplex (𝓡 1) Circle 1 →₀ ℤ :=
    pushChain Circle.contMDiff_exp_affine 1 (Finsupp.single unitPath 1)
  have hs : chainBoundary 0 s = 0 := by
    rw [show s = _ from rfl, chainBoundary_pushChain,
      show chainBoundary 0 (Finsupp.single unitPath 1) = _ from
        smoothSingularChainComplex.d_hom_single_one 𝓘(ℝ, ℝ) ℝ unitPath]
    erw [map_sub]
    simp only [pushChain_single]
    rw [sub_eq_zero]
    refine congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (Subtype.ext (funext fun x => ?_))
    have : Circle.exp (π * (2 * 1 - 1)) = Circle.exp (π * (2 * 0 - 1)) := by
      rw [show π * (2 * 1 - 1) = π * (2 * 0 - 1) + 2 * π by ring, Circle.exp_add,
        Circle.exp_two_pi, mul_one]
    rw [unitPath_vertex_one, unitPath_vertex_zero]
    exact this
  have hzero := cochain_pair_circle_eq_zero hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hY₃ hS₂
    hplane hcircle hL hkL hkLL hs hy hz
  rw [← hzero]
  conv_rhs => rw [← pushChain_eq_self (I := IY) contMDiff_id (fun _ => rfl) 2 y,
    ← pushChain_eq_self (I := IS) contMDiff_id (fun _ => rfl) 1 z]
  rw [show s = _ from rfl, crossOne_pushChain, crossOne_pushChain, pushChain_pushChain,
    pushChain_pushChain]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg h (pushChain_crossOne_congr_of_eqOn _ _ (fun t ht x => ?_) 2 y).symm
    obtain ⟨q, rfl⟩ := Q.surjective_proj x
    show kL (Circle.exp (π * (2 * t - 1)), Q.proj q) = k (φ t, Q.proj q)
    rw [hkLL, hkK]
    exact congrArg P.proj (hψe t ht q)
  · exact congrArg β (pushChain_crossOne_congr_of_eqOn _ _
      (fun t ht x => hψe t ht (sec x)) 1 z).symm

variable (hline : ∀ K K' : ℝ × Q.E → P.E, PullsBackToProd 𝓘(ℝ, ℝ) Θ A K →
    PullsBackToProd 𝓘(ℝ, ℝ) Θ A K' → ∃ T : (ℝ × ℝ) × Q.E → P.E,
      PullsBackToProd (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) Θ A T ∧
        (∀ t q, T ((0, t), q) = K (t, q)) ∧ ∀ t q, T ((1, t), q) = K' (t, q))

include hdim hQ hΘ hΩ hsecj hj hη hh hβ hline in
/-- The values on the sides of the square that a homotopy of two paths sweeps. -/
theorem cochain_pair_sub_eq {K K' : ℝ × Q.E → P.E} (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K)
    (hK' : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K') {k k' : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) (hk' : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k')
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    (hk'K : ∀ t q, k' (t, Q.proj q) = P.proj (K' (t, q)))
    {y : SmoothSimplex IY Y 2 →₀ ℤ} {z : SmoothSimplex IS S 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hj 1 z) (hz : chainBoundary 0 z = 0) :
    ∃ (L₀ L₁ : ℝ × Q.E → P.E) (l₀ l₁ : ℝ × Y → B)
      (hl₀ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l₀) (hl₁ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l₁)
      (hL₀ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A L₀) (hL₁ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A L₁),
      (∀ t q, l₀ (t, Q.proj q) = P.proj (L₀ (t, q))) ∧
      (∀ t q, l₁ (t, Q.proj q) = P.proj (L₁ (t, q))) ∧
      (∀ q, L₀ (0, q) = K (0, q)) ∧ (∀ q, L₀ (1, q) = K' (0, q)) ∧
      (∀ q, L₁ (0, q) = K (1, q)) ∧ (∀ q, L₁ (1, q) = K' (1, q)) ∧
      (h (pushChain hl₁ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
          β (pushChain (contMDiff_comp_lift hsec hL₁.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z))) -
        (h (pushChain hl₀ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
          β (pushChain (contMDiff_comp_lift hsec hL₀.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z))) =
      (h (pushChain hk' 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
          β (pushChain (contMDiff_comp_lift hsec hK'.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z))) -
        (h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
          β (pushChain (contMDiff_comp_lift hsec hK.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z))) := by
  obtain ⟨T, hT, hT0, hT1⟩ := hline K K' hK hK'
  obtain ⟨kT, hkT, hkTT, -⟩ := hT.exists_base hdim hP hQ hΘ hΩ
  have hside : ∀ t : ℝ, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun s : ℝ => (s, t) :=
    fun _ => contMDiff_id.prodMk contMDiff_const
  have hl : ∀ t : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ fun p : ℝ × Y => kT ((p.1, t), p.2) :=
    fun t => hkT.comp (((hside t).comp contMDiff_fst).prodMk contMDiff_snd)
  exact ⟨_, _, _, _, hl 0, hl 1, hT.reparam (hside 0), hT.reparam (hside 1),
    fun t q => hkTT _ q, fun t q => hkTT _ q, hT0 0, hT1 0, hT0 1, hT1 1,
    cochain_pair_square hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hT hK hK'
      (hT.reparam (hside 0)) (hT.reparam (hside 1)) hT0 hT1 (fun _ _ => rfl) (fun _ _ => rfl)
      hk hk' (hl 0) (hl 1) hkK hk'K (fun t q => hkTT _ q) (fun t q => hkTT _ q) hy hz⟩

include hdim hQ hΘ hΩ hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle hline in
/-- Two paths with the same ends have the same value. -/
theorem cochain_pair_eq_of_ends {K K' : ℝ × Q.E → P.E} (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K)
    (hK' : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K') (e₀ : ∀ q, K (0, q) = K' (0, q))
    (e₁ : ∀ q, K (1, q) = K' (1, q)) {k k' : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) (hk' : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k')
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    (hk'K : ∀ t q, k' (t, Q.proj q) = P.proj (K' (t, q)))
    {y : SmoothSimplex IY Y 2 →₀ ℤ} {z : SmoothSimplex IS S 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hj 1 z) (hz : chainBoundary 0 z = 0) :
    h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        β (pushChain (contMDiff_comp_lift hsec hK.1) 2
          (crossOne 1 (Finsupp.single unitPath 1) z)) =
      h (pushChain hk' 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        β (pushChain (contMDiff_comp_lift hsec hK'.1) 2
          (crossOne 1 (Finsupp.single unitPath 1) z)) := by
  obtain ⟨L₀, L₁, l₀, l₁, hl₀, hl₁, hL₀, hL₁, hlL₀, hlL₁, a₀, b₀, a₁, b₁, e⟩ :=
    cochain_pair_sub_eq hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hline hK hK' hk hk' hkK hk'K hy hz
  rw [cochain_pair_closed_eq_zero hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle
      hL₀ (fun q => by rw [a₀, b₀, e₀]) hl₀ hlL₀ hy hz,
    cochain_pair_closed_eq_zero hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle
      hL₁ (fun q => by rw [a₁, b₁, e₁]) hl₁ hlL₁ hy hz, sub_self, eq_comm, sub_eq_zero] at e
  exact e.symm

include hdim hQ hΘ hΩ hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle hline in
/-- The value of a third path of a triangle is the sum of the values of the other two. -/
theorem cochain_pair_add {K J M : ℝ × Q.E → P.E} (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K)
    (hJ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A J) (hM : PullsBackToProd 𝓘(ℝ, ℝ) Θ A M)
    (e₀ : ∀ q, K (0, q) = M (0, q)) (e₁ : ∀ q, K (1, q) = J (0, q))
    (e₂ : ∀ q, J (1, q) = M (1, q)) {k l m : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) (hl : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ m)
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    (hlJ : ∀ t q, l (t, Q.proj q) = P.proj (J (t, q)))
    (hmM : ∀ t q, m (t, Q.proj q) = P.proj (M (t, q)))
    {y : SmoothSimplex IY Y 2 →₀ ℤ} {z : SmoothSimplex IS S 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hj 1 z) (hz : chainBoundary 0 z = 0) :
    h (pushChain hm 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        β (pushChain (contMDiff_comp_lift hsec hM.1) 2
          (crossOne 1 (Finsupp.single unitPath 1) z)) =
      (h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
          β (pushChain (contMDiff_comp_lift hsec hK.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z))) +
        (h (pushChain hl 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
          β (pushChain (contMDiff_comp_lift hsec hJ.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z))) := by
  obtain ⟨L₀, L₁, l₀, l₁, hl₀, hl₁, hL₀, hL₁, hlL₀, hlL₁, a₀, b₀, a₁, b₁, e⟩ :=
    cochain_pair_sub_eq hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hline hK hM hk hm hkK hmM hy hz
  rw [cochain_pair_closed_eq_zero hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle
      hL₀ (fun q => by rw [a₀, b₀, e₀]) hl₀ hlL₀ hy hz, sub_zero,
    cochain_pair_eq_of_ends hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle hline
      hL₁ hJ (fun q => by rw [a₁, e₁]) (fun q => by rw [b₁, e₂]) hl₁ hl hlL₁ hlJ hy hz] at e
  rw [e, add_sub_cancel]

include hdim hQ hΘ hΩ hsecj hj hη hh hβ in
/-- Changing the chain by a boundary and a chain of the curve changes the value of a path by the
difference of the values at its ends. -/
theorem cochain_pair_change_cycle {K : ℝ × Q.E → P.E} (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K)
    {k : ℝ × Y → B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    {y y' : SmoothSimplex IY Y 2 →₀ ℤ} {z z' : SmoothSimplex IS S 1 →₀ ℤ}
    {w : SmoothSimplex IY Y 3 →₀ ℤ} {v : SmoothSimplex IS S 2 →₀ ℤ}
    (hw : chainBoundary 2 w + pushChain hj 2 v = y' - y) (hv : chainBoundary 1 v = z' - z) :
    h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y')) +
        β (pushChain (contMDiff_comp_lift hsec hK.1) 2
          (crossOne 1 (Finsupp.single unitPath 1) z')) =
      h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
          β (pushChain (contMDiff_comp_lift hsec hK.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z)) +
        ((h (pushChain (f := fun x => k (1, x)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3
              w) +
            β (pushChain (f := fun x => K (1, sec x))
              ((contMDiff_comp_lift hsec hK.1).comp (contMDiff_const.prodMk contMDiff_id)) 2 v)) -
          (h (pushChain (f := fun x => k (0, x)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3
              w) +
            β (pushChain (f := fun x => K (0, sec x))
              ((contMDiff_comp_lift hsec hK.1).comp (contMDiff_const.prodMk contMDiff_id)) 2
                v))) := by
  obtain ⟨k', hk', hk'K, hk0⟩ := hK.exists_base hdim hP hQ hΘ hΩ
  obtain rfl : k = k' := baseMap_eq hkK hk'K
  rw [← cochain_pair_homotopy hh hβ hj hk hk0 (contMDiff_comp_lift hsec hK.1) (hη _ _ hK)
    (proj_comp_lift hsecj hkK) w v, hw, hv, map_sub, map_sub, map_sub, map_sub, map_sub, map_sub]
  abel

include hdim hQ hΘ hΩ hsec hsecj hj hη hh hβ hY₃ hS₂ in
/-- The value at a map of changes of a chain depends only on what they change. -/
theorem cochain_pair_change_eq {F : Q.E → P.E} (hF : PullsBackToProd 𝓘(ℝ, ℝ) Θ A fun z : ℝ × Q.E => F z.2)
    {f : Y → B} (hf : ContMDiff IY IB ∞ f) (hfF : ∀ q, f (Q.proj q) = P.proj (F q))
    (hFs : ContMDiff IS IP ∞ fun x => F (sec x))
    {w w' : SmoothSimplex IY Y 3 →₀ ℤ} {v v' : SmoothSimplex IS S 2 →₀ ℤ}
    (hw : chainBoundary 2 w + pushChain hj 2 v = chainBoundary 2 w' + pushChain hj 2 v')
    (hv : chainBoundary 1 v = chainBoundary 1 v') :
    h (pushChain hf 3 w) + β (pushChain hFs 2 v) =
      h (pushChain hf 3 w') + β (pushChain hFs 2 v') := by
  obtain ⟨k, hk, hkK, hk0⟩ := hF.exists_base hdim hP hQ hΘ hΩ
  have hz : ContMDiff IY (𝓘(ℝ, ℝ).prod IY) ∞ fun x : Y => ((0 : ℝ), x) :=
    contMDiff_const.prodMk contMDiff_id
  have hz' : ContMDiff IS (𝓘(ℝ, ℝ).prod IS) ∞ fun x : S => ((0 : ℝ), x) :=
    contMDiff_const.prodMk contMDiff_id
  have hfk : f = k ∘ fun x : Y => ((0 : ℝ), x) := funext fun x => by
    obtain ⟨q, rfl⟩ := Q.surjective_proj x
    exact (hfF q).trans (hkK 0 q).symm
  rw [← sub_eq_zero, add_sub_add_comm, ← map_sub, ← map_sub, ← map_sub, ← map_sub]
  refine cochain_pair_cycle_eq_zero hh hβ hY₃ hS₂ hj hf ?_ hFs ?_
    (fun x => (hfF (sec x)).symm.trans (congrArg f (hsecj x))) ?_ ?_
  · rw [hfk, Manifold.pullback_comp (hk.mdifferentiable (by simp))
      (hz.mdifferentiable (by simp)), hk0, Manifold.pullback_zero]
  · rw [show (fun x => F (sec x)) = (fun w : ℝ × S => F (sec w.2)) ∘ fun x : S => ((0 : ℝ), x)
      from rfl, Manifold.pullback_comp ((contMDiff_comp_lift hsec hF.1).mdifferentiable (by simp))
      (hz'.mdifferentiable (by simp)), hη _ _ hF, Manifold.pullback_zero]
  · rw [map_sub, map_sub, sub_add_sub_comm, hw, sub_self]
  · rw [map_sub, hv, sub_self]

include hdim hQ hΘ hΩ hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle hline in
/-- **Transitions compose**, with the change of the relative cycle in each of them. -/
theorem cochain_pair_transition_add {K J M : ℝ × Q.E → P.E}
    (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K) (hJ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A J)
    (hM : PullsBackToProd 𝓘(ℝ, ℝ) Θ A M)
    (e₀ : ∀ q, K (0, q) = M (0, q)) (e₁ : ∀ q, K (1, q) = J (0, q))
    (e₂ : ∀ q, J (1, q) = M (1, q)) {k l m : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) (hl : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ m)
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    (hlJ : ∀ t q, l (t, Q.proj q) = P.proj (J (t, q)))
    (hmM : ∀ t q, m (t, Q.proj q) = P.proj (M (t, q)))
    {y y' y'' : SmoothSimplex IY Y 2 →₀ ℤ} {z z' z'' : SmoothSimplex IS S 1 →₀ ℤ}
    (hy : chainBoundary 1 y = pushChain hj 1 z) (hz : chainBoundary 0 z = 0)
    {w w' w'' : SmoothSimplex IY Y 3 →₀ ℤ} {v v' v'' : SmoothSimplex IS S 2 →₀ ℤ}
    (hw : chainBoundary 2 w + pushChain hj 2 v = y' - y) (hv : chainBoundary 1 v = z' - z)
    (hw' : chainBoundary 2 w' + pushChain hj 2 v' = y'' - y') (hv' : chainBoundary 1 v' = z'' - z')
    (hw'' : chainBoundary 2 w'' + pushChain hj 2 v'' = y'' - y)
    (hv'' : chainBoundary 1 v'' = z'' - z) :
    h (pushChain hm 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
          β (pushChain (contMDiff_comp_lift hsec hM.1) 2
            (crossOne 1 (Finsupp.single unitPath 1) z)) +
        (h (pushChain (f := fun x => m (1, x)) (hm.comp (contMDiff_const.prodMk contMDiff_id)) 3
            w'') +
          β (pushChain (f := fun x => M (1, sec x))
            ((contMDiff_comp_lift hsec hM.1).comp (contMDiff_const.prodMk contMDiff_id)) 2 v'')) =
      h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
            β (pushChain (contMDiff_comp_lift hsec hK.1) 2
              (crossOne 1 (Finsupp.single unitPath 1) z)) +
          (h (pushChain (f := fun x => k (1, x)) (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3
              w) +
            β (pushChain (f := fun x => K (1, sec x))
              ((contMDiff_comp_lift hsec hK.1).comp (contMDiff_const.prodMk contMDiff_id)) 2 v)) +
        (h (pushChain hl 3 (crossOne 2 (Finsupp.single unitPath 1) y')) +
              β (pushChain (contMDiff_comp_lift hsec hJ.1) 2
                (crossOne 1 (Finsupp.single unitPath 1) z')) +
          (h (pushChain (f := fun x => l (1, x)) (hl.comp (contMDiff_const.prodMk contMDiff_id)) 3
              w') +
            β (pushChain (f := fun x => J (1, sec x))
              ((contMDiff_comp_lift hsec hJ.1).comp (contMDiff_const.prodMk contMDiff_id)) 2
                v'))) := by
  have hend : ∀ x, m (1, x) = l (1, x) ∧ k (1, x) = l (0, x) := fun x => by
    obtain ⟨q, rfl⟩ := Q.surjective_proj x
    rw [hlJ, hmM, hlJ, hkK, e₂, e₁]
    exact ⟨rfl, rfl⟩
  rw [cochain_pair_add hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hY₃ hS₂ hplane hcircle hline
      hK hJ hM e₀ e₁ e₂ hk hl hm hkK hlJ hmM hy hz,
    cochain_pair_change_cycle hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hJ hl hlJ hw hv,
    pushChain_congr (f := fun x => m (1, x)) _ (hl.comp (contMDiff_const.prodMk contMDiff_id))
      (fun x => (hend x).1) 3 w'',
    pushChain_congr (f := fun x => M (1, sec x)) _
      ((contMDiff_comp_lift hsec hJ.1).comp (contMDiff_const.prodMk contMDiff_id))
      (fun x => (e₂ (sec x)).symm) 2 v'',
    pushChain_congr (f := fun x => k (1, x)) _ (hl.comp (contMDiff_const.prodMk contMDiff_id))
      (fun x => (hend x).2) 3 w,
    pushChain_congr (f := fun x => K (1, sec x)) _
      ((contMDiff_comp_lift hsec hJ.1).comp (contMDiff_const.prodMk contMDiff_id))
      (fun x => e₁ (sec x)) 2 v,
    cochain_pair_change_eq hdim hP hQ hΘ hΩ hsec hsecj hj hη hh hβ hY₃ hS₂
      (F := fun q => J (1, q)) (hJ.reparam (f := fun _ : ℝ => (1 : ℝ)) contMDiff_const)
      (f := fun x => l (1, x)) (hl.comp (contMDiff_const.prodMk contMDiff_id))
      (fun q => hlJ 1 q)
      ((contMDiff_comp_lift hsec hJ.1).comp (contMDiff_const.prodMk contMDiff_id))
      (w' := w + w') (v' := v + v')
      (by
        rw [hw'', map_add, map_add, add_add_add_comm, hw, hw']
        abel)
      (by rw [hv'', map_add, hv, hv']; abel)]
  simp only [map_add, Function.comp_def]
  abel

end PrincipalBundle
