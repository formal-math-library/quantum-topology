/-
Values of a cochain on paths of classifying maps of a connection.
-/
import Canon.Lemmas.Gauge.ClassifyingCylinder
import Canon.Lemmas.Geometry.Manifold.CylinderCochain
import Canon.Lemmas.Manifold.CircleLoop

/-!
# Paths of classifying maps and the values of a cochain on their cylinders

Let `P → B` carry a connection `Θ`, let `Ω` be the four-form on `B` of an invariant form of
degree two and `h` a homomorphism on three-chains of `B` with `h (∂C) = ∫_C Ω` modulo the
integers.  Let `Q → Y` be a bundle over a manifold of dimension less than four with a form `A`.
A path of maps that pull `Θ` back to `A` has, over a two-cycle of `Y`, a value of `h` on the
cylinder of its base.  If any two such maps of `ℝ × Q` and of `Circle × Q` are homotopic through
such maps and there is one of `ℂ × Q`, the value depends only on the ends and is additive.

## Main results

* `PrincipalBundle.cochain_circle_cylinder_eq_zero`: a loop has value zero over any cycle of the
  circle.
* `PrincipalBundle.cochain_closed_cylinder_eq_zero`: a closed path has value zero.
* `PrincipalBundle.cochain_cylinder_eq_of_ends`: paths with the same ends have the same value.
* `PrincipalBundle.cochain_cylinder_add`: the values of the three paths of a triangle add up.
-/

open Bundle MulOpposite Set Manifold Manifold.SmoothSimplex
open scoped Manifold ContDiff Topology Real

universe u u'

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] {P : PrincipalBundle.{u} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{u'} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EX' : Type*} [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] {HX' : Type*} [TopologicalSpace HX']
  {IX' : ModelWithCorners ℝ EX' HX'} {X' : Type*} [TopologicalSpace X'] [ChartedSpace HX' X']
  {Θ : ∀ x : P.E, TangentSpace IP x →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ x : Q.E, TangentSpace IQ x →L[ℝ] GroupLieAlgebra I G}

variable (IX Θ A) in
/-- A smooth map of `X × Q` that commutes with the action on `Q` and pulls `Θ` back to the
pullback of `A` by the projection. -/
def PullsBackToProd (K : X × Q.E → P.E) : Prop :=
  ContMDiff (IX.prod IQ) IP ∞ K ∧ (∀ (g : G) x q, K (x, op g • q) = op g • K (x, q)) ∧
    ∀ z, Θ (K z) ∘L mfderiv (IX.prod IQ) IP K z =
      A z.2 ∘L mfderiv (IX.prod IQ) IQ Prod.snd z

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] in
/-- A change of parameter keeps the pullback of `Θ`. -/
theorem comp_mfderiv_reparam {K : X × Q.E → P.E} (hK : ContMDiff (IX.prod IQ) IP ∞ K)
    (hA : ∀ z, Θ (K z) ∘L mfderiv (IX.prod IQ) IP K z =
      A z.2 ∘L mfderiv (IX.prod IQ) IQ Prod.snd z)
    {f : X' → X} {z : X' × Q.E} (hf : MDifferentiableAt IX' IX f z.1) :
    Θ (K (f z.1, z.2)) ∘L mfderiv (IX'.prod IQ) IP (fun w : X' × Q.E => K (f w.1, w.2)) z =
      A z.2 ∘L mfderiv (IX'.prod IQ) IQ Prod.snd z := by
  have hg : MDifferentiableAt (IX'.prod IQ) (IX.prod IQ) (fun w : X' × Q.E => (f w.1, w.2)) z :=
    (hf.comp z mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have e1 : mfderiv (IX'.prod IQ) IP (fun w : X' × Q.E => K (f w.1, w.2)) z =
      (mfderiv (IX.prod IQ) IP K (f z.1, z.2)).comp
        (mfderiv (IX'.prod IQ) (IX.prod IQ) (fun w : X' × Q.E => (f w.1, w.2)) z) :=
    mfderiv_comp z (hK.mdifferentiableAt (by simp)) hg
  have e2 : mfderiv (IX'.prod IQ) IQ Prod.snd z =
      (mfderiv (IX.prod IQ) IQ Prod.snd (f z.1, z.2)).comp
        (mfderiv (IX'.prod IQ) (IX.prod IQ) (fun w : X' × Q.E => (f w.1, w.2)) z) :=
    mfderiv_comp z (g := (Prod.snd : X × Q.E → Q.E)) mdifferentiableAt_snd hg
  rw [e1, e2, ← ContinuousLinearMap.comp_assoc, hA (f z.1, z.2)]
  rfl

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] in
/-- A smooth change of parameter keeps the property. -/
theorem PullsBackToProd.reparam {K : X × Q.E → P.E} (hK : PullsBackToProd IX Θ A K) {f : X' → X}
    (hf : ContMDiff IX' IX ∞ f) :
    PullsBackToProd IX' Θ A fun z : X' × Q.E => K (f z.1, z.2) :=
  ⟨hK.1.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd), fun g _ q => hK.2.1 g _ q,
    fun _ => comp_mfderiv_reparam hK.1 hK.2.2 (hf.mdifferentiableAt (by simp))⟩

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] in
/-- The slice at a parameter pulls `Θ` back to `A`. -/
theorem PullsBackToProd.slice {K : X × Q.E → P.E} (hK : PullsBackToProd IX Θ A K) (x : X) :
    ContMDiff IQ IP ∞ (fun q => K (x, q)) ∧ (∀ (g : G) q, K (x, op g • q) = op g • K (x, q)) ∧
      ∀ q, Θ (K (x, q)) ∘L mfderiv IQ IP (fun q => K (x, q)) q = A q := by
  refine ⟨hK.1.comp (contMDiff_const.prodMk contMDiff_id), fun g q => hK.2.1 g x q, fun q => ?_⟩
  have hj : MDifferentiableAt IQ (IX.prod IQ) (fun q : Q.E => (x, q)) q :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have e1 : mfderiv IQ IP (fun q => K (x, q)) q =
      (mfderiv (IX.prod IQ) IP K (x, q)).comp
        (mfderiv IQ (IX.prod IQ) (fun q : Q.E => (x, q)) q) :=
    mfderiv_comp q (hK.1.mdifferentiableAt (by simp)) hj
  have e2 : mfderiv IQ IQ (id : Q.E → Q.E) q =
      (mfderiv (IX.prod IQ) IQ Prod.snd (x, q)).comp
        (mfderiv IQ (IX.prod IQ) (fun q : Q.E => (x, q)) q) :=
    mfderiv_comp q (g := (Prod.snd : X × Q.E → Q.E)) mdifferentiableAt_snd hj
  rw [e1, ← ContinuousLinearMap.comp_assoc, hK.2.2 (x, q), ContinuousLinearMap.comp_assoc, ← e2,
    mfderiv_id]
  exact ContinuousLinearMap.comp_id _

omit [IsManifold IB ∞ B] [IsManifold IY ∞ Y] [TopologicalSpace X] in
/-- Two maps of `X × Y` covered by one map of `X × Q` are equal. -/
theorem baseMap_eq {k k' : X × Y → B} {K : X × Q.E → P.E}
    (hk : ∀ x q, k (x, Q.proj q) = P.proj (K (x, q)))
    (hk' : ∀ x q, k' (x, Q.proj q) = P.proj (K (x, q))) : k = k' := by
  funext ⟨x, y⟩
  obtain ⟨q, rfl⟩ := Q.surjective_proj y
  rw [hk, hk']

variable [IsManifold IX ∞ X] [LieGroup I ∞ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ EY]
  {pol : LieGroup.invariantForms I G 2} {Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ}
  (hdim : Module.finrank ℝ EY < 4) (hP : P.IsSmooth IB I IP) (hQ : Q.IsSmooth IY I IQ)
  (hΘ : P.IsConnection I IP hP Θ)
  (hΩ : Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ)

include hdim hQ hΘ hΩ in
/-- The base of a map that pulls `Θ` back to the pullback of `A` kills `Ω`. -/
theorem PullsBackToProd.exists_base [Nonempty X] {K : X × Q.E → P.E}
    (hK : PullsBackToProd IX Θ A K) :
    ∃ k : X × Y → B, ContMDiff (IX.prod IY) IB ∞ k ∧
      (∀ x q, k (x, Q.proj q) = P.proj (K (x, q))) ∧
      Manifold.pullback (IX.prod IY) IB k Ω = 0 := by
  obtain ⟨k, hk, hkK⟩ := hQ.exists_baseMap_prod hP hK.1 hK.2.1
  obtain ⟨hF, hFg, hFA⟩ := hK.slice (Classical.arbitrary X)
  exact ⟨k, hk, hkK, pullback_chernWeil_baseMap_eq_zero (p := 2) hdim hP hQ hΘ hΩ hF hFg hFA
    hK.1 hK.2.2 hk hkK⟩

variable {h : (SmoothSimplex IB B 3 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  (hh : ∀ C : SmoothSimplex IB B 4 →₀ ℤ,
    h (chainBoundary 3 C) = (chainIntegral IB Ω C : AddCircle (1 : ℝ)))
  (hplane : ∃ L : ℂ × Q.E → P.E, PullsBackToProd 𝓘(ℝ, ℂ) Θ A L)
  (hcircle : ∀ L L' : Circle × Q.E → P.E, PullsBackToProd (𝓡 1) Θ A L →
    PullsBackToProd (𝓡 1) Θ A L' → ∃ T : (ℝ × Circle) × Q.E → P.E,
      PullsBackToProd (𝓘(ℝ, ℝ).prod (𝓡 1)) Θ A T ∧
        (∀ z q, T ((0, z), q) = L (z, q)) ∧ ∀ z q, T ((1, z), q) = L' (z, q))

include hdim hQ hΘ hΩ hh hplane hcircle in
/-- The value of `h` on the cylinder of a loop, over any one-cycle of the circle, is zero. -/
theorem cochain_circle_cylinder_eq_zero {L : Circle × Q.E → P.E}
    (hL : PullsBackToProd (𝓡 1) Θ A L) {kL : Circle × Y → B}
    (hkL : ContMDiff ((𝓡 1).prod IY) IB ∞ kL)
    (hkLL : ∀ z q, kL (z, Q.proj q) = P.proj (L (z, q)))
    {s : SmoothSimplex (𝓡 1) Circle 1 →₀ ℤ} (hs : chainBoundary 0 s = 0)
    {y : SmoothSimplex IY Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0) :
    h (pushChain hkL 3 (crossOne 2 s y)) = 0 := by
  obtain ⟨L', hLp⟩ := hplane
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) := by
    have := finrank_real_complex_fact'
    exact contMDiff_coe_sphere (E := ℂ) (n := 1)
  obtain ⟨T, hT, hT0, hT1⟩ := hcircle _ _ hL (hLp.reparam hc)
  obtain ⟨kp, hkp, hkpL, hkp0⟩ := hLp.exists_base hdim hP hQ hΘ hΩ
  obtain ⟨kT, hkT, hkTT, hkT0⟩ := hT.exists_base hdim hP hQ hΘ hΩ
  let ρ : ℝ × (Circle × Y) → (ℝ × Circle) × Y := fun w => ((w.1, w.2.1), w.2.2)
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod IY)) ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod IY) ∞ ρ :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  exact cochain_loop_eq_zero hh hc hkp hkp0 (hkT.comp hρ)
    (by rw [Manifold.pullback_comp (hkT.mdifferentiable (by simp))
      (hρ.mdifferentiable (by simp)), hkT0, Manifold.pullback_zero])
    hkL (fun p => by
      obtain ⟨z, x⟩ := p
      obtain ⟨q, rfl⟩ := Q.surjective_proj x
      simp [ρ, hkTT, hT0, hkLL])
    (fun p => by
      obtain ⟨z, x⟩ := p
      obtain ⟨q, rfl⟩ := Q.surjective_proj x
      simp [ρ, hkTT, hT1, hkpL]) hs hy

include hdim hQ hΘ hΩ hh hplane hcircle in
/-- The value of `h` on the cylinder of a closed path is zero. -/
theorem cochain_closed_cylinder_eq_zero {K : ℝ × Q.E → P.E}
    (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K) (hclosed : ∀ q, K (0, q) = K (1, q)) {k : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k)
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q))) {y : SmoothSimplex IY Y 2 →₀ ℤ}
    (hy : chainBoundary 1 y = 0) :
    h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) = 0 := by
  obtain ⟨k', hk', hk'K, hk0⟩ := hK.exists_base hdim hP hQ hΘ hΩ
  obtain rfl : k = k' := baseMap_eq hkK hk'K
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := Real.exists_flat_ends
  let kφ : ℝ × Y → B := fun p => k (φ p.1, p.2)
  have hkφ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ kφ :=
    hk.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  let f : Y → B := fun x => k (0, x)
  have hf : ContMDiff IY IB ∞ f := hk.comp (contMDiff_const.prodMk contMDiff_id)
  have hend : ∀ x, k (1, x) = f x := by
    intro x
    obtain ⟨q, rfl⟩ := Q.surjective_proj x
    rw [show f (Q.proj q) = k (0, Q.proj q) from rfl, hkK, hkK, hclosed]
  let σ : ℝ × (ℝ × Y) → ℝ × Y := fun w => ((1 - w.1) * φ w.2.1 + w.1 * w.2.1, w.2.2)
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IY)) (𝓘(ℝ, ℝ).prod IY) ∞ σ := by
    have hc : ContDiff ℝ ∞ fun w : ℝ × ℝ => (1 - w.1) * φ w.2 + w.1 * w.2 :=
      ((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
        (contDiff_fst.mul contDiff_snd)
    exact (hc.contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hside : ∀ t : ℝ, (t = 0 ∨ t = 1) → ∀ s x, (k ∘ σ) (s, (t, x)) = f x := by
    rintro t (rfl | rfl) s x
    · simp [σ, f, hφ0 0 (by norm_num)]
    · simp [σ, f, hφ1 1 (by norm_num), hend]
  have hcc : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ fun p : ℝ × Y => f p.2 := hf.comp contMDiff_snd
  have e := cochain_cylinder_eq_of_homotopy hh (hk.comp hσ)
    (by rw [Manifold.pullback_comp (hk.mdifferentiable (by simp))
      (hσ.mdifferentiable (by simp)), hk0, Manifold.pullback_zero])
    hkφ hk hcc hcc (fun p => by simp [σ, kφ]) (fun p => by simp [σ])
    (hside 0 (Or.inl rfl)) (hside 1 (Or.inr rfl)) hy
  rw [sub_self, eq_comm, sub_eq_zero] at e
  rw [e]
  have hKφ := hK.reparam (hφ.contMDiff)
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
  have hzero := cochain_circle_cylinder_eq_zero hdim hP hQ hΘ hΩ hh hplane hcircle hL hkL hkLL
    hs hy
  have hid : pushChain (f := id) (I := IY) (J := IY) contMDiff_id 2 y = y := by
    clear hy hzero e
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ n => rw [pushChain_single]; rfl
  rw [← hzero]
  conv_rhs => rw [← hid]
  rw [show s = _ from rfl, crossOne_pushChain, pushChain_pushChain]
  refine congrArg h (pushChain_crossOne_congr_of_eqOn _ _ (fun t ht x => ?_) 2 y).symm
  obtain ⟨q, rfl⟩ := Q.surjective_proj x
  show kL (Circle.exp (π * (2 * t - 1)), Q.proj q) = k (φ t, Q.proj q)
  rw [hkLL, hkK]
  exact congrArg P.proj (hψe t ht q)

variable (hline : ∀ K K' : ℝ × Q.E → P.E, PullsBackToProd 𝓘(ℝ, ℝ) Θ A K →
    PullsBackToProd 𝓘(ℝ, ℝ) Θ A K' → ∃ T : (ℝ × ℝ) × Q.E → P.E,
      PullsBackToProd (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) Θ A T ∧
        (∀ t q, T ((0, t), q) = K (t, q)) ∧ ∀ t q, T ((1, t), q) = K' (t, q))

include hdim hQ hΘ hΩ hh hline in
/-- The values on the sides of the square that a homotopy of two paths sweeps. -/
theorem cochain_cylinder_sub_eq {K K' : ℝ × Q.E → P.E} (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K)
    (hK' : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K') {k k' : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) (hk' : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k')
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    (hk'K : ∀ t q, k' (t, Q.proj q) = P.proj (K' (t, q))) {y : SmoothSimplex IY Y 2 →₀ ℤ}
    (hy : chainBoundary 1 y = 0) :
    ∃ (L₀ L₁ : ℝ × Q.E → P.E) (l₀ l₁ : ℝ × Y → B)
      (hl₀ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l₀) (hl₁ : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ l₁),
      PullsBackToProd 𝓘(ℝ, ℝ) Θ A L₀ ∧ PullsBackToProd 𝓘(ℝ, ℝ) Θ A L₁ ∧
      (∀ t q, l₀ (t, Q.proj q) = P.proj (L₀ (t, q))) ∧
      (∀ t q, l₁ (t, Q.proj q) = P.proj (L₁ (t, q))) ∧
      (∀ q, L₀ (0, q) = K (0, q)) ∧ (∀ q, L₀ (1, q) = K' (0, q)) ∧
      (∀ q, L₁ (0, q) = K (1, q)) ∧ (∀ q, L₁ (1, q) = K' (1, q)) ∧
      h (pushChain hl₁ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) -
          h (pushChain hl₀ 3 (crossOne 2 (Finsupp.single unitPath 1) y)) =
        h (pushChain hk' 3 (crossOne 2 (Finsupp.single unitPath 1) y)) -
          h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) := by
  obtain ⟨T, hT, hT0, hT1⟩ := hline K K' hK hK'
  obtain ⟨kT, hkT, hkTT, hkT0⟩ := hT.exists_base hdim hP hQ hΘ hΩ
  have hside : ∀ t : ℝ, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun s : ℝ => (s, t) :=
    fun _ => contMDiff_id.prodMk contMDiff_const
  let ρ : ℝ × (ℝ × Y) → (ℝ × ℝ) × Y := fun w => ((w.1, w.2.1), w.2.2)
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod IY)) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod IY) ∞ ρ :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hl : ∀ t : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ fun p : ℝ × Y => kT ((p.1, t), p.2) :=
    fun t => hkT.comp (((hside t).comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨_, _, _, _, hl 0, hl 1, hT.reparam (hside 0), hT.reparam (hside 1),
    fun t q => hkTT _ q, fun t q => hkTT _ q, hT0 0, hT1 0, hT0 1, hT1 1, ?_⟩
  refine cochain_cylinder_eq_of_homotopy hh (hkT.comp hρ)
    (by rw [Manifold.pullback_comp (hkT.mdifferentiable (by simp))
      (hρ.mdifferentiable (by simp)), hkT0, Manifold.pullback_zero])
    hk hk' (hl 0) (hl 1) (fun p => ?_) (fun p => ?_) (fun _ _ => rfl) (fun _ _ => rfl) hy
  · obtain ⟨t, x⟩ := p
    obtain ⟨q, rfl⟩ := Q.surjective_proj x
    simp [ρ, hkTT, hT0, hkK]
  · obtain ⟨t, x⟩ := p
    obtain ⟨q, rfl⟩ := Q.surjective_proj x
    simp [ρ, hkTT, hT1, hk'K]

include hdim hQ hΘ hΩ hh hplane hcircle hline in
/-- Two paths with the same ends have the same value. -/
theorem cochain_cylinder_eq_of_ends {K K' : ℝ × Q.E → P.E} (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K)
    (hK' : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K') (e₀ : ∀ q, K (0, q) = K' (0, q))
    (e₁ : ∀ q, K (1, q) = K' (1, q)) {k k' : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) (hk' : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k')
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    (hk'K : ∀ t q, k' (t, Q.proj q) = P.proj (K' (t, q))) {y : SmoothSimplex IY Y 2 →₀ ℤ}
    (hy : chainBoundary 1 y = 0) :
    h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) =
      h (pushChain hk' 3 (crossOne 2 (Finsupp.single unitPath 1) y)) := by
  obtain ⟨L₀, L₁, l₀, l₁, hl₀, hl₁, hL₀, hL₁, hlL₀, hlL₁, a₀, b₀, a₁, b₁, e⟩ :=
    cochain_cylinder_sub_eq hdim hP hQ hΘ hΩ hh hline hK hK' hk hk' hkK hk'K hy
  rw [cochain_closed_cylinder_eq_zero hdim hP hQ hΘ hΩ hh hplane hcircle hL₀
      (fun q => by rw [a₀, b₀, e₀]) hl₀ hlL₀ hy,
    cochain_closed_cylinder_eq_zero hdim hP hQ hΘ hΩ hh hplane hcircle hL₁
      (fun q => by rw [a₁, b₁, e₁]) hl₁ hlL₁ hy, sub_self, eq_comm, sub_eq_zero] at e
  exact e.symm

include hdim hQ hΘ hΩ hh hplane hcircle hline in
/-- The value of a third path of a triangle is the sum of the values of the other two. -/
theorem cochain_cylinder_add {K J M : ℝ × Q.E → P.E} (hK : PullsBackToProd 𝓘(ℝ, ℝ) Θ A K)
    (hJ : PullsBackToProd 𝓘(ℝ, ℝ) Θ A J) (hM : PullsBackToProd 𝓘(ℝ, ℝ) Θ A M)
    (e₀ : ∀ q, K (0, q) = M (0, q)) (e₁ : ∀ q, K (1, q) = J (0, q))
    (e₂ : ∀ q, J (1, q) = M (1, q)) {k j m : ℝ × Y → B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ k) (hj : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ j)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod IY) IB ∞ m)
    (hkK : ∀ t q, k (t, Q.proj q) = P.proj (K (t, q)))
    (hjJ : ∀ t q, j (t, Q.proj q) = P.proj (J (t, q)))
    (hmM : ∀ t q, m (t, Q.proj q) = P.proj (M (t, q))) {y : SmoothSimplex IY Y 2 →₀ ℤ}
    (hy : chainBoundary 1 y = 0) :
    h (pushChain hm 3 (crossOne 2 (Finsupp.single unitPath 1) y)) =
      h (pushChain hk 3 (crossOne 2 (Finsupp.single unitPath 1) y)) +
        h (pushChain hj 3 (crossOne 2 (Finsupp.single unitPath 1) y)) := by
  obtain ⟨L₀, L₁, l₀, l₁, hl₀, hl₁, hL₀, hL₁, hlL₀, hlL₁, a₀, b₀, a₁, b₁, e⟩ :=
    cochain_cylinder_sub_eq hdim hP hQ hΘ hΩ hh hline hK hM hk hm hkK hmM hy
  rw [cochain_closed_cylinder_eq_zero hdim hP hQ hΘ hΩ hh hplane hcircle hL₀
      (fun q => by rw [a₀, b₀, e₀]) hl₀ hlL₀ hy, sub_zero,
    cochain_cylinder_eq_of_ends hdim hP hQ hΘ hΩ hh hplane hcircle hline hL₁ hJ
      (fun q => by rw [a₁, e₁]) (fun q => by rw [b₁, e₂]) hl₁ hj hlL₁ hjJ hy] at e
  rw [e, add_sub_cancel]

end PrincipalBundle
