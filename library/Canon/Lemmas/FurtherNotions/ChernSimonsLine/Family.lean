/-
The Chern–Simons lines of a smooth family of connections.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Families
import Canon.Lemmas.FurtherTheory.ChernSimons.InvariantValue
import Canon.Lemmas.FurtherTheory.ChernSimons.LineFamily
import Canon.Lemmas.LowDimensionalTopology.Boman.Theorem
import Canon.Lemmas.FurtherNotions.ChernSimonsLine.Comparison

/-!
# The line bundle of a smooth family of connections

Let `η` be a smooth family of connections on a bundle `Q` over a closed oriented surface. Every
section `q` of `Q` trivialises the Chern–Simons lines of the family, and the trivialisations of two
sections differ by the smooth function `v ↦ c_Y(q^*η_v, g)`. The line bundle that they define is the
one of the classifying families of connections: a section is smooth exactly when its coordinate is.

## Main results

* `FurtherNotions.ChernSimonsLine.contDiff_cocycle`: the transition functions are smooth.
* `FurtherNotions.ChernSimonsLine.isSmoothSection_iff`: the trivialisation by a section is smooth.
-/

open CategoryTheory Bundle MulOpposite Manifold LieGroup ChernSimons FurtherTheory.WessZuminoWitten
open FiniteGauge ChernSimons.UniversalData FurtherTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ChernSimonsLine

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Boman's theorem: a complex function is smooth if it is smooth along smooth curves. -/
theorem contDiff_iff_curves {f : V → ℂ} : ContDiff ℝ ∞ f ↔
    ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => f (c t) := by
  refine ⟨fun h c hc => h.comp hc, fun h => ?_⟩
  have key : ∀ L : ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ fun v => L (f v) := fun L => by
    have h1 := (contDiffOn_univ.1 (LowDimensionalTopology.Boman.contDiffOn_of_curves isOpen_univ
      (f := fun y => L (f (toEuclidean.symm y))) fun c hc _ =>
        L.contDiff.comp (h _ (toEuclidean.symm.contDiff.comp hc)))).comp
          (toEuclidean (E := V)).contDiff
    simpa [Function.comp_def] using h1
  exact (Complex.equivRealProdCLM.symm.contDiff.comp
    ((key Complex.reCLM).prodMk (key Complex.imCLM)) :)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  {Q : SurfaceBundle I G}

/-- **The transition functions are smooth**: the cocycle `c_Y(q^*η_v, g)` of a smooth family of
connections is a smooth function of the parameter. -/
theorem contDiff_cocycle (P : InvariantQuadraticForm I G) [Fact (HasIntegralPeriods I (form P))]
    {η : V → Q.Connection} (hη : Q.IsSmoothFamily η) (q : SmoothSection Q)
    (g : C^∞⟮𝓡 2, Q.surface.carrier; I, G⟯) :
    ContDiff ℝ ∞ fun v => (cocycle P (q.form (η v)) g : ℂ) := by
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface Q.surface.orientation
  have hq : ContMDiff (𝓘(ℝ, V).prod (𝓡 2)) Q.IQ ∞ fun z : V × Q.surface.carrier => q z.2 :=
    q.contMDiff_toFun.comp contMDiff_snd
  let A : ∀ p : V × Q.surface.carrier,
      TangentSpace (𝓘(ℝ, V).prod (𝓡 2)) p →L[ℝ] GroupLieAlgebra I G := fun p =>
    (η p.1).1 (q p.2) ∘L mfderiv (𝓘(ℝ, V).prod (𝓡 2)) Q.IQ (fun z => q z.2) p
  have hA : IsSmoothForm (𝓘(ℝ, V).prod (𝓡 2)) (oneForm A) :=
    isSmoothForm_oneForm (ContMDiff.comp hη ((contMDiff_fst.comp (Bundle.contMDiff_proj _)).prodMk
      (hq.contMDiff_tangentMap (m := ∞) (by simp))))
  have hs := contDiff_phase.comp (contDiff_chainIntegral_gaugeForm_slice P hA (g := fun _ => g)
    (g.contMDiff.comp contMDiff_snd) y.chain)
  have hA' : ∀ v, pullback (𝓡 2) (𝓘(ℝ, V).prod (𝓡 2)) (fun x : Q.surface.carrier => (v, x))
      (oneForm A) = oneForm (q.form (η v)) := fun v => by
    funext x
    refine ContinuousAlternatingMap.ext fun u => ?_
    have h := mfderiv_comp (I := 𝓡 2) (f := fun x : Q.surface.carrier => (v, x))
      (g := fun z : V × Q.surface.carrier => q z.2) x ((hq (v, x)).mdifferentiableAt (by simp))
      ((contMDiff_const.prodMk contMDiff_id).mdifferentiable (n := ∞) (by simp) x)
    exact congrArg ((η v).1 (q x)) (DFunLike.congr_fun h (u 0)).symm
  refine (congrArg (ContDiff ℝ ∞) (funext fun v => ?_)).mp
    (hs.mul (contDiff_const (c := (AddCircle.toCircle (wessZumino P g) : ℂ))))
  rw [cocycle_eq y (isSmoothForm_gaugeForm P (q.isSmoothForm_form (η v)) g.contMDiff),
    AddCircle.toCircle_add, Circle.coe_mul, ← hA']
  rfl

variable [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

/-- Along a curve of connections the coordinate of a section `q` on the lines is the one of a
classifying family, times a smooth function of modulus one. -/
theorem exists_lineEquiv_eq_mul {γ : ℝ → Q.Connection} {K : ℝ × Q.bundle.E → D.bundle.E}
    (hK : Q.IsClassifyingFamily D γ K) {k : ℝ × Q.surface.carrier → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t p, k (t, Q.bundle.proj p) = D.bundle.proj (K (t, p)))
    {F : ∀ t, PrincipalBundle.connectionMaps D.connection (γ t).1}
    (hF : ∀ t p, (F t).1 p = K (t, p)) (q : SmoothSection Q)
    (y : SmoothFundamentalCycle Q.surface.orientation 2) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ t (σ : D.line Q.surface.orientation (γ t).1),
      lineEquiv D (γ t) σ q = phase (θ t) *
        (σ.1 (F t) y / D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain) := by
  let α := D.bundle.chernSimonsForm I D.IP (k := 1) D.form ⟨D.connection, D.isConnection⟩
  let Γ : ℝ → Q.surface.carrier → D.bundle.E := fun t x => K (t, q x)
  have hΓ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IP ∞ fun z : ℝ × Q.surface.carrier => Γ z.1 z.2 :=
    hK.1.comp (contMDiff_fst.prodMk (q.contMDiff_toFun.comp contMDiff_snd))
  have hα : IsSmoothForm D.IP α :=
    Manifold.pullback_id (I := D.IP) α ▸ PrincipalBundle.isSmoothForm_pullback_chernSimonsForm
      D.form ⟨D.connection, D.isConnection⟩ (s := id) (IM := D.IP) contMDiff_id
  obtain ⟨c₀, hc₀⟩ := D.exists_chainBoundary_eq_two (c := pushChain (f := Γ 0)
    (hΓ.comp (contMDiff_const.prodMk contMDiff_id)) 2 y.chain) (by
      rw [chainBoundary_pushChain, y.chainBoundary_eq_zero, map_zero])
  let c : ℝ → SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ := fun t => c₀ + swept hΓ t 2 y.chain
  have hc : ∀ t, chainBoundary 2 (c t) =
      pushChain ((F t).2.1.comp q.contMDiff_toFun) 2 y.chain := fun t => by
    rw [map_add, hc₀, chainBoundary_swept, y.chainBoundary_eq_zero, swept, map_zero, map_zero,
      sub_zero, add_sub_cancel]
    exact (pushChain_congr _ _ (fun x => hF t (q x)) _ _).symm
  have hp : ∀ t, D.cochainPhase (pushChain D.isSmooth.contMDiff_proj 3 (c t)) =
      phase (D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c₀)) *
        D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain := fun t => by
    have h : pushChain D.isSmooth.contMDiff_proj 3 (swept hΓ t 2 y.chain) =
        pushChain (f := fun p : ℝ × Q.surface.carrier => k (0 + p.1 * (t - 0), p.2))
          (hk.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp
            contMDiff_fst).prodMk contMDiff_snd)) 3
            (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) y.chain) := by
      rw [swept, pushChain_pushChain]
      refine pushChain_congr _ _ (fun p => ?_) _ _
      show D.bundle.proj (K (p.1 • t, q p.2)) = _
      rw [← hkK, q.proj_toFun, zero_add, sub_zero, smul_eq_mul]
    rw [D.productPhase_segment, map_add, h, UniversalData.cochainPhase, map_add,
      AddCircle.coe_add, AddCircle.toCircle_add, Circle.coe_mul]
    rfl
  refine ⟨fun t => chainIntegral D.IP α (c t) -
    D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c₀), ?_, fun t σ => ?_⟩
  · simp only [c, map_add]
    exact (contDiff_const.add (contDiff_chainIntegral_swept hΓ hα _)).sub contDiff_const
  · have key : ∀ {a b l x s : ℂ}, a ≠ 0 → b ≠ 0 → a * b * l = x * a * s → l = x * (s / b) :=
      fun ha hb h => mul_left_cancel₀ (mul_ne_zero ha hb) (by rw [h]; field_simp)
    refine key (a := phase (D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c₀)))
      (Circle.coe_ne_zero _) (Circle.coe_ne_zero _) ?_
    rw [← hp, lineEquiv_apply σ q (hc t), ← BorderedField.InvariantLine.phase_add, sub_add_cancel]

/-- **The lines of a smooth family of connections form a smooth line bundle, which every section
`q` of the bundle trivialises**: a section of the lines is smooth exactly when its value at `q` is a
smooth function of the parameter. -/
theorem isSmoothSection_iff {η : V → Q.Connection} (hη : Q.IsSmoothFamily η) (q : SmoothSection Q)
    {σ : ∀ v, D.line Q.surface.orientation (η v).1} :
    IsSmoothSection D Q η σ ↔ ContDiff ℝ ∞ fun v => lineEquiv D (η v) (σ v) q := by
  rw [contDiff_iff_curves]
  refine ⟨fun h c hc => ?_, fun h => ⟨hη, fun c hc K k hk hK hkK F hF y => ?_⟩⟩
  · obtain ⟨K, k, hK, hk, hkK⟩ := SurfaceBundle.exists_classifyingFamily (D := D) (hη.comp hc)
    obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface Q.surface.orientation
    obtain ⟨θ, hθ, hθq⟩ := exists_lineEquiv_eq_mul hK hk hkK
      (F := fun t => ⟨_, SurfaceBundle.IsFamilyMap.slice hK t⟩) (fun _ _ => rfl) q y
    exact (congrArg (ContDiff ℝ ∞) (funext fun t => (hθq t (σ (c t))).symm)).mp
      ((contDiff_phase.comp hθ).mul (h.2 c hc K k hk hK hkK _ (fun _ _ => rfl) y))
  · obtain ⟨θ, hθ, hθq⟩ := exists_lineEquiv_eq_mul hK hk hkK hF q y
    refine (congrArg (ContDiff ℝ ∞) (funext fun t => ?_)).mp
      ((contDiff_phase.comp hθ.neg).mul (h c hc))
    refine (congrArg (phase (-θ t) * ·) (hθq t (σ (c t)))).trans ?_
    rw [← mul_assoc, ← BorderedField.InvariantLine.phase_add, neg_add_cancel, phase,
      AddCircle.coe_zero, AddCircle.toCircle_zero, Circle.coe_one, one_mul]

end FurtherNotions.ChernSimonsLine
