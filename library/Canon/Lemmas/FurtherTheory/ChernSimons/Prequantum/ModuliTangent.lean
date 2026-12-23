/-
The tangent spaces of the moduli space of flat connections and the periods of variations.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FurtherTheory.ChernSimons.FlatVariation
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.HolonomyFamily
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.PeriodExact
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.PeriodRealisation
import Canon.Lemmas.Goldman.Symplectic.PeriodMap
import Canon.Lemmas.Manifold.EuclideanFiniteProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The differential of the classes of flat connections

Let the classes of flat connections be an open piece of a product of manifolds, one for each
component of the surface, the component of index `c` of the class of a connection being read from
its holonomy at the point `x c`.  If on each factor a linear map of functions on the fundamental
group gives the derivatives from the velocities of the holonomy, is onto on cocycles and kills
exactly the coboundaries, then the periods of the variations give the differential of the
projection to the classes: it is onto on the closed variations and kills exactly the exact ones.

## Main definitions and results

* `ChernSimons.SurfaceBundle.IsPeriods.refl`, `symm`, `forall_coboundary`: periods of loops.
* `ChernSimons.SurfaceBundle.variationsWithPrimitives`: variations with local primitives.
* `ChernSimons.SurfaceBundle.exists_periodsMap`: the periods as a linear map.
* `ChernSimons.StarModuli.exists_differential`: the differential.
* `ChernSimons.StarModuli.exists_differential_of_quotient`: the case of factors that are quotients
  of representations with tangent spaces the first cohomologies.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

namespace SurfaceBundle

variable {A : P.Connection} {a : P.Variation} {q : P.surface.carrier → P.bundle.E}
  {τ : PathTransport P.surface.carrier G} {z : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A constant path has no period. -/
theorem IsPeriods.refl (hz : P.IsPeriods A a q τ z) (x : P.surface.carrier) :
    z (Path.refl x) = 0 := by
  have h1 : z (Path.refl x) = z (Path.refl x) + adE I (τ.toFun (Path.refl x)) (z (Path.refl x)) :=
    (hz.homotopic ⟨Path.Homotopy.reflTrans (Path.refl x)⟩).symm.trans (hz.trans _ _)
  rw [τ.map_refl, adjoint_one_apply] at h1
  exact add_eq_left.1 h1.symm

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The period of the reversed path. -/
theorem IsPeriods.symm (hz : P.IsPeriods A a q τ z) {x y : P.surface.carrier} (p : Path x y) :
    z p.symm = -adE I (τ.toFun p)⁻¹ (z p) := by
  have h : z p + adE I (τ.toFun p) (z p.symm) = 0 :=
    ((hz.trans p p.symm).symm.trans (hz.homotopic ⟨Path.Homotopy.reflTransSymm p⟩).symm).trans
      (hz.refl x)
  rw [eq_neg_of_add_eq_zero_left h, map_neg, neg_neg, ← adjoint_mul_apply, inv_mul_cancel,
    adjoint_one_apply]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Periods that are a coboundary on the loops at one point are one at every point of its
component. -/
theorem IsPeriods.forall_coboundary (hz : P.IsPeriods A a q τ z) {x y : P.surface.carrier}
    (hxy : Joined x y) {v : E} (hv : ∀ p : Path x x, z p = adE I (τ.toFun p) v - v) :
    ∃ w : E, ∀ p : Path y y, z p = adE I (τ.toFun p) w - w := by
  obtain ⟨r⟩ := hxy
  refine ⟨adE I (τ.toFun r)⁻¹ (v + z r), fun p => ?_⟩
  have h := hv ((r.trans p).trans r.symm)
  simp only [hz.trans, hz.symm, τ.map_trans, PathTransport.toFun_symm, map_neg,
    adjoint_mul_apply] at h
  have e : z p = adE I (τ.toFun r)⁻¹ (adE I (τ.toFun r) (z p)) := by
    rw [← adjoint_mul_apply, inv_mul_cancel, adjoint_one_apply]
  rw [e, show adE I (τ.toFun r) (z p) = adE I (τ.toFun r) (adE I (τ.toFun p)
      (adE I (τ.toFun r)⁻¹ (z r))) + adE I (τ.toFun r) (adE I (τ.toFun p)
        (adE I (τ.toFun r)⁻¹ v)) - v - z r by rw [← sub_eq_zero] at h ⊢; rw [← h]; abel]
  simp only [map_sub, map_add, ← adjoint_mul_apply, inv_mul_cancel, one_mul, ← mul_assoc]
  abel

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Horizontal sections carry primitives of every variation of this set near their points. -/
def variationsWithPrimitives (A : P.Connection) : Submodule ℝ P.Variation where
  carrier := {a | ∀ U s, P.IsHorizontalSection A U s → ∀ y ∈ U,
    ∃ W f, W ⊆ U ∧ IsOpen W ∧ y ∈ W ∧ P.IsPrimitiveAlong a W s f}
  zero_mem' U s hs y hy := ⟨U, 0, subset_rfl, hs.1, hy, contMDiffOn_const, fun z _ v => by
    rw [show (0 : P.surface.carrier → E) = fun _ => 0 from rfl, mfderiv_const]
    rfl⟩
  add_mem' {a b} ha hb U s hs y hy := by
    obtain ⟨W, f, hWU, hW, hyW, hf⟩ := ha U s hs y hy
    obtain ⟨W', f', -, hW', hyW', hf'⟩ := hb U s hs y hy
    refine ⟨W ∩ W', f + f', inter_subset_left.trans hWU, hW.inter hW', ⟨hyW, hyW'⟩,
      (hf.1.mono inter_subset_left).add (hf'.1.mono inter_subset_right), fun z hz v => ?_⟩
    rw [((hf.1.contMDiffAt (hW.mem_nhds hz.1)).mdifferentiableAt (by simp)).hasMFDerivAt.add
      ((hf'.1.contMDiffAt (hW'.mem_nhds hz.2)).mdifferentiableAt (by simp)).hasMFDerivAt
        |>.mfderiv]
    exact congrArg₂ (fun e e' : E => e + e') (hf.2 z hz.1 v) (hf'.2 z hz.2 v)
  smul_mem' r a ha U s hs y hy := by
    obtain ⟨W, f, hWU, hW, hyW, hf⟩ := ha U s hs y hy
    refine ⟨W, r • f, hWU, hW, hyW,
      ((contDiff_const_smul (F := E) r).contMDiff).comp_contMDiffOn hf.1, fun z hz v => ?_⟩
    rw [((hf.1.contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
      |>.const_smul r |>.mfderiv]
    exact congrArg (fun e : E => r • e) (hf.2 z hz v)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The periods of the variations with local primitives, as one linear map. -/
theorem exists_periodsMap (hq : ∀ x, P.bundle.proj (q x) = x)
    (hsec : ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A U s) (hτ : P.IsFlatTransport A q τ) :
    ∃ Z : variationsWithPrimitives A →ₗ[ℝ] (∀ x y : P.surface.carrier, Path x y → E),
      ∀ a : variationsWithPrimitives A, P.IsPeriods A a.1 q τ fun x y p => Z a x y p := by
  have hloc : ∀ a b : variationsWithPrimitives A, ∀ x, ∃ U s f f',
      x ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a.1 U s f ∧
        P.IsPrimitiveAlong b.1 U s f' := fun a b x => by
    obtain ⟨U, s, hxU, hs⟩ := hsec x
    obtain ⟨W, f, hWU, hW, hxW, hf⟩ := a.2 U s hs x hxU
    obtain ⟨W', f', hW'W, hW', hxW', hf'⟩ := b.2 W s (hs.mono hWU hW) x hxW
    exact ⟨W', s, f, f', hxW', hs.mono (hW'W.trans hWU) hW',
      ⟨hf.1.mono hW'W, fun y hy => hf.2 y (hW'W hy)⟩, hf'⟩
  have hloc₁ : ∀ a : variationsWithPrimitives A, ∀ x, ∃ U s f,
      x ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a.1 U s f := fun a x => by
    obtain ⟨U, s, f, -, h1, h2, h3, -⟩ := hloc a a x
    exact ⟨U, s, f, h1, h2, h3⟩
  choose z hz using fun a : variationsWithPrimitives A =>
    exists_isPeriods hq hτ (hloc₁ a)
  exact ⟨{ toFun := fun a x y p => z a p
           map_add' := fun a b => funext fun x => funext fun y => funext fun p =>
             (hz a).add (hz b) (hz (a + b)) hq (hloc a b) p
           map_smul' := fun r a => funext fun x => funext fun y => funext fun p =>
             (hz a).smul (hz (r • a)) hq (hloc₁ a) p },
    hz⟩

end SurfaceBundle

/-! ### The differential -/

namespace StarModuli

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

/-- **The periods give the differential of the classes.** -/
theorem exists_differential {q : P.surface.carrier → P.bundle.E}
    (hq : ∀ x, P.bundle.proj (q x) = x) {C : Type} {x : C → P.surface.carrier}
    (hx : ∀ y, ∃ c, Joined (x c) y) {n : ℕ} [TopologicalSpace (StarModuli D P)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)] {d : C → ℕ} {M : C → Type}
    [∀ c, TopologicalSpace (M c)] [∀ c, ChartedSpace (EuclideanSpace ℝ (Fin (d c))) (M c)]
    {cls : StarModuli D P → ∀ c, M c}
    (hcls : ∀ c, ContMDiff (𝓡 n) (𝓡 (d c)) ∞ fun m => cls m c)
    (hbij : ∀ m, Function.Bijective fun (v : TangentSpace (𝓡 n) m) c =>
      mfderiv (𝓡 n) (𝓡 (d c)) (fun m => cls m c) m v)
    (hmk : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => StarModuli.mk D P (γ t))
    (hol : flatStar D P → ∀ c, (FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ →* G)
    (hhol : ∀ (A : flatStar D P) τ, P.IsFlatTransport A.1 q τ →
      ∀ c (l : Path (x c) (x c)), hol A c (op (FundamentalGroup.fromPath ⟦l⟧)) = τ.toFun l)
    (T : ∀ (_ : flatStar D P) (c : C),
      ((FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ → E) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d c)))
    (hTsurj : ∀ A c w, ∃ u, (∀ g g', u (g * g') =
      u g + SurfaceBundle.adE I (hol A c g) (u g')) ∧ T A c u = w)
    (hTker : ∀ A c u, (∀ g g', u (g * g') = u g + SurfaceBundle.adE I (hol A c g) (u g')) →
      (T A c u = 0 ↔ ∃ X, ∀ g, u g = SurfaceBundle.adE I (hol A c g) X - X))
    (hTvel : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ c u,
      (∀ g, (Goldman.velocity I (fun t => hol (γ t) c) g : E) = u g) →
        @id (EuclideanSpace ℝ (Fin (d c))) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (d c))
          (fun t => cls (StarModuli.mk D P (γ t)) c) 0 (1 : ℝ)) = T (γ 0) c u)
    (hsec : ∀ (A : P.Connection), A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
      ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A U s)
    (hprim : ∀ (A : P.Connection), A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
      ∀ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1 →
        a ∈ SurfaceBundle.variationsWithPrimitives A)
    (hexact : ∀ (A : P.Connection), A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
      ∀ (a : P.Variation) τ z, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1 →
        P.IsFlatTransport A q τ → P.IsPeriods A a q τ z → (P.IsExactVariation A a ↔
          ∀ y, ∃ v, ∀ p : Path y y, z p = SurfaceBundle.adE I (τ.toFun p) v - v))
    (hreal : ∀ (A : P.Connection), A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
      ∀ τ, P.IsFlatTransport A q τ → ∀ u : ∀ c, Path (x c) (x c) → E,
        (∀ c (p p' : Path (x c) (x c)), p.Homotopic p' → u c p = u c p') →
        (∀ c (p p' : Path (x c) (x c)),
          u c (p.trans p') = u c p + SurfaceBundle.adE I (τ.toFun p) (u c p')) →
        ∃ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1 ∧
          ∀ z, P.IsPeriods A a q τ z → ∀ c (p : Path (x c) (x c)), z p = u c p)
    (hvel : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ →
      (∀ t, (γ t).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) →
        ∀ a (τ : ℝ → PathTransport P.surface.carrier G) z,
        P.HasVariation γ 0 1 a → (∀ t, P.IsFlatTransport (γ t) q (τ t)) →
        P.IsPeriods (γ 0) a q (τ 0) z → ∀ y (p : Path y y),
          (mfderiv 𝓘(ℝ, ℝ) I (fun t => (τ t).toFun p * ((τ 0).toFun p)⁻¹) 0 (1 : ℝ) : E) = z p) :
    ∃ dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A),
      (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
        P.HasVariation (fun t => (γ t).1) 0 1 a →
          mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a) ∧
      ∀ A : flatStar D P,
        (∀ v, ∃ a : P.Variation,
          a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 ∧ dπ A a = v) ∧
        ∀ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
          (dπ A a = 0 ↔ P.IsExactVariation A.1 a) := by
  choose τ hτ using fun A : flatStar D P =>
    SurfaceBundle.exists_isFlatTransport hq (hsec A.1 A.2.1)
  choose Z hZ using fun A : flatStar D P =>
    SurfaceBundle.exists_periodsMap hq (hsec A.1 A.2.1) (hτ A)
  choose rep hrep using fun (c : C) (g : (FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ) =>
    Quotient.exists_rep (FundamentalGroup.toPath g.unop)
  have hop : ∀ c g, op (FundamentalGroup.fromPath ⟦rep c g⟧) = g := fun c g =>
    (congrArg op (hrep c g)).trans g.op_unop
  have hloop : ∀ A c g, hol A c g = (τ A).toFun (rep c g) := fun A c g =>
    (congrArg (hol A c) (hop c g).symm).trans (hhol A (τ A) (hτ A) c (rep c g))
  have hhom : ∀ c (l : Path (x c) (x c)),
      (rep c (op (FundamentalGroup.fromPath ⟦l⟧))).Homotopic l :=
    fun c l => Quotient.exact (hrep c (op (FundamentalGroup.fromPath ⟦l⟧)))
  have hmul : ∀ c g g', (rep c (g * g')).Homotopic ((rep c g).trans (rep c g')) := by
    intro c g g'
    have h := hhom c ((rep c g).trans (rep c g'))
    rwa [show op (FundamentalGroup.fromPath ⟦(rep c g).trans (rep c g')⟧) = g * g' by
      conv_rhs => rw [← hop c g, ← hop c g', ← op_mul, FundamentalGroup.mul_def]
      rfl] at h
  -- the periods on the loops of the base points
  let per (A : flatStar D P) : SurfaceBundle.variationsWithPrimitives A.1 →ₗ[ℝ]
      ∀ c, (FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ → E :=
    { toFun := fun a c g => Z A a _ _ (rep c g)
      map_add' := fun a b => funext fun c => funext fun g =>
        congrFun (congrFun (congrFun (map_add (Z A) a b) _) _) (rep c g)
      map_smul' := fun r a => funext fun c => funext fun g =>
        congrFun (congrFun (congrFun (map_smul (Z A) r a) _) _) (rep c g) }
  have hcoc : ∀ A a c g g', per A a c (g * g') =
      per A a c g + SurfaceBundle.adE I (hol A c g) (per A a c g') := fun A a c g g' => by
    rw [hloop A c g]
    exact ((hZ A a).homotopic (hmul c g g')).trans ((hZ A a).trans _ _)
  choose per' hper' using fun A => LinearMap.exists_extend (per A)
  have hper : ∀ A a (ha : a ∈ SurfaceBundle.variationsWithPrimitives A.1),
      per' A a = per A ⟨a, ha⟩ := fun A a ha => LinearMap.congr_fun (hper' A) ⟨a, ha⟩
  let F (A : flatStar D P) : TangentSpace (𝓡 n) (StarModuli.mk D P A) →ₗ[ℝ]
      ∀ c, EuclideanSpace ℝ (Fin (d c)) :=
    { toFun := fun v c => mfderiv (𝓡 n) (𝓡 (d c)) (fun m => cls m c) (StarModuli.mk D P A) v
      map_add' := fun v w => funext fun c =>
        map_add (mfderiv (𝓡 n) (𝓡 (d c)) (fun m => cls m c) (StarModuli.mk D P A)) v w
      map_smul' := fun r v => funext fun c =>
        map_smul (mfderiv (𝓡 n) (𝓡 (d c)) (fun m => cls m c) (StarModuli.mk D P A)) r v }
  let Φ (A : flatStar D P) := LinearEquiv.ofBijective (F A) (hbij _)
  refine ⟨fun A => (Φ A).symm.toLinearMap.comp
    ((LinearMap.pi fun c => (T A c).comp (LinearMap.proj c)).comp (per' A)),
    fun γ hγ a ha => ?_, fun A => ⟨fun v => ?_, fun a ha => ?_⟩⟩
  · have hflat : ∀ t, (γ t).1.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth := fun t => (γ t).2.1
    have haW := hprim (γ 0).1 (hflat 0) a
      (FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ hflat ha)
    refine ((Φ (γ 0)).eq_symm_apply).2 (funext fun c => ?_)
    show mfderiv (𝓡 n) (𝓡 (d c)) (fun m => cls m c) (StarModuli.mk D P (γ 0))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ)) =
      T (γ 0) c (per' (γ 0) a c)
    rw [hper (γ 0) a haW]
    refine Eq.trans ?_ (hTvel γ hγ c _ fun g => ?_)
    · exact (mfderiv_comp_apply (g := fun m => cls m c) 0
        ((hcls c).mdifferentiableAt (by simp)) ((hmk γ hγ).mdifferentiableAt (by simp))
        (1 : ℝ)).symm
    · show (mfderiv 𝓘(ℝ, ℝ) I (fun t => hol (γ t) c g * (hol (γ 0) c g)⁻¹) 0 (1 : ℝ) : E) = _
      refine (congrArg (fun f : ℝ → G => (@id E (mfderiv 𝓘(ℝ, ℝ) I f 0 (1 : ℝ)) : E))
        (funext fun t => ?_)).trans (hvel (fun t => (γ t).1) hγ hflat a (fun t => τ (γ t))
          (fun v w p => Z (γ 0) ⟨a, haW⟩ v w p) ha (fun t => hτ (γ t)) (hZ (γ 0) ⟨a, haW⟩)
          (x c) (rep c g))
      rw [hloop, hloop]
  · choose u hu hTu using fun c => hTsurj A c (Φ A v c)
    obtain ⟨a, ha, hau⟩ := hreal A.1 A.2.1 (τ A) (hτ A)
      (fun c l => u c (op (FundamentalGroup.fromPath ⟦l⟧)))
      (fun c p p' h => by
        rw [show (⟦p⟧ : Path.Homotopic.Quotient _ _) = ⟦p'⟧ from Quotient.sound h])
      fun c p p' => by
        rw [← hhol A (τ A) (hτ A) c p, ← hu c]
        rfl
    refine ⟨a, ha, (LinearEquiv.symm_apply_eq _).2 (funext fun c => ?_)⟩
    refine Eq.trans (congrArg (T A c) (funext fun g => ?_)) (hTu c)
    show per' A a c g = u c g
    rw [hper A a (hprim A.1 A.2.1 a ha)]
    exact (hau _ (hZ A ⟨a, hprim A.1 A.2.1 a ha⟩) c (rep c g)).trans
      (congrArg (u c) (hop c g))
  · have haW := hprim A.1 A.2.1 a ha
    rw [hexact A.1 A.2.1 a (τ A) _ ha (hτ A) (hZ A ⟨a, haW⟩)]
    show (Φ A).symm (fun c => T A c (per' A a c)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, funext_iff, hper A a haW]
    refine ⟨fun h y => ?_, fun h c => (hTker A c _ (hcoc A _ c)).2 ?_⟩
    · obtain ⟨c, hc⟩ := hx y
      obtain ⟨X, hX⟩ := (hTker A c _ (hcoc A _ c)).1 (h c)
      refine (hZ A ⟨a, haW⟩).forall_coboundary hc (v := X) fun l => ?_
      have := hX (op (FundamentalGroup.fromPath ⟦l⟧))
      rw [hhol A (τ A) (hτ A) c l] at this
      exact ((hZ A ⟨a, haW⟩).homotopic (hhom c l)).symm.trans this
    · obtain ⟨v, hv⟩ := h (x c)
      exact ⟨v, fun g => by rw [hloop A c g]; exact hv (rep c g)⟩

open LieGroup.ChartCalculus groupCohomology in
/-- **The differential of the classes in quotients of representations.** When each factor is a
space of classes of representations whose tangent spaces are the first cohomologies, the periods
give the differential. -/
theorem exists_differential_of_quotient {q : P.surface.carrier → P.bundle.E}
    (hq : ∀ x, P.bundle.proj (q x) = x) {C : Type} {x : C → P.surface.carrier}
    (hx : ∀ y, ∃! c, Joined (x c) y) {n : ℕ} [TopologicalSpace (StarModuli D P)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)] {d : C → ℕ} {M : C → Type}
    [∀ c, TopologicalSpace (M c)] [∀ c, ChartedSpace (EuclideanSpace ℝ (Fin (d c))) (M c)]
    {U : ∀ c, Set ((FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ →* G)} (p : ∀ c, U c → M c)
    (hol : flatStar D P → ∀ c, U c) {cls : StarModuli D P → ∀ c, M c}
    (hcls_mk : ∀ A c, cls (StarModuli.mk D P A) c = p c (hol A c))
    (hcls : ∀ c, ContMDiff (𝓡 n) (𝓡 (d c)) ∞ fun m => cls m c)
    (hbij : ∀ m, Function.Bijective fun (v : TangentSpace (𝓡 n) m) c =>
      mfderiv (𝓡 n) (𝓡 (d c)) (fun m => cls m c) m v)
    (hmk : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => StarModuli.mk D P (γ t))
    (hfam : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ∀ c g, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (hol (γ t) c).1 g)
    (hhol : ∀ (A : flatStar D P) τ, P.IsFlatTransport A.1 q τ →
      ∀ c (l : Path (x c) (x c)), (hol A c).1 (op (FundamentalGroup.fromPath ⟦l⟧)) = τ.toFun l)
    (hΘ : letI := LieGroup.modelChartedSpace I G
      haveI := LieGroup.lieGroup_model I G
      ∀ c (φ : U c),
        ∃ Θ : H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
            TangentSpace (𝓡 (d c)) (p c φ),
          ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (ρ : V → U c) (y : V),
            (∀ γ, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun v => (ρ v).1 γ) y) → ρ y = φ → ∀ v : V,
            ∃ u : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)),
              (∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun v => (ρ v).1 γ) y v) ∧
              @id (EuclideanSpace ℝ (Fin (d c)))
                  (mfderiv 𝓘(ℝ, V) (𝓡 (d c)) (fun v => p c (ρ v)) y v) =
                @id (EuclideanSpace ℝ (Fin (d c))) (Θ (H1π _ u)))
    (hsec : ∀ (A : P.Connection), A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
      ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A U s)
    (hprim : ∀ (A : P.Connection), A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
      ∀ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1 →
        a ∈ SurfaceBundle.variationsWithPrimitives A)
    (hfamsec : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ →
      (∀ t, (γ t).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) →
        ∀ y, ∃ W, y ∈ W ∧ ∃ s : ℝ × P.surface.carrier → P.bundle.E,
          ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) P.IQ ∞ s (univ ×ˢ W) ∧
            ∀ t, P.IsHorizontalSection (γ t) W fun w => s (t, w)) :
    ∃ dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A),
      (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
        P.HasVariation (fun t => (γ t).1) 0 1 a →
          mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a) ∧
      ∀ A : flatStar D P,
        (∀ v, ∃ a : P.Variation,
          a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 ∧ dπ A a = v) ∧
        ∀ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
          (dπ A a = 0 ↔ P.IsExactVariation A.1 a) := by
  choose T hTsurj hTker hTvel using fun (A : flatStar D P) c =>
    Goldman.exists_periodMap I (p c) (hol A c) (hΘ c (hol A c))
  refine exists_differential hq (fun y => (hx y).exists) hcls hbij hmk (fun A c => (hol A c).1)
      hhol T hTsurj hTker
    (fun γ hγ c u hu => ?_) hsec hprim (fun A hA a τ z ha hτ hz => ?_)
    (fun A hA τ hτ u hu huT =>
      (SurfaceBundle.exists_variation_periods hA hq (hsec A hA) hτ hx u hu huT).imp
        fun _ h => ⟨h.1, h.2.2⟩)
    fun γ hγ hflat a τ z ha hτ hz y p =>
      SurfaceBundle.mfderiv_flatTransport hq hτ (hfamsec γ hγ hflat) ha hz p
  · rw [show (fun t => cls (StarModuli.mk D P (γ t)) c) = fun t => p c (hol (γ t) c) from
      funext fun t => hcls_mk (γ t) c]
    exact hTvel (γ 0) c (fun t => hol (γ t) c) (fun g => (hfam γ hγ c g).contMDiffAt) rfl u hu
  · refine hz.isExactVariation_iff hq hτ fun y => ?_
    obtain ⟨W, s, hy, hs⟩ := hsec A hA y
    obtain ⟨W', f, hW'W, hW', hy', hf⟩ := hprim A hA a ha W s hs y hy
    exact ⟨W', s, f, hy', hs.mono hW'W hW', hf⟩

end StarModuli

end ChernSimons
