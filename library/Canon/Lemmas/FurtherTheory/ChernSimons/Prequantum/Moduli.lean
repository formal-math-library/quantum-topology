/-
The manifold of classes of flat connections with smallest stabiliser.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatSections
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.HolonomyFamily
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.ModuliBase
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.ModuliCharts
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.ModuliManifold
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.ModuliTangent
import Canon.Lemmas.Goldman.Symplectic.CentralQuotient

/-!
# The moduli space of flat connections

The classes of the flat connections with smallest stabiliser form a manifold on which the classes
of smooth families are smooth, with smooth local sections, and whose tangent space at a class is
the quotient of the closed variations by the exact ones.

## Main results

* `ChernSimons.StarModuli.exists_moduli`
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.StarModuli

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  (P : SurfaceBundle I G)

/-- **The moduli space**: a manifold of the classes, with smooth classes of smooth families,
smooth local sections and tangent spaces the closed variations modulo the exact ones. -/
theorem exists_moduli :
    ∃ (n : ℕ) (_ : TopologicalSpace (StarModuli D P)) (_ : T2Space (StarModuli D P))
      (_ : SecondCountableTopology (StarModuli D P))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P))
      (_ : IsManifold (𝓡 n) ∞ (StarModuli D P))
      (dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)),
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
          ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ fun v => StarModuli.mk D P (γ v)) ∧
        (∀ m, ∃ (U : Set (StarModuli D P)) (s : StarModuli D P → flatStar D P), IsOpen U ∧
          m ∈ U ∧ (∀ x ∈ U, StarModuli.mk D P (s x) = x) ∧
          ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
            (fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
              @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ)) ∧
        (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
          P.HasVariation (fun t => (γ t).1) 0 1 a →
            mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a) ∧
        ∀ A : flatStar D P,
          (∀ v, ∃ a : P.Variation,
            a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 ∧ dπ A a = v) ∧
          ∀ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
            (dπ A a = 0 ↔ P.IsExactVariation A.1 a) := by
  obtain ⟨C, _, x, g, q, hq, hx, he⟩ := SurfaceBundle.exists_baseData P
  have hloc : ∀ A : P.Connection, A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
      ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A U s := fun A hA y => by
    obtain ⟨U, s, hs, hy, -, -⟩ := SurfaceBundle.exists_isHorizontalSection hA (q y)
    exact ⟨U, s, hq y ▸ hy, hs⟩
  have hfamsec : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection), P.IsSmoothFamily γ →
      (∀ v, (γ v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) →
        ∀ y, ∃ W, y ∈ W ∧ ∃ s : V × P.surface.carrier → P.bundle.E,
          ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ s (univ ×ˢ W) ∧
            ∀ v, P.IsHorizontalSection (γ v) W fun w => s (v, w) := fun V _ _ _ γ hγ hflat y => by
    obtain ⟨U, -, hy, -, hU⟩ := SurfaceBundle.exists_horizontalFamily hγ hflat y
    obtain ⟨s, hs, -, hh⟩ := hU (q y) (hq y)
    exact ⟨U, hy, s, hs, hh⟩
  have hprim : ∀ A : P.Connection, A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
      ∀ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1 →
        a ∈ SurfaceBundle.variationsWithPrimitives A := fun A _ a ha U s hs y hy => by
    obtain ⟨W, f, hWU, hW, hyW, -, hf, -⟩ := SurfaceBundle.exists_isPrimitiveAlong ha hs hy
    exact ⟨W, f, hWU, hW, hyW, hf⟩
  obtain ⟨hol, hhol, hcl, hholreal⟩ := exists_starHolonomy_realised D hq hx hloc
  choose d M tM t2M scM cM mM p hpeq hp hsec hΘ using fun c =>
    Goldman.exists_centralQuotient I (G := G) (he c).some
  have hclass : ∀ A A' : flatStar D P, StarModuli.mk D P A = StarModuli.mk D P A' ↔
      ∀ c, p c (hol A c) = p c (hol A' c) := fun A A' =>
    (hcl A A').trans (forall_congr' fun c => (hpeq c _ _).symm)
  have hholLoop : ∀ (A : flatStar D P) τ, P.IsFlatTransport A.1 q τ →
      ∀ c (l : Path (x c) (x c)),
        (hol A c).1 (op (FundamentalGroup.fromPath ⟦l⟧)) = τ.toFun l :=
    fun A τ hτ c l => by rw [hhol A τ hτ c]; rfl
  have hfam : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
        ∀ c a, ContMDiff 𝓘(ℝ, V) I ∞ fun v => (hol (γ v) c).1 a := by
    intro V _ _ _ γ hγ c a
    choose τ hτ using fun v => SurfaceBundle.exists_isFlatTransport hq (hloc _ (γ v).2.1)
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective a.unop
    refine (SurfaceBundle.contMDiff_flatTransport hq hτ
      (hfamsec V (fun v => (γ v).1) hγ fun v => (γ v).2.1) l).congr fun v => ?_
    rw [hhol (γ v) (τ v) (hτ v) c, ← op_unop a, ← hl, PathTransport.loopHom_apply]
  obtain ⟨t, t2, sc, cs, mf, -, hcls, hbij, hmk, hsections⟩ :=
    exists_manifold_of_classes p hol hclass hsec
      (fun V _ _ _ ρ A₀ v₀ hρ h₀ => by
        obtain ⟨N, γ, hN, hv, hγ, -, hγρ⟩ := hholreal V ρ A₀ v₀ hρ h₀
        exact ⟨N, γ, hN, hv, hγ, hγρ⟩)
      hp hfam
  obtain ⟨dπ, hdπ, htan⟩ := exists_differential_of_quotient hq hx p hol
    (cls := classOf p hol hclass) (fun A c => congrFun (classOf_mk p hol hclass A) c) hcls hbij
    (fun γ hγ => hmk ℝ γ hγ) (fun γ hγ => hfam ℝ γ hγ) hholLoop hΘ hloc hprim
    fun γ hγ hflat => hfamsec ℝ γ hγ hflat
  exact ⟨_, t, t2, sc, cs, mf, dπ, fun V _ _ _ γ hγ => hmk V γ hγ, hsections, hdπ, htan⟩

end ChernSimons.StarModuli

end
