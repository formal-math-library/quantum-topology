/-
The maps of Chern–Simons lines of an isomorphism of bundles are smooth in families of connections.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Families
import Canon.Lemmas.ChernSimons.Prequantum.Gauge

/-!
# Maps of Chern–Simons lines in smooth families

An isomorphism of bundles over an orientation-preserving diffeomorphism of surfaces pulls a smooth
family of connections back to a smooth family, and its maps of Chern–Simons lines take smooth
sections to smooth sections. So the maps of lines are smooth in the connection. They also commute
with the parallel transports along paths of connections.

## Main results

* `FurtherTheory.ChernSimonsFamily.isSmoothFamily_pullback`
* `FurtherTheory.ChernSimonsFamily.isSmoothSection_pushforward`
* `FurtherTheory.ChernSimonsFamily.isPushforward_comp_transport`
-/

open Bundle MulOpposite Set Manifold ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ChernSimonsFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P' P : SurfaceBundle I G} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {γ' : V → P'.Connection} {γ : V → P.Connection}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Connections that are pulled back from a smooth family by one bundle map form a smooth family. -/
theorem isSmoothFamily_pullback {ψ : P'.bundle.E → P.bundle.E} (hγ : P.IsSmoothFamily γ)
    (h : ∀ v, ψ ∈ PrincipalBundle.connectionMaps (γ v).1 (γ' v).1) : P'.IsSmoothFamily γ' := by
  have hψ : ContMDiff P'.IQ P.IQ ∞ ψ := (h 0).1
  refine (ContMDiff.comp hγ (contMDiff_id.prodMap (hψ.contMDiff_tangentMap le_rfl))).congr
    fun z => ?_
  exact congrArg (fun l : TangentSpace P'.IQ z.2.1 →L[ℝ] GroupLieAlgebra I G => @id E (l z.2.2))
    ((h z.1).2.2 z.2.1).symm

variable {ψ : P'.bundle.E → P.bundle.E} {φ : P'.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ P.surface.carrier}

/-- A classifying family of a path of connections, composed with a bundle map, classifies the
pulled back path. -/
theorem isClassifyingFamily_comp {β' : ℝ → P'.Connection} {β : ℝ → P.Connection}
    {K : ℝ × P.bundle.E → D.bundle.E} (hK : P.IsClassifyingFamily D β K)
    (h : ∀ t, ψ ∈ PrincipalBundle.connectionMaps (β t).1 (β' t).1) :
    P'.IsClassifyingFamily D β' fun z => K (z.1, ψ z.2) := by
  have hψ : ContMDiff P'.IQ P.IQ ∞ ψ := (h 0).1
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod P'.IQ) (𝓘(ℝ, ℝ).prod P.IQ) ∞
      (Prod.map id ψ : ℝ × P'.bundle.E → ℝ × P.bundle.E) := contMDiff_id.prodMap hψ
  refine ⟨hK.1.comp hm, fun g t q => ?_, fun z => ?_⟩
  · exact (congrArg (fun p => K (t, p)) ((h 0).2.1 g q)).trans (hK.2.1 g t _)
  · refine (comp_mfderiv_comp (hK.1.mdifferentiable (by simp)) (hm.mdifferentiable (by simp))
      D.connection z).trans ?_
    rw [hK.2.2]
    refine (comp_mfderiv_comp (contMDiff_snd.mdifferentiable (n := ∞) (by simp))
      (hm.mdifferentiable (by simp)) (β z.1).1 z).symm.trans ?_
    refine (comp_mfderiv_comp (hψ.mdifferentiable (by simp))
      (contMDiff_snd.mdifferentiable (n := ∞) (by simp)) (β z.1).1 z).trans ?_
    exact congrArg (fun l : TangentSpace P'.IQ z.2 →L[ℝ] GroupLieAlgebra I G =>
      l ∘L mfderiv (𝓘(ℝ, ℝ).prod P'.IQ) P'.IQ Prod.snd z) ((h z.1).2.2 z.2)

/-- The phase of a family on the image of a chain is that of the composite family on the chain. -/
theorem productPhase_pushChain {k : ℝ × P.surface.carrier → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k) (s : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 →₀ ℤ)
    (y : SmoothSimplex (𝓡 2) P'.surface.carrier 2 →₀ ℤ) :
    D.productPhase hk s (pushChain φ.contMDiff 2 y) =
      D.productPhase (hk.comp (contMDiff_id.prodMap φ.contMDiff)) s y := by
  have hid : pushChain (f := id) (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) contMDiff_id 1 s = s :=
    pushChain_eq_self _ (fun _ => rfl) 1 s
  unfold UniversalData.productPhase
  conv_lhs => rw [← hid]
  rw [crossOne_pushChain, pushChain_pushChain]

/-- **The maps of Chern–Simons lines are smooth in families.** The maps of lines of a bundle map
over an orientation-preserving diffeomorphism take smooth sections along the pulled back family of
connections to smooth sections along the family. -/
theorem isSmoothSection_pushforward [FiniteDimensional ℝ V] (hγ : P.IsSmoothFamily γ)
    {Ψ : ∀ v, D.line (P'.field (γ' v)).surface.orientation (P'.field (γ' v)).connection →ₗ[ℂ]
      D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection}
    (hΨ : ∀ v, D.IsPushforward ψ φ (Ψ v))
    {σ : ∀ v, D.line (P'.field (γ' v)).surface.orientation (P'.field (γ' v)).connection}
    (hσ : IsSmoothSection D P' γ' σ) : IsSmoothSection D P γ fun v => Ψ v (σ v) := by
  refine ⟨hγ, fun c hc K k hk hK hkK F hF y => ?_⟩
  obtain ⟨y', -, hy⟩ := y.exists_eq_push φ (hΨ 0).2.2.1
  have hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ (k ∘ Prod.map id φ) :=
    hk.comp (contMDiff_id.prodMap φ.contMDiff)
  have e : ∀ t, (Ψ (c t) (σ (c t))).1 (F t) y /
        D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain =
      (σ (c t)).1 ⟨_, PrincipalBundle.comp_mem_connectionMaps (F t).2 (hΨ (c t)).1⟩ y' /
        D.productPhase hk' (Finsupp.single (segmentPath 0 t) 1) y'.chain := fun t => by
    rw [(hΨ (c t)).apply_eq (hΨ (c t)).1 (σ (c t)) (F t) hy, hy, productPhase_pushChain]
  simp only [e]
  exact hσ.2 c hc _ _ hk' (isClassifyingFamily_comp hK fun t => (hΨ (c t)).1)
    (fun t q => (congrArg (fun x => k (t, x)) ((hΨ 0).2.1 q)).symm.trans (hkK t _)) _
    (fun t q => hF t _) y'

/-- The maps of Chern–Simons lines of a bundle map commute with the parallel transports, the
actions of cylinders: they preserve the connection of the line bundle. -/
theorem isPushforward_comp_transport {β' : ℝ → P'.Connection} {β : ℝ → P.Connection} {a b : ℝ}
    {Ψ : ∀ t, D.line (P'.field (β' t)).surface.orientation (P'.field (β' t)).connection →ₗ[ℂ]
      D.line (P.field (β t)).surface.orientation (P.field (β t)).connection}
    (hΨ : ∀ t, D.IsPushforward ψ φ (Ψ t))
    {T' : D.line (P'.field (β' a)).surface.orientation (P'.field (β' a)).connection →ₗ[ℂ]
      D.line (P'.field (β' b)).surface.orientation (P'.field (β' b)).connection}
    {T : D.line (P.field (β a)).surface.orientation (P.field (β a)).connection →ₗ[ℂ]
      D.line (P.field (β b)).surface.orientation (P.field (β b)).connection}
    (hT' : IsTransport D P' β' a b T') (hT : IsTransport D P β a b T) :
    Ψ b ∘ₗ T' = T ∘ₗ Ψ a := by
  obtain ⟨K, k, hK, hk, hkK⟩ := SurfaceBundle.exists_classifyingFamily (D := D) hT.1
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (β a))
  obtain ⟨y', -, hy⟩ := y.exists_eq_push φ (hΨ 0).2.2.1
  let F : ∀ t, PrincipalBundle.connectionMaps D.connection (β t).1 := fun t =>
    ⟨_, SurfaceBundle.IsFamilyMap.slice hK t⟩
  refine LinearMap.ext fun s => lineOf_ext_apply (F := F b) (y := y) ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (hΨ b).apply_eq (hΨ b).1 _ (F b) hy,
    hT.2 _ K k hk hK hkK (F a) (F b) (fun _ => rfl) (fun _ => rfl) y,
    (hΨ a).apply_eq (hΨ a).1 _ (F a) hy, hy, productPhase_pushChain]
  exact hT'.2 s _ _ (hk.comp (contMDiff_id.prodMap φ.contMDiff))
    (isClassifyingFamily_comp hK fun t => (hΨ t).1)
    (fun t q => (congrArg (fun x => k (t, x)) ((hΨ 0).2.1 q)).symm.trans (hkK t _)) _ _
    (fun _ => rfl) (fun _ => rfl) y'

end FurtherTheory.ChernSimonsFamily
