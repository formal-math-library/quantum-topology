/-
Stabilisers of connections on the Chern–Simons lines and gauge paths of flat connections.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Gauge
import Canon.Lemmas.ChernSimons.Prequantum.Transport
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatPhase
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.SimplyConnected

/-!
# The action of stabilisers on the lines

A gauge transformation that fixes a connection acts on its line by a number of modulus one,
multiplicatively, constant along paths of connections that it fixes.  Along a path of flat
connections the lifts of a path of gauge transformations commute with the transports, so the
identity component of the stabiliser of a flat connection acts trivially.

## Main results

* `ChernSimons.exists_stabiliserPhase`, `ChernSimons.isGaugeLift_smul_id_eq`
* `ChernSimons.IsTransport.comp_isGaugeLift_of_flat`
* `ChernSimons.SurfaceBundle.mem_flatStar_of_isPullback`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

namespace SurfaceBundle

variable {P : SurfaceBundle I G} {φ : P.Gauge} {A' A : P.Connection}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The pullback of a flat connection is flat. -/
theorem IsPullback.mem_flatConnections (h : P.IsPullback φ A' A)
    (hA : A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) :
    A'.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth :=
  ⟨A'.2, fun p v w => by
    rw [show A'.1 = fun q => A.1 (φ.toDiffeomorph q) ∘L mfderiv P.IQ P.IQ φ.toDiffeomorph q from
      h]
    exact (LieGroup.curvatureForm_comp_mfderiv φ.toDiffeomorph.contMDiff
      (fun q => LieGroup.differentiableWithinAt_formInChart A.2.contMDiff q) p v w).trans
        (hA.2 _ _ _)⟩

end SurfaceBundle

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {φ : P.Gauge}

/-- The number by which a gauge transformation acts on a line is determined by it. -/
theorem isGaugeLift_smul_id_eq {A : P.Connection} (hφ : P.IsPullback φ A A) {z z' : ℂ}
    (hz : IsGaugeLift D P φ (A' := A) (A := A) (z • LinearMap.id))
    (hz' : IsGaugeLift D P φ (A' := A) (A := A) (z' • LinearMap.id)) : z = z' := by
  obtain ⟨Ψ, -, huniq, -⟩ := exists_isGaugeLift D hφ
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D (P.field A)
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
  have e := congrArg (fun T : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
      D.line (P.field A).surface.orientation (P.field A).connection => (T u).1 F y)
    ((huniq _ hz).trans (huniq _ hz').symm)
  exact mul_right_cancel₀ (b := u.1 F y) (fun h => by simpa [h] using hu F y) e

/-- A gauge transformation that fixes a connection acts on its line by a number of modulus one. -/
theorem exists_isGaugeLift_smul_id {A : P.Connection} (hφ : P.IsPullback φ A A) :
    ∃ z : Circle, IsGaugeLift D P φ (A' := A) (A := A) ((z : ℂ) • LinearMap.id) := by
  obtain ⟨Ψ, hΨ, -, hiso⟩ := exists_isGaugeLift D hφ
  obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D (P.field A)
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
  obtain ⟨c, hc⟩ := hspan (Ψ u)
  have hc1 : ‖c‖ = 1 := by
    have h := hiso.norm_eq u F y F y
    rw [hc, hu] at h
    have h' : ‖c * u.1 F y‖ = 1 := h
    rwa [norm_mul, hu, mul_one] at h'
  refine ⟨⟨c, mem_sphere_zero_iff_norm.2 hc1⟩, ?_⟩
  have e : Ψ = c • LinearMap.id := LinearMap.ext fun s => by
    obtain ⟨d, rfl⟩ := hspan s
    rw [map_smul, hc, smul_smul, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_comm]
  exact e ▸ hΨ

/-- **The lifts of a path of gauge transformations commute with the transports along paths of
flat connections.** -/
theorem IsTransport.comp_isGaugeLift_of_flat {γ' γ : ℝ → P.Connection}
    (hflat : ∀ t, (γ t).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) {Φ : ℝ → P.Gauge}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) P.IQ ∞
      fun z : ℝ × P.bundle.E => (Φ z.1).toDiffeomorph z.2)
    (h : ∀ t, P.IsPullback (Φ t) (γ' t) (γ t)) (hK : ∃ K, P.IsClassifyingFamily D γ K)
    (hK' : ∃ K, P.IsClassifyingFamily D γ' K) {a b : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line (P.field
        (γ b)).surface.orientation (P.field (γ b)).connection}
    {T' : D.line (P.field (γ' a)).surface.orientation (P.field (γ' a)).connection →ₗ[ℂ] D.line
        (P.field (γ' b)).surface.orientation (P.field (γ' b)).connection}
    {Ψa : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ' a)).surface.orientation (P.field (γ' a)).connection}
    {Ψb : D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection →ₗ[ℂ] D.line
        (P.field (γ' b)).surface.orientation (P.field (γ' b)).connection}
    (hT : IsTransport D P γ a b T) (hT' : IsTransport D P γ' a b T')
    (hΨa : IsGaugeLift D P (Φ a) Ψa) (hΨb : IsGaugeLift D P (Φ b) Ψb) :
    Ψb.comp T = T'.comp Ψa := by
  obtain ⟨K, hK⟩ := hK
  obtain ⟨L, hL⟩ := hK'
  obtain ⟨k, hk, hkK⟩ := P.isSmooth.exists_baseMap_prod D.isSmooth hK.1 hK.2.1
  obtain ⟨l, hl, hlL⟩ := P.isSmooth.exists_baseMap_prod D.isSmooth hL.1 hL.2.1
  have hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1 :=
    (SurfaceBundle.isClassifyingFamily_iff.1 hK).slice
  have hLs : ∀ t, (fun q => L (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ' t).1 :=
    (SurfaceBundle.isClassifyingFamily_iff.1 hL).slice
  have hJs : ∀ t, (fun q => K (t, (Φ t).toDiffeomorph q)) ∈
      PrincipalBundle.connectionMaps D.connection (γ' t).1 := fun t =>
    PrincipalBundle.comp_mem_connectionMaps (hKs t) (h t).mem_connectionMaps
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ a))
  refine LinearMap.ext fun s => lineOf_ext_apply (F := ⟨_, hJs b⟩) (y := y) ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    hΨb.apply_eq (T s) ⟨_, hKs b⟩ ⟨_, hJs b⟩ (fun _ => rfl) y,
    hT.2 s K k hk hK hkK ⟨_, hKs a⟩ ⟨_, hKs b⟩ (fun _ => rfl) (fun _ => rfl) y,
    ← hΨa.apply_eq s ⟨_, hKs a⟩ ⟨_, hJs a⟩ (fun _ => rfl) y]
  set σ := Ψa s
  have hs := hT'.2 σ L l hl hL hlL ⟨_, hLs a⟩ ⟨_, hLs b⟩ (fun _ => rfl) (fun _ => rfl) y
  have e := segmentPhase_eq_of_flat (fun t => (h t).mem_flatConnections (hflat t))
    hL.1 hL.2.1 hLs (hK.1.comp (contMDiff_fst.prodMk hΦ))
    (fun g t q => (congrArg (fun p => K (t, p)) ((Φ t).map_smul g q)).trans (hK.2.1 g t _)) hJs
    hl hk hlL (fun t q => (congrArg (fun x => k (t, x)) ((Φ t).proj_apply q).symm).trans (hkK t _))
    (Ka := ⟨_, hLs a⟩) (Kb := ⟨_, hLs b⟩) (Ja := ⟨_, hJs a⟩) (Jb := ⟨_, hJs b⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) σ (T' σ) y
  rw [← hs] at e
  by_cases h0 : (T' σ).1 ⟨_, hLs b⟩ y = 0
  · have hz : σ.1 ⟨_, hLs a⟩ y = 0 := by
      rw [h0] at hs
      refine (mul_eq_zero.1 hs.symm).resolve_left fun hp => ?_
      have h1 := D.norm_segmentPhase hl a b y.chain
      rw [hp, norm_zero] at h1
      exact zero_ne_one h1
    rw [D.apply_eq_zero (F' := ⟨_, hJs b⟩) (y' := y) h0,
      D.apply_eq_zero (F' := ⟨_, hJs a⟩) (y' := y) hz, mul_zero]
  · exact (mul_left_cancel₀ h0 ((mul_comm _ _).trans e)).symm

variable (D) in
/-- **The character of a stabiliser.**  The stabiliser of a flat connection acts on its line by a
multiplicative function to the circle that is trivial on the identity component. -/
theorem exists_stabiliserPhase (A : P.Connection)
    (hA : A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) :
    ∃ χ : P.Gauge → Circle,
      (∀ φ, P.IsPullback φ A A →
        IsGaugeLift D P φ (A' := A) (A := A) ((χ φ : ℂ) • LinearMap.id)) ∧
      (∀ φ ψ θ : P.Gauge, P.IsPullback φ A A → P.IsPullback ψ A A →
        (∀ q, θ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q)) →
          χ θ = χ φ * χ ψ) ∧
      ∀ φ, P.IsStabiliserHomotopic A φ → χ φ = 1 := by
  have hex : ∀ φ : P.Gauge, ∃ z : Circle, P.IsPullback φ A A →
      IsGaugeLift D P φ (A' := A) (A := A) ((z : ℂ) • LinearMap.id) := fun φ => by
    by_cases h : P.IsPullback φ A A
    · obtain ⟨z, hz⟩ := exists_isGaugeLift_smul_id (D := D) h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose χ hχ using hex
  have hcomp : ∀ φ ψ θ : P.Gauge, P.IsPullback φ A A → P.IsPullback ψ A A →
      (∀ q, θ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q)) →
        IsGaugeLift D P θ (A' := A) (A := A) (((χ φ * χ ψ : Circle) : ℂ) • LinearMap.id) := by
    intro φ ψ θ hφ hψ hθ
    obtain ⟨Ψ, hΨ, -⟩ := exists_isGaugeLift D (SurfaceBundle.IsPullback.trans hθ hφ hψ)
    have e := (hχ φ hφ).comp hθ hφ hψ (hχ ψ hψ) hΨ
    rw [LinearMap.smul_comp, LinearMap.id_comp, smul_smul, ← Circle.coe_mul, mul_comm (χ ψ)] at e
    exact e ▸ hΨ
  refine ⟨χ, hχ, fun φ ψ θ hφ hψ hθ => Circle.ext (isGaugeLift_smul_id_eq
    (SurfaceBundle.IsPullback.trans hθ hφ hψ) (hχ θ (SurfaceBundle.IsPullback.trans hθ hφ hψ))
    (hcomp φ ψ θ hφ hψ hθ)), ?_⟩
  rintro φ ⟨Φ, hΦ, hfix, h0, h1⟩
  have hφ : P.IsPullback φ A A := by
    refine SurfaceBundle.IsPullback.trans (φ := Φ 1) (ψ := SurfaceBundle.gaugeRefl P)
      (fun q => ?_) (hfix 1) (SurfaceBundle.IsPullback.refl A)
    exact (h1 q).symm
  refine Circle.ext (isGaugeLift_smul_id_eq hφ (hχ φ hφ) ?_)
  obtain ⟨⟨F⟩, -⟩ := exists_classifying_cycle D (P.field A)
  have hK : P.IsClassifyingFamily D (fun _ => A) fun z => F.1 z.2 := by
    refine ⟨F.2.1.comp contMDiff_snd, fun g t q => F.2.2.1 g q, fun z => ?_⟩
    refine (comp_mfderiv_comp (F.2.1.mdifferentiable (by simp))
      (contMDiff_snd.mdifferentiable (n := ∞) (by simp)) D.connection z).trans ?_
    exact congrArg (fun L => L ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) P.IQ Prod.snd z) (F.2.2.2 z.2)
  obtain ⟨Ψ₀, hΨ₀, -⟩ := exists_isGaugeLift D (hfix 0)
  have hid : Ψ₀ = LinearMap.id := LinearMap.ext fun s => by
    obtain ⟨⟨F'⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
    exact lineOf_ext_apply (F := F') (y := y)
      (hΨ₀.apply_eq s F' F' (fun q => congrArg F'.1 (h0 q).symm) y)
  obtain ⟨Ψ₁, hΨ₁, -⟩ := exists_isGaugeLift D (hfix 1)
  have hT : IsTransport D P (fun _ => A) 0 1 LinearMap.id := isTransport_const A 0 1
  have e := IsTransport.comp_isGaugeLift_of_flat (γ := fun _ => A) (γ' := fun _ => A)
    (fun _ => hA) hΦ hfix ⟨_, hK⟩ ⟨_, hK⟩ hT hT hΨ₀ hΨ₁
  rw [LinearMap.id_comp, LinearMap.comp_id, hid] at e
  rw [Circle.coe_one, one_smul]
  refine (actsTrivially_iff_apply_comp_eq D hφ).2 fun s F y => ?_
  have h2 := hΨ₁.apply_eq s F
    ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 hφ.mem_connectionMaps⟩
    (fun q => congrArg F.1 (h1 q).symm) y
  rwa [e] at h2

/-- **The connections with smallest stabiliser acting trivially are invariant under the gauge
group.** -/
theorem SurfaceBundle.mem_flatStar_of_isPullback {A' A : P.Connection}
    (h : P.IsPullback φ A' A) (hA : A ∈ flatStar D P) : A' ∈ flatStar D P := by
  obtain ⟨hflat, hiff, htriv⟩ := hA
  have hconj : ∀ ψ, P.IsPullback ψ A' A' →
      P.IsPullback (gaugeTrans (gaugeSymm φ) (gaugeTrans ψ φ)) A A := fun ψ hψ => by
    have h1 : P.IsPullback (gaugeTrans ψ φ) A' A := IsPullback.trans (fun _ => rfl) h hψ
    exact IsPullback.trans (φ := gaugeTrans ψ φ) (ψ := gaugeSymm φ) (fun _ => rfl) h1 h.symm
  refine ⟨h.mem_flatConnections hflat, fun ψ => ⟨fun hψ => ?_, fun hψ => hψ.isPullback A'⟩,
    fun ψ hψ => ?_⟩
  · obtain ⟨c, hc, he⟩ := (hiff _).1 (hconj ψ hψ)
    refine ⟨c, hc, fun q => φ.toDiffeomorph.injective ?_⟩
    have e := he (φ.toDiffeomorph q)
    rw [φ.proj_apply] at e
    refine Eq.trans ?_ (φ.map_smul _ q).symm
    exact (congrArg (fun p => φ.toDiffeomorph (ψ.toDiffeomorph p))
      (φ.toDiffeomorph.symm_apply_apply q).symm).trans e
  · obtain ⟨Ψ, hΨ, -, hiso⟩ := exists_isGaugeLift D h
    obtain ⟨Ψ', hΨ', -⟩ := exists_isGaugeLift D hψ
    obtain ⟨Ψ'', hΨ'', -⟩ :=
      exists_isGaugeLift D (IsPullback.trans (χ := gaugeTrans ψ φ) (fun _ => rfl) h hψ)
    have e1 := hΨ.comp (fun _ => rfl) h hψ hΨ' hΨ''
    have e2 := (htriv _ (hconj ψ hψ)).comp
      (fun q => (congrArg (fun p => φ.toDiffeomorph (ψ.toDiffeomorph p))
        (φ.toDiffeomorph.symm_apply_apply q).symm)) (hconj ψ hψ) h hΨ hΨ''
    have hid : Ψ' = LinearMap.id := LinearMap.ext fun s => by
      obtain ⟨τ, rfl⟩ := hiso.bijective.2 s
      exact LinearMap.congr_fun (e1.symm.trans e2) τ
    rw [hid] at hΨ'
    exact hΨ'

end ChernSimons

end
