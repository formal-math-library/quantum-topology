/-
Regular triangles of index zero have exactly one continuation for nearby surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Regularity
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.RigidTriangle
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Straightening
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Taming
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.UniformConvergence
import Canon.Lemmas.FloerAnalysis.CONT.Transport.NearlySymmetric

/-!
# Continuation of triangles to nearby surfaces

Let the surface of the base parameter of a trivialised family be that of the data, up to a
biholomorphism.  Then families over the triangle and paths that are nearly symmetric through the
base identification are so for the data.  When families for nearby surfaces have such a limit, a
regular triangle of index zero of the limit has eventually exactly one triangle of its class near
it.

## Main results

* `isNearlySymmetricPathFor_of_base`, `isTriangleFamily_of_base`: paths and families at the base.
* `IsTriangleFamilyLimit.exists_forall`: a limit with the properties for all indices.
* `IsTriangleFamilyLimit.exists_tendsto_unique_triangle`: the continuation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis FloerAnalysis.Transport HeegaardFloer
open HeegaardFloer.ModuliTransport

noncomputable section

namespace FurtherTheory.FloerNaturality

section Limit

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {V : Set (SymmetricProductSpace S d)} {P : Type*} [TopologicalSpace P] {T : P → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d} {R : ℝ} {ι : Type*} {𝔩 : Filter ι} {τ : ι → P}
  {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {a₀ : P}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- Families with a limit may be changed at few indices such that all of them, and their paths,
are nearly symmetric through the identification for some parameter of a neighbourhood. -/
theorem IsTriangleFamilyLimit.exists_forall (h : IsTriangleFamilyLimit Φ V g R 𝔩 τ J K a₀ J₀ K₀)
    {U : Set P} (hU : U ∈ 𝓝 a₀) :
    ∃ (τ' : ι → P) (J' : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (K' : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      (∀ i, τ' i ∈ U ∧ (∀ k, IsNearlySymmetricThrough (Φ (τ' i)) V g (J' i k)) ∧
        IsTriangleFamilyThrough (Φ (τ' i)) V g (J' i 0) (J' i 1) (J' i 2) R (K' i)) ∧
      J' =ᶠ[𝔩] J ∧ K' =ᶠ[𝔩] K := by
  have key : ∀ i, ∃ (a : P)
      (Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      (a ∈ U ∧ (∀ k, IsNearlySymmetricThrough (Φ a) V g (Q k)) ∧
        IsTriangleFamilyThrough (Φ a) V g (Q 0) (Q 1) (Q 2) R L) ∧
      (τ i ∈ U → (∀ k, IsNearlySymmetricThrough (Φ (τ i)) V g (J i k)) →
        IsTriangleFamilyThrough (Φ (τ i)) V g (J i 0) (J i 1) (J i 2) R (K i) →
          Q = J i ∧ L = K i) := fun i => by
    by_cases hi : τ i ∈ U ∧ (∀ k, IsNearlySymmetricThrough (Φ (τ i)) V g (J i k)) ∧
        IsTriangleFamilyThrough (Φ (τ i)) V g (J i 0) (J i 1) (J i 2) R (K i)
    · exact ⟨τ i, J i, K i, hi, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨a₀, J₀, K₀, ⟨mem_of_mem_nhds hU, h.base_path, h.base_family⟩,
        fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hi⟩
  choose τ' J' K' hall heq using key
  have hgood := ((h.tendsto_param.eventually hU).and h.path).and h.family
  exact ⟨τ', J', K', hall, hgood.mono fun i hi => (heq i hi.1.1 hi.1.2 hi.2).1,
    hgood.mono fun i hi => (heq i hi.1.1 hi.1.2 hi.2).2⟩

end Limit

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W)
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} (hσ : ∀ x, h a₀ x = σ x)

include hF hσ

/-- A path that is nearly symmetric through the identification for the base parameter is so for
the data, when the map of the surfaces is a biholomorphism. -/
theorem isNearlySymmetricPathFor_of_base
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsNearlySymmetricThrough (Φ a₀) Δ.nearDiagonal Δ.metric J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J := by
  have hΦ : Φ a₀ = realDiffeomorph (symMap (d := D.d) σ) := Diffeomorph.ext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    rw [hF.apply_base, realDiffeomorph_apply, symMap_mk]
    exact congrArg SymmetricProductSpace.mk (funext fun k => hσ (p k))
  refine ⟨hJ.isAlmostComplexPath, fun s hs x hx v => ?_, hJ.tames⟩
  rw [hJ.eq_pullback s hs x hx, hΦ]
  exact ContinuousLinearMap.ext_iff.1 (congrFun (congrFun (eq_pullbackPath
    (J' := complexStructurePath _) (intertwines_smul_I (symMap (d := D.d) σ))).symm s) x) v

/-- A family over the triangle that is nearly symmetric through the identification for the base
parameter is so for the data, when the map of the surfaces is a biholomorphism. -/
theorem isTriangleFamily_of_base (i j l : Fin N)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamilyThrough (Φ a₀) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) :
    IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac R K := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  have hmem := fun z hz => isNearlySymmetricPathFor_of_base hF hσ
    (hK.isNearlySymmetricThrough z hz)
  exact ⟨hK.contMDiffOn, fun z hz => ⟨⟨(hJ₀ i j).1, hmem z hz⟩, (hJ₀ j l).1, hmem z hz⟩,
    hK.incoming, hK.corner, hK.outgoing⟩

variable (hWV : W ⊆ Δ.nearDiagonal) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {R : ℝ} {ι : Type*} {𝔩 : Filter ι}
  {τ : ι → P}
  {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include hWV hij hjl hil hp hp'

/-- **Continuation to nearby surfaces.**  Let families over the triangle for nearby surfaces have
a limit for the surface of the data.  Near a regular triangle of index zero of the limit there is
eventually exactly one triangle of its class; it is regular and tends to it. -/
theorem IsTriangleFamilyLimit.exists_tendsto_unique_triangle
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
    (hc0 : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ c)
    (hreg : IsRegularTriangle p K₀ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀) :
    ∃ O ∈ 𝓝 u₀, ∃ u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      Tendsto u 𝔩 (𝓝 u₀) ∧ ∀ᶠ n in 𝔩, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) c ∧
        IsRegularTriangle p (K n) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 (u n) ∧
        ∀ w ∈ O, w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) c → w = u n := by
  obtain ⟨N', e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨τ', J', K', hall, hJ', hK'⟩ :=
    hlim.exists_forall (hF.isOpen_params.mem_nhds hF.base_mem)
  have hsm := fun n => contDiffOn_coefficients_family (hall n).2.2.contMDiffOn
  have hend : ∀ {Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}
      {L : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a : P},
      IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric (Q 0) (Q 1) (Q 2) R L →
      ∀ z ∈ puncturedTriangle, (z ∈ incomingEnd R → L z = Q 0 (stripCoordinate z)) ∧
        (Complex.I * z ∈ incomingEnd R → L z = Q 1 (stripCoordinate (Complex.I * z))) ∧
        (z ∈ outgoingEnd R → L z = Q 2 (stripCoordinate z)) := fun hL z hz =>
    ⟨hL.incoming z hz, hL.corner z hz, hL.outgoing z hz⟩
  obtain ⟨O, hO, u, hu, hev⟩ := exists_tendsto_unique_triangle_of_regular Δ hij hjl hil hp hp'
    (isNearlySymmetricPathFor_of_base hF hσ (hlim.base_path 0))
    (isNearlySymmetricPathFor_of_base hF hσ (hlim.base_path 1))
    (isNearlySymmetricPathFor_of_base hF hσ (hlim.base_path 2))
    (isTriangleFamily_of_base hF hσ i j l hlim.base_family) hc0 hu₀ hreg (he j i hij.symm)
    (f := 𝔩) (F := K') hsm
    (fun n z hz => ((hall n).2.2.isNearlySymmetricThrough z hz).isAlmostComplexPath.1 0
      ⟨le_rfl, zero_le_one⟩)
    (fun n b z hz q hq =>
      ((hall n).2.2.isNearlySymmetricThrough z hz).exists_straightening Δ b hq)
    (fun n => exists_compact_values (hend (hall n).2.2))
    (comeTogether_of_ends (P := J') (P₀ := J₀)
      (fun n k => PathCoefficients.contDiffOn_coefficients ((hall n).2.1 k).isAlmostComplexPath.2)
      (fun k => PathCoefficients.contDiffOn_coefficients (hlim.base_path k).isAlmostComplexPath.2)
      (fun k => (hlim.tendsto_path k).congr' (hJ'.mono fun n hn => (congrFun hn k).symm)) hsm
      (contDiffOn_coefficients_family hlim.base_family.contMDiffOn)
      (hlim.tendsto_family.congr' (hK'.mono fun n hn => hn.symm))
      (fun n => hend (hall n).2.2) (hend hlim.base_family))
    (Eventually.of_forall fun n w hw => by
      obtain ⟨hw, hx, hy, hv⟩ := triangle_regularity hF (hall n).1 hWV hij hjl hil
        ((hall n).2.1 0) ((hall n).2.1 1) ((hall n).2.1 2) (hall n).2.2 hw
      rw [← stripForm_eq_cornerForm] at hx hv
      exact ⟨hw, exists_isPieceTriangle (he j i hij.symm).contMDiff hw hx hy hv⟩)
  exact ⟨O, hO, u, hu, (hev.and hK').mono fun n hn => hn.2 ▸ hn.1⟩

end FurtherTheory.FloerNaturality
