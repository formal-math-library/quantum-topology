/-
Rigid triangles are as many for nearby surfaces, by compactness.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Continuation
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.RigidCount
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# The number of rigid triangles for nearby surfaces

Let families over the triangle for nearby surfaces have a limit whose triangles in given classes of
index zero are regular.  When triangles of the families in these classes have convergent
subsequences, eventually each of the classes has finitely many triangles, as many as at the limit.

## Main results

* `FurtherTheory.FloerNaturality.eventually_ncard_triangleModuli_eq`: the count for any families
  whose triangles continue uniquely.
* `FurtherTheory.FloerNaturality.IsTriangleFamilyLimit.eventually_ncard_eq`: the count, for all
  the classes at once.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- **The number of triangles that continue uniquely.**  Let each triangle of the limit in a class
of `G` be the limit of triangles of the families in its class that eventually have a property and
are the only ones in a neighbourhood, and let triangles of the families in these classes have
subsequences that converge to such triangles.  Then eventually each class of `G` has finitely many
triangles, as many as at the limit, and all of them have the property. -/
theorem eventually_ncard_triangleModuli_eq {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
    {i j l : Fin N} (hij : i ≠ j) {ι : Type*} {𝔩 : Filter ι} [𝔩.IsCountablyGenerated]
    {F : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {G : Set (D.TriClass x y v)}
    {Q : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → Prop}
    (hcont : ∀ c ∈ G, ∀ u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c, ∃ O ∈ 𝓝 u₀,
      ∃ u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
        Tendsto u 𝔩 (𝓝 u₀) ∧ ∀ᶠ n in 𝔩, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c ∧
          Q n (u n) ∧ ∀ w ∈ O, w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c → w = u n)
    (hcompact : ∀ (φ : ℕ → ι) (c : ℕ → D.TriClass x y v)
      (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), Tendsto φ atTop 𝔩 →
      (∀ n, c n ∈ G ∧ u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F (φ n)) (c n)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c₀ ∈ G, ∃ u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c₀,
        Tendsto (u ∘ ψ) atTop (𝓝 u₀)) :
    ∀ᶠ n in 𝔩, ∀ c ∈ G, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).Finite ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).ncard =
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c).ncard ∧
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c, Q n u := by
  obtain ⟨N', e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  let Ω := {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) //
    IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u}
  let cls : Ω → D.TriClass x y v := fun u => Quot.mk _ u
  let M : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Set Ω :=
    fun L => {u | cls u ∈ G ∧ u.1 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L (cls u)}
  have hmem : ∀ L, ∀ c ∈ G, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L c,
      ∃ w ∈ M L, w.1 = u ∧ cls w = c := fun L c hc u hu => by
    obtain ⟨hW, hq, -⟩ := id hu
    have hq' : cls ⟨u, hW⟩ = c := hq
    exact ⟨⟨u, hW⟩, ⟨hq'.symm ▸ hc, hq'.symm ▸ hu⟩, rfl, hq'⟩
  have himage : ∀ L, ∀ c ∈ G, triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L c =
      Subtype.val '' (M L ∩ cls ⁻¹' {c}) := fun L c hc => by
    refine Subset.antisymm (fun u hu => ?_) ?_
    · obtain ⟨w, hw, rfl, hwc⟩ := hmem L c hc u hu
      exact ⟨w, ⟨hw, hwc⟩, rfl⟩
    · rintro _ ⟨w, ⟨hw, hwc⟩, rfl⟩
      exact (mem_singleton_iff.1 hwc) ▸ hw.2
  have hlab : ∀ u : Ω, ∀ᶠ u' in 𝓝 u, cls u' = cls u := fun u =>
    ((continuous_subtype_val.tendsto u).eventually
      (eventually_triangleClass_eq hNc hNo hNd u.2)).mono fun u' h => (h u'.2).symm
  have hnear : ∀ u ∈ M F₀, (∀ O ∈ 𝓝 u, ∀ᶠ n in 𝔩, (M (F n) ∩ O).Nonempty) ∧
      ∃ O ∈ 𝓝 u, ∀ᶠ n in 𝔩, ∃ u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
        Q n u' ∧ ∀ w ∈ M (F n) ∩ O, w.1 = u' := fun u hu => by
    obtain ⟨O', hO', s, hs, hev⟩ := hcont _ hu.1 _ hu.2
    refine ⟨fun O hO => ?_, Subtype.val ⁻¹' O' ∩ {w | cls w = cls u},
      inter_mem (continuous_subtype_val.continuousAt hO') (hlab u), hev.mono fun n hn =>
        ⟨s n, hn.2.1, fun w hw => hn.2.2 w.1 hw.2.1 ((show cls w = cls u from hw.2.2) ▸ hw.1.2)⟩⟩
    obtain ⟨O₁, hO₁, hO₁s⟩ := mem_nhds_induced _ _ _ |>.1 hO
    filter_upwards [hev, hs.eventually hO₁] with n hn hnO
    obtain ⟨w, hw, hws, -⟩ := hmem (F n) _ hu.1 _ hn.1
    exact ⟨w, hw, hO₁s (by rwa [mem_preimage, hws])⟩
  have hcomp : ∀ (φ : ℕ → ι) (w : ℕ → Ω), Tendsto φ atTop 𝔩 → (∀ n, w n ∈ M (F (φ n))) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w₀ ∈ M F₀, Tendsto (w ∘ ψ) atTop (𝓝 w₀) := fun φ w hφ hw => by
    obtain ⟨ψ, hψ, c₀, hc₀, u₀, hu₀, ht⟩ :=
      hcompact φ (fun n => cls (w n)) (fun n => (w n).1) hφ hw
    obtain ⟨w₀, hw₀, rfl, -⟩ := hmem F₀ c₀ hc₀ u₀ hu₀
    exact ⟨ψ, hψ, w₀, hw₀, tendsto_subtype_rng.2 ht⟩
  filter_upwards [eventually_ncard_eq_of_unique_continuation (M := fun n => M (F n)) (M₀ := M F₀)
      (lab := cls) (fun u hu => (hnear u hu).1) (fun u hu => (hnear u hu).2.imp fun O hO =>
        ⟨hO.1, hO.2.mono fun n ⟨u', _, hn⟩ w hw w' hw' =>
          Subtype.ext ((hn w hw).trans (hn w' hw').symm)⟩) hcomp fun u _ => hlab u,
    eventually_forall_of_near (M := fun n => M (F n)) (M₀ := M F₀) (Q := fun n w => Q n w.1)
      (fun u hu => (hnear u hu).2.imp fun O hO => ⟨hO.1, hO.2.mono fun n ⟨u', hu', hn⟩ w hw =>
        (hn w hw).symm ▸ hu'⟩) hcomp] with n hn hnQ c hc
  have hcard := fun L => (congrArg ncard (himage L c hc)).trans
    (ncard_image_of_injective _ Subtype.val_injective)
  refine ⟨(himage (F n) c hc).symm ▸ (hn.1.subset inter_subset_left).image _,
    (hcard (F n)).trans ((hn.2 c).trans (hcard F₀).symm), fun u hu => ?_⟩
  obtain ⟨w, hw, rfl, -⟩ := hmem (F n) c hc u hu
  exact hnQ w hw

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
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} {i j l : Fin N} {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}
  {ι : Type*} {𝔩 : Filter ι} {τ : ι → P}
  {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The number of rigid triangles for nearby surfaces.**  Let the triangles of the limit in the
classes of `G`, of index zero, be regular, and let triangles of the families in these classes have
subsequences that converge to such triangles.  Then eventually each class of `G` has finitely many
triangles, as many as at the limit. -/
theorem IsTriangleFamilyLimit.eventually_ncard_eq [𝔩.IsCountablyGenerated]
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀)
    (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hσ : ∀ x, h a₀ x = σ x)
    (hWV : W ⊆ Δ.nearDiagonal) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {G : Set (D.TriClass x y v)}
    (hG : ∀ c ∈ G,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    (hreg : ∀ c ∈ G, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ c,
      IsRegularTriangle p K₀ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)
    (hcompact : ∀ (φ : ℕ → ι) (c : ℕ → D.TriClass x y v)
      (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), Tendsto φ atTop 𝔩 →
      (∀ n, c n ∈ G ∧ u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K (φ n)) (c n)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c₀ ∈ G, ∃ u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ c₀,
        Tendsto (u ∘ ψ) atTop (𝓝 u₀)) :
    ∀ᶠ n in 𝔩, ∀ c ∈ G, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) c).Finite ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) c).ncard =
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ c).ncard := by
  filter_upwards [eventually_ncard_triangleModuli_eq Δ hij (fun c hc u₀ hu₀ =>
    hlim.exists_tendsto_unique_triangle hF hσ hWV hij hjl hil hp hp' (hG c hc) hu₀
      (hreg c hc u₀ hu₀)) hcompact] with n hn c hc using ⟨(hn c hc).1, (hn c hc).2.1⟩

end FurtherTheory.FloerNaturality
