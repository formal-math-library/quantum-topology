/-
Generic families over the triangle for nearby complex structures, near a given one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Existence
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.FamilyPullback
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Setting
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCountable

/-!
# Generic families near a given one

Let a family over the triangle be given for the base parameter of a trivialised family of surfaces.
For parameters and paths at the vertices that tend to those of this family, any properties that
hold for generic families over the triangle hold at families that tend to it.

## Main results

* `exists_seq_mem_tendsto`: points of given sets near a convergent sequence of closure points.
* `exists_generic_isTriangleFamilyLimit`: generic families near the given one.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function FloerAnalysis HeegaardFloer HeegaardFloer.ModuliTransport
open SymmetricProductSpace

namespace FurtherTheory.FloerNaturality

/-- Next to a convergent sequence of points of closures, in a first countable space, there is one of
points of the sets with the same limit. -/
theorem exists_seq_mem_tendsto {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {y₀ : Y} {u : ℕ → Y} (hu : Tendsto u atTop (𝓝 y₀)) {G : ℕ → Set Y}
    (hG : ∀ n, u n ∈ closure (G n)) : ∃ v : ℕ → Y, (∀ n, v n ∈ G n) ∧ Tendsto v atTop (𝓝 y₀) := by
  obtain ⟨U, hU, hb⟩ := (nhds_basis_opens y₀).exists_antitone_subbasis
  have h : ∀ n, ∃ v ∈ G n, ∀ m ≤ n, u n ∈ U m → v ∈ U m := by
    intro n
    have hev : ∀ᶠ v in 𝓝 (u n), ∀ m ∈ Finset.range (n + 1), u n ∈ U m → v ∈ U m :=
      (Finset.range (n + 1)).eventually_all.2 fun m _ => by
        by_cases hm : u n ∈ U m
        · filter_upwards [(hU m).2.mem_nhds hm] with v hv _ using hv
        · exact Eventually.of_forall fun v h => absurd h hm
    obtain ⟨v, hv, hvG⟩ := mem_closure_iff_nhds.1 (hG n) _ hev
    exact ⟨v, hvG, fun m hm => hv m (Finset.mem_range.2 (by omega))⟩
  choose v hvG hv using h
  refine ⟨v, hvG, hb.toHasBasis.tendsto_right_iff.2 fun m _ => ?_⟩
  filter_upwards [hu.eventually (hb.mem m), eventually_ge_atTop m] with n h1 h2 using hv n m h2 h1

section Symm

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace S' d)

/-- A path pulled back and then carried forward is the path. -/
theorem pullbackPath_symm_pullbackPath
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :
    pullbackPath φ.symm (pullbackPath φ J) = J :=
  (eq_pullbackPath (Φ := φ.symm) (intertwines_pullbackPath φ J).symm).symm

/-- A family pulled back and then carried forward is the family. -/
theorem pullbackFamily_symm_pullbackFamily
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :
    pullbackFamily φ.symm (pullbackFamily φ K) = K :=
  funext fun z => congrFun (pullbackPath_symm_pullbackPath φ fun _ => K z) 0

end Symm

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

/-- **Generic families near a given one.**  For parameters and paths that tend to those of a family
over the triangle, generic properties hold at families that tend to it. -/
theorem exists_generic_isTriangleFamilyLimit (hWV : W ⊆ Δ.nearDiagonal) (i j l : Fin N) {R : ℝ}
    (hR : 1 ≤ R)
    {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : ∀ k, IsNearlySymmetricThrough (Φ a₀) Δ.nearDiagonal Δ.metric (J₀ k))
    (hK₀ : IsTriangleFamilyThrough (Φ a₀) Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀)
    {τ : ℕ → P} (hτU : ∀ n, τ n ∈ U) (hτ : Tendsto τ atTop (𝓝 a₀))
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n k, IsNearlySymmetricThrough (Φ (τ n)) Δ.nearDiagonal Δ.metric (J n k))
    (hJlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (J₀ k)))
    {Q : ∀ n, EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (T (τ n)) D.d) → Prop}
    (hQ : ∀ n, HoldsForGenericTriangleFamily (range ∘ (diagramAt hF (hτU n)).curve i)
      (range ∘ (diagramAt hF (hτU n)).curve j) (range ∘ (diagramAt hF (hτU n)).curve l)
      (dataAt hF (hτU n) hWV).marked (dataAt hF (hτU n) hWV).nearDiagonal
      (dataAt hF (hτU n) hWV).metric (pullbackPath (Φ (τ n)).symm (J n 0))
      (pullbackPath (Φ (τ n)).symm (J n 1)) (pullbackPath (Φ (τ n)).symm (J n 2)) (Q n)) :
    ∃ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R atTop τ J K a₀ J₀ K₀ ∧
      ∀ᶠ n in atTop, Q n (pullbackFamily (Φ (τ n)).symm (K n)) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨J', hJ'⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨-, -, hV, hdiag, -, -, -⟩ := (hJ' i j).1
  obtain ⟨L, hL⟩ := exists_isTriangleFamilyLimit hF hV hdiag hR hJ₀ hK₀ hτU hτ hJ hJlim
  set A := FamilySpace.smoothFamilies (X := SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ)
    fun _ _ => univ
  have := FamilySpace.firstCountableTopology_smoothFamilies (E := Fin D.d → ℂ)
    (X := SymmetricProductSpace D.Surface D.d) (A := fun _ _ => univ)
  have hA : ∀ {a : P} {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} {K}, IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal
        Δ.metric (J 0) (J 1) (J 2) R K → K ∈ A := fun h =>
    ⟨contDiffOn_coefficients_family h.contMDiffOn, fun _ _ _ => mem_univ _⟩
  let u : ℕ → A := fun n => if h : L n ∈ A then ⟨L n, h⟩ else ⟨K₀, hA hK₀⟩
  have hu : Tendsto u atTop (𝓝 ⟨K₀, hA hK₀⟩) := by
    refine tendsto_subtype_rng.2 (hL.tendsto_family.congr' ?_)
    filter_upwards [hL.family] with n hn
    simp only [u, dif_pos (hA hn)]
  let G : ℕ → Set A := fun n => {K | IsTriangleFamilyThrough (Φ (τ n)) Δ.nearDiagonal Δ.metric
    (J n 0) (J n 1) (J n 2) R (L n) → IsTriangleFamilyThrough (Φ (τ n)) Δ.nearDiagonal Δ.metric
      (J n 0) (J n 1) (J n 2) R K.1 ∧ Q n (pullbackFamily (Φ (τ n)).symm K.1)}
  have hG : ∀ n, u n ∈ closure (G n) := by
    intro n
    by_cases hn : IsTriangleFamilyThrough (Φ (τ n)) Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2)
      R (L n)
    · obtain ⟨-, G', -, hG', hPG⟩ := hQ n R hR
      have hback : ∀ J, pullbackPath (Φ (τ n)) (pullbackPath (Φ (τ n)).symm J) = J :=
        pullbackPath_symm_pullbackPath (Φ (τ n)).symm
      have hthrough := fun K hK => by
        simpa only [hback] using isTriangleFamilyThrough_pullbackFamily hF (hτU n) hWV (i := i)
          (j := j) (l := l) (Jab := pullbackPath (Φ (τ n)).symm (J n 0))
          (Jbc := pullbackPath (Φ (τ n)).symm (J n 1)) (Jac := pullbackPath (Φ (τ n)).symm (J n 2))
          (R := R) (K := K) hK
      have hψ : Continuous fun K : {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace (T (τ n)) D.d) // IsTriangleFamily _ _ _ _ _ _ _ _ _ _ K} =>
          (⟨pullbackFamily (Φ (τ n)) K.1, hA (hthrough K.1 K.2)⟩ : A) := by
        refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun K₁ => ?_) _
        exact tendsto_family_of_intertwines (φ := Φ (τ n)) (F' := fun K => K.1)
          (fun K => contDiffOn_coefficients_family K.2.1) (contDiffOn_coefficients_family K₁.2.1)
          (fun K z _ => mfderiv_pullbackFamily K.1 z) (fun z _ => mfderiv_pullbackFamily K₁.1 z)
          continuous_subtype_val.continuousAt
      have h1 := mem_closure_image hψ.continuousAt
        (hG' ⟨_, isTriangleFamily_pullbackFamily_symm hF (hτU n) hWV i j l hn⟩)
      have h2 : u n = ⟨pullbackFamily (Φ (τ n)) (pullbackFamily (Φ (τ n)).symm (L n)), hA
          (hthrough _ (isTriangleFamily_pullbackFamily_symm hF (hτU n) hWV i j l hn))⟩ :=
        (dif_pos (hA hn)).trans (Subtype.ext
          (pullbackFamily_symm_pullbackFamily (Φ (τ n)).symm (L n)).symm)
      rw [h2]
      refine closure_mono ?_ h1
      rintro _ ⟨K, hK, rfl⟩ -
      exact ⟨hthrough K.1 K.2, (congrArg (Q n)
        (pullbackFamily_symm_pullbackFamily (Φ (τ n)) K.1)).mpr (hPG K hK)⟩
    · exact subset_closure fun h => absurd h hn
  obtain ⟨K, hKG, hK⟩ := exists_seq_mem_tendsto hu hG
  exact ⟨fun n => (K n).1, ⟨hJ₀, hK₀, hL.path, hL.family.mono fun n hn => (hKG n hn).1, hτ, hJlim,
    tendsto_subtype_rng.1 hK⟩, hL.family.mono fun n hn => (hKG n hn).2⟩

end FurtherTheory.FloerNaturality
