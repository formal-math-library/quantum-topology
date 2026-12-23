/-
Paths near a path of the data are nearly symmetric for the data of nearby surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Setting

/-!
# Nearby paths are carried to nearly symmetric ones

In a trivialised family of surfaces let paths of almost complex structures tend to a nearly
symmetric path of the base, and let them be the pulled back complex structures near the diagonal.
Then they are eventually carried to nearly symmetric paths of the nearby surfaces, since taming is
an open condition.  So they are nearby paths in the sense of `IsNearbyPaths`.

## Main results

* `FurtherTheory.FloerNaturality.eventually_isNearlySymmetricPathFor_carried`: the carried paths.
* `FurtherTheory.FloerNaturality.IsNearbyPaths.of_eq_pullback`: the criterion for nearby paths.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily SymmetricProductSpace

noncomputable section

namespace FurtherTheory.FloerNaturality

section Carried

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (R a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {V W : Set (SymmetricProductSpace S d)} {ι : Type*} {l : Filter ι}
  {τ : ι → E} {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **Paths near a nearly symmetric path are carried to nearly symmetric paths**, for every metric
with the given area form. -/
theorem eventually_isNearlySymmetricPathFor_carried (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
    (hWV : W ⊆ V) (hV : IsOpen V) (hdiag : mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hJ₀ : IsNearlySymmetricPathFor mk V g J₀) (hτ : Tendsto τ l (𝓝 a₀)) (hJ : Tendsto J l (𝓝 J₀))
    (hac : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (heq : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J i s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (R (τ i)) d)) s x) :
    ∀ᶠ i in l, ∀ g₁ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun x : R (τ i) => TangentSpace 𝓘(ℝ, ℂ) x,
      (∀ (x : S) (v w : ℂ), g₁.inner (h (τ i) x)
          (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h (τ i)) x v))
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h (τ i)) x w) = g.inner x (Complex.I * v) w) →
      IsNearlySymmetricPathFor mk (Φ (τ i) '' V) g₁ (pullbackPath (Φ (τ i)).symm (J i)) := by
  obtain ⟨C, hC, hev⟩ := exists_eventually_path_sum_sq_le hV hdiag hJ₀
  filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hJ, hac⟩).eventually hev, hac, heq,
    hτ.eventually (hF.isOpen_params.mem_nhds hF.base_mem)] with i hi haci heqi hiU g₁ hg₁
  refine isNearlySymmetricPathFor_of_intertwines hF.isClosed_support hWV (hF.apply_of_notMem _ hiU)
    hg₁ (intertwines_pullbackPath (Φ (τ i)).symm (J i)).symm haci
    (fun s hs x hx v => ContinuousLinearMap.ext_iff.1 (heqi s hs x hx) v)
    fun s hs p hp v w hv hvw => ?_
  refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ (hi s hs p hp v w hvw)) hC.le
  rw [Finset.sum_add_distrib]
  refine add_pos_of_pos_of_nonneg (sum_inner_self_pos g p hv) (Finset.sum_nonneg fun k _ => ?_)
  exact inner_surface_self_nonneg g _ _

end Carried

variable {D : PointedDiagram} {A : AnalyticData D} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {R : E → Type} [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)]
  [∀ a, RiemannSurface (R a)] [∀ a, Nonempty (R a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {l : Filter ι}
  {τ : ι → E} {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **A criterion for nearby paths.**  Paths of almost complex structures that tend to a path of the
data and are the pulled back complex structures near the diagonal are nearby paths. -/
theorem IsNearbyPaths.of_eq_pullback (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W)
    (hWV : W ⊆ A.nearDiagonal) (hJ₀ : A.IsPath J₀) (hτ : Tendsto τ l (𝓝 a₀))
    (hJ : Tendsto J l (𝓝 J₀)) (hac : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i))
    (heq : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, J i s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (R (τ i)) D.d)) s x) :
    IsNearbyPaths A Φ τ J a₀ J₀ l := by
  obtain ⟨-, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  refine ⟨hτ, hJ, hac, heq, ?_⟩
  filter_upwards [eventually_isNearlySymmetricPathFor_carried hF hWV hV hdiag hJ₀ hτ hJ hac heq,
    hτ.eventually (hF.isOpen_params.mem_nhds hF.base_mem)] with i hi hiU x y φ u hu
  obtain ⟨A', -, hA'V, hA'g⟩ := PointedDiagram.exists_pushforward_data D (h (τ i))
    (hF.isOrientationPreservingOn hiU hg) A
  have hoff : EqOn (Φ (τ i)) (SymmetricProductSpace.map (h (τ i))) Wᶜ := fun z hz => by
    obtain ⟨p, rfl⟩ := mk_surjective z
    rw [hF.apply_of_notMem _ hiU p hz, SymmetricProductSpace.map_mk]
    rfl
  have hmem : ∀ z ∈ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper), z ∈ Wᶜ := fun z hz hzW =>
    disjoint_left.1 A.disjoint_closure (subset_closure (hWV hzW)) hz
  have himg : A'.nearDiagonal = Φ (τ i) '' A.nearDiagonal := by
    rw [hA'V]
    exact (image_eq_image_of_eqOn_compl (Φ (τ i)).bijective
      (symmetricHomeomorph (h (τ i))).bijective hWV hoff).symm
  have hpath : A'.IsPath (pullbackPath (Φ (τ i)).symm (J i)) := by
    show IsNearlySymmetricPathFor _ A'.nearDiagonal _ _
    rw [himg]
    exact hi A'.metric hA'g
  obtain ⟨-, hw, -, hol⟩ := hu
  exact isSmoothUpToBoundary_and_hasExponentialEnds_of_intertwines A' (Φ := Φ (τ i))
    (intertwines_pullbackPath (Φ (τ i)).symm (J i)).symm hpath
    (Tα := torus (range ∘ D.lower)) (Tβ := torus (range ∘ D.upper))
    (fun z hz => (hoff (hmem z (Or.inl hz))).symm ▸ D.mapsTo_push (h (τ i)) _ hz)
    (fun z hz => (hoff (hmem z (Or.inr hz))).symm ▸ D.mapsTo_push (h (τ i)) _ hz) x.2 y.2 hw hol

end FurtherTheory.FloerNaturality
