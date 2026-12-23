/-
No spheres of nearby complex structures accumulate at a point without spheres.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbySpheres.Energy
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbySpheres.Shrinking

/-!
# No spheres near a parameter

Let the surface vary in a trivialised family and let `x₀` be a tuple of distinct points through
which the symmetric product of the fixed surface has only constant spheres.  Then the same holds,
for spheres of the positive class, for every parameter near the base and every structure near the
complex one: such spheres have bounded energy, so some of them would shrink to `x₀`, off the
divisor which they have to meet.

## Main results

* `FurtherTheory.FloerNaturality.not_forall_exists_isUnitSphere_family`: the statement for
  sequences.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal NNReal
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric SymmetricProductSpace FloerAnalysis FloerTheory.GenericPaths

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {d : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {V W : Set (SymmetricProductSpace S d)}

/-- **No spheres near a parameter.**  Nearly symmetric structures for surfaces that tend to the
fixed one, which read there tend to the complex structure, do not all have a sphere of the positive
class through `x₀`, if the complex structure has only constant spheres through `x₀`. -/
theorem not_forall_exists_isUnitSphere_family (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
    (hWV : W ⊆ V) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : IsInvariantI g) {x₀ : SymmetricProductSpace S d} (hx₀ : x₀ ∉ V)
    (hconst : ∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 = x₀ → ∀ z, u z = x₀) {τ : ℕ → E} (hτ : Tendsto τ atTop (𝓝 a₀))
    {F : ∀ n, EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T (τ n)) d)}
    (hFn : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ (τ n) '' V) (g' (τ n))
      fun _ => F n)
    (hlim : Tendsto (fun n => pullbackPath (Φ (τ n)) fun _ => F n) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace S d)))) {z : S} :
    ¬ ∀ n, ∃ u v, FloerAnalysis.GenericPaths.IsUnitSphere SymmetricProductSpace.mk (h (τ n) z)
      (F n) u v ∧ u 0 = Φ (τ n) x₀ := by
  intro hsph
  choose u v huv hu0 using hsph
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(mk_surjective (S := S) (d := d)).range_eq ▸ isCompact_range (ContinuousMap.continuous _)⟩
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin d → ℂ) (M := SymmetricProductSpace S d)
  obtain ⟨C, hC⟩ := exists_eventually_energy_le_of_spheres hF G hV hdiag hg hWV hτ hFn hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hC.and (hτ.eventually (hF.isOpen_params.mem_nhds hF.base_mem)))
  obtain ⟨p₀, rfl⟩ := mk_surjective x₀
  have hinj : Injective p₀ := not_not.1 fun hp => hx₀ (hdiag ⟨p₀, hp, rfl⟩)
  have hbase : ∀ n ≥ N, Φ (τ n) (SymmetricProductSpace.mk p₀) =
      SymmetricProductSpace.mk fun k => h (τ n) (p₀ k) := fun n hn =>
    hF.apply_of_notMem _ (hN n hn).2 p₀ fun hW => hx₀ (hWV hW)
  have hJ : ∀ n, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ =>
      pullbackPath (Φ (τ (n + N))) (fun _ => F (n + N)) 0 := fun n =>
    isAlmostComplexPath_of_intertwines
      (intertwines_pullbackPath (Φ (τ (n + N))) fun _ => F (n + N)).symm (hFn (n + N)).1
  set J : ℕ → EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
    fun n => pullbackPath (Φ (τ (n + N))) (fun _ => F (n + N)) 0
  have hJlim : Tendsto J atTop (𝓝 (complexStructure (SymmetricProductSpace S d))) := by
    have hind := Topology.IsInducing.mk (tX := smoothFieldTopology 𝓘(ℝ, Fin d → ℂ))
      (tY := smoothPathTopology 𝓘(ℝ, Fin d → ℂ))
      (f := fun (F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) _ => F) rfl
    exact hind.tendsto_nhds_iff.2 (hlim.comp (tendsto_add_atTop_nat N))
  obtain ⟨w, hw⟩ := exists_notMem_points (SymmetricProductSpace.mk p₀)
  have hpts : ∀ n ≥ N, ∀ x ∉ W, h (τ n) w ∈ points (Φ (τ n) x) → w ∈ points x := by
    intro n hn x hx hmem
    obtain ⟨p, rfl⟩ := mk_surjective x
    rw [hF.apply_of_notMem _ (hN n hn).2 p hx] at hmem
    obtain ⟨k, hk⟩ := mem_points_mk.1 hmem
    exact mem_points_mk.2 ⟨k, (h (τ n)).injective hk⟩
  obtain ⟨n, hn⟩ := exists_range_subset_of_spheres G hJ hJlim hconst
    (u := fun n ζ => (Φ (τ (n + N))).symm (u (n + N) ζ))
    (v := fun n ζ => (Φ (τ (n + N))).symm (v (n + N) ζ))
    (fun n ζ hζ => congrArg (Φ (τ (n + N))).symm ((huv (n + N)).1 ζ hζ))
    (fun n => by rw [hu0, (Φ (τ (n + N))).symm_apply_apply])
    (fun n f hf => by
      have hw : ∀ w ∈ ({u (n + N), v (n + N)} : Set C(ℂ, SymmetricProductSpace (T (τ (n + N))) d)),
          ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun ζ => (Φ (τ (n + N))).symm (w ζ)) ∧
          ∀ ζ : ℂ, planeDeriv (fun ζ => (Φ (τ (n + N))).symm (w ζ)) ζ Complex.I =
            J n ((Φ (τ (n + N))).symm (w ζ))
              (planeDeriv (fun ζ => (Φ (τ (n + N))).symm (w ζ)) ζ 1) := fun w hw =>
        ⟨(Φ (τ (n + N))).symm.contMDiff.comp ((huv (n + N)).2.1 w hw).1, fun ζ =>
          planeDeriv_symm_comp (Φ (τ (n + N)))
            (((huv (n + N)).2.1 w hw).1.mdifferentiableAt (by simp))
            (((huv (n + N)).2.1 w hw).2 ζ)⟩
      obtain rfl | rfl := hf
      · exact hw _ (by simp)
      · exact hw _ (by simp))
    (fun n => (hN (n + N) (Nat.le_add_left N n)).1 _ _ _ (huv (n + N)) (by
      rw [hu0, hbase _ (Nat.le_add_left N n), nodup_points_mk]
      exact (h (τ (n + N))).injective.comp hinj))
    (inter_mem (hF.isClosed_support.isOpen_compl.mem_nhds fun hW => hx₀ (hWV hW))
      ((isClosed_setOf_mem_points w).isOpen_compl.mem_nhds hw))
  -- but the second chart meets the divisor
  have : ConnectedSpace (T (τ (n + N))) :=
    (h (τ (n + N))).surjective.connectedSpace (h (τ (n + N))).continuous
  obtain ⟨ζ, hζ⟩ := exists_mem_points_of_sphere (huv (n + N)).1 (huv (n + N)).2.2
    (w := h (τ (n + N)) w) (fun hmem => hw (hpts _ (Nat.le_add_left N n) _
      (fun hW => hx₀ (hWV hW)) (hu0 (n + N) ▸ hmem)))
  obtain ⟨hW, hw'⟩ := hn (mem_range_self ζ)
  refine hw' (hpts _ (Nat.le_add_left N n) _ hW ?_)
  rwa [(Φ (τ (n + N))).apply_symm_apply]

end FurtherTheory.FloerNaturality
