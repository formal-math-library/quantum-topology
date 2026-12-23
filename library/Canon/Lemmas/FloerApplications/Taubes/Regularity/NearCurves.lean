/-
A topology with a countable basis on the set of holomorphic curves in a symplectisation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.CurveGerms
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SurfaceTypes
import Canon.Lemmas.Manifold.CountableTypes

/-!
# Near holomorphic curves

The holomorphic curves in the symplectisation of a closed nondegenerate contact manifold, for all
compatible structures together, have a topology with a countable basis in which the curves near a
given one are near it, after a reparametrisation, with exponential weights in the height.

## Main definitions

* `FarFloer.Taubes.HasCurveType ι v l`: the types of the singularities of the map `v`.

## Main results

* `FarFloer.Taubes.exists_nearTopology`: the topology.
-/

universe u

open EmbeddedContact Filter Function HeegaardFloer Manifold3 Set
open StackVerlinde.Bridge (complexOrientation)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- A set that is covered by countably many subsets with topologies with countable bases has such a
topology, in which each point has the neighbourhoods of one of the subsets. -/
theorem exists_topology_of_countable {X I : Type*} [Countable I] {P : I → X → Prop}
    (hP : ∀ v, ∃ i, P i v) (T : ∀ i, TopologicalSpace {v // P i v})
    (hT : ∀ i, SecondCountableTopology {v // P i v}) :
    ∃ t : TopologicalSpace X, @SecondCountableTopology _ t ∧ ∀ v, ∃ (i : I) (h : P i v),
      ∀ N : Set X, (Subtype.val ⁻¹' N : Set {v // P i v}) ∈ 𝓝 ⟨v, h⟩ → N ∈ @nhds _ t v := by
  choose c hc using hP
  let f (v : X) : Σ i, {v // P i v} := ⟨c v, v, hc v⟩
  refine ⟨.induced f inferInstance, TopologicalSpace.secondCountableTopology_induced _ _ _,
    fun v => ⟨c v, hc v, fun N hN => (mem_nhds_induced f v N).2
      ⟨Sigma.mk (c v) '' (Subtype.val ⁻¹' N), ?_, ?_⟩⟩⟩
  · rw [Sigma.nhds_mk]
    exact image_mem_map hN
  · rintro v' ⟨y, hy, h⟩
    have h1 : y.1 = v' := congrArg (fun q : Σ i, {v // P i v} => q.2.1) h
    exact h1 ▸ hy

/-- The germ of a map after a map that is complex linear in charts. -/
theorem germAt_comp_eventuallyEq {S S' E : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] {φ : S → S'} {p : S} {p' : S'} {a : ℂ}
    (hφ : ContinuousAt φ p) (hp : φ p = p')
    (h : ∀ᶠ z in 𝓝 p, chartAt ℂ p' (φ z) - chartAt ℂ p' p' = a * (chartAt ℂ p z - chartAt ℂ p p))
    (U : S' → E) : germAt (U ∘ φ) p =ᶠ[𝓝 0] fun ζ => germAt U p' (a * ζ) := by
  have h1 : Tendsto (fun ζ : ℂ => chartAt ℂ p p + ζ) (𝓝 0) (𝓝 (chartAt ℂ p p)) :=
    Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
  have h2 : Tendsto (chartAt ℂ p).symm (𝓝 (chartAt ℂ p p)) (𝓝 p) := by
    have h3 := (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
    rwa [ContinuousAt, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h3
  filter_upwards [(h2.comp h1).eventually (h.and (hφ.eventually_mem
    ((chartAt ℂ p').open_source.mem_nhds (hp ▸ mem_chart_source ℂ p')))),
    h1.eventually_mem ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))]
    with ζ ⟨h3, h4⟩ h5
  rw [comp_apply, (chartAt ℂ p).right_inv h5, add_sub_cancel_left, sub_eq_iff_eq_add'] at h3
  rw [germAt, germAt, ← h3]
  exact congrArg U ((chartAt ℂ p').left_inv h4).symm

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : M → F} {v v' : Parametrisation M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Curves that are near on another surface are near. -/
theorem exists_isNear {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ v.Domain) (φ' : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ v'.Domain)
    (hφ : ∀ x, φ x ∈ v.interior → φ' x ∈ v'.interior) (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι)
    (hv : ∀ z ∈ v.interior, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map z)
    (hv' : ∀ z ∈ v'.interior, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v'.map z) {δ ε : ℝ}
    (h : ∀ x, φ x ∈ v.interior → ‖immersedMap ι v' (φ' x) - immersedMap ι v (φ x)‖ ≤
        ε * Real.exp (-δ * |(immersedMap ι v (φ x)).1|) ∧ ∀ a : ℂ,
      ‖(show ℂ →L[ℝ] ℝ × F from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F)
        (fun x => immersedMap ι v' (φ' x) - immersedMap ι v (φ x)) x) a‖ ≤
          ε * Real.exp (-δ * |(immersedMap ι v (φ x)).1|) * ‖(show ℂ →L[ℝ] ℝ × F from
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) (fun x => immersedMap ι v (φ x)) x) a‖) :
    ∃ w φ, IsNear ι v w (ε • heightWeight v δ) ∧ IsCarried { v with map := w } v' φ := by
  have hm {z : v.Domain} (hz : z ∈ v.interior) : φ' (φ.symm z) ∈ v'.interior :=
    hφ _ ((φ.apply_symm_apply z).symm ▸ hz)
  refine ⟨fun z => v'.map (φ' (φ.symm z)), fun z => φ' (φ.symm z), ⟨fun z hz => ?_, fun z hz => ?_,
    fun z a hz => ?_⟩, ⟨fun z => hm, fun z _ => ?_, fun z _ => rfl⟩⟩
  · exact ((hv' _ (hm hz)).comp z
      (φ'.contMDiff.comp φ.symm.contMDiff).contMDiffAt).contMDiffWithinAt
  · have h1 := (h (φ.symm z) (by rwa [φ.apply_symm_apply])).1
    rwa [φ.apply_symm_apply] at h1
  · let U (x : S) : ℝ × F := immersedMap ι v (φ x)
    let U' (x : S) : ℝ × F := immersedMap ι v' (φ' x)
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z _ :=
      (φ.symm.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) U (φ.symm z) :=
      (((contMDiffAt_immersedMap hι (hv _ (by rwa [φ.apply_symm_apply]))).comp _
        φ.contMDiff.contMDiffAt).mdifferentiableAt (by simp))
    have hU' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) U' (φ.symm z) :=
      (((contMDiffAt_immersedMap hι (hv' _ (hm hz))).comp _
        φ'.contMDiff.contMDiffAt).mdifferentiableAt (by simp))
    have h2 := ((hU'.sub hU).hasMFDerivAt.comp z h1).congr_of_eventuallyEq
      (f₁ := fun z => ((v'.map (φ' (φ.symm z))).1 - (v.map z).1,
        ι (v'.map (φ' (φ.symm z))).2 - ι (v.map z).2)) (.of_forall fun z => by
        simp [U, U', immersedMap])
    have h3 := (hU.hasMFDerivAt.comp z h1).congr_of_eventuallyEq
      (f₁ := fun z => ((v.map z).1, ι (v.map z).2)) (.of_forall fun z => by
        simp [U, immersedMap])
    rw [h2.mfderiv, h3.mfderiv]
    have h4 := (h (φ.symm z) (by rwa [φ.apply_symm_apply])).2 (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z a)
    rw [φ.apply_symm_apply] at h4
    exact h4
  · exact (φ'.contMDiff.comp φ.symm.contMDiff).contMDiffAt

/-- The map `v` is an immersion off finitely many points, where it has singularities of the types
`l`; the last component says which of the points are punctures. -/
def HasCurveType (ι : M → F) (v : Parametrisation M) {n : ℕ}
    (l : Fin n → ((ℂ → ℝ × F) × ℤ × ℝ) × Prop) : Prop :=
  ∃ (q : Fin n → v.Domain) (a : Fin n → ℂ), Injective q ∧
    (∀ z ∉ range q, z ∈ immersedPart v) ∧ ∀ j, a j ≠ 0 ∧ (q j ∈ v.punctures ↔ (l j).2) ∧
      HasGermType (l j).1.1 (l j).1.2.1 (l j).1.2.2 fun ζ =>
        germAt (immersedMap ι v) (q j) (a j * ζ)

/-- **The curves of a type** on diffeomorphic surfaces have a topology with a countable basis in
which near curves are near with exponential weights. -/
theorem exists_topology_of_hasCurveType [FiniteDimensional ℝ F]
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι) (hι' : ∀ x, Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x))
    {n : ℕ} {l : Fin n → ((ℂ → ℝ × F) × ℤ × ℝ) × Prop}
    (hl : ∀ j, ContDiffOn ℝ ∞ (l j).1.1 {0}ᶜ) {X : Type*} {V : X → Parametrisation M}
    (hV : ∀ x, ∃ J, IsCompatibleStructure α J ∧ (V x).IsCurve α J)
    (hT : ∀ x, HasCurveType ι (V x) l) [∀ x, RiemannSurface (V x).Domain]
    (hS : ∀ x x', ∃ φ : (V x).Domain ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (V x').Domain,
      (complexOrientation (V x).Domain).Preserves (complexOrientation (V x').Domain) φ) :
    ∃ t : TopologicalSpace X, @SecondCountableTopology _ t ∧ ∀ x, ∀ᶠ δ₀ in 𝓝[>] (0 : ℝ),
      ∀ δ > (0 : ℝ), {x' | ∃ w φ, IsNear ι (V x) w (δ • heightWeight (V x) δ₀) ∧
        IsCarried { V x with map := w } (V x') φ} ∈ @nhds _ t x := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · let _ : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    exact ⟨⊥, inferInstance, fun x => h.elim x⟩
  choose J hJ hc using hV
  have h1 (x) := (hc x).1
  have h2 (x) := (hc x).2.1
  have h3 (x) := (hc x).2.2.1
  have h4 (x) := (hc x).2.2.2.1
  have hM (x) : IsManifold 𝓘(ℝ, ℂ) ∞ (V x).Domain :=
    HeegaardFloer.SmoothEmbedding.isManifold_real (V x).Domain
  have hs (x) {z : (V x).Domain} (hz : z ∈ (V x).interior) :
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (V x).map z :=
    (hc x).2.2.2.2.1.contMDiffAt ((hc x).isOpen_interior.mem_nhds hz)
  choose q a hq hqi hqa using hT
  have hφ (x) : ∃ φ : (V x₀).Domain ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (V x).Domain, ∀ j,
      φ (q x₀ j) = q x j ∧ ∀ᶠ z in 𝓝 (q x₀ j), chartAt ℂ (q x j) (φ z) -
        chartAt ℂ (q x j) (q x j) =
          a x j * (chartAt ℂ (q x₀ j) z - chartAt ℂ (q x₀ j) (q x₀ j)) := by
    classical
    obtain ⟨z₁⟩ := (h3 x).toNonempty
    obtain ⟨φ, hφ⟩ := exists_diffeomorph_germs (hS x₀ x).choose_spec
      (P := Finset.univ.image (q x₀)) (b := extend (q x₀) (q x) fun _ => z₁)
      (a := extend (q x₀) (a x) 1) (fun z hz z' hz' h => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hz'
        rw [(hq x₀).extend_apply, (hq x₀).extend_apply] at h
        rw [hq x h]) fun z hz => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        rw [(hq x₀).extend_apply]
        exact (hqa x j).1
    refine ⟨φ, fun j => ?_⟩
    have h5 := hφ (q x₀ j) (by simp)
    rwa [(hq x₀).extend_apply, (hq x₀).extend_apply] at h5
  choose φ hφ using hφ
  have hi (x) {z : (V x₀).Domain} (hz : z ∉ range (q x₀)) : φ x z ∈ immersedPart (V x) := by
    refine hqi x _ ?_
    rintro ⟨j, hj⟩
    exact hz ⟨j, (φ x).injective ((hφ x j).1.trans hj)⟩
  have hp (x x') {z : (V x₀).Domain} (hz : φ x z ∈ (V x).interior) :
      φ x' z ∈ (V x').interior := by
    by_cases h5 : z ∈ range (q x₀)
    · obtain ⟨j, rfl⟩ := h5
      rw [(hφ x' j).1]
      rw [(hφ x j).1] at hz
      exact fun h6 => hz ((hqa x j).2.1.2 ((hqa x' j).2.1.1 h6))
    · exact (hi x' h5).1
  have hU (x) {z : (V x₀).Domain} (hz : φ x z ∈ (V x).interior) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) ∞ (fun z => immersedMap ι (V x) (φ x z)) z :=
    (contMDiffAt_immersedMap hι (hs x hz)).comp z (φ x).contMDiff.contMDiffAt
  have hUi (x) {z : (V x₀).Domain} (hz : z ∉ range (q x₀)) : Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) (fun z => immersedMap ι (V x) (φ x z)) z) := by
    have h5 := hi x hz
    have h6 := (contMDiffAt_immersedMap hι (hs x h5.1)).mdifferentiableAt (by simp)
    have h7 := mfderiv_comp z h6 ((φ x).contMDiff.mdifferentiableAt (by simp))
    exact h7 ▸ (injective_mfderiv_immersedMap hι hι' (hs x h5.1) h5.2).comp
      ((φ x).mfderivToContinuousLinearEquiv (by simp) z).injective
  obtain ⟨t, ht, h⟩ := exists_mapTopology (U := fun x z => immersedMap ι (V x) (φ x z))
    (finite_range (q x₀)) (fun x z hz => ⟨(hU x (hi x hz).1).of_le (by simp), hUi x hz⟩) (by
      rintro _ ⟨j, rfl⟩
      exact ⟨_, _, _, (hl j).of_le (by simp), fun x => (hqa x j).2.2.congr
        (germAt_comp_eventuallyEq (φ x).continuous.continuousAt (hφ x j).1 (hφ x j).2
          (immersedMap ι (V x)))⟩)
  refine ⟨t, ht, fun x => (h x).mono fun δ₀ hδ δ hδ0 => mem_of_superset (hδ δ hδ0) fun x' hx' =>
    exists_isNear (φ x) (φ x') (fun z => hp x x') hι (fun z => hs x) (fun z => hs x') fun z hz =>
      hx' z ((hU x hz).of_le (by simp)) ((hU x' (hp x x' hz)).of_le (by simp))⟩

/-- **Near holomorphic curves.**  The curves for all compatible structures have a topology with a
countable basis in which the curves near a given one are near it, after a reparametrisation, with
exponential weights. -/
theorem exists_nearTopology [CompactSpace M] [T2Space M] [FiniteDimensional ℝ F]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι)
    (hι' : ∀ x, Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)) :
    ∃ t : TopologicalSpace {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧
        v.IsCurve α J}, @SecondCountableTopology _ t ∧
      ∀ v, ∃ δ₁ > 0, ∀ δ₀ ∈ Ioc 0 δ₁, ∀ δ > (0 : ℝ), {v' | ∃ w φ,
        IsNear ι v.1 w (δ • heightWeight v.1 δ₀) ∧
          IsCarried { v.1 with map := w } v'.1 φ} ∈ @nhds _ t v := by
  obtain ⟨L, hL, hLs, h⟩ := exists_germTypes hι hι' hα hn
  have := hL.to_subtype
  let X := {v : Parametrisation M // ∃ J, IsCompatibleStructure α J ∧ v.IsCurve α J}
  have hX (v : X) := v.2.choose_spec.2
  have h1 (v : X) := (hX v).1
  have h2 (v : X) := (hX v).2.1
  have h3 (v : X) := (hX v).2.2.1
  have h4 (v : X) := (hX v).2.2.2.1
  have hR (v : X) : RiemannSurface v.1.Domain := {}
  obtain ⟨c, hc⟩ := Manifold.exists_nat_forall_preserves fun v : X => complexOrientation v.1.Domain
  let P (i : ℕ × Σ n, Fin n → L × Prop) (v : X) : Prop :=
    c v = i.1 ∧ HasCurveType ι v.1 fun j => ((i.2.2 j).1.1, (i.2.2 j).2)
  have hP (v) : ∃ i, P i v := by
    obtain ⟨k, hk⟩ : ∃ k, c v = k := ⟨_, rfl⟩
    obtain ⟨v, J, hJ, hv⟩ := v
    have hf : (immersedPart v)ᶜ.Finite := by
      refine (v.punctures.finite_toSet.union
        (finite_diff_immersedPart (J := ⟨J, hJ⟩) hα hn hv)).subset fun z hz => ?_
      by_cases hzi : z ∈ v.interior
      · exact .inr ⟨hzi, hz⟩
      · exact .inl (not_not.1 hzi)
    have := hf.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((immersedPart v)ᶜ : Set v.Domain)
    choose l hl a ha hla using h ⟨J, hJ⟩ v hv
    refine ⟨(k, ⟨n, fun j => (⟨l (e.symm j), hl _⟩, (e.symm j).1 ∈ v.punctures)⟩), hk,
      fun j => (e.symm j).1, fun j => a (e.symm j), Subtype.val_injective.comp e.symm.injective,
      fun z hz => ?_, fun j => ⟨ha _, .rfl, hla _⟩⟩
    by_contra h0
    exact hz ⟨e ⟨z, h0⟩, by simp⟩
  choose T hT hTv using fun i => exists_topology_of_hasCurveType (α := α) hι hι'
    (fun j => hLs _ (i.2.2 j).1.2) (fun v : {v // P i v} => v.1.2) (fun v => v.2.2) fun v v' =>
      hc v.1 v'.1 (v.2.1.trans v'.2.1.symm)
  obtain ⟨t, ht, h1⟩ := exists_topology_of_countable hP T hT
  refine ⟨t, ht, fun v => ?_⟩
  obtain ⟨i, hi, hN⟩ := h1 v
  obtain ⟨δ₁, hδ₁, h2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hTv i ⟨v, hi⟩)
  exact ⟨δ₁, hδ₁, fun δ₀ hδ₀ δ hδ => hN _ (h2 hδ₀ δ hδ)⟩

end FarFloer.Taubes
