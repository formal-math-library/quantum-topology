/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.FlatDifferential
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.FlatHolonomy.ModuliHomeomorph
import Canon.Lemmas.Gauge.FormInChart
import Canon.Lemmas.Gauge.HyperplaneFlat
import Canon.Lemmas.Gauge.MaurerCartanFlat
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph

/-!
# Flat connections on the product bundle

Homomorphisms near the holonomy of a flat connection belong to flat connections on the same bundle.
So all flat connections live on one bundle if the homomorphisms of the fundamental group form a
connected space.  Over a surface with boundary and for a connected group this is the product bundle.

## Main results

* `FlatConnection.FlatBundle.exists_isGaugeEquivalent`: the general criterion.
* `Surface.IsPresentedBySurfaceRelation.preconnectedSpace_hom`: the homomorphisms of the group of a
  surface with boundary to a connected group form a connected space.
* `FlatConnection.GaugeModuli.exists_trivial`: over a surface with boundary every flat connection of
  a connected group is gauge equivalent to one on the product bundle.
* `FlatConnection.FlatBundle.exists_trivial_hasHolonomy`: the product bundle has flat connections
  with all holonomies.
-/

open MulOpposite PrincipalBundle Set
open scoped Manifold ContDiff commutatorElement

universe w

namespace FlatConnection

section

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- A flat connection is carried to every isomorphic bundle. -/
theorem FlatBundle.exists_pullback (X : FlatBundle.{w} IM I G M) (P : PrincipalBundle.{w} G M)
    [ChartedSpace (ModelProd HM H) P.E] [IsManifold (IM.prod I) ∞ P.E]
    (hP : P.IsSmooth IM I (IM.prod I)) (Φ : P.E ≃ₘ⟮IM.prod I, IM.prod I⟯ X.bundle.E)
    (hp : ∀ p, X.bundle.proj (Φ p) = P.proj p) (hs : ∀ (a : G) p, Φ (op a • p) = op a • Φ p) :
    ∃ Θ : P.flatConnections I (IM.prod I) hP,
      FlatBundle.IsGaugeEquivalent ⟨P, hP, Θ.1, Θ.2⟩ X := by
  refine ⟨⟨fun p => X.form (Φ p) ∘L mfderiv (IM.prod I) (IM.prod I) Φ p,
    isConnection_comp_mfderiv hP Φ.contMDiff hs X.isFlat.1, fun p v w => ?_⟩, Φ, hp, hs,
    fun p v => rfl⟩
  rw [LieGroup.curvatureForm_comp_mfderiv Φ.contMDiff
    (differentiableWithinAt_formInChart_of_mem_connections X.isFlat.1)]
  exact X.isFlat.2 _ _ _

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- If the homomorphisms of the fundamental group form a connected space, then every flat connection
is gauge equivalent to one on any given bundle that has a flat connection. -/
theorem FlatBundle.exists_isGaugeEquivalent {x : M}
    (h : @PreconnectedSpace (FundamentalGroup.Concat M x →* G) (Goldman.homTopology _ G))
    (X Y : FlatBundle.{w} (𝓡∂ n) I G M) :
    ∃ Θ : Y.bundle.flatConnections I ((𝓡∂ n).prod I) Y.isSmooth,
      X.IsGaugeEquivalent ⟨Y.bundle, Y.isSmooth, Θ.1, Θ.2⟩ := by
  let _ := Goldman.homTopology (FundamentalGroup.Concat M x) G
  let T : Set (FundamentalGroup.Concat M x →* G) :=
    {φ | ∃ Θ : Y.bundle.flatConnections I ((𝓡∂ n).prod I) Y.isSmooth,
      FlatBundle.HasHolonomy ⟨Y.bundle, Y.isSmooth, Θ.1, Θ.2⟩ x φ}
  have hT : IsClopen T := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun φ₀ h₀ => ?_),
      isOpen_iff_mem_nhds.2 ?_⟩
    · obtain ⟨Z, hZ⟩ := FlatBundle.exists_of_hom (n := n) (I := I) φ₀
      filter_upwards [hZ.eventually_exists (W := univ) (@isOpen_univ _ (_)) (mem_univ _)]
        with φ ⟨Θ, _, hΘ⟩ ⟨Θ', hΘ'⟩
      obtain ⟨Φ, hp, hs, -⟩ := FlatBundle.isGaugeEquivalent_of_hasHolonomy hΘ' hΘ
      obtain ⟨Θ'', h''⟩ := Z.exists_pullback Y.bundle Y.isSmooth Φ hp hs
      exact h₀ ⟨Θ'', h''.hasHolonomy_iff.2 hZ⟩
    · rintro φ₀ ⟨Θ, hΘ⟩
      filter_upwards [hΘ.eventually_exists (W := univ) (@isOpen_univ _ (_)) (mem_univ _)]
        with φ ⟨Θ', _, hΘ'⟩
      exact ⟨Θ', hΘ'⟩
  obtain ⟨φ, hφ⟩ := X.exists_hasHolonomy x
  obtain ⟨ψ, hψ⟩ := Y.exists_hasHolonomy x
  obtain ⟨Θ, hΘ⟩ : φ ∈ T := (hT.eq_univ ⟨ψ, ⟨Y.form, Y.isFlat⟩, hψ⟩).ge (mem_univ φ)
  exact ⟨Θ, FlatBundle.isGaugeEquivalent_of_hasHolonomy hφ hΘ⟩

end FlatConnection

namespace Surface

variable {π G : Type*} [Group π] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The values of a homomorphism on the generators satisfy the surface relation. -/
theorem IsPresentedBySurfaceRelation.prod_eq_one {g r : ℕ} {a b : Fin g → π} {ℓ : Fin r → π}
    (h : IsPresentedBySurfaceRelation a b ℓ) (φ : π →* G) :
    (List.ofFn fun i => ⁅φ (a i), φ (b i)⁆).prod * (List.ofFn fun j => φ (ℓ j)).prod = 1 := by
  have e := MonoidHom.mem_ker.1 (h.2.ge (Subgroup.subset_normalClosure rfl))
  simpa [map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement] using congrArg φ e

/-- The homomorphisms of the group of a surface with boundary to a connected group form a connected
space. -/
theorem IsPresentedBySurfaceRelation.preconnectedSpace_hom [PreconnectedSpace G] {g r : ℕ}
    {a b : Fin g → π} {ℓ : Fin (r + 1) → π} (h : IsPresentedBySurfaceRelation a b ℓ) :
    @PreconnectedSpace (π →* G) (Goldman.homTopology π G) := by
  let _ := Goldman.homTopology π G
  let L := FreeGroup.lift (Sum.elim (Sum.elim a b) ℓ)
  -- the values on the generators apart from the first boundary circle are free
  let c : (Fin g → G) × (Fin g → G) × (Fin r → G) → G := fun p =>
    (List.ofFn fun i => ⁅p.1 i, p.2.1 i⁆).prod⁻¹ * (List.ofFn p.2.2).prod⁻¹
  have hc : Continuous c := by
    simp only [c, List.ofFn_eq_map, commutatorElement_def]
    refine (continuous_list_prod _ fun i _ => ?_).inv.mul (continuous_list_prod _ fun j _ => ?_).inv
    · fun_prop
    · fun_prop
  let t : (Fin g → G) × (Fin g → G) × (Fin r → G) → (Fin g ⊕ Fin g) ⊕ Fin (r + 1) → G := fun p =>
    Sum.elim (Sum.elim p.1 p.2.1) (Fin.cons (c p) p.2.2)
  have ht : ∀ i, Continuous fun p => t p i := by
    rintro ((i | i) | j)
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd.fst
    · refine Fin.cases hc (fun j => ?_) j
      exact (continuous_apply j).comp continuous_snd.snd
  choose φ hφ using fun p => h.exists_hom (A := p.1) (B := p.2.1) (C := Fin.cons (c p) p.2.2)
    (by simp [c, List.ofFn_succ])
  have key : ∀ p w, φ p (L w) = FreeGroup.lift (t p) w := fun p =>
    DFunLike.congr_fun (FreeGroup.ext_hom (f := (φ p).comp L) (g := FreeGroup.lift (t p))
      fun i => by simp [L, hφ, t])
  have hφc : Continuous φ := by
    refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
    obtain ⟨w, rfl⟩ := h.1 γ
    show Continuous fun p => φ p (L w)
    simp only [key]
    induction w using FreeGroup.induction_on with
    | C1 => simpa using continuous_const
    | of i => simpa using ht i
    | inv_of i hi => exact hi.inv.congr fun z => by simp
    | mul x y hx hy => exact (hx.mul hy).congr fun z => by simp
  have hs : Function.Surjective φ := fun ψ => by
    refine ⟨(ψ ∘ a, ψ ∘ b, fun j => ψ (ℓ j.succ)), MonoidHom.ext fun γ => ?_⟩
    obtain ⟨w, rfl⟩ := h.1 γ
    refine (key _ w).trans (DFunLike.congr_fun (g := ψ.comp L) (FreeGroup.ext_hom _ _ ?_) w)
    have e := h.prod_eq_one ψ
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc] at e
    rintro ((i | i) | j)
    · simp [t, L]
    · simp [t, L]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [t, L, c] using inv_mul_eq_iff_eq_mul.2 (eq_inv_of_mul_eq_one_left e).symm
      · simp [t, L]
  exact ⟨hs.range_eq ▸ isPreconnected_range hφc⟩

end Surface

namespace FlatConnection

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- The product connection. -/
theorem nonempty_flatConnections_trivial {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) (M : Type)
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [ContinuousMul G] :
    Nonempty ((trivial M G).flatConnections I (IM.prod I) (isSmooth_trivial IM I M G)) :=
  ⟨trivializationForm I (IM.prod I) (Q := trivial M G) (Prod.snd : M × G → G),
    isConnection_trivializationForm _ contMDiff_snd fun _ _ => rfl,
    fun _ => LieGroup.curvatureForm_logDeriv (.of_forall contMDiff_snd)⟩

variable [I.Boundaryless] [T2Space G] [CompactSpace G] [ConnectedSpace G] [ContinuousMul G]

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {x : S} {g r : ℕ}
  {a b : Fin g → FundamentalGroup.Concat S x} {ℓ : Fin (r + 1) → FundamentalGroup.Concat S x}

/-- **The product bundle.**  Over a surface with boundary every flat connection of a connected group
is gauge equivalent to one on the product bundle. -/
theorem GaugeModuli.exists_trivial (h : Surface.IsPresentedBySurfaceRelation a b ℓ)
    (A : GaugeModuli.{0} (𝓡∂ 2) I G S) :
    ∃ Θ : (trivial S G).flatConnections I ((𝓡∂ 2).prod I) (isSmooth_trivial (𝓡∂ 2) I S G),
      Quot.mk _ ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ.1, Θ.2⟩ = A := by
  have := topologicalGroup_of_lieGroup I (n := ∞) (G := G)
  obtain ⟨X, rfl⟩ := Quot.exists_rep A
  obtain ⟨Θ₀⟩ := nonempty_flatConnections_trivial (I := I) (G := G) (𝓡∂ 2) S
  obtain ⟨Θ, hΘ⟩ := FlatBundle.exists_isGaugeEquivalent h.preconnectedSpace_hom X
    ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ₀.1, Θ₀.2⟩
  exact ⟨Θ, (Quot.sound hΘ).symm⟩

/-- Over a surface with boundary every homomorphism of the fundamental group to a connected group is
the holonomy of a flat connection on the product bundle. -/
theorem FlatBundle.exists_trivial_hasHolonomy (h : Surface.IsPresentedBySurfaceRelation a b ℓ)
    (φ : FundamentalGroup.Concat S x →* G) :
    ∃ Θ : (trivial S G).flatConnections I ((𝓡∂ 2).prod I) (isSmooth_trivial (𝓡∂ 2) I S G),
      FlatBundle.HasHolonomy ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ.1, Θ.2⟩ x φ := by
  let _ := Goldman.homConjTopology (FundamentalGroup.Concat S x) G
  obtain ⟨e, he⟩ := GaugeModuli.exists_homeomorph.{0} (n := 2) (I := I) (G := G) x
  obtain ⟨Θ, hΘ⟩ := GaugeModuli.exists_trivial h (e (CharacterVariety.HomConj.mk φ))
  obtain ⟨ψ, hψ⟩ := FlatBundle.exists_hasHolonomy
    ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ.1, Θ.2⟩ x
  exact ⟨Θ, hψ.iff_homConj_eq.2 (e.injective (((he _ ψ).1 ⟨_, rfl, hψ⟩).trans hΘ)).symm⟩

end FlatConnection
