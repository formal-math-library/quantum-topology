/-
Sets which are covered by a simply connected space with two commuting translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Trivialisation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Torus covers

A simply connected space covers an invariant set of a twisted manifold, so that the points with one
image are the translates by two commuting homeomorphisms, which lie over elements of the group with
anticommuting quaternions.  Examples are the products of a torus and a simply connected space on
which the two circles lead to anticommuting quaternions.

## Main definitions

* `FurtherProofs.PropertyP.IsTorusCover F O T g`: the map `F` covers the set `O`, with the
  translations `T` over the elements `g` of the group.
* `FurtherProofs.PropertyP.HasTorusCover q O`: the set `O` has such a covering.

## Main result

* `FurtherProofs.PropertyP.transport_map_eq`: transports of twisted connections are twisted.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]} {O V : Set M}
  {h : M → unitary ℍ[ℝ]}

namespace IsPureGauge

/-- The product of a constant and a pure gauge. -/
theorem const_mul (hh : IsPureGauge I e A V h) (hV : IsOpen V) (c : unitary ℍ[ℝ]) :
    IsPureGauge I e A V fun x => c * h x := by
  refine ⟨?_, fun i x hx => ?_⟩
  · exact (ContinuousLinearMap.mul ℝ ℍ[ℝ] c).contDiff.contMDiff.comp_contMDiffOn hh.contMDiffOn
  · have h1 := frameDeriv_clm_apply e i (ContinuousLinearMap.mul ℝ ℍ[ℝ] c)
      (hh.mdifferentiableAt hV hx)
    rw [hh.frameDeriv_eq i x hx] at h1
    exact h1.trans (mul_assoc _ _ _).symm

end IsPureGauge

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {F : X → M} {T : Fin 2 → X ≃ₜ X} {g : Fin 2 → G}

/-- The map `F` covers the set `O`, and the points with one image are the translates by the
commuting homeomorphisms `T k`, which lie over the elements `g k` of the group. -/
structure IsTorusCover (F : X → M) (O : Set M) (T : Fin 2 → X ≃ₜ X) (g : Fin 2 → G) : Prop where
  isLocalHomeomorph : IsLocalHomeomorph F
  range_eq : range F = O
  commute : Commute (T 0) (T 1)
  map_apply (k : Fin 2) (x : X) : F (T k x) = g k • F x
  exists_eq (x y : X) : F x = F y → ∃ σ ∈ Subgroup.closure (range T), σ x = y

/-- The set `O` is covered by a simply connected space with two translations, over elements which
generate the group and have anticommuting quaternions. -/
def HasTorusCover (q : G → ℍ[ℝ]) (O : Set M) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : SimplyConnectedSpace Y) (F : Y → M)
    (T : Fin 2 → Y ≃ₜ Y) (g : Fin 2 → G), IsTorusCover F O T g ∧
      Subgroup.closure (range g) = ⊤ ∧ q (g 0) * q (g 1) = -(q (g 1) * q (g 0))

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]
  {he : IsLocalFrameOn I E ∞ e univ}

/-- **The transport of a twisted connection is twisted** over every element of the group. -/
theorem transport_map_eq (hF : Continuous F) (ht : IsTwist e q) (hA : IsConnection I q A)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (F x), ∀ i j, curvature he A i j y = 0)
    {τ : PathTransport X (unitary ℍ[ℝ])}
    (hτ : ∀ V h, IsOpen V → IsPureGauge I e A V h → τ.IsPotentialOn (F ⁻¹' V) (h ∘ F))
    {f : X → X} (hf : Continuous f) {k : G} (hfk : ∀ x, F (f x) = k • F x) {Q : unitary ℍ[ℝ]}
    (hQ : (Q : ℍ[ℝ]) = q k) {x y : X} (γ : Path x y) :
    τ.toFun (γ.map hf) = Q * τ.toFun γ * Q⁻¹ := by
  let σ : PathTransport X (unitary ℍ[ℝ]) :=
    { toFun := fun γ => Q⁻¹ * τ.toFun (γ.map hf) * Q
      map_trans := fun γ γ' => by
        rw [Path.map_trans, τ.map_trans]
        group
      map_homotopic := fun hγ => by rw [τ.map_homotopic (hγ.map ⟨_, hf⟩)] }
  have h1 : σ.toFun γ = τ.toFun γ := σ.eq_of_forall_nhds τ (fun z => by
    obtain ⟨V, h, -, hV, hxV, -, hh⟩ := exists_isPureGauge (fun i => (hA i).1)
      (fun i => (hA i).2.1) (hflat (f z)) fun y hy => hy
    have hk := (ht.contMDiff_smul k).continuous
    refine ⟨F ⁻¹' ((k • ·) ⁻¹' V), (hV.preimage (hk.comp hF)).mem_nhds
      (show k • F z ∈ V from hfk z ▸ hxV), fun a b δ hδ => ?_⟩
    have h2 := hτ _ _ (hV.preimage hk) (hh.comp_smul ht hA hV k hQ) δ hδ
    have h3 := hτ V h hV hh (δ.map hf) fun t => by
      show F (f (δ t)) ∈ V
      rw [hfk]
      exact hδ t
    show Q⁻¹ * τ.toFun (δ.map hf) * Q = τ.toFun δ
    rw [h2, h3]
    simp only [Function.comp_apply, hfk]
    group) γ
  rw [← h1]
  show _ = Q * (Q⁻¹ * τ.toFun (γ.map hf) * Q) * Q⁻¹
  group

end FurtherProofs.PropertyP
