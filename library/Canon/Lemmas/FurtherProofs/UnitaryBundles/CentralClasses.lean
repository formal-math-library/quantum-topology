/-
The manifold of classes of representations with central centraliser.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.Symplectic.InvariantForm
import Canon.Lemmas.Goldman.Symplectic.QuotientSection
import Canon.Lemmas.Goldman.Symplectic.QuotientTangentIdentification

/-!
# Classes of representations with central centraliser

A manifold of classes of the representations of a surface group with central centraliser is an open
part of the space of all classes.  It has smooth sections, its tangent vectors belong to curves of
representations, and curves along an orbit have no tangent vector.

## Main results

* `Goldman.IsSmoothQuotient.isOpenEmbedding_mk`: the manifold is open in the space of classes.
* `Goldman.IsSmoothQuotient.exists_isSmoothCurve`: tangent vectors belong to curves.
* `Goldman.IsSmoothQuotient.mfderiv_eq_zero`: curves along an orbit.
-/

open CharacterVariety (HomConj)
open Filter LieGroup.ChartCalculus Topology
open scoped ContDiff Manifold

noncomputable section

namespace Goldman.IsSmoothQuotient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {p : centralLocus π G → M}
  (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 n) (centralLocus π G) p) (e : π ≃* SurfaceGroup g)

include hp e

/-- Smooth sections through every representation. -/
theorem exists_section (φ : centralLocus π G) :
    ∃ (W : Set M) (κ : M → EuclideanSpace ℝ (Fin n))
      (s : EuclideanSpace ℝ (Fin n) → centralLocus π G),
      IsOpen W ∧ p φ ∈ W ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ κ W ∧
      (∀ γ, ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ fun z => (s z).1 γ) ∧ s (κ (p φ)) = φ ∧
      ∀ x ∈ W, p (s (κ x)) = x := by
  obtain ⟨B, hB, hsym, hpos⟩ := LieGroup.exists_invariant_posDef E G
  exact hp.exists_coordinate_section φ (hp.exists_localSection_of_fixed e B hB hsym
    (fun a ha => hpos a (ha a)) (invariants_chartAdRep_le_center 𝓘(ℝ, E))
    (fun φ hφ X => forall_chartAd_apply_eq_iff_of_mem_centralLocus hφ X) (p φ))

/-- **The manifold of classes is open in the space of all classes.** -/
theorem isOpenEmbedding_mk {c : M → HomConj π G} (hc : ∀ φ, c (p φ) = HomConj.mk φ.1) :
    letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    IsOpenEmbedding c := by
  let _ := homTopology π G
  let _ : TopologicalSpace (HomConj π G) := homConjTopology π G
  have h1 (φ ψ : π →* G) : HomConj.mk φ = HomConj.mk ψ ↔
      ∃ k : G, ψ = (MulAut.conj k).toMonoidHom.comp φ := Quotient.eq
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun y => ?_)
    (fun y y' h => ?_) fun O hO => ?_
  · obtain ⟨φ, rfl⟩ := hp.surjective y
    obtain ⟨W, κ, s, hW, hφ, hκ, hs, -, hps⟩ := hp.exists_section e φ
    have h2 : ContinuousOn (fun x => HomConj.mk (s (κ x)).1) W :=
      continuous_coinduced_rng.comp_continuousOn (continuous_induced_rng.2 (continuous_pi fun γ =>
        (hs γ).continuous) |>.comp_continuousOn hκ.continuousOn)
    exact (h2.congr fun x hx => (congrArg c (hps x hx)).symm.trans (hc _)).continuousAt
      (hW.mem_nhds hφ)
  · obtain ⟨φ, rfl⟩ := hp.surjective y
    obtain ⟨φ', rfl⟩ := hp.surjective y'
    obtain ⟨k, hk⟩ := (h1 _ _).1 ((hc φ).symm.trans (h.trans (hc φ')))
    exact (hp.eq_iff _ _).2 ⟨k, hk.symm⟩
  · refine isOpen_coinduced.2 ?_
    convert hp.isOpen.isOpenMap_subtype_val _ (hO.preimage hp.continuous_proj) using 1
    ext ψ
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨φ, rfl⟩ := hp.surjective y
      obtain ⟨k, rfl⟩ := (h1 _ _).1 ((hc φ).symm.trans h)
      exact ⟨⟨_, hp.conj_mem k _ φ.2⟩, Set.mem_preimage.2 <| by
        rwa [← (hp.eq_iff φ _).2 ⟨k, rfl⟩], rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨p φ, hφ, hc φ⟩

/-- A function of the classes is smooth if it is smooth on smooth families of representations. -/
theorem contMDiffAt_of_families {φ : centralLocus π G} {f : M → ℂ}
    (hf : ∀ (s : EuclideanSpace ℝ (Fin n) → centralLocus π G) (z : EuclideanSpace ℝ (Fin n)),
      (∀ γ, ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (fun z => (s z).1 γ) z) → s z = φ →
        ContDiffAt ℝ ∞ (fun z => f (p (s z))) z) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ f (p φ) := by
  obtain ⟨W, κ, s, hW, hφ, hκ, hs, h₀, hps⟩ := hp.exists_section e φ
  refine ((hf s _ (fun γ => hs γ _) h₀).contMDiffAt.comp (p φ)
    (hκ.contMDiffAt (hW.mem_nhds hφ))).congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hφ] with x hx using congrArg f (hps x hx).symm

/-- The derivative of a function of the classes along a curve of representations. -/
theorem mvfderiv_mfderiv {φ : centralLocus π G} {f : M → ℂ}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) f (p φ)) {a : ℝ → centralLocus π G}
    (ha : IsSmoothCurve 𝓘(ℝ, E) fun t => (a t).1) (h₀ : a 0 = φ) :
    mvfderiv (𝓡 n) f (p φ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (p ∘ a) 0 (1 : ℝ)) =
      deriv (fun t => f (p (a t))) 0 := by
  obtain ⟨B, hB, hsym, hpos⟩ := LieGroup.exists_invariant_posDef E G
  have h1 := hp.mdifferentiableAt_comp_of_fixed e B hB hsym (fun a ha => hpos a (ha a))
    (invariants_chartAdRep_le_center 𝓘(ℝ, E))
    (fun φ hφ X => forall_chartAd_apply_eq_iff_of_mem_centralLocus hφ X) ha.contMDiffAt
  subst h₀
  refine (DFunLike.congr_fun (mfderiv_comp (0 : ℝ) (g := f) (f := p ∘ a) hf h1)
    (1 : ℝ)).symm.trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- **Tangent vectors belong to curves of representations.** -/
theorem exists_isSmoothCurve (φ : centralLocus π G) (u : EuclideanSpace ℝ (Fin n)) :
    ∃ a : ℝ → centralLocus π G, IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) ∧ a 0 = φ ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (p ∘ a) 0 (1 : ℝ) = u := by
  obtain ⟨W, κ, s, hW, hφ, hκ, hs, h₀, hps⟩ := hp.exists_section e φ
  have hκ' := (hκ.contMDiffAt (hW.mem_nhds hφ)).mdifferentiableAt (by simp)
  have hps' := (hp.contMDiff_proj e hs).mdifferentiableAt (x := κ (p φ)) (by simp)
  let v : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) κ (p φ) u
  let l : ℝ → EuclideanSpace ℝ (Fin n) := fun t => κ (p φ) + t • v
  have hl₀ : l 0 = κ (p φ) := by simp [l]
  have hl : HasDerivAt l v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (κ (p φ))
    rwa [one_smul] at this
  refine ⟨fun t => s (l t), .of_contMDiff fun γ => (hs γ).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff, ?_, ?_⟩
  · simpa only [hl₀] using h₀
  · have h1 : (fun z => p (s z)) ∘ κ =ᶠ[𝓝 (p φ)] id := by
      filter_upwards [hW.mem_nhds hφ] with x hx using hps x hx
    have h2 := h1.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
    rw [mfderiv_comp _ hps' hκ', mfderiv_id] at h2
    rw [← hl₀] at hps'
    refine (DFunLike.congr_fun (hps'.hasMFDerivAt.comp (0 : ℝ)
      hl.hasFDerivAt.hasMFDerivAt).mfderiv (1 : ℝ)).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun h2 u)
    change @id (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (mfderiv (𝓡 n) (𝓡 n) (fun z => p (s z)) (l 0)) ((1 : ℝ) • v) =
      @id (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 n) (𝓡 n) (fun z => p (s z)) (κ (p φ))) v
    rw [one_smul, hl₀]

/-- **Curves along an orbit have no tangent vector.** -/
theorem mfderiv_eq_zero [Finite (Subgroup.center G)] {a : ℝ → centralLocus π G}
    (ha : IsSmoothCurve 𝓘(ℝ, E) fun t => (a t).1) {X : GroupLieAlgebra 𝓘(ℝ, E) G}
    (hX : ∀ γ, velocity 𝓘(ℝ, E) (fun t => (a t).1) γ =
      X - LieGroup.adRepresentation 𝓘(ℝ, E) G ((a 0).1 γ) X) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (p ∘ a) 0 (1 : ℝ) = 0 := by
  obtain ⟨B, hB, hsym, hpos⟩ := LieGroup.exists_invariant_posDef E G
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨Θ, hΘ⟩ := hp.exists_isTangentIdentification e B hB hsym (fun a ha => hpos a (ha a))
    centralLocus_subset_minimal
  obtain ⟨z, hz, hd⟩ := hΘ.exists_cocycle a ha.contMDiffAt
  have h1 : groupCohomology.H1π _ z = 0 := (groupCohomology.H1π_eq_zero_iff z).2
    ⟨-X, funext fun γ => .trans (b := LieGroup.adRepresentation 𝓘(ℝ, E) G ((a 0).1 γ) (-X) - -X)
      rfl <| by rw [map_neg, sub_neg_eq_add, neg_add_eq_sub, ← hX γ, ← hz γ]⟩
  refine (DFunLike.congr_fun hd.mfderiv (1 : ℝ)).trans ?_
  rw [h1, map_zero, ContinuousLinearMap.toSpanSingleton_zero]
  rfl

end Goldman.IsSmoothQuotient
