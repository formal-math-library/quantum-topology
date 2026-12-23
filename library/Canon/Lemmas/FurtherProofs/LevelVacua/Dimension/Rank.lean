/-
The rank of the first cohomology of a glued surface and of a surface of given genus.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutRank
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.OfGlueing
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Surface.FirstHomology

/-!
# The first Betti number of a glued surface

A glueing of a connected surface at two points raises the first Betti number by two: the pinched
surface maps onto the cohomology of the given surface, its image in the cohomology of the glued
surface is the kernel of a functional, and the classes which die on the given surface are
orthogonal to this image, so they have rank at most one.  A closed surface of genus `g` has first
Betti number `2 g`.

## Main results

* `LevelVacua.finrank_cohomology_of_glueing`: the glued surface.
* `LevelVacua.finrank_cohomology_of_isOfType`: the surface of genus `g`.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface Set Module
open FarTopology.ConformalBlocks
open scoped Manifold ContDiff

noncomputable section

namespace LevelVacua

/-- Let `n : B → V` be onto and `k : B → V'` have for image the kernel of a functional, with kernel
killed by `n`, and compatible with bilinear forms, that of `V'` nondegenerate.  Then the rank of
`V'` is at most two more than that of `V`. -/
theorem finrank_le_finrank_add_two {R B V V' : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] [Module.Finite R V'] {n : B →ₗ[R] V} {k : B →ₗ[R] V'}
    [Module.IsTorsionFree R V'] {β : LinearMap.BilinForm R V} {β' : LinearMap.BilinForm R V'}
    (hn : Function.Surjective n) (hker : ∀ b, k b = 0 → n b = 0) {ψ : V' →ₗ[R] R}
    (hψ : ∀ x, ψ x = 0 ↔ x ∈ LinearMap.range k) (hβ : ∀ a b, β' (k a) (k b) = β (n a) (n b))
    (hnd : ∀ a, (∀ b, β' a b = 0) → a = 0) : finrank R V' ≤ finrank R V + 2 := by
  have hle : LinearMap.ker k ≤ LinearMap.ker n := hker
  let T : LinearMap.range k →ₗ[R] V := n.quotKerEquivOfSurjective hn ∘ₗ
    Submodule.factor hle ∘ₗ k.quotKerEquivRange.symm.toLinearMap
  have hTk : ∀ b, T ⟨k b, b, rfl⟩ = n b := fun b => by
    have he : k.quotKerEquivRange.symm ⟨k b, b, rfl⟩ = Submodule.Quotient.mk b :=
      k.quotKerEquivRange.symm_apply_eq.2 (Subtype.ext rfl)
    show n.quotKerEquivOfSurjective hn (Submodule.factor hle (k.quotKerEquivRange.symm _)) = n b
    rw [he]
    rfl
  have hT : Function.Surjective T := fun v => by
    obtain ⟨b, rfl⟩ := hn v
    exact ⟨_, hTk b⟩
  have hzero : ∀ u ∈ LinearMap.ker T, ∀ y, ψ y = 0 → β' u.1 y = 0 := by
    rintro ⟨_, b, rfl⟩ hu y hy
    obtain ⟨b', rfl⟩ := (hψ y).1 hy
    rw [hβ, ← hTk b, LinearMap.mem_ker.1 hu, map_zero, LinearMap.zero_apply]
  have hone : finrank R (LinearMap.ker T) ≤ 1 := by
    obtain ⟨x, hx⟩ : ∃ x, ∀ y, ψ x = 0 → ψ y = 0 := by
      by_cases h : ∀ y, ψ y = 0
      · exact ⟨0, fun y _ => h y⟩
      · obtain ⟨x, hx⟩ := not_forall.1 h
        exact ⟨x, fun y h0 => absurd h0 hx⟩
    have hinj : Function.Injective ((β'.flip x).comp
        ((LinearMap.range k).subtype.comp (LinearMap.ker T).subtype)) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu =>
        Subtype.ext (Subtype.ext (hnd _ fun y => ?_))
      by_cases h0 : ψ x = 0
      · exact hzero _ u.2 y (hx y h0)
      · have h := hzero _ u.2 (ψ x • y - ψ y • x) (by
          rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
        rw [map_sub, map_smul, map_smul, show β' u.1.1 x = 0 from hu, smul_zero, sub_zero,
          smul_eq_zero] at h
        exact h.resolve_left h0
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_self R)
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker T)
  rw [(T.quotKerEquivOfSurjective hT).finrank_eq] at h1
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ψ)
  rw [ψ.quotKerEquivRange.finrank_eq, show LinearMap.ker ψ = LinearMap.range k from
    Submodule.ext hψ] at h2
  have h3 : finrank R (LinearMap.range ψ) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_self R)
  omega

/-- **A glueing of a connected surface at two points raises the first Betti number by two.** -/
theorem finrank_cohomology_of_glueing {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') [ConnectedSpace S.surface.carrier] :
    finrank ℤ (singularCohomologyB ℤ S'.surface.carrier ℤ 1) =
      finrank ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1) + 2 := by
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S'.surface.carrier
  have := isTorsionFree_singularCohomologyB_one S'.surface.carrier
  have hker : ∀ b, singularCohomologyB.map ℤ ℤ 1
      (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
        C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)) b = 0 →
      singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b = 0 :=
    fun _ hb => map_pinchMap_eq_zero_of_map_collapse_eq_zero G hb
  have hsurj := exists_map_pinchMap_eq G.isGlueingMap.1
  obtain ⟨b, hN, hQ⟩ := exists_class_crossing_seam G
  have h1 := finrank_range_lt_finrank_range hker hN hQ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
  have h2 := h1.trans_le (Submodule.finrank_le _)
  have h3 : finrank ℤ (singularCohomologyB ℤ S'.surface.carrier ℤ 1) ≤
      finrank ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1) + 2 := by
    obtain ⟨φ, i, ε, hc, hφ, hinj, -, -, -, hp, hq, -⟩ :=
      CurveGlueing.exists_isCutAlong_of_glueing G isOpen_univ (subset_univ _) isOpen_univ
        (mem_univ _) (mem_univ _) one_lt_two
    have hk : Continuous fun y => pinchMap (i true 0) (i false 0) (G.collapse y) := by
      rw [hp, hq]
      exact G.continuous_pinch
    obtain ⟨ψ, hψ⟩ := hc.exists_linearMap_eq_zero_iff one_lt_two hφ hinj hk
    have hsph : ContinuousOn φ (Metric.sphere 0 1) := fun x hx =>
      (hφ ⟨x, by
        rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
        norm_num⟩).contMDiffAt.continuousAt.continuousWithinAt
    exact finrank_le_finrank_add_two
      (CurveGlueing.exists_map_pinchMap_eq_of_ne S.surface hc.centre_ne)
      (fun _ => hc.map_pinchMap_eq_zero hsph hk) hψ
      (hc.apply_map_pinch hsph hk S.isCupPairing_cupForm S'.isCupPairing_cupForm)
      fun _ => CurveGlueing.eq_zero_of_forall_apply_eq_zero S'.isCupPairing_cupForm
  obtain ⟨i, hi⟩ := even_finrank_cohomology S
  obtain ⟨j, hj⟩ := even_finrank_cohomology S'
  omega

/-- **A closed surface of genus `g` has first Betti number `2 g`.** -/
theorem finrank_cohomology_of_isOfType {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) :
    finrank ℤ (singularCohomologyB ℤ X ℤ 1) = 2 * g := by
  have := hX.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨e⟩ := hX.nonempty_addEquiv_abelianization_of_closed x
  let q : Additive (FundamentalGroup X x) →+ (Fin (2 * g) → ℤ) :=
    e.toAddMonoidHom.comp (MonoidHom.toAdditive Abelianization.of)
  have hq : Function.Surjective q :=
    e.surjective.comp (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup X x)))
  let T : ((Fin (2 * g) → ℤ) →ₗ[ℤ] ℤ) →+ (Additive (FundamentalGroup X x) →+ ℤ) :=
    { toFun := fun f => f.toAddMonoidHom.comp q
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hT : Function.Bijective T := by
    refine ⟨fun f f' h => LinearMap.ext fun y => ?_, fun f => ?_⟩
    · obtain ⟨z, rfl⟩ := hq y
      exact DFunLike.congr_fun h z
    · refine ⟨((MonoidHom.toAdditiveLeft (Abelianization.lift
        (AddMonoidHom.toMultiplicativeRight f))).comp e.symm.toAddMonoidHom).toIntLinearMap,
        AddMonoidHom.ext fun z => ?_⟩
      simp [T, q]
  exact ((singularCohomologyOneEquivHom ℤ X ℤ x).trans
    ((AddEquiv.ofBijective T hT).symm.toIntLinearEquiv.trans
      ((Pi.basisFun ℤ (Fin (2 * g))).constr ℤ).symm)).finrank_eq.trans (by simp)

end LevelVacua
