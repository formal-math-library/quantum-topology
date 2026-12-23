/-
Holonomy along a fibre of a hyperbolic mapping torus.
-/
import Canon.Hyperbolic.FibreHolonomy
import Canon.Lemmas.Covering.KernelCovering
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.Topology.OrientationPreserving

/-!
# Holonomy along a fibre

For a complete hyperbolic structure with orientation preserving group on a mapping torus and a
point over the fibre at height `0`, the holonomy along the fibre exists, is unique and is
injective; the conjugates of a holonomy representation are holonomy representations.

* `Hyperbolic.exists_isHolonomyAlong`, `Hyperbolic.IsHolonomyAlong.unique`,
  `Hyperbolic.IsHolonomyAlong.injective`, `Hyperbolic.IsFibreHolonomy.conj`.
-/

open Filter Topology
open scoped Manifold

noncomputable section

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] {φ : S ≃ₜ S}

/-- A structure with orientation preserving group has a holonomy along the fibre, at every point
over the base point. -/
theorem exists_isHolonomyAlong (K : CompleteStructure (MappingTorusB φ))
    (hK : K.Γ ≤ orientationPreserving) {x₀ : S} {q₀ : UpperHalfSpace}
    (hq : K.proj q₀ = MappingTorusB.mk φ (x₀, 0)) :
    ∃ r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsHolonomyAlong K q₀ r :=
  let ⟨r, hr⟩ := exists_fibreHom K hK hq
  ⟨r, hq, hr⟩

/-- The holonomy along the fibre is determined by the structure and the base point. -/
theorem IsHolonomyAlong.unique {K : CompleteStructure (MappingTorusB φ)} {x₀ : S}
    {q₀ : UpperHalfSpace}
    {r r' : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong K q₀ r) (h' : IsHolonomyAlong K q₀ r') : r = r' := by
  refine MonoidHom.ext fun g => ?_
  induction g using Quotient.inductionOn with
  | h γ =>
    obtain ⟨L, h0, hL⟩ := exists_fibre_lift K h.1 γ
    refine pslIsometry_injective_of_moebius ?_
    set a := pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    set b := pslIsometry (r' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    have e : a⁻¹ q₀ = b⁻¹ q₀ := ((h.2 γ).2 L h0 hL).symm.trans ((h'.2 γ).2 L h0 hL)
    have hfix : (b * a⁻¹) q₀ = q₀ := by
      rw [IsometryEquiv.mul_apply, e, IsometryEquiv.apply_inv_self]
    have hone := K.free _ (K.Γ.mul_mem (h'.2 γ).1 (K.Γ.inv_mem (h.2 γ).1)) q₀ hfix
    exact (mul_inv_eq_one.1 hone).symm

/-- The holonomy along the fibre is injective. -/
theorem IsHolonomyAlong.injective {K : CompleteStructure (MappingTorusB φ)} {x₀ : S}
    {q₀ : UpperHalfSpace}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong K q₀ r) : Function.Injective r := by
  refine (injective_iff_map_eq_one r).2 fun g hg => ?_
  induction g using Quotient.inductionOn with
  | h γ =>
    obtain ⟨L, h0, hL⟩ := exists_fibre_lift K h.1 γ
    have h1 := (h.2 γ).2 L h0 hL
    have hg' : pslIsometry (r (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1 :=
      (congrArg pslIsometry hg).trans (map_one pslIsometry)
    rw [hg', inv_one] at h1
    have h2 : K.proj_isQuotientCoveringMap.fundamentalGroupToMulOpposite ⟨q₀, h.1⟩
        (FundamentalGroup.map (fibreInclusion φ) x₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1 := by
      refine (IsQuotientCoveringMap.fundamentalGroupToMulOpposite_eq_one_iff _).2 ?_
      exact Subtype.ext ((monodromy_fibre K h.1 γ L h0 hL).trans h1)
    have h3 := K.proj_isQuotientCoveringMap.fundamentalGroupToMulOpposite_injective ⟨q₀, h.1⟩
      (h2.trans (map_one _).symm)
    -- the fibre inclusion is injective on fundamental groups
    have hcov := (MappingTorusB.isPresentation_mk (φ := φ)).isCoveringMap
    let j : C(S, S × ℝ) := ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩
    have h4 : Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.mk (γ.map j.continuous))
        ⟨MappingTorusB.mk φ, hcov.continuous⟩ =
        Path.Homotopic.Quotient.map
          (Path.Homotopic.Quotient.mk (Path.refl (j x₀)))
          ⟨MappingTorusB.mk φ, hcov.continuous⟩ :=
      h3.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl)))
    have h5 := hcov.injective_path_homotopic_map (j x₀) (j x₀) h4
    have h6 := congrArg (fun c => Path.Homotopic.Quotient.map c
      (⟨Prod.fst, continuous_fst⟩ : C(S × ℝ, S))) h5
    refine Eq.trans ?_ (h6.trans ?_)
    · exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))
    · exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))

/-- Conjugating a holonomy representation gives a holonomy representation. -/
theorem IsFibreHolonomy.conj [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {x₀ : S}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsFibreHolonomy o φ r) (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    IsFibreHolonomy o φ ((MulAut.conj A).toMonoidHom.comp r) := by
  obtain ⟨K, ⟨hΓ, hor⟩, q₀, hq, hhol⟩ := h
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective A
  set g := moebius M
  have hg : pslIsometry (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = g := rfl
  refine ⟨K.moved g, ⟨?_, fun c t => ?_⟩, g q₀, (proj_moved_apply K g q₀).trans hq,
    fun γ => ⟨?_, fun L h0 hL => ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact orientationPreserving.mul_mem (orientationPreserving.mul_mem ⟨M, rfl⟩ (hΓ hγ))
      (orientationPreserving.inv_mem ⟨M, rfl⟩)
  · obtain ⟨D, e, a, hD, hproj, hea, he, hpres, hdeg⟩ := hor c t
    refine ⟨g ∘ D, e, a, g.continuous.continuousAt.comp hD,
      hproj.mono fun b hb => (proj_moved_apply K g _).trans hb, hea, he, hpres, ?_⟩
    have hco : ∀ p : UpperHalfSpace, coordinateMap g (p.z, p.t) = ((g p).z, (g p).t) :=
      fun p => coordinateMap_coords g p
    refine IsOrientationPreservingAt.congr ((isOrientationPreservingAt_moebius M
      (x := ((D (e a, t)).z, (D (e a, t)).t)) (D (e a, t)).t_pos).comp hdeg) ?_
    exact Filter.Eventually.of_forall fun y => hco _
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_mul,
      map_inv, hg]
    exact Subgroup.mem_map_of_mem _ (hhol γ).1
  · have h1 := (hhol γ).2 ((⟨⇑(g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace), g.symm.continuous⟩ :
        C(UpperHalfSpace, UpperHalfSpace)).comp L)
      (show g⁻¹ (L 0) = q₀ by rw [h0, IsometryEquiv.inv_apply_self]) fun t => by
        show K.proj (g⁻¹ (L t)) = _
        rw [← hL t, ← proj_moved_apply K g (g⁻¹ (L t)), IsometryEquiv.apply_inv_self]
    have h2 : g⁻¹ (L 1) = (pslIsometry (r (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk γ))))⁻¹ q₀ := h1
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_mul,
      map_inv, hg]
    simp only [mul_inv_rev, inv_inv, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
    rw [← h2, IsometryEquiv.apply_inv_self]

end Hyperbolic

end
