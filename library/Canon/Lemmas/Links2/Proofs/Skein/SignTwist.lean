/-
The sign twist of the skeins of an open part is the sign action on its skein module.
-/
import Canon.Lemmas.Links2.Proofs.Skein.LinkTrace
import Canon.Lemmas.Links2.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SignTwist
import Canon.Published2.SkeinModule.SignAction

/-!
# The sign twist of the skeins of an open part

For a homomorphism `σ` from the fundamental group of a connected three-manifold to `{1, -1}`, the
proofs multiply each framed link of an open part of the manifold by the product of the signs of its
components.  On the skein module of the open part this is the official action of `σ`, a class in the
first cohomology with two elements, along the inclusion.  The two skein modules are identified by
`Published2.Links.SkeinModule.moduleEquiv`.

## Main results

* `Published2.Links.Skein.linkSign_eq_mapSign`: the signs of a framed link agree.
* `Published2.Links.Skein.moduleEquiv_signTwist`: the actions on the skein modules agree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein.OtherBridge LinkClass Links.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PathConnectedSpace M] {x₀ : M} (σ : FundamentalGroup M x₀ →* ℤˣ)
  (o : Canon.ManifoldOrientation I M) (U : TopologicalSpace.Opens M)

/-- The product of the signs of the components of a framed link in the interior of an open part is
the official sign, under the inclusion, of each framed link that thickens it. -/
theorem linkSign_eq_mapSign {L : Canon.FramedLink I U} (hL : IsInterior L)
    {K : Skein.FramedLink I U}
    (hK : linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid I U) K) :
    Canon.Skein.linkSign σ o U L = K.mapSign ⟨Subtype.val, continuous_subtype_val⟩ σ := by
  obtain ⟨K₀, c, hK₀, hc, hcurve⟩ := exists_hasCores_linkClass hL
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x₀
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)).comp (c i))
  rw [← Skein.FramedLink.mapSign_eq_of_isotopic (Quotient.exact (hK₀.symm.trans hK)),
    hc.mapSign_eq hγ]
  show ∏ i : Fin L.numComponents, Canon.Skein.loopValue σ id _ = ∏ i, σ (γ i)
  refine Finset.prod_congr rfl fun i _ => Eq.symm ?_
  exact Canon.Skein.isLoopInvariant_id_intUnits.value_eq_loopValue
    ((Topology.loopRepresents_iff_representsLoop fun s => congrArg Subtype.val (hcurve i s)).2
      (hγ i))

variable [SecondCountableTopology M] (hE : Module.finrank ℝ E = 3) (A : ℂˣ)

/-- **The sign twist of the skeins of an open part is the official sign action** on the skein module
of the open part, along the inclusion. -/
theorem moduleEquiv_signTwist (x : Canon.SkeinModule (o.restrict U) ℂ A) :
    moduleEquiv (.ofOther (o.restrict U)) hE ℂ A (Canon.Skein.signTwist_o σ o U A x) =
      SkeinModule.signAction (.ofOther (o.restrict U)) ℂ A
        ⟨Subtype.val, continuous_subtype_val⟩ x₀ σ
          (moduleEquiv (.ofOther (o.restrict U)) hE ℂ A x) := by
  let e : Canon.SkeinModule (o.restrict U) ℂ A ≃ₗ[ℂ]
    Skein.SkeinModule (.ofOther (o.restrict U)) ℂ A := moduleEquiv (.ofOther (o.restrict U)) hE ℂ A
  let a := SkeinModule.signAction (.ofOther (o.restrict U)) ℂ A
    ⟨Subtype.val, continuous_subtype_val⟩ x₀ σ
  refine LinearMap.congr_fun (f := e.toLinearMap ∘ₗ Canon.Skein.signTwist_o σ o U A)
    (g := a.toLinearMap ∘ₗ e.toLinearMap) (Canon.SkeinModule.hom_ext fun L => ?_) x
  obtain ⟨L', h, hL'⟩ := exists_isIsotopic_isInterior L
  obtain ⟨K, hK⟩ := Quotient.exists_rep (linkClass L')
  have hm : e (Canon.SkeinModule.mk _ ℂ A L') = Skein.SkeinModule.mk _ ℂ A K :=
    moduleEquiv_mk _ hE ℂ A L' K ((linkClassEquiv_mk _ hE hL').trans hK.symm)
  obtain ⟨n, γ, c, hc, hγ⟩ := K.exists_hasCores_map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) x₀
  rw [Canon.SkeinModule.mk_eq_mk_of_isIsotopic h]
  show e (Canon.Skein.signTwist_o σ o U A (Canon.SkeinModule.mk _ ℂ A L')) =
    a (e (Canon.SkeinModule.mk _ ℂ A L'))
  rw [Canon.Skein.signTwist_mk, map_smul, hm, linkSign_eq_mapSign σ o U hL' hK.symm,
    hc.mapSign_eq hγ]
  refine Eq.trans ?_ (SkeinModule.signAction_mk _ ℂ A σ hc hγ).symm
  rw [Int.cast_smul_eq_zsmul, Units.smul_def]

end Published2.Links.Skein
