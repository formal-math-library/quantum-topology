/-
Equivariant maps of orbibundles and their Euler classes.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.AtBasic

/-!
# Equivariant maps of orbibundles

An equivariant map between orbibundles over a compact space which is zero on the zero section alone
pulls the Thom class of the target back to a multiple of that of the source, by a class of the
homotopy quotient of the base.  So it makes the Euler class of the target a multiple of that of the
source.  The constant coefficient of the factor is the class of a cocycle whose product with the
Thom cocycle of the source is the pull-back of that of the target, up to a relative coboundary.

## Main results

* `GromovWitten.Orbibundle.exists_map_borelThom`: the Thom classes of the homotopy quotients.
* `GromovWitten.Orbibundle.exists_eq_mul_eulerPolynomial`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

/-- An equivariant map takes zero vectors to zero vectors. -/
theorem apply_zero_eq {B : Type} [TopologicalSpace B] {D D' v f : ℕ} {chart : B → OrbifoldChart D B}
    {chart' : B → OrbifoldChart D' B} {w : Fin v → ℕ} {w' : Fin f → ℕ} {E : Orbibundle chart w}
    {F : Orbibundle chart' w'} {H : C(E.Total, F.Total)} (hproj : ∀ x, F.proj (H x) = E.proj x)
    (hscale : ∀ t x, H (E.scale t x) = F.scale t (H x)) (b : B) : H (E.zero b) = F.zero b := by
  rw [← E.scale_zero 0 b, hscale, F.zero_scale, hproj, E.proj_zero]

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B] {D D' m f k : ℕ}
  {chart : B → OrbifoldChart D B} {chart' : B → OrbifoldChart D' B} {w : Fin (m + 1) → ℕ}
  {w' : Fin (f + 1) → ℕ} {E : Orbibundle chart w} {F : Orbibundle chart' w'}

/-- **The Thom class of the target pulls back** to a multiple of that of the source along an
equivariant map which is zero on the zero section alone. -/
theorem exists_map_borelThom (hk : f = k + m) (H : C(E.Total, F.Total))
    (hscale : ∀ t x, H (E.scale t x) = F.scale t (H x))
    (hzero : ∀ x, H x ∈ range F.zero → x ∈ range E.zero) :
    ∃ (a : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * k))
      (e : relativeCochains ℂ (HomotopyQuotient Unit E.Total) ℂ (range E.borelZero)ᶜ (2 * f + 1)),
      singularCochainMap ℂ ℂ (2 * f + 1 + 1)
          (homotopyQuotientMap id H fun t x => hscale (t ()) x) F.borelThom.1 =
        cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * m + 1 + 1) (2 * f + 1 + 1)
          (singularCochainMap ℂ ℂ (2 * k) E.borelProj a.1) E.borelThom.1 +
        singularCoboundary ℂ (HomotopyQuotient Unit E.Total) ℂ (2 * f + 1) e.1 := by
  let G := homotopyQuotientMap id H fun t x => hscale (t ()) x
  have hG : MapsTo G (range E.borelZero)ᶜ (range F.borelZero)ᶜ := by
    rintro z hz ⟨b, hb⟩
    obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨⟨c, e'⟩, rfl⟩ := Quotient.mk_surjective b
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hb.symm
    have h1 : F.scale (t.1 ()) (F.zero c) = H x := congrArg Prod.fst ht
    obtain ⟨b, rfl⟩ := hzero x ⟨c, (F.scale_zero _ c).symm.trans h1⟩
    exact hz ⟨toHomotopyQuotient (ι := Unit) (P := Still B) (b, e), rfl⟩
  let η := relativeCocycleMap ℂ ℂ (2 * f + 1 + 1) G hG F.borelThom
  obtain ⟨a, e, ha, he⟩ := E.hasThomIso_borelThom.exists_of_eq (n := 2 * k) (N := 2 * f + 1)
    (by omega) ⟨η.1, η.2.1⟩ η.2.2
  exact ⟨⟨a.1, LinearMap.mem_ker.2 ha⟩, e, he⟩

variable {H : C(E.Total, F.Total)} {hscale : ∀ t x, H (E.scale t x) = F.scale t (H x)}
  {a : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * k)}
  {e : singularCochain (HomotopyQuotient Unit E.Total) ℂ (2 * f + 1)}
  (he : singularCochainMap ℂ ℂ (2 * f + 1 + 1)
      (homotopyQuotientMap id H fun t x => hscale (t ()) x) F.borelThom.1 =
    cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * m + 1 + 1) (2 * f + 1 + 1)
      (singularCochainMap ℂ ℂ (2 * k) E.borelProj a.1) E.borelThom.1 +
    singularCoboundary ℂ (HomotopyQuotient Unit E.Total) ℂ (2 * f + 1) e)

include he in
/-- The relation between the Thom classes pulls back to every space. -/
theorem singularCochainMap_borelThom {X : Type} [TopologicalSpace X]
    (g : C(X, HomotopyQuotient Unit E.Total)) : singularCochainMap ℂ ℂ (2 * f + 1 + 1)
        ((homotopyQuotientMap id H fun t x => hscale (t ()) x).comp g) F.borelThom.1 =
      cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * m + 1 + 1) (2 * f + 1 + 1)
        (singularCochainMap ℂ ℂ (2 * k) (E.borelProj.comp g) a.1)
        (singularCochainMap ℂ ℂ (2 * m + 1 + 1) g E.borelThom.1) +
      singularCoboundary ℂ X ℂ (2 * f + 1) (singularCochainMap ℂ ℂ (2 * f + 1) g e) := by
  rw [singularCochainMap_comp, singularCochainMap_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, ← singularCochainMap_cochainCupAux,
    ← singularCochainMap_singularCoboundary, ← map_add]
  exact congrArg _ he

include he in
/-- The relation between the Thom classes restricts to one between the Euler classes. -/
theorem eulerPolynomial_eq_mul (hk : f = k + m) (hproj : ∀ x, F.proj (H x) = E.proj x) :
    F.eulerPolynomial =
      toPolynomial B (ComplexCohomology.of _ (Submodule.Quotient.mk a)) * E.eulerPolynomial := by
  let G := homotopyQuotientMap id H fun t x => hscale (t ()) x
  have h0 : G.comp E.borelZero = F.borelZero := by
    ext z
    obtain ⟨⟨b, e⟩, rfl⟩ := Quotient.mk_surjective z
    exact congrArg (fun y : F.Total => toHomotopyQuotient (ι := Unit) (y, e))
      (apply_zero_eq hproj hscale b)
  rw [eulerPolynomial, eulerPolynomial, ← map_mul]
  refine congrArg _ ?_
  obtain ⟨w, hw, hw'⟩ := exists_of_mul_of_mk (n := 2 * f + 1 + 1)
    (show 2 * k + (2 * m + 1 + 1) = 2 * f + 1 + 1 by omega) a
    (singularCocycleMap ℂ ℂ _ E.borelZero ⟨E.borelThom.1, E.borelThom.2.2⟩)
  refine Eq.trans (congrArg _ ?_) hw'.symm
  refine singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2
    ⟨singularCochainMap ℂ ℂ _ E.borelZero e, ?_⟩)
  refine eq_sub_of_add_eq' ?_
  rw [hw]
  refine Eq.trans ?_ ((singularCochainMap_borelThom he E.borelZero).symm.trans (by rw [h0]; rfl))
  rw [E.borelProj_comp_borelZero, singularCochainMap_id]
  rfl

/-- **An equivariant map** which is zero on the zero section alone. -/
theorem exists_eq_mul_eulerPolynomial (hk : f = k + m) (H : C(E.Total, F.Total))
    (hproj : ∀ x, F.proj (H x) = E.proj x) (hscale : ∀ t x, H (E.scale t x) = F.scale t (H x))
    (hzero : ∀ x, H x ∈ range F.zero → x ∈ range E.zero) :
    ∃ (a : singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * k))
      (c : singularCocyclesB ℂ B ℂ (2 * k))
      (e : relativeCochains ℂ E.Total ℂ (range E.zero)ᶜ (2 * f + 1)),
      F.eulerPolynomial = toPolynomial B (ComplexCohomology.of _ a) * E.eulerPolynomial ∧
      (toPolynomial B (ComplexCohomology.of _ a)).coeff 0 =
        ComplexCohomology.of _ (Submodule.Quotient.mk c) ∧
      singularCochainMap ℂ ℂ _ H F.thomCocycle.1 =
        cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * m + 1 + 1) (2 * f + 1 + 1)
          (singularCochainMap ℂ ℂ _ E.proj c.1) E.thomCocycle.1 +
        singularCoboundary ℂ E.Total ℂ (2 * f + 1) e.1 := by
  obtain ⟨a, e, he⟩ := exists_map_borelThom hk H hscale hzero
  refine ⟨Submodule.Quotient.mk a, singularCocycleMap ℂ ℂ _ (atBasic (Still B)) a,
    ⟨singularCochainMap ℂ ℂ _ (atBasic E.Total) e.1,
      singularCochainMap_mem_relativeCochains_of_mapsTo ℂ ℂ _ _ E.mapsTo_atBasic e.2⟩,
    eulerPolynomial_eq_mul he hk hproj, ?_, ?_⟩
  · rw [← pullback_atBasic_ofPolynomial, ofPolynomial_toPolynomial, ComplexCohomology.of,
      ComplexCohomology.of]
    exact (singularCohomologyRingMap_of _ _ _ _)
  · refine (LinearMap.congr_fun (singularCochainMap_comp ℂ ℂ _ (atBasic F.Total) H) _).symm.trans
      ((singularCochainMap_borelThom he (atBasic E.Total)).trans ?_)
    rw [singularCochainMap_comp]
    rfl

end GromovWitten.Orbibundle
