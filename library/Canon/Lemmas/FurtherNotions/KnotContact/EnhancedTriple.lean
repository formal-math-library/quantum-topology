/-
Enhanced knot contact homology computed from its choices.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant

/-!
# The triple of given choices

Choices have finite counts and a product on homology, so they give enhanced knot contact homology,
and each one comes from its choices.

## Main definitions

* `KnotContact.LinkChoices.enhanced`: enhanced knot contact homology computed from choices.

## Main results

* `KnotContact.EnhancedKCHData.exists_enhanced_eq`: it always comes from choices.
* `KnotContact.LinkChoices.isomorphicFixingTorus_enhanced_iff`: isomorphisms of the triples.
* `KnotContact.IsRegularLinkStructure.exists_enhancedKCHData`: generic data have a triple.
* `KnotContact.EnhancedKCHData.IsomorphicFixingTorus.of_isotopicB`: the triple is invariant.
-/

noncomputable section

namespace KnotContact

variable {K K' : SpaceKnot}

private theorem iff_eq_choose {α : Type} {P : α → Prop} (h : ∃! x, P x) (x : α) :
    P x ↔ x = h.exists.choose :=
  ⟨fun hx => h.unique hx h.exists.choose_spec, fun hx => hx ▸ h.exists.choose_spec⟩

namespace LinkChoices

variable (C : LinkChoices K) (C' : LinkChoices K')

/-- The product on chains of lowest degree gives one product of their classes. -/
theorem existsUnique_classProduct :
    ∃! f : ModKp C.hasFiniteCounts →+ ModPK C.hasFiniteCounts →+ RingKK C.hasFiniteCounts,
      ∀ x y, f (leftClass _ _ x) (rightClass _ _ y) = lowestProduct C.hasFiniteCounts x y := by
  obtain ⟨hC, hd⟩ := C.isWellDefined
  choose a ha using leftClass_surjective (dA hC) (dB hC)
  choose b hb using rightClass_surjective (dA hC) (dC hC)
  have key {u v x y} (hx : leftClass _ _ x = u) (hy : rightClass _ _ y = v) :
      lowestProduct hC (a u) (b v) = lowestProduct hC x y :=
    hd _ _ _ _ ((ha u).trans hx.symm) ((hb v).trans hy.symm)
  refine ⟨.mk' (fun u => .mk' (fun v => lowestProduct hC (a u) (b v)) fun v w => ?_)
    fun u w => AddMonoidHom.ext fun v => ?_, fun x y => key rfl rfl,
    fun f hf => AddMonoidHom.ext fun u => AddMonoidHom.ext fun v => ?_⟩
  · rw [← lowestProduct_add_right]
    exact key (ha u) ((rightClass_add _ _).trans (congrArg₂ _ (hb v) (hb w)))
  · refine Eq.trans ?_ (lowestProduct_add_left hC _ _ _)
    exact key ((leftClass_add _ _).trans (congrArg₂ _ (ha u) (ha w))) (hb v)
  · exact (congrArg₂ (f · ·) (ha u) (hb v)).symm.trans (hf _ _)

/-- Enhanced knot contact homology computed from choices. -/
def enhanced : EnhancedKCHData K where
  point := C.point
  acs := C.acs
  isRegular := C.isRegular
  normal := C.normal
  coord := C.coord
  isEndCoordinates := C.isEndCoordinates
  cap := C.cap
  isCapping := C.isCapping
  cocap := C.cocap
  isCocapping := C.isCocapping
  dA := dA C.hasFiniteCounts
  isCount_dA c := iff_eq_choose (C.hasFiniteCounts.count_dA c)
  dB := dB C.hasFiniteCounts
  isCount_dB c := iff_eq_choose (C.hasFiniteCounts.count_dB c)
  dC := dC C.hasFiniteCounts
  isCount_dC c := iff_eq_choose (C.hasFiniteCounts.count_dC c)
  chordProduct := LinkChoices.product C.hasFiniteCounts
  isCount_chordProduct a c := iff_eq_choose (C.hasFiniteCounts.count_product a c)
  torus := (toCokernelRing _).comp (MonoidAlgebra.mapDomainRingHom ℤ Monoid.Coprod.inl)
  torus_of _ := congrArg (toCokernelRing _) (MonoidAlgebra.mapDomain_single)
  product := some C.existsUnique_classProduct.exists.choose
  product_eq_some_iff μ := Option.some_inj.trans
    (eq_comm.trans (iff_eq_choose C.existsUnique_classProduct μ).symm)

/-- An isomorphism of the triples of choices is one of the triples that they give. -/
theorem isomorphicFixingTorus_enhanced_iff :
    C.enhanced.IsomorphicFixingTorus C'.enhanced ↔ C.IsomorphicFixingTorus C' := by
  refine ⟨fun ⟨μ, hμ, μ', hμ', f, g, h, hg, hh, ht, hp⟩ => ⟨C.hasFiniteCounts, C'.hasFiniteCounts,
    f, g, h, hg, hh, fun γ => ?_, fun x y x' y' hx hy => ?_⟩, fun ⟨hC, hC', f, g, h, hg, hh, ht, hp⟩ =>
      ⟨_, rfl, _, rfl, f, g, h, hg, hh, fun t => ?_, fun u v => ?_⟩⟩
  · exact (congrArg f (C.enhanced.torus_of γ).symm).trans ((ht _).trans (C'.enhanced.torus_of γ))
  · refine (congrArg f ((C.enhanced.product_eq_some_iff μ).1 hμ x y).symm).trans ((hp _ _).trans ?_)
    exact (congrArg₂ (μ' · ·) hx hy).trans ((C'.enhanced.product_eq_some_iff μ').1 hμ' x' y')
  · refine RingHom.congr_fun (f := f.toRingHom.comp C.enhanced.torus) (g := C'.enhanced.torus)
      (MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun γ => ?_)) t
    exact (congrArg f (C.enhanced.torus_of γ)).trans ((ht γ).trans (C'.enhanced.torus_of γ).symm)
  · have hμ := (C.enhanced.product_eq_some_iff _).1 rfl
    have hμ' := (C'.enhanced.product_eq_some_iff _).1 rfl
    obtain ⟨x, rfl⟩ := leftClass_surjective _ _ u
    obtain ⟨y, rfl⟩ := rightClass_surjective _ _ v
    obtain ⟨x', hx⟩ := leftClass_surjective _ _ (g (leftClass _ _ x))
    obtain ⟨y', hy⟩ := rightClass_surjective _ _ (h (rightClass _ _ y))
    exact (congrArg f (hμ x y)).trans ((hp x y x' y' hx.symm hy.symm).trans
      ((hμ' x' y').symm.trans (congrArg₂ (C'.existsUnique_classProduct.exists.choose · ·) hx hy)))

end LinkChoices

/-- Enhanced knot contact homology always comes from choices. -/
theorem EnhancedKCHData.exists_enhanced_eq (D : EnhancedKCHData K) :
    ∃ C : LinkChoices K, C.enhanced = D := by
  obtain ⟨p, J, hJ, N, coord, hcoord, cap, hcap, cocap, hcocap, dA, hA, dB, hB, dC, hC, m, hm, t, ht,
    μ, hμ⟩ := D
  let C : LinkChoices K := ⟨p, J, hJ, N, coord, hcoord, cap, hcap, cocap, hcocap⟩
  refine ⟨C, ?_⟩
  obtain rfl : LinkChoices.dA C.hasFiniteCounts = dA :=
    funext fun c => (hA c _).1 (C.hasFiniteCounts.count_dA c).exists.choose_spec
  obtain rfl : LinkChoices.dB C.hasFiniteCounts = dB :=
    funext fun c => (hB c _).1 (C.hasFiniteCounts.count_dB c).exists.choose_spec
  obtain rfl : LinkChoices.dC C.hasFiniteCounts = dC :=
    funext fun c => (hC c _).1 (C.hasFiniteCounts.count_dC c).exists.choose_spec
  obtain rfl : LinkChoices.product C.hasFiniteCounts = m :=
    funext₂ fun a c => (hm a c _).1 (C.hasFiniteCounts.count_product a c).exists.choose_spec
  obtain rfl : C.enhanced.torus = t :=
    MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _)
      (MonoidHom.ext fun γ => (C.enhanced.torus_of γ).trans (ht γ).symm)
  obtain rfl : C.enhanced.product = μ :=
    ((hμ _).2 C.existsUnique_classProduct.exists.choose_spec).symm
  rfl

/-- Generic data for a knot have enhanced knot contact homology. -/
theorem IsRegularLinkStructure.exists_enhancedKCHData {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsRegularLinkStructure K p J) : ∃ D : EnhancedKCHData K, p = D.point ∧ J = D.acs :=
  have ⟨C, hp, hJ⟩ := hJ.exists_linkChoices
  ⟨C.enhanced, hp.symm, hJ.symm⟩

/-- **Enhanced knot contact homology is invariant** under isotopy of the knot, and does not depend
on the data. -/
theorem EnhancedKCHData.IsomorphicFixingTorus.of_isotopicB (h : K.IsotopicB K')
    (D : EnhancedKCHData K) (D' : EnhancedKCHData K') : D.IsomorphicFixingTorus D' := by
  obtain ⟨C, rfl⟩ := D.exists_enhanced_eq
  obtain ⟨C', rfl⟩ := D'.exists_enhanced_eq
  exact (C.isomorphicFixingTorus_enhanced_iff C').2 (.of_isotopicB h C C')

end KnotContact
