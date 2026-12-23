/-
The deck transformations of the loops of a punctured surface.
-/
import Canon.Lemmas.Covering.DeckAutomorphism
import Canon.Lemmas.Surface.PuncturedExtension

/-!
# Deck transformations and the punctured surface

For a covering `π` of a space `S` by the orbits of a group `G`, the loops in `S` less a point give
deck transformations, and these depend only on the class in the central extension of the
fundamental group.

## Main definitions

* `LaszloTransport.puncturedDeck`: the homomorphism to the deck group.

## Main results

* `LaszloTransport.puncturedDeck_mk`: its value on a loop with a given lift.
* `LaszloTransport.puncturedDeck_eq_one_iff`: its kernel.
* `LaszloTransport.exists_equivariant_lift`: the lifts of homeomorphisms.
-/

open MulOpposite Surface

noncomputable section

namespace LaszloTransport

variable {S E G : Type*} [TopologicalSpace S] {p : S} {q : ({p}ᶜ : Set S)} [TopologicalSpace E]
  [Group G] [MulAction G E] {π : E → S}

/-- The deck transformation of a loop in the punctured space, from a point `e` over its base point
to the end of its lift. -/
def puncturedDeck (hπ : IsQuotientCoveringMap π G) (e : π ⁻¹' {(q : S)}) :
    PuncturedExtension p q →* G :=
  QuotientGroup.lift _
    (MonoidHom.comp
      { toFun := fun y => unop (hπ.fundamentalGroupToMulOpposite e (unop y))
        map_one' := congrArg unop (map_one (hπ.fundamentalGroupToMulOpposite e))
        map_mul' := fun a b =>
          congrArg unop (map_mul (hπ.fundamentalGroupToMulOpposite e) (unop b) (unop a)) }
      (FundamentalGroup.Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({p}ᶜ : Set S), S))
        rfl)) <|
    Subgroup.commutator_le.2 fun a _ b hb => by
      have hb' : FundamentalGroup.Concat.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(({p}ᶜ : Set S), S)) rfl b = 1 := hb
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_commutatorElement, hb',
        commutatorElement_one_right, map_one]

variable {hπ : IsQuotientCoveringMap π G} {e : π ⁻¹' {(q : S)}}

/-- The value on the class of a loop. -/
theorem puncturedDeck_mk_op (y : FundamentalGroup ({p}ᶜ : Set S) q) :
    puncturedDeck hπ e (QuotientGroup.mk (op y)) =
      unop (hπ.fundamentalGroupToMulOpposite e (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(({p}ᶜ : Set S), S)) q y)) := by
  refine congrArg (fun y => unop (hπ.fundamentalGroupToMulOpposite e y)) ?_
  change FundamentalGroup.mapOfEq _ rfl y = _
  rw [FundamentalGroup.mapOfEq_apply]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- The value on a loop whose lift ends at the point `a • e`. -/
theorem puncturedDeck_mk {a : G} (γ : Path q q) (L : Path e.1 (a • e.1))
    (hL : ∀ t, π (L t) = γ t) :
    puncturedDeck hπ e
      (QuotientGroup.mk (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = a := by
  have hend : π (a • e.1) = q := (hπ.map_smul a).trans e.2
  have h : hπ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val))
      e = ⟨a • e.1, hend⟩ :=
    hπ.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk L)
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hL)))
  rw [puncturedDeck_mk_op]
  exact congrArg unop (hπ.fundamentalGroupToMulOpposite_apply_eq_Iff.2
    (congrArg Subtype.val h).symm)

/-- The loops with trivial deck transformation are those that contract in the whole space. -/
theorem puncturedDeck_eq_one_iff [SimplyConnectedSpace E]
    (y : FundamentalGroup.Concat ({p}ᶜ : Set S) q) :
    puncturedDeck hπ e (QuotientGroup.mk y) = 1 ↔ y ∈ punctureKernel p q := by
  refine (unop_eq_one_iff (hπ.fundamentalGroupToMulOpposite e _)).trans ?_
  exact (map_eq_one_iff _ (hπ.fundamentalGroupToMulOpposite_injective e)).trans (unop_eq_one_iff _)

/-- A homeomorphism with a lift that is equivariant along `θ` becomes `θ` on the deck group. -/
theorem puncturedDeck_puncturedExtensionAut (F : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) (f : S ≃ₜ S)
    (hF : ∀ x, (F x : S) = f x) (γ : Path (F q) q) {Φ : C(E, E)} (hΦ : ∀ a, π (Φ a) = f (π a))
    {θ : G → G} (hθ : ∀ (g : G) (a : E), Φ (g • a) = θ g • Φ a) (L : Path (Φ e.1) e.1)
    (hL : ∀ t, π (L t) = γ t) (y : PuncturedExtension p q) :
    puncturedDeck hπ e (puncturedExtensionAut F f hF γ y) = θ (puncturedDeck hπ e y) := by
  induction y using QuotientGroup.induction_on with
  | H y =>
    let ι : C(({p}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
    have key : ∀ (k : C(({p}ᶜ : Set S), S)) (_ : k = (f : C(S, S)).comp ι) (δ : Path (k q) (q : S)),
        (∀ t, δ t = π (L t)) → unop (hπ.fundamentalGroupToMulOpposite e
          (FundamentalGroup.fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map k q y.unop))) =
        θ (unop (hπ.fundamentalGroupToMulOpposite e (FundamentalGroup.map ι q y.unop))) := by
      rintro k rfl δ hδ
      rw [FundamentalGroup.map_comp_apply]
      exact hπ.fundamentalGroupToMulOpposite_conj_map (φ := (f : C(S, S))) hΦ hθ e L δ hδ _
    refine (puncturedDeck_mk_op (hπ := hπ) (e := e) (F.mulAutFundamentalGroup γ y).unop).trans ?_
    refine Eq.trans (congrArg (fun z => unop (hπ.fundamentalGroupToMulOpposite e z)) ?_)
      ((key (ι.comp F) (ContinuousMap.ext hF) (γ.map ι.continuous) fun t => (hL t).symm).trans
        (congrArg θ (puncturedDeck_mk_op (hπ := hπ) (e := e) y.unop).symm))
    rw [FundamentalGroup.map_comp_apply]
    exact FundamentalGroup.map_fundamentalGroupMulEquivOfPath ι γ _

/-- **Homeomorphisms of the punctured space and their lifts.**  A homeomorphism of `S` that fixes
the puncture has a lift that is equivariant along the automorphism of the extension it induces. -/
theorem exists_equivariant_lift [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (F : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) (f : S ≃ₜ S) (hF : ∀ x, (F x : S) = f x)
    (γ : Path (F q) q) :
    ∃ Φ : C(E, E), (∀ a, π (Φ a) = f (π a)) ∧ ∀ y a, Φ (puncturedDeck hπ e y • a) =
      puncturedDeck hπ e (puncturedExtensionAut F f hF γ y) • Φ a := by
  have hcov := hπ.isCoveringMap
  have he : π e.1 = q := e.2
  let γ' : C(unitInterval, S) := (γ.symm.map continuous_subtype_val).toContinuousMap
  have h0 : γ' 0 = π e.1 := (γ.symm.map continuous_subtype_val).source.trans he.symm
  set L := hcov.liftPath γ' e.1 h0
  have hL0 : L 0 = e.1 := hcov.liftPath_zero _ _ h0
  have hL : ∀ t, π (L t) = γ' t := fun t => congrFun (hcov.liftPath_lifts _ _ h0) t
  have hL1 : π (L 1) = f (π e.1) := by
    rw [hL, he, ← hF]
    exact (γ.symm.map continuous_subtype_val).target
  obtain ⟨Φ, ⟨hΦe, hΦ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ((f : C(S, S)).comp ⟨π, hπ.continuous⟩) e.1 (L 1) hL1
  replace hΦ : ∀ a, π (Φ a) = f (π a) := congrFun hΦ
  have hθ : ∀ g : G, ∃ g' : G, ∀ a, Φ (g • a) = g' • Φ a := fun g => by
    obtain ⟨g', hg'⟩ := hπ.apply_eq_iff_mem_orbit.1
      (show π (Φ (g • e.1)) = π (Φ e.1) by rw [hΦ, hΦ, hπ.map_smul])
    have := hπ.toContinuousConstSMul
    refine ⟨g', congrFun (hcov.eq_of_comp_eq (Φ.continuous.comp (continuous_const_smul g))
      ((continuous_const_smul g').comp Φ.continuous) (funext fun a => ?_) e.1 hg'.symm)⟩
    simp only [Function.comp_apply, hΦ, hπ.map_smul]
  choose θ hθ using hθ
  refine ⟨Φ, hΦ, fun y a => ?_⟩
  rw [hθ, puncturedDeck_puncturedExtensionAut F f hF γ hΦ hθ
    ((⟨L, hL0, rfl⟩ : Path e.1 (L 1)).symm.cast hΦe rfl) fun t => ?_]
  refine (hL (unitInterval.symm t)).trans ?_
  exact congrArg (fun t => (γ t : S)) (unitInterval.symm_symm t)

end LaszloTransport
