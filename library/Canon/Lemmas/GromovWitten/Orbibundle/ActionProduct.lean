/-
The Thom class of the external sum of two orbibundles with linear actions.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ActionEuler

/-!
# The Thom class of an external sum

Two linear actions of the multiplicative group on orbibundles give one on their external sum.  Its
Thom class is the product of the two Thom classes.

## Main definitions

* `GromovWitten.Orbibundle.LinearAction.prod`: the action on the external sum.

## Main results

* `GromovWitten.Orbibundle.LinearAction.isCup_thomCochain`: the Thom class.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten.Orbibundle.LinearAction

attribute [local instance] nonzeroSeqAction

variable {B₀ B₁ : Type} [TopologicalSpace B₀] [TopologicalSpace B₁] {D₀ D₁ v₀ v₁ : ℕ}
  {chart₀ : B₀ → OrbifoldChart D₀ B₀} {chart₁ : B₁ → OrbifoldChart D₁ B₁} {w₀ : Fin v₀ → ℕ}
  {w₁ : Fin v₁ → ℕ} {E₀ : Orbibundle chart₀ w₀} {E₁ : Orbibundle chart₁ w₁}
  (ρ₀ : LinearAction E₀) (ρ₁ : LinearAction E₁)

/-- Two actions together on the external sum. -/
def prod : LinearAction (E₀.prod E₁) where
  act t := Prod.map (ρ₀.act t) (ρ₁.act t)
  continuous_act := (ρ₀.continuous_act.comp (f := fun p : ℂˣ × E₀.Total × E₁.Total => (p.1, p.2.1))
    (by fun_prop)).prodMk (ρ₁.continuous_act.comp
      (f := fun p : ℂˣ × E₀.Total × E₁.Total => (p.1, p.2.2)) (by fun_prop))
  one_act x := Prod.ext (ρ₀.one_act _) (ρ₁.one_act _)
  mul_act s t x := Prod.ext (ρ₀.mul_act ..) (ρ₁.mul_act ..)
  exists_linear b u hu t := by
    obtain ⟨L₀, h₀⟩ := ρ₀.exists_linear b.1 _ hu.1 t
    obtain ⟨L₁, h₁⟩ := ρ₁.exists_linear b.2 _ hu.2 t
    refine ⟨((splitCoord v₀ v₁).trans (L₀.prodCongr L₁)).trans (splitCoord v₀ v₁).symm,
      fun y => ?_⟩
    have h := (splitCoord v₀ v₁).apply_symm_apply (L₀ (splitCoord v₀ v₁ y).1,
      L₁ (splitCoord v₀ v₁ y).2)
    exact Prod.ext ((h₀ _).trans (congrArg (fun a => (E₀.chartAt b.1).toFun (_, a))
      (congrArg Prod.fst h).symm)) ((h₁ _).trans (congrArg
        (fun a => (E₁.chartAt b.2).toFun (_, a)) (congrArg Prod.snd h).symm))

/-- The first vector. -/
def fstMap : C(HomotopyQuotient Unit (ρ₀.prod ρ₁).Space, HomotopyQuotient Unit ρ₀.Space) :=
  homotopyQuotientMap (P := (ρ₀.prod ρ₁).Space) (P' := ρ₀.Space) id ⟨Prod.fst, continuous_fst⟩
    fun _ _ => rfl

/-- The second vector. -/
def sndMap : C(HomotopyQuotient Unit (ρ₀.prod ρ₁).Space, HomotopyQuotient Unit ρ₁.Space) :=
  homotopyQuotientMap (P := (ρ₀.prod ρ₁).Space) (P' := ρ₁.Space) id ⟨Prod.snd, continuous_snd⟩
    fun _ _ => rfl

/-- The pairs whose first vector is not zero. -/
def fstNonzero : Set (HomotopyQuotient Unit (ρ₀.prod ρ₁).Space) :=
  fstMap ρ₀ ρ₁ ⁻¹' (range ρ₀.borelZero)ᶜ

/-- The pairs whose second vector is not zero. -/
def sndNonzero : Set (HomotopyQuotient Unit (ρ₀.prod ρ₁).Space) :=
  sndMap ρ₀ ρ₁ ⁻¹' (range ρ₁.borelZero)ᶜ

/-- A pair is not zero when one of the vectors is not. -/
theorem union_nonzero : fstNonzero ρ₀ ρ₁ ∪ sndNonzero ρ₀ ρ₁ = (range (ρ₀.prod ρ₁).borelZero)ᶜ := by
  refine (compl_inter _ _).symm.trans (congrArg _ (Set.ext fun z => ?_))
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  refine (and_congr (ρ₀.toHomotopyQuotient_mem_range (p.1.1, p.2))
    (ρ₁.toHomotopyQuotient_mem_range (p.1.2, p.2))).trans
      (Iff.trans ?_ ((ρ₀.prod ρ₁).toHomotopyQuotient_mem_range p).symm)
  exact ⟨fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨(a, b), Prod.ext ha hb⟩, fun ⟨c, hc⟩ =>
    ⟨⟨c.1, congrArg Prod.fst hc⟩, c.2, congrArg Prod.snd hc⟩⟩

variable [CompactSpace B₀] [Nonempty B₀] [CompactSpace B₁] [Nonempty B₁]

/-- The non-zero vectors are open. -/
theorem isOpen_compl_borelZero : ∀ {v₀ : ℕ} {w₀ : Fin v₀ → ℕ} {E₀ : Orbibundle chart₀ w₀}
    (ρ₀ : LinearAction E₀), IsOpen (range ρ₀.borelZero)ᶜ
  | 0, _, _, ρ₀ => by
    rw [ρ₀.range_borelZero_of_rank_zero, compl_univ]
    exact isOpen_empty
  | _ + 1, _, _, ρ₀ => ρ₀.atlas.isOpen_nonzero

/-- The first part of a vector. -/
def fstPart (v₀ v₁ : ℕ) : C(Fin (v₀ + v₁) → ℂ, Fin v₀ → ℂ) :=
  ⟨fun y => (splitCoord v₀ v₁ y).1, by fun_prop⟩

/-- The second part of a vector. -/
def sndPart (v₀ v₁ : ℕ) : C(Fin (v₀ + v₁) → ℂ, Fin v₁ → ℂ) :=
  ⟨fun y => (splitCoord v₀ v₁ y).2, by fun_prop⟩

/-- A vector is not zero when one of its parts is not. -/
theorem union_part (v₀ v₁ : ℕ) : fstPart v₀ v₁ ⁻¹' {0}ᶜ ∪ sndPart v₀ v₁ ⁻¹' {0}ᶜ = {0}ᶜ := by
  refine (compl_inter _ _).symm.trans (congrArg _ (Set.ext fun y => ?_))
  exact Prod.ext_iff.symm.trans (splitCoord v₀ v₁).map_eq_zero_iff

/-- The product of the Thom classes is a multiple of that of the external sum.  The factor depends
only on the ranks. -/
theorem exists_isCup_smul (v₀ v₁ : ℕ) : ∃ c : ℂ, ∀ {B₀ B₁ : Type} [TopologicalSpace B₀]
    [TopologicalSpace B₁] [CompactSpace B₀] [Nonempty B₀] [CompactSpace B₁] [Nonempty B₁]
    {D₀ D₁ : ℕ} {chart₀ : B₀ → OrbifoldChart D₀ B₀} {chart₁ : B₁ → OrbifoldChart D₁ B₁}
    {w₀ : Fin v₀ → ℕ} {w₁ : Fin v₁ → ℕ} {E₀ : Orbibundle chart₀ w₀} {E₁ : Orbibundle chart₁ w₁}
    (ρ₀ : LinearAction E₀) (ρ₁ : LinearAction E₁), IsCup (fstNonzero ρ₀ ρ₁) (sndNonzero ρ₀ ρ₁)
      (singularCochainMap ℂ ℂ (2 * v₀) (fstMap ρ₀ ρ₁) ρ₀.thomCochain)
      (singularCochainMap ℂ ℂ (2 * v₁) (sndMap ρ₀ ρ₁) ρ₁.thomCochain)
      (c • (ρ₀.prod ρ₁).thomCochain) := by
  have hN : 2 * v₀ + 2 * v₁ = 2 * (v₀ + v₁) := by omega
  have hS₀ : IsOpen (fstPart v₀ v₁ ⁻¹' {0}ᶜ) := isOpen_compl_singleton.preimage (map_continuous _)
  have hS₁ : IsOpen (sndPart v₀ v₁ ⁻¹' {0}ᶜ) := isOpen_compl_singleton.preimage (map_continuous _)
  have ho₀ := map_mem_relativeCocycles (mapsTo_preimage (fstPart v₀ v₁) _) (originCochain_mem v₀)
  have ho₁ := map_mem_relativeCocycles (mapsTo_preimage (sndPart v₀ v₁) _) (originCochain_mem v₁)
  obtain ⟨κ, hκ, hcup⟩ := exists_isCup hS₀ hS₁ (union_part v₀ v₁) ho₀ ho₁ hN
  obtain ⟨c, hc⟩ := exists_sub_smul_originCochain_mem hκ
  refine ⟨c, fun {B₀ B₁} _ _ _ _ _ _ {D₀ D₁ chart₀ chart₁ w₀ w₁ E₀ E₁} ρ₀ ρ₁ => ?_⟩
  have hθ₀ := map_mem_relativeCocycles (mapsTo_preimage (fstMap ρ₀ ρ₁) _) ρ₀.thomCochain_mem
  have hθ₁ := map_mem_relativeCocycles (mapsTo_preimage (sndMap ρ₀ ρ₁) _) ρ₁.thomCochain_mem
  obtain ⟨χ, hχ, h⟩ := exists_isCup (ρ₀.isOpen_compl_borelZero.preimage (map_continuous _))
    (ρ₁.isOpen_compl_borelZero.preimage (map_continuous _)) (union_nonzero ρ₀ ρ₁) hθ₀ hθ₁ hN
  have hc' := Submodule.smul_mem _ c (ρ₀.prod ρ₁).thomCochain_mem
  have hU := union_nonzero ρ₀ ρ₁
  refine h.congr_right ((ρ₀.prod ρ₁).mem_relativeCoboundaries_of_fibres
    (Submodule.sub_mem _ hχ hc') fun b u e => ?_) (subset_union_left.trans hU.subset)
      (subset_union_right.trans hU.subset)
  let u₀ : ↥(E₀.chartAt b.1).source := ⟨_, u.2.1⟩
  let u₁ : ↥(E₁.chartAt b.2).source := ⟨_, u.2.2⟩
  have h1 := h.map ((ρ₀.prod ρ₁).fibre u e) (S' := fstPart v₀ v₁ ⁻¹' {0}ᶜ)
    (T' := sndPart v₀ v₁ ⁻¹' {0}ᶜ) (fun y hy => ρ₀.mapsTo_fibre u₀ e hy)
    fun y hy => ρ₁.mapsTo_fibre u₁ e hy
  have e₀ : (fstMap ρ₀ ρ₁).comp ((ρ₀.prod ρ₁).fibre u e) = (ρ₀.fibre u₀ e).comp (fstPart v₀ v₁) :=
    rfl
  have e₁ : (sndMap ρ₀ ρ₁).comp ((ρ₀.prod ρ₁).fibre u e) = (ρ₁.fibre u₁ e).comp (sndPart v₀ v₁) :=
    rfl
  rw [singularCochainMap_comm e₀, singularCochainMap_comm e₁] at h1
  have h₀ := singularCochainMap_mem_relativeCoboundaries (mapsTo_preimage (fstPart v₀ v₁) _)
    (ρ₀.map_thomCochain_sub_mem u₀ e)
  have h₁ := singularCochainMap_mem_relativeCoboundaries (mapsTo_preimage (sndPart v₀ v₁) _)
    (ρ₁.map_thomCochain_sub_mem u₁ e)
  rw [map_sub] at h₀ h₁
  have h2 := (h1.congr h₀ h₁ ho₀ (map_mem_relativeCocycles (mapsTo_preimage _ _)
    (map_mem_relativeCocycles (ρ₁.mapsTo_fibre u₁ e) ρ₁.thomCochain_mem)) hN).sub_mem hcup hS₀ hS₁
      (union_part v₀ v₁) (map_mem_relativeCocycles ((ρ₀.prod ρ₁).mapsTo_fibre u e) hχ).1 hκ.1
  have h3 := Submodule.sub_mem _ (Submodule.add_mem _ h2 hc)
    (Submodule.smul_mem _ c ((ρ₀.prod ρ₁).map_thomCochain_sub_mem u e))
  rwa [sub_add_sub_cancel, smul_sub, sub_sub_sub_cancel_right, ← map_smul, ← map_sub] at h3

/-- The Euler classes when the product of the Thom classes is a multiple of that of the sum. -/
theorem euler_mul {c : ℂ} (h : IsCup (fstNonzero ρ₀ ρ₁) (sndNonzero ρ₀ ρ₁)
      (singularCochainMap ℂ ℂ (2 * v₀) (fstMap ρ₀ ρ₁) ρ₀.thomCochain)
      (singularCochainMap ℂ ℂ (2 * v₁) (sndMap ρ₀ ρ₁) ρ₁.thomCochain)
      (c • (ρ₀.prod ρ₁).thomCochain)) :
    ρ₀.euler.map (ComplexCohomology.pullback .fst).toRingHom *
      ρ₁.euler.map (ComplexCohomology.pullback .snd).toRingHom =
        C (c • 1) * (ρ₀.prod ρ₁).euler := by
  let z := (ρ₀.prod ρ₁).borelZero
  have h1 := h.map z (mapsTo_empty _ _) (mapsTo_empty _ _)
  rw [IsCup, triadCoboundaries_self, ← mem_singularCoboundariesB_iff,
    singularCochainMap_comm (g' := ρ₀.borelZero) (f' := stillMap .fst)
      (by exact homotopyQuotient_ext fun _ => rfl),
    singularCochainMap_comm (g' := ρ₁.borelZero) (f' := stillMap .snd)
      (by exact homotopyQuotient_ext fun _ => rfl)] at h1
  obtain ⟨u, hu, hu'⟩ := exists_of_mul_of_mk (n := 2 * (v₀ + v₁)) (by omega)
    (singularCocycleMap ℂ ℂ (2 * v₀) (stillMap .fst) (singularCocycleMap ℂ ℂ (2 * v₀) ρ₀.borelZero
      ⟨ρ₀.thomCochain, ρ₀.thomCochain_mem.2⟩))
    (singularCocycleMap ℂ ℂ (2 * v₁) (stillMap .snd) (singularCocycleMap ℂ ℂ (2 * v₁) ρ₁.borelZero
      ⟨ρ₁.thomCochain, ρ₁.thomCochain_mem.2⟩))
  rw [euler, euler, ← toPolynomial_pullback_stillMap, ← toPolynomial_pullback_stillMap,
    ofPolynomial_toPolynomial, ofPolynomial_toPolynomial, ← map_mul]
  refine (congrArg (toPolynomial _) ((congrArg₂ (· * ·) (singularCohomologyRingMap_of _ _ _ _)
    (singularCohomologyRingMap_of _ _ _ _)).trans hu')).trans ?_
  rw [euler, ← toPolynomial_ofPolynomial (C (c • 1)), ← map_mul, ofPolynomial_C, map_smul, map_one,
    smul_mul_assoc, one_mul]
  refine congrArg (toPolynomial _) (Eq.trans (congrArg (ComplexCohomology.of _) ?_)
    (map_smul (ComplexCohomology.of _) c _))
  refine (singularCohomologyB.mk_eq_mk_iff (φ := c • singularCocycleMap ℂ ℂ (2 * (v₀ + v₁)) z
    ⟨(ρ₀.prod ρ₁).thomCochain, (ρ₀.prod ρ₁).thomCochain_mem.2⟩).2 ?_).symm
  rw [hu]
  exact h1

/-- The cohomology of a space which is not empty is not zero. -/
theorem complexCohomology_one_ne_zero {X : Type} [TopologicalSpace X] (x : X) :
    (1 : ComplexCohomology X) ≠ 0 := by
  intro h
  have h1 := congrArg (fun a : ComplexCohomology X => a 0) h
  have h2 := congrFun (congrArg (singularCohomologyZeroEquiv ℂ X ℂ)
    ((DirectSum.of_eq_same _ _).symm.trans h1)) (ZerothHomotopy.mk x)
  exact one_ne_zero h2

/-- **The Thom class of an external sum** is the product of the Thom classes. -/
theorem isCup_thomCochain : IsCup (fstNonzero ρ₀ ρ₁) (sndNonzero ρ₀ ρ₁)
    (singularCochainMap ℂ ℂ (2 * v₀) (fstMap ρ₀ ρ₁) ρ₀.thomCochain)
    (singularCochainMap ℂ ℂ (2 * v₁) (sndMap ρ₀ ρ₁) ρ₁.thomCochain) (ρ₀.prod ρ₁).thomCochain := by
  obtain ⟨c, hc⟩ := exists_isCup_smul v₀ v₁
  let F₀ := pointBundle (fun _ : Fin v₀ => 1) fun _ => one_pos
  let F₁ := pointBundle (fun _ : Fin v₁ => 1) fun _ => one_pos
  have h := euler_mul F₀.scaleAction F₁.scaleAction (hc _ _)
  rw [euler_scaleAction, euler_scaleAction, show (F₀.scaleAction.prod F₁.scaleAction).euler =
    (F₀.prod F₁).eulerOfRank from euler_scaleAction (F₀.prod F₁)] at h
  have h1 := eulerOfRank_mul (F₀.prod F₁) F₀ F₁ (f₁ := .fst) (f₂ := .snd) (φ₁ := .fst)
    (φ₂ := .snd) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x h h' => ⟨(F₀.prod F₁).proj x, Prod.ext (zero_proj_of_mem h) (zero_proj_of_mem h')⟩) rfl
    (by simp [Fin.prod_univ_add])
  have h2 := eq_of_mul_eulerOfRank (F₀.prod F₁) (h.symm.trans (h1.trans (one_mul _).symm))
  have h3 : c = 1 := by
    have h4 := C_injective (h2.trans C_1.symm)
    by_contra h5
    refine complexCohomology_one_ne_zero ((), ()) ((smul_eq_zero.1 ?_).resolve_left
      (sub_ne_zero.2 h5))
    rw [sub_smul, one_smul, h4, sub_self]
  have h4 := hc ρ₀ ρ₁
  rwa [h3, one_smul] at h4

end GromovWitten.Orbibundle.LinearAction
