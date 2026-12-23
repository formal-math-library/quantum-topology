/-
Euler classes of equivariant maps for linear actions of the multiplicative group.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.LinearAction
import Canon.Lemmas.GromovWitten.Orbibundle.MapEuler
import Canon.Lemmas.GromovWitten.Orbibundle.Multiple
import Canon.Lemmas.GromovWitten.VirtualClass.ParameterValue

/-!
# Euler classes for linear actions

Let the multiplicative group act by linear maps on two orbibundles over the same compact space, and
let `H` be an equivariant map from one to the other which is zero on the zero section alone.  The
Thom class of the second orbibundle pulls back to the product of one polynomial over the cohomology
of the base and the Thom class of the first.  This polynomial is the Euler class of `H`.

## Main definitions

* `GromovWitten.Orbibundle.IsActionEuler`: the Euler class of an equivariant map.
* `GromovWitten.Orbibundle.scaleAction`: the action of the scalars.

## Main results

* `GromovWitten.Orbibundle.existsUnique_isActionEuler`: there is exactly one.
* `GromovWitten.Orbibundle.IsActionEuler.pow`: the Euler class for the powers of the scalars.
* `GromovWitten.Orbibundle.IsMapEuler.isActionEuler`: for the action of the scalars it is
  `GromovWitten.Orbibundle.IsMapEuler`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- **Polynomials along a power of the group**: the parameter is multiplied by the exponent. -/
theorem toPolynomial_pullback_powerMap {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    {n : ℤ} {ν : C(NonzeroSeq, NonzeroSeq)} {g : C(B', B)}
    {hν : ∀ (t : ℂˣ) v, ν (t • v) = t ^ n • ν v}
    (h : singularCohomologyB.map ℂ ℂ 2 (seqLineMap hν) seqClass = (n : ℂ) • seqClass)
    (a : (ComplexCohomology B)[X]) :
    toPolynomial B' (ComplexCohomology.pullback (powerMap g hν) (ofPolynomial B a)) =
      stretch B' n (a.map (ComplexCohomology.pullback g).toRingHom) := by
  refine DFunLike.congr_fun (Polynomial.ringHom_ext'
    (f := ((toPolynomial B').toRingHom.comp
      (ComplexCohomology.pullback (powerMap g hν)).toRingHom).comp (ofPolynomial B))
    (g := (stretch B' n).comp (mapRingHom (ComplexCohomology.pullback g).toRingHom))
    (RingHom.ext fun b => ?_) ?_) a
  · change toPolynomial B' (ComplexCohomology.pullback _ (ofPolynomial B (C b))) =
      stretch B' n ((C b).map _)
    rw [map_C, ofPolynomial_C, pullback_pullback, toBase_comp_powerMap, ← pullback_pullback,
      ← ofPolynomial_C, toPolynomial_ofPolynomial]
    exact (eval₂_C _ _).symm
  · change toPolynomial B' (ComplexCohomology.pullback _ (ofPolynomial B X)) =
      stretch B' n (X.map _)
    rw [map_X, ofPolynomial_X, pullback_powerMap_parameter h]
    refine Eq.trans (Eq.trans (congrArg (toPolynomial B') ?_)
      (toPolynomial_ofPolynomial (C ((n : ℂ) • 1) * X))) (eval₂_X _ _).symm
    rw [map_mul, ofPolynomial_C, ofPolynomial_X, map_smul, map_one, smul_mul_assoc, one_mul]

/-- The map of the homotopy quotients for the trivial actions. -/
def stillMap {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] (g : C(B', B)) :
    C(HomotopyQuotient Unit (Still B'), HomotopyQuotient Unit (Still B)) :=
  homotopyQuotientMap (P := Still B') (P' := Still B) id g fun _ _ => rfl

/-- **Polynomials are natural.** -/
theorem toPolynomial_pullback_stillMap {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (g : C(B', B)) (a : (ComplexCohomology B)[X]) :
    toPolynomial B' (ComplexCohomology.pullback (stillMap g) (ofPolynomial B a)) =
      a.map (ComplexCohomology.pullback g).toRingHom := by
  rw [← Orbibundle.borelPullback_ofStill]
  refine (congrArg _ (pullback_borelPullback (p := Orbibundle.ofStill B) _
    (p' := Orbibundle.ofStill B') (fun _ _ => rfl) g g _ (fun _ => rfl) a)).trans ?_
  rw [Orbibundle.borelPullback_ofStill, toPolynomial_ofPolynomial]

namespace Orbibundle

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B] {D D' v f : ℕ}
  {chart : B → OrbifoldChart D B} {chart' : B → OrbifoldChart D' B} {w : Fin v → ℕ}
  {w' : Fin f → ℕ}

/-! ### The Thom isomorphism -/

namespace LinearAction

omit [CompactSpace B] [Nonempty B] in
/-- The zero section is a section. -/
theorem borelProj_comp_borelZero {E : Orbibundle chart w} (ρ : LinearAction E) :
    ρ.borelProj.comp ρ.borelZero = .id _ :=
  homotopyQuotient_ext fun p => congrArg (fun b => toHomotopyQuotient (ι := Unit) (P := Still B)
    (b, p.2)) (E.proj_zero p.1)

/-- **The Thom isomorphism**: the product with the Thom class is injective. -/
theorem mem_singularCoboundaries_of_cup : ∀ {v : ℕ} {w : Fin v → ℕ} {E : Orbibundle chart w}
    (ρ : LinearAction E) {k : ℕ} {c : singularCochain (HomotopyQuotient Unit (Still B)) ℂ (2 * k)}
    (_ : c ∈ singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * k))
    (_ : k + v = f) (_ : cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * v) (2 * f)
        (singularCochainMap ℂ ℂ (2 * k) ρ.borelProj c) ρ.thomCochain ∈
      relativeCoboundaries ℂ (HomotopyQuotient Unit ρ.Space) ℂ (range ρ.borelZero)ᶜ (2 * f)),
    c ∈ singularCoboundariesB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * k)
  | 0, _, _, ρ, k, c, hc, hk, h => by
    obtain rfl : k = f := hk
    have h1 := singularCochainMap_mem_singularCoboundaries ρ.borelZero h
    rwa [show cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * 0) (2 * k)
        (singularCochainMap ℂ ℂ (2 * k) ρ.borelProj c) ρ.thomCochain =
          singularCochainMap ℂ ℂ (2 * k) ρ.borelProj c from funext fun s =>
        (cochainCup_const_right (LinearMap.mul ℂ ℂ) (2 * k) _ 1 s).trans (mul_one _),
      ← LinearMap.comp_apply, ← singularCochainMap_comp, ρ.borelProj_comp_borelZero,
      singularCochainMap_id] at h1
  | m + 1, _, _, ρ, k, c, hc, hk, h => by
    obtain ⟨N, hN⟩ : ∃ N, N = 2 * f := ⟨_, rfl⟩
    rw [← hN] at h
    obtain rfl : N = 2 * k + (2 * m + 1) + 1 := by omega
    obtain ⟨b, hb, hb'⟩ := mem_relativeCoboundaries_succ_iff.1 h
    exact (ρ.atlas.hasThomIso (ρ.atlas.thomClass ℂ).out (Quotient.out_eq _)).mem_of_eq rfl
      (LinearMap.mem_ker.1 hc) ⟨b, hb⟩ hb'.symm

/-- **The Thom isomorphism**: every relative class is a product with the Thom class. -/
theorem exists_cup : ∀ {v : ℕ} {w : Fin v → ℕ} {E : Orbibundle chart w} (ρ : LinearAction E)
    {k n : ℕ} (_ : k + 2 * v = n) {χ : singularCochain (HomotopyQuotient Unit ρ.Space) ℂ n}
    (_ : χ ∈ relativeCocycles ℂ (HomotopyQuotient Unit ρ.Space) ℂ (range ρ.borelZero)ᶜ n),
    ∃ c : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ k,
      χ - cochainCupAux (LinearMap.mul ℂ ℂ) k (2 * v) n
        (singularCochainMap ℂ ℂ k ρ.borelProj c.1) ρ.thomCochain ∈
          relativeCoboundaries ℂ (HomotopyQuotient Unit ρ.Space) ℂ (range ρ.borelZero)ᶜ n
  | 0, _, E, ρ, k, n, hk, χ, hχ => by
    obtain rfl : k = n := hk
    refine ⟨singularCocycleMap ℂ ℂ k ρ.borelZero ⟨χ, hχ.2⟩,
      mem_of_eq_of_mem (sub_eq_zero.2 (Eq.symm ?_)) (Submodule.zero_mem _)⟩
    refine (funext fun s => (cochainCup_const_right (LinearMap.mul ℂ ℂ) k _ 1 s).trans
      (mul_one _)).trans ?_
    refine (singularCochainMap_comm (f' := .id _) (g' := .id _) (ContinuousMap.ext fun z => ?_)
      χ).trans (by rw [singularCochainMap_id]; rfl)
    obtain ⟨z, rfl⟩ := eq_univ_iff_forall.1 ρ.range_borelZero_of_rank_zero z
    exact congrArg ρ.borelZero (DFunLike.congr_fun ρ.borelProj_comp_borelZero z)
  | m + 1, _, _, ρ, k, n, hk, χ, hχ => by
    obtain rfl : n = k + (2 * m + 1) + 1 := by omega
    obtain ⟨c, e, hc, he⟩ := (ρ.atlas.hasThomIso (ρ.atlas.thomClass ℂ).out
      (Quotient.out_eq _)).exists_of_eq (n := k) rfl ⟨χ, hχ.1⟩ hχ.2
    exact ⟨⟨c.1, hc⟩, mem_relativeCoboundaries_succ_iff.2 ⟨e.1, e.2, eq_sub_of_add_eq' he.symm⟩⟩

end LinearAction

/-! ### The Euler class of a map -/

variable {E : Orbibundle chart w} {F : Orbibundle chart' w'}

/-- The polynomial `a` is the **Euler class of the map** `H`, which is equivariant for two linear
actions and zero on the zero section alone: the Thom class of the target pulls back to the product
of `a` and the Thom class of the source. -/
def IsActionEuler (ρ : LinearAction E) (σ : LinearAction F) (H : C(E.Total, F.Total))
    (a : (ComplexCohomology B)[X]) : Prop :=
  (∀ x, H x ∈ range F.zero → x ∈ range E.zero) ∧ ∃ hs : ∀ t x, H (ρ.act t x) = σ.act t (H x),
    IsMultiple ρ.borelProj (range ρ.borelZero)ᶜ a ρ.thomCochain (singularCochainMap ℂ ℂ (2 * f)
      (homotopyQuotientMap (P := ρ.Space) (P' := σ.Space) id H fun t x => hs (t ()) x)
        σ.thomCochain)

omit [CompactSpace B] [Nonempty B] in
/-- An equivariant map which is zero on the zero section alone respects the non-zero vectors. -/
theorem mapsTo_compl_borelZero {ρ : LinearAction E} {σ : LinearAction F} {H : C(E.Total, F.Total)}
    (h0 : ∀ x, H x ∈ range F.zero → x ∈ range E.zero)
    (hs : ∀ t x, H (ρ.act t x) = σ.act t (H x)) :
    MapsTo (homotopyQuotientMap (P := ρ.Space) (P' := σ.Space) id H fun t x => hs (t ()) x)
      (range ρ.borelZero)ᶜ (range σ.borelZero)ᶜ := by
  intro z hz h
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  exact hz ((ρ.toHomotopyQuotient_mem_range p).2
    (h0 p.1 ((σ.toHomotopyQuotient_mem_range (H p.1, p.2)).1 h)))

variable {ρ : LinearAction E} {σ : LinearAction F} {H : C(E.Total, F.Total)}
  {a b : (ComplexCohomology B)[X]}

/-- There is at most one Euler class. -/
theorem IsActionEuler.unique (h : IsActionEuler ρ σ H a) (h' : IsActionEuler ρ σ H b) : a = b := by
  obtain ⟨-, hs, k, c, hk, rfl, h⟩ := h
  obtain ⟨-, _, k', c', hk', rfl, h'⟩ := h'
  obtain rfl : k = k' := by omega
  refine congrArg (fun x => toPolynomial B (ComplexCohomology.of _ x))
    (singularCohomologyB.mk_eq_mk_iff.2 (ρ.mem_singularCoboundaries_of_cup
      (Submodule.sub_mem _ c.2 c'.2) hk ?_))
  have h1 := Submodule.sub_mem _ h' h
  rwa [sub_sub_sub_cancel_left, ← LinearMap.sub_apply, ← map_sub, ← map_sub] at h1

/-- **There is exactly one Euler class** of an equivariant map which is zero on the zero section
alone. -/
theorem existsUnique_isActionEuler (hvf : v ≤ f) (hs : ∀ t x, H (ρ.act t x) = σ.act t (H x))
    (h0 : ∀ x, H x ∈ range F.zero → x ∈ range E.zero) : ∃! a, IsActionEuler ρ σ H a := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hvf
  obtain ⟨c, hc⟩ := ρ.exists_cup (k := 2 * k) (n := 2 * f) (by omega)
    (map_mem_relativeCocycles (mapsTo_compl_borelZero h0 hs) σ.thomCochain_mem)
  have h : IsActionEuler ρ σ H _ := ⟨h0, hs, k, c, hk.symm, rfl, hc⟩
  exact ⟨_, h, fun _ hb => hb.unique h⟩

/-- **The Euler class for the powers of the scalars.** -/
theorem IsActionEuler.pow (h : IsActionEuler ρ σ H a) (n : ℤ) :
    IsActionEuler (ρ.pow n) (σ.pow n) H (stretch B n a) := by
  obtain ⟨h0, hs, h⟩ := h
  obtain ⟨ν, hν, hc⟩ := exists_seqPow n
  have hs' : ∀ t x, H ((ρ.pow n).act t x) = (σ.pow n).act t (H x) := fun t x => hs (t ^ n) x
  refine ⟨h0, hs', ?_⟩
  have h1 := h.map (ρ.powMap hν) (ρ.mapsTo_powMap hν) (π' := (ρ.pow n).borelProj)
    (g := powerMap (.id B) hν) (homotopyQuotient_ext fun _ => rfl)
  rw [toPolynomial_pullback_powerMap hc, show (ComplexCohomology.pullback (.id B)).toRingHom =
    .id _ from congrArg AlgHom.toRingHom (singularCohomologyRingMap_id ..), Polynomial.map_id] at h1
  refine h1.congr (ρ.powMap_thomCochain_sub_mem hν) ?_
  have h2 := singularCochainMap_mem_relativeCoboundaries (mapsTo_compl_borelZero h0 hs')
    (σ.powMap_thomCochain_sub_mem hν)
  rw [map_sub] at h2
  exact mem_of_eq_of_mem (congrArg (· - _) (singularCochainMap_comm (f := ρ.powMap hν)
    (by exact homotopyQuotient_ext fun _ => rfl) _)) h2

/-! ### The scalars -/

omit [CompactSpace B] [Nonempty B] in
variable (E) in
/-- The action of the scalars. -/
def scaleAction : LinearAction E where
  act t := E.scale t
  continuous_act := E.continuous_scale.comp (f := fun p : ℂˣ × E.Total => ((p.1 : ℂ), p.2))
    ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd)
  one_act := E.one_scale
  mul_act s t := E.mul_scale s t
  exists_linear b u hu t := ⟨.piCongrRight fun i => .unitsEquivAut ℂ (t ^ w i), fun y =>
    (E.scale_apply b u hu t y).trans (congrArg (fun y => (E.chartAt b).toFun (u, y))
      (funext fun i => by simp [weightScale, mul_comm]))⟩

/-- The Thom classes for the action of the scalars agree. -/
theorem thomCochain_sub_mem : ∀ {v : ℕ} {w : Fin v → ℕ} (E : Orbibundle chart w),
    (show singularCochain (HomotopyQuotient Unit E.scaleAction.Space) ℂ (2 * v) from
      E.thomCochain) - E.scaleAction.thomCochain ∈ relativeCoboundaries ℂ
        (HomotopyQuotient Unit E.scaleAction.Space) ℂ (range E.scaleAction.borelZero)ᶜ (2 * v)
  | 0, _, _ => mem_of_eq_of_mem (sub_self _) (Submodule.zero_mem _)
  | m + 1, _, E => by
    refine (relativeCohomology.mk_eq_mk_iff E.borelThom (E.scaleAction.atlas.thomClass ℂ).out).1
      ((Quotient.out_eq _).trans (Eq.trans ?_ (Quotient.out_eq _).symm))
    exact E.scaleAction.atlas.eq_thomClass fun i x => E.borelAtlas.map_fibre_thomClass ℂ i x

/-- The **Euler class** for a linear action: the pull-back of the Thom class along the zero
section. -/
def LinearAction.euler (ρ : LinearAction E) : (ComplexCohomology B)[X] :=
  toPolynomial B (ComplexCohomology.of (2 * v) (Submodule.Quotient.mk
    (singularCocycleMap ℂ ℂ (2 * v) ρ.borelZero ⟨ρ.thomCochain, ρ.thomCochain_mem.2⟩)))

/-- The Euler class for the scalars. -/
theorem euler_scaleAction (E : Orbibundle chart w) : E.scaleAction.euler = E.eulerOfRank := by
  rw [← toPolynomial_thomCochain]
  refine congrArg (fun x => toPolynomial B (ComplexCohomology.of (2 * v) x))
    (singularCohomologyB.mk_eq_mk_iff.2 ?_).symm
  have h := singularCochainMap_mem_singularCoboundaries E.scaleAction.borelZero
    E.thomCochain_sub_mem
  rw [map_sub] at h
  exact h

/-- **The Euler class of an equivariant map** is that for the action of the scalars. -/
theorem IsMapEuler.isActionEuler {H : C(E.Total, F.Total)} {a : (ComplexCohomology B)[X]}
    (h : IsMapEuler E F H a) (h0 : ∀ x, H x ∈ range F.zero → x ∈ range E.zero) :
    IsActionEuler E.scaleAction F.scaleAction H a := by
  obtain ⟨hs, h⟩ := h
  have hs' : ∀ t x, H (E.scaleAction.act t x) = F.scaleAction.act t (H x) := fun t x => hs t x
  refine ⟨h0, hs', ?_⟩
  have h1 : IsMultiple E.scaleAction.borelProj (range E.scaleAction.borelZero)ᶜ a E.thomCochain
    (singularCochainMap ℂ ℂ (2 * f) (homotopyQuotientMap (P := E.scaleAction.Space)
      (P' := F.scaleAction.Space) id H fun t x => hs' (t ()) x) F.thomCochain) := h
  have h2 := singularCochainMap_mem_relativeCoboundaries (mapsTo_compl_borelZero h0 hs')
    F.thomCochain_sub_mem
  rw [map_sub] at h2
  exact h1.congr E.thomCochain_sub_mem h2

end Orbibundle

end GromovWitten
