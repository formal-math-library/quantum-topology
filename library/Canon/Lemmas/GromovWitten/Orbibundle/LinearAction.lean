/-
Actions of the multiplicative group on an orbibundle and their Thom classes.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.OriginCochain
import Canon.Lemmas.GromovWitten.Orbibundle.Pi
import Canon.Lemmas.GromovWitten.Orbibundle.QuotientAtlas
import Canon.Lemmas.GromovWitten.VirtualClass.CharacterPower

/-!
# Linear actions on orbibundles and Thom classes

The multiplicative group acts on the vectors of an orbibundle by linear maps of the fibres, over the
base.  The weights may have any sign.  Then the homotopy quotient is an orbibundle as well, and it
has a Thom class, which is determined by its restrictions to the fibres.

## Main definitions

* `GromovWitten.Orbibundle.LinearAction`: the actions.
* `GromovWitten.Orbibundle.LinearAction.thomCochain`: a cocycle of the Thom class, for all ranks.
* `GromovWitten.Orbibundle.LinearAction.pow`: the action of the scalars by their powers.

## Main results

* `GromovWitten.Orbibundle.LinearAction.map_thomCochain_sub_mem`: the Thom class restricts to the
  class of the origin.
* `GromovWitten.Orbibundle.LinearAction.mem_relativeCoboundaries_of_fibres`: a class that is zero on
  the fibres is zero.
* `GromovWitten.Orbibundle.LinearAction.powMap_thomCochain_sub_mem`: the Thom class for the powers.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- Maps from a homotopy quotient are determined by the points and sequences. -/
theorem homotopyQuotient_ext {P Y : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]
    [TopologicalSpace Y] {f g : C(HomotopyQuotient Unit P, Y)}
    (h : ∀ p : P × (Unit → NonzeroSeq), f (toHomotopyQuotient p) = g (toHomotopyQuotient p)) :
    f = g :=
  ContinuousMap.ext (Quotient.mk_surjective.forall.2 h)

namespace Orbibundle

variable {B : Type} [TopologicalSpace B] {D v : ℕ} {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}

/-- An **action of the multiplicative group** on the vectors of an orbibundle by linear maps of the
fibres. -/
structure LinearAction (E : Orbibundle chart w) where
  /-- The action. -/
  act : ℂˣ → E.Total → E.Total
  continuous_act : Continuous fun p : ℂˣ × E.Total => act p.1 p.2
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ s t x, act (s * t) x = act s (act t x)
  exists_linear : ∀ b, ∀ u ∈ (E.chartAt b).source, ∀ t, ∃ L : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ),
    ∀ y, act t ((E.chartAt b).toFun (u, y)) = (E.chartAt b).toFun (u, L y)

namespace LinearAction

variable {E : Orbibundle chart w} (ρ : LinearAction E)

/-- The total space with the action. -/
def Space (_ρ : LinearAction E) : Type :=
  E.Total

instance : TopologicalSpace ρ.Space :=
  inferInstanceAs (TopologicalSpace E.Total)

instance : MulAction (Unit → ℂˣ) ρ.Space where
  smul t x := ρ.act (t ()) x
  one_smul x := ρ.one_act x
  mul_smul s t x := ρ.mul_act (s ()) (t ()) x

instance : ContinuousSMul (Unit → ℂˣ) ρ.Space :=
  ⟨ρ.continuous_act.comp (f := fun p : (Unit → ℂˣ) × E.Total => (p.1 (), p.2)) (by fun_prop)⟩

/-- The scalars act over the base. -/
theorem proj_act (t : ℂˣ) (x : E.Total) : E.proj (ρ.act t x) = E.proj x := by
  obtain ⟨q, hq, hx⟩ := E.exists_mem_source x
  obtain ⟨L, hL⟩ := ρ.exists_linear _ q.1 hq.1 t
  rw [← hx, hL, (E.chartAt _).proj_apply _ hq.1, (E.chartAt _).proj_apply _ hq.1]

/-- The scalars fix the zero vectors. -/
theorem act_zero (t : ℂˣ) (b : B) : ρ.act t (E.zero b) = E.zero b := by
  obtain ⟨L, hL⟩ := ρ.exists_linear b 0 (E.chartAt b).zero_mem t
  have h := E.zero_apply b 0 (E.chartAt b).zero_mem
  rw [E.apply_zero] at h
  rw [h, hL, map_zero]

/-- The projection. -/
def proj : C(ρ.Space, B) :=
  E.proj

/-- The projection of the homotopy quotients. -/
def borelProj : C(HomotopyQuotient Unit ρ.Space, HomotopyQuotient Unit (Still B)) :=
  homotopyQuotientMap id (toStill ρ.proj) fun t x => ρ.proj_act (t ()) x

/-- The zero section of the homotopy quotients. -/
def borelZero : C(HomotopyQuotient Unit (Still B), HomotopyQuotient Unit ρ.Space) :=
  homotopyQuotientMap (P := Still B) (P' := ρ.Space) id E.zero fun t b => (ρ.act_zero (t ()) b).symm

/-- A class of the homotopy quotient is zero when its vector is zero. -/
theorem toHomotopyQuotient_mem_range (p : ρ.Space × (Unit → NonzeroSeq)) :
    toHomotopyQuotient p ∈ range ρ.borelZero ↔ p.1 ∈ range E.zero := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨b, e⟩, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hz.symm
    have h1 : ρ.act (t.1 ()) (E.zero b) = p.1 := congrArg Prod.fst ht
    exact ⟨b, (ρ.act_zero _ b).symm.trans h1⟩
  · rintro ⟨b, hb⟩
    exact ⟨toHomotopyQuotient (ι := Unit) (P := Still B) (b, p.2),
      congrArg (fun x => toHomotopyQuotient (ι := Unit) (P := ρ.Space) (x, p.2)) hb⟩

/-- The vectors over a point of a chart, with any sequence. -/
def fibre {b : B} (u : ↥(E.chartAt b).source) (e : Unit → NonzeroSeq) :
    C(Fin v → ℂ, HomotopyQuotient Unit ρ.Space) :=
  (toHomotopyQuotient (P := ρ.Space)).comp
    ⟨fun y => ((E.chartAt b).toFun (u.1, y), e), ((E.chartAt b).continuousOn.comp_continuous
      (by fun_prop) fun _ => ⟨u.2, mem_univ _⟩).prodMk continuous_const⟩

/-- The non-zero vectors are not in the zero section. -/
theorem mapsTo_fibre {b : B} (u : ↥(E.chartAt b).source) (e : Unit → NonzeroSeq) :
    MapsTo (ρ.fibre u e) ({0}ᶜ : Set (Fin v → ℂ)) (range ρ.borelZero)ᶜ := fun _ hy h =>
  hy ((E.toFun_mem_range_zero u.2).1 ((ρ.toHomotopyQuotient_mem_range _).1 h))

/-- In rank zero all vectors are zero. -/
theorem range_borelZero_of_rank_zero {w : Fin 0 → ℕ} {E : Orbibundle chart w}
    (ρ : LinearAction E) : range ρ.borelZero = univ :=
  eq_univ_of_forall fun z => by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    exact (ρ.toHomotopyQuotient_mem_range p).2 (E.mem_range_zero p.1)

/-! ### Powers of an action -/

/-- The action of the scalars by their powers. -/
def pow (n : ℤ) : LinearAction E where
  act t := ρ.act (t ^ n)
  continuous_act := ρ.continuous_act.comp (f := fun p : ℂˣ × E.Total => (p.1 ^ n, p.2))
    ((continuous_fst.zpow n).prodMk continuous_snd)
  one_act x := by rw [one_zpow, ρ.one_act]
  mul_act s t x := by rw [mul_zpow, ρ.mul_act]
  exists_linear b u hu t := ρ.exists_linear b u hu (t ^ n)

variable {n : ℤ} {ν : C(NonzeroSeq, NonzeroSeq)} (hν : ∀ (t : ℂˣ) v, ν (t • v) = t ^ n • ν v)

/-- The map from the homotopy quotient for the powers. -/
def powMap : C(HomotopyQuotient Unit (ρ.pow n).Space, HomotopyQuotient Unit ρ.Space) :=
  CharacterFrame.orbitSpaceLift (zpowGroupHom n)
    (⟨fun x => (x.1, fun _ => ν (x.2 ())), continuous_fst.prodMk (by fun_prop)⟩ :
      C((ρ.pow n).Space × (Unit → NonzeroSeq), ρ.Space × (Unit → NonzeroSeq)))
    fun t x => Prod.ext rfl (funext fun _ => hν (t.1 ()) (x.2 ()))

/-- Non-zero vectors go to non-zero vectors. -/
theorem mapsTo_powMap :
    MapsTo (ρ.powMap hν) (range (ρ.pow n).borelZero)ᶜ (range ρ.borelZero)ᶜ := by
  intro z hz h
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  exact hz (((ρ.pow n).toHomotopyQuotient_mem_range p).2
    ((ρ.toHomotopyQuotient_mem_range (p.1, fun _ => ν (p.2 ()))).1 h))

/-! ### The Thom class -/

variable [CompactSpace B] [Nonempty B]

section

variable {m : ℕ} {w : Fin (m + 1) → ℕ} {E : Orbibundle chart w} (ρ : LinearAction E)

/-- The atlas of the total space. -/
def spaceAtlas : OrbiAtlas ρ.proj (range E.zero)ᶜ m :=
  E.orbiAtlas

/-- The scalars act by linear maps. -/
theorem isLinearAction : ρ.spaceAtlas.IsLinearAction :=
  fun _ x hx t => ρ.exists_linear _ x hx (t ())

/-- The atlas of the homotopy quotient. -/
def atlas : OrbiAtlas ρ.borelProj (range ρ.borelZero)ᶜ m :=
  ρ.isLinearAction.quotientAtlas fun p => (ρ.toHomotopyQuotient_mem_range p).not

/-- The fibres are those of the atlas, up to linear maps. -/
theorem exists_fibre_eq {b : B} (u : ↥(E.chartAt b).source) (e : Unit → NonzeroSeq) :
    ∃ j, ∃ y : ↥(ρ.atlas.chart j).source, ∃ L : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ),
      ∀ v, ρ.fibre u e v = (ρ.atlas.chart j).fibre y (L v) := by
  obtain ⟨i, u', hu', hb⟩ := E.exists_cover.choose_spec ((chart b).toFun u.1)
  obtain ⟨A, hA⟩ := E.exists_linear b _ u.1 u.2 u' hu' hb.symm
  obtain ⟨j, y, hy, L, hL⟩ := ρ.isLinearAction.exists_toTotal_quotientAtlas
    (D' := (range ρ.borelZero)ᶜ) (fun p => (ρ.toHomotopyQuotient_mem_range p).not) (i := i) hu' e
  exact ⟨j, ⟨y, hy⟩, A.trans L, fun v => (congrArg (fun x => toHomotopyQuotient (ι := Unit)
    (P := ρ.Space) (x, e)) (hA v)).trans (hL (A v))⟩

end

/-- A cocycle of the **Thom class** of the homotopy quotient.  For the rank zero it is the constant
one. -/
def thomCochain : ∀ {v : ℕ} {w : Fin v → ℕ} {E : Orbibundle chart w} (ρ : LinearAction E),
    singularCochain (HomotopyQuotient Unit ρ.Space) ℂ (2 * v)
  | 0, _, _, _ => fun _ => 1
  | _ + 1, _, _, ρ => (ρ.atlas.thomClass ℂ).out.1

/-- The cocycle of the Thom class is a relative cocycle. -/
theorem thomCochain_mem : ∀ {v : ℕ} {w : Fin v → ℕ} {E : Orbibundle chart w} (ρ : LinearAction E),
    ρ.thomCochain ∈ relativeCocycles ℂ (HomotopyQuotient Unit ρ.Space) ℂ (range ρ.borelZero)ᶜ
      (2 * v)
  | 0, _, _, ρ => functionCochain_one_mem_relativeCocycles ℂ
      (compl_empty_iff.2 ρ.range_borelZero_of_rank_zero)
  | _ + 1, _, _, ρ => (ρ.atlas.thomClass ℂ).out.2

/-- **The Thom class restricts to the class of the origin** on the fibres. -/
theorem map_thomCochain_sub_mem : ∀ {v : ℕ} {w : Fin v → ℕ} {E : Orbibundle chart w}
    (ρ : LinearAction E) {b : B} (u : ↥(E.chartAt b).source) (e : Unit → NonzeroSeq),
    singularCochainMap ℂ ℂ (2 * v) (ρ.fibre u e) ρ.thomCochain - originCochain v ∈
      relativeCoboundaries ℂ (Fin v → ℂ) ℂ ({0}ᶜ : Set (Fin v → ℂ)) (2 * v)
  | 0, _, _, _, _, _, _ => mem_of_eq_of_mem (sub_self _) (Submodule.zero_mem _)
  | m + 1, _, _, ρ, _, u, e => by
    refine (relativeCohomology.mk_eq_mk_iff (relativeCocycleMap ℂ ℂ (2 * (m + 1)) (ρ.fibre u e)
      (ρ.mapsTo_fibre u e) (ρ.atlas.thomClass ℂ).out) (originClass ℂ m).out).1 ?_
    obtain ⟨j, y, L, hL⟩ := ρ.exists_fibre_eq u e
    refine (relativeCohomology.map_mk ..).symm.trans ((congrArg _ (Quotient.out_eq _)).trans
      (Eq.trans ?_ (Quotient.out_eq _).symm))
    exact (ρ.atlas.map_thomClass_of_fibre (i := j) (x := y) (π := .id _) (L := L) L.injective hL
      (ρ.mapsTo_fibre u e) (mapsTo_id _)).trans
        (LinearMap.congr_fun (relativeCohomology.map_id ..) _)

/-- **A class that is zero on the fibres is zero.** -/
theorem mem_relativeCoboundaries_of_fibres : ∀ {v : ℕ} {w : Fin v → ℕ} {E : Orbibundle chart w}
    (ρ : LinearAction E) {φ : singularCochain (HomotopyQuotient Unit ρ.Space) ℂ (2 * v)}
    (_ : φ ∈ relativeCocycles ℂ (HomotopyQuotient Unit ρ.Space) ℂ (range ρ.borelZero)ᶜ (2 * v))
    (_ : ∀ (b : B) (u : ↥(E.chartAt b).source) e,
      singularCochainMap ℂ ℂ (2 * v) (ρ.fibre u e) φ ∈
        relativeCoboundaries ℂ (Fin v → ℂ) ℂ ({0}ᶜ : Set (Fin v → ℂ)) (2 * v)),
    φ ∈ relativeCoboundaries ℂ (HomotopyQuotient Unit ρ.Space) ℂ (range ρ.borelZero)ᶜ (2 * v)
  | 0, _, E, ρ, φ, _, h => by
    refine mem_of_eq_of_mem (funext fun σ => ?_) (Submodule.zero_mem _)
    obtain ⟨z, rfl⟩ := SingularSimplex.exists_vertexAt σ
    obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨q, hq, hx⟩ := E.exists_mem_source x
    have h1 : _ = (0 : singularCochain (Fin 0 → ℂ) ℂ 0) := h _ ⟨q.1, hq.1⟩ e
    exact (congrArg (fun x => φ (SingularSimplex.vertexAt (toHomotopyQuotient (ι := Unit)
      (P := ρ.Space) (x, e)))) hx).symm.trans (congrFun h1 (SingularSimplex.vertexAt q.2))
  | m + 1, _, _, ρ, φ, hφ, h => by
    refine (relativeCohomology.mk_eq_zero_iff ⟨φ, hφ⟩).1 ?_
    refine add_eq_right.1 (ρ.atlas.eq_thomClass (u := _ + ρ.atlas.thomClass ℂ) fun i x => ?_)
    rw [map_add, ρ.atlas.map_fibre_thomClass, add_eq_right]
    exact (relativeCohomology.map_mk ..).trans ((relativeCohomology.mk_eq_zero_iff _).2
      (h _ ⟨x.1.1, x.2.1⟩ fun _ => hyperplaneSeq x.1.2))

/-- **The Thom class for the powers** is the pull-back of the Thom class. -/
theorem powMap_thomCochain_sub_mem :
    singularCochainMap ℂ ℂ (2 * v) (ρ.powMap hν) ρ.thomCochain - (ρ.pow n).thomCochain ∈
      relativeCoboundaries ℂ (HomotopyQuotient Unit (ρ.pow n).Space) ℂ
        (range (ρ.pow n).borelZero)ᶜ (2 * v) := by
  refine (ρ.pow n).mem_relativeCoboundaries_of_fibres (Submodule.sub_mem _ (relativeCocycleMap ℂ ℂ
    _ (ρ.powMap hν) (ρ.mapsTo_powMap hν) ⟨_, ρ.thomCochain_mem⟩).2 (ρ.pow n).thomCochain_mem)
      fun b u e => ?_
  have h := Submodule.sub_mem _ (ρ.map_thomCochain_sub_mem u fun _ => ν (e ()))
    ((ρ.pow n).map_thomCochain_sub_mem u e)
  rw [sub_sub_sub_cancel_right] at h
  rw [map_sub]
  exact h

end LinearAction

end Orbibundle

end GromovWitten
