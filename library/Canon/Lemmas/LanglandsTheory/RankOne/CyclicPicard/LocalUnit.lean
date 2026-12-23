import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Scalars
import Mathlib.RingTheory.Ideal.Operations

/-!
# Invertible connective complexes are locally free of rank one

Let `M` and `N` be complexes of free `k`-modules without homology in negative degrees whose
tensor product is `k`.  The element `1` is a combination of products of cycles of degree zero, so
at each prime two of them multiply to a function outside it, and then `M` is, up to homotopy,
`k` where this function is inverted.

See more: Lurie, *Higher algebra*, Section 7.2.2.

## Main definitions and results

* `LanglandsTheory.RankOne.CyclicPicard.IsLocallyUnit M`: near each prime `M` is the unit.
* `LanglandsTheory.RankOne.CyclicPicard.isLocallyUnit_of_iso_tensor`: invertible connective
  complexes have this property.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat InfinityCat.Operators DerivedGeometry
open DerivedGeometry.DGModule (homClass homCycleOfHom)

noncomputable section

namespace LanglandsTheory.RankOne.CyclicPicard

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- The algebra, as a module over itself. -/
abbrev unitComplex : SemifreeModule R.1.obj :=
  SemifreeModule.unit R.1.obj


variable (R) in
/-- The algebra in the homotopy category of its modules. -/
abbrev unitColour [Algebra ℚ k] : HomotopyMod R :=
  moduleColour R (unitComplex R)

variable (hR : ∀ n ≠ 0, R.1.obj.deg n = ⊥)

include hR in
/-- An element of a degree other than zero of a discrete algebra vanishes. -/
theorem eq_zero_of_mem_deg {n : ℤ} (hn : n ≠ 0) {x : R.1.obj.carrier} (hx : x ∈ R.1.obj.deg n) :
    x = 0 :=
  (Submodule.mem_bot k).1 (hR n hn ▸ hx)

include hR in
/-- All elements of a discrete algebra are cycles of degree zero. -/
theorem mem_zeroCycles (x : R.1.obj.carrier) : x ∈ CommDGAlgCat.zeroCycles R.1 := by
  classical
  induction x using DirectSum.Decomposition.inductionOn R.1.obj.deg with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | @homogeneous n x =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨x.2, eq_zero_of_mem_deg hR (by decide) (R.1.obj.d_mem x.2)⟩
    · rw [eq_zero_of_mem_deg hR hn x.2]
      exact zero_mem _

/-- An element of a discrete algebra, as a cycle of degree zero. -/
def groundCycle : R.1.obj.carrier →+* CommDGAlgCat.zeroCycles R.1 where
  toFun c := ⟨c, mem_zeroCycles hR c⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

include hR in
/-- A discrete algebra is its own `H₀`. -/
theorem bijective_toZeroHomology :
    Function.Bijective (CommDGAlgCat.toZeroHomology R.1) := by
  refine ⟨fun a b h => ?_, Ideal.Quotient.mk_surjective⟩
  obtain ⟨y, hy, e⟩ := Ideal.Quotient.eq.1 h
  rw [eq_zero_of_mem_deg hR one_ne_zero hy, map_zero] at e
  exact Subtype.ext (sub_eq_zero.1 e.symm)

include hR in
/-- An element of a degree in which there are no generators vanishes. -/
theorem eq_zero_of_forall_degree_ne {M : SemifreeModule R.1.obj} {n : ℤ}
    {x : M.basis →₀ R.1.obj.carrier} (hx : x ∈ M.degSubgroup n) (h : ∀ i, M.degree i ≠ n) :
    x = 0 :=
  Finsupp.ext fun i => eq_zero_of_mem_deg hR (sub_ne_zero.2 (h i).symm) (hx i)

include hR in
/-- Only generators of the degree of an element occur in it. -/
theorem degree_eq_of_apply_ne_zero {M : SemifreeModule R.1.obj} {n : ℤ}
    {x : M.basis →₀ R.1.obj.carrier} (hx : x ∈ M.degSubgroup n) {i : M.basis} (hi : x i ≠ 0) :
    M.degree i = n :=
  not_not.1 fun h => hi (eq_zero_of_mem_deg hR (sub_ne_zero.2 (Ne.symm h)) (hx i))

theorem unit_gen_mem_cycles : ((unitComplex R).gen PUnit.unit).val ∈ (unitComplex
    R).toDGModule.cycles 0 :=
  ⟨((unitComplex R).gen PUnit.unit).mem, ((unitComplex R).d_gen PUnit.unit).trans rfl⟩

/-- The coefficient of an element of the unit. -/
def coeff : (unitComplex R).toDGModule.carrier →+ R.1.obj.carrier :=
  (Finsupp.applyAddHom PUnit.unit : (PUnit.{u + 1} →₀ R.1.obj.carrier) →+ R.1.obj.carrier)

theorem coeff_smul (c : R.1.obj.carrier) (x : (unitComplex R).toDGModule.carrier) :
    coeff (c • x) = c * coeff x :=
  rfl

theorem coeff_gen : coeff ((unitComplex R).gen PUnit.unit).val = (1 : R.1.obj.carrier) :=
  Finsupp.single_eq_same

theorem eq_coeff_smul_gen (x : (unitComplex R).toDGModule.carrier) :
    x = coeff x • ((unitComplex R).gen PUnit.unit).val :=
  Finsupp.ext fun (i : PUnit.{u + 1}) => by
    obtain rfl : i = PUnit.unit := Subsingleton.elim _ _
    exact ((coeff_smul _ _).trans ((congrArg (_ * ·) coeff_gen).trans (mul_one _))).symm

/-- A cycle of degree zero is the value of a map from the unit. -/
theorem exists_hom_of_cycle {M : SemifreeModule R.1.obj} {x : M.toDGModule.carrier}
    (hx : x ∈ M.toDGModule.cycles 0) :
    ∃ f : (unitComplex R).toDGModule ⟶ M.toDGModule, f.toLinearMap ((unitComplex R).gen
        PUnit.unit).val = x :=
  ⟨(unitComplex R).lift (fun _ => x) (fun _ => hx.1) fun _ => hx.2.trans (map_zero _).symm,
    (unitComplex R).lift_gen _ _ _ _⟩

variable [Algebra ℚ k]

/-- Chain maps with one class differ by boundaries on cycles. -/
theorem sub_mem_boundaries_of_colour_eq {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {P Q : SemifreeModule R.1.obj} {f g : P.toDGModule ⟶ Q.toDGModule}
    (h : chainColourHom (R := R) f = chainColourHom g) {n : ℤ} {x : P.toDGModule.carrier}
    (hx : x ∈ P.toDGModule.cycles n) :
    f.toLinearMap x - g.toLinearMap x ∈ Q.toDGModule.boundaries n := by
  obtain ⟨s, hs, e⟩ := AddSubgroup.mem_map.1 (AddSubgroup.mem_addSubgroupOf.1
    (QuotientAddGroup.eq_iff_sub_mem.1 ((chainColourHom_eq_iff f g).1 h)))
  refine ⟨s x, by simpa using hs.1 hx.1, ?_⟩
  have e' := DFunLike.congr_fun e x
  rw [DGModule.homD_apply, show P.toDGModule.d x = 0 from hx.2, map_zero, smul_zero, sub_zero] at e'
  exact e'

include hR in
/-- The unit has no boundaries in degree zero, so its endomorphisms are told apart at the
generator. -/
theorem apply_gen_eq_of_colour_eq {f g : (unitComplex R).toDGModule ⟶ (unitComplex R).toDGModule}
    (h : chainColourHom (R := R) f = chainColourHom g) :
    f.toLinearMap ((unitComplex R).gen PUnit.unit).val = g.toLinearMap ((unitComplex R).gen
        PUnit.unit).val := by
  obtain ⟨y, hy, e⟩ := sub_mem_boundaries_of_colour_eq h unit_gen_mem_cycles
  refine sub_eq_zero.1 (e.symm.trans ?_)
  rw [show y = 0 from eq_zero_of_forall_degree_ne hR hy fun _ => (show (0 : ℤ) ≠ 0 + 1 by decide),
      map_zero]

include hR in
/-- Every endomorphism of the unit is a scalar. -/
theorem exists_eq_scalar (f : unitColour R ⟶ unitColour R) : ∃ a, f = scalar (unitComplex R) a := by
  obtain ⟨g, rfl⟩ := exists_chainColourHom_eq f
  refine ⟨groundCycle hR (coeff (g.toLinearMap ((unitComplex R).gen PUnit.unit).val)), congrArg _
      ?_⟩
  exact SemifreeModule.hom_ext _ fun i => eq_coeff_smul_gen _

include hR in
/-- Scalars of the unit are told apart. -/
theorem scalar_injective {a b : CommDGAlgCat.zeroCycles R.1}
    (h : scalar (unitComplex R) a = scalar (unitComplex R) b) : a = b := by
  have := congrArg coeff (apply_gen_eq_of_colour_eq hR h)
  rw [scalarMap_apply, scalarMap_apply, coeff_smul, coeff_smul, coeff_gen, mul_one, mul_one] at this
  exact Subtype.ext this

/-- The identity of a connective complex kills negative degrees up to homotopy. -/
theorem exists_truncated_id {M : SemifreeModule R.1.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m) :
    ∃ S : M.toDGModule ⟶ M.toDGModule, chainColourHom (R := R) S = 𝟙 _ ∧
      ∀ m < 0, ∀ x ∈ M.toDGModule.deg m, S.toLinearMap x = 0 := by
  obtain ⟨s, hs, hb, hkill⟩ :=
    SemifreeModule.exists_truncation (M := M) (IsSemifree.deg_eq_bot R.2) hM
  obtain ⟨S, hS⟩ := exists_homCycleOfHom_eq (R := R) (P := M) (Q := M) ⟨s, hs⟩
  refine ⟨S, Eq.trans ((chainColourHom_eq_iff S (𝟙 _)).2 ?_) (chainColourHom_id M),
    fun m hm x hx => (DFunLike.congr_fun (congrArg Subtype.val hS) x).trans (hkill m hm x hx)⟩
  refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_ : (QuotientAddGroup.mk (homCycleOfHom S) :
    DGModule.homHomology M.toDGModule M.toDGModule 0) = QuotientAddGroup.mk _)
  rw [hS]
  refine AddSubgroup.mem_addSubgroupOf.2 ?_
  have := neg_mem hb
  rwa [neg_sub] at this

/-- The unit is the unit of the homotopy category. -/
theorem nonempty_unit_iso : Nonempty (unitColour R ≅ 𝟙_ (HomotopyMod R)) := by
  let z := moduleObject R (unitComplex R)
  obtain ⟨i⟩ := nonempty_iso_unit_of_isTensorOf (C := modTensorCategory R)
    ((congrArg (fun v => InfinityCat.IsTensorOf (modTensorCategory R).proj v z.1)
      (funext fun i => i.elim0)).mp
      ((isUnitVertex_unitObject R : IsUnitVertex (modProj (algebraVertex R)) z.1).isTensorOf_const
        (isSymmetricMonoidal_modProj R).isCoCartesianFibration 0))
    (underlyingColour (C := modTensorCategory R) z).2
  exact ⟨eqToIso (colour_moduleObject (unitComplex R)).symm ≪≫ i⟩

omit [Algebra ℚ k] in
theorem degree_unitSquare (t : (pairTensor (R := R) (unitComplex R) (unitComplex R)).basis) :
    (pairTensor (R := R) (unitComplex R) (unitComplex R)).degree t = 0 :=
  (degree_pairTensor t).trans (zero_add (0 : ℤ))

include hR in
omit [Algebra ℚ k] in
theorem differential_unitSquare (t : (pairTensor (R := R) (unitComplex R) (unitComplex R)).basis) :
    (pairTensor (R := R) (unitComplex R) (unitComplex R)).differential t = 0 :=
  eq_zero_of_forall_degree_ne hR (M := pairTensor (R := R) (unitComplex R) (unitComplex R)) (n := 0
      - 1)
    (fun j => degree_unitSquare t ▸ (pairTensor (R := R) (unitComplex R) (unitComplex
        R)).differential_mem t j)
    fun j => by rw [degree_unitSquare]; decide

include hR in
/-- The unit is its own square, by the product of the generators. -/
theorem exists_unitSquare :
    ∃ (Θ : (unitComplex R).toDGModule ⟶ (pairTensor (R := R) (unitComplex R) (unitComplex
        R)).toDGModule)
      (θ : unitColour R ≅ unitColour R ⊗ unitColour R),
      Θ.toLinearMap ((unitComplex R).gen PUnit.unit).val =
          pairValue ((unitComplex R).gen PUnit.unit) ((unitComplex R).gen PUnit.unit) ∧
        θ.hom = chainColourHom Θ ≫ (pairTensorIso (unitComplex R) (unitComplex R)).hom := by
  let W := pairTensor (R := R) (unitComplex R) (unitComplex R)
  let g₀ : W.basis := pairGen (R := R) (M := (unitComplex R)) (N := (unitComplex R)) PUnit.unit
      PUnit.unit
  have hg : ∀ t : W.basis, t = g₀ := fun t =>
    pairGens_ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
      (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  have hW : (W.gen g₀).val ∈ W.toDGModule.cycles 0 :=
    ⟨degree_unitSquare g₀ ▸ W.gen_mem g₀, (W.d_gen g₀).trans (differential_unitSquare hR g₀)⟩
  obtain ⟨Θ, hΘ⟩ := exists_hom_of_cycle hW
  let Λ : W.toDGModule ⟶ (unitComplex R).toDGModule := W.lift (fun _ => ((unitComplex R).gen
      PUnit.unit).val)
    (fun t => degree_unitSquare t ▸ unit_gen_mem_cycles.1) fun t => by
      rw [differential_unitSquare hR, map_zero]
      exact unit_gen_mem_cycles.2
  have h₁ : Θ ≫ Λ = 𝟙 _ := SemifreeModule.hom_ext _ fun _ =>
    (DGModule.comp_apply ..).trans ((congrArg Λ.toLinearMap hΘ).trans (W.lift_gen _ _ _ g₀))
  have h₂ : Λ ≫ Θ = 𝟙 _ := SemifreeModule.hom_ext _ fun t =>
    (DGModule.comp_apply ..).trans ((congrArg Θ.toLinearMap (W.lift_gen _ _ _ t)).trans
      (hΘ.trans (by rw [hg t]; rfl)))
  let e : unitColour R ≅ moduleColour R W := ⟨chainColourHom Θ, chainColourHom Λ,
    by rw [← chainColourHom_comp, h₁, chainColourHom_id],
    by rw [← chainColourHom_comp, h₂, chainColourHom_id]⟩
  exact ⟨Θ, e ≪≫ pairTensorIso (unitComplex R) (unitComplex R), hΘ.trans (pairValue_gen _ _).symm,
      rfl⟩

/-- Near every prime the complex is the unit. -/
def IsLocallyUnit (M : SemifreeModule R.1.obj) : Prop :=
  ∀ p : Ideal R.1.zeroHomology, p.IsPrime →
    ∃ (a : CommDGAlgCat.zeroCycles R.1) (f : unitColour R ⟶ moduleColour R M)
      (g : moduleColour R M ⟶ unitColour R),
      CommDGAlgCat.toZeroHomology R.1 a ∉ p ∧ f ≫ g = scalar (unitComplex R) a ∧ g ≫ f = scalar M a

section Invertible

variable {M N : SemifreeModule R.1.obj}

include hR in
/-- Two cycles of degree zero multiply to a function outside a prime. -/
theorem exists_scalar_of_iso_tensor (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hN : ∀ m < 0, N.toDGModule.HomologyVanishes m)
    (φ : moduleColour R M ⊗ moduleColour R N ≅ unitColour R) (p : Ideal R.1.zeroHomology)
    [p.IsPrime] (θ : unitColour R ≅ unitColour R ⊗ unitColour R) :
    ∃ (a : CommDGAlgCat.zeroCycles R.1) (f : unitColour R ⟶ moduleColour R M)
      (f' : unitColour R ⟶ moduleColour R N),
      CommDGAlgCat.toZeroHomology R.1 a ∉ p ∧ θ.hom ≫ (f ⊗ₘ f') ≫ φ.hom = scalar (unitComplex R) a
          := by
  classical
  let T := pairTensor M N
  let cl := (CommDGAlgCat.toZeroHomology R.1).toRingHom.comp (groundCycle hR)
  obtain ⟨F₀, hF₀⟩ := exists_chainColourHom_eq ((pairTensorIso M N).hom ≫ φ.hom)
  obtain ⟨Z, hZ⟩ := exists_chainColourHom_eq (φ.inv ≫ (pairTensorIso M N).inv)
  obtain ⟨S, hS, hSk⟩ := exists_truncated_id hM
  obtain ⟨S', hS', hSk'⟩ := exists_truncated_id hN
  obtain ⟨h, hh, hval⟩ := exists_pairTensor_map S S'
  have hh1 : chainColourHom (R := R) h = 𝟙 _ := by
    have := pairTensorIso_natural₂ S S' h hh
    rw [hS, hS', id_tensorHom_id, Category.comp_id] at this
    exact (cancel_mono (pairTensorIso M N).hom).1 (this.trans (Category.id_comp _).symm)
  let e := ((unitComplex R).gen PUnit.unit).val
  let z : T.basis →₀ R.1.obj.carrier := Z.toLinearMap e
  let F := h ≫ F₀
  let c : T.basis → R.1.obj.carrier := fun b => coeff (F.toLinearMap (T.gen b).val)
  have hone : (1 : R.1.obj.carrier) = ∑ b ∈ z.support, z b * c b := by
    have h1 : chainColourHom (R := R) (Z ≫ h ≫ F₀) = chainColourHom (𝟙 (unitComplex R).toDGModule)
        := by
      rw [chainColourHom_comp, chainColourHom_comp, hh1, Category.id_comp, hZ, hF₀,
        chainColourHom_id]
      simp
    refine coeff_gen.symm.trans ((congrArg coeff (apply_gen_eq_of_colour_eq hR h1).symm).trans ?_)
    refine (congrArg coeff ((T.apply_eq_extend F z).trans
      (Finsupp.linearCombination_apply _ z))).trans ((map_sum coeff _ _).trans ?_)
    exact Finset.sum_congr rfl fun b _ => coeff_smul _ _
  obtain ⟨b, hb, hbp⟩ : ∃ b ∈ z.support, cl (c b) ∉ p := by
    by_contra! hall
    refine (inferInstance : p.IsPrime).ne_top ((Ideal.eq_top_iff_one p).2 ?_)
    rw [← map_one cl, hone, map_sum]
    exact sum_mem fun b hb => by
      rw [map_mul]
      exact p.mul_mem_left _ (hall b hb)
  let i := b ⟨0, Finset.mem_univ _⟩
  let l := b ⟨1, Finset.mem_univ _⟩
  let xy := pairElems (R := R) (M := M) (N := N)
    ⟨M.degree i, S.toLinearMap (M.gen i).val, S.map_mem (M.gen_mem i)⟩
    ⟨N.degree l, S'.toLinearMap (N.gen l).val, S'.map_mem (N.gen_mem l)⟩
  have hb' : h.toLinearMap (T.gen b).val =
      (semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj Finset.univ).toFun xy :=
    hval b xy rfl rfl rfl rfl
  have hsum : M.degree i + N.degree l = 0 := (degree_pairTensor b).symm.trans
    (degree_eq_of_apply_ne_zero hR (DGModule.map_mem_cycles Z unit_gen_mem_cycles).1
      (Finsupp.mem_support_iff.1 hb))
  have hpos : M.degree i = 0 ∧ N.degree l = 0 := by
    suffices ¬ (M.degree i < 0 ∨ N.degree l < 0) by omega
    intro hn
    have h0 : h.toLinearMap (T.gen b).val = 0 := by
      rw [hb']
      rcases hn with hn | hn
      · exact DerivedGeometry.MultilinearMap.toFun_eq_zero (k := k) _ (Finset.mem_univ (0 : Fin 2))
          _ (hSk _ hn _ (M.gen_mem i))
      · exact DerivedGeometry.MultilinearMap.toFun_eq_zero (k := k) _ (Finset.mem_univ (1 : Fin 2))
          _ (hSk' _ hn _ (N.gen_mem l))
    have hc : c b = 0 := (congrArg coeff ((DGModule.comp_apply h F₀ _).trans
      ((congrArg F₀.toLinearMap h0).trans (map_zero F₀.toLinearMap)))).trans (map_zero coeff)
    exact hbp (by rw [hc, map_zero]; exact zero_mem p)
  have hx : S.toLinearMap (M.gen i).val ∈ M.toDGModule.cycles 0 :=
    ⟨hpos.1 ▸ S.map_mem (M.gen_mem i), (S.map_d _).symm.trans (hSk (0 - 1) (by decide) _
      (M.toDGModule.d_mem (hpos.1 ▸ M.gen_mem i)))⟩
  have hy : S'.toLinearMap (N.gen l).val ∈ N.toDGModule.cycles 0 :=
    ⟨hpos.2 ▸ S'.map_mem (N.gen_mem l), (S'.map_d _).symm.trans (hSk' (0 - 1) (by decide) _
      (N.toDGModule.d_mem (hpos.2 ▸ N.gen_mem l)))⟩
  obtain ⟨X, hX⟩ := exists_hom_of_cycle hx
  obtain ⟨Y, hY⟩ := exists_hom_of_cycle hy
  obtain ⟨H, hH, hHval⟩ := exists_pairTensor_map X Y
  obtain ⟨Θ, θ', hΘ, hθ'⟩ := exists_unitSquare hR
  obtain ⟨d, hd⟩ := exists_eq_scalar hR (θ.hom ≫ θ'.inv)
  obtain ⟨d', hd'⟩ := exists_eq_scalar hR (θ'.hom ≫ θ.inv)
  have hdd : d * d' = 1 := scalar_injective hR (by
    rw [← scalar_mul, ← hd, ← hd', scalar_one]
    simp)
  have hHG : Θ ≫ H ≫ F₀ = scalarMap (unitComplex R).toDGModule (groundCycle hR (c b)) := by
    refine SemifreeModule.hom_ext _ fun _ => ?_
    refine ((DGModule.comp_apply _ _ _).trans ((DGModule.comp_apply _ _ _).trans
      (congrArg F₀.toLinearMap ?_))).trans ((eq_coeff_smul_gen _).trans rfl)
    refine ((congrArg H.toLinearMap (hΘ.trans (pairValue_gen _ _))).trans
      (hHval _ xy ?_ hX.symm ?_ hY.symm)).trans hb'.symm
    · exact hpos.1
    · exact hpos.2
  refine ⟨d * groundCycle hR (c b), chainColourHom X, chainColourHom Y, ?_, ?_⟩
  · rw [map_mul]
    refine fun hmem => ((inferInstance : p.IsPrime).mem_or_mem hmem).elim (fun hd0 => ?_) hbp
    have := p.mul_mem_right (CommDGAlgCat.toZeroHomology R.1 d') hd0
    rw [← map_mul, hdd, map_one] at this
    exact (inferInstance : p.IsPrime).ne_top ((Ideal.eq_top_iff_one p).2 this)
  · rw [← scalar_mul, ← hd]
    have : scalar (unitComplex R) (groundCycle hR (c b)) =
        θ'.hom ≫ (chainColourHom X ⊗ₘ chainColourHom Y) ≫ φ.hom := by
      rw [scalar, ← hHG, chainColourHom_comp, chainColourHom_comp, hF₀, hθ', Category.assoc,
        ← reassoc_of% (pairTensorIso_natural₂ X Y H hH)]
    rw [this]
    simp

/-- Whiskering with an invertible object is injective. -/
theorem whiskerRight_cancel {C : Type*} [Category C] [MonoidalCategory C] {X Y A B : C}
    (ψ : A ⊗ B ≅ 𝟙_ C) {f g : X ⟶ Y} (h : f ▷ A = g ▷ A) : f = g := by
  have h₁ : f ▷ (A ⊗ B) = g ▷ (A ⊗ B) := by
    rw [whiskerRight_tensor, h, ← whiskerRight_tensor]
  have h₂ : f ▷ 𝟙_ C = g ▷ 𝟙_ C := by
    rw [← cancel_epi (X ◁ ψ.hom), whisker_exchange, whisker_exchange, h₁]
  rwa [whiskerRight_id, whiskerRight_id, cancel_epi, cancel_mono] at h₂

include hR in
/-- **An invertible connective complex is locally the unit.** -/
theorem isLocallyUnit_of_iso_tensor (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hN : ∀ m < 0, N.toDGModule.HomologyVanishes m)
    (φ : moduleColour R M ⊗ moduleColour R N ≅ unitColour R) : IsLocallyUnit M := by
  intro p hp
  obtain ⟨j⟩ := nonempty_unit_iso (R := R)
  let θ : unitColour R ≅ unitColour R ⊗ unitColour R := j ≪≫ (λ_ _).symm ≪≫ tensorIso j.symm j.symm
  obtain ⟨c, f, f', hc, hfc⟩ := exists_scalar_of_iso_tensor hR hM hN φ p θ
  let g : moduleColour R M ⟶ unitColour R :=
    (ρ_ _).inv ≫ moduleColour R M ◁ (j.inv ≫ f') ≫ φ.hom
  have hfg : f ≫ g = scalar (unitComplex R) c := by
    rw [← hfc]
    have : f ≫ (ρ_ (moduleColour R M)).inv ≫ moduleColour R M ◁ (j.inv ≫ f') =
        θ.hom ≫ (f ⊗ₘ f') := by
      rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ←
          MonoidalCategory.tensorHom_def]
      simp only [θ, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc,
        tensorHom_comp_tensorHom]
      rw [unitors_inv_equal, ← Category.assoc j.hom, rightUnitor_inv_naturality, Category.assoc,
        ← tensorHom_id, tensorHom_comp_tensorHom]
      simp
    simp only [g, reassoc_of% this]
  obtain ⟨e, he⟩ := exists_eq_scalar hR (φ.inv ≫ (g ≫ f) ▷ moduleColour R N ≫ φ.hom)
  have hgf : g ≫ f = scalar M e := by
    refine whiskerRight_cancel (B := moduleColour R M) (β_ _ _ ≪≫ φ ≪≫ j) ?_
    rw [← cancel_mono φ.hom, ← cancel_epi φ.inv, he]
    have hT : scalar (pairTensor M N) e ≫ (pairTensorIso M N).hom =
        (pairTensorIso M N).hom ≫ scalar M e ▷ moduleColour R N := by
      have := scalar_tensor M N e 1
      rwa [mul_one, scalar_one, tensorHom_id] at this
    have hn := scalar_natural ((pairTensorIso M N).hom ≫ φ.hom) e
    rw [reassoc_of% hT, Category.assoc, cancel_epi] at hn
    rw [← hn]
    simp
  have hu : scalar (unitComplex R) c ≫ f = scalar (unitComplex R) e ≫ f := by
    rw [← scalar_natural f e, ← hgf, reassoc_of% hfg]
  have hce : c * c = e * c := scalar_injective hR (by
    rw [← scalar_mul, ← scalar_mul]
    have h := hu =≫ g
    rwa [Category.assoc, Category.assoc, hfg] at h)
  refine ⟨c * c, scalar (unitComplex R) c ≫ f, g, ?_, by rw [Category.assoc, hfg, scalar_mul], ?_⟩
  · rw [map_mul]
    exact fun hmem => (hp.mem_or_mem hmem).elim hc hc
  · rw [← Category.assoc, scalar_natural g c, Category.assoc, hgf, scalar_mul, hce, mul_comm c e]

end Invertible

end LanglandsTheory.RankOne.CyclicPicard

end
