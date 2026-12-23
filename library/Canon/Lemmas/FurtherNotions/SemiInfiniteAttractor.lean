import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.QuotientIso
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.SatakeTheory.Parabolic.Contraction

/-!
# Semi-infinite orbits as attractors

Let a cocharacter `γ` of the maximal torus of a connected reductive group be positive on the
positive roots. A point `x` of the affine Grassmannian lies on the semi-infinite orbit of `t^l` if
and only if `γ(c) x` tends to `t^l` as `c` tends to `0`: some point over the affine line has the
value `γ(c) x` at each `c ≠ 0` and the value `t^l` at `0`. Such a point is unique, as the affine
Grassmannian is a union of projective schemes.

## Main results

* `FurtherNotions.eq_of_forall_map_eval_eq`: points of an ind-projective ind-scheme over the affine line
  are determined by their values away from `0`.
* `FurtherNotions.mem_semiInfiniteOrbit_iff_exists_limit`: semi-infinite orbits are attractors.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra WithConv
open SatakeTheory.Parabolic hiding cocharacterPoint
open scoped Polynomial

namespace FurtherNotions

section Separated

variable {k : Type u} [Field k]

/-- The value at `c` of a point over the affine line, on functions. -/
abbrev evalAt (c : k) : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (Polynomial.aeval c)

variable [IsAlgClosed k]

/-- Two maps from the affine line to a separated scheme of finite type are equal if they have the
same values away from `0`. -/
theorem ext_of_forall_eval {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) [IsSeparated q]
    [LocallyOfFiniteType q] {f g : Spec (.of k[X]) ⟶ Y}
    (hf : f ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
    (hg : g ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
    (h : ∀ c : k, c ≠ 0 → Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) c).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) c).toRingHom) ≫ g) : f = g := by
  have : LocallyOfFiniteType (f ≫ q) := by
    rw [hf, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap (A := k) (B := k[X])).2 inferInstance
  let S : (Spec (.of k[X])).Opens := PrimeSpectrum.basicOpen Polynomial.X
  refine ext_of_apply_eq q (S : Set (Spec (.of k[X]))) S.2.isLocallyClosed
    (S.2.dense ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ Polynomial.X_ne_zero (Ideal.mem_bot.1 h)⟩)
    (fun x hxS hx ↦ ?_) (hf.trans hg.symm)
  have hp : pointOfClosedPoint (f ≫ q) x hx ≫ f ≫ q = 𝟙 _ := pointOfClosedPoint_comp (f ≫ q) x hx
  have hx' : pointOfClosedPoint (f ≫ q) x hx (IsLocalRing.closedPoint k) = x :=
    pointOfClosedPoint_apply (f ≫ q) x hx _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (pointOfClosedPoint (f ≫ q) x hx)
  rw [← hφ] at hp hx'
  have hφ' : CommRingCat.ofHom (algebraMap k k[X]) ≫ φ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, ← hf, Spec.map_id]
    exact hp)
  have hc : φ = CommRingCat.ofHom (Polynomial.aeval (R := k) (φ Polynomial.X)).toRingHom :=
    CommRingCat.hom_ext (Polynomial.ringHom_ext
      (fun a ↦ (ConcreteCategory.congr_hom hφ' a).trans (Polynomial.aeval_C _ a).symm)
      (Polynomial.aeval_X _).symm)
  have hc0 : φ Polynomial.X ≠ 0 := fun h0 ↦ by
    rw [← hx'] at hxS
    refine hxS ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 ?_))
    change ¬ IsUnit (φ Polynomial.X)
    rw [h0]
    exact not_isUnit_zero
  have e : Spec.map φ ≫ f = Spec.map φ ≫ g := by
    rw [hc]
    exact h _ hc0
  rw [← hx']
  exact congrArg (fun r ↦ r (IsLocalRing.closedPoint k)) e

/-- **Uniqueness of limits.** Two points of a union of proper schemes over the affine line are equal
if they have the same values away from `0`. -/
theorem eq_of_forall_map_eval_eq {F : CommAlgCat.{u} k ⥤ Type (max u w)} {J : Type u}
    [SmallCategory J] [IsFiltered J] {Z : J ⥤ Over (Spec (.of k))}
    {ι : ∀ j, (Scheme.schemePoints (.of k)).obj (Z.obj j) ⋙ uliftFunctor.{w} ⟶ F}
    (hι : IsIndPresentation Z ι) (hZ : ∀ j, IsProper (Z.obj j).hom) {a b : F.obj (.of k k[X])}
    (h : ∀ c : k, c ≠ 0 → F.map (evalAt c) a = F.map (evalAt c) b) : a = b := by
  obtain ⟨j, hj⟩ := hι.exists_common (fun _ : ULift.{u} Bool => .of k k[X])
    (fun c => if c.down then a else b)
  obtain ⟨za, rfl⟩ : ∃ z, (ι j).app (.of k k[X]) z = a := by simpa using hj ⟨true⟩
  obtain ⟨zb, rfl⟩ : ∃ z, (ι j).app (.of k k[X]) z = b := by simpa using hj ⟨false⟩
  refine congrArg _ (ULift.down_injective (Over.OverMorphism.ext
    (ext_of_forall_eval (Z.obj j).hom (Over.w za.down) (Over.w zb.down) fun c hc ↦ ?_)))
  exact congrArg (fun z ↦ (ULift.down z).left) (hι.injective j (.of k k)
    ((NatTrans.naturality_apply (ι j) (evalAt c) za).trans ((h c hc).trans
      (NatTrans.naturality_apply (ι j) (evalAt c) zb).symm)))

end Separated

section Positive

variable {k A X : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [AddCommGroup X]
  {T : CharacterAction k A X} {γ : X →+ ℤ} (hT : IsPositiveGrading γ T.grading) {R : Type u}
  [CommRing R] [Algebra k R]

include hT

/-- If all functions have non-negative degree, then the attractor is the whole group. -/
theorem forall_attractorIdeal_eq_zero (g : Points k A R) :
    ∀ a ∈ attractorIdeal T γ, pointHom g a = 0 := by
  suffices h : attractorIdeal T γ = ⊥ by
    intro a ha
    rw [h, Ideal.mem_bot] at ha
    rw [ha, map_zero]
  refine Ideal.span_eq_bot.2 ?_
  rintro a ⟨x, hx, ha⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rwa [hT.eq_bot x hx0 hx.le, Submodule.mem_bot] at ha

/-- The parameter `0` contracts the group to the unit. -/
theorem subgroupPoints_contract_zero (g : Points k (A ⧸ attractorIdeal T γ) R) :
    subgroupPoints (attractorIdeal T γ) (contract T γ 0 g) = 1 := by
  classical
  refine Units.ext (WithConv.ext (AlgHom.ext (LinearMap.congr_fun (linearMap_ext_grading T
    (f := (pointHom (subgroupPoints (attractorIdeal T γ) (contract T γ 0 g))).toLinearMap)
    (g := (pointHom (1 : Points k A R)).toLinearMap) fun x a ha ↦ ?_))))
  change pointHom (contract T γ 0 g) (Ideal.Quotient.mk _ a) = pointHom (1 : Points k A R) a
  rw [pointHom_one]
  by_cases hx : x = 0
  · subst hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (hT.zero_le ha)
    rw [Bialgebra.counit_algebraMap]
    exact AlgHom.commutes _ r
  · by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero, map_zero, map_zero]
    have hpos := hT.deg_pos hx ha ha0
    rw [pointHom_contract_of_mem T γ _ _ ha hpos.le, hT.counit_eq_zero hx ha, map_zero,
      zero_pow (by omega), zero_mul]

/-- An invertible parameter acts through the cocharacter. -/
theorem subgroupPoints_contract_unit (c : Rˣ) (g : Points k (A ⧸ attractorIdeal T γ) R) :
    subgroupPoints (attractorIdeal T γ) (contract T γ (c : R) g) =
      T.act (cocharacterPoint γ.toIntLinearMap c) (subgroupPoints (attractorIdeal T γ) g) := by
  refine Units.ext (WithConv.ext (AlgHom.ext (LinearMap.congr_fun (linearMap_ext_grading T
    (f := (pointHom (subgroupPoints (attractorIdeal T γ) (contract T γ (c : R) g))).toLinearMap)
    (g := (pointHom (T.act (cocharacterPoint γ.toIntLinearMap c)
      (subgroupPoints (attractorIdeal T γ) g))).toLinearMap) fun x a ha ↦ ?_))))
  change pointHom (contract T γ (c : R) g) (Ideal.Quotient.mk _ a) = pointHom (T.act _ _) a
  rw [T.pointHom_act_apply, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  by_cases hx : 0 ≤ γ x
  · rw [pointHom_contract_of_mem T γ _ _ ha hx, mul_comm]
    refine congrArg (pointHom g (Ideal.Quotient.mk _ a) * ·) ?_
    change (c : R) ^ (γ x).toNat = ((c ^ γ x : Rˣ) : R)
    conv_rhs => rw [← Int.toNat_of_nonneg hx, zpow_natCast, Units.val_pow_eq_pow_val]
  · have ha0 : a = 0 := by
      rwa [hT.eq_bot x (by rintro rfl; simp at hx) (not_le.1 hx).le, Submodule.mem_bot] at ha
    rw [ha0, map_zero, map_zero, map_zero, zero_mul]

end Positive

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The value `γ(c)` of a cocharacter at a non-zero scalar, as a constant loop. -/
def constantLoop (γ : X →+ ℤ) (c : kˣ) : LoopGroup k H k :=
  torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
    (cocharacterPoint γ.toIntLinearMap (Units.map (algebraMap k (LaurentSeries k)) c))

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Points of the torus given by a cocharacter under a map of algebras. -/
theorem comp_cocharacterPoint {R S : Type u} [CommRing R] [CommRing S] (φ : R →* S) (γ : X →ₗ[ℤ] ℤ)
    (c : Rˣ) : φ.comp (cocharacterPoint γ c) = cocharacterPoint γ (Units.map φ c) := by
  refine MonoidHom.ext fun x ↦ ?_
  change φ ((c ^ γ x.toAdd : Rˣ) : R) = ((Units.map φ c ^ γ x.toAdd : Sˣ) : S)
  rw [← map_zpow]
  rfl

/-- Constant loops are arcs. -/
theorem constantLoop_mem_range (γ : X →+ ℤ) (c : kˣ) :
    constantLoop P γ c ∈ (ArcGroup.toLoopGroup k H k).range := by
  refine ⟨torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
    (cocharacterPoint γ.toIntLinearMap (Units.map (algebraMap k (PowerSeries k)) c)),
    (pointsMap_torusPoint (LaurentSeries.ofPowerSeriesAlgHom k k) _ _).trans (congrArg _ ?_)⟩
  rw [comp_cocharacterPoint]
  congr 1

/-- Constant loops of the torus commute with the loops `t^l`. -/
theorem commute_constantLoop (γ : X →+ ℤ) (c : kˣ) (l : X →+ ℤ) :
    Commute (constantLoop P γ c) (P.loopPoint l) := by
  let t : Multiplicative X →* LaurentSeries k :=
    { toFun x := HahnSeries.single (l x.toAdd) 1
      map_one' := by simp
      map_mul' x y := by simp [HahnSeries.single_mul_single] }
  have ht : P.loopPoint l = torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t := by
    refine Units.ext (WithConv.ext (AlgHom.ext fun a ↦ (P.loopPoint_apply l a).trans ?_))
    change LaurentPolynomial.toLaurentSeriesAlgHom k
      (AddMonoidAlgebra.mapDomainBialgHom k l (P.torus a)) =
        AddMonoidAlgebra.lift k (LaurentSeries k) X t (P.torus a)
    induction P.torus a using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add f f' h h' => simp only [map_add, h, h']
    | single x b =>
      rw [BorelTorus.toLaurentSeries_mapDomain_single, AddMonoidAlgebra.lift_single,
        Algebra.smul_def]
      rfl
  rw [ht, constantLoop]
  exact (torusPoint_mul P.torus _ t).symm.trans ((congrArg _ (mul_comm _ t)).trans
    (torusPoint_mul P.torus t _))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {γ : X →+ ℤ}
  (hγ : ∀ α ∈ P.positiveRoots, 0 < γ α)

include hG hγ

/-- The points of the semi-infinite orbit of `t^l` tend to `t^l`. -/
theorem exists_limit {l : X →+ ℤ} {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (.of k k) g ∈ P.semiInfiniteOrbit l) :
    ∃ y : (loopQuotient k H).obj (.of k k[X]),
      (loopQuotient k H).map (evalAt 0) y = P.grassmannianPoint l ∧
      ∀ c : kˣ, (loopQuotient k H).map (evalAt (c : k)) y =
        loopQuotientPoint k H (.of k k) (constantLoop P γ c * g) := by
  classical
  have : Algebra.Smooth k H := hG.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨-, -, -, -, hbot⟩ := P.exists_isPositiveGrading_radical hG
  let T := CharacterAction.conjugation P.isNormalised_radical
  have hT : IsPositiveGrading γ T.grading :=
    P.isPositiveGrading_radical fun x hx => hbot x fun hx' => hx.not_gt (hγ x hx')
  obtain ⟨n, hn, hng⟩ := hg
  obtain ⟨v, rfl⟩ := exists_subgroupPoints_eq P.radical hn
  obtain ⟨w, rfl⟩ := exists_subgroupPoints_eq (attractorIdeal T γ)
    (forall_attractorIdeal_eq_zero hT v)
  let ψ : CommAlgCat.of k k ⟶ CommAlgCat.of k k[X] := CommAlgCat.ofHom (Algebra.ofId k k[X])
  have hψ (c : k) (g : LoopGroup k H k) : loopBaseChange (evalAt c) (loopBaseChange ψ g) = g := by
    have : ψ ≫ evalAt c = 𝟙 _ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
    exact (congrArg (fun f ↦ f.hom g) ((loopGroupPresheaf k H).map_comp ψ (evalAt c))).symm.trans
      (by rw [this])
  let W : Points k _ (LaurentSeries k[X]) := pointsMap k _ (LaurentSeries.mapCoeffAlgHom ψ.hom) w
  let U : LoopGroup k H k[X] := subgroupPoints P.radical (subgroupPoints (attractorIdeal T γ)
    (contract T γ (HahnSeries.C Polynomial.X : LaurentSeries k[X]) W))
  have hU (c : k) : loopBaseChange (evalAt c) U =
      subgroupPoints P.radical (subgroupPoints (attractorIdeal T γ)
        (contract T γ (HahnSeries.C c : LaurentSeries k) w)) := by
    let φ : LaurentSeries k[X] →ₐ[k] LaurentSeries k :=
      LaurentSeries.mapCoeffAlgHom (Polynomial.aeval c)
    have hφ : φ.comp (LaurentSeries.mapCoeffAlgHom ψ.hom) = AlgHom.id k _ :=
      AlgHom.ext fun f ↦ HahnSeries.ext (funext fun n ↦ Polynomial.aeval_C c _)
    have hs : φ (HahnSeries.C Polynomial.X) = HahnSeries.C c := by
      refine HahnSeries.ext (funext fun n ↦ ?_)
      change Polynomial.aeval c (HahnSeries.coeff _ n) = _
      rw [HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp
    have hW : pointsMap k _ φ W = w :=
      (pointsMap_comp k _ φ _ w).symm.trans (by rw [hφ]; rfl)
    exact congrArg (fun v ↦ subgroupPoints P.radical (subgroupPoints (attractorIdeal T γ) v))
      ((pointsMap_contract T γ φ _ W).trans (by rw [hs, hW]))
  have key (c : k) : (loopQuotient k H).map (evalAt c) (loopQuotientPoint k H (.of k k[X])
      (U * loopBaseChange ψ (P.loopPoint l))) = loopQuotientPoint k H (.of k k)
        (subgroupPoints P.radical (subgroupPoints (attractorIdeal T γ)
          (contract T γ (HahnSeries.C c : LaurentSeries k) w)) * P.loopPoint l) := by
    rw [loopQuotientPoint_baseChange, map_mul, hψ, hU]
  refine ⟨_, (key 0).trans ?_, fun c ↦ (key c).trans ?_⟩
  · rw [map_zero, subgroupPoints_contract_zero hT, map_one, one_mul]
    rfl
  · have hc : (HahnSeries.C (c : k) : LaurentSeries k) =
        (Units.map (algebraMap k (LaurentSeries k)) c : (LaurentSeries k)ˣ) :=
      (LaurentSeries.algebraMap_apply k (c : k)).symm
    rw [hc, subgroupPoints_contract_unit hT]
    refine (congrArg (fun z ↦ loopQuotientPoint k H (.of k k) (z * P.loopPoint l))
      (CharacterAction.subgroupPoints_act P.isNormalised_radical _ _)).trans ?_
    obtain ⟨a, ha⟩ := constantLoop_mem_range P γ c
    obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 hng
    refine loopQuotientPoint_ground_eq_iff.2 ⟨a * b, ?_⟩
    have hl := (commute_constantLoop P γ c l).eq
    rw [map_mul, ha, hb]
    change constantLoop P γ c * _ = (constantLoop P γ c * _ * (constantLoop P γ c)⁻¹ * _)⁻¹ * _
    generalize constantLoop P γ c = τ at *
    generalize P.loopPoint l = t at *
    have hl' : τ⁻¹ * t = t * τ⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hl, mul_inv_cancel_right]
    rw [mul_assoc (τ * _), hl']
    group

/-- **Semi-infinite orbits are attractors.** If `γ` is positive on the positive roots, then the
point of a loop `g` lies on the semi-infinite orbit of `t^l` if and only if the points of `γ(c) g`
tend to `t^l` as `c` tends to `0`. -/
theorem mem_semiInfiniteOrbit_iff_exists_limit (l : X →+ ℤ) (g : LoopGroup k H k) :
    loopQuotientPoint k H (.of k k) g ∈ P.semiInfiniteOrbit l ↔
      ∃ y : (loopQuotient k H).obj (.of k k[X]),
        (loopQuotient k H).map (evalAt 0) y = P.grassmannianPoint l ∧
        ∀ c : kˣ, (loopQuotient k H).map (evalAt (c : k)) y =
          loopQuotientPoint k H (.of k k) (constantLoop P γ c * g) := by
  refine ⟨exists_limit P hG hγ, fun ⟨y, h0, hc⟩ ↦ ?_⟩
  have : Algebra.Smooth k H := hG.1
  obtain ⟨m, hm⟩ := P.exists_mem_semiInfiniteOrbit hG (loopQuotientPoint k H (.of k k) g)
  obtain ⟨z, h0', hc'⟩ := exists_limit P hG hγ hm
  obtain ⟨M⟩ := hG.nonempty_matrixModel
  obtain ⟨e, -⟩ := M.exists_loopQuotient_iso
  obtain ⟨Z, ι, hι, hZ⟩ := M.exists_isIndPresentation_latticeFunctor.{u, u + 1}
    (toGroundPoints (CommRingCat.of k) _)
  have hyz : y = z := eq_of_forall_map_eval_eq (hι.comp_iso e.symm) (fun j ↦ by
    obtain ⟨q, hq, -⟩ := hZ j
    have := hq.isProper
    rwa [← show q.left = (Z.obj j).hom from (Category.comp_id _).symm.trans (Over.w q)])
    fun c hc0 ↦ (hc (Units.mk0 c hc0)).trans (hc' (Units.mk0 c hc0)).symm
  have hmem (n : X →+ ℤ) : P.grassmannianPoint n ∈ P.semiInfiniteOrbit n :=
    ⟨1, fun a ha ↦ by
      change algebraMap k (LaurentSeries k) (Coalgebra.counit (R := k) a) = 0
      rw [P.isUnipotentRadical.1.2.1.1.counit_eq_zero ha, map_zero],
      congrArg (loopQuotientPoint k H (.of k k)) (one_mul _)⟩
  have hlm : l = m := P.eq_of_mem_semiInfiniteOrbit hG (hmem l) (by
    rw [← h0, hyz, h0']
    exact hmem m)
  rwa [hlm]

end FurtherNotions
