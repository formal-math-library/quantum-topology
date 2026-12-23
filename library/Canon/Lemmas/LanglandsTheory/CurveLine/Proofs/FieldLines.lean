import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.LanglandsTheory.CurveLine.PointArrows
import Canon.Lemmas.LanglandsTheory.CurveLine.SmoothDerivation
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.SemifreeFibres

/-!
# Lines from values at field points

At a point with algebra a smooth Dedekind domain a connective crystal is a line as soon as at the
points with field algebras under it its values have no homology in positive degrees, homology of
dimension at most one in degree zero, and this is not zero at the closed points.  The residue
fields bound the complex with all coefficients, so there is no homology in positive degrees and no
torsion in degree zero, and a connection does the rest.

## Main results

* `LanglandsTheory.ExactAbove.exists_of_smul_eq`: no torsion in degree zero.
* `LanglandsTheory.CrystalPoint.isLineAt_of_fieldValues`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

/-- A torsion free module over a domain with at most one-dimensional base change to the fraction
field has rank at most one. -/
theorem exists_smul_eq_smul_of_fraction {A K M N : Type*} [CommRing A] [IsDomain A] [CommRing K]
    {φ : A →+* K} (hK : letI := φ.toAlgebra; IsFractionRing A K) [AddCommGroup M] [Module A M]
    [Module.IsTorsionFree A M] [AddCommGroup N] [Module K N] {g : M →ₛₗ[φ] N}
    (hg : g.IsSemilinearBaseChange) (h : ∀ x y : N, y ≠ 0 → ∃ c : K, x = c • y) {m : M}
    (hm : m ≠ 0) (x : M) :
    ∃ c d : A, c ≠ 0 ∧ c • x = d • m := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower A K N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g₀ : M →ₗ[A] N := { g.toAddMonoidHom with map_smul' := fun a m => g.map_smulₛₗ a m }
  have : IsLocalizedModule (nonZeroDivisors A) g₀ := by
    refine (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K g₀).2 ?_
    exact hg
  have hinj : ∀ y, g₀ y = 0 → y = 0 := fun y hy => by
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) g₀).1 hy
    exact (smul_eq_zero.1 hs).resolve_left (nonZeroDivisors.ne_zero s.2)
  obtain ⟨q, hq⟩ := h (g₀ x) (g₀ m) fun h => hm (hinj m h)
  obtain ⟨⟨d, c⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors A) q
  refine ⟨c.1, d, nonZeroDivisors.ne_zero c.2, sub_eq_zero.1 (hinj _ ?_)⟩
  rw [map_sub, map_smul, map_smul, sub_eq_zero, hq, ← algebraMap_smul K c.1, ← algebraMap_smul K d,
    ← mul_smul, mul_comm, hcd]

/-- A torsion free module spanned by each of its non-zero elements is invertible, if non-zero. -/
theorem invertible_of_forall_exists_smul {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M]
    [Module A M] [Module.IsTorsionFree A M] [Nontrivial M]
    (h : ∀ x y : M, y ≠ 0 → ∃ c : A, x = c • y) : Module.Invertible A M := by
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  exact Module.Invertible.congr (LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M y)
    ⟨fun a b hab => sub_eq_zero.1 ((smul_eq_zero.1 ((sub_smul a b y).trans
      (sub_eq_zero.2 hab))).resolve_right hy), fun x => (h x y hy).imp fun _ hc => hc.symm⟩)

/-- Where the reductions by a non-zero-divisor are exact above a degree below `n + 1`, a chain
with a multiple by it a boundary in degree `n` is a boundary. -/
theorem ExactAbove.exists_of_smul_eq {A : Type u} [CommRing A] {ι : Type*} {c : ι → ι →₀ A}
    {deg : ι → ℤ} {m n : ℤ} (hd : ∀ i, coeffDiff c A (c i) = 0)
    (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1) {t : A} (ht : IsSMulRegular A t)
    (h : ExactAbove c deg m (A ⧸ Ideal.span {t})) (hn : m < n + 1) {z : ι →₀ A}
    (hw : ∃ w ∈ degPart (A := A) deg A (n + 1), coeffDiff c A w = t • z) :
    ∃ y ∈ degPart (A := A) deg A (n + 1), coeffDiff c A y = z := by
  obtain ⟨w, hw, hdw⟩ := hw
  refine ExactAbove.exists_of_mapRange hd hdeg (f := LinearMap.lsmul A A t)
    (g := (Ideal.span {t}).mkQ) ht (Submodule.mkQ_surjective _) ?_ h hn hw
    (hdw.trans (Finsupp.ext fun i => by simp))
  intro a
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
  exact exists_congr fun b => by simp [mul_comm]

namespace CrystalPoint

variable {k : Type u} [Field k] [CharZero k]

/-- The reduction of a module over a resolved algebra to the algebra. -/
abbrev reduced {A : CommAlgCat.{u} k} (M : SemifreeModule (resolvedObj k A).1.obj) :
    SemifreeModule (ofAlgebra k A).obj :=
  M.baseChange (resolutionProj ((degreeZeroAlgebras k).obj A)).hom

/-- The function of an element of a resolved algebra. -/
abbrev reduction (A : CommAlgCat.{u} k) (r : (resolvedObj k A).1.obj.carrier) : A :=
  (resolutionProj ((degreeZeroAlgebras k).obj A)).hom.toAlgHom r

/-- The kernel of the reduction of a resolved algebra is acyclic. -/
theorem exists_primitive_reduction (A : CommAlgCat.{u} k) (q : ℤ)
    (b : (resolvedObj k A).1.obj.carrier) (hb : b ∈ (resolvedObj k A).1.obj.deg (q - 1))
    (hb₀ : reduction A b = 0) (hdb : (resolvedObj k A).1.obj.d b = 0) :
    ∃ c ∈ (resolvedObj k A).1.obj.deg q,
      reduction A c = 0 ∧ (resolvedObj k A).1.obj.d c = b := by
  have h := CellExtension.Factorization.exists_primitive
    (fromGround ((degreeZeroAlgebras k).obj A)) groundAlgebra_deg_eq_zero (q - 1) b hb hb₀ hdb
  rw [sub_add_cancel] at h
  exact h

/-- The reduction to the algebra is an acyclic surjection. -/
theorem isAcyclicSurjection_reduced {A : CommAlgCat.{u} k}
    (M : SemifreeModule (resolvedObj k A).1.obj) :
    DGModule.IsAcyclicSurjection (DGModule.toBaseChangeHom
      (resolutionProj ((degreeZeroAlgebras k).obj A)).hom M) :=
  DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel _
    (CellExtension.Factorization.exists_proj_eq (fromGround ((degreeZeroAlgebras k).obj A))
      fun _ hm _ hb => eq_zero_of_mem_degreeZeroDeg hm.ne hb)
    (exists_primitive_reduction A) M

/-- The base change along a map of algebras bounds the reduction with those coefficients. -/
theorem exactAbove_of_baseChange {A : CommAlgCat.{u} k} (B : Type u) [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B]
    (M : SemifreeModule (resolvedObj k A).1.obj) {m : ℤ}
    (h : ∀ n, m < n → (M.baseChange (B := (resolvedObj k (CommAlgCat.of k B)).1.obj)
      (resolutionMap ((degreeZeroAlgebras k).map (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k A B)))).hom).toDGModule.HomologyVanishes n) :
    ExactAbove (A := A) (reduced M).differential (reduced M).degree m B := by
  let f : A ⟶ CommAlgCat.of k B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  let ψ := resolutionProj ((degreeZeroAlgebras k).obj A) ≫ (degreeZeroAlgebras k).map f
  refine (exactAbove_iff (L := M.baseChange ψ.hom) (A := A) fun _ _ => rfl).2 fun n hn => ?_
  exact M.homologyVanishes_baseChange_of_acyclicKernel
    (resolutionMap ((degreeZeroAlgebras k).map f)).hom ψ.hom
    (resolutionProj ((degreeZeroAlgebras k).obj (CommAlgCat.of k B))).hom
    (congrArg InducedCategory.Hom.hom (resolutionMap_proj ((degreeZeroAlgebras k).map f)))
    (CellExtension.Factorization.exists_proj_eq
      (fromGround ((degreeZeroAlgebras k).obj (CommAlgCat.of k B)))
      fun _ hm _ hb => eq_zero_of_mem_degreeZeroDeg hm.ne hb)
    (exists_primitive_reduction (CommAlgCat.of k B))
    (h n hn)

/-- The matrix of the reduction squares to zero and lowers the degree by one. -/
theorem matrix_laws_reduced {A : CommAlgCat.{u} k} (M : SemifreeModule (resolvedObj k A).1.obj) :
    (∀ i, coeffDiff (A := A) (reduced M).differential A ((reduced M).differential i) = 0) ∧
      ∀ i j, ((reduced M).differential i j : A) ≠ 0 →
        (reduced M).degree j = (reduced M).degree i - 1 := by
  let L := reduced M
  let c : L.basis → L.basis →₀ A := L.differential
  have hc : ∀ i j, (L.differential i j : A) = algebraMap A A (c i j) := fun _ _ => rfl
  refine ⟨fun i => (d_eq_coeffDiff hc (c i)).symm.trans (L.differential_sq i), ?_⟩
  show ∀ i j, c i j ≠ 0 → L.degree j = L.degree i - 1
  intro i j hij
  by_contra hne
  exact hij (eq_zero_of_mem_degreeZeroDeg (k := k)
    (fun e => hne (by omega)) (L.differential_mem i j))

/-- With all residue fields exact in positive degrees, no torsion in degree zero. -/
theorem mem_boundaries_of_smul {A : CommAlgCat.{u} k} (M : SemifreeModule (resolvedObj k A).1.obj)
    {r : (resolvedObj k A).1.obj.carrier}
    (hr : IsSMulRegular A (reduction A r))
    (hr' : ExactAbove (A := A) (reduced M).differential (reduced M).degree 0
      (A ⧸ Ideal.span {reduction A r}))
    {x : M.toDGModule.carrier} (hx : x ∈ M.toDGModule.cycles 0)
    (hrx : r • x ∈ M.toDGModule.boundaries 0) : x ∈ M.toDGModule.boundaries 0 := by
  let L := reduced M
  let c : L.basis → L.basis →₀ A := L.differential
  have hc : ∀ i j, (L.differential i j : A) = algebraMap A A (c i j) := fun _ _ => rfl
  let g := DGModule.toBaseChangeHom (resolutionProj ((degreeZeroAlgebras k).obj A)).hom M
  obtain ⟨w, hw, hdw⟩ := DGModule.mem_boundaries.1 hrx
  let x' : L.basis →₀ A := g.toLinearMap x
  have hgr : (g.toLinearMap (r • x) : L.basis →₀ A) = reduction A r • x' :=
    g.toLinearMap.map_smul r x
  obtain ⟨y, hy, hdy⟩ := ExactAbove.exists_of_smul_eq (c := c) (n := 0) (matrix_laws_reduced M).1
    (matrix_laws_reduced M).2 hr hr' zero_lt_one
    ⟨g.toLinearMap w, (mem_deg_iff (A := A) L _).1 (g.map_mem hw),
      ((d_eq_coeffDiff hc _).symm.trans ((g.map_d w).symm.trans (congrArg g.toLinearMap hdw))).trans
        hgr⟩
  exact ((isAcyclicSurjection_reduced M).quasiIsomorphisms 0).2 x hx
    (DGModule.mem_boundaries.2 ⟨y, (mem_deg_iff (A := A) L _).2 hy,
      (d_eq_coeffDiff hc y).trans hdy⟩)

/-- The reduction detects vanishing above a degree. -/
theorem homologyVanishes_of_exactAbove_reduced {A : CommAlgCat.{u} k}
    (M : SemifreeModule (resolvedObj k A).1.obj) {m n : ℤ}
    (h : ExactAbove (A := A) (reduced M).differential (reduced M).degree m A) (hn : m < n) :
    M.toDGModule.HomologyVanishes n := fun x hx =>
  ((isAcyclicSurjection_reduced M).quasiIsomorphisms n).2 x hx
    ((exactAbove_iff (L := reduced M) (A := A) fun _ _ => rfl).1 h n hn
      (DGModule.map_mem_cycles (DGModule.toBaseChangeHom
        (resolutionProj ((degreeZeroAlgebras k).obj A)).hom M) hx))

variable {X : ClassicalPrestack k} {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- A bound on the value at the target of an arrow bounds the base change of the value at the
source along the resolved map. -/
theorem homologyVanishes_baseChange_arrow {z w : CrystalPoint X} (f : z ⟶ w)
    {M : SemifreeModule (resolvedObj k z.alg).1.obj}
    (hM : valueTuple X.deRham F (dgPoint z) = oneTuple (resolvedObj k z.alg) M) {n : ℤ}
    (h : ∀ a, ((valueTuple X.deRham F (dgPoint w)).obj a).toDGModule.HomologyVanishes n) :
    (M.baseChange (B := (resolvedObj k w.alg).1.obj)
      (resolutionMap ((degreeZeroAlgebras k).map f.alg)).hom).toDGModule.HomologyVanishes n := by
  let e := (nerve.edgeMk f).map (toDgPoints X)
  refine (forall_homologyVanishes_valueTuple_iff F _ (algebra_edgeMk f) ?_ n).1 ?_
  · exact e.src_eq.symm ▸ hM
  · exact e.tgt_eq.symm ▸ h

/-- Rank one at the fraction field gives rank one. -/
theorem exists_smul_eq_smul_of_arrow {z w : CrystalPoint X} (hc : IsConnectiveAt F z)
    [IsDomain z.alg] [Module.IsTorsionFree z.alg ((modules F).obj z).module] (j : z ⟶ w)
    (hK : letI := j.alg.hom.toRingHom.toAlgebra; IsFractionRing z.alg w.alg)
    (h : ∀ x y : ((modules F).obj w).module, y ≠ 0 → ∃ c : w.alg, x = c • y)
    {m : ((modules F).obj z).module} (hm : m ≠ 0) (x : ((modules F).obj z).module) :
    ∃ c d : z.alg, c ≠ 0 ∧ c • x = d • m :=
  exists_smul_eq_smul_of_fraction hK (isSemilinearBaseChange_transition F j hc) h hm x

/-- **A connective crystal with lines as values at field points is a line at smooth charts of a
curve.** -/
theorem isLineAt_of_fieldValues {z : CrystalPoint X} (hc : IsConnectiveAt F z)
    [IsDedekindDomain z.alg] [Algebra.Smooth k z.alg]
    (hfield : ∀ (w : CrystalPoint X) (_ : z ⟶ w), IsField w.alg →
      (∀ a, ∀ n : ℤ, 0 < n →
        ((valueTuple X.deRham F (dgPoint w)).obj a).toDGModule.HomologyVanishes n) ∧
      ∀ x y : ((modules F).obj w).module, y ≠ 0 → ∃ c : w.alg, x = c • y)
    (hclosed : ∀ (w : CrystalPoint X) (_ : z ⟶ w), IsField w.alg → Algebra.FiniteType k w.alg →
      Nontrivial ((modules F).obj w).module) :
    IsLineAt F z := by
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (R := resolvedObj k z.alg)
    ((congrArg algebraVertex (algebraOf_dgPoint z).symm).trans (algebraVertex_algebraOf _)).symm
  have : IsNoetherianRing z.alg := Algebra.FiniteType.isNoetherianRing k z.alg
  have hexact : ∀ (N : Type u) [AddCommGroup N] [Module z.alg N],
      ExactAbove (A := z.alg) (reduced M).differential (reduced M).degree 0 N := fun N _ _ =>
    exactAbove_of_residueField (matrix_laws_reduced M).1 (matrix_laws_reduced M).2 (fun P => by
      let f : z.alg ⟶ CommAlgCat.of k P.asIdeal.ResidueField :=
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k z.alg P.asIdeal.ResidueField)
      have h := exactAbove_of_baseChange P.asIdeal.ResidueField M (m := 0) fun n hn =>
        homologyVanishes_baseChange_arrow (z.toPushforward f) hM fun a =>
          (hfield _ (z.toPushforward f) (Field.toIsField P.asIdeal.ResidueField)).1 a n hn
      exact h) N
  have hv : ∀ a, ∀ n : ℤ, n ≠ 0 →
      ((valueTuple X.deRham F (dgPoint z)).obj a).toDGModule.HomologyVanishes n := by
    intro a n hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · exact hc a n hn
    · have h := homologyVanishes_of_exactAbove_reduced M (hexact z.alg) hn
      revert a
      rw [hM]
      exact fun _ => h
  have : Module.IsTorsionFree z.alg ((modules F).obj z).module := by
    have hP : sheafPair F (dgPoint z) = ⟨resolvedObj k z.alg, M⟩ :=
      SemifreePair.tuple_injective ((tuple_sheafPair F _).trans hM)
    let e : z.alg ≃+* ((modules F).obj z).ring :=
      (CommAlgCat.algEquivOfIso (modulesRingIso F z)).toRingEquiv
    suffices key : ∀ P : SemifreePair k, P = ⟨resolvedObj k z.alg, M⟩ →
        ∀ (r : P.alg.1.zeroHomology) (x : P.module.toDGModule.homology 0),
          r ≠ 0 → r • x = 0 → x = 0 by
      refine ⟨fun a ha x y hxy => sub_eq_zero.1 (key _ hP (e a) (x - y)
        (fun h => ha.ne_zero ((map_eq_zero_iff e e.injective).1 h)) ?_)⟩
      exact (smul_sub (e a) x y).trans (sub_eq_zero.2 hxy)
    rintro _ rfl r x hr hrx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
      (mem_boundaries_of_smul M (r := r.1) ?_ (hexact _) x.2 ?_))
    · have h : resolvedZeroProj z.alg (Ideal.Quotient.mk _ r) ≠ 0 := fun h =>
        hr ((bijective_resolvedZeroProj z.alg).1 (h.trans (map_zero _).symm))
      exact (IsRegular.of_ne_zero h).left
    · exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hrx)
  refine ⟨hv, ?_⟩
  by_cases hA : IsField z.alg
  · have := hclosed z (𝟙 z) hA inferInstance
    exact invertible_of_forall_exists_smul (hfield z (𝟙 z) hA).2
  refine invertible_modules_of_smooth F hc hA ?_ fun p hp => ?_
  · intro m x hm
    let ι : z.alg ⟶ CommAlgCat.of k (FractionRing z.alg) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k z.alg (FractionRing z.alg))
    obtain ⟨w, j, hK, hF⟩ : ∃ (w : CrystalPoint X) (j : z ⟶ w),
        (letI := j.alg.hom.toRingHom.toAlgebra; IsFractionRing z.alg w.alg) ∧ IsField w.alg :=
      ⟨z.pushforward ι, z.toPushforward ι,
        (show (IsScalarTower.toAlgHom k z.alg (FractionRing z.alg)).toRingHom.toAlgebra =
          (inferInstance : Algebra z.alg (FractionRing z.alg)) from
            Algebra.algebra_ext _ _ fun _ => rfl) ▸
          (inferInstance : IsFractionRing z.alg (FractionRing z.alg)),
        Field.toIsField (FractionRing z.alg)⟩
    exact exists_smul_eq_smul_of_arrow hc j hK (hfield w j hF).2 hm x
  · let f : z.alg ⟶ CommAlgCat.of k (z.alg ⧸ p) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k p)
    exact ⟨z.pushforward f, z.toPushforward f, fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha,
      hclosed _ (z.toPushforward f) (Ideal.Quotient.maximal_ideal_iff_isField_quotient p |>.1 hp)
        (Algebra.FiniteType.of_surjective
          (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective)⟩

end CrystalPoint

end LanglandsTheory

end
