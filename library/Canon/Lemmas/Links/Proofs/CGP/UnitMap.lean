import Canon.Lemmas.SharedLemmasB.Proofs.UnitMap

/-!
# The graded theories of decorated surfaces and their unit maps agree

The graded vector spaces of decorated surfaces are presented twice, by the morphisms of graded
vector spaces `CGP.GradedStateSpace S` and by linear maps of the sums `Canon.gradedStateSpace P S`
of the vector spaces of all degrees. The two presentations have the unit maps `CGP.IsUnitMap` and
`Canon.IsUnitMap`, both given by the ball with one unknotted arc. This file shows that the two
graded theories are isomorphic, by isomorphisms that keep the maps of cobordisms, the products of
the pants and the unit maps.

The isomorphism `SharedLemmasB.gradedStateSpaceEquiv` keeps the products up to a cocycle of nonzero
numbers, and the units up to the number that belongs to this cocycle. A cocycle on the integers is a
coboundary, so one number for each degree corrects the isomorphism.

## Main results

* `Published.Links.GradedTheory.exists_equiv_isUnitMap_iff`: the graded theories agree, and a
  morphism is the unit map of one exactly when the corresponding map is the unit map of the other.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum TensorProduct
open CategoryTheory MonoidalCategory GradedObject.Monoidal CGP
open Canon.DecoratedCobordism (IsComposite ActsAs isDiffeomorphic_refl)
open Canon.DecoratedSurface (Relabelling gradingSphere)

namespace Published.Links.GradedTheory

/-- A nonzero function of two integers that satisfies the cocycle identity and is constant when the
second integer is zero is the coboundary of a nonzero function of one integer. -/
theorem exists_eq_mul_of_cocycle {c : ℤ → ℤ → ℂ} (hc : ∀ k l, c k l ≠ 0)
    (hcc : ∀ k l m, c k l * c (k + l) m = c l m * c k (l + m)) (h₀ : ∀ k, c k 0 = c 0 0) :
    ∃ a : ℤ → ℂ, (∀ k, a k ≠ 0) ∧ a 0 = c 0 0 ∧ ∀ k l, a (k + l) * c k l = a k * a l := by
  let a : ℤ → ℂ := fun k => Int.inductionOn' k 0 (c 0 0) (fun k _ z => z / c k 1)
    fun k _ z => z * c (k - 1) 1
  have h0 : a 0 = c 0 0 := Int.inductionOn'_self ..
  have step : ∀ k, a k = a (k + 1) * c k 1 := fun k => by
    obtain hk | hk := le_or_gt 0 k
    · have : a (k + 1) = a k / c k 1 := Int.inductionOn'_add_one hk
      rw [this, div_mul_cancel₀ _ (hc k 1)]
    · have : a (k + 1 - 1) = a (k + 1) * c (k + 1 - 1) 1 := Int.inductionOn'_sub_one (by omega)
      rwa [add_sub_cancel_right] at this
  have key : ∀ l, (∀ k, a (k + l) * c k l = a k * a l) ↔
      ∀ k, a (k + (l + 1)) * c k (l + 1) = a k * a (l + 1) := fun l => forall_congr' fun k => by
    have h₁ := step (k + l)
    rw [add_assoc] at h₁
    rw [h₁, step l]
    refine ⟨fun h => mul_right_cancel₀ (hc l 1) ?_, fun h => ?_⟩
    · linear_combination h - a (k + (l + 1)) * hcc k l 1
    · linear_combination c l 1 * h + a (k + (l + 1)) * hcc k l 1
  refine ⟨a, fun k => ?_, h0, fun k l => ?_⟩
  · induction k using Int.induction_on with
    | zero => exact h0 ▸ hc 0 0
    | succ k ih => exact left_ne_zero_of_mul (step k ▸ ih)
    | pred k ih =>
      rw [step, sub_add_cancel]
      exact mul_ne_zero ih (hc _ _)
  · induction l using Int.induction_on generalizing k with
    | zero => rw [add_zero, h0, h₀]
    | succ l ih => exact (key l).1 ih k
    | pred l ih => exact (key _).2 (by rwa [sub_add_cancel]) k

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] (h4 : ¬ 4 ∣ r) {P : Canon.StatePairing r}
  (hP : Canon.IsStatePairing P)

/-- The isomorphism `SharedLemmasB.gradedStateSpaceEquiv` multiplied by `a m` in the degree `m`. -/
def scaledEquiv (a : ℤ → ℂ) (ha : ∀ m, a m ≠ 0) (S : DecoratedSurface r) :
    (⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))) ≃ₗ[ℂ] Canon.gradedStateSpace P S.toOther :=
  (DFinsupp.mapRange.linearEquiv fun m => LinearEquiv.smulOfNeZero ℂ _ (a m) (ha m)).trans
    (SharedLemmasB.gradedStateSpaceEquiv h4 hP S)

/-- On the part of the degree `m` the isomorphism `scaledEquiv` is `a m` times the isomorphism
`SharedLemmasB.gradedStateSpaceEquiv`. -/
theorem scaledEquiv_lof (a : ℤ → ℂ) (ha : ∀ m, a m ≠ 0) (S : DecoratedSurface r) (m : ℤ)
    (x : StateSpace r (S.sum (sphere r (-m)))) :
    scaledEquiv h4 hP a ha S (DirectSum.lof ℂ ℤ _ m x) =
      a m • SharedLemmasB.gradedStateSpaceEquiv h4 hP S (DirectSum.lof ℂ ℤ
        (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m x) := by
  have h : DFinsupp.mapRange.linearEquiv (fun m => LinearEquiv.smulOfNeZero ℂ
      (StateSpace r (S.sum (sphere r (-m)))) (a m) (ha m))
        (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m x) =
      DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m (a m • x) :=
    DFinsupp.mapRange_single (hf := fun i => map_zero _)
  rw [← map_smul, ← map_smul]
  exact congrArg (SharedLemmasB.gradedStateSpaceEquiv h4 hP S) h

omit [r.AtLeastTwo] in
/-- A decorated cobordism has at most one map of vector spaces. -/
theorem isStateMap_unique {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
    {f g : StateSpace r S →ₗ[ℂ] StateSpace r T} (hf : IsStateMap M f) (hg : IsStateMap M g) :
    f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W => LinearMap.ext_ring (by
    have := W.1.2
    obtain ⟨X, hX⟩ := W.2.exists_isGluing M
    exact (hf _ W.2 X hX).trans (hg _ W.2 X hX).symm))

omit [r.AtLeastTwo] in
/-- A decorated cobordism has at most one map of graded vector spaces. -/
theorem isGradedStateMap_unique {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
    {f g : GradedStateSpace S ⟶ GradedStateSpace T} (hf : IsGradedStateMap M f)
    (hg : IsGradedStateMap M g) : f = g := by
  funext m
  obtain ⟨I, X, hI, hX⟩ := (hf m).1
  obtain ⟨f', hf', hf⟩ := (hf m).2 I X hI hX
  obtain ⟨g', hg', hg⟩ := (hg m).2 I X hI hX
  obtain rfl := isStateMap_unique hf' hg'
  exact ModuleCat.hom_ext (LinearMap.ext fun x => (hf x).trans (hg x).symm)

omit [r.AtLeastTwo] in
/-- The product of the pants in two degrees is unique. -/
theorem isPantsProduct_unique {S T : DecoratedSurface r} {k l j : ℤ} {h : j = k + l}
    {p q : StateSpace r (S.sum (sphere r k)) →ₗ[ℂ] StateSpace r (T.sum (sphere r l)) →ₗ[ℂ]
      StateSpace r ((S.sum T).sum (sphere r j))}
    (hp : IsPantsProduct S T k l j h p) (hq : IsPantsProduct S T k l j h q) : p = q := by
  obtain ⟨u, g₁, g₂, hu, ⟨R, hR⟩, hg₁, ⟨I, Q, X, hI, hQ, hX⟩, hg₂, hp⟩ := hp
  obtain ⟨u', g₁', g₂', hu', -, hg₁', -, hg₂', hq⟩ := hq
  obtain rfl := isStateMap_unique (hg₁ R hR) (hg₁' R hR)
  obtain rfl := isStateMap_unique (hg₂ I Q X hI hQ hX) (hg₂' I Q X hI hQ hX)
  suffices h : u = u' from LinearMap.ext₂ fun x y => by rw [hp, hq, h]
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W => LinearMap.ext_ring ?_)
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W' => LinearMap.ext_ring ?_)
  have := W.1.2
  have := W'.1.2
  obtain ⟨Y, hY⟩ := W.2.exists_isDisjointUnion W'.2
  exact (hu _ _ W.2 W'.2 Y hY).trans (hu' _ _ W.2 W'.2 Y hY).symm

/-- The isomorphism carries the map of a decorated cobordism to the map of the same cobordism in
the parallel presentation. -/
theorem gradedStateSpaceEquiv_map {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
    {f : GradedStateSpace S ⟶ GradedStateSpace T} (hf : IsGradedStateMap M f) {F}
    (hF : Canon.IsGradedStateSpaceMap P M.toOther F) (m : ℤ)
    (x : StateSpace r (S.sum (sphere r (-m)))) :
    SharedLemmasB.gradedStateSpaceEquiv h4 hP T (DirectSum.lof ℂ ℤ
        (fun m : ℤ => StateSpace r (T.sum (sphere r (-m)))) m ((f m).hom x)) =
      F (SharedLemmasB.gradedStateSpaceEquiv h4 hP S (DirectSum.lof ℂ ℤ
        (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m x)) := by
  have hT := isMonoidalTranslation_toOther (r := r) h4
  have hJ := fun (k : ℤ) (B : Canon.DecoratedSurface r) =>
    exists_linearEquiv_sphereAdaptor h4 hP k B
  obtain rfl := isGradedStateMap_unique hf (hT.isGradedStateMap_gradedMap hP h4 hJ M)
  exact (congrArg (SharedLemmasB.gradedStateSpaceEquiv h4 hP T)
    (hT.isTotal_gradedMap hP h4 hJ M hF m x)).trans (LinearEquiv.apply_symm_apply _ _)

/-- The isomorphism carries the product of the pants in two degrees to a multiple of the product of
the parallel presentation. -/
theorem gradedStateSpaceEquiv_product {c : ℂ} {m n : ℤ}
    (hc : ∀ (h : -(m + n) = -m + -n)
      (p : DecoratedCobordism ((sphere r (-m)).sum (sphere r (-n))) (sphere r (-(m + n)))),
      p.IsPants (-m) (-n) (-(m + n)) h → ∀ Q : Canon.DecoratedCobordism
          ((gradingSphere r (- -m)).disjointUnion (gradingSphere r (- -n)))
          (gradingSphere r (- -(m + n))), Q.IsPants (- -m) (- -n) → ∀ K L,
        IsComposite ((p.toOther).relabelIn ((sphere r (-m)).toOtherSum (sphere r (-n))).symm)
            (sphereAdaptor r (-(m + n))) K →
          IsComposite ((sphereAdaptor r (-m)).disjointSum (sphereAdaptor r (-n))) Q L →
            ActsAs P c K L)
    {S T : DecoratedSurface r}
    {μ : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)}
    (hμ : IsTensorMap S T μ) {μ'} (hμ' : Canon.IsPantsProduct P S.toOther T.toOther μ') {R}
    (hR : Canon.IsGradedStateSpaceMap P ((S.sum T).toOther.identityCylinder.relabel
      (S.toOtherSum T)) R)
    (x : StateSpace r (S.sum (sphere r (-m)))) (y : StateSpace r (T.sum (sphere r (-n)))) :
    R (SharedLemmasB.gradedStateSpaceEquiv h4 hP (S.sum T) (DirectSum.lof ℂ ℤ
        (fun m : ℤ => StateSpace r ((S.sum T).sum (sphere r (-m)))) (m + n)
        ((ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n (m + n) rfl ≫
          μ (m + n)).hom (x ⊗ₜ[ULift.{1} ℂ] y)))) =
      c • μ' (SharedLemmasB.gradedStateSpaceEquiv h4 hP S (DirectSum.lof ℂ ℤ
          (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m x) ⊗ₜ
        SharedLemmasB.gradedStateSpaceEquiv h4 hP T (DirectSum.lof ℂ ℤ
          (fun m : ℤ => StateSpace r (T.sum (sphere r (-m)))) n y)) := by
  have hF := isMonoidalTranslation_toOther (r := r) h4
  have hJ := fun (k : ℤ) (B : Canon.DecoratedSurface r) =>
    exists_linearEquiv_sphereAdaptor h4 hP k B
  have hJinj : ∀ B : Canon.DecoratedSurface r, Function.Injective
      (hP.inducedMap h4 (B.identityCylinder.disjointSum (sphereAdaptor r (-(m + n))))) := fun B ↦ by
    obtain ⟨g, hg⟩ := hJ (-(m + n)) B
    rw [Canon.IsStatePairing.isStateSpaceMap_unique (isDiffeomorphic_refl _)
      (hP.isStateSpaceMap_inducedMap h4 _) hg]
    exact g.injective
  obtain ⟨p, hp, hpeq⟩ := hF.exists_isPantsProduct hP h4 (sphereAdaptor r) (S := S) (T := T)
    (c := c) isDiffeomorphic_toOther_relabel hJinj hc (neg_add m n) hμ'.1
  obtain ⟨p', hp', hμp⟩ := hμ m n (m + n) rfl
  obtain rfl := isPantsProduct_unique hp hp'
  obtain ⟨I, K, f, hI, hK, hf, hRf⟩ := hR (-(m + n))
  have hfeq : f = hP.relabelSpace h4 ((S.toOtherSum T).sum (Relabelling.refl _)) :=
    Canon.IsStatePairing.isStateSpaceMap_unique
      ((hK.isDiffeomorphic_disjointSum.trans ((isDiffeomorphic_refl _).disjointSum
        ((hI.isDiffeomorphic (Canon.DecoratedSurface.isIdentity_identityCylinder _)).trans
          (Canon.DecoratedCobordism.isDiffeomorphic_relabel_of_eq _ (Relabelling.refl _)
            fun _ ↦ rfl).symm))).trans
        ((Canon.DecoratedCobordism.isDiffeomorphic_disjointSum_relabel _ _ _ _).trans
          ((Canon.DecoratedSurface.isDisjointUnion_identityCylinder _
            _).isDiffeomorphic_disjointSum.symm.relabel _)))
      hf (hP.isStateSpaceMap_inducedMap h4 _)
  rw [hμp]
  simp only [SharedLemmasB.gradedStateSpaceEquiv]
  rw [hF.totalEquiv_lof, hF.totalEquiv_lof, hF.totalEquiv_lof, hRf, hfeq,
    hF.degreeEquiv_eq_spherePart, hF.degreeEquiv_eq_spherePart, hF.degreeEquiv_eq_spherePart]
  exact hpeq x y

include h4 hP in
/-- **The unit maps of the graded theories agree**: `CGP.IsUnitMap` holds for a morphism `e` exactly
when `Canon.IsUnitMap` holds for the corresponding map `u`, at all levels `r ≥ 2` that `4` does not
divide.

The correspondence is the isomorphism of the two graded theories. There are isomorphisms `Θ S` from
the graded vector spaces `CGP.GradedStateSpace` to the graded vector spaces `Canon.gradedStateSpace`
which reverse the degree and which carry

* the map of a decorated cobordism to the map of the same cobordism;
* the product of the pants to the product of the pants, where `R` identifies the disjoint unions of
  the two presentations;
* the unit map to the unit map, where `R` identifies the empty surfaces of the two. -/
theorem exists_equiv_isUnitMap_iff :
    ∃ Θ : ∀ S : DecoratedSurface r,
        (⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))) ≃ₗ[ℂ] Canon.gradedStateSpace P S.toOther,
      (∀ (S : DecoratedSurface r) (m : ℤ) (x : StateSpace r (S.sum (sphere r (-m)))),
        ∃ y, Θ S (DirectSum.lof ℂ ℤ _ m x) = DirectSum.lof ℂ ℤ _ (-m) y) ∧
      (∀ {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
        {f : GradedStateSpace S ⟶ GradedStateSpace T} {F},
        IsGradedStateMap M f → Canon.IsGradedStateSpaceMap P M.toOther F →
          ∀ (m : ℤ) (x : StateSpace r (S.sum (sphere r (-m)))),
            Θ T (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (T.sum (sphere r (-m)))) m
              ((f m).hom x)) = F (Θ S (DirectSum.lof ℂ ℤ _ m x))) ∧
      (∀ {S T : DecoratedSurface r}
        {μ : GradedStateSpace S ⊗ GradedStateSpace T ⟶ GradedStateSpace (S.sum T)} {μ' R},
        IsTensorMap S T μ → Canon.IsPantsProduct P S.toOther T.toOther μ' →
          Canon.IsGradedStateSpaceMap P ((S.sum T).toOther.identityCylinder.relabel
            (S.toOtherSum T)) R →
          ∀ (m n : ℤ) (x : StateSpace r (S.sum (sphere r (-m))))
            (y : StateSpace r (T.sum (sphere r (-n)))),
            R (Θ (S.sum T) (DirectSum.lof ℂ ℤ
              (fun m : ℤ => StateSpace r ((S.sum T).sum (sphere r (-m)))) (m + n)
                ((ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n (m + n) rfl ≫
                  μ (m + n)).hom (x ⊗ₜ[ULift.{1} ℂ] y)))) =
              μ' (Θ S (DirectSum.lof ℂ ℤ _ m x) ⊗ₜ Θ T (DirectSum.lof ℂ ℤ _ n y))) ∧
      ∀ {e : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶
          GradedStateSpace (DecoratedSurface.empty r)} {u R},
        Canon.IsGradedStateSpaceMap P ((DecoratedSurface.empty r).toOther.identityCylinder.relabel
          (DecoratedSurface.empty r).toOtherEmpty) R →
        R (Θ (DecoratedSurface.empty r) (DirectSum.lof ℂ ℤ
          (fun m : ℤ => StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-m)))) 0
            ((tensorUnit₀.inv ≫ e 0).hom (1 : ULift.{1} ℂ)))) = u 1 →
        (CGP.IsUnitMap e ↔ Canon.IsUnitMap P u) := by
  have hF := isMonoidalTranslation_toOther (r := r) h4
  obtain ⟨c, β, hc, hcc, hcr, -, hβ, hpants, hball⟩ := Translation.exists_scalars_of_images h4 hP
    isDiffeomorphic_toOther_sphereImage isDiffeomorphic_state_toOther_sphereImage
  obtain ⟨a, ha, ha₀, hac⟩ := exists_eq_mul_of_cocycle hc hcc hcr
  refine ⟨scaledEquiv h4 hP a ha, fun S m x => ?_, fun hf hF m x => ?_,
    fun {S T μ μ' R} hμ hμ' hR m n x y => ?_, fun {e u R} hR he => ?_⟩
  · obtain ⟨y, hy⟩ := hF.exists_totalEquiv_lof hP h4
      (fun k B => exists_linearEquiv_sphereAdaptor h4 hP k B) m x
    exact ⟨a m • y, (scaledEquiv_lof h4 hP a ha S m x).trans
      ((congrArg (a m • ·) hy).trans (map_smul _ _ _).symm)⟩
  · rw [scaledEquiv_lof, map_smul]
    exact (scaledEquiv_lof h4 hP a ha _ m _).trans
      (congrArg (a m • ·) (gradedStateSpaceEquiv_map h4 hP hf hF m x))
  · rw [scaledEquiv_lof, scaledEquiv_lof, TensorProduct.smul_tmul_smul, map_smul, ← hac]
    refine (congrArg R (scaledEquiv_lof h4 hP a ha _ (m + n) _)).trans ((map_smul R _ _).trans ?_)
    rw [mul_smul]
    refine congrArg (a (m + n) • ·) (gradedStateSpaceEquiv_product h4 hP
      (fun h p hp Q hQ K L hK hL => ?_) hμ hμ' hR x y)
    exact (congrArg₂ c (neg_neg m) (neg_neg n)) ▸ hpants (-m) (-n) _ h p hp Q hQ K L hK hL
  · obtain ⟨_, u₀, -, hu₀, _, hmon⟩ := hP.exists_isMonoidalFunctor_of_not_dvd h4
    let Z := (DecoratedSurface.empty r).toOtherEmpty
    let E := scaledEquiv h4 hP a ha (DecoratedSurface.empty r)
    let ι := DirectSum.lof ℂ ℤ
      (fun m : ℤ => StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-m)))) 0
    have hRZ : R = CGP.RelabelProduct.relabelMap hmon Z :=
      (CGP.RelabelProduct.relabelMap_eq hmon (isDiffeomorphic_refl _) hR).symm
    have hRinj : Function.Injective R := hRZ ▸ (CGP.RelabelProduct.bijective_relabelMap hmon Z).1
    -- the unit vectors of the two presentations correspond
    have key : ∀ (I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
        (B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0))
        (X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
          ((DecoratedSurface.empty r).sum (sphere r 0))),
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞) →
          B.IsUnitBall → I.IsDisjointUnion B X → R (E (ι (StateSpace.of X))) = u₀ 1 := by
      intro I B X hI hB hX
      obtain ⟨B', hB'⟩ := Canon.DecoratedCobordism.exists_isUnitBall r
      obtain ⟨C, hC⟩ := Canon.DecoratedCobordism.exists_isComposite
        (Translation.state (toOtherTranslation r) B) (sphereAdaptor r 0)
      have h : E (ι (StateSpace.of X)) = CGP.RelabelProduct.relabelMap hmon Z.symm (u₀ 1) := by
        refine (scaledEquiv_lof h4 hP a ha _ 0 (StateSpace.of X)).trans
          ((congrArg (a 0 • ·) (hF.totalEquiv_unit hP h4 _ hu₀ hI hX hC hB' (hball B hB C hC B' hB')
            (CGP.RelabelProduct.isMap_relabelMap hmon Z.symm))).trans ?_)
        rw [smul_smul, ha₀, hβ, one_smul]
      rw [h, hRZ, ← LinearMap.comp_apply, ← CGP.RelabelProduct.relabelMap_trans,
        CGP.RelabelProduct.relabelMap_self hmon fun x => Z.toDiffeomorph.apply_symm_apply x,
        LinearMap.id_apply]
    have hinj : Function.Injective fun x => R (E (ι x)) :=
      hRinj.comp (E.injective.comp (DirectSum.of_injective 0))
    constructor
    · intro h
      obtain ⟨B, hB⟩ := h.1
      obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
      obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion I B
      have hu : u = u₀ := LinearMap.ext_ring (by
        rw [← he, h.2 I B X hI hB hX]
        exact key I B X hI hB hX)
      exact hu ▸ hu₀
    · intro h
      have hu : u 1 = u₀ 1 := by
        obtain ⟨X, hX⟩ := h.1
        rw [h.2 X hX, hu₀.2 X hX]
      refine ⟨?_, fun I B X hI hB hX => hinj (he.trans (hu.trans (key I B X hI hB hX).symm))⟩
      obtain ⟨B⟩ := UnitBall.nonempty_model
      exact ⟨B.cobordism r 0, B.ι, B.isSpaceModel,
        ⟨1 / 8, by norm_num, fun v hv x ↦ (B.ι_outCollar v hv x).trans (by
          rw [spherePoint, zero_add])⟩, B.image_figure_graph, rfl⟩

end Published.Links.GradedTheory

end
