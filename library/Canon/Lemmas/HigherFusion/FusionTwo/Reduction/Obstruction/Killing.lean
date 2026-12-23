/-
Killing the defect of the pentagon on a finite cover.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DivisibleCocycles
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Cocycle

/-!
# The fourth obstruction dies on a finite cover

A weak action of a finite group over an algebraically closed field whose pentagons hold up to
scalars becomes, after pulling back along a surjection of a finite group and rescaling the
associativity cells, an action whose pentagons hold.

* `HigherFusion.Reduction.MergeData.pullback`, `HigherFusion.Reduction.MergeData.rescale`: the
  two operations.
* `HigherFusion.Reduction.MergeData.exists_surjective_defect_one`: the statement.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction.MergeData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- The pullback along a homomorphism. -/
def pullback {G K : Type} [Mul G] [Mul K] (D : MergeData G M) (π : K →ₙ* G) : MergeData K M where
  T g := D.T (π g)
  m {g h _} p := D.m ((map_mul π g h).symm.trans (congrArg π p))
  α := fun _ _ _ _ ↦ D.α _ _ _ _
  α_natural := fun _ _ _ _ ↦ fun f ↦ D.α_natural _ _ _ _ f

/-- Defects pull back. -/
theorem Defect.pullback {G K : Type} [Mul G] [Mul K] {D : MergeData G M}
    {z : G → G → G → G → k} (hz : D.Defect z) (π : K →ₙ* G) :
    (D.pullback π).Defect fun g h l p ↦ z (π g) (π h) (π l) (π p) := by
  intro g h l p a b c d e n hgh hhl hlp hal hgb hbp hhc hdp hac hge X
  exact hz (g := π g) (h := π h) (l := π l) (p := π p) _ _ _ _ _ _ _ _ _ _ X

variable [LocallyLinear k M]

/-- The associativity cells multiplied by units. -/
def rescale {K : Type} [Mul K] (D : MergeData K M) (c : K → K → K → kˣ) : MergeData K M where
  T := D.T
  m := D.m
  α {g h l u v n} p q r s X :=
    { hom := (c g h l : k) • (D.α p q r s X).hom
      inv := ((c g h l)⁻¹ : kˣ).val • (D.α p q r s X).inv
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  α_natural {g h l u v n} p q r s {X Y} f := by
    change moveFst (mapTwo (D.T l) (D.natCell p f)) (D.mApp r Y) ≫
        (D.T l).map (D.mApp p X) ◁ D.natCell r f ≫
        moveFst ((c g h l : k) • D.assocCell p q r s X) ((D.T n).map f) =
      (D.T l).map ((D.T h).map ((D.T g).map f)) ◁ ((c g h l : k) • D.assocCell p q r s Y) ≫
        moveFst (D.natCell q ((D.T g).map f)) (D.mApp s Y) ≫
        D.mApp q ((D.T g).obj X) ◁ D.natCell s f
    rw [moveFst_smul, LocallyLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul,
      Linear.smul_comp, D.α_natCell p q r s f]

variable {K : Type} [Mul K] {D : MergeData K M} [∀ g, (D.T g).IsLinear k]

/-- Rescaling changes the defect by a coboundary. -/
theorem Defect.rescale {z z' : K → K → K → K → k} (hz : D.Defect z) (c : K → K → K → kˣ)
    (hz' : ∀ g h l p, (c g h l : k) * c g (h * l) p * c h l p * z g h l p =
      z' g h l p * (c (g * h) l p * c g h (l * p))) :
    (D.rescale c).Defect z' := by
  intro g h l p a b c' d e n hgh hhl hlp hal hgb hbp hhc hdp hac hge X
  have hB : (D.rescale c).pentRight hgh hhl hlp hal hgb hbp hhc hdp hge X =
      ((c g h l : k) * c g b p * c h l p) • D.pentRight hgh hhl hlp hal hgb hbp hhc hdp hge X := by
    change moveFst (mapTwo (D.T p) ((c g h l : k) • D.assocCell hgh hhl hal hgb X))
          (D.mApp hdp X) ≫
        (D.T p).map (D.mApp hhl ((D.T g).obj X)) ◁
          ((c g b p : k) • D.assocCell hgb hbp hdp hge X) ≫
        moveFst ((c h l p : k) • D.assocCell hhl hlp hbp hhc ((D.T g).obj X)) (D.mApp hge X) = _
    simp only [mapTwo_smul, moveFst_smul, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    rw [pentRight]
    congr 1
    ring
  have hA : (D.rescale c).pentLeft hgh hlp hal hhc hdp hac hge X =
      ((c a l p : k) * c g h c') • D.pentLeft hgh hlp hal hhc hdp hac hge X := by
    change (D.T p).map ((D.T l).map (D.mApp hgh X)) ◁
          ((c a l p : k) • D.assocCell hal hlp hdp hac X) ≫
        moveFst (D.natCell hlp (D.mApp hgh X)) (D.mApp hac X) ≫
        D.mApp hlp ((D.T h).obj ((D.T g).obj X)) ◁
          ((c g h c' : k) • D.assocCell hgh hhc hac hge X) = _
    simp only [LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [pentLeft]
    congr 1
    ring
  rw [hB, hA, hz hgh hhl hlp hal hgb hbp hhc hdp hac hge X]
  simp only [smul_smul]
  subst hgh hhl hlp
  rw [hz']
  exact mul_smul (α := k) (β := _) _ _ _

variable {G : Type} [Group G] [Finite G] {D : MergeData G M} [∀ g, (D.T g).IsLinear k]
  [IsAlgClosed k]

/-- **The fourth obstruction dies on a finite cover.** -/
theorem exists_surjective_defect_one {z : G → G → G → G → k} (hz : D.Defect z)
    (hm : ∀ {g h u : G} (p : g * h = u) (X : M), IsEquivalence (D.mApp p X)) {X : M}
    (hX : ∀ g, ¬ IsZero (𝟙 ((D.T g).obj X))) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (π : K →* G), Function.Surjective π ∧
      ∃ c : K → K → K → kˣ, ((D.pullback π.toMulHom).rescale c).Defect fun _ _ _ _ ↦ (1 : k) := by
  have hne {o : M} {n : G} {f : o ⟶ (D.T n).obj X} (hf : IsEquivalence f) : 𝟙 f ≠ 0 := fun h0 ↦ by
    obtain ⟨inv, -, ⟨ε⟩⟩ := hf
    exact hX n (IsZero.of_iso (isZero_comp_right k inv ((IsZero.iff_id_eq_zero f).2 h0)) ε.symm)
  have hT {g : G} {x y : M} {f : x ⟶ y} (hf : IsEquivalence f) :
      IsEquivalence ((D.T g).map f) := SymBicatGeneral.isEquivalence_pseudofunctor_map (D.T g) hf
  have hz0 (g h l p : G) : z g h l p ≠ 0 := fun h0 ↦ by
    have h1 := hz (g := g) (h := h) (l := l) (p := p) rfl rfl rfl rfl (mul_assoc g h l).symm rfl
      (mul_assoc h l p).symm rfl (mul_assoc (g * h) l p).symm (by simp [mul_assoc]) X
    rw [h0, zero_smul] at h1
    refine hne ((hT (g := p) (hT (g := l) (hm (g := g) (h := h) rfl X))).comp
      ((hT (g := p) (hm (g := g * h) (h := l) rfl X)).comp
        (hm (g := g * h * l) (h := p) rfl X))) ?_
    have : IsIso (D.pentRight (g := g) (h := h) (l := l) (p := p) rfl rfl rfl rfl
        (mul_assoc g h l).symm rfl (mul_assoc h l p).symm rfl (by simp [mul_assoc]) X) := by
      unfold pentRight
      infer_instance
    exact (cancel_mono _).1 ((Category.id_comp _).trans (h1.trans zero_comp.symm))
  let Z (g h l p : G) : kˣ := Units.mk0 (z g h l p) (hz0 g h l p)
  let e : Shrink.{w} (Additive kˣ) ≃+ Additive kˣ := Shrink.addEquiv
  let Y : Rep.{w} ℤ G := Rep.of (X := Shrink.{w} (Additive kˣ)) 1
  let cc : (Fin 4 → G) → Y := fun g ↦ e.symm (Additive.ofMul (Z (g 0) (g 1) (g 2) (g 3)))
  have hcc : inhomogeneousCochains.d Y 4 cc = 0 := by
    funext x
    apply e.injective
    have h5 := hz.five (g := x 0) (h := x 1) (l := x 2) (p := x 3) (q := x 4)
      rfl rfl rfl rfl rfl (mul_assoc (x 0) (x 1) (x 2)).symm rfl (mul_assoc _ _ _).symm rfl
      (mul_assoc _ _ _).symm rfl (by simp [mul_assoc]) (by simp [mul_assoc]) rfl
      (by simp [mul_assoc]) (by simp [mul_assoc]) rfl (by simp [mul_assoc]) (by simp [mul_assoc])
      (by simp [mul_assoc]) X
      (hne ((hT (hT (hT (hm rfl X)))).comp ((hT (hT (hm rfl X))).comp
        ((hT (hm rfl X)).comp (hm rfl X)))))
    have hZ : Z (x 0) (x 1) (x 2) (x 3) * Z (x 0) (x 1) (x 2 * x 3) (x 4) *
        Z (x 0 * x 1) (x 2) (x 3) (x 4) =
      Z (x 1) (x 2) (x 3) (x 4) * Z (x 0) (x 1 * x 2) (x 3) (x 4) *
        Z (x 0) (x 1) (x 2) (x 3 * x 4) := Units.ext h5
    have c₀ : Fin.contractNth 0 (· * ·) x = ![x 0 * x 1, x 2, x 3, x 4] := by
      funext i; fin_cases i <;> rfl
    have c₁ : Fin.contractNth 1 (· * ·) x = ![x 0, x 1 * x 2, x 3, x 4] := by
      funext i; fin_cases i <;> rfl
    have c₂ : Fin.contractNth 2 (· * ·) x = ![x 0, x 1, x 2 * x 3, x 4] := by
      funext i; fin_cases i <;> rfl
    have c₃ : Fin.contractNth 3 (· * ·) x = ![x 0, x 1, x 2, x 3 * x 4] := by
      funext i; fin_cases i <;> rfl
    have c₄ : Fin.contractNth 4 (· * ·) x = ![x 0, x 1, x 2, x 3] := by
      funext i; fin_cases i <;> rfl
    have cs : (fun i : Fin 4 ↦ x i.succ) = ![x 1, x 2, x 3, x 4] := by
      funext i; fin_cases i <;> rfl
    have h := congrArg Additive.ofMul hZ
    simp only [ofMul_mul] at h
    rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_five, cs, c₀, c₁, c₂, c₃, c₄]
    simp only [Y, MonoidHom.one_apply, Module.End.one_apply, map_add, map_zsmul, cc,
      AddEquiv.apply_symm_apply, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
    refine Eq.trans ?_ (map_zero e).symm
    rw [← sub_eq_zero] at h
    rw [← neg_eq_zero, ← h]
    abel_nf
  obtain ⟨K, _, _, π, hπ, b, hb⟩ := exists_surjective_comp_eq_d_units Y e cc hcc
  refine ⟨K, inferInstance, inferInstance, π, hπ, fun g h l ↦ (e (b ![g, h, l])).toMul⁻¹, ?_⟩
  have : ∀ a, ((D.pullback π.toMulHom).T a).IsLinear k := fun a ↦ inferInstanceAs ((D.T _).IsLinear k)
  refine Defect.rescale (Defect.pullback hz π.toMulHom) _ fun g h l p ↦ ?_
  have hd := congrArg e (congrFun hb ![g, h, l, p])
  have c₀ : Fin.contractNth 0 (· * ·) ![g, h, l, p] = ![g * h, l, p] := by
    funext i; fin_cases i <;> rfl
  have c₁ : Fin.contractNth 1 (· * ·) ![g, h, l, p] = ![g, h * l, p] := by
    funext i; fin_cases i <;> rfl
  have c₂ : Fin.contractNth 2 (· * ·) ![g, h, l, p] = ![g, h, l * p] := by
    funext i; fin_cases i <;> rfl
  have c₃ : Fin.contractNth 3 (· * ·) ![g, h, l, p] = ![g, h, l] := by
    funext i; fin_cases i <;> rfl
  have cs : (fun i : Fin 3 ↦ ![g, h, l, p] i.succ) = ![h, l, p] := by
    funext i; fin_cases i <;> rfl
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_four, cs, c₀, c₁, c₂, c₃] at hd
  simp only [Y, Rep.res, MonoidHom.one_apply, MonoidHom.comp_apply,
    Module.End.one_apply, map_add, map_zsmul, cc, AddEquiv.apply_symm_apply, Function.comp_apply,
    Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl] at hd
  norm_num at hd
  suffices (e (b ![g, h, l])).toMul⁻¹ * (e (b ![g, h * l, p])).toMul⁻¹ *
      (e (b ![h, l, p])).toMul⁻¹ * Z (π g) (π h) (π l) (π p) =
      (e (b ![g * h, l, p])).toMul⁻¹ * (e (b ![g, h, l * p])).toMul⁻¹ by
    simpa [Z] using congrArg Units.val this
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_toMul]
  rw [← hd]
  abel

end HigherFusion.Reduction.MergeData
