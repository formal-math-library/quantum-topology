import Canon.Lemmas.InfinityCat.MarkedCylinder
import Canon.Lemmas.InfinityCat.MarkedDescent.RelativeNerveShift

/-!
# Base change of relative nerves over a simplicial set

The pullback along `p : K' ⟶ K` of the relative nerve of a diagram over `K`, or of the
contravariant one, is the relative nerve of the pulled back diagram.  So sections descend along
the projection of the pullback as soon as they do along the map of the pulled back diagram.

## Main results

* `InfinityCat.RelativeNerveShift.descends_toBase`.
* `InfinityCat.relativeContravariantNerve.exists_isIso_family`.
* `InfinityCat.relativeContravariantNerve.descends_toBase`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Export (RelativeNerveSimplex relativeNerve)
open InfinityCat.MappingFamily (family toBase toFamily)

namespace InfinityCat

variable {I : Type u} [SmallCategory I] {K K' X S : SSet.{u}} (p : K' ⟶ K) {q : X ⟶ S}

namespace RelativeNerveShift

variable {P P' : I ⥤ SSet.{u}} {ε : P ⟶ (Functor.const I).obj K}
  {ε' : P' ⟶ (Functor.const I).obj K'}

/-- The image of a component is the face of the image of the simplex. -/
theorem app_family (ε : P ⟶ (Functor.const I).obj K) {n k : SimplexCategory}
    (s : RelativeNerveSimplex P n) (θ : k ⟶ n) :
    (ε.app _).app (op k) (s.family k θ) =
      K.map θ.op ((desc ε).app (op n) (show (relativeNerve P).obj (op n) from s)) := by
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality (s.chain.map
    (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k.len)))))) (op k)) (s.family k θ)).symm.trans
      ?_).trans (NatTrans.naturality_apply (ε.app _) θ.op _)
  exact congrArg ((ε.app _).app (op k)) (compat_id s θ)

/-- Descent along the pullback of a relative nerve from descent along that of the pulled back
diagram. -/
theorem descends_toBase (hq : InnerFibration q) (v : K' ⟶ S) (α : P' ⟶ P)
    (hα : ∀ i, α.app i ≫ ε.app i = ε'.app i ≫ p)
    (hsep : ∀ i n (x y : (P'.obj i).obj n), (α.app i).app n x = (α.app i).app n y →
      (ε'.app i).app n x = (ε'.app i).app n y → x = y)
    (hex : ∀ i n (x : (P.obj i).obj n) (z : K'.obj n), (ε.app i).app n x = p.app n z →
      ∃ y, (α.app i).app n y = x ∧ (ε'.app i).app n y = z)
    (h : MarkedPair.Descends q v (desc ε')) :
    MarkedPair.Descends q v (toBase (desc ε) p) := by
  let m : relativeNerve P' ⟶ relativeNerve P := map (𝟭 I) α
  have hm : m ≫ desc ε = desc ε' ≫ p := by
    ext n s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hα _) n) _
  obtain ⟨e, he₁, he₂⟩ : ∃ e : relativeNerve P' ⟶ (family (desc ε) p : SSet.{u}),
      e ≫ toFamily (desc ε) p = m ∧ e ≫ toBase (desc ε) p = desc ε' :=
    ⟨Subcomplex.lift (lift m (desc ε')) (by
      rintro n _ ⟨s, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm n) s), rfl, rfl⟩
  have hbij : ∀ n, Function.Bijective (e.app n) := by
    intro n
    constructor
    · intro s t hst
      have h₁ : m.app n s = m.app n t := by
        rw [← he₁]
        exact congrArg ((toFamily (desc ε) p).app n) hst
      have h₂ : (desc ε').app n s = (desc ε').app n t := by
        rw [← he₂]
        exact congrArg ((toBase (desc ε) p).app n) hst
      obtain ⟨c, f, hf⟩ := s
      obtain ⟨c', f', hf'⟩ := t
      obtain rfl : c = c' := congrArg RelativeNerveSimplex.chain h₁
      refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
      refine hsep _ _ _ _ ?_ ?_
      · exact congrFun (congrFun (eq_of_heq (RelativeNerveSimplex.ext_iff.1 h₁).2) k) θ
      · exact ((app_family ε' ⟨c, f, hf⟩ θ).trans (congrArg (K'.map θ.op) h₂)).trans
          (app_family ε' ⟨c, f', hf'⟩ θ).symm
    · intro w
      let s : RelativeNerveSimplex P n.unop := w.1.1
      have hy : ∀ (k : SimplexCategory) (θ : k ⟶ n.unop), ∃ y,
          (α.app _).app (op k) y = s.family k θ ∧ (ε'.app _).app (op k) y = K'.map θ.op w.1.2 := by
        intro k θ
        refine hex _ _ _ _ ((app_family ε s θ).trans ?_)
        exact (congrArg (K.map θ.op) w.2).trans (NatTrans.naturality_apply p θ.op w.1.2).symm
      choose y hy₁ hy₂ using hy
      let t : RelativeNerveSimplex P' n.unop :=
        { chain := s.chain
          family := y
          compat := fun k l ψ θ => by
            refine hsep _ _ _ _ ?_ ?_
            · refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) (op l))
                (y l (ψ ≫ θ))).trans (congrArg ((P.map _).app (op l)) (hy₁ l (ψ ≫ θ)))).trans ?_
              refine (s.compat k l ψ θ).trans ?_
              rw [← hy₁ k θ]
              exact (NatTrans.naturality_apply (α.app _) ψ.op (y k θ)).symm
            · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ε'.naturality (s.chain.map
                (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))))) (op l))
                (y l (ψ ≫ θ))).trans ((hy₂ l (ψ ≫ θ)).trans ?_)
              refine Eq.trans ?_ ((congrArg (K'.map ψ.op) (hy₂ k θ)).symm.trans
                (NatTrans.naturality_apply (ε'.app _) ψ.op (y k θ)).symm)
              rw [op_comp, Functor.map_comp_apply] }
      refine ⟨t, Subtype.ext (Prod.ext ?_ ?_)⟩
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app he₁ n) t).trans ?_
        exact RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext (hy₁ k)))
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app he₂ n) t).trans ?_
        exact (hy₂ n.unop (𝟙 _)).trans (K'.map_id_apply n w.1.2)
  have : ∀ n, IsIso (e.app n) := fun n => (isIso_iff_bijective _).2 (hbij n)
  have : IsIso e := NatIso.isIso_of_isIso_app e
  have he : inv e ≫ desc ε' = toBase (desc ε) p := by rw [← he₂, IsIso.inv_hom_id_assoc]
  rw [← he]
  exact h.comp (MarkedPair.descends_of_isIso hq (inv e))

end RelativeNerveShift

namespace relativeContravariantNerve

variable {P P' : Iᵒᵖ ⥤ SSet.{u}} {ε : P ⟶ (Functor.const Iᵒᵖ).obj K}
  {ε' : P' ⟶ (Functor.const Iᵒᵖ).obj K'}

/-- The image of a component is the face of the image of the simplex. -/
theorem app_family (ε : P ⟶ (Functor.const Iᵒᵖ).obj K) {n k : SimplexCategory}
    (s : ContravariantNerveSimplex P n) (θ : k ⟶ n) :
    (ε.app _).app (op k) (s.family k θ) =
      K.map θ.op ((desc ε).app (op n) (show (relativeContravariantNerve P).obj (op n) from s)) := by
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (ε.naturality (s.chain.map
    (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).op) (op k)) (s.family k θ)).symm.trans
      ?_).trans (NatTrans.naturality_apply (ε.app _) θ.op _)
  exact congrArg ((ε.app _).app (op k)) (compat_id s θ)

/-- **The pullback of a contravariant relative nerve is the relative nerve of the pulled back
diagram.** -/
theorem exists_isIso_family (α : P' ⟶ P)
    (hα : ∀ i, α.app i ≫ ε.app i = ε'.app i ≫ p)
    (hsep : ∀ i n (x y : (P'.obj i).obj n), (α.app i).app n x = (α.app i).app n y →
      (ε'.app i).app n x = (ε'.app i).app n y → x = y)
    (hex : ∀ i n (x : (P.obj i).obj n) (z : K'.obj n), (ε.app i).app n x = p.app n z →
      ∃ y, (α.app i).app n y = x ∧ (ε'.app i).app n y = z) :
    ∃ e : relativeContravariantNerve P' ⟶ (family (desc ε) p : SSet.{u}), IsIso e ∧
      e ≫ toFamily (desc ε) p = map (𝟭 I) α ∧ e ≫ toBase (desc ε) p = desc ε' := by
  let m : relativeContravariantNerve P' ⟶ relativeContravariantNerve P := map (𝟭 I) α
  have hm : m ≫ desc ε = desc ε' ≫ p := by
    ext n s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hα _) n) _
  obtain ⟨e, he₁, he₂⟩ : ∃ e : relativeContravariantNerve P' ⟶ (family (desc ε) p : SSet.{u}),
      e ≫ toFamily (desc ε) p = m ∧ e ≫ toBase (desc ε) p = desc ε' :=
    ⟨Subcomplex.lift (lift m (desc ε')) (by
      rintro n _ ⟨s, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm n) s), rfl, rfl⟩
  have hbij : ∀ n, Function.Bijective (e.app n) := by
    intro n
    constructor
    · intro s t hst
      have h₁ : m.app n s = m.app n t := by
        rw [← he₁]
        exact congrArg ((toFamily (desc ε) p).app n) hst
      have h₂ : (desc ε').app n s = (desc ε').app n t := by
        rw [← he₂]
        exact congrArg ((toBase (desc ε) p).app n) hst
      obtain ⟨c, f, hf⟩ := s
      obtain ⟨c', f', hf'⟩ := t
      obtain rfl : c = c' := congrArg ContravariantNerveSimplex.chain h₁
      refine ContravariantNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
      refine hsep _ _ _ _ ?_ ?_
      · exact congrFun (congrFun (eq_of_heq (ContravariantNerveSimplex.ext_iff.1 h₁).2) k) θ
      · exact ((app_family ε' ⟨c, f, hf⟩ θ).trans (congrArg (K'.map θ.op) h₂)).trans
          (app_family ε' ⟨c, f', hf'⟩ θ).symm
    · intro w
      let s : ContravariantNerveSimplex P n.unop := w.1.1
      have hy : ∀ (k : SimplexCategory) (θ : k ⟶ n.unop), ∃ y,
          (α.app _).app (op k) y = s.family k θ ∧ (ε'.app _).app (op k) y = K'.map θ.op w.1.2 := by
        intro k θ
        refine hex _ _ _ _ ((app_family ε s θ).trans ?_)
        exact (congrArg (K.map θ.op) w.2).trans (NatTrans.naturality_apply p θ.op w.1.2).symm
      choose y hy₁ hy₂ using hy
      let t : ContravariantNerveSimplex P' n.unop :=
        { chain := s.chain
          family := y
          compat := fun k l ψ θ => by
            refine hsep _ _ _ _ ?_ ?_
            · refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) (op l))
                (y l (ψ ≫ θ))).trans (congrArg ((P.map _).app (op l)) (hy₁ l (ψ ≫ θ)))).trans ?_
              refine (s.compat k l ψ θ).trans ?_
              rw [← hy₁ k θ]
              exact (NatTrans.naturality_apply (α.app _) ψ.op (y k θ)).symm
            · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ε'.naturality (s.chain.map
                (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (ψ.toOrderHom 0))))).op) (op l))
                (y l (ψ ≫ θ))).trans ((hy₂ l (ψ ≫ θ)).trans ?_)
              refine Eq.trans ?_ ((congrArg (K'.map ψ.op) (hy₂ k θ)).symm.trans
                (NatTrans.naturality_apply (ε'.app _) ψ.op (y k θ)).symm)
              rw [op_comp, Functor.map_comp_apply] }
      refine ⟨t, Subtype.ext (Prod.ext ?_ ?_)⟩
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app he₁ n) t).trans ?_
        exact ContravariantNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext (hy₁ k)))
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app he₂ n) t).trans ?_
        exact (hy₂ n.unop (𝟙 _)).trans (K'.map_id_apply n w.1.2)
  have : ∀ n, IsIso (e.app n) := fun n => (isIso_iff_bijective _).2 (hbij n)
  exact ⟨e, NatIso.isIso_of_isIso_app e, he₁, he₂⟩

/-- Descent along the pullback of a contravariant relative nerve from descent along that of the
pulled back diagram. -/
theorem descends_toBase (hq : InnerFibration q) (v : K' ⟶ S) (α : P' ⟶ P)
    (hα : ∀ i, α.app i ≫ ε.app i = ε'.app i ≫ p)
    (hsep : ∀ i n (x y : (P'.obj i).obj n), (α.app i).app n x = (α.app i).app n y →
      (ε'.app i).app n x = (ε'.app i).app n y → x = y)
    (hex : ∀ i n (x : (P.obj i).obj n) (z : K'.obj n), (ε.app i).app n x = p.app n z →
      ∃ y, (α.app i).app n y = x ∧ (ε'.app i).app n y = z)
    (h : MarkedPair.Descends q v (desc ε')) :
    MarkedPair.Descends q v (toBase (desc ε) p) := by
  obtain ⟨e, he, -, he₂⟩ := exists_isIso_family p α hα hsep hex
  have he' : inv e ≫ desc ε' = toBase (desc ε) p := by rw [← he₂, IsIso.inv_hom_id_assoc]
  rw [← he']
  exact h.comp (MarkedPair.descends_of_isIso hq (inv e))

end relativeContravariantNerve

end InfinityCat
