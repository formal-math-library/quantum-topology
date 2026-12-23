import Canon.Lemmas.InfinityCat.MarkedDescent.NervePullback
import Canon.Lemmas.InfinityCat.Replacement.Basic

/-!
# Base change of replacements

The pullback along `p : K' ⟶ K` of the replacement of a diagram over `K` is the replacement of
the pulled back diagram.  So sections descend along the projection of the pullback as soon as
they do along the map of the pulled back diagram.

## Main results

* `InfinityCat.replacement.descends_toBase`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MappingFamily (family toBase toFamily)

noncomputable section

namespace InfinityCat.replacement

variable {J : Type u} [SmallCategory J] {K K' X S : SSet.{u}} (p : K' ⟶ K) {q : X ⟶ S}
  {P P' : Jᵒᵖ ⥤ SSet.{u}} {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}
  {ε' : P' ⟶ (Functor.const Jᵒᵖ).obj K'}

/-- Descent along the pullback of a replacement from descent along that of the pulled back
diagram. -/
theorem descends_toBase (hq : InnerFibration q) (v : K' ⟶ S) (α : P' ⟶ P)
    (hα : ∀ i, α.app i ≫ ε.app i = ε'.app i ≫ p)
    (hsep : ∀ i n (x y : (P'.obj i).obj n), (α.app i).app n x = (α.app i).app n y →
      (ε'.app i).app n x = (ε'.app i).app n y → x = y)
    (hex : ∀ i n (x : (P.obj i).obj n) (z : K'.obj n), (ε.app i).app n x = p.app n z →
      ∃ y, (α.app i).app n y = x ∧ (ε'.app i).app n y = z)
    (h : MarkedPair.Descends q v (desc ε')) :
    MarkedPair.Descends q v (toBase (desc ε) p) := by
  let m : replacement P' ⟶ replacement P := map (𝟭 J) α
  have hm : m ≫ desc ε = desc ε' ≫ p := by
    ext n s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hα _) n) _
  obtain ⟨e, he₁, he₂⟩ : ∃ e : replacement P' ⟶ (family (desc ε) p : SSet.{u}),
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
      obtain ⟨c, x⟩ := s
      obtain ⟨c', y⟩ := t
      obtain rfl : c = c' := congrArg ReplacementSimplex.chain h₁
      exact ReplacementSimplex.ext rfl (heq_of_eq
        (hsep _ _ _ _ (eq_of_heq (ReplacementSimplex.ext_iff.1 h₁).2) h₂))
    · intro w
      let s : ReplacementSimplex P n.unop := w.1.1
      obtain ⟨y, hy₁, hy₂⟩ := hex (op (s.chain.obj (Fin.last n.unop.len))) n s.value w.1.2 w.2
      let t : ReplacementSimplex P' n.unop := { chain := s.chain, value := y }
      refine ⟨t, Subtype.ext (Prod.ext ?_ ?_)⟩
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app he₁ n) t).trans ?_
        exact ReplacementSimplex.ext rfl (heq_of_eq hy₁)
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app he₂ n) t).trans hy₂
  have : ∀ n, IsIso (e.app n) := fun n => (isIso_iff_bijective _).2 (hbij n)
  have : IsIso e := NatIso.isIso_of_isIso_app e
  have he : inv e ≫ desc ε' = toBase (desc ε) p := by rw [← he₂, IsIso.inv_hom_id_assoc]
  rw [← he]
  exact h.comp (MarkedPair.descends_of_isIso hq (inv e))

end InfinityCat.replacement
