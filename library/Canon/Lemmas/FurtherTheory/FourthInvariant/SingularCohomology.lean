import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.Lemmas.AlgebraicTopology.SimplicialCochain
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Kan
import Canon.TensorCat.Picard.ClassifyingCohomology

/-!
# The cohomology of the classifying space as singular cohomology

The classifying space `|BK|` of a categorical group `K` is the realisation of its nerve.  Its
singular cohomology is that of the functions on the simplices of the nerve: the class of a singular
cocycle goes to that of its values on the characteristic maps of these simplices.

## Main results

* `FurtherTheory.FourthInvariant.exists_singularCohomology_addEquiv`
-/

open CategoryTheory Opposite Simplicial

noncomputable section

universe u v t

namespace FurtherTheory.FourthInvariant

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K] {A : Type t}
  [AddCommGroup A]

/-- **The cohomology `Hⁿ(BK, A)` is the singular cohomology of the classifying space**, the
realisation of the nerve: the class of a singular cocycle `c` goes to that of the cocycle `d` of its
values on the characteristic maps of the simplices. -/
theorem exists_singularCohomology_addEquiv (n : ℕ) :
    ∃ e : (SSet.toTop.obj (classifyingSSet K)).singularCohomology A n ≃+
        classifyingCohomology K A n,
      ∀ (c : (SSet.toTop.obj (classifyingSSet K)).singularCocycles A n)
        (d : (coboundary K A n).ker),
        (∀ x, d.1 x = c.1 ((sSetTopAdj.unit.app (classifyingSSet K)).app (op ⦋n⦌) x)) →
          e (QuotientAddGroup.mk c) = classifyingCohomology.mk d := by
  let S := classifyingSSet K
  have : S.KanComplex := FurtherNotions.CategoricalGroupNerve.kanComplex_classifyingSSet
  let η : S ⟶ TopCat.toSSet.obj (SSet.toTop.obj S) := sSetTopAdj.unit.app S
  obtain ⟨ν, h₁, h₂⟩ := HigherCat.IsWeakEquivalence.exists_homotopyInverse (f := η)
    (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit S)
  obtain ⟨H₁⟩ := HigherCat.nonempty_homotopy_of_mk_eq h₁
  obtain ⟨H₂⟩ := HigherCat.nonempty_homotopy_of_mk_eq h₂
  let r : (SSet.toTop.obj S).singularCocycles A n →+ (coboundary K A n).ker :=
    AddMonoidHom.mk' (fun c => ⟨fun x => c.1 (η.app _ x), funext fun x =>
      (SSet.sum_comp_app η c.1 x).trans (congrFun c.2 _)⟩) fun _ _ => rfl
  have hr : ((SSet.toTop.obj S).singularCoboundaries A n).addSubgroupOf
      ((SSet.toTop.obj S).singularCocycles A n) ≤
        ((coboundaries K A n).addSubgroupOf (coboundary K A n).ker).comap r := fun c hc => by
    cases n with
    | zero =>
      have hc : c.1 = 0 := AddSubgroup.mem_bot.1 hc
      exact AddSubgroup.mem_bot.2 (funext fun x => congrFun hc _)
    | succ n =>
      obtain ⟨b, hb⟩ := hc
      exact ⟨fun x => b (η.app _ x), funext fun x =>
        (SSet.sum_comp_app η b x).trans (congrFun hb _)⟩
  have hinj : Function.Injective (QuotientAddGroup.map _ _ r hr) :=
    (injective_iff_map_eq_zero _).2 fun q => QuotientAddGroup.induction_on q fun c hc => by
      refine (QuotientAddGroup.eq_zero_iff _).2 ?_
      replace hc := (QuotientAddGroup.eq_zero_iff _).1 hc
      cases n with
      | zero =>
        have hc : (r c).1 = 0 := AddSubgroup.mem_bot.1 hc
        exact AddSubgroup.mem_bot.2 (funext fun y =>
          (SSet.eq_of_homotopy H₂ (congrFun c.2) y).symm.trans (congrFun hc (ν.app _ y)))
      | succ n =>
        obtain ⟨b, hb⟩ := hc
        obtain ⟨b', hb'⟩ := SSet.exists_sub_eq_of_homotopy H₂ (congrFun c.2)
        refine ⟨(fun y => b (ν.app _ y)) - b', (map_sub _ _ _).trans (funext fun y => ?_)⟩
        have h := (SSet.sum_comp_app ν b y).trans (congrFun hb (ν.app _ y))
        exact (congrArg₂ (· - ·) h (hb' y).symm).trans (sub_sub_cancel _ _)
  have hsurj : Function.Surjective (QuotientAddGroup.map _ _ r hr) := fun q =>
    QuotientAddGroup.induction_on q fun d => by
      refine ⟨QuotientAddGroup.mk ⟨fun y => d.1 (ν.app _ y), funext fun y =>
        (SSet.sum_comp_app ν d.1 y).trans (congrFun d.2 _)⟩, QuotientAddGroup.eq.2 ?_⟩
      cases n with
      | zero =>
        exact AddSubgroup.mem_bot.2 (funext fun x =>
          neg_add_eq_zero.2 (SSet.eq_of_homotopy H₁ (congrFun d.2) x))
      | succ n =>
        obtain ⟨b, hb⟩ := SSet.exists_sub_eq_of_homotopy H₁ (congrFun d.2)
        refine ⟨-b, (map_neg _ _).trans (funext fun x => ?_)⟩
        exact (congrArg Neg.neg (hb x).symm).trans ((neg_sub _ _).trans (sub_eq_neg_add _ _))
  exact ⟨AddEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun c d hd =>
    congrArg _ (Subtype.ext (funext fun x => (hd x).symm))⟩

end FurtherTheory.FourthInvariant
