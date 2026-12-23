import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartExact

/-!
# The points of a chart

Let a chart of a quotient stack be a closed subscheme of the spectrum of `B`. The geometric points
of schemes over the spectrum of `B` that lie over the chart are geometric points of the stack. Their
étale neighbourhoods over the spectrum of `B` are cofinal among those over the stack.

## Main results

* `WebsterWilliamson.QuotientStack.initial_chartNeighbourhood`
-/

open CategoryTheory Limits Functor

noncomputable section

namespace WebsterWilliamson

namespace QuotientStack

open LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

/-- A geometric point of a scheme over the spectrum of `B` that lies over the spectrum of `B ⧸ I`,
as a geometric point of a quotient stack. -/
def chartPoint (P : GeometricPoint (affineStack k B) F) (hP : P.scheme.ideal I ≤ P.prime.asIdeal) :
    GeometricPoint S F :=
  ⟨(chartFibre F hx).obj P.scheme, Ideal.Quotient.liftₐ _ P.value hP, P.value_comp_structureMap⟩

variable {P Q : GeometricPoint (affineStack k B) F}

theorem ideal_le_of_hom (f : P ⟶ Q) (hQ : Q.scheme.ideal I ≤ Q.prime.asIdeal) :
    P.scheme.ideal I ≤ P.prime.asIdeal := by
  rw [← map_ideal I f.1, Ideal.map_le_iff_le_comap]
  exact hQ.trans (congrArg PrimeSpectrum.asIdeal (GeometricPoint.comap_prime f)).ge

/-- The maps of points over a chart as maps of points over a quotient stack. -/
def chartPointMap (f : P ⟶ Q) (hP : P.scheme.ideal I ≤ P.prime.asIdeal)
    (hQ : Q.scheme.ideal I ≤ Q.prime.asIdeal) : chartPoint hx P hP ⟶ chartPoint hx Q hQ :=
  ⟨(chartFibre F hx).map f.1, isEtale_chartFibre_map hx f.2.1, Ideal.Quotient.algHom_ext _ f.2.2⟩

/-- The étale neighbourhoods of a point over a chart as étale neighbourhoods over a quotient
stack. -/
def chartNeighbourhood (hP : P.scheme.ideal I ≤ P.prime.asIdeal) :
    Over P ⥤ Over (chartPoint hx P hP) where
  obj W := Over.mk (chartPointMap hx W.hom (ideal_le_of_hom W.hom hP) hP)
  map f := Over.homMk (chartPointMap hx f.left _ _) (Subtype.ext
    (((chartFibre F hx).map_comp ..).symm.trans
      (congrArg (chartFibre F hx).map (congrArg Subtype.val (Over.w f)))))
  map_id W := Over.OverMorphism.ext (Subtype.ext ((chartFibre F hx).map_id W.left.scheme))
  map_comp f g := Over.OverMorphism.ext (Subtype.ext
    ((chartFibre F hx).map_comp f.left.1 g.left.1))

variable [IsAlgClosed F]

/-- Every étale neighbourhood over the quotient stack contains one from the chart. -/
theorem exists_chartNeighbourhood_hom (hP : P.scheme.ideal I ≤ P.prime.asIdeal)
    (W : Over (chartPoint hx P hP)) : ∃ V, Nonempty ((chartNeighbourhood hx hP).obj V ⟶ W) := by
  obtain ⟨q, f, h, hf, e, Q, hQ⟩ := exists_isEtale_chartFibre W.hom.2.1 W.left.prime
  obtain ⟨z, hz, hz'⟩ := ((chartFibre F hx).obj q).exists_value Q
  have h₁ : z.comp h.algHom = W.left.value := by
    refine W.left.eq_value ?_ fun a ha ↦ hz' _ ?_
    · rw [AlgHom.comp_assoc, h.comp_structureMap, hz]
    · rw [← hQ] at ha
      exact ha
  let π := Ideal.Quotient.mkₐ k (q.ideal I)
  have h₂ : (z.comp π).comp f.algHom = P.value := by
    have h₃ : z.comp ((chartFibre F hx).map f).algHom = (chartPoint hx P hP).value :=
      (congrArg (fun g ↦ z.comp (Hom.algHom g)) e.symm).trans ((AlgHom.comp_assoc ..).symm.trans
        ((congrArg (AlgHom.comp · _) h₁).trans W.hom.2.2))
    exact congrArg (AlgHom.comp · (Ideal.Quotient.mkₐ k (P.scheme.ideal I))) h₃
  let V : Over P := Over.mk (Y := ⟨q, z.comp π, hz⟩) ⟨f, hf, h₂⟩
  have h₃ : (chartPoint hx V.left (ideal_le_of_hom V.hom hP)).value = z :=
    Ideal.Quotient.algHom_ext _ rfl
  exact ⟨V, ⟨Over.homMk ⟨h, .of_comp W.hom.2.1 (e ▸ isEtale_chartFibre_map hx hf),
    (congrArg (AlgHom.comp · h.algHom) h₃).trans h₁⟩ (Subtype.ext e)⟩⟩

/-- The étale neighbourhoods over a chart are cofinal. -/
theorem initial_chartNeighbourhood (hP : P.scheme.ideal I ≤ P.prime.asIdeal) :
    (chartNeighbourhood hx hP).Initial := by
  refine initial_of_exists_of_isCofiltered _ (exists_chartNeighbourhood_hom hx hP)
    fun {W V} s t ↦ ?_
  obtain ⟨Q, a, ha⟩ := ((chartNeighbourhood hx hP).obj V).left.exists_comp_eq W.hom.2.1
    (congrArg Subtype.val (s.w.trans t.w.symm)) (s.left.2.2.trans t.left.2.2.symm)
  obtain ⟨V', ⟨b⟩⟩ := exists_chartNeighbourhood_hom hx (ideal_le_of_hom V.hom hP) (Over.mk a)
  refine ⟨Over.mk (V'.hom ≫ V.hom), Over.homMk V'.hom, Over.OverMorphism.ext (Subtype.ext ?_)⟩
  have hb : b.left.1 ≫ a.1 = (chartFibre F hx).map V'.hom.1 := congrArg Subtype.val (Over.w b)
  exact (congrArg (· ≫ s.left.1) hb.symm).trans ((Category.assoc ..).trans
    ((congrArg (b.left.1 ≫ ·) ha).trans ((Category.assoc ..).symm.trans
      (congrArg (· ≫ t.left.1) hb))))

end QuotientStack

end WebsterWilliamson
