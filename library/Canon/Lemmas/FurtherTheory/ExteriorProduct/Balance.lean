import Canon.Lemmas.FurtherTheory.ExteriorProduct.Edges
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# Tensor products of squares are balanced

A map out of the two-sided bar construction of monoidal functors that is the tensor product of the
entries of the squares on the images of its objects inverts the edges that are coCartesian over the
base: these multiply neighbouring entries, and the tensor product of all entries stays the same.

## Main results

* `FurtherTheory.ExteriorProduct.isInvertibleEdge_app_of_value`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.ExteriorProduct

variable {E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}
  {ω : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1)}

/-- An edge of squares that is coCartesian over the base has an invertible edge of values: the
squares are given by `s`, with the coCartesian edges `v` out of their top families. -/
theorem isInvertibleEdge_square (hq : IsCoCartesianFibration q)
    (hω₁ : ω ≫ arrowEnd _ 1 = SSet.const (NDelta.corolla 1)) {Z : SSet.{u}}
    {v : Z ⟶ coCartesianArrows q} {s : Z ⟶ rightSelfTensored (selfTensored.toBase q)}
    (h : v ≫ (coCartesianArrows q).ι ≫
        CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map q) =
      s ≫ CartesianMonoidalCategory.lift
        (rightSelfTensored.source (selfTensored.toBase q) ≫ selfTensored.source q)
        (rightSelfTensored.toBase (selfTensored.toBase q) ≫ ω)) {e : Z _⦋1⦌}
    (he : IsCoCartesianEdge (rightSelfTensored.toBase (selfTensored.toBase q)) (s.app _ e)) :
    IsInvertibleEdge (Edge.mk' ((v ≫ (coCartesianArrows q).ι ≫ arrowEnd E 1).app _ e)) := by
  have := quasicategory_nDelta_one.{u}
  have hS := selfTensored.isCoCartesianFibration_toBase hq
  have := hq.1
  have : Quasicategory E := quasicategory_of_innerFibration q
  have h₀ := selfTensored.isCoCartesianEdge_source hq (isCoCartesianEdge_source hS he)
  have h₁ := congrArg (· ≫ fst _ _) h
  have h₂ := congrArg (· ≫ snd _ _) h
  simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
  have hv : (v ≫ (coCartesianArrows q).ι ≫ arrowEnd E 1) ≫ q = SSet.const (NDelta.corolla 1) := by
    rw [Category.assoc, Category.assoc, ← map_arrowEnd, reassoc_of% h₂, hω₁, comp_const, comp_const]
  have ht : IsCoCartesianEdge q ((v ≫ (coCartesianArrows q).ι ≫ arrowEnd E 1).app _ e) :=
    isCoCartesianEdge_end hq.1
      ((congrArg (fun φ : Z ⟶ E => IsCoCartesianEdge q (φ.app _ e)) h₁).mpr h₀)
  refine (isInvertibleEdge_iff_edge _).2
    (IsCoCartesianEdge.isInvertibleEdge_of_base hq.1 (Edge.mk' _) ht ?_)
  change (NDelta.{u} 1).IsInvertibleEdge
    (((v ≫ (coCartesianArrows q).ι ≫ arrowEnd E 1) ≫ q).app _ e)
  rw [hv]
  refine ⟨(Edge.InvStruct.invStructId (NDelta.corolla.{u} 1)).ofEq ?_⟩
  exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (NDelta.{u} 1).map g.op _)
    (Subsingleton.elim _ _)

variable {A B C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

/-- **Tensor products of squares are balanced**: a map out of the bar construction that is the
tensor product of the entries of the squares on the images of the objects carries the edges that are
coCartesian over the base to invertible edges. -/
theorem isInvertibleEdge_app_of_value (hq : IsDeltaMonoidal 1 q)
    (hω : ω ≫ arrowEnd _ 0 = NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked.{u})
    (hω₁ : ω ≫ arrowEnd _ 1 = SSet.const (NDelta.corolla 1)) (hp : IsCoCartesianFibration p)
    (hqB : IsCoCartesianFibration qB) (hqC : IsCoCartesianFibration qC)
    (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g)
    (hhB : IsMonoidalFunctor qB q hB) (hhC : IsMonoidalFunctor qC q hC) (hfg : f ≫ hB = g ≫ hC)
    {P : pullback (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ⟶
      (deltaUnderlying 1 q : SSet.{u})}
    (hP : AreNaturallyEquivalent
      (pullback.fst
        (CartesianMonoidalCategory.lift
          (pullback.fst (rightModuleOfFunctor.toAlgebra qB f)
              (leftModuleOfFunctor.toAlgebra qC g) ≫
            rightModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB)
          (pullback.snd (rightModuleOfFunctor.toAlgebra qB f)
              (leftModuleOfFunctor.toAlgebra qC g) ≫
            leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC))
        (pullback.snd ((coCartesianArrows q).ι ≫
            CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map q))
          (CartesianMonoidalCategory.lift
            (rightSelfTensored.source (selfTensored.toBase q) ≫ selfTensored.source q)
            (rightSelfTensored.toBase (selfTensored.toBase q) ≫ ω)) ≫
          CartesianMonoidalCategory.lift
            ((rightSelfTensored (selfTensored.toBase q)).ι ≫
              (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad q))
            (rightSelfTensored.toOperad (selfTensored.toBase q) ≫ (selfTensored q).ι)) ≫
        P ≫ (deltaUnderlying 1 q).ι)
      (pullback.snd _ _ ≫ pullback.fst _ _ ≫ (coCartesianArrows q).ι ≫ arrowEnd E 1))
    {e : (pullback (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) e) :
    IsInvertibleEdge (Edge.mk' (P.app _ e)) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory E := quasicategory_of_innerFibration q
  obtain ⟨h₁, h₂⟩ := isCoCartesianEdge_components hp hqB hqC hf hg he
  obtain ⟨x, hx, hn⟩ := (areNaturallyEquivalent_iff_exists
    (trivialFibrations_bar hq hω hhB hhC hfg)).1 hP
  have hx₁ := congrArg (fun φ => φ ≫ fst _ _ ≫ arrowEnd E 0) hx
  have hx₂ := congrArg (fun φ => φ ≫ snd _ _ ≫ arrowEnd E 0) hx
  simp only [Category.assoc, lift_fst_assoc, lift_snd_assoc, rightModuleOfFunctor.arrow,
    leftModuleOfFunctor.arrow, map_arrowEnd] at hx₁ hx₂
  have hsq : IsCoCartesianEdge (rightSelfTensored.toBase (selfTensored.toBase q))
      ((x ≫ pullback.snd _ _).app _ e) :=
    isCoCartesianEdge_of_sides hq
      ((congrArg (fun φ : pullback _ _ ⟶ E => IsCoCartesianEdge q (φ.app _ e)) hx₁).mpr
        (hhB.2 _ h₁))
      ((congrArg (fun φ : pullback _ _ ⟶ E => IsCoCartesianEdge q (φ.app _ e)) hx₂).mpr
        (hhC.2 _ h₂))
  have hl := leftModuleOfFunctor.isIsofibration_toAlgebra (f := g) hp hqC
  have : InnerFibration (leftModuleOfFunctor.toAlgebra qC g) := hl.2.2.1
  have := (ModuleReversal.isCoCartesianFibration_module hf hp hqB).1
  have : Quasicategory (rightModuleOfFunctor qB f) :=
    quasicategory_of_innerFibration (rightModuleOfFunctor.toAlgebra qB f ≫ p)
  have : InnerFibration (pullback.fst (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) :=
    ⟨MorphismProperty.pullback_fst _ _ InnerFibration.mem⟩
  have : Quasicategory (pullback (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) := quasicategory_of_innerFibration
    (pullback.fst (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g))
  have hi : IsInvertibleEdge ((Edge.mk' e).map (P ≫ (deltaUnderlying 1 q).ι)) :=
    (isInvertibleEdge_map_iff_of_areNaturallyEquivalent hn (Edge.mk' e)).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (isInvertibleEdge_square hc hω₁
        (v := x ≫ pullback.fst _ _) (s := x ≫ pullback.snd _ _)
        (by rw [Category.assoc, Category.assoc, pullback.condition]) hsq))
  obtain ⟨d, hd, hdi⟩ := exists_invertible_fibre_edge (q := q) hi (s := NDelta.corolla 1) (by
    change ((P ≫ (deltaUnderlying 1 q).ι) ≫ q).app _ e = _
    rw [Category.assoc, fibre_ι_comp, comp_const]
    exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (NDelta.{u} 1).map g.op _)
      (Subsingleton.elim _ _))
  obtain rfl : d = P.app _ e := Subtype.ext hd
  exact hdi

end FurtherTheory.ExteriorProduct
