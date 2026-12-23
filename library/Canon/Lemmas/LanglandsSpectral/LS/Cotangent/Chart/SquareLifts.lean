import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Lifts of squares with prescribed sides

A square in the total space of a left fibration moves along a homotopy of its image so that the
two sides over the ends of the first interval and the one over the end of the second follow
homotopies prescribed for them.

## Main results

* `LanglandsSpectral.exists_square_lift`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace LanglandsSpectral

/-- The side of a square over a vertex of the first interval. -/
abbrev squareSide (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

variable {Y B : SSet.{u}} {q : Y ⟶ B}

/-- **A square follows a homotopy with prescribed homotopies on three sides.** -/
theorem exists_square_lift (hq : leftFibrations q)
    (base : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ B) (v : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y)
    (hv : v ≫ q = ι₀ ≫ base) (b : Fin 2 → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y))
    (t : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Y) (hb : ∀ i, b i ≫ q = squareSide i ▷ Δ[1] ≫ base)
    (ht : t ≫ q = ι₁ ▷ Δ[1] ≫ base) (hb₀ : ∀ i, ι₀ ≫ b i = squareSide i ≫ v)
    (ht₀ : ι₀ ≫ t = ι₁ ≫ v) (hc : ∀ i, squareSide 1 ≫ b i = squareSide i ≫ t) :
    ∃ L : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y,
      L ≫ q = base ∧ ι₀ ≫ L = v ∧ (∀ i, squareSide i ▷ Δ[1] ≫ L = b i) ∧
        ι₁ ▷ Δ[1] ≫ L = t := by
  let T : (Δ[1] : SSet.{u}).Subcomplex :=
    Subcomplex.range (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
  let c : ∀ (i : Fin 2) (n : SimplexCategoryᵒᵖ), (Δ[1] : SSet.{u}).obj n := fun i n =>
    stdSimplex.const 1 i n
  have hc' : ∀ (i : Fin 2) (n : SimplexCategoryᵒᵖ) {K : SSet.{u}} (x : K.obj n),
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : K ⟶ (Δ[1] : SSet.{u})).app n x = c i n :=
    fun i n _ _ => stdSimplex.ext _ _ fun _ => rfl
  have hT : ∀ (n : SimplexCategoryᵒᵖ) (x : (T : SSet.{u}).obj n), x.1 = c 1 n := by
    rintro n ⟨x, w, rfl⟩
    exact hc' 1 n w
  let sq := (Subcomplex.unionProd.isPushout (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) T).map
    (tensorRight (Δ[1] : SSet.{u}))
  let u₂ : ((∂Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y :=
    (α_ _ _ _).hom ≫ HigherCat.boundaryOneTensorDesc (b 0) (b 1)
  have hbd : ∀ (n : SimplexCategoryᵒᵖ) (s : (∂Δ[1] : SSet.{u}).obj n), ∃ i : Fin 2,
      s.1 = c i n ∧
        ∀ y, (HigherCat.boundaryOneTensorDesc (b 0) (b 1)).app n (s, y) = (b i).app n y := by
    intro n s
    refine ⟨stdSimplex.asOrderHom s.1 0, ?_, fun y => ?_⟩
    · induction n using Opposite.rec with | _ n => ?_
      induction n using SimplexCategory.rec with | _ n => ?_
      ext a
      exact congrArg Fin.val (HigherCat.boundaryOne_asOrderHom_eq s a 0)
    · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (stdSimplex.asOrderHom s.1 0) with h | h
      · exact (if_pos h).trans (by rw [h])
      · exact (if_neg (fun e => zero_ne_one (e.symm.trans h))).trans (by rw [h])
  obtain ⟨u, hu₁, hu₂⟩ : ∃ u : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd T : SSet.{u}) ⊗
        Δ[1] ⟶ Y,
      Subcomplex.unionProd.ι₁ _ T ▷ Δ[1] ≫ u = fst _ _ ▷ Δ[1] ≫ t ∧
        Subcomplex.unionProd.ι₂ _ T ▷ Δ[1] ≫ u = u₂ := by
    refine ⟨sq.desc (fst _ _ ▷ Δ[1] ≫ t) u₂ ?_, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
    ext n ⟨⟨s, x⟩, y⟩
    obtain ⟨i, hi, he⟩ := hbd n s
    refine Eq.trans ?_ (he _).symm
    change t.app n (s.1, y) = (b i).app n (x.1, y)
    rw [hi, hT n x]
    exact (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ Y => φ.app n y) (hc i)).symm
  have e₁ : ∀ (n : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj n) (x : (T : SSet.{u}).obj n) y,
      u.app n ((Subcomplex.unionProd.ι₁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) T).app n (s, x), y) =
        t.app n (s, y) :=
    fun n s x y => congrArg (fun φ => φ.app n ((s, x), y)) hu₁
  have e₂ : ∀ (n : SimplexCategoryᵒᵖ) (s : (∂Δ[1] : SSet.{u}).obj n) (x y : _),
      u.app n ((Subcomplex.unionProd.ι₂ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) T).app n (s, x), y) =
        (HigherCat.boundaryOneTensorDesc (b 0) (b 1)).app n (s, (x, y)) :=
    fun n s x y => congrArg (fun φ => φ.app n ((s, x), y)) hu₂
  have side : ∀ (i : Fin 2) (n : SimplexCategoryᵒᵖ) (x : (Δ[1] : SSet.{u}).obj n),
      (squareSide i).app n x = (c i n, x) := fun i n x => Prod.ext (hc' i n x) rfl
  have top : ∀ (n : SimplexCategoryᵒᵖ) (x : (Δ[1] : SSet.{u}).obj n),
      (ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]).app n x = (x, c 1 n) :=
    fun n x => Prod.ext rfl (hc' 1 n x)
  obtain ⟨L, hL, hLu, hL₀⟩ := hq.exists_homotopy_lift
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd T).ι base u v
    (by
      apply sq.hom_ext
      · ext n ⟨⟨s, x⟩, y⟩
        refine (congrArg (q.app n) (e₁ n s x y)).trans
          ((congrArg (fun φ => φ.app n (s, y)) ht).trans ?_)
        change base.app n ((ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]).app n s, y) =
          base.app n ((s, x.1), y)
        rw [top n s, hT n x]
      · ext n ⟨⟨s, x⟩, y⟩
        obtain ⟨i, hi, he⟩ := hbd n s
        refine (congrArg (q.app n) ((e₂ n s x y).trans (he (x, y)))).trans
          ((congrArg (fun φ => φ.app n (x, y)) (hb i)).trans ?_)
        change base.app n ((squareSide i).app n x, y) = base.app n ((s.1, x), y)
        rw [side i n x, hi])
    hv (by
      apply (Subcomplex.unionProd.isPushout (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) T).hom_ext
      · ext n ⟨s, x⟩
        refine Eq.trans ?_ (e₁ n s x _).symm
        refine Eq.trans ?_ (congrArg (fun φ => φ.app n s) ht₀).symm
        change v.app n (s, x.1) = v.app n ((ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]).app n s)
        rw [top n s, hT n x]
      · ext n ⟨s, x⟩
        obtain ⟨i, hi, he⟩ := hbd n s
        refine Eq.trans ?_ ((e₂ n s x _).trans (he (x, _))).symm
        refine Eq.trans ?_ (congrArg (fun φ => φ.app n x) (hb₀ i)).symm
        change v.app n (s.1, x) = v.app n ((squareSide i).app n x)
        rw [side i n x, hi])
  refine ⟨L, hL, hL₀, fun i => ?_, ?_⟩
  · ext n ⟨x, y⟩
    have hi : c i n ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
      intro hs
      obtain ⟨j, hj⟩ := (by decide : ∀ i : Fin 2, ∃ j : Fin 2, j ≠ i) i
      obtain ⟨a, ha⟩ := hs j
      exact hj ha.symm
    obtain ⟨j, hj, he⟩ := hbd n ⟨c i n, hi⟩
    obtain rfl : i = j := congrArg (fun z => stdSimplex.asOrderHom z 0) hj
    refine Eq.trans ?_ ((congrArg (fun φ => φ.app n
      ((Subcomplex.unionProd.ι₂ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) T).app n (⟨c i n, hi⟩, x),
        y)) hLu).trans ((e₂ n ⟨c i n, hi⟩ x y).trans (he (x, y))))
    change L.app n ((squareSide i).app n x, y) = L.app n ((c i n, x), y)
    rw [side i n x]
  · ext n ⟨x, y⟩
    have h₁ : c 1 n ∈ T.obj n := ⟨stdSimplex.const 0 0 n, hc' 1 n _⟩
    refine Eq.trans ?_ ((congrArg (fun φ => φ.app n
      ((Subcomplex.unionProd.ι₁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) T).app n (x, ⟨c 1 n, h₁⟩),
        y)) hLu).trans (e₁ n x ⟨c 1 n, h₁⟩ y))
    change L.app n ((ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]).app n x, y) = L.app n ((x, c 1 n), y)
    rw [top n x]

end LanglandsSpectral

end
