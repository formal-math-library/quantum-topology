/-
Lemmas only: the shifts of the categories form a group, and exact graded functors commute with all.
-/
import Canon.Lemmas.FloerLinks.Webster.ShiftExact
import Canon.Lemmas.FloerLinks.Webster.Isotopy.SliceFunctor

/-!
# Composites of shifts

The shift `(a)[t]` followed by `(a')[t']` is `(a + a')[t + t']`, so in the category of classes of
functors the shifts of a row are invertible.  A functor that commutes with `[1]` and with every
`(a)`, as exact graded functors do, hence commutes with every `(a)[t]`.

## Main results

* `FloerLinks.Webster.classOf_shiftAll_comp`
* `FloerLinks.Webster.classOf_shiftAll_natural`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

/-- Lowering degrees by `a`, then by `a'`, lowers them by `a + a'`. -/
def gradingShiftAddIso (a a' : ℤ) :
    gradingShift C Q D ls ν (-a) ⋙ gradingShift C Q D ls ν (-a') ≅
      gradingShift C Q D ls ν (-(a + a')) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    { hom := ⟨LinearMap.id, fun n x (hx : x ∈ M.obj.deg (n - -a' - -a)) => by
        show x ∈ M.obj.deg (n - -(a + a'))
        rwa [show n - -(a + a') = n - -a' - -a by omega]⟩
      inv := ⟨LinearMap.id, fun n x (hx : x ∈ M.obj.deg (n - -(a + a'))) => by
        show x ∈ M.obj.deg (n - -a' - -a)
        rwa [show n - -a' - -a = n - -(a + a') by omega]⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- The same on complexes, term by term. -/
def regradeAdd (a a' : ℤ) :
    regrade C Q D a ⋙ regrade C Q D a' ≅ regrade C Q D (ls := ls) (ν := ν) (a + a') :=
  NatIso.ofComponents (fun X => HomologicalComplex.Hom.isoOfComponents
    (fun i => (gradingShiftAddIso C Q D ls ν a a').app (X.X i))
    fun i j _ => ((gradingShiftAddIso C Q D ls ν a a').hom.naturality (X.d i j)).symm)
    fun f => HomologicalComplex.hom_ext _ _ fun i =>
      (gradingShiftAddIso C Q D ls ν a a').hom.naturality (f.f i)

/-- The shifts `(a)[t]` and `(a')[t']` of all complexes compose to `(a + a')[t + t']`. -/
def complexShiftAdd (a t a' t' : ℤ) :
    (shiftFunctor (CochainComplex (Mod C Q D ls ν) ℤ) t ⋙ regrade C Q D a) ⋙
        (shiftFunctor _ t' ⋙ regrade C Q D a') ≅
      shiftFunctor (CochainComplex (Mod C Q D ls ν) ℤ) (t + t') ⋙ regrade C Q D (a + a') :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((regrade C Q D a).commShiftIso t').symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (regradeAdd C Q D ls ν a a')) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (shiftFunctorAdd (CochainComplex (Mod C Q D ls ν) ℤ) t t').symm _

/-- No shift of all complexes. -/
def complexShiftZero :
    shiftFunctor (CochainComplex (Mod C Q D ls ν) ℤ) (0 : ℤ) ⋙ regrade C Q D 0 ≅ 𝟭 _ :=
  Functor.isoWhiskerRight (shiftFunctorZero _ ℤ) _ ≪≫ Functor.leftUnitor _ ≪≫
    (regradeZero C Q D).symm

/-- The shifts of `C↑` compose by adding. -/
def shiftComplexAdd (a t a' t' : ℤ) :
    shiftComplex C Q D ls ν a t ⋙ shiftComplex C Q D ls ν a' t' ≅
      shiftComplex C Q D ls ν (a + a') (t + t') :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk _ ((complexShiftAdd C Q D ls ν a t a' t').app K.obj))
    fun f => ObjectProperty.hom_ext _ ((complexShiftAdd C Q D ls ν a t a' t').hom.naturality f.hom)

/-- No shift of `C↑`. -/
def shiftComplexZero : shiftComplex C Q D ls ν 0 0 ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk _ ((complexShiftZero C Q D ls ν).app K.obj))
    fun f => ObjectProperty.hom_ext _ ((complexShiftZero C Q D ls ν).hom.naturality f.hom)

/-- The shifts of a block compose by adding. -/
def derivedShiftAdd (a t a' t' : ℤ) :
    shift C Q D ls ν a t ⋙ shift C Q D ls ν a' t' ≅ shift C Q D ls ν (a + a') (t + t') :=
  (Localization.whiskeringLeftFunctor' (scaledQuasiIso C Q D ls ν).Q
    (scaledQuasiIso C Q D ls ν) (ScaledDerivedCategory C Q D ls ν)).preimageIso
      (NatIso.ofComponents (fun K => (scaledQuasiIso C Q D ls ν).Q.mapIso
        ((shiftComplexAdd C Q D ls ν a t a' t').app K)) fun {K L} f => by
        refine (((scaledQuasiIso C Q D ls ν).Q.map_comp _ _).symm.trans ?_).trans
          ((scaledQuasiIso C Q D ls ν).Q.map_comp _ _)
        exact congrArg _ ((shiftComplexAdd C Q D ls ν a t a' t').hom.naturality f))

/-- No shift of a block. -/
def derivedShiftZero : shift C Q D ls ν 0 0 ≅ 𝟭 _ :=
  (Localization.whiskeringLeftFunctor' (scaledQuasiIso C Q D ls ν).Q
    (scaledQuasiIso C Q D ls ν) (ScaledDerivedCategory C Q D ls ν)).preimageIso
      (NatIso.ofComponents (fun K => (scaledQuasiIso C Q D ls ν).Q.mapIso
        ((shiftComplexZero C Q D ls ν).app K)) fun {K L} f => by
        refine (((scaledQuasiIso C Q D ls ν).Q.map_comp _ _).symm.trans ?_).trans
          ((scaledQuasiIso C Q D ls ν).Q.map_comp _ _)
        exact congrArg _ ((shiftComplexZero C Q D ls ν).hom.naturality f))

/-- The shifts of `𝒱^λ` compose by adding. -/
def shiftAllAdd (a t a' t' : ℤ) :
    shiftAll C Q D ls a t ⋙ shiftAll C Q D ls a' t' ≅ shiftAll C Q D ls (a + a') (t + t') :=
  NatIso.ofComponents
    (fun X => Pi.isoMk fun ν => (derivedShiftAdd C Q D ls ν a t a' t').app (X ν))
    fun f => funext fun ν => (derivedShiftAdd C Q D ls ν a t a' t').hom.naturality (f ν)

/-- No shift of `𝒱^λ`. -/
def shiftAllZero : shiftAll C Q D ls 0 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => Pi.isoMk fun ν => (derivedShiftZero C Q D ls ν).app (X ν))
    fun f => funext fun ν => (derivedShiftZero C Q D ls ν).hom.naturality (f ν)

variable {ls}

/-- The classes of shifts compose by adding. -/
theorem classOf_shiftAll_comp (a t a' t' : ℤ) :
    classOf (shiftAll C Q D ls a t) ≫ classOf (shiftAll C Q D ls a' t') =
      classOf (shiftAll C Q D ls (a + a') (t + t')) :=
  (classOf_comp _ _).trans (classOf_eq_iff.2 ⟨shiftAllAdd C Q D ls a t a' t'⟩)

/-- No shift is the identity class. -/
theorem classOf_shiftAll_zero : classOf (shiftAll C Q D ls 0 0) = 𝟙 (⟨ls⟩ : LabelRow C Q D) :=
  classOf_eq_iff.2 ⟨shiftAllZero C Q D ls⟩

variable {C Q D} {ls' : Fin l' → I → ℕ} {Φ : Cat C Q D ls ⥤ Cat C Q D ls'}

/-- An exact graded functor commutes with every shift `(a)[t]`. -/
theorem classOf_shiftAll_natural (h : IsExactGraded C Q D Φ) (a t : ℤ) :
    classOf (shiftAll C Q D ls a t) ≫ classOf Φ = classOf Φ ≫ classOf (shiftAll C Q D ls' a t) := by
  obtain ⟨⟨e, -⟩, hg⟩ := h
  let σ := fun (b s : ℤ) => classOf (shiftAll C Q D ls b s)
  let σ' := fun (b s : ℤ) => classOf (shiftAll C Q D ls' b s)
  have hadd : ∀ b s b' s', σ b s ≫ σ b' s' = σ (b + b') (s + s') := classOf_shiftAll_comp C Q D
  have hadd' : ∀ b s b' s', σ' b s ≫ σ' b' s' = σ' (b + b') (s + s') :=
    classOf_shiftAll_comp C Q D
  have one : σ 0 1 ≫ classOf Φ = classOf Φ ≫ σ' 0 1 := classOf_eq_iff.2 ⟨e⟩
  have hz : σ 0 0 ≫ classOf Φ = classOf Φ ≫ σ' 0 0 := by
    simp [σ, σ', classOf_shiftAll_zero]
  have neg : σ 0 (-1) ≫ classOf Φ = classOf Φ ≫ σ' 0 (-1) := by
    calc σ 0 (-1) ≫ classOf Φ
        = σ 0 (-1) ≫ classOf Φ ≫ σ' 0 1 ≫ σ' 0 (-1) := by
          rw [hadd', show (1 : ℤ) + -1 = 0 by rfl, add_zero]
          simp [σ', classOf_shiftAll_zero]
      _ = σ 0 (-1) ≫ σ 0 1 ≫ classOf Φ ≫ σ' 0 (-1) := by rw [← reassoc_of% one]
      _ = classOf Φ ≫ σ' 0 (-1) := by
          rw [← Category.assoc, hadd, show (-1 : ℤ) + 1 = 0 by rfl, add_zero]
          simp [σ, classOf_shiftAll_zero]
  have step : ∀ s s', σ 0 s ≫ classOf Φ = classOf Φ ≫ σ' 0 s →
      σ 0 s' ≫ classOf Φ = classOf Φ ≫ σ' 0 s' →
      σ 0 (s + s') ≫ classOf Φ = classOf Φ ≫ σ' 0 (s + s') := fun s s' hs hs' => by
    have e₁ : σ 0 s ≫ σ 0 s' = σ 0 (s + s') := by simpa using hadd 0 s 0 s'
    have e₂ : σ' 0 s ≫ σ' 0 s' = σ' 0 (s + s') := by simpa using hadd' 0 s 0 s'
    rw [← e₁, ← e₂, Category.assoc, hs', reassoc_of% hs]
  have htime : σ 0 t ≫ classOf Φ = classOf Φ ≫ σ' 0 t := by
    induction t with
    | zero => exact hz
    | succ n ih => exact step _ _ ih one
    | pred n ih => simpa [sub_eq_add_neg] using step _ _ ih neg
  have hgrade : σ a 0 ≫ classOf Φ = classOf Φ ≫ σ' a 0 := classOf_eq_iff.2 ⟨(hg a).some⟩
  have e₁ : σ a 0 ≫ σ 0 t = σ a t := by simpa using hadd a 0 0 t
  have e₂ : σ' a 0 ≫ σ' 0 t = σ' a t := by simpa using hadd' a 0 0 t
  show σ a t ≫ classOf Φ = classOf Φ ≫ σ' a t
  rw [← e₁, ← e₂, Category.assoc, htime, reassoc_of% hgrade]

end FloerLinks.Webster

end
