import Canon.Lemmas.InfinityCat.LeftModuleFamily.SegalParts

/-!
# Arrows of left modules over the map that forgets a set

For a module over a symmetric monoidal infinity-category, a family of coCartesian arrows of left
modules over the map that forgets `{1, …, n}` is given, relative to a simplicial subset of its
parameters, by its end and the objects of `q` at its start.  The two families of arrows of the left
modules are filled as squares over the interval: those to the objects of `q` end over `{*}` and
those to the algebra end in a constant family.

See more: Lurie, *Higher algebra*, Section 4.2.2 and Proposition 2.1.2.4.

## Main results

* `InfinityCat.leftModuleFamily.exists_forget_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open InfinityCat.HomInitial (endMap)

namespace InfinityCat

/-- The start of the maps that forget the steps. -/
theorem forgetSteps_arrowEnd_zero :
    nervePairArrow (MarkedFin.forgetSteps.{u} (() : Unit)) ≫ arrowEnd NFin.{u} 0 =
      uncurry (NMarked.addSteps.{u} ()) ≫ NMarked.collapse := by
  rw [leftModuleFamily.uncurry_addSteps]
  exact (nervePairArrow_arrowEnd (MarkedFin.forgetSteps.{u} ())).1.trans rfl

/-- The end of the maps that forget the steps. -/
theorem forgetSteps_arrowEnd_one :
    nervePairArrow (MarkedFin.forgetSteps.{u} (() : Unit)) ≫ arrowEnd NFin.{u} 1 =
      snd _ _ ≫ NMarked.collapse :=
  (nervePairArrow_arrowEnd (MarkedFin.forgetSteps.{u} ())).2.trans rfl

/-- The start of the maps that keep the steps. -/
theorem keepSteps_arrowEnd_zero :
    nervePairArrow (MarkedFin.keepSteps.{u} (() : Unit)) ≫ arrowEnd NFin.{u} 0 =
      uncurry (NMarked.addSteps.{u} ()) ≫ NMarked.collapse := by
  rw [leftModuleFamily.uncurry_addSteps]
  exact (nervePairArrow_arrowEnd (MarkedFin.keepSteps.{u} ())).1.trans rfl

/-- The end of the maps that keep the steps. -/
theorem keepSteps_arrowEnd_one :
    nervePairArrow (MarkedFin.keepSteps.{u} (() : Unit)) ≫ arrowEnd NFin.{u} 1 =
      fst _ _ ≫ NDelta.cut 1 := by
  rw [← NMarked.cut_collapse]
  exact (nervePairArrow_arrowEnd (MarkedFin.keepSteps.{u} ())).2.trans rfl

namespace leftModuleFamily

variable {V M K : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) (h : IsCommutativeModule q s r)

include h

/-- The squares of arrows to the objects of `q` over the map that forgets a set. -/
theorem exists_object_squares (C : K.Subcomplex) (n : ℕ)
    (hA : Δ[1] ⊗ (C : SSet.{u}) ⟶ leftModuleFamily q s r A)
    (hAb : hA ≫ toBase q s r A = fst _ _ ≫ forgetMap n)
    (G : NDelta.{u} 1 ⊗ (Δ[1] ⊗ K) ⟶ M)
    (hG : G ≫ s = (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫ uncurry (NMarked.addSteps ()))
    (hGA : (NDelta.{u} 1 ◁ (Δ[1] ◁ C.ι)) ≫ G = (NDelta.{u} 1 ◁ hA) ≫ value q s r A)
    (c : Δ[1] ⊗ K ⟶ V) (hc : c ≫ q = fst _ _ ≫ forgetMap n ≫ NMarked.collapse)
    (hcA : Δ[1] ◁ C.ι ≫ c = hA ≫ toAlgebra q s r A)
    (e : Fin 2 → (NDelta.{u} 1 ⊗ K ⟶ (coCartesianArrows q : SSet.{u})))
    (he₀ : ∀ j, e j ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 =
      (NDelta.{u} 1 ◁ endMap j K) ≫ G ≫ r)
    (he₁ : ∀ j, e j ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = snd _ _ ≫ endMap j K ≫ c)
    (heq : ∀ j, e j ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
      (NDelta.{u} 1 ◁ (endMap j K ≫ fst _ _ ≫ forgetMap n)) ≫
        nervePairArrow (MarkedFin.forgetSteps ()))
    (heC : ∀ j, (NDelta.{u} 1 ◁ C.ι) ≫ e j =
      (NDelta.{u} 1 ◁ (endMap j (C : SSet.{u}) ≫ hA)) ≫ objectEdges q s r A) :
    ∃ l : NDelta.{u} 1 ⊗ (Δ[1] ⊗ K) ⟶ (coCartesianArrows q : SSet.{u}),
      l ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = G ≫ r ∧
      l ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = snd _ _ ≫ c ∧
      l ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
        (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫ nervePairArrow (MarkedFin.forgetSteps ()) ∧
      (NDelta.{u} 1 ◁ (Δ[1] ◁ C.ι)) ≫ l = (NDelta.{u} 1 ◁ hA) ≫ objectEdges q s r A ∧
      ∀ j, (NDelta.{u} 1 ◁ endMap j K) ≫ l = e j := by
  let B := NDelta.{u} 1 ⊗ K
  let C' : B.Subcomplex := C.preimage (snd _ _)
  let out : (C' : SSet.{u}) ⟶ NDelta.{u} 1 ⊗ (C : SSet.{u}) :=
    lift (C'.ι ≫ fst _ _) (Subcomplex.lift (C'.ι ≫ snd _ _) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2))
  let inc : NDelta.{u} 1 ⊗ (C : SSet.{u}) ⟶ (C' : SSet.{u}) :=
    Subcomplex.lift (NDelta.{u} 1 ◁ C.ι) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2.2)
  let sw := swapOuter Δ[1] (NDelta.{u} 1) K
  let f : Δ[1] ⊗ B ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u} :=
    sw ≫ (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫ nervePairArrow (MarkedFin.forgetSteps ())
  have hrq : (G ≫ r) ≫ q = (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫
      nervePairArrow (MarkedFin.forgetSteps ()) ≫ arrowEnd NFin.{u} 0 := by
    rw [Category.assoc, h.comp_eq, ← Category.assoc, hG, Category.assoc]
    exact congrArg (_ ≫ ·) forgetSteps_arrowEnd_zero.symm
  have hcq : (snd _ _ ≫ c) ≫ q = (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫
      nervePairArrow (MarkedFin.forgetSteps ()) ≫ arrowEnd NFin.{u} 1 := by
    rw [Category.assoc, hc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) forgetSteps_arrowEnd_one).symm
    rfl
  have hf : endMap 1 B ≫ f ≫ arrowEnd NFin.{u} 1 = SSet.const (NFin.pt 0) := by
    refine Eq.trans ?_ (comp_const (snd _ _ : B ⟶ K) (NFin.pt 0))
    rw [← const_pt_collapse, ← endMap_one_forgetMap n]
    refine (congrArg (fun φ => endMap 1 B ≫ sw ≫ φ) hcq.symm).trans ?_
    exact congrArg (fun φ => snd _ _ ≫ endMap 1 K ≫ φ) hc
  obtain ⟨l, hla, hlf, hlC, hle⟩ := h.isSymmetricMonoidal.exists_square_over_zero C' f hf
    ![sw ≫ G ≫ r, sw ≫ snd _ _ ≫ c]
    (fun i => by
      fin_cases i
      · exact congrArg (sw ≫ ·) hrq
      · exact congrArg (sw ≫ ·) hcq)
    (Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ hA) ≫ objectEdges q s r A) e
    (fun i => by
      fin_cases i
      · refine (congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ hA) ≫ φ)
          (((congrArg (· ≫ arrowEnd V 0) (Subcomplex.lift_ι _ (range_objectArrows_le A))).trans
            (objectArrows_sides A).1))).trans ?_
        exact (congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ φ ≫ r) hGA.symm).trans rfl
      · refine (congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ hA) ≫ φ)
          (((congrArg (· ≫ arrowEnd V 1) (Subcomplex.lift_ι _ (range_objectArrows_le A))).trans
            (objectArrows_sides A).2.1))).trans ?_
        exact (congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ snd _ _ ≫ φ) hcA.symm).trans rfl)
    ((congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ hA) ≫ φ)
      (((congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map q)
        (Subcomplex.lift_ι _ (range_objectArrows_le A))).trans (objectArrows_sides A).2.2))).trans
      ((congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ φ) ≫
        nervePairArrow (MarkedFin.forgetSteps ())) hAb).trans rfl))
    (fun j i => by
      fin_cases i
      · exact he₀ j
      · exact (he₁ j).trans rfl)
    (fun j => (heq j).trans rfl)
    (fun j => (congrArg (out ≫ ·) (heC j).symm).trans rfl)
  let sw' := swapOuter (NDelta.{u} 1) Δ[1] K
  refine ⟨sw' ≫ l, ?_, ?_, ?_, ?_, fun j => hle j⟩
  · exact (congrArg (sw' ≫ ·) (hla 0)).trans rfl
  · exact (congrArg (sw' ≫ ·) (hla 1)).trans rfl
  · exact (congrArg (sw' ≫ ·) hlf).trans rfl
  · exact (congrArg (fun φ => swapOuter (NDelta.{u} 1) Δ[1] (C : SSet.{u}) ≫ Δ[1] ◁ inc ≫ φ)
      hlC).trans rfl

/-- The squares of arrows to the algebra over the map that forgets a set. -/
theorem exists_algebra_squares (C : K.Subcomplex) (n : ℕ)
    (hA : Δ[1] ⊗ (C : SSet.{u}) ⟶ leftModuleFamily q s r A)
    (hAb : hA ≫ toBase q s r A = fst _ _ ≫ forgetMap n)
    (b : K ⟶ leftModuleFamily q s r A) (hb : b ≫ toBase q s r A = SSet.const (NMarked.pt 0))
    (hAe : endMap 1 (C : SSet.{u}) ≫ hA = C.ι ≫ b)
    (G : NDelta.{u} 1 ⊗ (Δ[1] ⊗ K) ⟶ M)
    (hG : G ≫ s = (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫ uncurry (NMarked.addSteps ()))
    (hGA : (NDelta.{u} 1 ◁ (Δ[1] ◁ C.ι)) ≫ G = (NDelta.{u} 1 ◁ hA) ≫ value q s r A)
    (hGb : (NDelta.{u} 1 ◁ endMap 1 K) ≫ G = (NDelta.{u} 1 ◁ b) ≫ value q s r A)
    (hGc : ∀ x : (NDelta.{u} 1 ⊗ K) _⦋0⦌, IsCoCartesianEdge s
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫
        swapOuter Δ[1] (NDelta.{u} 1) K ≫ G))) :
    ∃ l : NDelta.{u} 1 ⊗ (Δ[1] ⊗ K) ⟶ (coCartesianArrows q : SSet.{u}),
      l ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = G ≫ r ∧
      l ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = fst _ _ ≫ algebraFamily q A ∧
      l ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
        (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫ nervePairArrow (MarkedFin.keepSteps ()) ∧
      (NDelta.{u} 1 ◁ (Δ[1] ◁ C.ι)) ≫ l = (NDelta.{u} 1 ◁ hA) ≫ algebraEdges q s r A ∧
      (NDelta.{u} 1 ◁ endMap 1 K) ≫ l = (NDelta.{u} 1 ◁ b) ≫ algebraEdges q s r A := by
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  let B := NDelta.{u} 1 ⊗ K
  let C' : B.Subcomplex := C.preimage (snd _ _)
  let out : (C' : SSet.{u}) ⟶ NDelta.{u} 1 ⊗ (C : SSet.{u}) :=
    lift (C'.ι ≫ fst _ _) (Subcomplex.lift (C'.ι ≫ snd _ _) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2))
  let inc : NDelta.{u} 1 ⊗ (C : SSet.{u}) ⟶ (C' : SSet.{u}) :=
    Subcomplex.lift (NDelta.{u} 1 ◁ C.ι) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2.2)
  let sw := swapOuter Δ[1] (NDelta.{u} 1) K
  let f : Δ[1] ⊗ B ⟶ (ihom (Δ[1] : SSet.{u})).obj NFin.{u} :=
    sw ≫ (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫ nervePairArrow (MarkedFin.keepSteps ())
  have hrq : (G ≫ r) ≫ q = (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫
      nervePairArrow (MarkedFin.keepSteps ()) ≫ arrowEnd NFin.{u} 0 := by
    rw [Category.assoc, h.comp_eq, ← Category.assoc, hG, Category.assoc]
    exact congrArg (_ ≫ ·) keepSteps_arrowEnd_zero.symm
  have haq : (fst _ _ ≫ algebraFamily q A) ≫ q = (NDelta.{u} 1 ◁ (fst Δ[1] K ≫ forgetMap n)) ≫
      nervePairArrow (MarkedFin.keepSteps ()) ≫ arrowEnd NFin.{u} 1 := by
    rw [Category.assoc, algebraFamily_comp]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) keepSteps_arrowEnd_one).symm
    rfl
  obtain ⟨l, hla, hlf, hlC, hle⟩ := exists_square_to_invertible C' f
    ![sw ≫ G ≫ r, sw ≫ fst _ _ ≫ algebraFamily q A]
    (fun i => by
      fin_cases i
      · exact congrArg (sw ≫ ·) hrq
      · exact congrArg (sw ≫ ·) haq)
    (fun x => by
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (h.isCoCartesianEdge_map _ (hGc x))
      exact SSet.yonedaEquiv_comp (lift (𝟙 Δ[1]) (SSet.const x) ≫ sw ≫ G) r)
    (fun x => by
      refine (congrArg V.IsInvertibleEdge ?_).mpr
        (isInvertibleEdge_degenerateEdge V ((algebraFamily q A).app _ x.1))
      refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_const_one _)
      have e : lift (𝟙 Δ[1]) (SSet.const x) ≫ sw ≫ fst _ _ = SSet.const x.1 := rfl
      exact (congrArg (· ≫ algebraFamily q A) e).trans (const_comp _ _))
    (Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ hA) ≫ algebraEdges q s r A)
    ((NDelta.{u} 1 ◁ b) ≫ algebraEdges q s r A)
    (fun i => by
      fin_cases i
      · refine (congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ hA) ≫ φ)
          (((congrArg (· ≫ arrowEnd V 0) (Subcomplex.lift_ι _ (range_algebraArrows_le A))).trans
            (algebraArrows_sides A).1))).trans ?_
        exact (congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ φ ≫ r) hGA.symm).trans rfl
      · exact (congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ hA) ≫ φ)
          (((congrArg (· ≫ arrowEnd V 1) (Subcomplex.lift_ι _ (range_algebraArrows_le A))).trans
            (algebraArrows_sides A).2.1))).trans rfl)
    ((congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ hA) ≫ φ)
      (((congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map q)
        (Subcomplex.lift_ι _ (range_algebraArrows_le A))).trans (algebraArrows_sides A).2.2))).trans
      ((congrArg (fun φ => Δ[1] ◁ out ≫ swapOuter _ _ _ ≫ (NDelta.{u} 1 ◁ φ) ≫
        nervePairArrow (MarkedFin.keepSteps ())) hAb).trans rfl))
    (fun i => by
      fin_cases i
      · refine ((congrArg ((NDelta.{u} 1 ◁ b) ≫ ·)
          (((congrArg (· ≫ arrowEnd V 0) (Subcomplex.lift_ι _ (range_algebraArrows_le A))).trans
            (algebraArrows_sides A).1)))).trans ?_
        exact (congrArg (· ≫ r) hGb.symm).trans rfl
      · exact ((congrArg ((NDelta.{u} 1 ◁ b) ≫ ·)
          (((congrArg (· ≫ arrowEnd V 1) (Subcomplex.lift_ι _ (range_algebraArrows_le A))).trans
            (algebraArrows_sides A).2.1)))).trans rfl)
    ((congrArg ((NDelta.{u} 1 ◁ b) ≫ ·)
      (((congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map q)
        (Subcomplex.lift_ι _ (range_algebraArrows_le A))).trans (algebraArrows_sides A).2.2))).trans
      ((congrArg (fun φ => (NDelta.{u} 1 ◁ φ) ≫ nervePairArrow (MarkedFin.keepSteps ()))
        (hb.trans (endMap_one_forgetMap (K := K) n).symm)).trans rfl))
    ((congrArg (fun φ => out ≫ (NDelta.{u} 1 ◁ φ) ≫ algebraEdges q s r A) hAe).trans rfl)
  let sw' := swapOuter (NDelta.{u} 1) Δ[1] K
  refine ⟨sw' ≫ l, ?_, ?_, ?_, ?_, hle⟩
  · exact (congrArg (sw' ≫ ·) (hla 0)).trans rfl
  · exact (congrArg (sw' ≫ ·) (hla 1)).trans rfl
  · exact (congrArg (sw' ≫ ·) hlf).trans rfl
  · exact (congrArg (fun φ => swapOuter (NDelta.{u} 1) Δ[1] (C : SSet.{u}) ≫ Δ[1] ◁ inc ≫ φ)
      hlC).trans rfl

/-- **Arrows of left modules that forget a set** extend from their ends and the objects of `q` at
their starts. -/
theorem exists_forget_lift (C : K.Subcomplex) (n : ℕ)
    (hA : Δ[1] ⊗ (C : SSet.{u}) ⟶ leftModuleFamily q s r A)
    (hAb : hA ≫ toBase q s r A = fst _ _ ≫ forgetMap n)
    (hAc : ∀ x : (C : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (toBase q s r A)
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ hA)))
    (c₀ : K ⟶ V) (hc₀ : c₀ ≫ q = SSet.const (NFin.pt n))
    (b : K ⟶ leftModuleFamily q s r A) (hb : b ≫ toBase q s r A = SSet.const (NMarked.pt 0))
    (h₀ : endMap 0 (C : SSet.{u}) ≫ hA ≫ toAlgebra q s r A = C.ι ≫ c₀)
    (h₁ : endMap 1 (C : SSet.{u}) ≫ hA = C.ι ≫ b) :
    ∃ l : Δ[1] ⊗ K ⟶ leftModuleFamily q s r A, l ≫ toBase q s r A = fst _ _ ≫ forgetMap n ∧
      Δ[1] ◁ C.ι ≫ l = hA ∧ endMap 0 K ≫ l ≫ toAlgebra q s r A = c₀ ∧ endMap 1 K ≫ l = b ∧
      ∀ x : K _⦋0⦌, IsCoCartesianEdge (toBase q s r A)
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ l)) := by
  obtain ⟨c, hc, hcA, hc0, hc1, hcc⟩ := h.isSymmetricMonoidal.exists_arrows_to_empty C n
    (hA ≫ toAlgebra q s r A) c₀ (b ≫ toAlgebra q s r A)
    (by rw [Category.assoc, toAlgebra_comp, reassoc_of% hAb])
    hc₀ (by rw [Category.assoc, toAlgebra_comp, reassoc_of% hb, const_pt_collapse])
    h₀ (by rw [reassoc_of% h₁])
  obtain ⟨G, β, hG, hGA, hGb, hGl, hGc, hβ₀, hβ₁, hβq, hβC⟩ :=
    exists_steps_part A h C n hA hAb hAc c₀ hc₀ b hb h₀ h₁
  obtain ⟨l₂, hl₂₀, hl₂₁, hl₂q, hl₂A, hl₂e⟩ := exists_object_squares A h C n hA hAb G hG hGA c hc
    hcA ![β, (NDelta.{u} 1 ◁ b) ≫ objectEdges q s r A]
    (fun j => by
      fin_cases j
      · exact hβ₀
      · refine ((congrArg ((NDelta.{u} 1 ◁ b) ≫ ·)
          (((congrArg (· ≫ arrowEnd V 0) (Subcomplex.lift_ι _ (range_objectArrows_le A))).trans
            (objectArrows_sides A).1)))).trans ?_
        exact (congrArg (· ≫ r) hGb.symm).trans rfl)
    (fun j => by
      fin_cases j
      · exact hβ₁.trans (congrArg (snd _ _ ≫ ·) hc0.symm)
      · refine ((congrArg ((NDelta.{u} 1 ◁ b) ≫ ·)
          (((congrArg (· ≫ arrowEnd V 1) (Subcomplex.lift_ι _ (range_objectArrows_le A))).trans
            (objectArrows_sides A).2.1)))).trans ?_
        exact (congrArg (snd _ _ ≫ ·) hc1.symm).trans rfl)
    (fun j => by
      fin_cases j
      · exact hβq.trans (congrArg (fun φ => (NDelta.{u} 1 ◁ φ) ≫
          nervePairArrow (MarkedFin.forgetSteps ())) (endMap_zero_forgetMap (K := K) n).symm)
      · exact (congrArg ((NDelta.{u} 1 ◁ b) ≫ ·)
          (((congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map q)
            (Subcomplex.lift_ι _ (range_objectArrows_le A))).trans
              (objectArrows_sides A).2.2))).trans
          ((MonoidalCategory.whiskerLeft_comp_assoc _ b (toBase q s r A) _).symm.trans
            (congrArg (fun φ => (NDelta.{u} 1 ◁ φ) ≫ nervePairArrow (MarkedFin.forgetSteps ()))
              (hb.trans (endMap_one_forgetMap (K := K) n).symm))))
    (fun j => by
      fin_cases j
      · exact hβC
      · exact (congrArg (fun φ => (NDelta.{u} 1 ◁ φ) ≫ objectEdges q s r A) h₁.symm).trans rfl)
  obtain ⟨l₁, hl₁₀, hl₁₁, hl₁q, hl₁A, hl₁e⟩ :=
    exists_algebra_squares A h C n hA hAb b hb h₁ G hG hGA hGb hGc
  obtain ⟨l, hlb, hlc, hlG, hl₁, hl₂⟩ := exists_lift_arrows A h (fst _ _ ≫ forgetMap n) c G l₁ l₂
    (hc.trans (Category.assoc _ _ _).symm) hG hl₁₀ hl₁₁ hl₁q hl₂₀ hl₂₁ hl₂q
    (fun x e he => by
      obtain ⟨t, k⟩ := x
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      have hx : ((stdSimplex.obj₀Equiv.symm j, k) : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌) =
          (endMap j K).app _ k := Prod.ext (const_app_zero _ _).symm rfl
      rw [hx, ← σ_naturality_apply]
      fin_cases j
      · exact hGl k e he
      · refine (congrArg (fun φ : NDelta.{u} 1 ⊗ K ⟶ M => IsCoCartesianEdge s (φ.app _
          (e, K.σ 0 k))) hGb).mpr ?_
        refine (congrArg (IsCoCartesianEdge s) ?_).mpr
          (isCoCartesianEdge_value_lastVertex A (b.app _ k) e he)
        exact congrArg ((value q s r A).app _) (Prod.ext rfl (σ_naturality_apply b 0 k)))
  refine ⟨l, hlb, hom_ext_arrows A ?_ ?_ ?_ ?_ ?_, ?_, hom_ext_arrows A ?_ ?_ ?_ ?_ ?_,
    fun x => ?_⟩
  · rw [Category.assoc, hlb, hAb, whiskerLeft_fst_assoc]
  · rw [Category.assoc, hlc, hcA]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hlG, hGA]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hl₁, hl₁A]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hl₂, hl₂A]
  · rw [hlc, hc0]
  · rw [Category.assoc, hlb, hb, endMap_one_forgetMap]
  · rw [Category.assoc, hlc, hc1]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hlG, hGb]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hl₁, hl₁e]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hl₂]
    exact hl₂e 1
  · refine isCoCartesianEdge_of_components A h _ (fun k => ?_) ?_
    · refine (congrArg (IsCoCartesianEdge s) ?_).mpr (hGc (k, x))
      rw [← hlG, ← SSet.yonedaEquiv_const_one k]
      simp only [SSet.yonedaEquiv_comp]
      rfl
    · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hcc x)
      rw [← hlc]
      simp only [SSet.yonedaEquiv_comp]
      rfl

end leftModuleFamily

end InfinityCat
