import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.FullMonoidal
import Canon.Lemmas.SatakeTheory.Existence.Haar.TensorClasses
import Canon.FurtherTheorems.PerfectStacks.PerfectComplexes

/-!
# Perfect complexes as a symmetric monoidal infinity-category

Iterated tensor products of dualisable objects of a symmetric monoidal infinity-category are
dualisable, so the families of dualisable objects are closed under the ends of coCartesian edges and
form a symmetric monoidal infinity-category.  For quasi-coherent sheaves these are the perfect
complexes.

See more: Lurie, *Higher algebra*, Proposition 2.2.1.1.

## Main results

* `FurtherTheorems.PerfectStacks.isSymmetricMonoidal_perfProj`
* `FurtherTheorems.PerfectStacks.isSymMonFunctor_perfTensor_ι`
* `FurtherTheorems.PerfectStacks.mem_perfTensor_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators

namespace FurtherTheorems.PerfectStacks

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- The isomorphism classes of the objects with a dual, as a submonoid of all classes. -/
def dualisableClasses (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    Submonoid (Skeleton C) where
  carrier := {s | ∃ x y : C, toSkeleton x = s ∧ Nonempty (ExactPairing x y)}
  mul_mem' := by
    rintro _ _ ⟨x, x', rfl, ⟨hx⟩⟩ ⟨y, y', rfl, ⟨hy⟩⟩
    exact ⟨x ⊗ y, y' ⊗ x', Skeleton.toSkeleton_tensorObj x y, ⟨inferInstance⟩⟩
  one_mem' := ⟨𝟙_ C, 𝟙_ C, rfl, ⟨inferInstance⟩⟩

/-- The end of a coCartesian edge out of a family of dualisable objects is dualisable. -/
theorem isDualisable_of_isCoCartesianEdge {a : C.total _⦋0⦌} {n : ℕ}
    (ha : C.proj.app _ a = NFin.pt n)
    (h : ∀ i : Fin n, ∃ y ∈ {y | IsDualisable C.proj y}, ∃ e : Edge a y.1,
      C.proj.app _ e.edge = (NFin.rho n i).edge ∧ IsCoCartesianEdge C.proj e.edge)
    {z : (underlying C.proj : SSet.{u}) _⦋0⦌} {g : Edge a z.1}
    (hg : IsCoCartesianEdge C.proj g.edge) : IsDualisable C.proj z := by
  choose x hx e he hc using h
  have hi := fun i => isStronglyCocartesian_edgeClass (FinPtd.rho.{u} n i) (e i) (hc i) (he i)
  have ha' : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk a) = FinPtd.of.{u} n :=
    (congrArg nerveEquiv ha).trans (nerveEquiv.apply_symm_apply _)
  let π : ∀ i, Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) a ⟶
      (underlyingColour (x i)).1 := fun i => edgeClass C (e i)
  let c : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) a ⟶
      (underlyingColour z).1 := edgeClass C g
  let σ : FinPtd.of.{u} n ⟶ FinPtd.of.{u} 1 := eqToHom ha'.symm ≫ selection c
  obtain ⟨T, f, hf, hsf, hT⟩ := SatakeTheory.exists_universal_prod
    (isOperatorCategory_homotopyIndex C) ha' (fun i => underlyingColour (x i)) π
    (fun i => isUniversalArrow_of_isStronglyCocartesian (hi i))
    (fun i => selection_of_isHomLift (π i) (hi i).toIsHomLift)
    (Finset.univ.filter fun j => σ j = some (0 : Fin 1))
  let g' : (underlyingColour z : Colour (homotopyIndex C.proj)) ≅ T :=
    descIso (f := c) (g := f) (isUniversalArrow_edgeClass C hg) hf (by
      refine Eq.trans ?_ hsf.symm
      rw [← show eqToHom ha' ≫ σ = selection c by simp [σ]]
      refine congrArg (eqToHom ha' ≫ ·) (funext fun j => ?_)
      match h : σ j with
      | none => simp [h]
      | some 0 => simp [h])
  have hmem : ∏ i ∈ Finset.univ.filter (fun j => σ j = some (0 : Fin 1)),
      toSkeleton (C := Colours (isOperatorCategory_homotopyIndex C)) (underlyingColour (x i)) ∈
        dualisableClasses (Colours (isOperatorCategory_homotopyIndex C)) :=
    Submonoid.prod_mem _ fun i _ => by
      obtain ⟨y, hy⟩ := isDualisable_iff_exactPairing.1 (hx i)
      exact ⟨_, y, rfl, hy⟩
  rw [← hT] at hmem
  obtain ⟨x', y', hxy, ⟨hp⟩⟩ := hmem
  obtain ⟨i'⟩ := toSkeleton_eq_toSkeleton_iff.1 hxy
  exact isDualisable_iff_exactPairing.2 ⟨y', ⟨exactPairingCongrLeft (g' ≪≫ i'.symm)⟩⟩

/-- The families of dualisable objects. -/
def dualisableFamilies (C : SymmetricMonoidalInfinityCategory.{u}) : Set (C.total _⦋0⦌) :=
  {x | ∀ n : ℕ, C.proj.app _ x = NFin.pt n → ∀ i : Fin n, ∃ y ∈ {y | IsDualisable C.proj y},
    ∃ e : Edge x y.1, C.proj.app _ e.edge = (NFin.rho n i).edge ∧ IsCoCartesianEdge C.proj e.edge}

/-- The families of dualisable objects are closed under the ends of coCartesian edges. -/
theorem isPushforwardClosed_dualisableFamilies :
    IsPushforwardClosed C.proj (dualisableFamilies C) := by
  intro e he ha n hn i
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hC.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory C.total := SSet.quasicategory_of_innerFibration C.proj
  obtain ⟨m, hm⟩ : ∃ m, C.proj.app _ (C.total.δ 1 e) = NFin.pt m :=
    ⟨(C.proj.app _ (C.total.δ 1 e) : ComposableArrows FinPtd.{u} 0).left.card,
      ComposableArrows.ext₀ rfl⟩
  obtain ⟨f, hf₁, hf, hfc⟩ := hC.2 (C.total.δ 0 e) (NFin.rho n i).edge
    ((NFin.rho n i).src_eq.trans hn.symm)
  let y : (underlying C.proj : SSet.{u}) _⦋0⦌ := ⟨C.total.δ 0 f, (vertex_mem_fibre_iff _ _ _).2
    ((δ_naturality_apply C.proj 0 f).trans ((congrArg _ hf).trans (NFin.rho n i).tgt_eq))⟩
  let f' : Edge (C.total.δ 0 e) y.1 := Edge.mk f hf₁ rfl
  obtain ⟨g, ⟨s⟩⟩ := exists_compStruct (Edge.mk' e) f'
  have hg : IsCoCartesianEdge C.proj g.edge := s.d₁ ▸
    IsCoCartesianEdge.long_of_triangle hC.1 s.simplex (s.d₂ ▸ he) (s.d₀ ▸ hfc)
  exact ⟨y, isDualisable_of_isCoCartesianEdge hm (ha m hm) hg, f', hf, hfc⟩

/-- The map `ρ` of one point is the identity. -/
theorem rho_one_edge : (NFin.rho.{u} 1 0).edge = NFin.σ 0 (NFin.pt 1) := by
  have h : FinPtd.rho.{u} 1 0 = 𝟙 _ := funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  rw [NFin.rho, h, nerve.edgeMk_id]
  rfl

/-- An object over `{*, 1}` is a family of dualisable objects exactly when it is dualisable. -/
theorem mem_dualisableFamilies_iff {y : (underlying C.proj : SSet.{u}) _⦋0⦌} :
    y.1 ∈ dualisableFamilies C ↔ IsDualisable C.proj y := by
  have hy := (vertex_mem_fibre_iff _ _ _).1 y.2
  have hσ := isCoCartesianEdge_σ_zero C.isSymmetricMonoidal.isCoCartesianFibration.1 y.1
  refine ⟨fun h => isDualisable_of_isCoCartesianEdge hy (h 1 hy) (g := Edge.id y.1) hσ, ?_⟩
  rintro h n hn i
  obtain rfl : n = 1 := NFin.pt_injective (hn.symm.trans hy)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨y, h, Edge.id y.1, ?_, hσ⟩
  rw [rho_one_edge, ← hy]
  exact σ_naturality_apply C.proj 0 y.1

/-- The families of dualisable objects form a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_dualisableFamilies :
    IsSymmetricMonoidal ((InfinityCat.fullSubcomplex C.total (dualisableFamilies C)).ι ≫ C.proj) :=
  IntegralTransforms.isSymmetricMonoidal_fullPart C.isSymmetricMonoidal
    isPushforwardClosed_dualisableFamilies fun n x hn h m hm i => by
      obtain rfl : n = m := NFin.pt_injective (hn.symm.trans hm)
      obtain ⟨e, he, rfl, hpe, hP⟩ := h i
      have hy : C.proj.app _ (C.total.δ 0 e) = NFin.pt 1 :=
        (δ_naturality_apply C.proj 0 e).trans ((congrArg _ hpe).trans (NFin.rho n i).tgt_eq)
      exact ⟨⟨_, (vertex_mem_fibre_iff _ _ _).2 hy⟩, mem_dualisableFamilies_iff.1 hP, Edge.mk' e,
        hpe, he⟩

section Perfect

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The quasi-coherent sheaves on a prestack, as a symmetric monoidal infinity-category. -/
noncomputable abbrev qcMonoidal : SymmetricMonoidalInfinityCategory.{u + 1} :=
  Prestack.qcMonoidal (isCoCartesianFamily_simplicialModuleFamilyProj k) Y

/-- **Perfect complexes form a symmetric monoidal infinity-category.** -/
theorem isSymmetricMonoidal_perfProj : IsSymmetricMonoidal (perfProj Y) :=
  isSymmetricMonoidal_dualisableFamilies (C := qcMonoidal Y)

/-- The inclusion of the perfect complexes in the quasi-coherent sheaves is symmetric monoidal. -/
theorem isSymMonFunctor_perfTensor_ι : IsSymMonFunctor (perfProj Y) (qcProj Y) (perfTensor Y).ι :=
  isSymMonFunctor_fullSubfamily_ι (qcMonoidal Y).isSymmetricMonoidal.isCoCartesianFibration
    (isPushforwardClosed_dualisableFamilies (C := qcMonoidal Y))

/-- A quasi-coherent sheaf is a perfect complex exactly when it is dualisable. -/
theorem mem_perfTensor_iff {Y : Prestack k} {M : (underlying (qcProj Y) : SSet.{u + 1}) _⦋0⦌} :
    M.1 ∈ (perfTensor Y).obj _ ↔ IsDualisable (qcProj Y) M :=
  (vertex_mem_fullSubcomplex_iff _).trans (mem_dualisableFamilies_iff (C := qcMonoidal Y))

end Perfect

end FurtherTheorems.PerfectStacks
