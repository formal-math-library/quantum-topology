import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorFibre
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace

/-!
# Small fillers of infinity-categories of algebras and modules

If the underlying infinity-category of a monoidal infinity-category has small fillers, so has its
total space, the fibres being finite products of it and the base small.  The algebras are a full
simplicial subset of the sections, so they have small fillers as well; the same holds for
commutative algebras and, for a left-tensored infinity-category, for the modules over an algebra,
which are a full simplicial subset of the lifts of that algebra.  Together with
`InfinityCat.HasSmallFillers.locallySmall` this is the local smallness of algebras and modules in
Lurie, *Higher algebra*, Corollary 3.2.3.5 and Corollary 4.2.3.7.

## Main results

* `InfinityCat.hasSmallFillers_commutativeAlgebras`
* `InfinityCat.hasSmallFillers_algebraObjects`, `InfinityCat.hasSmallFillers_associativeAlgebras`
* `InfinityCat.hasSmallFillers_leftModulesOver`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section SymmetricMonoidal

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q]

/-- The total space of a symmetric monoidal infinity-category whose underlying infinity-category
has small fillers has small fillers. -/
theorem hasSmallFillers_symmetricMonoidal_total
    (h : HasSmallFillers.{w} (underlying q : SSet.{u})) : HasSmallFillers.{w} V := by
  let q' : V ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q' := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : SSet.Quasicategory V := quasicategory_of_innerFibration q'
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  refine (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).hasSmallFillers small_NFin_obj
    fun s => ?_
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨F, -, hE⟩ := IsSymmetricMonoidal.segal (p := q) n
  exact (HasSmallFillers.pi fun _ : Fin n => h).of_isEquivalence hE

/-- Commutative algebras in a symmetric monoidal infinity-category whose underlying
infinity-category has small fillers have small fillers. -/
theorem hasSmallFillers_commutativeAlgebras
    (h : HasSmallFillers.{w} (underlying q : SSet.{u})) :
    HasSmallFillers.{w} (commutativeAlgebras q) := by
  let q' : V ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q' := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : InnerFibration q := this
  have : SSet.Quasicategory V := quasicategory_of_innerFibration q'
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  have hF := hasSmallFillers_functorFibre (K := NFin.{u}) q
    (hasSmallFillers_symmetricMonoidal_total h) (hasSmallFillers_of_small small_NFin_obj)
    small_NFin_obj (homVertexEquiv NFin.{u} NFin.{u} (𝟙 _))
  let ι := Subcomplex.homOfLE (inf_le_left : operadAlgebras (𝟙 NFin.{u}) q ≤ _)
  have : Mono ι := mono_of_mono_fac (Subcomplex.homOfLE_ι _)
  refine @HasSmallFillers.of_full_mono _ _ hF _ this fun d x hx => ?_
  refine ⟨⟨x.1, x.2, fun v => ?_⟩, rfl⟩
  obtain ⟨y, hy⟩ := hx v
  exact Eq.mp (congrArg (· ∈ _) (congrArg Subtype.val hy))
    ((vertex_mem_fullSubcomplex_iff _).1 y.2.2)

end SymmetricMonoidal

section Monoidal

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} [IsDeltaMonoidal 1 p]

/-- The total space of a monoidal infinity-category whose underlying infinity-category has small
fillers has small fillers. -/
theorem hasSmallFillers_monoidal_total
    (h : HasSmallFillers.{w} (deltaUnderlying 1 p : SSet.{u})) : HasSmallFillers.{w} A := by
  let p' : A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
  have : InnerFibration p' := (IsDeltaMonoidal.isCoCartesianFibration (n := 1) (p := p)).1
  have : SSet.Quasicategory A := quasicategory_of_innerFibration p'
  have : SSet.Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (SSet.Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  refine (IsDeltaMonoidal.isCoCartesianFibration (n := 1) (p := p)).hasSmallFillers
    (small_NDelta_obj 1) fun s => ?_
  obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨F, -, hE⟩ := IsDeltaMonoidal.segal (p := p) I
  exact (HasSmallFillers.pi fun _ : DeltaN.Cell I => h).of_isEquivalence hE

/-- Algebras in a monoidal infinity-category whose underlying infinity-category has small fillers
have small fillers. -/
theorem hasSmallFillers_algebraObjects
    (h : HasSmallFillers.{w} (deltaUnderlying 1 p : SSet.{u})) :
    HasSmallFillers.{w} (algebraObjects p) := by
  let p' : A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
  have : InnerFibration p' := (IsDeltaMonoidal.isCoCartesianFibration (n := 1) (p := p)).1
  have : InnerFibration p := this
  have : SSet.Quasicategory A := quasicategory_of_innerFibration p'
  have : SSet.Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (SSet.Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have hF := hasSmallFillers_functorFibre (K := NDelta.{u} 1) p
    (hasSmallFillers_monoidal_total h) (hasSmallFillers_of_small (small_NDelta_obj 1))
    (small_NDelta_obj 1) (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _))
  let ι := Subcomplex.homOfLE (inf_le_left : DeltaAlg (𝟙 (NDelta.{u} 1)) p ≤ _)
  have : Mono ι := mono_of_mono_fac (Subcomplex.homOfLE_ι _)
  refine @HasSmallFillers.of_full_mono _ _ hF _ this fun d x hx => ?_
  refine ⟨⟨x.1, x.2, fun v => ?_⟩, rfl⟩
  obtain ⟨y, hy⟩ := hx v
  exact Eq.mp (congrArg (· ∈ _) (congrArg Subtype.val hy))
    ((vertex_mem_fullSubcomplex_iff _).1 y.2.2)

/-- The left modules over an algebra in a left-tensored infinity-category have small fillers when
both underlying infinity-categories have. -/
theorem hasSmallFillers_leftModulesOver {M : SSet.{u}} {r : M ⟶ A} (hr : IsLeftTensored p r)
    (hA : HasSmallFillers.{w} (deltaUnderlying 1 p : SSet.{u}))
    (hM : HasSmallFillers.{w} (tensoredUnderlying p r : SSet.{u}))
    (a : (algebraObjects p) _⦋0⦌) : HasSmallFillers.{w} (leftModulesOver p r a) := by
  obtain ⟨hMq, hAq, hrinner, -⟩ := hr.isIsofibration
  let p' : A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := p
  have : InnerFibration p' := (IsDeltaMonoidal.isCoCartesianFibration (n := 1) (p := p)).1
  have : InnerFibration p := this
  have : SSet.Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (SSet.Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have hMt : HasSmallFillers.{w} M := by
    refine hr.isCoCartesianFibration.hasSmallFillers (small_NDelta_obj 1) fun s => ?_
    obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨n, rfl⟩ : ∃ n, (fun _ : Fin 1 => ⦋n⦌) = I :=
      ⟨(I 0).len, funext fun i => (Subsingleton.elim i 0).symm ▸ SimplexCategory.ext rfl⟩
    obtain ⟨G, -, hG⟩ := IsDeltaMonoidal.segal (p := p) (fun _ : Fin 1 => ⦋n⦌)
    obtain ⟨F, -, hE⟩ := hr.segal n
    exact (HasSmallFillers.prod
      ((HasSmallFillers.pi fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => hA).of_isEquivalence hG)
      hM).of_isEquivalence hE
  have hF := hasSmallFillers_functorFibre (K := NDelta.{u} 1) r hMt
    (hasSmallFillers_monoidal_total hA) (small_NDelta_obj 1) a.1
  obtain ⟨i, _, hi⟩ := exists_full_mono_leftModulesOver r a
  exact hF.of_full_mono i hi

end Monoidal

/-- Associative algebras in a symmetric monoidal infinity-category whose underlying
infinity-category has small fillers have small fillers. -/
theorem hasSmallFillers_associativeAlgebras {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    [IsSymmetricMonoidal q] (h : HasSmallFillers.{w} (underlying q : SSet.{u})) :
    HasSmallFillers.{w} (algebraObjects (associativeMonoidal q)) := by
  have := isDeltaMonoidal_associativeMonoidal q
  have := isIso_associativeUnderlying q
  exact hasSmallFillers_algebraObjects
    (h.of_iso (asIso (associativeUnderlying q)))

end InfinityCat
