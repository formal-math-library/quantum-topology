import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.Lemmas.FurtherTheory.LeftKanExtension.Pointwise
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp

/-!
# Factorization homology of disks

The factorization homology of a disk with coefficients in an algebra is the value of the algebra on
it, in every target: the disks over a disk contract onto its identity.

## Main results

* `FurtherNotions.exists_isColimitCocone_of_mem`: a functor on a full subcategory has as value at an
  object the colimit over the objects of the subcategory over it.
* `FurtherNotions.exists_isDiskColimit_of_mem`: the factorization homology of a disk.
* `FurtherNotions.isDiskColimit_iff_of_isDiskColimit`: factorization homology is unique up to
  equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace FurtherNotions

section Slice

variable {W C : SSet.{u}} [Quasicategory C] {x : W _⦋0⦌} {D : W.Subcomplex}

/-- The value at an object `x` of a functor that is given on a full subcategory containing `x` is
the colimit over the objects of the subcategory over `x`. -/
theorem exists_isColimitCocone_of_mem
    (hD : ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (s : W.obj n),
      (∀ v : ⦋0⦌ ⟶ n.unop, W.map v.op s ∈ D.obj (op ⦋0⦌)) → s ∈ D.obj n)
    (hx : x ∈ D.obj (op ⦋0⦌)) (U : (D : SSet.{u}) ⟶ C) :
    ∃ c : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm x)) : SSet.{u}) ⊗ Δ[1] ⟶ D,
      c ≫ D.ι = (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm x))).ι ▷ Δ[1] ≫
        altSliceOver.cocone x ∧ IsColimitCocone (c ≫ U) (U.app _ ⟨x, hx⟩) := by
  let T := D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm x))
  have hc₀ : ι₀ ≫ T.ι ▷ Δ[1] ≫ altSliceOver.cocone x = T.ι ≫ altSliceOver.forget _ := by
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have hc₁ : ι₁ ≫ T.ι ▷ Δ[1] ≫ altSliceOver.cocone x = SSet.const x := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  obtain ⟨c, hc⟩ : ∃ c : (T : SSet.{u}) ⊗ Δ[1] ⟶ D,
      c ≫ D.ι = T.ι ▷ Δ[1] ≫ altSliceOver.cocone x := by
    refine ⟨Subcomplex.lift _ ?_, Subcomplex.lift_ι _ _⟩
    rintro n _ ⟨z, rfl⟩
    refine hD _ fun v => ?_
    rw [← NatTrans.naturality_apply]
    obtain ⟨t, s⟩ := ((T : SSet.{u}) ⊗ Δ[1]).map v.op z
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact (congrArg (fun k : (T : SSet.{u}) ⟶ W => k.app _ t ∈ D.obj _) hc₀).mpr t.2
    · refine (congrArg (fun k : (T : SSet.{u}) ⟶ W => k.app _ t ∈ D.obj _) hc₁).mpr ?_
      rwa [SSet.const_app_vertex]
  refine ⟨c, hc, ?_⟩
  let x' : (D : SSet.{u}) _⦋0⦌ := ⟨x, hx⟩
  have hconst : SSet.const (X := (T : SSet.{u})) x' ≫ D.ι = SSet.const x := const_comp _ _
  obtain ⟨φ, hφ, -⟩ := exists_lift_of_cocone (z := x') (ι₀ ≫ c) c rfl
    ((cancel_mono D.ι).1 (by rw [Category.assoc, hc, hc₁, hconst]))
  obtain ⟨f, hf, hf'⟩ := exists_lift_of_cocone (z := x) (ι₀ ≫ altSliceOver.cocone x' ≫ D.ι)
    (altSliceOver.cocone x' ≫ D.ι) rfl (by
      rw [← Category.assoc, altSliceOver.ι₁_cocone, const_comp]; rfl)
  obtain ⟨ψ, hψf⟩ : ∃ ψ : altSliceOver (SSet.yonedaEquiv.symm x') ⟶ (T : SSet.{u}), ψ ≫ T.ι = f :=
    ⟨Subcomplex.lift f (by
      rintro n _ ⟨z, rfl⟩
      refine (congrArg (fun k : altSliceOver (SSet.yonedaEquiv.symm x') ⟶ W =>
        k.app n z ∈ D.obj n) hf').mpr ?_
      exact ((ι₀ ≫ altSliceOver.cocone x').app n z).2), Subcomplex.lift_ι _ _⟩
  have hψ : ψ ▷ Δ[1] ≫ c = altSliceOver.cocone x' := by
    refine (cancel_mono D.ι).1 ?_
    rw [Category.assoc, hc, ← comp_whiskerRight_assoc, hψf, hf]
  have h₁ : φ ≫ ψ = 𝟙 _ := by
    refine (cancel_mono T.ι).1 (altSliceOver.hom_ext_cocone ?_)
    rw [Category.assoc, hψf, comp_whiskerRight_assoc, hf, reassoc_of% hφ, hc, Category.id_comp]
  have h₂ : ψ ≫ φ = 𝟙 _ := altSliceOver.hom_ext_cocone (by
    rw [comp_whiskerRight_assoc, hφ, hψ, id_whiskerRight, Category.id_comp])
  let S := (⊤ : (D : SSet.{u}).Subcomplex).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm x'))
  obtain ⟨χ, hχ⟩ : ∃ χ : (T : SSet.{u}) ⟶ S, χ ≫ S.ι = φ :=
    ⟨Subcomplex.lift φ fun _ _ _ => trivial, Subcomplex.lift_ι _ _⟩
  have h := (FurtherTheory.LeftKanExtension.isColimitCocone_cocone_of_mem (x := x') (D := ⊤)
    (fun _ _ _ => trivial) trivial U).iso_comp
      { hom := χ
        inv := S.ι ≫ ψ
        hom_inv_id := by rw [reassoc_of% hχ, h₁]
        inv_hom_id := (cancel_mono S.ι).1 (by
          rw [Category.assoc, Category.assoc, hχ, h₂, Category.comp_id, Category.id_comp]) }
  rwa [← comp_whiskerRight_assoc, hχ, reassoc_of% hφ] at h

end Slice

section Over

variable {X V : SSet.{u}} {p : X ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}
  [Quasicategory (underlying q : SSet.{u})] {E : X.Subcomplex}

/-- The same over pointed finite sets: the value at an object `m` of a functor that is given on a
full subcategory containing `m` is the colimit over the objects of the subcategory over `m`. -/
theorem exists_isColimitCocone_underlying_of_mem
    (hE : ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (s : X.obj n),
      (∀ v : ⦋0⦌ ⟶ n.unop, X.map v.op s ∈ E.obj (op ⦋0⦌)) → s ∈ E.obj n)
    {A : (E : SSet.{u}) ⟶ V} (hA : A ≫ q = E.ι ≫ p) {m : (underlying p : SSet.{u}) _⦋0⦌}
    (hm : m.1 ∈ E.obj (op ⦋0⦌)) :
    ∃ (x : (underlying q : SSet.{u}) _⦋0⦌)
      (h : (E.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫ (underlying p).ι) :
        SSet.{u}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u})),
      x.1 = A.app _ ⟨m.1, hm⟩ ∧ ι₀ ≫ h ≫ (underlying q).ι = E.fromPreimage _ ≫ A ∧
        IsColimitCocone h x := by
  let D : (underlying p : SSet.{u}).Subcomplex := E.preimage (underlying p).ι
  obtain ⟨U, hU⟩ : ∃ U : (D : SSet.{u}) ⟶ (underlying q : SSet.{u}),
      U ≫ (underlying q).ι = E.fromPreimage (underlying p).ι ≫ A :=
    ⟨Subcomplex.lift (E.fromPreimage (underlying p).ι ≫ A) (by
      rintro n _ ⟨z, rfl⟩
      have h := ConcreteCategory.congr_hom (congr_app hA n) ⟨z.1.1, z.2⟩
      exact (congrArg (· ∈ (Subcomplex.ofSimplex (NFin.pt.{u} 1)).obj n) h).mpr z.1.2),
      Subcomplex.lift_ι _ _⟩
  obtain ⟨c, hc, h⟩ := exists_isColimitCocone_of_mem (D := D) (fun _ s hs => hE s.1 hs) hm U
  refine ⟨U.app _ ⟨m, hm⟩, c ≫ U, ?_, ?_, h⟩
  · exact ConcreteCategory.congr_hom (congr_app hU (op ⦋0⦌)) ⟨m, hm⟩
  · have h₀ : (ι₀ ≫ c) ≫ E.fromPreimage (underlying p).ι = E.fromPreimage
        (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫ (underlying p).ι) := by
      refine (cancel_mono E.ι).1 ?_
      have h₁ : ι₀ ≫ c ≫ D.ι = (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m))).ι ≫
          altSliceOver.forget _ := by
        rw [hc, ι₀_comp_assoc, altSliceOver.ι₀_cocone]
      exact congrArg (· ≫ (underlying p).ι) h₁
    exact (congrArg ((ι₀ ≫ c) ≫ ·) hU).trans (congrArg (· ≫ A) h₀)

end Over

section Disks

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]

/-- **The factorization homology of a disk** with coefficients in a functor on disks over pointed
finite sets is the value of the functor on the disk. -/
theorem exists_isDiskColimit_of_mem {A : (BManifold.Disk B P : SSet.{1}) ⟶ V}
    (hA : A ≫ q = BManifold.Disk.proj B P)
    {M : (underlying (BManifold.mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
    (hM : M.1 ∈ (BManifold.Disk B P).obj (op ⦋0⦌)) :
    ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
      x.1 = A.app _ ⟨M.1, hM⟩ ∧ BManifold.IsDiskColimit M q A x := by
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q (NFin.pt 1)
  obtain ⟨x, h, hx, h₀, hc⟩ := exists_isColimitCocone_underlying_of_mem
    (fun _ _ hs v => (vertex_mem_fullSubcomplex_iff _).1 (hs v)) hA hM
  exact ⟨x, hx, h, h₀, hc⟩

/-- Factorization homology is unique up to equivalence, and everything equivalent to it is it. -/
theorem isDiskColimit_iff_of_isDiskColimit {A : (BManifold.Disk B P : SSet.{1}) ⟶ V}
    {M : (underlying (BManifold.mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
    {x : (underlying q : SSet.{1}) _⦋0⦌} (hx : BManifold.IsDiskColimit M q A x)
    (y : (underlying q : SSet.{1}) _⦋0⦌) :
    BManifold.IsDiskColimit M q A y ↔ ∃ e : Edge x y, IsInvertibleEdge e := by
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q (NFin.pt 1)
  obtain ⟨h, h₀, hc⟩ := hx
  refine ⟨fun ⟨h', h₀', hc'⟩ => hc.exists_isInvertibleEdge hc'
    ((cancel_mono (underlying q).ι).1 ?_), fun ⟨e, he⟩ => ?_⟩
  · exact (Category.assoc _ _ _).trans ((h₀.trans h₀'.symm).trans (Category.assoc _ _ _).symm)
  · obtain ⟨c, hc₀, hc'⟩ := hc.exists_of_invertible_edge e he
    exact ⟨c, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc₀).trans
      ((Category.assoc _ _ _).trans h₀)), hc'⟩

end Disks

end FurtherNotions
