import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.SectionKan.ProductFibration

/-!
# Products of a module with an infinity-category

A module over a symmetric monoidal infinity-category times an infinity-category `N` is a module, on
which the objects act through the first factor.

## Main results

* `InfinityCat.IsAssociatedFunctor.prodRight`
* `InfinityCat.IsCommutativeModule.prodRight`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A functor associated to an edge, next to the identity of a quasicategory. -/
theorem IsAssociatedFunctor.prodRight {A S : SSet.{u}} {p : A ⟶ S} {s t : S _⦋0⦌} {f : Edge s t}
    {F : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u})} (hF : IsAssociatedFunctor p f F)
    (N : SSet.{u}) [Quasicategory N] :
    IsAssociatedFunctor (fst A N ≫ p) f
      ((SectionKan.fibreFstCompIso p N s).hom ≫ F ▷ N ≫
        (SectionKan.fibreFstCompIso p N t).inv) := by
  obtain ⟨h, hh, h₀, h₁⟩ := hF
  have e : ∀ s, (SectionKan.fibreFstCompIso p N s).hom ≫ (fibre p s).ι ▷ N =
      (fibre (fst A N ≫ p) s).ι := fun s => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [SectionKan.fibreFstCompIso]
    · simp [SectionKan.fibreFstCompIso]
  refine ⟨(SectionKan.fibreFstCompIso p N s).hom ▷ Δ[1] ≫
    lift ((fst _ N) ▷ Δ[1] ≫ h) (fst _ _ ≫ snd _ N), ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, lift_fst_assoc, Category.assoc, hh.1, whiskerRight_snd_assoc,
      whiskerRight_snd_assoc]
  · let x' := (SectionKan.fibreFstCompIso p N s).hom.app _ x
    refine SectionKan.isCoCartesianEdge_fst_comp ?_ ?_
    · exact hh.2 x'.1
    · exact ⟨(Edge.InvStruct.invStructId x'.2).ofEq (congrArg
        (fun g : ⦋1⦌ ⟶ ⦋0⦌ => N.map g.op x'.2) (Subsingleton.elim _ _))⟩
  · rw [← e s, ← cancel_epi (SectionKan.fibreFstCompIso p N s).inv]
    simp only [ι₀_comp_assoc, Iso.inv_hom_id_assoc]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [← h₀]
    · simp
  · rw [Category.assoc, Category.assoc, ← e t, Iso.inv_hom_id_assoc]
    simp only [ι₁_comp_assoc]
    refine congrArg ((SectionKan.fibreFstCompIso p N s).hom ≫ ·) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [← h₁]
    · simp

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **The product of a module with a quasicategory**, on which the algebra acts through the module,
is a module. -/
theorem IsCommutativeModule.prodRight (h : IsCommutativeModule q s r) (N : SSet.{u})
    [Quasicategory N] : IsCommutativeModule q (fst M N ≫ s) (fst M N ≫ r) where
  isSymmetricMonoidal := h.isSymmetricMonoidal
  comp_eq := by rw [Category.assoc, h.comp_eq, Category.assoc]
  isIsofibration := by
    obtain ⟨hM, hP, hi, hl⟩ := h.isIsofibration
    have := quasicategory_tensorObj M N
    have e : pullback.lift (fst M N ≫ r) (fst M N ≫ s)
        (by rw [Category.assoc, h.comp_eq, Category.assoc]) =
          fst M N ≫ pullback.lift r s h.comp_eq :=
      pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans (by rw [Category.assoc, pullback.lift_fst]))
        ((pullback.lift_snd _ _ _).trans (by rw [Category.assoc, pullback.lift_snd]))
    rw [e]
    refine ⟨this, hP, ⟨innerFibrations.comp_mem _ _ (innerFibration_fst M N).mem hi.mem⟩,
      fun x y f hf => ?_⟩
    obtain ⟨x', a, ⟨ha⟩, hy⟩ := hl x.1 y f hf
    let e : Edge (X := (M ⊗ N : SSet.{u})) x (x', x.2) :=
      ⟨(a.edge, (Edge.id x.2).edge), Prod.ext a.src_eq (Edge.id x.2).src_eq,
        Prod.ext a.tgt_eq (Edge.id x.2).tgt_eq⟩
    have he : IsInvertibleEdge e := IsInvertibleEdge.of_prod
      (isInvertibleEdge_of_edge_eq (f := a) rfl (CoreKan.isInvertibleEdge_of_invStruct ha))
      (isInvertibleEdge_of_edge_eq (f := Edge.id x.2) rfl (isInvertibleEdge_id x.2))
    exact ⟨(x', x.2), e, he.nonempty_invStruct, hy⟩
  isCoCartesianFibration := SectionKan.isCoCartesianFibration_fst_comp h.isCoCartesianFibration
  isCoCartesianEdge_map e he := by
    have hs := SectionKan.isCoCartesianFibration_fst_comp (N := N) h.isCoCartesianFibration
    refine h.isCoCartesianEdge_map _ (isCoCartesianEdge_map_of_exists_lift hs.1
      h.isCoCartesianFibration.1 (fst M N) (fun x f hf => ?_) he)
    obtain ⟨a, ha₁, ha, hc⟩ := h.isCoCartesianFibration.2 x.1 f hf
    have hN : N.IsInvertibleEdge (N.σ 0 x.2) := ⟨(Edge.InvStruct.invStructId x.2).ofEq rfl⟩
    exact ⟨(a, N.σ 0 x.2), Prod.ext ha₁ (δ_comp_σ_succ_apply (i := 0) x.2), ha,
      SectionKan.isCoCartesianEdge_fst_comp hc hN, hc⟩
  segal n := by
    obtain ⟨F, hF, hL⟩ := h.segal n
    refine ⟨_, hF.prodRight N, ?_⟩
    have := (hL.whiskerRight N).iso_comp_iso
      (SectionKan.fibreFstCompIso s N (NMarked.pt.{u} (ι := Unit) n))
      (α_ _ _ _ ≪≫ whiskerLeftIso _
        (SectionKan.fibreFstCompIso s N (NMarked.pt.{u} (ι := Unit) 0)).symm)
    refine (congrArg IsEquivalence ?_).mp this
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [← cancel_mono (fibre q _).ι]
      simp [SectionKan.fibreFstCompIso, fibreMapOver]
    · simp [SectionKan.fibreFstCompIso]

end InfinityCat
