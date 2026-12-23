import Canon.Bridge.Proofs.InfinityCat.SiftedColimits
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.Lift
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.ColimitCones
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit

/-!
# The colimit cones of a transport

Let `q` be a symmetric monoidal infinity-category compatible with colimits of simplicial
objects.  A constant cone on the simplex category is a colimit cone over `q`, as that category
is sifted.  The stars are cofinal among the labelled maps of the initial part over an object at
the position `1` that is not null, so colimit cones exist there (Lurie, *Higher algebra*, proof
of Theorem 3.4.4.3).

## Main results

* `InfinityCat.NerveCone.isColimitOver_const_of_isCompatible`
* `InfinityCat.LabelledSemiInert.exists_isColimitOver_below`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [hsm : IsSymmetricMonoidal q]
  (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)

include hq

/-- Constant cones are colimit cones on the shapes with a cofinal map from the simplex category,
as that category is sifted. -/
theorem NerveCone.isColimitOver_const_of_isCofinal {K : Type u} [Category.{0} K]
    {φ : NDelta.{u} 1 ⟶ nerve K} (hφ : IsCofinal φ) (x : C _⦋0⦌) :
    NerveCone.IsColimitOver q (SSet.const x : nerve (Join K (Fin 1)) ⟶ C) := by
  have := hsm.isCoCartesianFibration.1
  obtain ⟨s, hs⟩ := nerveEquiv.symm.surjective (q.app _ x)
  have hx : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ q = SSet.const (nerveEquiv.symm s) := by
    rw [SSet.const_comp, hs]
  have hm := range_le_fibre q _ _ hx
  let x' : (fibre q (nerveEquiv.symm s) : SSet.{u}) _⦋0⦌ :=
    (Subcomplex.lift _ hm).app _ (stdSimplex.obj₀Equiv.symm 0)
  have : Quasicategory (fibre q (nerveEquiv.symm s) : SSet.{u}) := quasicategory_fibre q _
  have hx' : (fibre q (nerveEquiv.symm s)).ι.app _ x' = x :=
    (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ C ↦ φ.app _ (stdSimplex.obj₀Equiv.symm 0))
      (Subcomplex.lift_ι _ hm)).trans ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ C.map θ.op x)
        (Subsingleton.elim _ (𝟙 _))).trans (C.map_id_apply _ x))
  have h := NerveCone.isColimitOver_of_isColimitCocone_of_isCompatible (q := q)
    (K := K) hφ hq (s := s) (F := SSet.const x') (by
      rw [comp_const]
      have e : (SSet.const x' : nerve (Join K (Fin 1)) ⟶ _).app _
          (NerveCone.rightVertex _ 0 0) = x' :=
        (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ (fibre q (nerveEquiv.symm s) : SSet.{u}).map θ.op x')
          (Subsingleton.elim _ (𝟙 _))).trans
            ((fibre q (nerveEquiv.symm s) : SSet.{u}).map_id_apply _ x')
      rw [e]
      refine (hφ.isColimitCocone_precomp_iff (comp_const ι₁ x')).1 ?_
      rw [comp_const]
      exact isColimitCocone_iff_isColimitCylinder.2
        (isSifted_o_nDelta_one.isColimitCylinder_const _))
  rwa [SSet.const_comp, hx'] at h

/-- Constant cones on the simplex category are colimit cones. -/
theorem NerveCone.isColimitOver_const_of_isCompatible (x : C _⦋0⦌) :
    NerveCone.IsColimitOver q (SSet.const x : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ C) :=
  isColimitOver_const_of_isCofinal hq (K := (DeltaN.{u} 1)ᵒᵖ)
    (φ := nerveMap (𝟭 (DeltaN.{u} 1)ᵒᵖ)) (isCofinal_nerveMap_of_adjunction Adjunction.id) x

/-- Colimit cones over the target exist below every object outside the initial part. -/
theorem LabelledSemiInert.exists_isColimitOver_below {σ : ComposableArrows FinPtd.{u} 1}
    {b : LabelledSemiInert σ} (hb : ¬ IsInitialPart b)
    (F₀ : nerve (ObjectProperty.FullSubcategory (IsInitialPart (σ := σ))) ⟶ C)
    (hF₀ : F₀ ≫ q = nerveMap (ObjectProperty.ι _) ≫ target σ) :
    ∃ c : nerve (Join (KanExtension.Below IsInitialPart b) (Fin 1)) ⟶ C,
      c ≫ q = nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b)) ≫ target σ ∧
        NerveCone.IsColimitOver q c ∧
          nerveMap (Join.inclLeft _ _) ≫ c = nerveMap (CostructuredArrow.proj _ b) ≫ F₀ := by
  obtain ⟨c, hcl, hcq, hc⟩ := NerveCone.exists_isColimitOver_of_isCompatible (q := q)
    (K := KanExtension.Below IsInitialPart b)
    (isCofinal_nerveMap_starBar (lev_eq_one hb) fun h ↦ hb (Or.inr h)) hq
    (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b) ⋙ forget σ ⋙
      ObjectProperty.ι _ ⋙ Comma.snd σ (𝟭 FinPtd.{u}))
    (nerveMap (CostructuredArrow.proj _ b) ≫ F₀) (by
      rw [Category.assoc, hF₀]
      exact congrArg nerveMap (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl :
        CostructuredArrow.proj (ObjectProperty.ι _) b ⋙ ObjectProperty.ι _ ⋙ forget σ ⋙
            ObjectProperty.ι _ ⋙ Comma.snd σ (𝟭 FinPtd.{u}) = _))
  exact ⟨c, hcq.trans rfl, hc, hcl⟩

end InfinityCat
