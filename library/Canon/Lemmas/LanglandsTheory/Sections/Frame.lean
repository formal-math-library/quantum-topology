import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunctionOver
import Canon.Lemmas.LanglandsTheory.Sections.FinalArrows
import Canon.Lemmas.LanglandsSpectral.TORI.HasSections

/-!
# Global sections relative to scalars, from the fibres

Pullback from the point maps the family of complexes to the spectral family over the operators
and over the scalars.  If it has on the fibre over every tuple without points a right adjoint whose
counit is invertible on scalars, every object without points has a final arrow relative to both
from a value of pullback.  These arrows form the functor of global sections that the sections
clause of a Langlands functor asks for, as soon as it keeps the coCartesian edges of that part.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4; Lurie,
*Higher algebra*, Proposition 7.3.2.6.

## Main definitions and results

* `LanglandsTheory.Sections.scalarBase`, `toScalarBase`: the scalars over the operators.
* `LanglandsTheory.Sections.exists_sections_of_inputs`: global sections on the part without points.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.Sections

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The scalar families over the tuples of the operators of Hecke actions. -/
abbrev scalarBase (k : Type u) [Field k] [CharZero k] : SSet.{u + 1} :=
  Limits.pullback (scalarFamily.proj k) (nerveMap HeckeActionOperad.scalarPart.{u + 1})

/-- The projection of the scalar families to the operators. -/
abbrev scalarBaseProj (k : Type u) [Field k] [CharZero k] :
    scalarBase k ⟶ nerve HeckeActionOperad.{u + 1} :=
  pullback.snd _ _

/-- Keeping the scalars of the spectral family, over the operators. -/
abbrev toScalarBase : spectralFamily X W ⟶ scalarBase k :=
  pullback.lift (spectralFamily.keepScalars X W) (spectralFamily.proj X W)
    (spectralFamily.keepScalars_proj X W)

/-- The right adjoints of pullback from the point on the fibres over the tuples without points,
with counits invertible on scalars. -/
def HasFibreRightAdjoints : Prop :=
  ∀ s, IsWithoutPoints s → ∃ (_ : Quasicategory (fibre (pointFamily.proj k) s : SSet.{u + 1}))
    (_ : Quasicategory (fibre (spectralFamily.proj X W) s : SSet.{u + 1}))
    (G : (⟨(fibre (spectralFamily.proj X W) s : SSet.{u + 1}), inferInstance⟩ :
        SSet.QCat.{u + 1}) ⟶
      ⟨(fibre (pointFamily.proj k) s : SSet.{u + 1}), inferInstance⟩)
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk
      (fibreMap (pointFamily.toLocalSystems X W) (pointFamily.toLocalSystems_proj X W) s)) G),
    ∀ y, IsInvertibleEdge
      (((MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit y).map (fibre _ _).ι).map
        (toScalarBase X W))

/-- Base change for global sections: if arrows over degenerate edges of the scalars, from values
of pullback from the point to the objects without points, are final over their targets, then their
sources keep the coCartesian edges. -/
def HasSectionsBaseChange : Prop :=
  ∀ σ : (withoutPoints (spectralFamily.proj X W) : SSet.{u + 1}) ⟶
      vertArrows (toScalarBase X W) (pointFamily.toLocalSystems X W) (𝟙 (spectralFamily X W)),
    σ ≫ vertArrows.π₁ _ _ _ = (withoutPoints (spectralFamily.proj X W)).ι →
    (∀ x, IsFinalOver (vertArrows.π₁ (toScalarBase X W) (pointFamily.toLocalSystems X W)
      (𝟙 (spectralFamily X W))) (σ.app _ x)) →
    ∀ e : (withoutPoints (spectralFamily.proj X W) : SSet.{u + 1}) _⦋1⦌,
      IsCoCartesianEdge (spectralFamily.proj X W) e.1 →
        IsCoCartesianEdge (pointFamily.proj k) ((σ ≫ vertArrows.π₀ _ _ _).app _ e)

variable {X W}

/-- A final arrow at an object, from the right adjoint on its fibre. -/
theorem exists_final_vertex_of_fibre {M N B S : SSet.{u}} {r : N ⟶ B} {ρ : B ⟶ S} {p : M ⟶ S}
    {q : N ⟶ S} {F : M ⟶ N} [Quasicategory B] [Quasicategory S] [InnerFibration r]
    (hr : r ≫ ρ = q) (hp : F ≫ r ≫ ρ = p) (hm : InfinityCat.IsIsofibration (F ≫ r))
    (hM : IsCoCartesianFibration p) (hN : IsCoCartesianFibration q)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e)) (n : N _⦋0⦌)
    [Quasicategory (fibre p (q.app _ n) : SSet.{u})]
    [Quasicategory (fibre q (q.app _ n) : SSet.{u})] {hFq : F ≫ q = p}
    {G : (⟨(fibre q (q.app _ n) : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨(fibre p (q.app _ n) : SSet.{u}), inferInstance⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap F hFq (q.app _ n))) G)
    (hinv : ∀ y, IsInvertibleEdge
      (((MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit y).map (fibre _ _).ι).map r)) :
    ∃ z : (vertArrows r F (𝟙 N)) _⦋0⦌, (vertArrows.π₁ r F (𝟙 N)).app _ z = n ∧
      IsFinalOver (vertArrows.π₁ r F (𝟙 N)) z := by
  subst hr hp
  exact vertArrows.exists_final_vertex hm hN hM hF n adj hinv

/-- **Global sections on the part without points.** -/
theorem exists_sections_of_inputs [Quasicategory (scalarBase k)] [InnerFibration (toScalarBase X W)]
    (hm : InfinityCat.IsIsofibration (pointFamily.toLocalSystems X W ≫ toScalarBase X W))
    (hM : IsCoCartesianFibration (pointFamily.proj k))
    (hN : IsCoCartesianFibration (spectralFamily.proj X W))
    (hF : ∀ e, IsCoCartesianEdge (pointFamily.proj k) e →
      IsCoCartesianEdge (spectralFamily.proj X W) ((pointFamily.toLocalSystems X W).app _ e))
    (hfib : HasFibreRightAdjoints X W) (hbase : HasSectionsBaseChange X W) :
    ∃ R : (withoutPoints (spectralFamily.proj X W) : SSet.{u + 1}) ⟶ pointFamily k,
      R ≫ pointFamily.proj k =
          (withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.proj X W ∧
      PreservesLocallyCoCartesianEdges
        ((withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.proj X W)
        (pointFamily.proj k) R ∧
      R ≫ pointFamily.toLocalSystems X W ≫ spectralFamily.keepScalars X W =
        (withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.keepScalars X W ∧
      IsRightAdjointOn (pointFamily.toLocalSystems X W)
        (withoutPoints (spectralFamily.proj X W)).ι R := by
  have := hM.1
  have := hN.1
  have : Quasicategory (pointFamily k) := quasicategory_of_innerFibration (pointFamily.proj k)
  have : Quasicategory (spectralFamily X W) :=
    quasicategory_of_innerFibration (spectralFamily.proj X W)
  let F : pointFamily k ⟶ spectralFamily X W := pointFamily.toLocalSystems X W
  have hr : toScalarBase X W ≫ scalarBaseProj k = spectralFamily.proj X W :=
    pullback.lift_snd _ _ _
  have hp : F ≫ toScalarBase X W ≫ scalarBaseProj k = pointFamily.proj k := by
    rw [hr]
    exact pointFamily.toLocalSystems_proj X W
  -- the final arrows at the objects
  have hval : ∀ x : (withoutPoints (spectralFamily.proj X W) : SSet.{u + 1}) _⦋0⦌,
      ∃ z : (vertArrows (toScalarBase X W) F (𝟙 _)) _⦋0⦌,
      (vertArrows.π₁ _ F _).app _ z = x.1 ∧ IsFinalOver (vertArrows.π₁ _ F (𝟙 _)) z := fun x => by
    obtain ⟨hqP, hqS, G, adj, hinv⟩ := hfib ((spectralFamily.proj X W).app _ x.1)
      ((vertex_mem_fullSubcomplex_iff x.1).1 x.2)
    exact exists_final_vertex_of_fibre hr hp hm hM hN hF x.1 adj hinv
  choose z hz hfin using hval
  obtain ⟨σ, hσ, hσπ⟩ := IsFinalOver.exists_extension_vertices z
    (withoutPoints (spectralFamily.proj X W)).ι hz fun _ _ _ => hfin _
  have hfin' : ∀ x, IsFinalOver (vertArrows.π₁ (toScalarBase X W) F (𝟙 _)) (σ.app _ x) :=
    fun x => (hσ x).symm ▸ hfin x
  have hscal : (σ ≫ vertArrows.π₀ _ F _) ≫ F ≫ toScalarBase X W =
      (withoutPoints (spectralFamily.proj X W)).ι ≫ toScalarBase X W := by
    rw [Category.assoc, ← vertArrows.π₁_comp_eq, Category.id_comp, ← Category.assoc σ, hσπ]
  have hproj : (σ ≫ vertArrows.π₀ _ F _) ≫ pointFamily.proj k =
      (withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.proj X W := by
    rw [← hp]
    refine Eq.trans ?_ (congrArg ((withoutPoints (spectralFamily.proj X W)).ι ≫ ·) hr)
    simpa only [Category.assoc] using congrArg (· ≫ scalarBaseProj k) hscal
  refine ⟨σ ≫ vertArrows.π₀ _ F _, hproj, fun x hx => ?_, ?_,
    lift (snd _ _) (fst _ _) ≫ vertArrows.arrow σ, ?_, ?_, fun x => ?_⟩
  · exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hM _).1 (hbase σ hσπ hfin' x
      ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hN _).2
        ((LanglandsSpectral.isLocallyCoCartesianEdge_withoutPoints_iff _ x).1 hx)))
  · have hk : toScalarBase X W ≫ pullback.fst (scalarFamily.proj k)
        (nerveMap HeckeActionOperad.scalarPart.{u + 1}) = spectralFamily.keepScalars X W :=
      pullback.lift_fst _ _ _
    change (σ ≫ vertArrows.π₀ _ F _) ≫ F ≫ spectralFamily.keepScalars X W = _
    rw [← hk]
    simpa only [Category.assoc] using congrArg (fun f => f ≫ pullback.fst (scalarFamily.proj k)
      (nerveMap HeckeActionOperad.scalarPart.{u + 1})) hscal
  · exact (vertArrows.endIncl_zero_arrow σ).trans (Category.assoc _ _ _).symm
  · exact (vertArrows.endIncl_one_arrow σ).trans ((congrArg (σ ≫ ·) (Category.comp_id _)).trans hσπ)
  · have e : (vertArrows.π₁ _ F (𝟙 _)).app _ (σ.app _ x) =
        (withoutPoints (spectralFamily.proj X W)).ι.app _ x := congrArg (fun φ => φ.app _ x) hσπ
    suffices h : ∀ d, (vertArrows.π₁ _ F (𝟙 _)).app _ (σ.app _ x) = d →
        ∃ v : (overObjects F d) _⦋0⦌, SSet.IsHomTerminal _ v ∧
          (overObjects.base F d).app _ v = (σ ≫ vertArrows.π₀ _ F _).app _ x ∧
          overObjects.homotopy (SSet.yonedaEquiv.symm v) =
            (SSet.const x ▷ Δ[1]) ≫ lift (snd _ _) (fst _ _) ≫ vertArrows.arrow σ from h _ e
    rintro _ rfl
    have := quasicategory_overObjects F ((vertArrows.π₁ _ F (𝟙 _)).app _ (σ.app _ x))
    obtain ⟨v, hv, hvb, hvh⟩ := exists_isStronglyFinal_of_isFinalOver _ (hfin' x)
    refine ⟨v, (isStronglyFinal_iff_isHomTerminal v).1 hv, hvb, hvh.trans ?_⟩
    rw [← SSet.const_comp, vertArrows.arrow_comp]
    rfl

end LanglandsTheory.Sections

end
