import Canon.Lemmas.InfinityCat.ModuleUnit.RetractionSquare
import Canon.Lemmas.FurtherNotions.ModuleUnit.ActionBilinear

/-!
# The unit section over the empty set

Over the empty set the first variable of a unit section is the transport of the empty family to
one entry, so up to natural equivalence it is constant at the unit.

## Main results

* `InfinityCat.IsUnitSection.exists_areNaturallyEquivalent_const`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The families of no entries have a point. -/
theorem IsSymmetricMonoidal.nonempty_fibre_zero (hq : IsSymmetricMonoidal q) :
    Nonempty ((fibre q (NFin.pt.{u} 0) : SSet.{u}) _⦋0⦌) := by
  obtain ⟨F, -, -, -, G, -, -⟩ := hq.segal 0
  exact ⟨SSet.yonedaEquiv (Pi.lift (fun i => i.elim0) ≫ G)⟩

namespace IsUnitSection

/-- Over the empty set, the unit section is constant at the unit up to natural equivalence. -/
theorem exists_areNaturallyEquivalent_const (h : IsCommutativeModule q s r)
    {i : M ⟶ selfDomain q s r} (hi : IsUnitSection i) :
    ∃ u₀, AreNaturallyEquivalent
      (fibreMapOver (NMarked.relabel MarkedFin.asSecondIndex) i hi.1 (NMarked.pt 0) ≫
        selfDomain.fibreFst q s r 0) (SSet.const u₀) := by
  obtain ⟨hi₁, -, l, hl, hi₃⟩ := hi
  have hqs := h.isSymmetricMonoidal
  have hq := hqs.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre q (NFin.pt.{u} 1)
  obtain ⟨S, hSe, hS⟩ := selfModule.exists_isEquivalence_underlying hqs
  obtain ⟨v₀⟩ := hqs.nonempty_fibre_zero
  let φ : Edge (NFin.pt.{u} 0) (NFin.pt.{u} 1) :=
    nerve.edgeMk (fun j => j.elim0 : FinPtd.of.{u} 0 ⟶ FinPtd.of 1)
  obtain ⟨T, hT⟩ := hq.exists_isAssociatedFunctor φ
  let X := (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u})
  let ι : X ⟶ M := (fibre s (NMarked.pt.{u} (ι := Unit) 0)).ι
  let rX : X ⟶ fibre q (NFin.pt.{u} 0) := Subcomplex.lift (ι ≫ r) (range_le_fibre _ _ _ (by
    rw [Category.assoc, h.comp_eq, ← Category.assoc, fibre_ι_comp, const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  have hrX : rX ≫ (fibre q _).ι = ι ≫ r := Subcomplex.lift_ι _ _
  let u : X ⟶ fibre (selfModule.toBase q) (NMarked.pt 0) :=
    fibreMapOver (NMarked.relabel MarkedFin.asSecondIndex) i hi₁ (NMarked.pt 0) ≫
      selfDomain.fibreFst q s r 0
  have key : AreNaturallyEquivalent (rX ≫ T) (u ≫ S) := by
    obtain ⟨g, hg, hg₀, hg₁⟩ := hT
    refine IsCoCartesianFibration.areNaturallyEquivalent_transport hq φ
      (h := rX ▷ Δ[1] ≫ g)
      (h' := ι ▷ Δ[1] ≫ lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫ l)
      ⟨?_, fun k => ?_⟩ ⟨?_, fun k => ?_⟩ ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg.1).trans
        (whiskerRight_snd_assoc _ _ _))
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hg.2 _
    · refine ((Category.assoc _ _ _).trans (congrArg (ι ▷ Δ[1] ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hl.1)))).trans ?_
      rw [← comp_whiskerRight_assoc (lift _ _), lift_const_whiskerRight, comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc ι, fibre_ι_comp]
      refine (congrArg (SSet.const (NMarked.pt 0) ▷ Δ[1] ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ NMarked.collapse)
          (zero_nerveSquare _ _ _ _ _)).trans
            (nerveHomotopy_whiskerRight MarkedFin.inclPoint MarkedFin.collapse)))).trans ?_
      refine (const_whiskerRight_nerveHomotopy _ _ _).trans ?_
      exact congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e)
        (congrArg ComposableArrows.mk₁ (funext fun j => j.elim0))
    · rw [lift_whiskerRight_assoc, const_comp, lift_whiskerRight_assoc, const_comp]
      exact hl.2.2.2 _
    · rw [ι₀_comp_assoc, hg₀, hrX, ι₀_comp_assoc, ι₀_comp_assoc, hl.2.1, lift_fst_assoc,
        Category.id_comp]
    · exact ((ι₁_comp_assoc _ _).trans (congrArg (rX ≫ ·) hg₁)).trans (Category.assoc _ _ _).symm
    · rw [ι₁_comp_assoc, ι₁_comp_assoc]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) hS)).symm
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (fibreMapOver _ i hi₁ (NMarked.pt 0) ≫ ·)
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (selfDomain.fibreFst_ι (s := s) (r := r) 0)).trans (Category.assoc _ _ _))))).symm
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (fibreMapOver_ι _ i hi₁ (NMarked.pt 0))).trans (Category.assoc _ _ _))).symm
      refine congrArg (ι ≫ ·) ?_
      refine Eq.trans ?_ (congrArg (fun z => i ≫ selfDomain.fstVar q s r ≫ z)
        (TransformationArrows.ι₀_homotopy q MarkedFin.forgetMarked))
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ ((congrArg (ι₀ ≫ ·) hi₃).symm.trans (ι₀_comp_assoc _ _))
      rfl
  obtain ⟨hN, -, G, hG, -⟩ := hSe
  refine ⟨(T ≫ G).app _ v₀, ?_⟩
  have h₁ : AreNaturallyEquivalent u (rX ≫ T ≫ G) := by
    have h' := (key.symm).comp_right G
    simp only [Category.assoc] at h'
    exact AreNaturallyEquivalent.trans (by simpa using hG.comp_left u) h'
  refine h₁.trans ?_
  have h₂ := (hqs.areNaturallyEquivalent_fibre_zero rX (SSet.const v₀)).comp_right (T ≫ G)
  rwa [const_comp] at h₂

end IsUnitSection

end InfinityCat
