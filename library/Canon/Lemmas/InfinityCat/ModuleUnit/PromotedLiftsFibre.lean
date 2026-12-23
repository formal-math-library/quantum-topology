import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration
import Canon.Lemmas.InfinityCat.ModuleUnit.PairTransformations
import Canon.Lemmas.InfinityCat.ModuleUnit.PromotedLifts
import Canon.Lemmas.InfinityCat.ModuleUnit.TransportComposite
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The lifts of pairs, fibre by fibre

Over a set with two marked points and `n` others, a coCartesian edge forgetting the promoted
point is given by its start, an object of the module over `n + 1` points, that is a family of
`n + 1` objects of `q` and an object of the module, and so is a pair of objects of `q` over itself
and of the module.  So the map of an edge to its pair is an equivalence of fibres, as the
transports to the empty set along a composite agree.

## Main results

* `InfinityCat.promotedLifts.isEquivalence_fibreToDomain`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The inclusion of the fibre after a map of fibres over a map of bases. -/
theorem fibreMapOver_ι {X Y S T : SSet.{u}} {π : X ⟶ S} {π' : Y ⟶ T} (g : S ⟶ T) (F : X ⟶ Y)
    (h : F ≫ π' = π ≫ g) (x : S _⦋0⦌) :
    fibreMapOver g F h x ≫ (fibre π' _).ι = (fibre π x).ι ≫ F :=
  Subcomplex.lift_ι _ _

namespace IsCommutativeModule

variable (h : IsCommutativeModule q s r)
include h

/-- The image in the algebra is an inner fibration of fibres. -/
theorem innerFibration_fibreMapOver (c : (NMarked.{u} Unit) _⦋0⦌) :
    InnerFibration (fibreMapOver NMarked.collapse r h.comp_eq c) := by
  have := h.isIsofibration.2.2.1
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {u v} sq => ?_⟩
  let w : _ ⟶ algebraOverMarked q Unit :=
    pullback.lift (v ≫ (fibre q _).ι) (SSet.const c) (by
      rw [Category.assoc, fibre_ι_comp, comp_const, const_comp])
  obtain ⟨ψ, hψ, hψw⟩ := exists_inner_horn_lift h.toAlgebraOver h0 hn (u ≫ (fibre s c).ι) w (by
    apply pullback.hom_ext
    · simp only [w, Category.assoc, pullback.lift_fst]
      rw [← sq.w_assoc, fibreMapOver_ι]
    · simp only [w, Category.assoc, pullback.lift_snd, fibre_ι_comp, comp_const])
  have hs : ψ ≫ s = SSet.const c := by
    rw [← h.toAlgebraOver_snd, reassoc_of% hψw]
    exact pullback.lift_snd _ _ _
  refine ⟨⟨⟨Subcomplex.lift ψ (range_le_fibre s c _ hs), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre s c).ι, Category.assoc, Subcomplex.lift_ι, hψ]
  · rw [← cancel_mono (fibre q _).ι, Category.assoc, fibreMapOver_ι, ← Category.assoc,
      Subcomplex.lift_ι, ← pullback.lift_fst r s h.comp_eq, ← Category.assoc, hψw]
    exact pullback.lift_fst _ _ _

end IsCommutativeModule

namespace selfDomain

variable (q s r)

/-- The second variable over a set with `n` points. -/
noncomputable abbrev fibreSnd (n : ℕ) :
    (fibre (toBase q s r) (NMarked.pt.{u} (ι := Fin 2) n) : SSet.{u}) ⟶ fibre s (NMarked.pt n) :=
  fibreMapOver (NMarked.relabel NMarked.keepSnd) (sndVar q s r)
    (bilinearDomain.sndVar_comp (selfModule.toBase q) (selfModule.toAlgebra q) s r) (NMarked.pt n)

/-- The first variable over a set with `n` points. -/
noncomputable abbrev fibreFst (n : ℕ) :
    (fibre (toBase q s r) (NMarked.pt.{u} (ι := Fin 2) n) : SSet.{u}) ⟶
      fibre (selfModule.toBase q) (NMarked.pt n) :=
  fibreMapOver (NMarked.relabel NMarked.keepFst) (fstVar q s r)
    (bilinearDomain.fstVar_comp (selfModule.toBase q) (selfModule.toAlgebra q) s r) (NMarked.pt n)

variable {q s r}

/-- The second variable over a set with `n` points, in the module. -/
theorem fibreSnd_ι (n : ℕ) :
    fibreSnd q s r n ≫ (fibre s (NMarked.pt n)).ι =
      (fibre (toBase q s r) (NMarked.pt.{u} (ι := Fin 2) n)).ι ≫ sndVar q s r :=
  fibreMapOver_ι _ _ _ _

/-- The first variable over a set with `n` points, in `q` over itself. -/
theorem fibreFst_ι (n : ℕ) :
    fibreFst q s r n ≫ (fibre (selfModule.toBase q) (NMarked.pt n)).ι =
      (fibre (toBase q s r) (NMarked.pt.{u} (ι := Fin 2) n)).ι ≫ fstVar q s r :=
  fibreMapOver_ι _ _ _ _

variable (h : IsCommutativeModule q s r)
include h

/-- The fibres of the domain are base changes. -/
theorem isPullback_fibre (n : ℕ) :
    IsPullback (fibreSnd q s r n) (fibreFst q s r n)
      (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n))
      (fibreMapOver NMarked.collapse (selfModule.toAlgebra q) (selfModule.toAlgebra_comp q)
        (NMarked.pt n)) := by
  refine IsPullback.mk' ?_ (fun T φ φ' h₁ h₂ => ?_) fun T a b hab => ?_
  · rw [← cancel_mono (fibre q _).ι, Category.assoc, Category.assoc, fibreMapOver_ι,
      fibreMapOver_ι, reassoc_of% fibreSnd_ι (q := q) (r := r), reassoc_of% fibreFst_ι (s := s) (r := r)]
    exact congrArg (_ ≫ ·)
      (bilinearDomain.sndVar_comp_algebra (selfModule.toBase q) (selfModule.toAlgebra q) s r)
  · rw [← cancel_mono (fibre (toBase q s r) _).ι]
    refine (isPullback h).hom_ext ?_ (pullback.hom_ext ?_ ?_)
    · have := congrArg (· ≫ (fibre s _).ι) h₁
      simpa only [Category.assoc, fibreSnd_ι] using this
    · have := congrArg (· ≫ (fibre (selfModule.toBase q) _).ι) h₂
      simp only [Category.assoc, fibreFst_ι] at this
      simp only [Category.assoc]
      exact this
    · simp only [Category.assoc]
      change φ ≫ (fibre (toBase q s r) _).ι ≫ toBase q s r =
        φ' ≫ (fibre (toBase q s r) _).ι ≫ toBase q s r
      rw [fibre_ι_comp, comp_const, comp_const]
  · let b' : T ⟶ pullback (selfModule.toBase q) (NMarked.relabel NMarked.keepFst) :=
      pullback.lift (b ≫ (fibre _ _).ι) (SSet.const (NMarked.pt n)) (by
        rw [Category.assoc, fibre_ι_comp, comp_const, const_comp]
        rfl)
    have hw : (a ≫ (fibre s _).ι) ≫ h.toAlgebraOver = b' ≫ algebraOfFirst q := by
      apply pullback.hom_ext
      · simp only [algebraOfFirst, Category.assoc, pullback.lift_fst]
        rw [show b' ≫ pullback.fst _ _ ≫ selfModule.toAlgebra q =
          b ≫ (fibre _ _).ι ≫ selfModule.toAlgebra q from pullback.lift_fst_assoc _ _ _ _]
        have := congrArg (· ≫ (fibre q _).ι) hab
        simpa only [Category.assoc, fibreMapOver_ι] using this
      · simp only [algebraOfFirst, Category.assoc, pullback.lift_snd, fibre_ι_comp, comp_const]
        rw [show b' ≫ pullback.snd _ _ ≫ NMarked.relabel NMarked.keepSnd =
          SSet.const (NMarked.pt n) ≫ NMarked.relabel NMarked.keepSnd from
            pullback.lift_snd_assoc _ _ _ _, const_comp]
        rfl
    let l : T ⟶ selfDomain q s r := (isPullback h).lift (a ≫ (fibre s _).ι) b' hw
    have hlb : l ≫ toBase q s r = SSet.const (NMarked.pt n) := by
      have := congrArg (· ≫ pullback.snd _ _) ((isPullback h).lift_snd _ _ hw)
      exact ((Category.assoc _ _ _).symm.trans this).trans (pullback.lift_snd _ _ _)
    refine ⟨Subcomplex.lift l (range_le_fibre _ _ _ hlb), ?_, ?_⟩
    · rw [← cancel_mono (fibre s _).ι, Category.assoc]
      refine (congrArg (_ ≫ ·) (fibreMapOver_ι _ _ _ _)).trans ?_
      rw [← Category.assoc, Subcomplex.lift_ι]
      exact (isPullback h).lift_fst _ _ hw
    · rw [← cancel_mono (fibre (selfModule.toBase q) _).ι, Category.assoc]
      refine (congrArg (_ ≫ ·) (fibreMapOver_ι _ _ _ _)).trans ?_
      rw [← Category.assoc, Subcomplex.lift_ι]
      have := congrArg (· ≫ pullback.fst _ _) ((isPullback h).lift_snd _ _ hw)
      exact ((Category.assoc _ _ _).symm.trans this).trans (pullback.lift_fst _ _ _)

end selfDomain

namespace promotedLifts

variable (h : IsCommutativeModule q s r)
include h

/-- The map of an edge to its pair, over a set with two marked points. -/
noncomputable abbrev fibreToDomain (c : (NMarked.{u} (Fin 2)) _⦋0⦌) :
    (fibre (toBase s) c : SSet.{u}) ⟶ fibre (selfDomain.toBase q s r) c :=
  fibreMap (toDomain h) (toDomain_toBase h) c

/-- An edge is given by its pair, fibre by fibre. -/
theorem isEquivalence_fibreToDomain (n : ℕ) :
    IsEquivalence (fibreToDomain h (NMarked.pt.{u} (ι := Fin 2) n)) := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have hs := h.isCoCartesianFibration
  have := hq.1
  have := hs.1
  have hb := TransformationArrows.isCoCartesianFibration_toBase
    (α := MarkedFin.forgetPromoted) hs
  have := hb.1
  have : InnerFibration (selfModule.toBase q) :=
    (TransformationArrows.isCoCartesianFibration_toBase (α := MarkedFin.forgetMarked) hq).1
  have := h.innerFibration_fibreMapOver (NMarked.pt n)
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨Fn, hFn, hEn⟩ := h.segal n
  obtain ⟨Fn', hFn', hEn'⟩ := h.segal (n + 1)
  let P := (fibre (toBase s) (NMarked.pt.{u} (ι := Fin 2) n) : SSet.{u})
  let start : P ⟶ fibre s (NMarked.pt (n + 1)) :=
    TransformationArrows.fibreStart (NMarked.pt n) (NMarked.pt (n + 1))
      (ComposableArrows.ext₀ rfl)
  let st : (fibre (selfModule.toBase q) (NMarked.pt.{u} n) : SSet.{u}) ⟶
      fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) (n + 1))) :=
    TransformationArrows.fibreStart (p := q) (α := MarkedFin.forgetMarked) (NMarked.pt n) _
      (ComposableArrows.ext₀ rfl)
  have htriv : ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y},
      (MorphismProperty.monomorphisms SSet.{u}).rlp f → IsEquivalence f := fun hf =>
    isEquivalence_of_trivialFibration _ fun m => hf _ (MorphismProperty.monomorphisms.infer_property _)
  have : InnerFibration (toBase s) := hb.1
  have : Quasicategory P := quasicategory_fibre _ _
  have hstart : IsEquivalence start := htriv (TransformationArrows.rlp_fibreStart hs _ _ _)
  have hst : IsEquivalence st := htriv (TransformationArrows.rlp_fibreStart hq _ _ _)
  -- the second variable of the pair, transported to the empty set, is the transport of the start
  have hend : AreNaturallyEquivalent (start ≫ Fn')
      (fibreToDomain h (NMarked.pt n) ≫ selfDomain.fibreSnd q s r n ≫ Fn) := by
    obtain ⟨g, hg, hg₀, hg₁⟩ := hFn
    obtain ⟨g', hg', hg'₀, hg'₁⟩ := hFn'
    let ι := (fibre (toBase s) (NMarked.pt.{u} (ι := Fin 2) n)).ι
    have hsnd : fibreToDomain h (NMarked.pt n) ≫ selfDomain.fibreSnd q s r n ≫
        (fibre s (NMarked.pt n)).ι = ι ≫ ι₁ ≫ homotopy s := by
      refine (congrArg (_ ≫ ·) (fibreMapOver_ι _ _ _ _)).trans ?_
      rw [← Category.assoc]
      refine (congrArg (· ≫ selfDomain.sndVar q s r) (Subcomplex.lift_ι _ _)).trans ?_
      rw [Category.assoc, toDomain_sndVar h]
    have ha : IsCoCartesianTransformation s
        (ComposableArrows.mk₁ (MarkedFin.forgetPromoted.app
          (MarkedFin.of.{u} (ι := Fin 2) n))) (ι ▷ Δ[1] ≫ homotopy s) := by
      refine ⟨?_, fun k => ?_⟩
      · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (homotopy_comp s))).trans ?_
        refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
        rw [fibre_ι_comp]
        exact const_whiskerRight_nerveHomotopy _ _ _
      · rw [lift_whiskerRight_assoc, const_comp]
        exact TransformationArrows.isCoCartesianEdge_homotopy s _ _
    refine hs.areNaturallyEquivalent_transport_comp (x := MarkedFin.of (n + 1))
      (y := MarkedFin.of n) (z := MarkedFin.of 0)
      (MarkedFin.forgetPromoted.app (MarkedFin.of.{u} (ι := Fin 2) n))
      (fun _ => MarkedPos.base) (fun _ => MarkedPos.base) ?_
      (h := start ▷ Δ[1] ≫ g')
      (h' := (fibreToDomain h (NMarked.pt n) ≫ selfDomain.fibreSnd q s r n) ▷ Δ[1] ≫ g)
      ha ⟨?_, fun k => ?_⟩ ⟨?_, fun k => ?_⟩ ?_ ?_ ?_ ?_
    · funext i
      change (MarkedPos.sendLast .base i).bind _ = MarkedPos.base
      induction i using Fin.lastCases <;> simp [MarkedPos.sendLast, MarkedPos.bind]
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg'.1).trans
        (whiskerRight_snd_assoc _ _ _))
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hg'.2 _
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg.1).trans
        (whiskerRight_snd_assoc _ _ _))
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hg.2 _
    · refine ((ι₀_comp_assoc _ _).trans (congrArg (start ≫ ·) hg'₀)).trans ?_
      refine (TransformationArrows.fibreStart_ι _ _ _).trans ?_
      refine Eq.trans ?_ (ι₀_comp_assoc _ _).symm
      exact congrArg (ι ≫ ·) (TransformationArrows.ι₀_homotopy s _).symm
    · refine ((ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) hg₀)).trans ?_
      exact ((Category.assoc _ _ _).trans hsnd).trans (ι₁_comp_assoc _ _).symm
    · exact ((ι₁_comp_assoc _ _).trans (congrArg (start ≫ ·) hg'₁)).trans
        (Category.assoc _ _ _).symm
    · exact ((ι₁_comp_assoc _ _).trans (congrArg (_ ≫ ·) hg₁)).trans
        (by simp only [Category.assoc]; rfl)
  -- the first component
  have hfst : fibreToDomain h (NMarked.pt n) ≫ selfDomain.fibreFst q s r n ≫ st =
      start ≫ fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt (n + 1)) := by
    rw [← cancel_mono (fibre q _).ι]
    simp only [Category.assoc]
    refine (congrArg (fun z => fibreToDomain h (NMarked.pt n) ≫ selfDomain.fibreFst q s r n ≫ z)
      (TransformationArrows.fibreStart_ι _ _ _)).trans ?_
    refine (congrArg (fibreToDomain h (NMarked.pt n) ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (selfDomain.fibreFst_ι (s := s) (r := r) n)).trans (Category.assoc _ _ _)))).trans ?_
    refine Eq.trans ?_ (congrArg (start ≫ ·) (fibreMapOver_ι _ _ _ _).symm)
    refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r)
      (TransformationArrows.fibreStart_ι _ _ _)).trans (Category.assoc _ _ _))).symm)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (toDomain_fstVar_assoc h _))).trans ?_
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (congrArg (· ≫ r)
      (TransformationArrows.ι₀_homotopy s MarkedFin.forgetPromoted))
    refine (congrArg (toSelf h ≫ ·)
      (TransformationArrows.ι₀_homotopy q MarkedFin.forgetMarked).symm).trans ?_
    refine (ι₀_comp_assoc _ _).symm.trans ?_
    exact (congrArg (ι₀ ≫ ·) (toSelf_homotopy h)).trans (Category.assoc _ _ _).symm
  refine hEn.of_comp_pair (selfDomain.isPullback_fibre h n) hst
    ((hstart.comp hEn').of_areNaturallyEquivalent ?_)
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := hend
  refine ⟨lift (fst _ _ ≫ start ≫ fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt (n + 1))) θ,
    ?_, ?_, fun k => ?_⟩
  · rw [comp_lift, ι₀_fst_assoc, hθ₀, comp_lift]
  · rw [comp_lift, ι₁_fst_assoc, hθ₁, comp_lift, hfst]
  · refine isInvertibleEdge_of_edge_eq ?_
      (isInvertibleEdge_tensor (isInvertibleEdge_id
        ((start ≫ fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt (n + 1))).app _ k)) (hθ k))
    change _ = SSet.yonedaEquiv _
    rw [comp_lift]
    exact Prod.ext (component_fst_comp
      (start ≫ fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt (n + 1))) k).symm rfl

end promotedLifts

end InfinityCat
