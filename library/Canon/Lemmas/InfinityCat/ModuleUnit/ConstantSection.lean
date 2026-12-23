import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.ModuleUnit.PromotedLiftsFibre
import Canon.Lemmas.InfinityCat.SectionKan.ProductFibration
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.Thickening

/-!
# Families with a constant entry in the module

For a module over a symmetric monoidal infinity-category, the objects over sets in which no
point acts are pairs of a family in the algebra and an object of the underlying
infinity-category, compatibly with all maps: the Segal condition gives an equivalence over the
algebra.  So a fixed object `x` of the module gives, coherently, one over every family: the family
with `x` (Lurie, *Higher algebra*, Section 4.8.4).

## Main results

* `InfinityCat.IsCommutativeModule.exists_constantSection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The first component of a map of fibres into the projection of a product. -/
theorem SectionKan.fibreMap_lift_fst {X A N S : SSet.{u}} (p : A ⟶ S) (a : X ⟶ A) (b : X ⟶ N)
    (c : S _⦋0⦌) :
    fibreMap (lift a b) (rfl : lift a b ≫ fst A N ≫ p = _) c ≫
        (SectionKan.fibreFstCompIso p N c).hom ≫ fst _ _ ≫ (fibre p c).ι =
      (fibre (lift a b ≫ fst A N ≫ p) c).ι ≫ a := by
  simp [SectionKan.fibreFstCompIso, fibreMap]

/-- The second component of a map of fibres into the projection of a product. -/
theorem SectionKan.fibreMap_lift_snd {X A N S : SSet.{u}} (p : A ⟶ S) (a : X ⟶ A) (b : X ⟶ N)
    (c : S _⦋0⦌) :
    fibreMap (lift a b) (rfl : lift a b ≫ fst A N ≫ p = _) c ≫
        (SectionKan.fibreFstCompIso p N c).hom ≫ snd _ _ =
      (fibre (lift a b ≫ fst A N ≫ p) c).ι ≫ b := by
  simp [SectionKan.fibreFstCompIso, fibreMap]

/-- Forgetting all points, natural in the sets where none acts. -/
def MarkedFin.forgetAllNatTrans :
    MarkedFin.relabel.{u} MarkedFin.keepNone ⟶
      (Functor.const (MarkedFin.{u} Unit)).obj (MarkedFin.of 0) where
  app x := (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) x.card ⟶ MarkedFin.of 0)
  naturality x y f := funext fun i => by
    change MarkedPos.bind ((f i).relabel MarkedFin.keepNone) (fun _ => MarkedPos.base) =
      MarkedPos.bind (MarkedPos.base : MarkedPos Unit 0) MarkedPos.elem
    rcases f i with _ | a | j <;> rfl

namespace IsCommutativeModule

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- Forgetting the marked points after making none act changes nothing. -/
theorem relabel_keepNone_collapse :
    (NMarked.relabel MarkedFin.keepNone : NMarked.{u} Unit ⟶ NMarked.{u} Unit) ≫
      NMarked.collapse = NMarked.collapse :=
  congrArg nerveMap (MarkedFin.relabel_collapse MarkedFin.keepNone)

variable (h : IsCommutativeModule q s r)
include h

/-- The family of an object over sets in which no point acts. -/
noncomputable abbrev noneToAlgebra :
    pullback s (NMarked.relabel MarkedFin.keepNone) ⟶ algebraOverMarked q Unit :=
  pullback.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _) (by
    rw [Category.assoc, h.comp_eq, pullback.condition_assoc, relabel_keepNone_collapse])

/-- The family map of the objects with no point acting is an isofibration. -/
theorem isIsofibration_noneToAlgebra : IsIsofibration h.noneToAlgebra := by
  have hA := h.isCoCartesianFibration_algebraOver Unit
  have := hA.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (algebraOverMarked q Unit) :=
    SSet.quasicategory_of_innerFibration (pullback.snd q NMarked.collapse)
  let κ : algebraOverMarked q Unit ⟶ algebraOverMarked q Unit :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ NMarked.relabel MarkedFin.keepNone)
      (by rw [pullback.condition, Category.assoc, relabel_keepNone_collapse])
  have hκ : IsPullback κ (pullback.snd q NMarked.collapse)
      (pullback.snd q NMarked.collapse) (NMarked.relabel MarkedFin.keepNone) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [relabel_keepNone_collapse, show κ ≫ pullback.fst _ _ = pullback.fst _ _ from
      pullback.lift_fst _ _ _]
    exact IsPullback.of_hasPullback _ _
  have hM : IsPullback (pullback.fst s (NMarked.relabel MarkedFin.keepNone)) h.noneToAlgebra
      h.toAlgebraOver κ := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd q NMarked.collapse) ?_ ?_ hκ
    · rw [h.toAlgebraOver_snd, show h.noneToAlgebra ≫ pullback.snd _ _ = pullback.snd _ _ from
        pullback.lift_snd _ _ _]
      exact IsPullback.of_hasPullback _ _
    · refine pullback.hom_ext ?_ ?_
      · simp only [κ, noneToAlgebra, Category.assoc, pullback.lift_fst]
      · simp only [κ, noneToAlgebra, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        exact pullback.condition
  exact h.isIsofibration.of_isPullback hM

/-- The end of forgetting all points, on objects with no point acting. -/
theorem exists_forgetAllEnd :
    ∃ (F : pullback s (NMarked.relabel MarkedFin.keepNone) ⟶ fibre s (NMarked.pt 0))
      (H : pullback s (NMarked.relabel MarkedFin.keepNone) ⊗ Δ[1] ⟶ M),
      H ≫ s = pullback.snd _ _ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetAllNatTrans ∧
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ (fibre s _).ι ∧
        ∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
  let k : NMarked.{u} Unit ⟶ NMarked.{u} Unit := NMarked.relabel MarkedFin.keepNone
  obtain ⟨H, hH, hH₀, hHc⟩ := h.isCoCartesianFibration.exists_coCartesian_homotopy
    (pullback.fst s k) (pullback.snd s k ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetAllNatTrans)
    ((ι₀_comp_assoc _ _).trans ((congrArg (pullback.snd s k ≫ ·) (ι₀_nerveHomotopy _)).trans
      pullback.condition.symm))
  refine ⟨Subcomplex.lift (ι₁ ≫ H) (range_le_fibre _ _ _ ?_), H, hH, hH₀,
    (Subcomplex.lift_ι _ _).symm, hHc⟩
  exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hH).trans ((ι₁_comp_assoc _ _).trans
    ((congrArg (_ ≫ ·) ((ι₁_nerveHomotopy _).trans (nerveMap_const _))).trans (comp_const _ _))))

variable {F : pullback s (NMarked.relabel MarkedFin.keepNone) ⟶ fibre s (NMarked.pt 0)}
  {H : pullback s (NMarked.relabel MarkedFin.keepNone) ⊗ Δ[1] ⟶ M}
  (hH : H ≫ s = pullback.snd _ _ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetAllNatTrans)
  (hH₀ : ι₀ ≫ H = pullback.fst _ _) (hH₁ : ι₁ ≫ H = F ≫ (fibre s _).ι)
  (hHc : ∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
include hH hH₀ hH₁ hHc

omit hH in
/-- CoCartesian edges go to pairs of a coCartesian and an invertible edge. -/
theorem isCoCartesianEdge_lift_end {e : (pullback s (NMarked.relabel MarkedFin.keepNone)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.snd s (NMarked.relabel MarkedFin.keepNone)) e) :
    IsCoCartesianEdge (fst (algebraOverMarked q Unit) _ ≫ pullback.snd _ _)
      ((lift h.noneToAlgebra F).app _ e) := by
  have hs := h.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have he' : IsCoCartesianEdge s ((pullback.fst s _).app _ e) :=
    hs.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he
  refine SectionKan.isCoCartesianEdge_fst_comp ?_ ?_
  · refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    change IsCoCartesianEdge q ((h.noneToAlgebra ≫ pullback.fst _ _).app _ e)
    rw [show h.noneToAlgebra ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r from
      pullback.lift_fst _ _ _]
    exact h.isCoCartesianEdge_map _ he'
  · have hend := isCoCartesianEdge_app_end hs.1 H e (by rw [hH₀]; exact he') hHc
    rw [hH₁] at hend
    let y : (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u}) _⦋1⦌ := F.app _ e
    have hy : s.app _ y.1 = (NMarked.{u} Unit).σ 0 (NMarked.pt 0) :=
      congrArg (fun φ => φ.app (op ⦋1⦌) y) (fibre_ι_comp s (NMarked.pt 0))
    have : Quasicategory M := SSet.quasicategory_of_innerFibration s
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_degenerate (p := s) hend hy
    obtain ⟨y', hy', hi⟩ := exists_invertible_fibre_edge (q := s) (s := NMarked.pt 0)
      (f := Edge.mk' y.1) ((isInvertibleEdge_iff_edge (Edge.mk' y.1)).2 ⟨I.ofEq rfl⟩) hy
    obtain ⟨J⟩ := hi.nonempty_invStruct
    obtain rfl : y' = y := Subtype.ext hy'
    exact ⟨J.ofEq rfl⟩

/-- **The objects with no point acting are the pairs of a family and an object of the
underlying infinity-category.** -/
theorem isEquivalence_lift_end : IsEquivalence (lift h.noneToAlgebra F) := by
  have hs := h.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have hA := h.isCoCartesianFibration_algebraOver Unit
  let k : NMarked.{u} Unit ⟶ NMarked.{u} Unit := NMarked.relabel MarkedFin.keepNone
  let E := lift h.noneToAlgebra F
  let sA := pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})
  let N₀ := (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u})
  have hE : E ≫ fst _ N₀ ≫ sA = pullback.snd s k :=
    (lift_fst_assoc _ _ _).trans (pullback.lift_snd _ _ _)
  have sq : IsPullback (pullback.fst s k) (E ≫ fst _ N₀ ≫ sA) s k := by
    rw [hE]
    exact IsPullback.of_hasPullback _ _
  refine isEquivalence_of_fibrewise (q := fst _ N₀ ≫ sA)
    (SectionKan.isCoCartesianFibration_fst_comp hA)
    (IsCoCartesianFibration.of_isPullback sq hs)
    (fun e he => h.isCoCartesianEdge_lift_end hH₀ hH₁ hHc
      ((congrArg (IsCoCartesianEdge · e) hE).mp he)) fun c => ?_
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨n, rfl⟩ : ∃ n, m = MarkedFin.of n := ⟨m.card, rfl⟩
  obtain ⟨eM, heM⟩ := exists_fibre_iso_of_isPullback sq
    (show k.app _ (NMarked.pt.{u} (ι := Unit) n) = NMarked.pt n from ComposableArrows.ext₀ rfl)
  obtain ⟨eA, heA⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
    (rfl : NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n) = _)
  obtain ⟨Fn, hFn, hEn⟩ := h.segal n
  let e := SectionKan.fibreFstCompIso sA N₀ (NMarked.pt.{u} (ι := Unit) n) ≪≫
    whiskerRightIso eA N₀
  let ψ := fibreMap E (rfl : E ≫ fst _ N₀ ≫ sA = _) (NMarked.pt n) ≫ e.hom
  have hψ : AreNaturallyEquivalent
      (eM.hom ≫ lift (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n)) Fn) ψ := by
    let ι := (fibre (E ≫ fst _ N₀ ≫ sA) (NMarked.pt.{u} (ι := Unit) n)).ι
    have h₁ : ψ ≫ fst _ _ =
        eM.hom ≫ fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n) := by
      rw [← cancel_mono (fibre q _).ι]
      simp only [ψ, e, Category.assoc, Iso.trans_hom, whiskerRightIso_hom, whiskerRight_fst_assoc,
        fibreMapOver_ι, reassoc_of% heM, heA]
      refine Eq.trans ?_ (congrArg (ι ≫ ·) (pullback.lift_fst _ _ _ :
        h.noneToAlgebra ≫ pullback.fst _ _ = _))
      have := congrArg (· ≫ pullback.fst q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
        (SectionKan.fibreMap_lift_fst sA h.noneToAlgebra F (NMarked.pt.{u} (ι := Unit) n))
      simp only [Category.assoc] at this
      exact this
    have h₂ : ψ ≫ snd _ _ = ι ≫ F := by
      simp only [ψ, e, Category.assoc, Iso.trans_hom, whiskerRightIso_hom, whiskerRight_snd]
      exact SectionKan.fibreMap_lift_snd sA h.noneToAlgebra F (NMarked.pt.{u} (ι := Unit) n)
    have h₃ : AreNaturallyEquivalent (eM.hom ≫ Fn) (ι ≫ F) := by
      obtain ⟨g, hg, hg₀, hg₁⟩ := hFn
      refine hs.areNaturallyEquivalent_transport (NMarked.forgetEdge Unit n)
        (h := eM.hom ▷ Δ[1] ≫ g) (h' := ι ▷ Δ[1] ≫ H) ⟨?_, fun z => ?_⟩ ⟨?_, fun z => ?_⟩
        ?_ ?_ ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg.1).trans
          (whiskerRight_snd_assoc _ _ _))
      · rw [lift_whiskerRight_assoc, const_comp]
        exact hg.2 _
      · refine ((Category.assoc _ _ _).trans (congrArg (ι ▷ Δ[1] ≫ ·) hH)).trans ?_
        refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
        exact (congrArg (fun φ => φ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetAllNatTrans)
          ((congrArg (ι ≫ ·) hE.symm).trans (fibre_ι_comp _ _))).trans
            (const_whiskerRight_nerveHomotopy _ _ _)
      · rw [lift_whiskerRight_assoc, const_comp]
        exact hHc _
      · refine ((ι₀_comp_assoc _ _).trans (congrArg (eM.hom ≫ ·) hg₀)).trans (heM.trans ?_)
        exact ((ι₀_comp_assoc _ _).trans (congrArg (ι ≫ ·) hH₀)).symm
      · exact ((ι₁_comp_assoc _ _).trans (congrArg (eM.hom ≫ ·) hg₁)).trans
          (Category.assoc _ _ _).symm
      · exact ((ι₁_comp_assoc _ _).trans (congrArg (ι ≫ ·) hH₁)).trans
          (Category.assoc _ _ _).symm
    rw [show ψ = lift (ψ ≫ fst _ _) (ψ ≫ snd _ _) by rw [← comp_lift, lift_fst_snd,
      Category.comp_id], h₁, h₂, comp_lift]
    exact h₃.lift _
  have hψe : IsEquivalence ψ :=
    ((hEn.iso_comp_iso eM (Iso.refl _)).of_areNaturallyEquivalent (by simpa using hψ))
  have hfin : IsEquivalence (fibreMap E (rfl : E ≫ fst _ N₀ ≫ sA = _) (NMarked.pt n)) := by
    simpa [ψ] using hψe.iso_comp_iso (Iso.refl _) e.symm
  exact hfin

omit hH hH₀ hH₁ hHc

/-- **An object of a module gives one over every family, with no point acting.** -/
theorem exists_constantSection (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ (X : algebraOverMarked q Unit ⟶ M)
      (hs : X ≫ s = pullback.snd _ _ ≫ NMarked.relabel MarkedFin.keepNone),
      X ≫ r = pullback.fst _ _ ∧
        (∀ e, IsCoCartesianEdge (pullback.snd q NMarked.collapse) e →
          IsCoCartesianEdge s (X.app _ e)) ∧
        ∀ (n : ℕ) {G : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)},
          IsAssociatedFunctor s (NMarked.forgetEdge Unit n) G →
            AreNaturallyEquivalent
              ((fibreMapOver (NMarked.relabel MarkedFin.keepNone) X hs (NMarked.pt n) :
                (fibre (pullback.snd q NMarked.collapse) (NMarked.pt n) : SSet.{u}) ⟶
                  fibre s (NMarked.pt n)) ≫ G)
              (SSet.const x) := by
  have hs := h.isCoCartesianFibration
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  let N₀ := (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u})
  let A := algebraOverMarked q Unit
  let sA := pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})
  let k : NMarked.{u} Unit ⟶ NMarked.{u} Unit := NMarked.relabel MarkedFin.keepNone
  obtain ⟨F, H, hH, hH₀, hH₁, hHc⟩ := h.exists_forgetAllEnd
  have hE := h.isEquivalence_lift_end hH hH₀ hH₁ hHc
  have := innerFibration_fst (S := A) (K := N₀)
  obtain ⟨G, -, K, hG, -, hK₀, hK₁, hKf, hK⟩ :=
    hE.exists_inverse_over_isofibration (s := fst A N₀) h.isIsofibration_noneToAlgebra
      (lift_fst _ _)
  let l : A ⟶ A ⊗ N₀ := lift (𝟙 A) (SSet.const x)
  have hlX : (l ≫ G) ≫ h.noneToAlgebra = 𝟙 A := by rw [Category.assoc, hG, lift_fst]
  have hlG : (l ≫ G) ≫ pullback.snd s k = sA := by
    rw [← show h.noneToAlgebra ≫ sA = pullback.snd s k from pullback.lift_snd _ _ _,
      ← Category.assoc, hlX, Category.id_comp]
  have hXs : (l ≫ G ≫ pullback.fst s k) ≫ s = sA ≫ k := by
    simp only [Category.assoc]
    rw [pullback.condition, ← Category.assoc G, ← Category.assoc l, ← Category.assoc l, hlG]
  refine ⟨l ≫ G ≫ pullback.fst s k, hXs, ?_, fun e he => ?_, fun n Gn hGn => ?_⟩
  · have := congrArg (· ≫ pullback.fst q NMarked.collapse) hlX
    simp only [Category.assoc, noneToAlgebra, pullback.lift_fst, Category.id_comp] at this ⊢
    exact this
  · let qN := fst A N₀ ≫ sA
    have hA := h.isCoCartesianFibration_algebraOver Unit
    have hqN : IsCoCartesianFibration qN := SectionKan.isCoCartesianFibration_fst_comp hA
    have := hqN.1
    have : Quasicategory (A ⊗ N₀ : SSet.{u}) := SSet.quasicategory_of_innerFibration qN
    have hle : IsCoCartesianEdge qN (l.app _ e) := by
      refine SectionKan.isCoCartesianEdge_fst_comp he ?_
      obtain ⟨I⟩ : N₀.IsInvertibleEdge (N₀.σ 0 x) := ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩
      exact ⟨I.ofEq (yonedaEquiv_const_edge x).symm⟩
    have hb : (lift h.noneToAlgebra F) ≫ qN = pullback.snd s k :=
      (lift_fst_assoc _ _ _).trans (pullback.lift_snd _ _ _)
    have hGE : (G ≫ lift h.noneToAlgebra F) ≫ qN = qN := by
      rw [Category.assoc, hb, ← show h.noneToAlgebra ≫ sA = pullback.snd s k from
        pullback.lift_snd _ _ _, reassoc_of% hG]
    have hGl : IsCoCartesianEdge qN
        ((G ≫ lift h.noneToAlgebra F).app _ (l.app _ e)) := by
      refine ((areNaturallyEquivalentOver_of_transformation (q := qN) K hK₀ hK₁ ?_
        hK).isCoCartesianEdge_app_iff hqN _).2 hle
      rw [← Category.assoc K, hKf, hGE]
      exact Category.assoc _ _ _
    have := hE.isCoCartesianEdge_of_map hb
      (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback s k) hs) hqN
      (fun d hd => h.isCoCartesianEdge_lift_end hH₀ hH₁ hHc hd) ((l ≫ G).app _ e)
      (by rw [← NatTrans.comp_app_apply, Category.assoc, NatTrans.comp_app_apply]; exact hGl)
    have := hs.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback s k) this
    simpa only [NatTrans.comp_app_apply] using this
  · let j := (fibre sA (NMarked.pt.{u} (ι := Unit) n)).ι
    have h₁ : AreNaturallyEquivalent (j ≫ l ≫ G ≫ F) (SSet.const x) := by
      have := (AreNaturallyEquivalent.comp_right (⟨K, hK₀, hK₁, hK⟩ :
        AreNaturallyEquivalent _ _) (snd A N₀)).comp_left (j ≫ l)
      have e₀ : (j ≫ l) ≫ (G ≫ lift h.noneToAlgebra F) ≫ snd A N₀ = j ≫ l ≫ G ≫ F := by
        simp only [Category.assoc]
        exact congrArg (fun φ => j ≫ l ≫ G ≫ φ) (lift_snd _ _)
      have e₁ : (j ≫ l) ≫ 𝟙 (A ⊗ N₀) ≫ snd A N₀ = SSet.const x := by
        rw [Category.id_comp, Category.assoc]
        exact (congrArg (j ≫ ·) (lift_snd _ _)).trans (comp_const _ _)
      rw [← e₀, ← e₁]
      exact this
    refine AreNaturallyEquivalent.trans ?_ h₁
    let T : (fibre sA (NMarked.pt.{u} (ι := Unit) n) : SSet.{u}) ⟶ fibre s (NMarked.pt n) :=
      fibreMapOver k (l ≫ G ≫ pullback.fst s k) hXs (NMarked.pt n)
    have hT : T ≫ (fibre s (NMarked.pt n)).ι = j ≫ l ≫ G ≫ pullback.fst s k :=
      fibreMapOver_ι _ _ _ _
    obtain ⟨g, hg, hg₀, hg₁⟩ := hGn
    refine hs.areNaturallyEquivalent_transport (NMarked.forgetEdge Unit n)
      (h := T ▷ Δ[1] ≫ g) (h' := (j ≫ l ≫ G) ▷ Δ[1] ≫ H) ⟨?_, fun z => ?_⟩ ⟨?_, fun z => ?_⟩
      ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg.1).trans
        (whiskerRight_snd_assoc _ _ _))
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hg.2 _
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ▷ Δ[1] ≫ ·) hH)).trans ?_
      refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
      refine (congrArg (fun φ => φ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetAllNatTrans)
        (?_ : (j ≫ l ≫ G) ≫ pullback.snd s k = SSet.const _)).trans
          (const_whiskerRight_nerveHomotopy _ _ _)
      exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hlG).trans (fibre_ι_comp _ _))
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hHc _
    · rw [ι₀_comp_assoc, ι₀_comp_assoc, hH₀, hg₀, hT]
      rfl
    · exact ((ι₁_comp_assoc _ _).trans (congrArg (T ≫ ·) hg₁)).trans (Category.assoc _ _ _).symm
    · rw [ι₁_comp_assoc, hH₁]
      exact (Category.assoc _ _ _).symm

end IsCommutativeModule

end InfinityCat
