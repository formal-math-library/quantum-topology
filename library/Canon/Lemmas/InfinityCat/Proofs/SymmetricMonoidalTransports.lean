import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Fibres
import Canon.Lemmas.InfinityCat.AssociatedFunctorComp
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange

/-!
# Fibrations over a symmetric monoidal infinity-category

Let `q : V ⟶ NFin` be a symmetric monoidal infinity-category and let `w : W ⟶ V` be a coCartesian
fibration.  Then `w ≫ q` is a symmetric monoidal infinity-category as soon as, for every object `x`
of `V` over `⟨n⟩` and its members `y₁, …, yₙ`, the transports of `w` from the fibre over `x` to the
fibres over the `yᵢ` are jointly an equivalence to the product of these fibres.

## Main results

* `InfinityCat.isEquivalence_piLift_of_fibres`
* `InfinityCat.isPullback_fibreComp`
* `InfinityCat.IsSymmetricMonoidal.comp_of_transports`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {A A' : SSet.{u}} {ι : Type} {B B' : ι → SSet.{u}} {v : A ⟶ A'} {φ : ∀ i, B i ⟶ B' i}
  {F : ∀ i, A' ⟶ B' i} {G : ∀ i, A ⟶ B i}

/-- The fibres of the base change of a product are the products of the fibres. -/
theorem isIso_piLift_fibreMapOver {P : SSet.{u}} {t : P ⟶ ∏ᶜ B} {p' : P ⟶ A'}
    (sq : IsPullback t p' (Limits.Pi.map φ) (Pi.lift F))
    (h : ∀ i, (t ≫ Pi.π B i) ≫ φ i = p' ≫ F i) (s : A' _⦋0⦌) :
    IsIso (Pi.lift fun i => fibreMapOver (F i) (t ≫ Pi.π B i) (h i) s) := by
  let k : ∏ᶜ (fun i => (fibre (φ i) ((F i).app _ s) : SSet.{u})) ⟶ P :=
    sq.lift (Limits.Pi.map fun i => (fibre (φ i) ((F i).app _ s)).ι) (SSet.const s)
      (Pi.hom_ext _ _ fun i => by
        rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, fibre_ι_comp, comp_const,
          Category.assoc, Pi.lift_π, const_comp])
  have hk : k ≫ p' = SSet.const s := sq.lift_snd _ _ _
  refine ⟨Subcomplex.lift k (range_le_fibre _ _ _ hk), ?_, Pi.hom_ext _ _ fun i => ?_⟩
  · rw [← cancel_mono (fibre p' s).ι, Category.assoc, Subcomplex.lift_ι]
    refine sq.hom_ext (Pi.hom_ext _ _ fun i => ?_) ?_
    · simp only [Category.assoc, k, sq.lift_fst_assoc, Limits.Pi.map_π, Pi.lift_π_assoc,
        fibreMapOver, Subcomplex.lift_ι, Category.id_comp]
    · rw [Category.assoc, hk, Category.id_comp, fibre_ι_comp, comp_const]
  · rw [← cancel_mono (fibre (φ i) ((F i).app _ s)).ι]
    simp only [Category.assoc, Pi.lift_π, fibreMapOver, Subcomplex.lift_ι, Category.id_comp,
      Subcomplex.lift_ι_assoc, k, sq.lift_fst_assoc, Limits.Pi.map_π]

/-- Functors that lie over the components of an equivalence to a product and are, on each fibre,
the components of one, are themselves the components of an equivalence. -/
theorem isEquivalence_piLift_of_fibres (hv : IsCoCartesianFibration v)
    (hφ : ∀ i, IsCoCartesianFibration (φ i)) (hG : ∀ i, G i ≫ φ i = v ≫ F i)
    (hc : ∀ i e, IsCoCartesianEdge v e → IsCoCartesianEdge (φ i) ((G i).app _ e))
    (hF : IsEquivalence (Pi.lift F))
    (hfib : ∀ s, IsEquivalence (Pi.lift fun i => fibreMapOver (F i) (G i) (hG i) s)) :
    IsEquivalence (Pi.lift G) := by
  have := hF.1
  have := hF.2.1
  let q' := Limits.Pi.map φ
  let j := Pi.lift F
  have hq' : IsCoCartesianFibration q' := IsCoCartesianFibration.piMap hφ
  have sq := IsPullback.of_hasPullback q' j
  have hp' := hq'.of_isPullback sq
  let c : A ⟶ pullback q' j := pullback.lift (Pi.lift G) v (Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Pi.lift_π, hG])
  have hcv : c ≫ pullback.snd q' j = v := pullback.lift_snd _ _ _
  have hcG : c ≫ pullback.fst q' j = Pi.lift G := pullback.lift_fst _ _ _
  have h₁ : IsEquivalence c := by
    refine isEquivalence_of_fibrewise hp' (hcv.symm ▸ hv) (fun e he => ?_) fun s => ?_
    · refine IsCoCartesianEdge.of_isPullback sq (IsCoCartesianEdge.piMap fun i => ?_)
      have h := hc i e (hcv ▸ he)
      rwa [← Pi.lift_π G i, ← hcG] at h
    · have hw : ∀ i, (pullback.fst q' j ≫ Pi.π B i) ≫ φ i = pullback.snd q' j ≫ F i := fun i => by
        rw [Category.assoc, ← Limits.Pi.map_π, sq.w_assoc, Pi.lift_π]
      have hi := isIso_piLift_fibreMapOver sq hw s
      have hle : fibre (c ≫ pullback.snd q' j) s ≤ fibre v s := (congrArg (fibre · s) hcv).le
      have hge : fibre v s ≤ fibre (c ≫ pullback.snd q' j) s := (congrArg (fibre · s) hcv).ge
      have : IsIso (Subcomplex.homOfLE hle) := ⟨Subcomplex.homOfLE hge, rfl, rfl⟩
      have := hp'.1
      have := quasicategory_fibre (pullback.snd q' j) s
      have : Quasicategory (fibre (c ≫ pullback.snd q' j) s : SSet.{u}) :=
        have := (hcv.symm ▸ hv : IsCoCartesianFibration (c ≫ pullback.snd q' j)).1
        quasicategory_fibre _ s
      refine IsEquivalence.of_comp_right (isEquivalence_of_isIso
        (Pi.lift fun i => fibreMapOver (F i) (pullback.fst q' j ≫ Pi.π B i) (hw i) s)) ?_
      refine Eq.mp (congrArg IsEquivalence ?_)
        ((isEquivalence_of_isIso (Subcomplex.homOfLE hle)).comp (hfib s))
      refine Pi.hom_ext _ _ fun i => ?_
      rw [← cancel_mono (fibre (φ i) ((F i).app _ s)).ι]
      simp only [Category.assoc, Pi.lift_π, fibreMapOver, fibreMap, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc]
      rw [reassoc_of% hcG, Pi.lift_π]
      rfl
  have h₂ : IsEquivalence (pullback.fst q' j) :=
    LanglandsTheory.isEquivalence_of_isPullback_precomp
      (LanglandsTheory.isEquivalence_pullbackPrecomp
        (isIsofibration_of_isCoCartesianFibration hq') hF (𝟙 _)) sq (IsPullback.id_horiz q')
      (Category.comp_id j).symm _ (Category.comp_id _) pullback.condition
  exact hcG ▸ h₁.comp h₂

section

variable {V W S : SSet.{u}} {q : V ⟶ S} {w : W ⟶ V}

/-- The fibre of a composite is the base change of the first map to the fibre of the second. -/
theorem isPullback_fibreComp (w : W ⟶ V) (q : V ⟶ S) (s : S _⦋0⦌) :
    IsPullback (fibre (w ≫ q) s).ι (fibreComp w q s) w (fibre q s).ι :=
  IsPullback.mk' (Subcomplex.fromPreimage_ι (fibre q s) w).symm
    (fun _ _ _ h _ => (cancel_mono ((fibre q s).preimage w).ι).1 h) fun C u v h =>
    ⟨Subcomplex.lift u (by
        rintro m _ ⟨x, rfl⟩
        change w.app m (u.app m x) ∈ (fibre q s).obj m
        exact Set.mem_of_eq_of_mem
          (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x) (v.app m x).2),
      Subcomplex.lift_ι _ _, (cancel_mono (fibre q s).ι).1 (by
        ext m x
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x)⟩

end

/-- A coCartesian fibration over a symmetric monoidal infinity-category is a symmetric monoidal
infinity-category when the transports from a family of objects to its members are jointly an
equivalence to the product. -/
theorem IsSymmetricMonoidal.comp_of_transports {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}
    (hq : IsSymmetricMonoidal q) (hw : IsCoCartesianFibration w)
    (h : ∀ (n : ℕ) (x : V _⦋0⦌) (y : Fin n → V _⦋0⦌) (a : ∀ i, Edge x (y i)),
      q.app _ x = NFin.pt n → (∀ i, IsCoCartesianEdge q (a i).edge) →
      (∀ i, q.app _ (a i).edge = (NFin.rho n i).edge) →
      ∀ F : ∀ i, (fibre w x : SSet.{u}) ⟶ fibre w (y i), (∀ i, IsAssociatedFunctor w (a i) (F i)) →
        IsEquivalence (Pi.lift F)) :
    IsSymmetricMonoidal (w ≫ q) := by
  have hq₁ := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : InnerFibration q := hq₁.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := hw.1
  have hfib : ∀ n, IsCoCartesianFibration (fibreComp w q (NFin.pt n)) := fun n =>
    hw.of_isPullback (isPullback_fibreComp w q _)
  refine ⟨hw.comp hq₁, fun n => ?_⟩
  obtain ⟨F, hF, hFe⟩ := hq.2 n
  choose G a hG hGF hGc hG' using fun i => hw.exists_isAssociatedFunctor_comp (hF i)
  have := quasicategory_fibre q (NFin.pt n)
  have := quasicategory_fibre q (NFin.pt 1)
  refine ⟨G, hG, isEquivalence_piLift_of_fibres (hfib n) (fun _ => hfib 1) hGF (fun i e he => ?_)
    hFe fun s => ?_⟩
  · exact .of_isPullback (isPullback_fibreComp w q _)
      (hGc i e (hw.isCoCartesianEdge_app_of_isPullback (isPullback_fibreComp w q _) he))
  · choose ha har A hA hAG using fun i => hG' i s
    have hs : q.app _ s.1 = NFin.pt n :=
      (ConcreteCategory.congr_hom (congr_app (fibre_ι_comp q _) _) s).trans (const_app_vertex _ _)
    have key := h n s.1 (fun i => ((F i).app _ s).1) (fun i => a i s) hs ha har A hA
    let e (m : ℕ) (x : (fibre q (NFin.pt m) : SSet.{u}) _⦋0⦌) :
        (fibre (fibreComp w q (NFin.pt m)) x : SSet.{u}) ≅ (fibre w x.1 : SSet.{u}) :=
      fibreIsoOfIsPullback (isPullback_fibreComp w q (NFin.pt m)) x
    have he : (e n s).hom ≫ Subcomplex.homOfLE (fibre_le_fibre_comp s) =
        (fibre (fibreComp w q (NFin.pt n)) s).ι := by
      rw [← cancel_mono (fibre (w ≫ q) (NFin.pt n)).ι, Category.assoc]
      exact fibreIsoOfIsPullback_hom_ι _ _
    refine Eq.mp (congrArg IsEquivalence (Pi.hom_ext _ _ fun i => ?_))
      (key.iso_comp_iso (e n s) (Pi.mapIso fun i => (e 1 ((F i).app _ s)).symm))
    rw [← cancel_mono (fibre (fibreComp w q (NFin.pt 1)) ((F i).app _ s)).ι,
      ← cancel_mono (fibre (w ≫ q) (NFin.pt 1)).ι]
    calc _ = (e n s).hom ≫ A i ≫ (e 1 _).inv ≫
          (fibre (fibreComp w q (NFin.pt 1)) ((F i).app _ s)).ι ≫ (fibre (w ≫ q) _).ι := by
          simp only [Category.assoc, Pi.mapIso_hom_π_assoc, Pi.lift_π_assoc, Iso.symm_hom]
      _ = (e n s).hom ≫ Subcomplex.homOfLE (fibre_le_fibre_comp s) ≫ G i ≫ (fibre (w ≫ q) _).ι :=
          congrArg ((e n s).hom ≫ ·)
            ((congrArg (A i ≫ ·) (fibreIsoOfIsPullback_inv_ι _ _)).trans (hAG i))
      _ = (fibre (fibreComp w q (NFin.pt n)) s).ι ≫ G i ≫ (fibre (w ≫ q) (NFin.pt 1)).ι := by
          rw [← he, Category.assoc]
      _ = _ := by simp only [Category.assoc, Pi.lift_π, fibreMapOver, Subcomplex.lift_ι]

end InfinityCat
