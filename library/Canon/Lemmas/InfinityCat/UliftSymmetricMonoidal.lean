import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.Transport.UliftPresentable
import Canon.Lemmas.InfinityCat.UliftEquivalenceOver

/-!
# Symmetric monoidal infinity-categories in a larger universe

A map of simplicial sets that becomes a symmetric monoidal infinity-category in a larger universe
is one.

## Main definitions and results

* `InfinityCat.isCoCartesianEdge_ulift_comp_iff`: coCartesian edges do not depend on the universe.
* `InfinityCat.NFin.uliftIso`: the nerve of pointed finite sets in a larger universe.
* `InfinityCat.isSymmetricMonoidal_of_ulift`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {X S C D : SSet.{u}} {S' : SSet.{max u v}}

/-- CoCartesian edges do not depend on the universe. -/
theorem isCoCartesianEdge_ulift_comp_iff (p : X ⟶ S) (j : uliftFunctor.{v}.obj S ≅ S')
    (e : X _⦋1⦌) :
    IsCoCartesianEdge (uliftFunctor.{v}.map p ≫ j.hom) ⟨e⟩ ↔ IsCoCartesianEdge p e := by
  let ff := Ulift.fullyFaithful.{v, u}
  constructor
  · intro H m σ τ hστ hedge
    let I := Ulift.hornArrowIso.{v, u} (0 : Fin (m + 3))
    have w : I.hom.left ≫ Λ[m + 2, 0].ι = uliftFunctor.{v}.map Λ[m + 2, 0].ι ≫ I.hom.right :=
      Arrow.w I.hom
    have w' : I.inv.left ≫ uliftFunctor.{v}.map Λ[m + 2, 0].ι = Λ[m + 2, 0].ι ≫ I.inv.right :=
      Arrow.w I.inv
    obtain ⟨l, hl, hl'⟩ := H m (I.inv.left ≫ uliftFunctor.{v}.map σ)
      (I.inv.right ≫ uliftFunctor.{v}.map τ ≫ j.hom) (by
        rw [Category.assoc, ← Functor.map_comp_assoc, hστ, Functor.map_comp_assoc,
          reassoc_of% w']) (congrArg ULift.up hedge)
    refine ⟨ff.preimage (I.hom.right ≫ l), ff.map_injective ?_, ff.map_injective ?_⟩
    · rw [Functor.map_comp, ff.map_preimage, ← reassoc_of% w, hl]
      simp
    · rw [Functor.map_comp, ff.map_preimage, ← cancel_mono j.hom, Category.assoc, Category.assoc,
        hl']
      simp
  · intro H m σ τ hστ hedge
    let I := Ulift.hornArrowIso.{v, u} (0 : Fin (m + 3))
    let σ₀ : (Λ[m + 2, 0] : SSet.{u}) ⟶ X := ff.preimage (I.hom.left ≫ σ)
    let τ₀ : (Δ[m + 2] : SSet.{u}) ⟶ S := ff.preimage (I.hom.right ≫ τ ≫ j.inv)
    have w : I.hom.left ≫ Λ[m + 2, 0].ι = uliftFunctor.{v}.map Λ[m + 2, 0].ι ≫ I.hom.right :=
      Arrow.w I.hom
    have w' : I.inv.left ≫ uliftFunctor.{v}.map Λ[m + 2, 0].ι = Λ[m + 2, 0].ι ≫ I.inv.right :=
      Arrow.w I.inv
    have h₀ : σ₀ ≫ p = Λ[m + 2, 0].ι ≫ τ₀ := by
      refine ff.map_injective ?_
      simp only [σ₀, τ₀, Functor.map_comp, ff.map_preimage]
      rw [Category.assoc, ← reassoc_of% w, ← reassoc_of% hστ]
      simp
    obtain ⟨l, hl, hl'⟩ := H m σ₀ τ₀ h₀ (congrArg ULift.down hedge)
    refine ⟨I.inv.right ≫ uliftFunctor.{v}.map l, ?_, ?_⟩
    · rw [← reassoc_of% w', ← Functor.map_comp, hl, ff.map_preimage]
      simp
    · have h := congrArg (SSet.uliftFunctor.{v}.map ·) hl'
      simp only [τ₀, Functor.map_comp, ff.map_preimage] at h
      rw [Category.assoc, reassoc_of% h]
      simp

/-- CoCartesian fibrations do not depend on the universe. -/
theorem isCoCartesianFibration_ulift_comp_iff {p : X ⟶ S} {j : uliftFunctor.{v}.obj S ≅ S'} :
    IsCoCartesianFibration (uliftFunctor.{v}.map p ≫ j.hom) ↔ IsCoCartesianFibration p := by
  have hj (d) : Function.Injective (j.hom.app d) := (mono_iff_injective _).1 inferInstance
  have hδ (f : S _⦋1⦌) := SSet.δ_naturality_apply j.hom (1 : Fin 2) ⟨f⟩
  constructor
  · refine fun h => ⟨(Ulift.innerFibration_map_iff.{v} p).1 ?_, fun x f hf => ?_⟩
    · have e : uliftFunctor.{v}.map p = (uliftFunctor.{v}.map p ≫ j.hom) ≫ j.inv := by simp
      rw [e]
      exact ⟨innerFibrations.comp_mem _ _ h.1.mem (innerFibration_of_isIso j.inv).mem⟩
    · obtain ⟨⟨e⟩, he₁, he, hc⟩ := h.2 ⟨x⟩ (j.hom.app _ ⟨f⟩)
        ((hδ f).symm.trans (congrArg (fun y => j.hom.app _ (ULift.up y)) hf))
      exact ⟨e, congrArg ULift.down he₁, congrArg ULift.down (hj _ he),
        (isCoCartesianEdge_ulift_comp_iff p j e).1 hc⟩
  · refine fun h => ⟨⟨innerFibrations.comp_mem _ _ ((Ulift.innerFibration_map_iff.{v} p).2 h.1).mem
      (innerFibration_of_isIso j.hom).mem⟩, fun ⟨x⟩ f' hf => ?_⟩
    obtain ⟨⟨f⟩, rfl⟩ : ∃ f, j.hom.app _ f = f' := (epi_iff_surjective _).1 inferInstance f'
    obtain ⟨e, he₁, rfl, hc⟩ := h.2 x f (congrArg ULift.down (hj _ ((hδ f).trans hf)))
    exact ⟨⟨e⟩, congrArg ULift.up he₁, rfl, (isCoCartesianEdge_ulift_comp_iff p j e).2 hc⟩

/-- A fibre in a larger universe. -/
def fibreUliftIso (p : X ⟶ S) (j : uliftFunctor.{v}.obj S ≅ S') (s : S _⦋0⦌) :
    uliftFunctor.{v}.obj (fibre p s : SSet.{u}) ≅
      (fibre (uliftFunctor.{v}.map p ≫ j.hom) (j.hom.app _ ⟨s⟩) : SSet.{max u v}) :=
  Ulift.subcomplexIso (Iso.refl _) _ _ fun d x => by
    have hj : Function.Injective (j.hom.app d) := (mono_iff_injective _).1 inferInstance
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).trans
      (Iff.trans (exists_congr fun f => ?_) (Subcomplex.mem_ofSimplex_obj_iff _ _).symm)
    have e := NatTrans.naturality_apply j.hom f.op ⟨s⟩
    exact ⟨fun h => e.symm.trans (congrArg (fun y => j.hom.app d ⟨y⟩) h),
      fun h => congrArg ULift.down (hj (e.trans h))⟩

/-- An associated functor stays one in a larger universe. -/
theorem IsAssociatedFunctor.ulift {p : X ⟶ S} (j : uliftFunctor.{v}.obj S ≅ S') {s t : S _⦋0⦌}
    {f : Edge s t} {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    {f' : Edge (j.hom.app _ ⟨s⟩) (j.hom.app _ ⟨t⟩)} (hf : f'.edge = j.hom.app _ ⟨f.edge⟩) :
    IsAssociatedFunctor (uliftFunctor.{v}.map p ≫ j.hom) f'
      ((fibreUliftIso p j s).inv ≫ uliftFunctor.{v}.map F ≫ (fibreUliftIso p j t).hom) := by
  obtain ⟨H, ⟨hH, hc⟩, h₀, h₁⟩ := hF
  refine ⟨(fibreUliftIso p j s).inv ▷ Δ[1] ≫ uliftCylinder.{v} H, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc (uliftCylinder H), ← uliftCylinder_comp, hH, hf]
    ext d ⟨x, t⟩
    exact NatTrans.naturality_apply j.hom (stdSimplex.objEquiv t).op ⟨_⟩
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact (isCoCartesianEdge_ulift_comp_iff p j _).2 (hc _)
  · rw [ι₀_comp_assoc, ι₀_uliftCylinder, h₀]
    rfl
  · rw [ι₁_comp_assoc, ι₁_uliftCylinder, h₁]
    rfl

/-- Maps that are naturally equivalent in a larger universe are naturally equivalent. -/
theorem areNaturallyEquivalent_of_ulift {f g : C ⟶ D}
    (h : AreNaturallyEquivalent (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  obtain ⟨h, rfl⟩ := exists_uliftCylinder_eq H
  rw [ι₀_uliftCylinder] at h₀
  rw [ι₁_uliftCylinder] at h₁
  exact ⟨h, Ulift.fullyFaithful.{v}.map_injective h₀, Ulift.fullyFaithful.{v}.map_injective h₁,
    (isInvertibleTransformation_uliftCylinder_iff.{v} h).1 hH⟩

/-- An equivalence in a larger universe is an equivalence. -/
theorem isEquivalence_of_ulift {F : C ⟶ D} (h : IsEquivalence (uliftFunctor.{v}.map F)) :
    IsEquivalence F := by
  obtain ⟨hC, hD, G, h₁, h₂⟩ := h
  obtain ⟨G, rfl⟩ := Ulift.fullyFaithful.{v}.map_surjective G
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id] at h₁ h₂
  exact ⟨(Ulift.quasicategory_iff C).1 hC, (Ulift.quasicategory_iff D).1 hD, G,
    areNaturallyEquivalent_of_ulift h₁, areNaturallyEquivalent_of_ulift h₂⟩

/-- The nerve of pointed finite sets in a larger universe. -/
def NFin.uliftIso : uliftFunctor.{v, u}.obj NFin.{u} ≅ NFin.{max u v} :=
  NatIso.ofComponents fun _ => Equiv.toIso
    { toFun x := (x.down : ComposableArrows FinPtd.{u} _) ⋙ FinPtd.changeUniverse
      invFun y := ULift.up ((y : ComposableArrows FinPtd.{max u v} _) ⋙ FinPtd.changeUniverse)
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The edge `ρ^i` in a larger universe. -/
theorem NFin.rho_edge_ulift (n : ℕ) (i : Fin n) : (NFin.rho.{max u v} n i).edge =
    NFin.uliftIso.{v, u}.hom.app (op ⦋1⦌) ⟨(NFin.rho.{u} n i).edge⟩ :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **A symmetric monoidal infinity-category in a larger universe is one.** -/
theorem isSymmetricMonoidal_of_ulift {q : X ⟶ NFin.{u}}
    (h : IsSymmetricMonoidal (uliftFunctor.{v}.map q ≫ NFin.uliftIso.{v, u}.hom)) :
    IsSymmetricMonoidal q := by
  have hq := isCoCartesianFibration_ulift_comp_iff.1 h.isCoCartesianFibration
  refine ⟨hq, fun n => ?_⟩
  choose F hF using fun i => hq.exists_isAssociatedFunctor (NFin.rho n i)
  obtain ⟨G, hG, hE⟩ := h.segal n
  refine ⟨F, hF, isEquivalence_of_ulift.{v} ?_⟩
  let φ (m : ℕ) : uliftFunctor.{v}.obj (fibre q (NFin.pt m) : SSet.{u}) ≅
      (fibre (uliftFunctor.{v}.map q ≫ NFin.uliftIso.{v, u}.hom) (NFin.pt m) : SSet.{max u v}) :=
    fibreUliftIso q NFin.uliftIso.{v, u} (NFin.pt m)
  have hE' : IsEquivalence (Pi.lift fun i => (φ n).inv ≫ uliftFunctor.{v}.map (F i) ≫ (φ 1).hom) :=
    hE.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun i =>
      (hG i).areNaturallyEquivalent h.isCoCartesianFibration rfl
        ((hF i).ulift NFin.uliftIso.{v, u} (NFin.rho_edge_ulift n i)))
  -- lifting preserves products
  let c := piComparison SSet.uliftFunctor.{v, u} fun _ : Fin n => (fibre q (NFin.pt 1) : SSet.{u})
  let m : (∏ᶜ fun _ : Fin n => uliftFunctor.{v}.obj (fibre q (NFin.pt 1) : SSet.{u})) ≅
      ∏ᶜ fun _ : Fin n => (fibre (uliftFunctor.{v}.map q ≫ NFin.uliftIso.{v, u}.hom)
        (NFin.pt 1) : SSet.{max u v}) := Pi.mapIso fun _ => φ 1
  have hF' : uliftFunctor.{v}.map (Pi.lift F) = (φ n).hom ≫
      (Pi.lift fun i => (φ n).inv ≫ uliftFunctor.{v}.map (F i) ≫ (φ 1).hom) ≫ inv (c ≫ m.hom) := by
    rw [← Category.assoc, IsIso.eq_comp_inv, ← Category.assoc, map_lift_piComparison]
    exact Pi.hom_ext _ _ fun i => by simp [m]
  have := hE'.1
  have := hE'.2.1
  have := quasicategory_of_iso (φ n).symm
  exact hF' ▸ (isEquivalence_of_isIso (φ n).hom).comp (hE'.comp (isEquivalence_of_isIso _))

end InfinityCat

end
