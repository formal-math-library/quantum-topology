import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.Stable.ArrowFillersInduction
import Canon.Lemmas.InfinityCat.Stable.TStructureCoreflection
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Generators under colimits detect zero objects

In a stable ∞-category with triangulated homotopy category, an object receiving only zero
morphisms from the shifts of a set of objects that generates under colimits is zero: such an
object is the corner of fibre squares of objects with the same property, so its mapping spaces
from the generators are contractible, and the edge to a zero object is invertible (compare Lurie,
*Higher algebra*, Section 1.4.4).

## Main results

* `InfinityCat.solvesBoxes_of_arrowsFill`: over an edge between objects receiving contractible
  spaces of arrows from `s`, sections of the slice under `s` extend.
* `InfinityCat.exists_loop_cone_of_isStableCategory`: every object is the corner of a final cone
  on a cospan with final sources whose apex is a loop of it.
* `InfinityCat.isZero_of_forall_hom_eq_zero_of_detectsInvertible`: the detection of zero objects.
* `InfinityCat.isZero_of_forall_hom_eq_zero_of_generates`: the case of generators.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityFoundations

namespace InfinityCat

open HomInitial (endMap)

variable {C : SSet.{u}}

/-- Over an edge between two objects such that spheres of arrows from `s` to both fill, sections
of the slice under `s` extend. -/
theorem solvesBoxes_of_arrowsFill [Quasicategory C] {s a b : C _⦋0⦌} (e : Edge a b)
    (ha : ∀ n, ArrowsFill s a n) (hb : ∀ n, ArrowsFill s b n) :
    SolvesBoxes (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge) := by
  let π := altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
  let σ : Δ[1] ⟶ C := SSet.yonedaEquiv.symm e.edge
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd π σ) := by
    have hl : leftFibrations (pullback.snd π σ) :=
      MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback π σ)
        (altSlice.leftFibrations_forget _)
    refine SSet.leftFibrations.rlp_monomorphisms_of_fibres hl fun t n u hu => ?_
    have hfill : ArrowsFill s (σ.app _ t) n := by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      obtain rfl | rfl : i = 0 ∨ i = 1 :=
        (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (SSet.Edge.yonedaEquiv_symm_app_zero e).symm ▸ ha n
      · exact (SSet.Edge.yonedaEquiv_symm_app_one e).symm ▸ hb n
    obtain ⟨G, w, G₀, G₁, hG⟩ := altSlice.exists_lift_eq (u ≫ pullback.fst π σ)
    have hw : w = SSet.const (σ.app _ t) := by
      rw [← altSlice.lift_forget' G w G₀ G₁, hG]
      change (u ≫ pullback.fst π σ) ≫ π = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, hu, const_comp]
    subst hw
    let pr : (∂Δ[n] : SSet.{u}) ⟶ Δ[0] ⊗ (∂Δ[n] : SSet.{u}) :=
      CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    obtain ⟨F, F₀, F₁, hF⟩ := hfill (pr ▷ Δ[1] ≫ G)
      (by rw [ι₀_comp_assoc, G₀, comp_const, comp_const])
      (by rw [ι₁_comp_assoc, G₁, comp_const, comp_const])
    let W : Δ[n] ⟶ altSlice (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C) :=
      altSlice.lift (snd Δ[0] Δ[n] ▷ Δ[1] ≫ F) (SSet.const (σ.app _ t))
        (by rw [ι₀_comp_assoc, F₀, comp_const, comp_const])
        (by rw [ι₁_comp_assoc, F₁])
    refine ⟨pullback.lift W (SSet.const t) (by rw [altSlice.lift_forget', const_comp]),
      pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩
    · rw [Category.assoc, pullback.lift_fst, altSlice.comp_lift, ← hG]
      congr 1
      ext d ⟨⟨o, z⟩, r⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF d)
        ((z, r) : ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]).obj d)).trans ?_
      exact congrArg (fun o => G.app d ((o, z), r))
        (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    · rw [Category.assoc, pullback.lift_snd, comp_const, hu]
  intro B A x y hx hy hxy
  let W₀ : (Δ[1] ⊗ B : SSet.{u}).Subcomplex := A.preimage (snd _ _)
  let W₁ : (Δ[1] ⊗ B : SSet.{u}).Subcomplex := Subcomplex.range (endMap 1 B)
  let p₀ : (W₀ : SSet.{u}) ⟶ Δ[1] ⊗ (A : SSet.{u}) :=
    CartesianMonoidalCategory.lift (W₀.ι ≫ fst _ _) (Subcomplex.lift (W₀.ι ≫ snd _ _) (by
      rintro d _ ⟨z, rfl⟩
      exact z.2))
  obtain ⟨g, hg₀, hg₁⟩ := exists_glue W₀ W₁ (W₀ ⊔ W₁) le_rfl (p₀ ≫ x) (W₁.ι ≫ snd _ _ ≫ y)
    fun d z h₀ h₁ => by
      obtain ⟨v, rfl⟩ := h₁
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hxy d) ⟨v, h₀⟩
  have hgπ : g ≫ π = ((W₀ ⊔ W₁).ι ≫ fst _ _) ≫ σ := by
    ext d ⟨z, hz | hz⟩
    · exact (congrArg (π.app d) (hg₀ d z _ hz)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hx d) (p₀.app d ⟨z, hz⟩))
    · refine (congrArg (π.app d) (hg₁ d z _ hz)).trans ?_
      obtain ⟨v, rfl⟩ := hz
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hy d) v
  have := hq (W₀ ⊔ W₁).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (pullback.lift g ((W₀ ⊔ W₁).ι ≫ fst _ _) hgπ) (W₀ ⊔ W₁).ι
      (pullback.snd π σ) (fst _ _) := ⟨pullback.lift_snd _ _ _⟩
  have hres : (W₀ ⊔ W₁).ι ≫ sq.lift ≫ pullback.fst π σ = g := by
    rw [reassoc_of% sq.fac_left, pullback.lift_fst]
  refine ⟨sq.lift ≫ pullback.fst π σ, ?_, ?_, ?_⟩
  · ext d ⟨r, v⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hres d) ⟨(r, v.1), Or.inl v.2⟩).trans
      (hg₀ d _ _ v.2)
  · ext d v
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hres d)
      ⟨(endMap 1 B).app d v, Or.inr ⟨v, rfl⟩⟩).trans (hg₁ d _ _ ⟨v, rfl⟩)
  · rw [Category.assoc, pullback.condition, ← Category.assoc, sq.fac_right]

/-- In a stable ∞-category every object is the corner of a final cone on a cospan with final
sources whose apex is a loop of it. -/
theorem exists_loop_cone_of_isStableCategory (hC : IsStableCategory C) (y : C _⦋0⦌) :
    ∃ (g : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (w : C _⦋0⦌),
      ι₀ ≫ g = SSet.const w ∧ IsFinalCone g w ∧ IsSuspension C w y ∧
      (cospanFirst g).app _ (stdSimplex.obj₀Equiv.symm 1) = y ∧
      IsStronglyFinal ((cospanFirst g).app _ (stdSimplex.obj₀Equiv.symm 0)) ∧
      IsStronglyFinal ((cospanSecond g).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  have := hC.quasicategory
  obtain ⟨o, ho⟩ := hC.exists_zero
  obtain ⟨e⟩ := SSet.IsHomInitial.nonempty_edge ho.1 y
  obtain ⟨x'', y'', f'', g, g'', k, τ₁, τ₂, hy'', hpb⟩ := hC.exists_fiber e
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hv, hpo⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  have hiff := NerveSquare.isPullbackSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  have hd : ((unitSquareEdge 1 0 1 1).map z).edge = e.edge := by
    rw [← τ₂.d₀, ← h₂]
    exact ((unitSquareTriangle 1 0).map z).d₀.symm
  have h10 : z.app _ (unitSquareVertex 1 0) = o :=
    ((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans ((congrArg (C.δ 1) hd).trans e.src_eq)
  have h11 : z.app _ (unitSquareVertex 1 1) = y :=
    ((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans ((congrArg (C.δ 0) hd).trans e.tgt_eq)
  have hz01 : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) := hv.symm ▸ hy''
  refine ⟨cospanCollapse ≫ z, z.app _ (unitSquareVertex 0 0), ι₀_cospanCollapse_comp z,
    (isPullbackSquare_iff_isFinalCone z).1 (hiff.2 hpb), ?_, ?_, ?_, ?_⟩
  · exact h11 ▸ isSuspension_of_square z hz01 (h10.symm ▸ ho)
      (hpo.2 ((hC.pullback_iff_pushout τ₁ τ₂ hy'').1 hpb))
  · rw [cospanFirst_cospanCollapse_app_one, h11]
  · rw [cospanFirst_cospanCollapse_app_zero, h10, isStronglyFinal_iff_isHomTerminal]
    exact ho.2
  · rw [cospanSecond_cospanCollapse_app_zero, isStronglyFinal_iff_isHomTerminal]
    exact hz01.2

variable [HasShift (hoFunctor.obj C) ℤ] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))

include φ

/-- **A set detecting invertible edges detects zero objects.**  An object of a stable ∞-category
that receives only zero morphisms from the shifts of a set detecting invertible edges is zero in
the homotopy category. -/
theorem isZero_of_forall_hom_eq_zero_of_detectsInvertible (hC : IsStableCategory C)
    {S : Set (C _⦋0⦌)} (hdet : DetectsInvertible S)
    {N : C _⦋0⦌} (hN : ∀ s ∈ S, ∀ (n : ℤ) (f : (hoObj s)⟦n⟧ ⟶ hoObj N), f = 0) :
    IsZero (hoObj N) := by
  have := hC.quasicategory
  obtain ⟨z, hz⟩ := hC.exists_zero
  have hzf : IsStronglyFinal z := (isStronglyFinal_iff_isHomTerminal z).2 hz.2
  obtain ⟨e⟩ := hzf.nonempty_edge N
  have hfill : ∀ s ∈ S, ∀ n, ArrowsFill s N n := fun s hs n =>
    arrowsFill_of_loops {y | ∀ (n : ℤ) (f : (hoObj s)⟦n⟧ ⟶ hoObj y), f = 0}
      (fun y hy a b => by
        let i := (shiftFunctorZero (hoFunctor.obj C) ℤ).app (hoObj s)
        exact (cancel_epi i.hom).1 ((hy 0 _).trans (hy 0 _).symm))
      (fun y hy => by
        obtain ⟨g, w, h₀, hg, hw, hgy, hz₁, hz₂⟩ := exists_loop_cone_of_isStableCategory hC y
        refine ⟨g, w, h₀, hg, fun m f => (shiftFunctor _ (1 : ℤ)).map_injective ?_, hgy, hz₁, hz₂⟩
        obtain ⟨i⟩ := nonempty_shift_iso_of_isSuspension φ hw
        rw [Functor.map_zero]
        refine (cancel_epi ((shiftFunctorAdd' _ m 1 (m + 1) rfl).app (hoObj s)).hom).1
          ((cancel_mono i.hom).1 ?_)
        exact (hy (m + 1) _).trans (by rw [comp_zero, zero_comp]))
      n N (hN s hs)
  have hinv : IsInvertibleEdge e := hdet e fun s hs =>
    solvesBoxes_of_arrowsFill e (hfill s hs) fun n R R₀ R₁ =>
      hzf.exists_extension_ends R (SSet.const s) (SSet.const z)
        (by rw [R₀, comp_const]) (by rw [R₁, comp_const]) fun _ _ _ => SSet.const_app_vertex _ _
  have := subsingleton_hom_of_isHomInitial hz.1 z
  have hz0 : IsZero (hoObj z) := (IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)
  have : IsIso (edgeClass e) := by
    obtain ⟨g, g', ⟨h⟩, ⟨h'⟩⟩ := hinv
    exact isIso_homMk_of_invStruct (IsInvertibleEdge.nonempty_invStruct ⟨g, g', ⟨h⟩, ⟨h'⟩⟩).some
  exact hz0.of_iso (@asIso _ _ _ _ (edgeClass e) this)

/-- **Generators under colimits detect zero objects.**  An object of a stable ∞-category that
receives only zero morphisms from the shifts of a generating set is zero in the homotopy
category. -/
theorem isZero_of_forall_hom_eq_zero_of_generates (hC : IsStableCategory C) {S : Set (C _⦋0⦌)}
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C),
      IsColimitCocone h x ∧ ∀ k, (ι₀ ≫ h).app _ k ∈ S)
    {N : C _⦋0⦌} (hN : ∀ s ∈ S, ∀ (n : ℤ) (f : (hoObj s)⟦n⟧ ⟶ hoObj N), f = 0) :
    IsZero (hoObj N) :=
  have := hC.quasicategory
  isZero_of_forall_hom_eq_zero_of_detectsInvertible φ hC (DetectsInvertible.of_generates hgen) hN

end InfinityCat
