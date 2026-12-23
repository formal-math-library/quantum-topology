import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.CofinalOverSlices
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.OverSliceLocality
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit

/-!
# Accessible left fibrations are local along their points over the generators

Let `A` be a quasicategory and `P` a set of `κ`-compact objects of which each object is a small
`κ`-filtered colimit.  If a left fibration `p : E ⟶ A` takes these colimit cocones to colimits,
left fibrations over `E` are local along the points over `P`: `E` is the left Kan extension of its
restriction to `P`.  A finite diagram of objects of `P` over `x` maps by a natural transformation
to one object of the diagram with colimit `x`, so the over-slices are contractible.

## Main results

* `LanglandsSpectral.isContractible_conePoints_of_compact`: paths over all objects of `P` over `x`.
* `LanglandsSpectral.isLocalAlong_of_generators`: locality.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {A E : SSet.{u}} [Quasicategory A] {p : E ⟶ A} {κ : Cardinal.{w}} {P : Set (A _⦋0⦌)}

/-- **Paths over all the objects of `P` over `x` ending at a point are contractible**, when they
are over a filtered diagram in `P` with colimit `x`. -/
theorem isContractible_conePoints_of_compact (hκ : κ.IsRegular) (hp : leftFibrations p)
    (hP : ∀ a ∈ P, SSet.IsCardinalCompact.{w} κ a) {x : A _⦋0⦌} {K : SSet.{u}}
    [∀ n, Small.{w} (K.obj n)] [Quasicategory K] (hK : SSet.IsCardinalFiltered.{w} κ K)
    {L : SSet.{u}} (i : L ⟶ altSliceOver (yonedaEquiv.symm x)) [Mono i]
    (hi : ∀ l : L _⦋0⦌, (altSliceOver.forget _).app _ (i.app _ l) ∈ P)
    (hlift : ∀ {Z : SSet.{u}} (f : Z ⟶ altSliceOver (yonedaEquiv.symm x)),
      (∀ z : Z _⦋0⦌, (altSliceOver.forget _).app _ (f.app _ z) ∈ P) → ∃ g : Z ⟶ L, g ≫ i = f)
    (π : K ⟶ L) (hh : IsColimitCocone ((π ≫ i) ▷ Δ[1] ≫ altSliceOver.cocone x) x)
    {y : E _⦋0⦌} (hy : p.app _ y = x)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p
      (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ (π ≫ i) ▷ Δ[1] ≫ altSliceOver.cocone x)) ι₀)) :
    IsContractible (conePoints p (i ▷ Δ[1] ≫ altSliceOver.cocone x) y) := by
  have hKf : ∀ (B : SSet.{u}) [B.Finite] (s : B ⟶ K), ∃ (v : K _⦋0⦌) (H : B ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v := fun B _ s => hK.exists_homotopy_const hκ.aleph0_le B s
  let hL : L ⊗ Δ[1] ⟶ A := i ▷ Δ[1] ≫ altSliceOver.cocone x
  let hK' : K ⊗ Δ[1] ⟶ A := (π ≫ i) ▷ Δ[1] ≫ altSliceOver.cocone x
  have hπ : π ▷ Δ[1] ≫ hL = hK' := by simp only [hL, hK', comp_whiskerRight_assoc]
  have hendK : ι₁ ≫ hK' = const (p.app _ y) := by rw [hh.1, hy]
  have hendL : ι₁ ≫ hL = const (p.app _ y) := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, hy]
  have := quasicategory_altSliceOver x
  refine isContractible_of_finite_eqvGen_homotopy fun B _ f => ?_
  -- a natural transformation to one object of the diagram
  let d : B ⟶ L := f ≫ conePointsBase p hL y
  have hgood : IsGoodDiagram (π ≫ i) (d ≫ i) := IsGoodDiagram.of_vertices hK hκ _
    (fun b => by
      rw [const_comp]
      exact (hP _ (hi (d.app _ b))).isGoodDiagram hκ.aleph0_le hK hh rfl)
    (have : Finite (Σ n, B.nonDegenerate n) := Cardinal.lt_aleph0_iff_finite.1
      (by simpa using lift_mk_lt_of_finite.{u} B)
    hasCardinalLT_of_finite _ κ hκ.aleph0_le)
  obtain ⟨k₀⟩ := hK.nonempty_vertex hκ.aleph0_le
  have hempty : ∀ m, IsEmpty ((∂Δ[0] : SSet.{u}).obj m) := fun m => ⟨fun z => by
    obtain ⟨z, hz⟩ := z
    rw [boundary_zero] at hz
    exact hz⟩
  let u : (∂Δ[0] : SSet.{u}) ⟶ sliceOver (π ≫ i) (d ≫ i) :=
    { app := fun m => ↾fun z => (hempty m).elim z
      naturality := fun m _ _ => ConcreteCategory.hom_ext _ _ fun z => (hempty m).elim z }
  obtain ⟨k, e, H, -, hH, -, -, -, v, -, hv⟩ := hgood 0 k₀ u (const k₀)
    (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => (hempty m).elim z)
    (Category.comp_id _)
  rw [Category.comp_id] at hH
  rw [hH, Edge.ι₁_snd_toMap] at hv
  obtain ⟨G, hG₀, hG₁, -⟩ := sliceOver.exists_hom_eq v
  rw [hv] at hG₁
  let s : B ⟶ B ⊗ Δ[0] := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B)
  have hs₀ : ι₀ ≫ s ▷ Δ[1] ≫ G = d ≫ i := by
    rw [ι₀_comp_assoc, hG₀, lift_fst_assoc, Category.id_comp]
  have hs₁ : ι₁ ≫ s ▷ Δ[1] ≫ G = const (i.app _ (π.app _ k)) := by
    rw [ι₁_comp_assoc, hG₁, lift_snd_assoc, const_comp, comp_const]
    rfl
  obtain ⟨F, hF⟩ := hlift (s ▷ Δ[1] ≫ G) (fun ⟨b, t⟩ => by
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases t
    · have e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hs₀ (op ⦋0⦌)) b
      exact (congrArg ((altSliceOver.forget _).app _) (show (s ▷ Δ[1] ≫ G).app _ (b, _) = _ from
        e₀)).symm ▸ hi _
    · have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hs₁ (op ⦋0⦌)) b
      exact (congrArg ((altSliceOver.forget _).app _) (show (s ▷ Δ[1] ≫ G).app _ (b, _) = _ from
        e₁.trans (SSet.const_app_vertex _ _))).symm ▸ hi _)
  have hF₀ : ι₀ ≫ F = d := by rw [← cancel_mono i, Category.assoc, hF, hs₀]
  have hF₁ : ι₁ ≫ F = const (π.app _ k) := by
    rw [← cancel_mono i, Category.assoc, hF, hs₁, const_comp]
  -- transport the paths along it, then contract them over the diagram
  obtain ⟨Φ, hΦ, hΦ₀⟩ := (leftFibrations_conePointsBase hp hendL).exists_homotopy_lift₀ F f
    hF₀.symm
  let push : conePoints p hK' y ⟶ conePoints p hL y :=
    conePointsMk (conePointsEval (𝟙 _)) (conePointsBase p hK' y ≫ π)
      (by rw [conePointsEval_comp, Category.id_comp, comp_whiskerRight_assoc, hπ])
      (ι₁_conePointsEval _)
  let f₁ : B ⟶ conePoints p hK' y := conePointsMk (conePointsEval (ι₁ ≫ Φ)) (const k)
    (by rw [conePointsEval_comp, Category.assoc, hΦ, hF₁, ← const_comp k π,
      comp_whiskerRight_assoc, hπ])
    (ι₁_conePointsEval _)
  have hf₁ : f₁ ≫ push = ι₁ ≫ Φ := conePoints_hom_ext
    (by rw [← conePointsEval_naturality, conePointsEval_mk, conePointsEval_naturality,
      Category.comp_id, conePointsEval_mk])
    (by rw [Category.assoc, conePointsMk_base, ← Category.assoc, conePointsMk_base, const_comp,
      Category.assoc, hΦ, hF₁])
  obtain ⟨_, m, -, hm⟩ := exists_eqvGen_homotopy_const_of_isWeakEquivalence (g := 𝟙 K) hp hKf
    (by rwa [Category.comp_id]) hendK f₁ (fst _ _ ≫ const k)
    (by rw [ι₀_fst_assoc]; exact (conePointsMk_base _ _ _ _).symm) (by rw [ι₁_fst_assoc]; rfl)
  refine ⟨push.app _ m, .trans _ _ _ (.rel f (ι₁ ≫ Φ) ⟨RelativeMorphism.Homotopy.mk Φ hΦ₀ rfl
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim)⟩) ?_⟩
  rw [← hf₁, ← const_comp]
  refine Relation.EqvGen.rec (fun a b ⟨h⟩ => .rel _ _ ?_) (fun a => .refl _)
    (fun a b _ ih => ih.symm) (fun a b c _ _ ih ih' => ih.trans _ _ _ ih') hm
  exact ⟨RelativeMorphism.Homotopy.mk (h.h ≫ push) (by rw [reassoc_of% h.h₀]; rfl)
    (by rw [reassoc_of% h.h₁]; rfl)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim)⟩

/-- **An accessible left fibration is the left Kan extension of its points over the generators**:
left fibrations are local along the inclusion of these points. -/
theorem isLocalAlong_of_generators (hκ : κ.IsRegular) (hp : leftFibrations p)
    (hP : ∀ a ∈ P, SSet.IsCardinalCompact.{w} κ a)
    (hgen : ∀ x : A _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ A),
      SSet.IsCardinalFiltered.{w} κ K ∧ IsColimitCocone h x ∧
        (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ P) ∧
        HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p
          (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    {B : SSet.{u}} (c : E ⟶ B) {W : Over B} (hW : leftFibrations W.hom) :
    IsLocalAlong (Over.homMk (pullback.snd (InfinityCat.fullSubcomplex A P).ι p) :
      Over.mk (pullback.snd (InfinityCat.fullSubcomplex A P).ι p ≫ c) ⟶ Over.mk c) W := by
  have : Quasicategory (Over.mk c).left :=
    have := leftFibrations.innerFibration hp
    quasicategory_of_innerFibration p
  refine isLocalAlong_of_isContractible_overSlices _ (fun w => ?_) hW
  let j := (InfinityCat.fullSubcomplex A P).ι
  let L := baseChange.complex (altSliceOver.forget (yonedaEquiv.symm (p.app _ w))) j
  let i : (L : SSet.{u}) ⟶ altSliceOver (yonedaEquiv.symm (p.app _ w)) := L.ι ≫ snd _ _
  have hLj : L.ι ≫ fst _ _ ≫ j = i ≫ altSliceOver.forget _ :=
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2).trans
      (Category.assoc _ _ _).symm
  have : Mono i := (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2
    fun a b hab => Subtype.ext (Prod.ext (Subtype.ext (a.2.trans
      ((congrArg ((altSliceOver.forget _).app n) hab).trans b.2.symm))) hab)
  have hi : ∀ l : (L : SSet.{u}) _⦋0⦌, (altSliceOver.forget _).app _ (i.app _ l) ∈ P := fun l => by
    rw [← show l.1.1.1 = (altSliceOver.forget _).app _ (i.app _ l) from l.2]
    exact (vertex_mem_fullSubcomplex_iff _).1 l.1.1.2
  have hlift : ∀ {Z : SSet.{u}} (f : Z ⟶ altSliceOver (yonedaEquiv.symm (p.app _ w))),
      (∀ z : Z _⦋0⦌, (altSliceOver.forget _).app _ (f.app _ z) ∈ P) →
        ∃ g : Z ⟶ (L : SSet.{u}), g ≫ i = f := fun {Z} f hf =>
    ⟨Subcomplex.lift (lift (Subcomplex.lift (f ≫ altSliceOver.forget _)
      (range_le_fullSubcomplex (P := P) _ hf)) f) (by rintro m _ ⟨z, rfl⟩; rfl), rfl⟩
  obtain ⟨K, _, h, hK, hh, hkP, hw⟩ := hgen (p.app _ w)
  have : Quasicategory K := hK.1
  obtain ⟨s, hs, hs₀⟩ := altSliceOver.exists_cylinder_eq_cocone h hh.1
  obtain ⟨π, hπ⟩ := hlift s fun k => by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hs₀ (op ⦋0⦌)) k
    rw [show (altSliceOver.forget _).app _ (s.app _ k) = _ from this]
    exact hkP k
  have hπh : (π ≫ i) ▷ Δ[1] ≫ altSliceOver.cocone _ = h := by rw [hπ, hs]
  refine isContractible_overSlice_of_cofinal (c := 𝟙 A) hp (wX := p) (wY := 𝟙 E)
    (IsPullback.of_vert_isIso ⟨by simp⟩) (IsPullback.of_hasPullback j p) w
    (q := 𝟙 _) ((Export.isCofinal_iff_o _).2 (SSet.isCofinal_of_rightAnodyne
      (MorphismProperty.of_isIso _ _))) (i ▷ Δ[1] ≫ altSliceOver.cocone _) ?_ ?_ ?_
  · rw [id_whiskerRight, Category.id_comp, Category.comp_id]
  · rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
    rfl
  · exact isContractible_conePoints_of_compact hκ hp hP hK i hi hlift π (hπh.symm ▸ hh) rfl
      (hπh.symm ▸ hw)

end LanglandsSpectral
