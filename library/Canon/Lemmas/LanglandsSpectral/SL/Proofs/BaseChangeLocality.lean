import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.OverSliceLocality
import Canon.Lemmas.InfinityCat.LeftStraighten.TrivialOfFibrewise
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Locality along maps that are weak equivalences after base change to every slice

Let `η : T ⟶ U` be a map to a left fibration over a quasicategory `S` whose base changes to the
slices over the vertices of `S` are weak homotopy equivalences. Then `η` is a covariant
equivalence: every left fibration over a base of `U` is local along it. To show that the base
changes are equivalences one may restrict weak homotopy equivalences to unions of components.

See more: Lurie, *Higher topos theory*, Propositions 2.2.3.13 and 4.1.2.15.

## Main results

* `LanglandsSpectral.isLocalAlong_of_isWeakEquivalence_baseChange`: the criterion.
* `LanglandsSpectral.rlp_monomorphisms_of_isWeakEquivalence_baseChange`: trivial fibrations.
* `LanglandsSpectral.isWeakEquivalence_preimage_of_isComponentwise`: restriction to components.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {B S : SSet.{u}}

/-- A left fibration lifts homotopies from their starts. -/
theorem exists_lift_homotopy {L : SSet.{u}} {p : L ⟶ S}
    (hp : SSet.leftFibrations p) {P : SSet.{u}} (φ : P ⟶ L) (H : P ⊗ Δ[1] ⟶ S)
    (hφ : SSet.ι₀ ≫ H = φ ≫ p) : ∃ Φ : P ⊗ Δ[1] ⟶ L, SSet.ι₀ ≫ Φ = φ ∧ Φ ≫ p = H := by
  obtain ⟨Φ, h₁, -, h₂⟩ := hp.exists_homotopy_lift (⊥ : P.Subcomplex).ι H
    (fst _ _ ≫ (⊥ : P.Subcomplex).ι ≫ φ) φ
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) hφ.symm
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  exact ⟨Φ, h₂, h₁⟩

variable [SSet.Quasicategory S]

omit [SSet.Quasicategory S] in
/-- **A left fibration between left fibrations over `S` that is a weak equivalence after base
change to every slice of `S` is a trivial fibration.** -/
theorem rlp_monomorphisms_of_isWeakEquivalence_baseChange {Z L : SSet.{u}} {π : Z ⟶ L}
    (hπ : SSet.leftFibrations π) {q : L ⟶ S} (hq : SSet.leftFibrations q)
    (h : ∀ s : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (SSet.baseChange.map (SSet.overVertex.forget s) π (rfl : π ≫ q = _))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp π := by
  have hp : SSet.leftFibrations (π ≫ q) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hπ hq
  have htriv := SSet.leftFibrations.rlp_monomorphisms_of_fibrewise_isWeakEquivalence hπ hq rfl
    fun s => by
      let ω := SSet.overVertex.forget s
      refine (SSet.isWeakEquivalence_toSliceBaseChange (exists_lift_homotopy hq) s).of_comp_right ?_
      have e : SSet.pullbackFibreMap π (rfl : π ≫ q = _) (SSet.const (X := Δ[0]) s) ≫
          SSet.toSliceBaseChange q s =
            SSet.toSliceBaseChange (π ≫ q) s ≫ SSet.baseChange.map ω π rfl := by
        rw [← cancel_mono (SSet.baseChange.complex ω q).ι]
        change SSet.pullbackFibreMap π _ _ ≫
            lift (pullback.fst _ _) (SSet.const (SSet.overVertex.idVertex s)) =
          lift (pullback.fst _ _) (SSet.const (SSet.overVertex.idVertex s)) ≫
            π ▷ SSet.overVertex s
        rw [comp_lift, SSet.pullbackFibreMap_fst, SSet.comp_const, lift_whiskerRight]
      rw [e]
      exact (SSet.isWeakEquivalence_toSliceBaseChange (exists_lift_homotopy hp) s).comp (h s)
  exact htriv

/-- **Left fibrations are local along maps to a left fibration over `S` that are weak equivalences
after base change to every slice of `S`.** -/
theorem isLocalAlong_of_isWeakEquivalence_baseChange {T U : Over B} (η : T ⟶ U) {q : U.left ⟶ S}
    (hq : SSet.leftFibrations q)
    (h : ∀ s : S _⦋0⦌, HigherCat.IsWeakEquivalence
      (SSet.baseChange.map (SSet.overVertex.forget s) η.left (rfl : η.left ≫ q = _)))
    {W : Over B} (hW : SSet.leftFibrations W.hom) : SSet.IsLocalAlong η W := by
  obtain ⟨Z, i, π, -, hi, hπ, hiπ⟩ := SSet.exists_leftAnodyne_comp_leftFibration η.left
  have hp : SSet.leftFibrations (π ≫ q) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hπ hq
  -- on each slice `π` is a weak equivalence
  have htriv := rlp_monomorphisms_of_isWeakEquivalence_baseChange hπ hq fun s => by
    refine (SSet.isWeakEquivalence_of_leftAnodyne (SSet.leftAnodyne_baseChange_map
      (SSet.liftsHomotopiesFromOne_overVertex_forget s) hi
      ((reassoc_of% hiπ) q : i ≫ π ≫ q = η.left ≫ q))).of_comp_left ?_
    refine Eq.subst ?_ (h s)
    rw [← cancel_mono (SSet.baseChange.complex (SSet.overVertex.forget s) q).ι]
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext ?_ rfl
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hiπ m) _).symm
  -- so it has a section inverse to it over the base
  obtain ⟨σ, H, hσ, h₀, h₁, hH⟩ := InfinityCat.exists_section_homotopy_over π fun n =>
    htriv _ (MorphismProperty.monomorphisms.infer_property _)
  let P : Over B := Over.mk (π ≫ U.hom)
  let i' : T ⟶ P := Over.homMk i (by
    show i ≫ π ≫ U.hom = T.hom
    rw [reassoc_of% hiπ, Over.w η])
  let π' : P ⟶ U := Over.homMk π rfl
  let σ' : U ⟶ P := Over.homMk σ (by
    show σ ≫ π ≫ U.hom = U.hom
    rw [reassoc_of% hσ])
  have hl : SSet.IsLocalAlong π' W := SSet.isLocalAlong_of_homotopyInverse hW π' σ' H h₀ h₁
    (by show H ≫ π ≫ U.hom = fst _ _ ≫ π ≫ U.hom; rw [reassoc_of% hH])
    (fst _ _) (SSet.ι₀_fst _) (by rw [SSet.ι₁_fst]; exact hσ.symm) rfl
  have hη : η = i' ≫ π' := Over.OverMorphism.ext hiπ.symm
  rw [hη]
  exact (SSet.isLocalAlong_of_leftAnodyne i' hi hW).comp hl

variable {X Y : SSet.{u}}

/-- The inclusion of a componentwise simplicial subset is a componentwise monomorphism. -/
theorem isComponentwiseMono_ι {C : Y.Subcomplex} (hC : C.IsComponentwise) :
    HigherCat.IsComponentwiseMono C.ι :=
  ⟨fun _ _ _ h => Subtype.ext h, fun _ σ v h => by
    obtain ⟨⟨y, hy⟩, e⟩ := h
    obtain rfl : y = Y.map v.op σ := e
    exact ⟨⟨σ, hC σ v.op hy⟩, rfl⟩⟩

/-- **A weak equivalence restricts to the preimage of a union of components.** -/
theorem isWeakEquivalence_preimage_of_isComponentwise {f : X ⟶ Y}
    (hf : HigherCat.IsWeakEquivalence f) {C : Y.Subcomplex} (hC : C.IsComponentwise) :
    HigherCat.IsWeakEquivalence
      (SSet.Subcomplex.lift ((C.preimage f).ι ≫ f) (by rintro d _ ⟨x, rfl⟩; exact x.2) :
        (C.preimage f : SSet.{u}) ⟶ C) := by
  let f' : (C.preimage f : SSet.{u}) ⟶ C :=
    SSet.Subcomplex.lift ((C.preimage f).ι ≫ f) (by rintro d _ ⟨x, rfl⟩; exact x.2)
  have hi := isComponentwiseMono_ι (hC.preimage f)
  have hj := isComponentwiseMono_ι hC
  rcases isEmpty_or_nonempty ((C.preimage f : SSet.{u}) _⦋0⦌) with hA | ⟨⟨a⟩⟩
  · have hA' : ∀ L, IsEmpty ((C.preimage f : SSet.{u}).obj L) := fun L =>
      ⟨fun z => hA.false (HigherCat.vertex (n := L.unop) z 0)⟩
    have hB : ∀ L, IsEmpty ((C : SSet.{u}).obj L) := fun L => ⟨fun z => by
      let y := HigherCat.vertex (n := L.unop) z 0
      obtain ⟨c, hc⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk y.1)
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
      rw [SSet.mapπ₀_mk] at hc
      obtain ⟨w, hw⟩ := (hj.mem_range_of_π₀_mk_eq hc).2 ⟨y, rfl⟩
      exact hA.false ⟨x, show f.app _ x ∈ C.obj _ from
        (show w.1 = f.app _ x from hw) ▸ w.2⟩⟩
    have : ∀ L, IsIso (f'.app L) := fun L => (isIso_iff_bijective _).2
      ⟨fun z => (hA' L).elim z, fun z => (hB L).elim z⟩
    have : IsIso f' := NatIso.isIso_of_isIso_app _
    exact HigherCat.isWeakEquivalence_of_isIso f'
  · obtain ⟨r, hr, hr'⟩ := hi.exists_retraction a
    obtain ⟨s, hs, hs'⟩ := hj.exists_retraction (f'.app (op ⦋0⦌) a)
    have w : r ≫ f' = f ≫ s := by
      refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_
      change f'.app L (r.app L x) = s.app L (f.app L x)
      by_cases hx : f.app L x ∈ C.obj L
      · exact (congrArg (f'.app L) (ConcreteCategory.congr_hom (NatTrans.congr_app hr L)
            ⟨x, hx⟩)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hs L) ⟨f.app L x, hx⟩).symm
      · refine (congrArg (f'.app L) (hr' L.unop x ?_)).trans
          ((NatTrans.naturality_apply f' _ a).trans (hs' L.unop (f.app L x) ?_).symm)
        · rintro ⟨z, rfl⟩
          exact hx z.2
        · rintro ⟨z, hz⟩
          exact hx (hz ▸ z.2)
    exact HigherCat.IsWeakEquivalence.of_retractArrow (f := f') (f' := f)
      { i := Arrow.homMk (C.preimage f).ι C.ι rfl
        r := Arrow.homMk r s w
        retract := Arrow.hom_ext _ _ hr hs } hf

end LanglandsSpectral

end
