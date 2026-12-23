import Canon.Lemmas.InfinityCat.DiagramCoreflection.Coreflector
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Fibres in a part of a coreflective subcategory

Let `C` be stable and `R` a coreflector onto the full subcategory on `P`.  A set `S` of objects of
`P` that contains a zero object and the coreflections of the fibres of its arrows spans a full
subcategory with fibres.

## Main results

* `InfinityCat.exists_nullPullback`: fibres in a stable ∞-category, as squares.
* `InfinityCat.IsCoreflector.exists_nullPullback`: fibres in the full subcategory.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {P S : Set (C _⦋0⦌)}

/-- In a stable ∞-category every edge is the right edge of a null pullback square. -/
theorem exists_nullPullback (hC : IsStableCategory C) {x y : C _⦋0⦌} (f : Edge x y) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge ∧
      IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have := hC.quasicategory
  obtain ⟨x'', y'', f'', g, g'', h, τ₁, τ₂, hy, hpb⟩ := hC.exists_fiber f
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hv, -⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  refine ⟨z, ?_, hv.symm ▸ hy, (NerveSquare.isPullbackSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2 hpb⟩
  rw [← τ₂.d₀, ← h₂]
  exact ((unitSquareTriangle 1 0).map z).d₀.symm

/-- A set of objects closed under equivalences contains all zero objects or none. -/
theorem mem_of_isZeroVertex [Quasicategory C]
    (hS : ∀ a b (g : Edge a b), IsInvertibleEdge g → b ∈ S → a ∈ S)
    (h₀ : ∃ v ∈ S, IsZeroVertex C v) {x : C _⦋0⦌} (hx : IsZeroVertex C x) : x ∈ S := by
  obtain ⟨v, hvS, hv⟩ := h₀
  obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 hv.2).nonempty_edge x
  exact hS _ _ e (IsStronglyInitial.isInvertibleEdge (isStronglyInitial_of_isHomInitial hx.1)
    (isStronglyInitial_of_isHomInitial hv.1) e) hvS

/-- The inclusion of a full subcategory in another one. -/
theorem isFullInclusion_fullMap_id (hSP : S ⊆ P) :
    SSet.IsFullInclusion (fullMap (𝟙 C) fun _ hx => hSP hx :
      (fullSubcomplex C S : SSet.{u}) ⟶ (fullSubcomplex C P : SSet.{u})) where
  mono := by
    have : Mono (fullMap (𝟙 C) (fun _ hx => hSP hx) ≫ (fullSubcomplex C P).ι :
        (fullSubcomplex C S : SSet.{u}) ⟶ C) := by
      rw [fullMap_ι, Category.comp_id]
      infer_instance
    exact mono_of_mono _ (fullSubcomplex C P).ι
  exists_lift f hf := by
    obtain ⟨g, hg⟩ := (SSet.isFullInclusion_infinityCat_fullSubcomplex S).exists_lift
      (f ≫ (fullSubcomplex C P).ι) fun t => by
        obtain ⟨s, hs⟩ := hf t
        exact ⟨s, congrArg ((fullSubcomplex C P).ι.app _) hs⟩
    refine ⟨g, (cancel_mono (fullSubcomplex C P).ι).1 ?_⟩
    rw [Category.assoc, fullMap_ι, Category.comp_id, hg]

/-- A full inclusion reflects pullback squares. -/
theorem _root_.SSet.IsFullInclusion.isPullbackSquare_of_comp {A B : SSet.{u}} [Quasicategory A]
    [Quasicategory B] {i : A ⟶ B} (hi : SSet.IsFullInclusion i)
    {w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A}
    (h : IsPullbackSquare ((unitSquareTriangle 0 1).map (w ≫ i))
      ((unitSquareTriangle 1 0).map (w ≫ i))) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) := by
  have : Quasicategory A.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare] at h ⊢
  refine hi.op.isPushoutSquare_of_comp ?_
  rwa [opSquare_comp]

namespace IsCoreflector

variable [Quasicategory C] {R : C ⟶ (fullSubcomplex C P : SSet.{u})} (hR : IsCoreflector R)
include hR

/-- A square of the full subcategory on `S` is a pullback square when it is the coreflection of
one. -/
theorem isPullbackSquare (hSP : S ⊆ P) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcomplex C S : SSet.{u}))
    (hw : w ≫ (fullSubcomplex C S).ι = z ≫ R ≫ (fullSubcomplex C P).ι) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) := by
  have : Quasicategory (fullSubcomplex C S : SSet.{u}) := quasicategory_fullSubcomplex S
  have : Quasicategory (fullSubcomplex C P : SSet.{u}) := quasicategory_fullSubcomplex P
  refine (isFullInclusion_fullMap_id hSP).isPullbackSquare_of_comp ?_
  have e : w ≫ fullMap (𝟙 C) (fun _ hx => hSP hx) = z ≫ R := by
    rw [← cancel_mono (fullSubcomplex C P).ι, Category.assoc, fullMap_ι, Category.comp_id, hw,
      Category.assoc]
  rw [e]
  exact hR.isPullbackSquare_comp z hz

omit [Quasicategory C] in
/-- A map with values in `P` is naturally equivalent to its coreflection. -/
theorem areNaturallyEquivalent_comp {A : SSet.{u}} (a : A ⟶ C) (ha : ∀ k, a.app _ k ∈ P) :
    AreNaturallyEquivalent a (a ≫ R ≫ (fullSubcomplex C P).ι) := by
  have h := (hR.areNaturallyEquivalent_id.comp_right (fullSubcomplex C P).ι).comp_left
    (Subcomplex.lift a (range_le_fullSubcomplex _ ha))
  simpa only [Category.id_comp, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc] using h

/-- An object of `P` is isomorphic to its coreflection. -/
theorem nonempty_iso {x : C _⦋0⦌} (hx : x ∈ P) : Nonempty (hoObj x ≅ hoObj (R.app _ x).1) := by
  have : Quasicategory (fullSubcomplex C P : SSet.{u}) := quasicategory_fullSubcomplex P
  exact vertexIso_app_of_areNaturallyEquivalent (hR.areNaturallyEquivalent_comp
    (fullSubcomplex C P).ι fun k => (vertex_mem_fullSubcomplex_iff _).1 k.2)
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩

/-- The coreflection of a zero object of `P` is a zero object. -/
theorem isZeroVertex_app {x : C _⦋0⦌} (hx : x ∈ P) (h₀ : IsZeroVertex C x) :
    IsZeroVertex C (R.app _ x).1 :=
  isZeroVertex_of_iso (hR.nonempty_iso hx).some h₀

variable (hSP : S ⊆ P) (hS : ∀ a b (g : Edge a b), IsInvertibleEdge g → b ∈ S → a ∈ S)
include hSP hS

/-- The coreflection of an object of `S` lies in `S`. -/
theorem app_mem {x : C _⦋0⦌} (hx : x ∈ S) : (R.app _ x).1 ∈ S := by
  obtain ⟨e, he⟩ := (hR.areNaturallyEquivalent_comp (fullSubcomplex C S).ι fun k =>
    hSP ((vertex_mem_fullSubcomplex_iff _).1 k.2)).symm.exists_edge
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  exact hS _ _ e he hx

variable (h₀ : ∃ v ∈ S, IsZeroVertex C v)
  (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
    z.app _ (unitSquareVertex 1 0) ∈ S → z.app _ (unitSquareVertex 1 1) ∈ S →
    (R.app _ (z.app _ (unitSquareVertex 0 0))).1 ∈ S)
include h₀ hfib

/-- The coreflection of a null pullback square on an arrow of `S` is one in the full subcategory on
`S`. -/
theorem exists_coreflected_square (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hpb : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (m10 : z.app _ (unitSquareVertex 1 0) ∈ S) (m11 : z.app _ (unitSquareVertex 1 1) ∈ S) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcomplex C S : SSet.{u}),
      w ≫ (fullSubcomplex C S).ι = z ≫ R ≫ (fullSubcomplex C P).ι ∧
      IsZeroVertex (fullSubcomplex C S : SSet.{u}) (w.app _ (unitSquareVertex 0 1)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) := by
  have m01 := mem_of_isZeroVertex hS h₀ hz
  obtain ⟨w, hw⟩ := (SSet.isFullInclusion_infinityCat_fullSubcomplex S).exists_square_lift
    (z ≫ R ≫ (fullSubcomplex C P).ι) fun a b => by
      refine ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 (?_ :
        (R.app _ (z.app _ (unitSquareVertex a b))).1 ∈ S)⟩, rfl⟩
      fin_cases a <;> fin_cases b
      exacts [hfib z hz hpb m10 m11, hR.app_mem hSP hS m01, hR.app_mem hSP hS m10,
        hR.app_mem hSP hS m11]
  exact ⟨w, hw, (SSet.isFullInclusion_infinityCat_fullSubcomplex S).isZeroVertex_of_app
    ((congrArg (IsZeroVertex C) (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ (unitSquareVertex 0 1)) hw)).mpr (hR.isZeroVertex_app (hSP m01) hz)),
    hR.isPullbackSquare hSP z hpb w hw⟩

/-- **Fibres in the full subcategory on `S`.** -/
theorem exists_nullPullback (hC : IsStableCategory C)
    {x y : (fullSubcomplex C S : SSet.{u}) _⦋0⦌} (f : Edge x y) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcomplex C S : SSet.{u}),
      z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge ∧
      IsZeroVertex (fullSubcomplex C S : SSet.{u}) (z.app _ (unitSquareVertex 0 1)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory (fullSubcomplex C S : SSet.{u}) := quasicategory_fullSubcomplex S
  obtain ⟨z, hf, hz, hpb⟩ := InfinityCat.exists_nullPullback hC (f.map (fullSubcomplex C S).ι)
  obtain ⟨w, hw, hw₀, hwpb⟩ := hR.exists_coreflected_square hSP hS h₀ hfib z hz hpb
    ((congrArg (· ∈ S) (((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans
      ((congrArg (C.δ 1) hf).trans (f.map (fullSubcomplex C S).ι).src_eq))).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 x.2))
    ((congrArg (· ∈ S) (((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans
      ((congrArg (C.δ 0) hf).trans (f.map (fullSubcomplex C S).ι).tgt_eq))).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 y.2))
  let r : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    SSet.yonedaEquiv.symm (unitSquareEdge 1 0 1 1).edge
  have : Mono r := mono_unitSquareEdge_right
  have hr : AreNaturallyEquivalent (r ≫ w) (SSet.yonedaEquiv.symm f.edge) := by
    refine areNaturallyEquivalent_of_comp_ι ?_
    refine (congrArg (AreNaturallyEquivalent · _) ?_).mp (hR.areNaturallyEquivalent_comp
      (SSet.yonedaEquiv.symm f.edge ≫ (fullSubcomplex C S).ι) fun k =>
        hSP ((vertex_mem_fullSubcomplex_iff _).1
          ((SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) k).2)).symm
    rw [Category.assoc r, hw, ← Category.assoc r]
    refine congrArg (· ≫ R ≫ (fullSubcomplex C P).ι) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact hf.symm
  obtain ⟨b, hb⟩ := hr.exists_invertible_edge
  obtain ⟨w', hw', h₁, -, h₂⟩ := exists_square_edge_eq r w (SSet.yonedaEquiv.symm f.edge)
    (b.ofEq rfl rfl) hb
  refine ⟨w', ?_, h₁ hw₀, h₂ hwpb⟩
  have := congrArg SSet.yonedaEquiv hw'
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

end IsCoreflector

end InfinityCat
