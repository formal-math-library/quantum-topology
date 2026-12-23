import Canon.InfinityCat.CompactGenerators
import Canon.Lemmas.FurtherTheory.InfinityCat.ShiftsGenerate
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects

/-!
# Generation by orthogonality and by closure

A set `G` of objects of a stable infinity-category `C` generates `C`, in the sense of Gaitsgory and
Rozenblyum, when an object `c` with contractible mapping spaces `Maps(x[-i], c)` for all `x` in `G`
and all `i ≥ 0` is zero. The library uses another condition: the only class of objects that contains
`G` and is closed under small colimits and under fibres is the class of all objects. For presentable
`C` the two agree.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, volume 1, chapter 1,
Proposition 5.4.5.

## Main definitions and results

* `FurtherNotions.Generation.Generates`: generation, by orthogonality.
* `FurtherNotions.Generation.GeneratesByClosure`: the closure condition.
* `FurtherNotions.Generation.generates_iff_generatesByClosure`: they agree.
* `FurtherNotions.Generation.isCompactGenerator_iff`: the library's compact generators, by
  orthogonality.
* `FurtherNotions.Generation.isCompactlyGeneratedBy_iff`: the library's sets of compact generators, by
  orthogonality.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat InfinityFoundations
open scoped Cardinal

namespace FurtherNotions.Generation

variable {C : SSet.{u}}

/-- A set `G` of objects of `C` *generates* `C` when every object `c` such that the mapping spaces
`Maps(x[-i], c)` are contractible for all `x` in `G` and all `i ≥ 0` is a zero object. -/
def Generates (G : Set (C _⦋0⦌)) : Prop :=
  ∀ c : C _⦋0⦌, (∀ x ∈ G, ∀ (i : ℕ) (y : C _⦋0⦌), IsShift C (-i) x y →
    trivialFibrations (toUnit (homSpace C y c))) → IsZeroVertex C c

/-- The only class of objects that contains `G` and is closed under colimits of small diagrams and
under fibres is the class of all objects. -/
def GeneratesByClosure (G : Set (C _⦋0⦌)) : Prop :=
  ∀ P : C _⦋0⦌ → Prop, (∀ x ∈ G, P x) →
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C) (c : (coconeSpace p) _⦋0⦌),
      (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c → P (coconeApex c)) →
    (∀ (a b z y : C _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b) (f : Edge b y)
      (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
        IsZeroVertex C z → IsPullbackSquare τ₁ τ₂ → P b → P y → P a) →
    ∀ y, P y

/-- A mapping space is contractible exactly when all spheres of arrows fill. -/
theorem trivialFibrations_toUnit_homSpace_iff (v y : C _⦋0⦌) :
    trivialFibrations (toUnit (homSpace C v y)) ↔ ∀ n, ArrowsFill v y n := by
  rw [trivialFibrations_toUnit_iff_boundary]
  refine forall_congr' fun n => ⟨fun h R R₀ R₁ => ?_, fun h σ => ?_⟩
  · obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (x := v) (y := y)
      ((β_ Δ[1] (∂Δ[n] : SSet.{u})).hom ≫ R) R₀ R₁
    obtain ⟨d, hd⟩ := h k
    refine ⟨(β_ Δ[n] Δ[1]).hom ≫ homSpaceCylinder d, lift_const_zero_homSpaceCylinder d,
      lift_const_one_homSpaceCylinder d, ?_⟩
    rw [BraidedCategory.braiding_naturality_left_assoc, ← homSpaceCylinder_comp, hd, hk,
      SymmetricCategory.symmetry_assoc]
  · obtain ⟨F, h₀, h₁, hF⟩ := h ((β_ (∂Δ[n] : SSet.{u}) Δ[1]).hom ≫ homSpaceCylinder σ)
      (lift_const_zero_homSpaceCylinder σ) (lift_const_one_homSpaceCylinder σ)
    obtain ⟨τ, hτ⟩ := exists_homSpaceCylinder_eq (x := v) (y := y) ((β_ Δ[1] Δ[n]).hom ≫ F) h₀ h₁
    refine ⟨τ, homSpaceCylinder_injective ((homSpaceCylinder_comp _ _).trans ?_)⟩
    rw [hτ, BraidedCategory.braiding_naturality_right_assoc, hF, SymmetricCategory.symmetry_assoc]

/-- There is at most one morphism between objects with contractible mapping space. -/
theorem subsingleton_hom_of_contractible [Quasicategory C] {v y : C _⦋0⦌}
    (h : trivialFibrations (toUnit (homSpace C v y))) : Subsingleton (hoObj v ⟶ hoObj y) :=
  subsingleton_hom_of_arrowsFill_one ((trivialFibrations_toUnit_homSpace_iff v y).1 h 1)

/-- If the space of maps from `x` to `c` is contractible, there is at most one morphism from an
iterated suspension of `x` to `c`. -/
theorem subsingleton_hom_of_isIteratedSuspension (hC : IsStableCategory C) {c : C _⦋0⦌} {m : ℕ}
    {x y : C _⦋0⦌} (h : IsIteratedSuspension C m x y)
    (hx : trivialFibrations (toUnit (homSpace C x c))) : Subsingleton (hoObj y ⟶ hoObj c) := by
  have := hC.quasicategory
  obtain ⟨z, hz⟩ := hC.exists_zero
  obtain ⟨e⟩ := (isStronglyInitial_of_isHomInitial hz.1).nonempty_edge c
  -- the objects from which composition with `0 ⟶ c` is an equivalence are closed under colimits
  let Q : C _⦋0⦌ → Prop := fun d => SolvesBoxes
    (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) (SSet.yonedaEquiv.symm e.edge)
  have hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ C)
      (c : (coconeSpace p) _⦋0⦌), (∀ v : K _⦋0⦌, Q (p.app _ v)) → SSet.IsColimitCocone c →
        Q (coconeApex c) := fun K _ p c hv hc =>
    solvesBoxes_of_isColimitCocone (isColimitCocone_of_sset hc) fun v => by
      rw [ι₀_coconeCylinder]
      exact hv v
  have hfill : ∀ {d : C _⦋0⦌}, trivialFibrations (toUnit (homSpace C d c)) → Q d := fun {d} hd =>
    solvesBoxes_of_arrowsFill e ((trivialFibrations_toUnit_homSpace_iff d z).1 (hz.2 d))
      ((trivialFibrations_toUnit_homSpace_iff d c).1 hd)
  have key : ∀ (m : ℕ) (x : C _⦋0⦌), IsIteratedSuspension C m x y → Q x → Q y := fun m => by
    induction m with
    | zero => exact fun x ⟨i⟩ hx => FurtherTheory.prop_of_iso_of_colimits hcol i hx
    | succ m ih =>
      rintro x ⟨w, ⟨F, hF, rfl, rfl⟩, h⟩ hx
      refine ih _ h ?_
      obtain ⟨⟨h₀₁, hp⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hF
      obtain ⟨p, c', hc', ha, hv⟩ := exists_colimitCocone_of_isPushoutSquare hp
      rw [squareCorner, ← ha]
      refine hcol _ (fun _ => inferInstance) p c' (fun k => ?_) hc'
      rcases hv k with e' | e' | e' <;> rw [e']
      exacts [hx, hfill (h₁₀.1 c), hfill (h₀₁.1 c)]
  refine ⟨fun f g => ?_⟩
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨b', rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨a, ha⟩ := exists_lift_of_solvesBoxes e (key m x h (hfill hx)) b
  obtain ⟨a', ha'⟩ := exists_lift_of_solvesBoxes e (key m x h (hfill hx)) b'
  refine ha.symm.trans (Eq.trans ?_ ha')
  exact congrArg (· ≫ _) ((subsingleton_hom_of_contractible (hz.2 y)).elim _ _)

/-- **Generation by closure gives generation by orthogonality.** -/
theorem GeneratesByClosure.generates (hC : IsStableCategory C) {G : Set (C _⦋0⦌)}
    (hG : GeneratesByClosure.{w} G) : Generates G := by
  intro c hc
  have := hC.quasicategory
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hC n
  let φ := suspensionShiftIso hC
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC φ
  have hsub : ∀ x ∈ G, ∀ (n : ℤ) (y : C _⦋0⦌), IsShift C n x y →
      Subsingleton (hoObj y ⟶ hoObj c) := fun x hx n y h => by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact subsingleton_hom_of_isIteratedSuspension hC h (hc x hx 0 x ⟨Iso.refl _⟩)
    · exact subsingleton_hom_of_contractible (hc x hx m y h)
  have hzero := isZero_of_generators hC (φ := φ) (fun _ => Iff.rfl) hG (X := hoObj c)
    fun x hx n g => (hsub x hx n _ ((isShift_iff φ hC n x _).2 ⟨Iso.refl _⟩)).elim _ _
  obtain ⟨z, hz⟩ := hC.exists_zero
  exact isZeroVertex_of_iso ((isZero_hoObj_of_isZeroVertex hz).iso hzero) hz

/-- An object that receives at most one morphism from each shift of a generating set is zero. -/
theorem Generates.isZeroVertex (hC : IsStableCategory C) {G : Set (C _⦋0⦌)} (hG : Generates G)
    {c : C _⦋0⦌} (hc : ∀ x ∈ G, ∀ (n : ℤ) (y : C _⦋0⦌), IsShift C n x y →
      Subsingleton (hoObj y ⟶ hoObj c)) : IsZeroVertex C c := by
  have := hC.quasicategory
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let φ := suspensionShiftIso hC
  refine hG c fun x hx i y hy => (trivialFibrations_toUnit_homSpace_iff y c).2
    (arrowsFill_of_orthogonal hC (N := {w | ∀ (n : ℤ) (y : C _⦋0⦌), IsShift C n x y →
      Subsingleton (hoObj y ⟶ hoObj w)}) (fun b hb w hw n y h => ?_) (exists_isSuspension_to hC)
        (fun w hw => hw _ y hy) (hc x hx))
  obtain ⟨y', hy'⟩ := exists_isSuspension hC y
  obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hw
  obtain ⟨e'⟩ := nonempty_shift_iso_of_isSuspension φ hy'
  obtain ⟨i⟩ := (isShift_iff φ hC n x y).1 h
  have : Subsingleton (hoObj y' ⟶ hoObj b) := hb (n + 1) y' ((isShift_iff φ hC _ x y').2
    ⟨(shiftFunctorAdd' _ n 1 (n + 1) rfl).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso i ≪≫ e'⟩)
  have := (e'.homCongr e).subsingleton
  exact (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map_injective.subsingleton

/-- An object of a stable infinity-category is `κ`-compact exactly when its shifts are. -/
theorem isCardinalCompact_iff_of_isShift (hC : IsStableCategory C) (κ : Cardinal.{w}) {n : ℤ}
    {x y : C _⦋0⦌} (h : IsShift C n x y) :
    SSet.IsCardinalCompact.{w} κ x ↔ SSet.IsCardinalCompact.{w} κ y := by
  have := hC.quasicategory
  have key : ∀ (m : ℕ) (a b : C _⦋0⦌), IsIteratedSuspension C m a b →
      (SSet.IsCardinalCompact.{w} κ a ↔ SSet.IsCardinalCompact.{w} κ b) := fun m => by
    induction m with
    | zero => exact fun a b ⟨i⟩ => ⟨isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩,
        isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩⟩
    | succ m ih =>
      rintro a b ⟨_, ⟨F, hF, rfl, rfl⟩, h⟩
      refine Iff.trans ?_ (ih _ b h)
      exact isCardinalCompact_suspension_iff hC κ (z := homOfVertex F)
        (by rwa [diagramVertex_homOfVertex_eq])
  match n with
  | .ofNat m => exact key m x y h
  | .negSucc m => exact (key (m + 1) y x h).symm

/-- **Generation by orthogonality gives generation by closure**, for a small set of `κ`-compact
objects of a cocomplete stable infinity-category with small mapping spaces. -/
theorem Generates.generatesByClosure (hC : IsStableCategory C) (hco : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f)
    {G : Set (C _⦋0⦌)} [Small.{w} G] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hGκ : ∀ x ∈ G, SSet.IsCardinalCompact.{w} κ x) (hG : Generates G) :
    GeneratesByClosure.{w} G := by
  intro P hGP hcol hfib y
  have := hC.quasicategory
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let φ := suspensionShiftIso hC
  have hP : IsStableSubcategory C P := isStableSubcategory_of_colimits hC P
    (fun K hK p c hc hv => hcol K hK p c hv hc)
    fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ h₀ hp hx hy => hfib _ _ _ _ _ _ _ _ _ τ₁ τ₂ h₀ hp hx hy
  have hiso : ∀ a b : C _⦋0⦌, Nonempty (hoObj a ≅ hoObj b) → P a → P b :=
    fun _ _ ⟨i⟩ ha => FurtherTheory.prop_of_iso_of_colimits hcol i ha
  -- a small set of shifts of the members of `G`
  let r : G × ℤ → C _⦋0⦌ := fun x => ((hoObj x.1.1 : hoFunctor.obj C)⟦x.2⟧).as.as
  have hr : ∀ x, IsShift C x.2 x.1.1 (r x) := fun x => (isShift_iff φ hC _ _ _).2 ⟨Iso.refl _⟩
  have : Small.{w} (Set.range r) := small_of_surjective (Set.rangeFactorization_surjective (f := r))
  have hdet : DetectsInvertible (Set.range r) := detectsInvertible_of_orthogonal hC _ fun Z hZ =>
    hG.isZeroVertex hC fun x hx n y hy => by
      obtain ⟨i⟩ := (isShift_iff φ hC n x y).1 hy
      exact (i.homCongr (Iso.refl (hoObj Z))).symm.subsingleton_congr.2 (hZ _ ⟨(⟨x, hx⟩, n), rfl⟩)
  have hfill : HasSmallFillers.{w} C := hasSmallFillers_of_locallySmall hloc
  have hcolims : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K C :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hco hK
  obtain ⟨S, hSsmall, hS, hSP, hclosed⟩ := exists_small_colimitClosed hκ hfill hcolims
    {g | SSet.IsCardinalCompact.{w} κ g ∧ P g}
    (fun N hN h x hh hk => ⟨hh.isCardinalCompact hκ hN fun v => (hk v).1,
      FurtherTheory.prop_of_isColimitCocone hcol (fun d => small_obj_of_hasCardinalLT hN d) hh
        fun v => (hk v).2⟩) (Set.range r) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨(isCardinalCompact_iff_of_isShift hC κ (hr x)).1 (hGκ _ x.1.2),
        (FurtherTheory.mem_iff_of_isShift hC hP hiso (hr x)).1 (hGP _ x.1.2)⟩)
  obtain ⟨K, hK, h, -, hh, hk⟩ := exists_isColimitCocone_of_detecting hκ hfill hcolims S
    (fun s hs => (hSP hs).1) hclosed (fun a b e he => hdet e fun s hs => he s (hS hs)) y
  exact FurtherTheory.prop_of_isColimitCocone hcol hK hh fun v => (hSP (hk v)).2

/-- **The two notions of generation agree** for a small set of objects of a presentable stable
infinity-category. -/
theorem generates_iff_generatesByClosure [C.Quasicategory] (hC : IsStableCategory C)
    (hpr : InfinityCat.IsPresentable.{w} C) (G : Set (C _⦋0⦌)) [Small.{w} G] :
    Generates G ↔ GeneratesByClosure.{w} G := by
  refine ⟨fun hG => ?_, GeneratesByClosure.generates hC⟩
  obtain ⟨κ, hκ, -, hGκ⟩ := exists_cardinal_isCardinalCompact (C := C)
    ⟨inferInstance, hpr.1, hpr.2.1, by
      obtain ⟨κ, S, hκ, hS, hSκ, hgen⟩ := hpr.2.2
      exact ⟨κ, S, hκ, hS, hSκ, fun x =>
        let ⟨K, hK, p, c, _, h⟩ := hgen x
        ⟨K, hK, p, c, h⟩⟩⟩ (Subtype.val : G → C _⦋0⦌) 0
  exact hG.generatesByClosure hC hpr.1 hpr.2.1 hκ fun x hx => hGκ ⟨x, hx⟩

/-- **Compact generators by orthogonality.** An object of a cocomplete stable infinity-category with
small mapping spaces is a compact generator exactly when it is compact and generates: an object
`c` with contractible mapping spaces `Maps(x[-i], c)` for all `i ≥ 0` is zero. -/
theorem isCompactGenerator_iff (hC : IsStableCategory C) (hco : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f) (x : C _⦋0⦌) :
    IsCompactGenerator.{w} x ↔ SSet.IsCardinalCompact.{w} ℵ₀ x ∧ Generates {x} := by
  refine and_congr_right fun hx => ⟨fun h => ?_, fun h P hP => ?_⟩
  · exact GeneratesByClosure.generates hC fun P hP => h P (hP x rfl)
  · exact h.generatesByClosure hC hco hloc Cardinal.isRegular_aleph0 (by rintro _ rfl; exact hx) P
      (by rintro _ rfl; exact hP)

/-- **Sets of compact generators by orthogonality.** A set `G` of objects of a presentable stable
infinity-category is a small set of compact generators exactly when it is small, its members are
compact, and it generates. -/
theorem isCompactlyGeneratedBy_iff [C.Quasicategory] (hC : IsStableCategory C)
    (hpr : InfinityCat.IsPresentable.{w} C) (G : Set (C _⦋0⦌)) :
    IsCompactlyGeneratedBy.{w} C G ↔
      Small.{w} G ∧ (∀ x ∈ G, SSet.IsCardinalCompact.{w} ℵ₀ x) ∧ Generates G := by
  refine ⟨fun ⟨_, _, hG, hGc, h⟩ => ⟨hG, hGc,
    GeneratesByClosure.generates hC fun P hP hcol hfib => ?_⟩,
    fun ⟨hG, hGc, h⟩ => ⟨hC, ⟨inferInstance, hpr⟩, hG, hGc, fun P hP hcol hfib => ?_⟩⟩
  · exact h P hP (fun K hK p c hc hv => hcol K hK p c hv hc)
      fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ hz hp hx hy => hfib _ _ _ _ _ _ _ _ _ τ₁ τ₂ hz hp hx hy
  · exact (generates_iff_generatesByClosure hC hpr G).1 h P hP
      (fun K hK p c hv hc => hcol K hK p c hc hv)
      fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ hz hp hx hy => hfib τ₁ τ₂ hz hp hx hy

end FurtherNotions.Generation
