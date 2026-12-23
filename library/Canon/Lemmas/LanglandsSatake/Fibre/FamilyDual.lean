import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityShift
import Canon.Lemmas.LanglandsSatake.Exact.CostalkLocal
import Canon.Lemmas.LanglandsSatake.Exact.DualityDegree
import Canon.Lemmas.LanglandsSatake.Fibre.CostalkMinimal
import Canon.Lemmas.LanglandsSatake.Fibre.DegreeBounds

/-!
# The dual of a family on a fibre

Let `M` be, over an open `W` of `T`, the direct image along a closed immersion of `q^! K` with `q`
smooth of relative dimension `d` and `K` in degrees `≤ n`.  If the fibre `Z` of a family meets this
chart in a variety smooth of relative dimension `e` over the base of `q`, then over `W` the
extraordinary inverse image of the dual of `M` to `Z` is in degrees `≥ 2d - e - n`.  For a family
of modules over a line, where `n = d` and `e = d - 1`, this is the bound `1`, so that the family
has no quotient supported on the fibre.

## Main results

* `LanglandsSatake.isGE_duality_of_isLE`: duality turns upper bounds into lower bounds.
* `LanglandsSatake.nonempty_holDual_holPull_smooth_iso`: `D q^! ≅ q^! D [-2d]`.
* `LanglandsSatake.isGE_pull_holDual_of_localForm`, `LanglandsSatake.isGE_pull_of_localForm`: the
  bounds on the fibre.
* `LanglandsSatake.minimal_of_fibre_bounds`: no submodule and no quotient supported on the fibre.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry Opposite
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]

/-- **Duality turns upper bounds into lower bounds.** The dual of a bounded complex with holonomic
cohomology in degrees `≤ b` is in degrees `≥ -b`. -/
theorem isGE_duality_of_isLE (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hA : holonomicComplexes X A) (b : ℤ) [hb : A.IsLE b] :
    ((duality X).obj (op A)).IsGE (-b) := by
  let P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
    fun K => ((duality X).obj (op K)).IsGE (-b)
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e (h : TStructure.t.IsGE _ _) => TStructure.t.isGE_of_iso
      ((duality X).mapIso e.symm.op) _⟩
  obtain ⟨⟨⟨a, ha⟩, -⟩, hH⟩ := hA
  refine prop_of_homology_mem_interval P (fun K hK => TStructure.t.isGE_of_isZero
      ((duality X).map_isZero hK.op) _) (fun T hT h₁ h₃ => ?_) IsHolonomicDModule
    (a := a) (b := b) (fun n _ hn M hM => ?_) A (hXb := hb) fun i _ _ => hH i
  · obtain ⟨_, hh⟩ := exists_distinguished_duality_map X hT
    exact TStructure.t.isGE₂ _ hh _ h₃ h₁
  · let M₀ := (DerivedCategory.singleFunctor
      (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj M
    have h₀ : ((duality X).obj (op M₀)).IsGE 0 :=
      (DerivedCategory.isGE_iff _ 0).2 fun i hi => isZero_homology_duality_single hM hi.ne
    obtain ⟨e⟩ := nonempty_iso_obj_shift (duality X) (exists_distinguished_duality_map X) M₀ (-n)
    let c := ((DerivedCategory.singleFunctors
      (SheafOfModules.{u} (differentialOperatorSheaf X))).shiftIso (-n) n 0 (by omega)).app M
    have := TStructure.t.isGE_shift ((duality X).obj (op M₀)) 0 (- -n) (-n) (by omega)
    have := TStructure.t.isGE_of_iso (e.symm ≪≫ (duality X).mapIso c.op.symm) (-n)
    exact TStructure.t.isGE_of_ge _ (-b) (-n) (by omega)

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

/-- **Duality and smooth inverse image.** Along a map smooth of relative dimension `d` the dual of
`q^! K` is `q^!` of the dual of `K`, shifted by `-2d`. -/
theorem nonempty_holDual_holPull_smooth_iso [IsAlgClosed k] {X Y : SmoothVariety k} (q : X ⟶ Y)
    (d : ℕ) [SmoothOfRelativeDimension d q.hom.left] (K : Hol.{w} Y) :
    Nonempty ((P.holDual X).obj (op ((P.holPull q).obj K)) ≅
      ((P.holPull q).obj ((P.holDual Y).obj (op K)))⟦-(2 * (d : ℤ))⟧) := by
  have := X.property.1
  have := X.property.2.1
  have := X.property.2.2
  have := Y.property.1
  have := Y.property.2.1
  have := Y.property.2.2
  obtain ⟨c⟩ := nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension q.hom d
  let s := shriekPullbackSmoothIso q.hom d
  exact ⟨(holonomicComplexes X.obj).fullyFaithfulι.preimageIso
    ((duality X.obj).mapIso (s.app K.obj).symm.op ≪≫
      (dualityShiftIso X.obj (d : ℤ)).app (op _) ≪≫
      (shiftFunctor _ (-(d : ℤ))).mapIso (c.app (op K)).symm ≪≫
      (shiftFunctorAdd' _ (d : ℤ) (-(2 * (d : ℤ))) (-(d : ℤ)) (by ring)).app _ ≪≫
      (shiftFunctor _ (-(2 * (d : ℤ)))).mapIso (s.app _).symm ≪≫
      (((holonomicComplexes X.obj).ι.commShiftIso (-(2 * (d : ℤ)))).app
        ((P.holPull q).obj ((P.holDual Y).obj (op K)))).symm)⟩

variable [IsAlgClosed k]

/-- The dual of a smooth inverse image, pulled back to a variety smooth over the base. -/
theorem isGE_holPull_holDual_of_smooth {Z X Y : SmoothVariety k} (g : Z ⟶ X) (q : X ⟶ Y)
    (d e : ℕ) [SmoothOfRelativeDimension d q.hom.left]
    [SmoothOfRelativeDimension e (g ≫ q).hom.left] (K : Hol.{w} Y) (n : ℤ) [hK : K.obj.IsLE n] :
    ((P.holPull g).obj ((P.holDual X).obj (op ((P.holPull q).obj K)))).obj.IsGE
      (-n + -(e : ℤ) + 2 * d) := by
  have := Y.property.1
  obtain ⟨i⟩ := nonempty_holDual_holPull_smooth_iso (P := P) q d K
  obtain ⟨a⟩ := P.nonempty_holPullComp g q
  have h := isGE_holPull_of_smooth P (g ≫ q) e ((P.holDual Y).obj (op K)) (-n)
    (isGE_duality_of_isLE Y.obj K.obj K.property n)
  let j := (P.holPull g).mapIso i ≪≫ ((P.holPull g).commShiftIso (-(2 * (d : ℤ)))).app _ ≪≫
    (shiftFunctor _ (-(2 * (d : ℤ)))).mapIso (a.app ((P.holDual Y).obj (op K)))
  have hs := TStructure.t.isGE_shift ((P.holPull (g ≫ q)).obj ((P.holDual Y).obj (op K))).obj
    (-n + -(e : ℤ)) (-(2 * (d : ℤ))) (-n + -(e : ℤ) + 2 * d) (by ring)
  exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    ((holonomicComplexes Z.obj).ι.mapIso j ≪≫
      ((holonomicComplexes Z.obj).ι.commShiftIso _).app _).symm _ hs

variable (I : HolonomicInputs P)

include I in
/-- **The dual of a family on a fibre.** Where `M` is `ι_* q^! K`, the inverse image of its dual to
the fibre is in degrees `≥ 2d - e - n`. -/
theorem isGE_pull_holDual_of_localForm {T T₁ V Z Z₁ : SmoothVariety k} (W : T.obj.left.Opens)
    (ι : T₁ ⟶ restrictOpen T W) [IsClosedImmersion (toSchemeHom ι)] (q : T₁ ⟶ V) (i : Z ⟶ T)
    (g : Z₁ ⟶ T₁) (ι₀ : Z₁ ⟶ restrictOpen Z (toSchemeHom i ⁻¹ᵁ W))
    [IsClosedImmersion (toSchemeHom ι₀)]
    (hsq : IsPullback (toSchemeHom g) (toSchemeHom ι₀) (toSchemeHom ι)
      (toSchemeHom (restrictHom i W _ le_rfl)))
    (d e : ℕ) [SmoothOfRelativeDimension d q.hom.left]
    [SmoothOfRelativeDimension e (g ≫ q).hom.left] {M : Hol.{w} T} (K : Hol.{w} V) (n : ℤ)
    [K.obj.IsLE n]
    (a : (P.holPull (openInclusion T W)).obj M ≅ (P.holPush ι).obj ((P.holPull q).obj K))
    (m : ℤ) (hm : m ≤ -n + -(e : ℤ) + 2 * d) :
    ((P.holPull (openInclusion Z (toSchemeHom i ⁻¹ᵁ W))).obj
      ((P.holPull i).obj ((P.holDual T).obj (op M)))).obj.IsGE m := by
  let O := I.operations
  let r := restrictHom i W (toSchemeHom i ⁻¹ᵁ W) le_rfl
  obtain ⟨c₁⟩ := P.nonempty_holPullComp (openInclusion Z (toSchemeHom i ⁻¹ᵁ W)) i
  obtain ⟨c₂⟩ := P.nonempty_holPullComp r (openInclusion T W)
  obtain ⟨b⟩ := O.baseChange g ι₀ ι r hsq
  obtain ⟨δ⟩ := nonempty_holDual_holPull_openInclusion_iso I T W M
  obtain ⟨γ⟩ := I.closedDual ι ‹_›
  have h := isGE_holPush_of_closedImmersion P ι₀ _ _
    (isGE_holPull_holDual_of_smooth (P := P) g q d e K n)
  let j := c₁.app ((P.holDual T).obj (op M)) ≪≫
    (eqToIso (congrArg P.holPull (restrictHom_comp i W _ le_rfl).symm)).app _ ≪≫
    (c₂.app _).symm ≪≫
    (P.holPull r).mapIso (δ.symm ≪≫ (P.holDual _).mapIso a.symm.op ≪≫
      (γ.app (op ((P.holPull q).obj K))).symm) ≪≫ b.app _
  have h' := @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    ((holonomicComplexes _).ι.mapIso j).symm _ h
  exact @Triangulated.TStructure.isGE_of_ge _ _ _ _ _ _ _ TStructure.t _ m _ (by omega) h'

include I in
/-- **A family on a fibre.** Where `M` is `ι_* q^! K` with `K` in degrees `≥ n`, its inverse image
to the fibre is in degrees `≥ n - e`. -/
theorem isGE_pull_of_localForm {T T₁ V Z Z₁ : SmoothVariety k} (W : T.obj.left.Opens)
    (ι : T₁ ⟶ restrictOpen T W) (q : T₁ ⟶ V) (i : Z ⟶ T)
    (g : Z₁ ⟶ T₁) (ι₀ : Z₁ ⟶ restrictOpen Z (toSchemeHom i ⁻¹ᵁ W))
    [IsClosedImmersion (toSchemeHom ι₀)]
    (hsq : IsPullback (toSchemeHom g) (toSchemeHom ι₀) (toSchemeHom ι)
      (toSchemeHom (restrictHom i W _ le_rfl)))
    (e : ℕ) [SmoothOfRelativeDimension e (g ≫ q).hom.left] {M : Hol.{w} T} (K : Hol.{w} V)
    (n : ℤ) [hK : K.obj.IsGE n]
    (a : (P.holPull (openInclusion T W)).obj M ≅ (P.holPush ι).obj ((P.holPull q).obj K))
    (m : ℤ) (hm : m ≤ n - e) :
    ((P.holPull (openInclusion Z (toSchemeHom i ⁻¹ᵁ W))).obj
      ((P.holPull i).obj M)).obj.IsGE m := by
  let r := restrictHom i W (toSchemeHom i ⁻¹ᵁ W) le_rfl
  obtain ⟨c₁⟩ := P.nonempty_holPullComp (openInclusion Z (toSchemeHom i ⁻¹ᵁ W)) i
  obtain ⟨c₂⟩ := P.nonempty_holPullComp r (openInclusion T W)
  obtain ⟨c₃⟩ := P.nonempty_holPullComp g q
  obtain ⟨b⟩ := I.operations.baseChange g ι₀ ι r hsq
  have h := isGE_holPush_of_closedImmersion P ι₀ _ _
    (isGE_holPull_of_smooth P (g ≫ q) e K n hK)
  let j := c₁.app M ≪≫
    (eqToIso (congrArg P.holPull (restrictHom_comp i W _ le_rfl).symm)).app _ ≪≫
    (c₂.app _).symm ≪≫ (P.holPull r).mapIso a ≪≫ b.app _ ≪≫
    (P.holPush ι₀).mapIso (c₃.app K)
  have h' := @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    ((holonomicComplexes _).ι.mapIso j).symm _ h
  exact @Triangulated.TStructure.isGE_of_ge _ _ _ _ _ _ _ TStructure.t _ m _ (by omega) h'

include I in
/-- **No submodule and no quotient supported on the fibre.** A module which, as its dual, pulls
back to a closed fibre in degrees `≥ 1` on the members of a cover has no non-zero quasi-coherent
submodule and no non-zero quasi-coherent quotient vanishing off the fibre. -/
theorem minimal_of_fibre_bounds {T Z : SmoothVariety k} {U : T.obj.left.Opens} (i : Z ⟶ T)
    [IsClosedImmersion (toSchemeHom i)] (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i))
    {M : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hM : IsHolonomicDModule M)
    (K : Hol.{w} T) (e : K.obj ≅ (singleFunctor _ 0).obj M) {κ : Type*}
    (W : κ → Z.obj.left.Opens) (hW : ∀ z, ∃ a, z ∈ W a)
    (h₁ : ∀ a, ((P.holPull (openInclusion Z (W a))).obj ((P.holPull i).obj K)).obj.IsGE 1)
    (h₂ : ∀ a, ((P.holPull (openInclusion Z (W a))).obj
      ((P.holPull i).obj ((P.holDual T).obj (op K)))).obj.IsGE 1) :
    (∀ (N : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (f : N ⟶ M), Mono f →
      isQuasicoherentDModule T.obj N → IsZero (N.over U) → IsZero N) ∧
    ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q :=
  ⟨fun N f _ => isZero_of_mono_of_eq_zero (P := P) hM K e
      (fun _ hS hSU => eq_zero_of_isGE_pull I i hU (n := 0) zero_lt_one
        (isGE_of_cover P I W hW _ _ h₁) hS hSU) N f,
    fun Q p _ => isZero_of_epi_of_eq_zero_dual (P := P) hM K e
      (fun _ hS hSU => eq_zero_of_isGE_pull I i hU (n := 0) zero_lt_one
        (isGE_of_cover P I W hW _ _ h₂) hS hSU) Q p⟩

end LanglandsSatake

end
