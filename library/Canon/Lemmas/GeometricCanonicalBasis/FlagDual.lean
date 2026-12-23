import Canon.Lemmas.GeometricCanonicalBasis.FlagProper
import Canon.Lemmas.GeometricCanonicalBasis.FlagReverse
import Canon.Lemmas.GeometricCanonicalBasis.LinearForm
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Stable flags for two orientations of a graph

When the arrows of a set `A` are turned round, a representation with a stable flag for the new
orientation is the same as a representation of the graph without these arrows with a stable flag
together with matrices for the arrows in `A`, restricted by linear equations: the transposed
matrices map the flag into itself.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {m : ℕ}
  {ν : Fin m → I → ℕ} {S T : Scheme.{u}} {A : Set Ω}

variable (out inn d A) in
/-- The entries of the matrices of the arrows in `A`. -/
abbrev ArrowEntry : Type u := Σ a : A, Fin (d (inn a)) × Fin (d (out a))

variable [∀ a, Decidable (a ∈ A)]
  (y : S ⟶ repSpace (out ∘ (Subtype.val : {a // a ∉ A} → Ω)) (inn ∘ Subtype.val) k d)

/-- Matrices for the arrows in `A` extend a representation of the graph without these arrows to the
whole graph. -/
noncomputable def repExtend : 𝔸(ArrowEntry out inn d A; S) ⟶ repSpace out inn k d :=
  AffineSpace.homOfVector
    ((𝔸(ArrowEntry out inn d A; S) ↘ S) ≫ y ≫ (repSpace _ _ k d ↘ Spec (.of k))) fun b =>
    if h : b.1 ∈ A then AffineSpace.coord _ ⟨⟨b.1, h⟩, b.2⟩ else
      ((𝔸(ArrowEntry out inn d A; S) ↘ S) ≫ y).appTop (AffineSpace.coord _ ⟨⟨b.1, h⟩, b.2⟩)

/-- In the extended representation the matrices of the arrows in `A` have the given entries. -/
theorem repExtend_appTop_coord (b : ArrowEntry out inn d A) :
    (repExtend y).appTop (AffineSpace.coord _ ⟨b.1, b.2⟩) = AffineSpace.coord _ b :=
  (AffineSpace.homOfVector_appTop_coord _ _ _).trans (dif_pos b.1.2)

/-- A representation of the whole graph is a representation of the graph without the arrows in `A`
together with matrices for the arrows in `A`. -/
theorem isPullback_repExtend : IsPullback (repExtend y) (𝔸(ArrowEntry out inn d A; S) ↘ S)
    (repForget out inn k d Subtype.val) y := by
  have h : repExtend y ≫ repForget out inn k d Subtype.val =
      (𝔸(ArrowEntry out inn d A; S) ↘ S) ≫ y := by
    refine AffineSpace.hom_ext ?_ fun b => ?_
    · rw [Category.assoc, repForget_over, repExtend, AffineSpace.homOfVector_over, Category.assoc]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, repForget,
        AffineSpace.reindex_appTop_coord]
      exact (AffineSpace.homOfVector_appTop_coord _ _ _).trans (dif_neg b.1.2)
  refine ⟨⟨h⟩, ⟨PullbackCone.IsLimit.mk h (fun s => AffineSpace.homOfVector s.snd fun b =>
    s.fst.appTop (AffineSpace.coord _ ⟨b.1, b.2⟩)) (fun s => ?_)
      (fun s => AffineSpace.homOfVector_over _ _) fun s t ht ht' => ?_⟩⟩
  · generalize hLs : AffineSpace.homOfVector s.snd _ = L
    have hL : L ≫ (𝔸(ArrowEntry out inn d A; S) ↘ S) = s.snd := by
      rw [← hLs, AffineSpace.homOfVector_over]
    have e := s.condition
    rw [← hL, Category.assoc, ← h] at e
    refine hom_repSpace_ext ?_ fun a => ?_
    · simpa only [Category.assoc, repForget_over] using
        (e =≫ (repSpace _ _ k d ↘ Spec (.of k))).symm
    · by_cases ha : a ∈ A
      · ext p q
        rw [pointMatrix_comp]
        refine (congrArg L.appTop (repExtend_appTop_coord y ⟨⟨a, ha⟩, p, q⟩)).trans ?_
        rw [← hLs, AffineSpace.homOfVector_appTop_coord]
        rfl
      · have := congrArg (fun x => pointMatrix x ⟨a, ha⟩) e
        simp only [← Category.assoc] at this
        rwa [pointMatrix_comp_repForget, pointMatrix_comp_repForget, eq_comm] at this
  · refine AffineSpace.hom_ext (ht'.trans (AffineSpace.homOfVector_over _ _).symm) fun b => ?_
    rw [AffineSpace.homOfVector_appTop_coord, ← ht, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      repExtend_appTop_coord]

variable [Finite I]

variable (out inn k d ν A) in
/-- The representations of the graph without the arrows in `A` with a stable flag. -/
noncomputable abbrev outerFlagScheme : Scheme.{u} :=
  flagScheme (out ∘ (Subtype.val : {a // a ∉ A} → Ω)) (inn ∘ Subtype.val) k d ν

variable (out inn k d ν A) in
/-- A flag that is stable for the new orientation is stable for the representation of the graph
without the arrows in `A`. -/
theorem exists_reverseForget :
    ∃ g : flagScheme (A.piecewise inn out) (A.piecewise out inn) k d ν ⟶
        outerFlagScheme out inn k d ν A,
      g ≫ flagMap _ _ k d ν = flagMap _ _ k d ν ≫ (repReverse out inn k d A).hom ≫
        repForget out inn k d Subtype.val ∧ flagPoint g = flagPoint (𝟙 _) := by
  refine exists_hom_flagScheme (isStableFlag_iff_mapsTo.2 fun a => ?_)
  rw [← Category.assoc, pointMatrix_comp_repForget]
  have := isStableFlag_flagPoint (𝟙 (flagScheme (A.piecewise inn out) (A.piecewise out inn) k d ν))
  rw [Category.id_comp] at this
  exact (isStableFlag_reverse_iff.1 this).1 a a.2

variable (out inn k d ν A) in
/-- The representation of the graph without the arrows in `A` and the flag. -/
noncomputable def reverseForget :
    flagScheme (A.piecewise inn out) (A.piecewise out inn) k d ν ⟶
      outerFlagScheme out inn k d ν A :=
  (exists_reverseForget out inn k d ν A).choose

/-- The representation that belongs to `reverseForget`. -/
theorem reverseForget_flagMap : reverseForget out inn k d ν A ≫ flagMap _ _ k d ν =
    flagMap _ _ k d ν ≫ (repReverse out inn k d A).hom ≫ repForget out inn k d Subtype.val :=
  (exists_reverseForget out inn k d ν A).choose_spec.1

/-- The flag does not change under `reverseForget`. -/
theorem flagPoint_comp_reverseForget
    (g : T ⟶ flagScheme (A.piecewise inn out) (A.piecewise out inn) k d ν) (i : I) :
    flagPoint (g ≫ reverseForget out inn k d ν A) i = flagPoint g i := by
  rw [flagPoint_comp, reverseForget, (exists_reverseForget out inn k d ν A).choose_spec.2,
    ← flagPoint_comp, Category.comp_id]

variable (out inn k d ν A) in
/-- A representation for the new orientation with a stable flag, regarded as a flag that is stable
for the arrows outside `A` together with matrices for the arrows in `A`. -/
noncomputable def reverseEntries : flagScheme (A.piecewise inn out) (A.piecewise out inn) k d ν ⟶
    𝔸(ArrowEntry out inn d A; outerFlagScheme out inn k d ν A) :=
  (isPullback_repExtend (flagMap _ _ k d ν)).lift
    (flagMap _ _ k d ν ≫ (repReverse out inn k d A).hom) (reverseForget out inn k d ν A)
      (by rw [reverseForget_flagMap, Category.assoc])

/-- The flag outside `A` and the matrices for `A` give back the representation. -/
@[reassoc]
theorem reverseEntries_repExtend : reverseEntries out inn k d ν A ≫ repExtend (flagMap _ _ k d ν) =
    flagMap _ _ k d ν ≫ (repReverse out inn k d A).hom :=
  (isPullback_repExtend _).lift_fst _ _ _

/-- Without the matrices for `A`, the morphism `reverseEntries` is `reverseForget`. -/
@[reassoc]
theorem reverseEntries_over : reverseEntries out inn k d ν A ≫
    (𝔸(ArrowEntry out inn d A; outerFlagScheme out inn k d ν A) ↘ outerFlagScheme out inn k d ν A) =
      reverseForget out inn k d ν A :=
  (isPullback_repExtend _).lift_snd _ _ _

/-- Matrices of the arrows in `A` belong to a representation for the new orientation with a stable
flag if the transposed matrices map the flag into itself. -/
theorem exists_comp_reverseEntries_iff
    {h : T ⟶ 𝔸(ArrowEntry out inn d A; outerFlagScheme out inn k d ν A)}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T}
    (hV : flagPoint (h ≫ (𝔸(ArrowEntry out inn d A; outerFlagScheme out inn k d ν A) ↘
      outerFlagScheme out inn k d ν A)) = V) :
    (∃ z, z ≫ reverseEntries out inn k d ν A = h) ↔ ∀ a : A, (V (inn a)).MapsTo (V (out a))
      (pointMatrix (h ≫ repExtend (flagMap _ _ k d ν)) a).transpose := by
  subst hV
  constructor
  · rintro ⟨z, rfl⟩ a
    rw [Category.assoc, reverseEntries_over, Category.assoc, reverseEntries_repExtend,
      flagPoint_comp_reverseForget, flagPoint_comp_reverseForget, ← Category.assoc]
    exact (isStableFlag_reverse_iff.1 (isStableFlag_flagPoint z)).2 a a.2
  · intro H
    let x : T ⟶ repSpace (A.piecewise inn out) (A.piecewise out inn) k d :=
      (h ≫ repExtend (flagMap _ _ k d ν)) ≫ (repReverse out inn k d A).inv
    have hx : x ≫ (repReverse out inn k d A).hom = h ≫ repExtend (flagMap _ _ k d ν) := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hp := isPullback_repExtend
      (flagMap (out ∘ (Subtype.val : {a // a ∉ A} → Ω)) (inn ∘ Subtype.val) k d ν)
    have hf := h ≫= hp.w
    let V := flagPoint (h ≫ (𝔸(ArrowEntry out inn d A; outerFlagScheme out inn k d ν A) ↘
      outerFlagScheme out inn k d ν A))
    have hs : IsStableFlag x V := by
      refine isStableFlag_reverse_iff.2 ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [hx]
      · have := isStableFlag_iff_mapsTo.1 (isStableFlag_flagPoint _ : IsStableFlag _ V) ⟨a, ha⟩
        rwa [Category.assoc, ← hf, ← Category.assoc, pointMatrix_comp_repForget] at this
      · exact H ⟨a, ha⟩
    obtain ⟨z, hz, hz'⟩ := hs.exists_flagPoint_eq
    refine ⟨z, hp.hom_ext ?_ (hom_flagScheme_ext ?_ fun i => ?_)⟩
    · rw [Category.assoc, reverseEntries_repExtend, ← Category.assoc, hz, hx]
    · rw [Category.assoc, Category.assoc, reverseEntries_over_assoc, reverseForget_flagMap,
        ← Category.assoc, hz, ← Category.assoc, hx, Category.assoc, hf, Category.assoc]
    · rw [Category.assoc, reverseEntries_over, flagPoint_comp_reverseForget, hz']

instance : Mono (reverseEntries out inn k d ν A) where
  right_cancellation x y hxy := by
    have h := hxy =≫ repExtend (flagMap _ _ k d ν)
    rw [Category.assoc, Category.assoc, reverseEntries_repExtend, ← Category.assoc,
      ← Category.assoc, cancel_mono] at h
    refine hom_flagScheme_ext h fun i => ?_
    rw [← flagPoint_comp_reverseForget x, ← reverseEntries_over, ← Category.assoc, hxy,
      Category.assoc, reverseEntries_over, flagPoint_comp_reverseForget]

instance [Finite Ω] : IsClosedImmersion (reverseEntries out inn k d ν A) := by
  have : IsProper (flagMap (A.piecewise inn out) (A.piecewise out inn) k d ν) :=
    isProper_flagMap _ _ k d ν
  have : IsProper (flagMap (out ∘ (Subtype.val : {a // a ∉ A} → Ω)) (inn ∘ Subtype.val) k d ν) :=
    isProper_flagMap _ _ k d ν
  have : IsProper (repExtend (A := A) (flagMap (out ∘ Subtype.val) (inn ∘ Subtype.val) k d ν)) :=
    MorphismProperty.of_isPullback (isPullback_repExtend _).flip this
  rw [IsClosedImmersion.iff_isProper_and_mono]
  have : IsProper (reverseEntries out inn k d ν A ≫ repExtend (flagMap _ _ k d ν)) := by
    rw [reverseEntries_repExtend]
    infer_instance
  exact ⟨.of_comp _ (repExtend (flagMap _ _ k d ν)), inferInstance⟩

end ComparisonTheorems.GeometricCanonicalBasis
