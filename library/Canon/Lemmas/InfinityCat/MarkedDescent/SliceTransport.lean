import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.MarkedDescent.Slices
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ChangeOfBase
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Descent on the total space of a left fibration from the slices of the base

Descent along a map moves back along trivial fibrations.  So for a left fibration `π : K ⟶ L` and
a map `r` into `K` it suffices that, for each vertex `x`, the pullback of `r` to the slice under
`x` is that of a map along which sections descend into the slice of `L` under `π x`.  This applies
to full simplicial subsets, and to families of them indexed by a discrete category.

## Main results

* `InfinityCat.MarkedPair.descends_toBase_of_trivialFibration`
* `InfinityCat.MarkedPair.descends_of_forall_slice_base`
* `InfinityCat.MarkedPair.descends_fullSubcomplex_of_forall_slice_base`
* `InfinityCat.MarkedPair.descends_homOfLE_of_forall_slice_base`
* `InfinityCat.MarkedPair.descends_parts_of_forall_slice_base`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MappingFamily (family toBase toFamily toFamily_comp range_lift_le_family)

namespace InfinityCat

namespace MappingFamily

variable {W B K' : SSet.{u}} (r : W ⟶ B) (f : K' ⟶ B)

/-- The pullback of a family is a pullback. -/
theorem isPullback_toFamily_toBase : IsPullback (toFamily r f) (toBase r f) r f := by
  refine IsPullback.mk' (toFamily_comp r f) (fun _ a b h₁ h₂ => ?_) fun _ a b w => ?_
  · exact (cancel_mono (family r f).ι).1 (CartesianMonoidalCategory.hom_ext _ _
      (by simpa only [Category.assoc] using h₁) (by simpa only [Category.assoc] using h₂))
  · exact ⟨Subcomplex.lift (lift a b) (range_lift_le_family r f w), rfl, rfl⟩

/-- A part of the product with `J`, pulled back, is the part of the pulled back simplices. -/
theorem exists_iso_family_part {J : SSet.{u}} (A : (J ⊗ B).Subcomplex) (f : K' ⟶ B) :
    ∃ e : (A.preimage (J ◁ f) : SSet.{u}) ⟶ family (A.ι ≫ snd J B) f,
      IsIso e ∧ e ≫ toBase (A.ι ≫ snd J B) f = (A.preimage (J ◁ f)).ι ≫ snd J K' := by
  obtain ⟨e, he⟩ : ∃ e : (A.preimage (J ◁ f) : SSet.{u}) ⟶ family (A.ι ≫ snd J B) f,
      e = Subcomplex.lift (lift (A.fromPreimage (J ◁ f)) ((A.preimage (J ◁ f)).ι ≫ snd J K'))
        (range_lift_le_family _ _ rfl) := ⟨_, rfl⟩
  refine ⟨e, ?_, by subst he; rfl⟩
  subst he
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · rintro ⟨⟨i, x⟩, hx⟩ ⟨⟨i', x'⟩, hx'⟩ h
    have h₁ : i = i' := congrArg (fun w => w.1.1.1.1) h
    have h₂ : x = x' := congrArg (fun w => w.1.2) h
    subst h₁ h₂
    rfl
  · rintro ⟨⟨⟨⟨i, b⟩, hb⟩, x⟩, hw⟩
    change b = f.app n x at hw
    subst hw
    exact ⟨⟨(i, x), hb⟩, rfl⟩

/-- A full simplicial subset, pulled back, is the full simplicial subset on the preimage. -/
theorem exists_iso_family_fullSubcomplex (V : Set (B _⦋0⦌)) (f : K' ⟶ B) :
    ∃ e : (fullSubcomplex K' {a | f.app _ a ∈ V} : SSet.{u}) ⟶ family (fullSubcomplex B V).ι f,
      IsIso e ∧ e ≫ toBase (fullSubcomplex B V).ι f =
        (fullSubcomplex K' {a | f.app _ a ∈ V}).ι := by
  have hle : Subcomplex.range ((fullSubcomplex K' {a | f.app _ a ∈ V}).ι ≫ f) ≤
      fullSubcomplex B V := range_le_fullSubcomplex _ fun y => by
    exact (vertex_mem_fullSubcomplex_iff y.1).1 y.2
  obtain ⟨e, he⟩ : ∃ e : (fullSubcomplex K' {a | f.app _ a ∈ V} : SSet.{u}) ⟶
      family (fullSubcomplex B V).ι f,
      e = Subcomplex.lift (lift (Subcomplex.lift _ hle) (fullSubcomplex K' _).ι)
        (range_lift_le_family _ _ rfl) := ⟨_, rfl⟩
  refine ⟨e, ?_, by subst he; rfl⟩
  subst he
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (congrArg (fun w => w.1.2) h)
  · rintro ⟨⟨⟨b, hb⟩, x⟩, hw⟩
    change b = f.app n x at hw
    subst hw
    refine ⟨⟨x, fun e => ?_⟩, rfl⟩
    change f.app _ (K'.map e.op x) ∈ V
    rw [NatTrans.naturality_apply]
    exact hb e

end MappingFamily

/-- Full simplicial subsets of a full simplicial subset are full. -/
theorem exists_iso_fullSubcomplex_fullSubcomplex {K : SSet.{u}} {U V : Set (K _⦋0⦌)}
    (h : fullSubcomplex K V ≤ fullSubcomplex K U) :
    ∃ e : (fullSubcomplex (fullSubcomplex K U : SSet.{u}) {a | a.1 ∈ V} : SSet.{u}) ⟶
        fullSubcomplex K V,
      IsIso e ∧ e ≫ Subcomplex.homOfLE h =
        (fullSubcomplex (fullSubcomplex K U : SSet.{u}) {a | a.1 ∈ V}).ι := by
  obtain ⟨e, he⟩ : ∃ e : (fullSubcomplex (fullSubcomplex K U : SSet.{u}) {a | a.1 ∈ V} :
      SSet.{u}) ⟶ fullSubcomplex K V,
      e = Subcomplex.lift ((fullSubcomplex _ _).ι ≫ (fullSubcomplex K U).ι)
        (range_le_fullSubcomplex _ fun y => (vertex_mem_fullSubcomplex_iff y.1).1 y.2) :=
    ⟨_, rfl⟩
  refine ⟨e, ?_, by subst he; rfl⟩
  subst he
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  · intro x
    exact ⟨⟨⟨x.1, h _ x.2⟩, fun e => x.2 e⟩, rfl⟩

namespace MarkedPair

variable {X S B K L : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- Descent moves back along a trivial fibration to the pullback. -/
theorem descends_toBase_of_trivialFibration (hq : InnerFibration q) {C : SSet.{u}} {p : B ⟶ K}
    (hp : trivialFibrations p) (r : C ⟶ K) (v : K ⟶ S) (h : Descends q v r) :
    Descends q (p ≫ v) (toBase r p) := by
  have hj : trivialFibrations (toFamily r p) :=
    trivialFibrations_of_isPullback (MappingFamily.isPullback_toFamily_toBase r p).flip hp
  refine Descends.of_comp_left (descends_of_trivialFibration hq hp) ?_
  rw [← toFamily_comp]
  exact h.comp (descends_of_trivialFibration hq hj)

variable [Quasicategory L] {π : K ⟶ L}

/-- **Descent into the total space of a left fibration from the slices of the base**: it is
enough that over each vertex `x` the map pulls back to the slice as a map along which sections
descend into the slice of the base does. -/
theorem descends_of_forall_slice_base (hq : IsCoCartesianFibration q) (hπ : leftFibrations π)
    (w : L ⟶ S) {C : SSet.{u}} (r : C ⟶ K)
    (h : ∀ x : K _⦋0⦌, ∀ {x' : L _⦋0⦌} (hx : SSet.const x ≫ π = SSet.const x'),
      ∃ (C' : SSet.{u}) (r' : C' ⟶ altSlice (SSet.const x' : Δ[0] ⟶ L))
        (φ : (family r (altSlice.forget (SSet.const x : Δ[0] ⟶ K)) : SSet.{u}) ⟶
          family r' (altSlice.postcomp π hx)),
        IsIso φ ∧ φ ≫ toBase r' (altSlice.postcomp π hx) =
          toBase r (altSlice.forget (SSet.const x : Δ[0] ⟶ K)) ∧
        Descends q (altSlice.forget (SSet.const x' : Δ[0] ⟶ L) ≫ w) r') :
    Descends q (π ≫ w) r := by
  have := hπ.innerFibration
  have : Quasicategory K := quasicategory_of_innerFibration π
  refine descends_of_forall_slice hq r fun x => ?_
  have hx : (SSet.const x : Δ[0] ⟶ K) ≫ π = SSet.const (π.app _ x) := SSet.const_comp x π
  obtain ⟨C', r', φ, hφ, hcomp, hd⟩ := h x hx
  have hd' := descends_toBase_of_trivialFibration hq.1
    (altSlice.trivialFibrations_postcomp_vertex hπ x hx) r' _ hd
  rw [← Category.assoc, altSlice.postcomp_forget, Category.assoc] at hd'
  rw [← hcomp]
  exact hd'.comp (descends_of_isIso hq.1 φ)

/-- Descent to a full simplicial subset from the slices of the base. -/
theorem descends_fullSubcomplex_of_forall_slice_base (hq : IsCoCartesianFibration q)
    (hπ : leftFibrations π) (w : L ⟶ S) (V : Set (K _⦋0⦌))
    (h : ∀ x : K _⦋0⦌, ∀ {x' : L _⦋0⦌} (hx : SSet.const x ≫ π = SSet.const x'),
      ∃ P : Set ((altSlice (SSet.const x' : Δ[0] ⟶ L)) _⦋0⦌),
        (∀ a, (altSlice.forget _).app _ a ∈ V ↔ (altSlice.postcomp π hx).app _ a ∈ P) ∧
        Descends q (altSlice.forget (SSet.const x' : Δ[0] ⟶ L) ≫ w)
          (fullSubcomplex _ P).ι) :
    Descends q (π ≫ w) (fullSubcomplex K V).ι := by
  refine descends_of_forall_slice_base hq hπ w _ fun x x' hx => ?_
  obtain ⟨P, hP, hd⟩ := h x hx
  have hiso := MappingFamily.exists_iso_family_fullSubcomplex V
    (altSlice.forget (SSet.const x : Δ[0] ⟶ K))
  obtain ⟨e', he', hec'⟩ :=
    MappingFamily.exists_iso_family_fullSubcomplex P (altSlice.postcomp π hx)
  rw [show {a | (altSlice.forget (SSet.const x : Δ[0] ⟶ K)).app _ a ∈ V} =
    {a | (altSlice.postcomp π hx).app _ a ∈ P} from Set.ext hP] at hiso
  obtain ⟨e, he, hec⟩ := hiso
  exact ⟨_, _, inv e ≫ e', inferInstance, by rw [Category.assoc, hec', IsIso.inv_comp_eq, hec], hd⟩

/-- Descent between two full simplicial subsets, the larger one closed under edges, from the
slices of the base. -/
theorem descends_homOfLE_of_forall_slice_base (hq : IsCoCartesianFibration q)
    (hπ : leftFibrations π) (w : L ⟶ S) {U V : Set (K _⦋0⦌)}
    (hU : ∀ {a b : K _⦋0⦌}, Edge a b → a ∈ U → b ∈ U)
    (hVU : fullSubcomplex K V ≤ fullSubcomplex K U)
    (h : ∀ x ∈ U, ∀ {x' : L _⦋0⦌} (hx : SSet.const x ≫ π = SSet.const x'),
      ∃ P : Set ((altSlice (SSet.const x' : Δ[0] ⟶ L)) _⦋0⦌),
        (∀ a, (altSlice.forget _).app _ a ∈ V ↔ (altSlice.postcomp π hx).app _ a ∈ P) ∧
        Descends q (altSlice.forget (SSet.const x' : Δ[0] ⟶ L) ≫ w)
          (fullSubcomplex _ P).ι) :
    Descends q ((fullSubcomplex K U).ι ≫ π ≫ w) (Subcomplex.homOfLE hVU) := by
  have := hπ.innerFibration
  have : Quasicategory K := quasicategory_of_innerFibration π
  have hι : leftFibrations (fullSubcomplex K U).ι :=
    LeftLocalization.leftFibrations_fullSubcomplex_ι U hU
  have hι' : leftFibrations ((fullSubcomplex K U).ι ≫ π) :=
    MorphismProperty.comp_mem (leftHornInclusions.rlp) _ _ hι hπ
  obtain ⟨e, he, hec⟩ := exists_iso_fullSubcomplex_fullSubcomplex hVU
  have hd : Descends q (((fullSubcomplex K U).ι ≫ π) ≫ w)
      (fullSubcomplex (fullSubcomplex K U : SSet.{u}) {a | a.1 ∈ V}).ι := by
    refine descends_fullSubcomplex_of_forall_slice_base hq hι' w _ fun z z' hz => ?_
    have hzι : (SSet.const z : Δ[0] ⟶ _) ≫ (fullSubcomplex K U).ι = SSet.const z.1 :=
      SSet.const_comp z _
    have hx : (SSet.const z.1 : Δ[0] ⟶ K) ≫ π = SSet.const z' := by
      rw [← hzι, Category.assoc, hz]
    obtain ⟨P, hP, hd⟩ := h z.1 ((vertex_mem_fullSubcomplex_iff z.1).1 z.2) hx
    refine ⟨P, fun a => ?_, hd⟩
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (altSlice.postcomp_forget (fullSubcomplex K U).ι hzι) (op ⦋0⦌)) a
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (altSlice.postcomp_postcomp (fullSubcomplex K U).ι π hzι hx) (op ⦋0⦌)) a
    exact (iff_of_eq (congrArg (· ∈ V) h₁.symm)).trans
      ((hP _).trans (iff_of_eq (congrArg (· ∈ P) h₂)))
  rw [← hec, Category.assoc] at hd
  exact Descends.of_comp_right (descends_of_isIso hq.1 e) hd

/-- Descent along a family of parts indexed by `J`, from the slices of the base. -/
theorem descends_parts_of_forall_slice_base (hq : IsCoCartesianFibration q)
    (hπ : leftFibrations π) (w : L ⟶ S) {J : SSet.{u}} (D : Set ((J ⊗ K) _⦋0⦌))
    (h : ∀ x : K _⦋0⦌, ∀ {x' : L _⦋0⦌} (hx : SSet.const x ≫ π = SSet.const x'),
      ∃ P : Set ((J ⊗ altSlice (SSet.const x' : Δ[0] ⟶ L) : SSet.{u}) _⦋0⦌),
        (∀ a, (J ◁ altSlice.forget (SSet.const x : Δ[0] ⟶ K)).app _ a ∈ D ↔
          (J ◁ altSlice.postcomp π hx).app _ a ∈ P) ∧
        Descends q (altSlice.forget (SSet.const x' : Δ[0] ⟶ L) ≫ w)
          ((fullSubcomplex _ P).ι ≫ snd _ _)) :
    Descends q (π ≫ w) ((fullSubcomplex (J ⊗ K) D).ι ≫ snd _ _) := by
  refine descends_of_forall_slice_base hq hπ w _ fun x x' hx => ?_
  obtain ⟨P, hP, hd⟩ := h x hx
  have hiso := MappingFamily.exists_iso_family_part (fullSubcomplex (J ⊗ K) D)
    (altSlice.forget (SSet.const x : Δ[0] ⟶ K))
  obtain ⟨e', he', hec'⟩ :=
    MappingFamily.exists_iso_family_part (fullSubcomplex _ P) (altSlice.postcomp π hx)
  have hpre : (fullSubcomplex (J ⊗ K) D).preimage
        (J ◁ altSlice.forget (SSet.const x : Δ[0] ⟶ K)) =
      (fullSubcomplex _ P).preimage (J ◁ altSlice.postcomp π hx) := by
    ext n a
    refine forall_congr' fun e => ?_
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact hP _
  rw [hpre] at hiso
  obtain ⟨e, he, hec⟩ := hiso
  exact ⟨_, _, inv e ≫ e', inferInstance, by rw [Category.assoc, hec', IsIso.inv_comp_eq, hec], hd⟩

end MarkedPair

end InfinityCat
