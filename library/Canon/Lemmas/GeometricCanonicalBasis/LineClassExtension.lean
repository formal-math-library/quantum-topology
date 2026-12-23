import Canon.Lemmas.GeometricCanonicalBasis.CellularCover
import Canon.Lemmas.GeometricCanonicalBasis.LineConstant
import Canon.Lemmas.GeometricCanonicalBasis.LineScheme
import Canon.Lemmas.GeometricCanonicalBasis.PointAdic

/-!
# Classes on the scheme of lines

The classes of lines correspond to the classes of degree two on the scheme of lines. We extend
classes of degree two from the open part where one of several coordinates does not vanish to the
scheme of lines: a chart meets this part in the complement of a coordinate subspace.

## Main definitions

* `IsUniversalLine.lineClass`: the class of lines that belongs to a class on the scheme of lines.

## Main results

* `IsUniversalLine.surjective_pullbackClass`: the classes of degree two extend.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Matrix

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S U X Y Z : Scheme.{u}}

/-- Invariance for lines does not change under isomorphisms. -/
theorem HasLineInvariance.of_iso {L L' : AdicComplex ℓ S} (h : HasLineInvariance L) (e : L ≅ L') :
    HasLineInvariance L' := fun B _ =>
  (NatTrans.isIso_app_iff_of_iso _ ((AdicComplex.pullback ℓ _).mapIso e)).1 (h B)

/-- Purity for shifts. -/
theorem HasPurity.shift {i : Z ⟶ X} {p : X ⟶ S} {L : AdicComplex ℓ S} {n : ℤ}
    (h : HasPurity i p L n) (m : ℤ) : HasPurity i p (L⟦m⟧) n := by
  obtain ⟨G, adj, ⟨e⟩⟩ := h
  let := adj.rightAdjointCommShift ℤ
  exact ⟨G, adj, ⟨G.mapIso (((AdicComplex.pullback ℓ p).commShiftIso m).app L) ≪≫
    (G.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso e ≪≫ shiftComm _ n m ≪≫
      (shiftFunctor _ n).mapIso (((AdicComplex.pullback ℓ (i ≫ p)).commShiftIso m).symm.app L)⟩⟩

open AdicComplex

/-- Classes extend along `f` if morphisms of complexes do. -/
theorem surjective_pullbackClass {f : Y ⟶ X} {m : ℤ} (h : Function.Surjective
    ((pullback ℓ f).map : (constant ℓ X ⟶ (constant ℓ X)⟦m⟧) → _)) :
    Function.Surjective (pullbackClass (ℓ := ℓ) (m := m) f) := by
  intro c
  obtain ⟨d, hd⟩ := h ((pullbackConstantIso ℓ f).hom ≫ c ≫ (pullbackConstantIso ℓ f).inv⟦m⟧' ≫
    ((pullback ℓ f).commShiftIso m).inv.app _)
  refine ⟨d, ?_⟩
  rw [pullbackClass, ShiftedHom.map, hd]
  simp [← Functor.map_comp]

variable {k : Type u} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)

include hℓ

/-- Let `X` be the union of an open subscheme `U` and an affine space, and let `U` meet this affine
space in the complement of a coordinate subspace. Then classes of degree two on `U` extend
to `X`. -/
theorem surjective_pullbackClass_of_chart {J : Type u} [Finite J] {i : U ⟶ X}
    {w : 𝔸(J; Spec (.of k)) ⟶ X} [IsOpenImmersion i] [IsOpenImmersion w] [QuasiCompact i]
    [QuasiCompact w] (hX : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range w) (A : Set J)
    (hA : ∀ x, w x ∈ Set.range i ↔ ∃ a ∈ A, x ∈ Scheme.basicOpen _ (AffineSpace.coord _ a)) :
    Function.Surjective (pullbackClass (ℓ := ℓ) (m := 2) i) := by
  let Q := constant ℓ (Spec (.of k))
  have sq := IsPullback.of_hasPullback i w
  let p := 𝔸(J; Spec (.of k)) ↘ Spec (.of k)
  let e : (pullback ℓ w).obj (constant ℓ X) ≅ (pullback ℓ p).obj Q :=
    pullbackConstantIso ℓ w ≪≫ (pullbackConstantIso ℓ p).symm
  have h := surjective_map_pullback (L := Q⟦(2 : ℤ)⟧) (K := Q) (A := A)
    (j := Limits.pullback.snd i w)
    (fun B _ => (hasLinePurity_constant hℓ (𝟙 _) B).shift 2) (fun x => ?_)
    ((hasLineInvariance_constant hℓ (𝟙 _) _).of_iso ((shiftFunctorAdd _ _ _).app Q)) fun f => ?_
  · exact surjective_pullbackClass (surjective_pullback_map sq hX (surjective_map_of_retract _
      (.ofIso e) (.ofIso (((pullback ℓ w).commShiftIso 2).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso e
        ≪≫ ((pullback ℓ p).commShiftIso 2).symm.app Q)) h))
  · rw [Scheme.Pullback.range_snd]
    exact hA x
  · rw [← cancel_mono ((shiftFunctorAdd _ (2 : ℤ) (1 - 2 * A.ncard)).inv.app Q), zero_comp]
    exact constant_hom_shift_eq_zero ℓ (by lia) _

variable {ι : Type} [Fintype ι] {z : Z ⟶ Spec (.of k)} {F : Matrix ι ι Γ(Z, ⊤)}

/-- Classes of degree two extend if a row is added. -/
theorem IsUniversalLine.surjective_pullbackClass_insert [DecidableEq ι] [IsLocallyNoetherian Z]
    (hF : IsUniversalLine z F) {m : ι} {t : Finset ι} (hm : m ∉ t)
    (h : rowOpens F t ≤ rowOpens F (insert m t)) :
    Function.Surjective (pullbackClass (ℓ := ℓ) (m := 2) (Z.homOfLE h)) := by
  obtain ⟨φ, r, _, -, hφ, hr, hmul⟩ := hF.exists_chart m
  have hφ' : Set.range φ ⊆ Set.range (rowOpens F (insert m t)).ι := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx => mem_rowOpens.2 ⟨m, Finset.mem_insert_self m t, (hφ x).1 hx⟩
  let w := IsOpenImmersion.lift (rowOpens F (insert m t)).ι φ hφ'
  have hw : w ≫ (rowOpens F (insert m t)).ι = φ := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (w ≫ (rowOpens F (insert m t)).ι) := hw ▸ ‹_›
  have : IsOpenImmersion w := .of_comp w (rowOpens F (insert m t)).ι
  have hrange (x : (rowOpens F (insert m t)).toScheme) :
      x ∈ Set.range (Z.homOfLE h) ↔ x.1 ∈ rowOpens F t := by
    rw [← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE]
    rfl
  refine surjective_pullbackClass_of_chart hℓ (w := w) (fun x => ?_)
    {j | ∃ a, ∃ h : a ≠ m, a ∈ t ∧ j = ⟨.inl ⟨a, h⟩⟩} fun x => ?_
  · obtain ⟨a, ha, b, hb⟩ := mem_rowOpens.1 x.2
    obtain rfl | ha := Finset.mem_insert.1 ha
    · obtain ⟨y, hy⟩ := (hφ x.1).2 ⟨b, hb⟩
      exact .inr ⟨y, Subtype.ext (congr($hw y).trans hy)⟩
    · exact .inl ((hrange x).2 (mem_rowOpens.2 ⟨a, ha, b, hb⟩))
  · have h₁ : (w x).1 = φ x := congr($hw x)
    have h₂ (a b : ι) : φ x ∈ Z.basicOpen (F a b) ↔
        x ∈ Scheme.basicOpen _ (r a) ∧ φ x ∈ Z.basicOpen (F m b) := by
      rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, ← Scheme.Hom.mem_preimage,
        Scheme.preimage_basicOpen_top, show φ.appTop (F a b) = _ from hmul a b,
        Scheme.basicOpen_mul]
      rfl
    rw [hrange, h₁, mem_rowOpens]
    constructor
    · rintro ⟨a, ha, b, hb⟩
      have ham : a ≠ m := fun h => hm (h ▸ ha)
      exact ⟨_, ⟨a, ham, ha, rfl⟩, hr a ham ▸ ((h₂ a b).1 hb).1⟩
    · rintro ⟨_, ⟨a, ham, ha, rfl⟩, hx⟩
      obtain ⟨b, hb⟩ := (hφ (φ x)).1 ⟨x, rfl⟩
      exact ⟨a, ha, b, (h₂ a b).2 ⟨hr a ham ▸ hx, hb⟩⟩

/-- Every class of degree two on the part of the scheme of lines where one of some rows does not
vanish extends to the whole scheme. -/
theorem IsUniversalLine.surjective_pullbackClass [IsLocallyNoetherian Z] (hF : IsUniversalLine z F)
    (t : Finset ι) : Function.Surjective (pullbackClass (ℓ := ℓ) (m := 2) (rowOpens F t).ι) := by
  classical
  induction t using WellFoundedGT.induction with
  | ind t ih =>
    by_cases ht : ∀ m, m ∈ t
    swap
    · obtain ⟨m, hm⟩ := not_forall.1 ht
      have h : rowOpens F t ≤ rowOpens F (insert m t) := fun x hx => by
        obtain ⟨a, ha, hx⟩ := mem_rowOpens.1 hx
        exact mem_rowOpens.2 ⟨a, Finset.mem_insert_of_mem ha, hx⟩
      have := (hF.surjective_pullbackClass_insert hℓ hm h).comp (ih _ (Finset.ssubset_insert hm))
      simpa only [Function.comp_def, pullbackClass_comp, Scheme.homOfLE_ι] using this
    · have : IsIso (rowOpens F t).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ <| by
        refine (Scheme.Opens.opensRange_ι _).trans (top_unique fun x _ => ?_)
        obtain ⟨a, ha⟩ := exists_mem_basicOpen_of_sum_mul_eq_one (x := 1) (y := fun a => F a a)
          ((Finset.sum_congr rfl fun a _ => one_mul _).trans hF.isLine.trace_eq) x
        exact mem_rowOpens.2 ⟨a, ht a, a, ha⟩
      have := (pullbackPushforwardAdjunction ℓ
        (rowOpens F t).ι).isEquivalence_left_of_isEquivalence_right
      exact GeometricCanonicalBasis.surjective_pullbackClass (pullback ℓ _).map_surjective

omit [IsAlgClosed k] hℓ in
open Classical in
/-- The class of lines that belongs to a class of degree two on the scheme of lines. -/
noncomputable def IsUniversalLine.lineClass (hF : IsUniversalLine z F)
    (c : ShiftedHom (constant ℓ Z) (constant ℓ Z) (2 : ℤ)) : LineClass ℓ k ι where
  cls t f := if hf : IsLine f then pullbackClass (hF.existsUnique t hf).choose c else 0
  pullbackClass_cls g t f hf := by
    have h := (hF.existsUnique t hf).choose_spec.1
    have h' := (hF.existsUnique (g ≫ t) (hf.map g.appTop.hom)).choose_spec.2 _
      ⟨by rw [Category.assoc, h.1], by rw [← congrArg (Matrix.map · g.appTop.hom) h.2]; rfl⟩
    rw [dif_pos hf, dif_pos (hf.map g.appTop.hom), pullbackClass_comp, h']

omit [IsAlgClosed k] hℓ in
/-- The class of the inverse image of the universal line is the inverse image of the class. -/
theorem IsUniversalLine.lineClass_cls (hF : IsUniversalLine z F)
    (c : ShiftedHom (constant ℓ Z) (constant ℓ Z) (2 : ℤ)) {T : Scheme.{u}} (x : T ⟶ Z) :
    (hF.lineClass c).cls (x ≫ z) (F.map x.appTop.hom) = pullbackClass x c := by
  have h := hF.isLine.map x.appTop.hom
  exact (dif_pos h).trans (congrArg (pullbackClass · c)
    ((hF.existsUnique _ h).choose_spec.2 x ⟨rfl, rfl⟩).symm)

end ComparisonTheorems.GeometricCanonicalBasis
