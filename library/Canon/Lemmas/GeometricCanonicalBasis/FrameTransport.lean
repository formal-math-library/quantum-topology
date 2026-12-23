import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Transport of families of objects

Let `J` be a functor with a left inverse `R`. An object with few endomorphisms that is a retract of
an object in the image of `J` lies itself in the image of `J`. So a family of objects with only
scalar morphisms between its members passes from the target of `J` to the source of `J` if enough
direct sums of shifts of the members lie in the image of `J`.

## Main definitions

* `HasScalarMorphisms`: there are no morphisms of negative degree between the members of a family,
  and in degree zero only the scalars.
* `IsFullFrom`: the functor is full on morphisms of degree `n` if there are none of degree `n - 1`.

## Main results

* `HasScalarMorphisms.map`, `HasScalarMorphisms.of_leftInverse`: the transport along a functor and
  along a left inverse.
-/

open CategoryTheory Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

section Retract

variable {D E : Type*} [Category* D] [Category* E] {J : D ⥤ E} {R : E ⥤ D} (e : J ⋙ R ≅ 𝟭 D)

/-- Let `R` be a left inverse of `J`. A retract `X` of an object in the image of `J` has morphisms
to and from `J (R X)` that `R` turns into the canonical isomorphisms. -/
theorem exists_map_eq_of_retract {X : E} {P : D} (h : Retract X (J.obj P)) :
    ∃ (u : X ⟶ J.obj (R.obj X)) (v : J.obj (R.obj X) ⟶ X),
      R.map u = e.inv.app (R.obj X) ∧ R.map v = e.hom.app (R.obj X) := by
  have h₁ : R.map (J.map (e.inv.app P)) = e.inv.app (R.obj (J.obj P)) :=
    (cancel_epi (e.inv.app P)).1 (e.inv.naturality (e.inv.app P)).symm
  have h₂ : R.map (J.map (e.hom.app P)) = e.hom.app (R.obj (J.obj P)) :=
    (cancel_mono (e.hom.app P)).1 (e.hom.naturality (e.hom.app P))
  refine ⟨h.i ≫ J.map (e.inv.app P) ≫ J.map (R.map h.r),
    J.map (R.map h.i) ≫ J.map (e.hom.app P) ≫ h.r, ?_, ?_⟩
  · have := e.inv.naturality (R.map h.r)
    dsimp at this
    rw [R.map_comp, R.map_comp, h₁, ← this, ← R.map_comp_assoc, h.retract, R.map_id,
      Category.id_comp]
  · have := e.hom.naturality (R.map h.i)
    dsimp at this
    rw [R.map_comp, R.map_comp, h₂, reassoc_of% this, ← R.map_comp, h.retract, R.map_id,
      Category.comp_id]

include e in
/-- A left inverse `R` of `J` is full on retracts of objects in the image of `J`. -/
theorem map_surjective_of_retract {X X' : E} {P P' : D} (h : Retract X (J.obj P))
    (h' : Retract X' (J.obj P')) : Function.Surjective (R.map : (X ⟶ X') → _) := by
  intro g
  obtain ⟨u, -, hu, -⟩ := exists_map_eq_of_retract e h
  obtain ⟨-, v, -, hv⟩ := exists_map_eq_of_retract e h'
  refine ⟨u ≫ J.map g ≫ v, ?_⟩
  have := e.hom.naturality g
  dsimp at this
  rw [R.map_comp, R.map_comp, hu, hv, this]
  simp

include e in
/-- If moreover the endomorphisms of `X` are zero or invertible, and `R` is faithful on
endomorphisms of `J (R X)`, then `X` is isomorphic to `J (R X)` unless `R X` is zero. -/
theorem nonempty_iso_or_isZero_of_retract [HasZeroMorphisms D] [HasZeroMorphisms E]
    [R.PreservesZeroMorphisms] {X : E} {P : D} (h : Retract X (J.obj P))
    (hX : ∀ f : X ⟶ X, f = 0 ∨ IsIso f)
    (hR : ∀ f : J.obj (R.obj X) ⟶ J.obj (R.obj X), R.map f = 𝟙 _ → f = 𝟙 _) :
    Nonempty (X ≅ J.obj (R.obj X)) ∨ IsZero (R.obj X) := by
  obtain ⟨u, v, hu, hv⟩ := exists_map_eq_of_retract e h
  have hvu : v ≫ u = 𝟙 _ := hR _ (by rw [R.map_comp, hu, hv]; simp)
  have hw : (u ≫ v) ≫ u ≫ v = u ≫ v := by simp [reassoc_of% hvu]
  obtain h0 | h1 := hX (u ≫ v)
  · have h2 : IsZero (J.obj (R.obj X)) := by
      rw [IsZero.iff_id_eq_zero, ← Category.comp_id (𝟙 _), ← hvu, Category.assoc,
        reassoc_of% h0, zero_comp, comp_zero]
    exact .inr ((R.map_isZero h2).of_iso (e.app _).symm)
  · exact .inl ⟨⟨u, v, (cancel_epi (u ≫ v)).1 (by rw [hw, Category.comp_id]), hvu⟩⟩

end Retract

variable {k : Type*} [Field k] {B D D' E : Type*} [Category* D] [Category* D'] [Category* E]
  [Preadditive D] [Preadditive D'] [Preadditive E] [Linear k D] [Linear k D'] [Linear k E]
  [HasShift D ℤ] [HasShift D' ℤ] [HasShift E ℤ]

variable (k) in
/-- There are no morphisms of negative degree between the members of the family, and in degree zero
only the scalars. -/
structure HasScalarMorphisms (M : B → D) : Prop where
  eq_zero {b b' : B} {n : ℤ} (f : M b ⟶ (M b')⟦n⟧) : n < 0 ∨ n = 0 ∧ b ≠ b' → f = 0
  exists_eq_smul {b : B} (f : M b ⟶ M b) : ∃ c : k, f = c • 𝟙 (M b)
  not_isZero (b : B) : ¬ IsZero (M b)

/-- The functor is full on morphisms of degree `n` between two objects if there are no morphisms of
degree `n - 1` between them. -/
def IsFullFrom (J : D ⥤ E) [J.CommShift ℤ] : Prop :=
  ∀ ⦃N N' : D⦄ (n : ℤ), (∀ f : N ⟶ N'⟦n - 1⟧, f = 0) → ∀ g : J.obj N ⟶ (J.obj N')⟦n⟧,
    ∃ f : N ⟶ N'⟦n⟧, J.map f ≫ (J.commShiftIso n).hom.app N' = g

omit [Preadditive E] in
/-- In degree zero the functor is full between objects without morphisms of degree `-1`. -/
theorem IsFullFrom.map_surjective {J : D ⥤ E} [J.CommShift ℤ] (hJ : IsFullFrom J) {N N' : D}
    (h : ∀ f : N ⟶ N'⟦(-1 : ℤ)⟧, f = 0) : Function.Surjective (J.map : (N ⟶ N') → _) := by
  intro g
  obtain ⟨f, hf⟩ := hJ 0 (by simpa using h) (g ≫ (shiftFunctorZero E ℤ).inv.app _)
  rw [Functor.commShiftIso_zero, Functor.CommShift.isoZero_hom_app, ← Category.assoc,
    cancel_mono, ← J.map_comp] at hf
  exact ⟨_, hf⟩

omit [Preadditive E] in
/-- The composition with a full functor to another category. -/
theorem IsFullFrom.comp_full {J : D ⥤ E} [J.CommShift ℤ] (hJ : IsFullFrom J) {E' : Type*}
    [Category* E'] [HasShift E' ℤ] (Φ : E ⥤ E') [Φ.Full] [Φ.CommShift ℤ] : IsFullFrom (J ⋙ Φ) := by
  intro N N' n h g
  obtain ⟨g', hg'⟩ := Φ.map_surjective (g ≫ (Φ.commShiftIso n).inv.app (J.obj N'))
  obtain ⟨f, rfl⟩ := hJ n h g'
  refine ⟨f, ?_⟩
  rw [Functor.commShiftIso_comp_hom_app, Functor.comp_map, ← Category.assoc, ← Φ.map_comp, hg']
  simp

omit [Preadditive E] in
/-- The composition with a full functor from another category. -/
theorem IsFullFrom.full_comp {J : D ⥤ E} [J.CommShift ℤ] (hJ : IsFullFrom J) (H : D' ⥤ D) [H.Full]
    [H.CommShift ℤ] [H.PreservesZeroMorphisms] : IsFullFrom (H ⋙ J) := by
  intro N N' n h g
  obtain ⟨f', rfl⟩ := hJ n (fun f => by
    obtain ⟨f', hf'⟩ := H.map_surjective (f ≫ (H.commShiftIso (n - 1)).inv.app N')
    rw [h f', H.map_zero] at hf'
    exact (cancel_mono _).1 (hf'.symm.trans zero_comp.symm)) g
  obtain ⟨f, hf⟩ := H.map_surjective (f' ≫ (H.commShiftIso n).inv.app N')
  refine ⟨f, ?_⟩
  rw [Functor.commShiftIso_comp_hom_app, Functor.comp_map, hf, ← Category.assoc, ← J.map_comp]
  simp

/-- Such a functor keeps families of objects that have only scalar morphisms. -/
theorem HasScalarMorphisms.map {M : B → D} (hM : HasScalarMorphisms k M) {F : D ⥤ E}
    [F.CommShift ℤ] [F.Additive] [F.Linear k] (hF : IsFullFrom F)
    (h₀ : ∀ b, ¬ IsZero (F.obj (M b))) : HasScalarMorphisms k fun b => F.obj (M b) where
  eq_zero {b b' n} f hn := by
    obtain ⟨g, rfl⟩ := hF n (fun f => hM.eq_zero f (.inl (by omega))) f
    rw [hM.eq_zero g hn, F.map_zero, zero_comp]
  exists_eq_smul {b} f := by
    obtain ⟨g, rfl⟩ := hF.map_surjective (fun f => hM.eq_zero f (.inl (by omega))) f
    obtain ⟨c, rfl⟩ := hM.exists_eq_smul g
    exact ⟨c, by rw [F.map_smul, F.map_id]⟩
  not_isZero := h₀

section Transport

variable {X : B → E} {J : D' ⥤ E} {R : E ⥤ D'}

omit [Linear k D'] [Linear k E] in
/-- A decomposition of `J P` gives a decomposition of `P`. -/
theorem nonempty_iso_biproduct_of_leftInverse [HasFiniteBiproducts D'] [HasFiniteBiproducts E]
    [R.CommShift ℤ] [R.Additive] (e : J ⋙ R ≅ 𝟭 D') {n : ℕ} {b : Fin n → B}
    {s : Fin n → ℤ} {P : D'} (h : J.obj P ≅ ⨁ fun r => (X (b r))⟦s r⟧) :
    Nonempty (P ≅ ⨁ fun r => (R.obj (X (b r)))⟦s r⟧) :=
  ⟨(e.app P).symm ≪≫ R.mapIso h ≪≫ R.mapBiproduct _ ≪≫
    biproduct.mapIso fun r => (R.commShiftIso (s r)).app (X (b r))⟩

variable [J.CommShift ℤ]

omit [Preadditive D'] [Preadditive E] [Linear k D'] [Linear k E] in
/-- If a shift of `Y` is a retract of `J P`, then `Y` is a retract of `J` of a shift of `P`. -/
theorem nonempty_retract_shift {Y : E} {s : ℤ} {P : D'} (h : Retract (Y⟦s⟧) (J.obj P)) :
    Nonempty (Retract Y (J.obj (P⟦-s⟧))) :=
  ⟨((Retract.ofIso ((shiftFunctorCompIsoId E s (-s) (by simp)).symm.app Y)).trans
    (h.map (shiftFunctor E (-s)))).trans (.ofIso ((J.commShiftIso (-s)).symm.app P))⟩

variable [∀ n : ℤ, (shiftFunctor E n).Additive]

/-- Between shifts of members of the family there are no morphisms of negative degree, and in degree
zero none between different members. -/
theorem HasScalarMorphisms.shift_eq_zero (hX : HasScalarMorphisms k X) {b b' : B}
    {s s' : ℤ} (f : (X b)⟦s⟧ ⟶ (X b')⟦s'⟧) (h : s' < s ∨ s' = s ∧ b ≠ b') : f = 0 := by
  let e := (shiftFunctorAdd' E (s' - s) s s' (by lia)).app (X b')
  obtain ⟨g, hg⟩ := (shiftFunctor E s).map_surjective (f ≫ e.hom)
  rw [hX.eq_zero g (h.imp (by lia) fun h => ⟨by lia, h.2⟩), Functor.map_zero] at hg
  rw [← cancel_mono e.hom, ← hg, zero_comp]

/-- A shift of a family with only scalar morphisms has only scalar morphisms. -/
theorem HasScalarMorphisms.shift (hX : HasScalarMorphisms k X) (s : ℤ)
    [(shiftFunctor E s).Linear k] : HasScalarMorphisms k fun b => (X b)⟦s⟧ where
  eq_zero {b b' n} f hn := by
    let e := (shiftFunctorAdd E s n).symm.app (X b')
    rw [← cancel_mono e.hom, zero_comp]
    exact hX.shift_eq_zero _ (hn.imp (by lia) fun h => ⟨by lia, h.2⟩)
  exists_eq_smul {b} f := by
    obtain ⟨g, rfl⟩ := (shiftFunctor E s).map_surjective f
    obtain ⟨c, rfl⟩ := hX.exists_eq_smul g
    exact ⟨c, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩
  not_isZero b h := hX.not_isZero b ((IsZero.iff_id_eq_zero _).2
    ((shiftFunctor E s).map_injective (h.eq_of_src _ _)))

variable [∀ n : ℤ, (shiftFunctor D' n).Additive] [J.Additive]

omit [Linear k D'] in
/-- If every `X b` is isomorphic to `J (R (X b))` or killed by `R`, then those that occur in an
object in the image of `J` are not killed by `R`. -/
theorem not_isZero_of_iso_biproduct (hX : HasScalarMorphisms k X)
    (hR : ∀ b, Nonempty (X b ≅ J.obj (R.obj (X b))) ∨ IsZero (R.obj (X b))) {n : ℕ} {b : Fin n → B}
    {s : Fin n → ℤ} {P : D'} [HasBiproduct fun r => (X (b r))⟦s r⟧]
    [HasBiproduct fun r => (R.obj (X (b r)))⟦s r⟧] (h : J.obj P ≅ ⨁ fun r => (X (b r))⟦s r⟧)
    (h' : P ≅ ⨁ fun r => (R.obj (X (b r)))⟦s r⟧) (r : Fin n) : ¬ IsZero (R.obj (X (b r))) := by
  intro hz
  have key (j : Fin n) (f : (X (b r))⟦s r⟧ ⟶ J.obj ((R.obj (X (b j)))⟦s j⟧))
      (g : J.obj ((R.obj (X (b j)))⟦s j⟧) ⟶ (X (b r))⟦s r⟧) : f ≫ g = 0 := by
    obtain ⟨⟨e⟩⟩ | hj := hR (b j)
    · let e' : J.obj ((R.obj (X (b j)))⟦s j⟧) ≅ (X (b j))⟦s j⟧ :=
        (J.commShiftIso (s j)).app _ ≪≫ (shiftFunctor E (s j)).mapIso e.symm
      have hfg : f ≫ g = (f ≫ e'.hom) ≫ e'.inv ≫ g := by simp
      have hb : b r ≠ b j := fun hb => hX.not_isZero (b j) (((J.map_isZero (hb ▸ hz))).of_iso e)
      rw [hfg]
      obtain h1 | h1 := le_or_gt (s j) (s r)
      · rw [hX.shift_eq_zero (f ≫ e'.hom) (h1.lt_or_eq.imp id fun h => ⟨h, hb⟩), zero_comp]
      · rw [hX.shift_eq_zero (e'.inv ≫ g) (.inl h1), comp_zero]
    · exact (J.map_isZero ((shiftFunctor D' (s j)).map_isZero hj)).eq_zero_of_tgt f ▸ zero_comp
  have h1 : 𝟙 ((X (b r))⟦s r⟧) = 0 := by
    obtain ⟨f, g, h2⟩ : ∃ (f : (X (b r))⟦s r⟧ ⟶ J.obj P) (g : J.obj P ⟶ (X (b r))⟦s r⟧),
        f ≫ J.map (𝟙 P) ≫ g = 𝟙 _ :=
      ⟨biproduct.ι (fun r => (X (b r))⟦s r⟧) r ≫ h.inv,
        h.hom ≫ biproduct.π (fun r => (X (b r))⟦s r⟧) r, by simp⟩
    have h3 : 𝟙 P = ∑ j, (h'.hom ≫ biproduct.π (fun r => (R.obj (X (b r)))⟦s r⟧) j) ≫
        biproduct.ι (fun r => (R.obj (X (b r)))⟦s r⟧) j ≫ h'.inv := by
      simp_rw [Category.assoc, ← Preadditive.comp_sum, ← Category.assoc (biproduct.π _ _),
        ← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]
    rw [← h2, h3, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [J.map_comp, Category.assoc, ← Category.assoc f]
    exact key j _ _
  exact hX.not_isZero (b r) ((IsZero.iff_id_eq_zero _).2
    ((shiftFunctor E (s r)).map_injective (by simpa using h1)))

variable [HasFiniteBiproducts D'] [HasFiniteBiproducts E] [R.CommShift ℤ] [R.Additive]

/-- Let `R` be a left inverse of `J`, let `X` be a family with only scalar morphisms and suppose
that every `X b` occurs in a direct sum of shifts of members of `X` that lies in the image of `J`.
Then the family of the `R (X b)` has only scalar morphisms, and `X b` is isomorphic to
`J (R (X b))`. -/
theorem HasScalarMorphisms.of_leftInverse (e : J ⋙ R ≅ 𝟭 D') [R.Linear k]
    (hX : HasScalarMorphisms k X) (hJ : IsFullFrom J)
    (h : ∀ b, ∃ (n : ℕ) (b' : Fin n → B) (s : Fin n → ℤ) (P : D') (r : Fin n), b' r = b ∧
      Nonempty (J.obj P ≅ ⨁ fun r => (X (b' r))⟦s r⟧)) :
    HasScalarMorphisms k (fun b => R.obj (X b)) ∧ ∀ b, Nonempty (X b ≅ J.obj (R.obj (X b))) := by
  have hr (b : B) : ∃ P, Nonempty (Retract (X b) (J.obj P)) := by
    obtain ⟨n, b', s, P, r, rfl, ⟨i⟩⟩ := h b
    exact ⟨_, nonempty_retract_shift ((⟨biproduct.ι (fun r => (X (b' r))⟦s r⟧) r,
      biproduct.π (fun r => (X (b' r))⟦s r⟧) r, by simp⟩ : Retract _ _).trans (.ofIso i.symm))⟩
  have h₁ {b b' : B} {n : ℤ} (f : R.obj (X b) ⟶ (R.obj (X b'))⟦n⟧) (hn : n < 0 ∨ n = 0 ∧ b ≠ b') :
      f = 0 := by
    obtain ⟨P, ⟨hP⟩⟩ := hr b
    obtain ⟨P', ⟨hP'⟩⟩ := hr b'
    obtain ⟨g, hg⟩ := map_surjective_of_retract e hP
      ((hP'.map (shiftFunctor E n)).trans (.ofIso ((J.commShiftIso n).symm.app P')))
      (f ≫ (R.commShiftIso n).inv.app (X b'))
    rw [hX.eq_zero g hn, R.map_zero] at hg
    exact (cancel_mono ((R.commShiftIso n).inv.app (X b'))).1 (hg.symm.trans zero_comp.symm)
  have h₂ (b : B) : Nonempty (X b ≅ J.obj (R.obj (X b))) ∨ IsZero (R.obj (X b)) := by
    obtain ⟨P, ⟨hP⟩⟩ := hr b
    refine nonempty_iso_or_isZero_of_retract e hP (fun f => ?_) fun f hf => ?_
    · obtain ⟨c, rfl⟩ := hX.exists_eq_smul f
      refine (eq_or_ne c 0).imp (fun h => by rw [h, zero_smul]) fun hc => ⟨c⁻¹ • 𝟙 _, ?_, ?_⟩ <;>
        simp [smul_smul, hc]
    · obtain ⟨g, rfl⟩ := hJ.map_surjective (fun f => h₁ f (.inl (by omega))) f
      have : (J ⋙ R).Faithful := .of_iso e.symm
      rw [(J ⋙ R).map_injective (hf.trans ((J ⋙ R).map_id _).symm), J.map_id]
  have h₃ (b : B) : ¬ IsZero (R.obj (X b)) := by
    obtain ⟨n, b', s, P, r, rfl, ⟨i⟩⟩ := h b
    obtain ⟨i'⟩ := nonempty_iso_biproduct_of_leftInverse e i
    exact not_isZero_of_iso_biproduct hX h₂ i i' r
  refine ⟨⟨h₁, fun {b} f => ?_, h₃⟩, fun b => (h₂ b).resolve_right (h₃ b)⟩
  obtain ⟨P, ⟨hP⟩⟩ := hr b
  obtain ⟨g, rfl⟩ := map_surjective_of_retract e hP hP f
  obtain ⟨c, rfl⟩ := hX.exists_eq_smul g
  exact ⟨c, by rw [R.map_smul, R.map_id]⟩

end Transport

end ComparisonTheorems.GeometricCanonicalBasis
