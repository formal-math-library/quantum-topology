import Canon.Lemmas.StatementNotions.EtaleCohomology.Staircase
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Exact Amitsur complexes

An endofunctor `T` with a natural map `E ⟶ T E`, for example the extension of scalars along a cover,
gives the Amitsur complex `P(E) → P(T E) → P(T² E) → ⋯` of a functor `P` to abelian groups.

## Main definitions

* `IsAmitsurExact`: the Amitsur complex is exact.
* `IsShortExactAt`: short exact sequences of functors at an object.

## Main results

* `exists_amitsur_eq_of_retraction`: natural retractions give exactness in positive degrees.
* `IsAmitsurExact.of_section`: the complex is exact if `E ⟶ T E` has a retraction.
* `IsAmitsurExact.iff_of_bijective`: the complexes of two functors that agree on all `T^q E`.
* `IsAmitsurExact.of_shortExact₂`, `IsAmitsurExact.of_shortExact₃`: if the complexes of two members
  of a short exact sequence are exact, so is the third.
* `exists_app_eq_of_app_eq_map`: sections of a quotient lift if they lift locally.
* `IsAmitsurExact.of_comparison`: exactness passes along functors.
-/

universe w

open CategoryTheory StatementNotions.EtaleCohomology.FunctorComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {D : Type*} [Category* D] {T : D ⥤ D} (η : 𝟭 D ⟶ T)

/-- The Amitsur complex `P(E) → P(T E) → P(T² E) → ⋯` is exact. -/
structure IsAmitsurExact (P : D ⥤ AddCommGrpCat.{w}) (E : D) : Prop where
  injective : Function.Injective (P.map (toObj η E))
  exists_eq (q : ℕ) (y : P.obj (power T E (q + 1))) (hy : amitsur η (q + 1) P E y = 0) :
    ∃ x, amitsur η q P E x = y

variable {η}

/-- The Amitsur complex is exact in positive degrees if `P(E) ⟶ P(T E)` has a natural retraction at
the objects `T E`. -/
lemma exists_amitsur_eq_of_retraction {P : D ⥤ AddCommGrpCat.{w}} (r : T ⋙ P ⟶ P)
    (hr : ∀ E x, r.app (T.obj E) (P.map (toObj η (T.obj E)) x) = x) (q : ℕ) {E : D}
    {y : P.obj (power T E (q + 1))} (hy : amitsur η (q + 1) P E y = 0) :
    ∃ x, amitsur η q P E x = y := by
  refine ⟨r.app (power T E q) y, ?_⟩
  refine (amitsur_naturality r q E y).trans ?_
  have h := congr_arg (r.app (power T E (q + 1))).hom (sub_eq_zero.1 hy)
  exact h.symm.trans (hr _ _)

section Section

variable {E : D} (σ : T.obj E ⟶ E)

/-- The maps `T^(q+1) E ⟶ T^q E` that a map `T E ⟶ E` gives. -/
def powerSection : ∀ q, power T E (q + 1) ⟶ power T E q
  | 0 => σ
  | q + 1 => T.map (powerSection q)

variable {σ}

/-- The maps of a retraction commute with the unit in the higher powers of `T`. -/
lemma map_powerSection_toObj (q : ℕ) (P : D ⥤ AddCommGrpCat.{w})
    (y : P.obj (power T E (q + 1))) :
    P.map (T.map (powerSection σ q)) (P.map (toObj η (power T E (q + 1))) y) =
      P.map (toObj η (power T E q)) (P.map (powerSection σ q) y) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← P.map_comp, ← P.map_comp,
    toObj_naturality]

/-- The maps of a retraction of `E ⟶ T E` contract the Amitsur complex. -/
lemma map_powerSection_amitsur (hσ : toObj η E ≫ σ = 𝟙 E) (q : ℕ) (P : D ⥤ AddCommGrpCat.{w})
    (y : P.obj (power T E (q + 1))) : P.map (powerSection σ (q + 1)) (amitsur η (q + 1) P E y) =
      amitsur η q P E (P.map (powerSection σ q) y) - (-1 : ℤ) ^ q • y := by
  induction q generalizing P with
  | zero =>
    refine (map_sub (P.map (T.map σ)).hom _ _).trans ?_
    refine congr_arg₂ (· - ·) (map_powerSection_toObj 0 P y) ?_
    refine Eq.trans ?_ (one_smul ℤ y).symm
    change (P.map (T.map (toObj η E)) ≫ P.map (T.map σ)) y = y
    rw [← P.map_comp, ← T.map_comp, hσ, T.map_id, P.map_id]
    rfl
  | succ q ih =>
    refine (map_sub (P.map (T.map (powerSection σ (q + 1)))).hom _ _).trans ?_
    refine (congr_arg₂ (fun a b : P.obj (power T E (q + 2)) ↦ a - b)
      (map_powerSection_toObj (q + 1) P y) (ih (T ⋙ P) y)).trans ?_
    rw [pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add]
    exact (sub_sub_eq_add_sub _ _ _).trans (add_sub_right_comm _ _ _)

/-- The Amitsur complex is exact if `E ⟶ T E` has a retraction. -/
theorem IsAmitsurExact.of_section (hσ : toObj η E ≫ σ = 𝟙 E) (P : D ⥤ AddCommGrpCat.{w}) :
    IsAmitsurExact η P E where
  injective := Function.LeftInverse.injective (g := P.map σ) fun x ↦ by
    rw [← ConcreteCategory.comp_apply, ← P.map_comp, hσ, P.map_id]
    rfl
  exists_eq q y hy := by
    refine ⟨(-1 : ℤ) ^ q • P.map (powerSection σ q) y, ?_⟩
    have h := map_powerSection_amitsur hσ q P y
    rw [hy, map_zero, eq_comm, sub_eq_zero] at h
    rw [map_zsmul, h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end Section

section Bijective

variable {P Q : D ⥤ AddCommGrpCat.{w}} {α : P ⟶ Q} {E : D}

/-- Functors that agree on the objects `T^q E` have the same Amitsur complex. -/
lemma IsAmitsurExact.iff_of_bijective (hα : ∀ q, Function.Bijective (α.app (power T E q))) :
    IsAmitsurExact η P E ↔ IsAmitsurExact η Q E := by
  constructor <;> intro h <;> constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := (hα 0).2 x
    obtain ⟨y, rfl⟩ := (hα 0).2 y
    refine congr_arg (α.app E) (h.injective ((hα 1).1 ?_))
    exact (NatTrans.naturality_apply α _ x).trans (hxy.trans (NatTrans.naturality_apply α _ y).symm)
  · intro q y hy
    obtain ⟨y, rfl⟩ := (hα (q + 1)).2 y
    obtain ⟨x, rfl⟩ := h.exists_eq q y ((hα (q + 2)).1 (by
      rw [map_zero, ← hy]
      exact (amitsur_naturality α (q + 1) E y).symm))
    exact ⟨α.app _ x, amitsur_naturality α q E x⟩
  · intro x y hxy
    refine (hα 0).1 (h.injective ?_)
    exact (NatTrans.naturality_apply α _ x).symm.trans
      ((congr_arg (α.app _) hxy).trans (NatTrans.naturality_apply α _ y))
  · intro q y hy
    obtain ⟨x, hx⟩ := h.exists_eq q (α.app _ y) (by
      refine (amitsur_naturality α (q + 1) E y).trans ?_
      exact (congr_arg (α.app _) hy).trans (map_zero (α.app _).hom))
    obtain ⟨x, rfl⟩ := (hα q).2 x
    exact ⟨x, (hα (q + 1)).1 ((amitsur_naturality α q E x).symm.trans hx)⟩

/-- A section of `Q` comes from `P` if it does so after `T`, provided that `P` has an exact Amitsur
complex and `Q` contains `P` and is separated. -/
lemma IsAmitsurExact.exists_app_eq (hP : IsAmitsurExact η P E)
    (hα : Function.Injective (α.app (power T E 2))) (hQ : Function.Injective (Q.map (toObj η E)))
    {s : Q.obj E} {t : P.obj (power T E 1)} (hst : α.app _ t = Q.map (toObj η E) s) :
    ∃ x, α.app E x = s := by
  obtain ⟨x, hx⟩ := hP.exists_eq 0 t (hα (by
    refine (amitsur_naturality α 1 E t).symm.trans ((congr_arg (amitsur η 1 Q E) hst).trans ?_)
    exact (amitsur_amitsur 0 E s).trans (map_zero (α.app _).hom).symm))
  refine ⟨x, hQ ?_⟩
  exact (amitsur_naturality α 0 E x).trans ((congr_arg (α.app _) hx).trans hst)

end Bijective

section ShortExact

variable {P I Q : D ⥤ AddCommGrpCat.{w}} {i : P ⟶ I} {p : I ⟶ Q} {E : D}

/-- A sequence of functors is short exact at an object. -/
structure IsShortExactAt (i : P ⟶ I) (p : I ⟶ Q) (E : D) : Prop where
  injective : Function.Injective (i.app E)
  exact (x : I.obj E) : p.app E x = 0 ↔ ∃ y, i.app E y = x
  surjective : Function.Surjective (p.app E)

/-- The Amitsur complex of an extension is exact if the other two are. -/
theorem IsAmitsurExact.of_shortExact₂ (h : ∀ q, IsShortExactAt i p (power T E q))
    (hP : IsAmitsurExact η P E) (hQ : IsAmitsurExact η Q E) : IsAmitsurExact η I E where
  injective := by
    refine (injective_iff_map_eq_zero (I.map (toObj η E)).hom).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := ((h 0).exact x).1 (hQ.injective (by
      refine (NatTrans.naturality_apply p _ x).symm.trans ((congr_arg (p.app _).hom hx).trans ?_)
      exact (map_zero (p.app _).hom).trans (map_zero _).symm))
    rw [hP.injective ((h 1).injective (a₁ := P.map (toObj η E) y) (a₂ := P.map (toObj η E) 0) (by
      refine (NatTrans.naturality_apply i _ y).trans (hx.trans ?_)
      rw [map_zero]
      exact (map_zero (i.app _).hom).symm))]
    exact map_zero (i.app _).hom
  exists_eq q y hy := by
    obtain ⟨w, hw⟩ := hQ.exists_eq q (p.app _ y) (by
      refine (amitsur_naturality p (q + 1) E y).trans ?_
      exact (congr_arg (p.app _).hom hy).trans (map_zero (p.app _).hom))
    obtain ⟨w, rfl⟩ := (h q).surjective w
    obtain ⟨v, hv⟩ := ((h (q + 1)).exact (y - amitsur η q I E w)).1 (by
      refine (map_sub (p.app _).hom _ _).trans (sub_eq_zero.2 (hw.symm.trans ?_))
      exact amitsur_naturality p q E w)
    obtain ⟨u, rfl⟩ := hP.exists_eq q v ((h (q + 2)).injective (by
      refine (amitsur_naturality i (q + 1) E v).symm.trans ((congr_arg _ hv).trans ?_)
      rw [map_sub, hy, amitsur_amitsur, sub_zero]
      exact (map_zero (i.app _).hom).symm))
    refine ⟨w + i.app _ u, (map_add _ _ _).trans ?_⟩
    rw [amitsur_naturality i q E u, hv, add_sub_cancel]

/-- The Amitsur complex of the quotient of an injection is exact if the other two are. -/
theorem IsAmitsurExact.of_shortExact₃ (h : ∀ q, IsShortExactAt i p (power T E q))
    (hP : IsAmitsurExact η P E) (hI : IsAmitsurExact η I E) : IsAmitsurExact η Q E := by
  have key (q : ℕ) (x : I.obj (power T E q)) (hx : amitsur η q Q E (p.app _ x) = 0) :
      ∃ w, p.app _ w = p.app _ x ∧ amitsur η q I E w = 0 := by
    obtain ⟨y, hy⟩ := ((h (q + 1)).exact (amitsur η q I E x)).1
      ((amitsur_naturality p q E x).symm.trans hx)
    obtain ⟨z, rfl⟩ := hP.exists_eq q y ((h (q + 2)).injective (by
      refine (amitsur_naturality i (q + 1) E y).symm.trans ?_
      refine (congr_arg _ hy).trans ((amitsur_amitsur q E x).trans (map_zero _).symm)))
    refine ⟨x - i.app _ z, (map_sub (p.app _).hom _ _).trans ?_, ?_⟩
    · rw [sub_eq_self]
      exact ((h q).exact _).2 ⟨z, rfl⟩
    · rw [map_sub, sub_eq_zero, ← hy]
      exact (amitsur_naturality i q E z).symm
  constructor
  · refine (injective_iff_map_eq_zero (Q.map (toObj η E)).hom).2 fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := (h 0).surjective x
    obtain ⟨w, hw, hw'⟩ := key 0 x hx
    rw [← hw, hI.injective (hw'.trans (map_zero _).symm)]
    exact map_zero (p.app _).hom
  · intro q y hy
    obtain ⟨x, rfl⟩ := (h (q + 1)).surjective y
    obtain ⟨w, hw, hw'⟩ := key (q + 1) x hy
    obtain ⟨v, rfl⟩ := hI.exists_eq q w hw'
    exact ⟨p.app _ v, (amitsur_naturality p q E v).trans hw⟩

/-- A section of the quotient lifts if it lifts after `T`, provided that the first functor has an
exact Amitsur complex, sections of the second glue and sections of the third are separated. -/
theorem exists_app_eq_of_app_eq_map (hi : ∀ E, Function.Injective (i.app E))
    (hip : ∀ E x, p.app E x = 0 ↔ ∃ y, i.app E y = x) (hP : IsAmitsurExact η P E)
    (hI : ∀ y : I.obj (power T E 1), amitsur η 1 I E y = 0 → ∃ x, amitsur η 0 I E x = y)
    (hQ : Function.Injective (Q.map (toObj η E))) {s : Q.obj E} {t : I.obj (power T E 1)}
    (hst : p.app _ t = Q.map (toObj η E) s) : ∃ x, p.app E x = s := by
  obtain ⟨z, hz⟩ := (hip _ (amitsur η 1 I E t)).1 ((amitsur_naturality p 1 E t).symm.trans
    ((congr_arg (amitsur η 1 Q E) hst).trans (amitsur_amitsur 0 E s)))
  obtain ⟨w, rfl⟩ := hP.exists_eq 1 z (hi _ (by
    refine (amitsur_naturality i 2 E z).symm.trans ((congr_arg _ hz).trans ?_)
    exact (amitsur_amitsur 1 E t).trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := hI (t - i.app _ w) (by
    rw [map_sub, sub_eq_zero, ← hz]
    exact (amitsur_naturality i 1 E w).symm)
  refine ⟨x, hQ ?_⟩
  refine (amitsur_naturality p 0 E x).trans ((congr_arg (p.app _).hom hx).trans ?_)
  refine (map_sub (p.app _).hom t _).trans ?_
  rw [← hst, sub_eq_self]
  exact (hip _ _).2 ⟨w, rfl⟩

end ShortExact

section Comparison

variable {D' : Type*} [Category* D'] {T' : D' ⥤ D'} {η' : 𝟭 D' ⟶ T'} {Φ : D ⥤ D'}
  (c : Φ ⋙ T' ⟶ T ⋙ Φ) (E : D)

/-- The map `T'^q (Φ E) ⟶ Φ (T^q E)` that a natural map `T' (Φ E) ⟶ Φ (T E)` gives. -/
def powerComparison : ∀ q, power T' (Φ.obj E) q ⟶ Φ.obj (power T E q)
  | 0 => 𝟙 _
  | q + 1 => T'.map (powerComparison q) ≫ c.app (power T E q)

variable {c}

/-- The differentials of the Amitsur complexes of `E` and `Φ E` commute with the comparison of
powers. -/
lemma amitsur_powerComparison (hc : ∀ E, toObj η' (Φ.obj E) ≫ c.app E = Φ.map (toObj η E))
    (q : ℕ) (P : D' ⥤ AddCommGrpCat.{w}) (x : P.obj (power T' (Φ.obj E) q)) :
    amitsur η q (Φ ⋙ P) E (P.map (powerComparison c E q) x) =
      P.map (powerComparison c E (q + 1)) (amitsur η' q P (Φ.obj E) x) := by
  induction q generalizing P with
  | zero =>
    change (P.map (𝟙 _) ≫ P.map (Φ.map (toObj η E))) x =
      (P.map (toObj η' (Φ.obj E)) ≫ P.map (T'.map (𝟙 _) ≫ c.app E)) x
    rw [← P.map_comp, ← P.map_comp, T'.map_id, Category.id_comp, Category.id_comp, hc]
  | succ q ih =>
    refine Eq.trans ?_ (map_sub (P.map (powerComparison c E (q + 2))).hom _ _).symm
    refine congr_arg₂ (fun a b : P.obj (Φ.obj (power T E (q + 2))) ↦ a - b) ?_ ?_
    · change (P.map (powerComparison c E (q + 1)) ≫
        P.map (Φ.map (toObj η (power T E (q + 1))))) x =
        (P.map (toObj η' (power T' (Φ.obj E) (q + 1))) ≫
          P.map (T'.map (powerComparison c E (q + 1)) ≫ c.app (power T E (q + 1)))) x
      rw [← P.map_comp, ← P.map_comp, ← hc, ← Category.assoc, ← Category.assoc, toObj_naturality]
    · have h1 := amitsur_naturality (η := η) (Functor.whiskerRight c P) q E
        (P.map (T'.map (powerComparison c E q)) x)
      have h2 (E' : D) {F : D'} (f : F ⟶ T'.obj (Φ.obj E')) (y : P.obj F) :
          P.map (f ≫ c.app E') y = P.map (c.app E') (P.map f y) :=
        ConcreteCategory.congr_hom (P.map_comp f (c.app E')) y
      refine (congr_arg (amitsur η q (T ⋙ Φ ⋙ P) E) (h2 _ _ x)).trans (h1.trans ?_)
      exact (congr_arg (P.map (c.app (power T E (q + 1)))) (ih (T' ⋙ P) x)).trans (h2 _ _ _).symm

/-- Exactness of an Amitsur complex passes along a functor that is compatible with the extension. -/
theorem IsAmitsurExact.of_comparison
    (hc : ∀ E, toObj η' (Φ.obj E) ≫ c.app E = Φ.map (toObj η E))
    (h : ∀ q, IsIso (c.app (power T E q))) {P : D' ⥤ AddCommGrpCat.{w}}
    (hP : IsAmitsurExact η' P (Φ.obj E)) : IsAmitsurExact η (Φ ⋙ P) E := by
  have hq (q : ℕ) : IsIso (powerComparison c E q) := by
    induction q with
    | zero => exact inferInstanceAs (IsIso (𝟙 _))
    | succ q ih =>
      have := h q
      exact inferInstanceAs (IsIso (T'.map (powerComparison c E q) ≫ c.app (power T E q)))
  have hinj (q : ℕ) : Function.Bijective (P.map (powerComparison c E q)) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  constructor
  · intro x y hxy
    have h0 (z : P.obj (Φ.obj E)) : P.map (powerComparison c E 0) z = z :=
      ConcreteCategory.congr_hom (P.map_id _) z
    have h1 := amitsur_powerComparison E hc 0 P x
    have h2 := amitsur_powerComparison E hc 0 P y
    rw [h0] at h1 h2
    exact hP.injective ((hinj 1).1 (h1.symm.trans (hxy.trans h2)))
  · intro q y hy
    obtain ⟨y, rfl⟩ := (hinj (q + 1)).2 y
    obtain ⟨x, rfl⟩ := hP.exists_eq q y ((hinj _).1 (by
      rw [map_zero, ← hy]
      exact (amitsur_powerComparison E hc _ P y).symm))
    exact ⟨_, amitsur_powerComparison E hc q P x⟩

end Comparison

end ComparisonTheorems.GeometricCanonicalBasis
