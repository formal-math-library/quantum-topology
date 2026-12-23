import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Flasque
import Canon.Lemmas.GeometricCanonicalBasis.TateModule
import Canon.Lemmas.StatementNotions.EtaleCohomology.TorsionComplex

/-!
# Tate modules of flasque complexes

The Tate modules of a flasque complex `J` with `ℓ`-divisible values, with coefficients in the
algebraic closure of `ℚ_ℓ`, form a complex of functors on algebras. These functors satisfy weakly
étale descent, and a homomorphism of algebras that is an equivalence for the elements killed by `ℓ`
induces isomorphisms of their cohomology.

## Main definitions

* `tateComplex`: the complex of the Tate modules of a flasque complex.

## Main results

* `HasWeaklyEtaleDescent.rationalTate`: the Tate modules satisfy weakly étale descent.
* `isEquivAt_tateComplex`: equivalences of torsion cohomology are equivalences for `tateComplex`.
-/

universe u v w

open CategoryTheory StatementNotions StatementNotions.EtaleCohomology
  StatementNotions.EtaleCohomology.FunctorComplex

namespace ComparisonTheorems.GeometricCanonicalBasis

section Amitsur

variable {D : Type*} [Category* D] {T : D ⥤ D} {η : 𝟭 D ⟶ T} {P : D ⥤ AddCommGrpCat.{w}} {E : D}

/-- The Amitsur differential after an additive functor. -/
lemma amitsur_comp (R : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w}) [R.Additive]
    (P : D ⥤ AddCommGrpCat.{w}) (q : ℕ) : amitsur η q (P ⋙ R) E =
      (R.map (AddCommGrpCat.ofHom (amitsur η q P E))).hom := by
  induction q generalizing P with
  | zero => rfl
  | succ q ih =>
    let a : P.obj (power T E (q + 1)) ⟶ P.obj (power T E (q + 2)) :=
      P.map (toObj η (power T E (q + 1)))
    let b : P.obj (power T E (q + 1)) ⟶ P.obj (power T E (q + 2)) :=
      AddCommGrpCat.ofHom (amitsur η q (T ⋙ P) E)
    exact (congrArg ((R.map a).hom - ·) (ih (T ⋙ P))).trans
      (congrArg AddCommGrpCat.Hom.hom (R.map_sub (f := a) (g := b))).symm

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The Amitsur complex of the Tate modules of a functor with `ℓ`-divisible values is exact if that
of the functor is. -/
theorem IsAmitsurExact.rationalTate (hP : ∀ E (x : P.obj E), ∃ y, ℓ • y = x)
    (h : IsAmitsurExact η P E) : IsAmitsurExact η (P ⋙ rationalTate ℓ) E where
  injective := injective_rationalTate_map fun a _ ha ↦ h.injective (ha.trans (map_zero _).symm)
  exists_eq q y hy := by
    rw [amitsur_comp] at hy ⊢
    refine exists_rationalTate_map_eq (hP _) ?_ (fun b hb hb' ↦ ?_) hy
    · ext x
      exact amitsur_amitsur q E x
    · obtain ⟨a, rfl⟩ := h.exists_eq q b hb'
      have ha : amitsur η q P E (ℓ • a) = 0 := by rw [map_nsmul, hb]
      cases q with
      | zero => exact ⟨a, h.injective (ha.trans (map_zero _).symm), rfl⟩
      | succ q =>
        obtain ⟨c, hc⟩ := h.exists_eq q _ ha
        obtain ⟨c, rfl⟩ := hP _ c
        refine ⟨a - amitsur η q P E c, ?_, ?_⟩
        · rw [smul_sub, ← map_nsmul, hc, sub_self]
        · refine (map_sub (amitsur η (q + 1) P E) _ _).trans ?_
          rw [amitsur_amitsur, sub_zero]

end Amitsur

/-- Additive functors preserve products. -/
lemma bijective_map_prod (R : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w}) [R.Additive]
    {P A B : AddCommGrpCat.{w}} {f : P ⟶ A} {g : P ⟶ B}
    (h : Function.Bijective fun x ↦ (f x, g x)) :
    Function.Bijective fun x ↦ (R.map f x, R.map g x) := by
  let e : P ≃+ A × B := AddEquiv.ofBijective (f.hom.prod g.hom) h
  let i : A ⟶ P := AddCommGrpCat.ofHom (e.symm.toAddMonoidHom.comp (.inl A B))
  let j : B ⟶ P := AddCommGrpCat.ofHom (e.symm.toAddMonoidHom.comp (.inr A B))
  have he (x : A × B) : (f (e.symm x), g (e.symm x)) = x := e.apply_symm_apply x
  have hif : i ≫ f = 𝟙 A := by ext x; exact congrArg Prod.fst (he (x, 0))
  have hig : i ≫ g = 0 := by ext x; exact congrArg Prod.snd (he (x, 0))
  have hjf : j ≫ f = 0 := by ext x; exact congrArg Prod.fst (he (0, x))
  have hjg : j ≫ g = 𝟙 B := by ext x; exact congrArg Prod.snd (he (0, x))
  have hfg : f ≫ i + g ≫ j = 𝟙 P := by
    ext x
    refine (map_add e.symm _ _).symm.trans (Eq.trans ?_ (e.symm_apply_apply x))
    exact congrArg e.symm (Prod.ext (add_zero _) (zero_add _))
  have hR {X Y Z : AddCommGrpCat.{w}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z} (h : a ≫ b = c)
      (x : R.obj X) : R.map b (R.map a x) = R.map c x := by
    rw [← h, R.map_comp]
    rfl
  refine Function.bijective_iff_has_inverse.2
    ⟨fun x ↦ R.map i x.1 + R.map j x.2, fun x ↦ ?_, fun x ↦ Prod.ext ?_ ?_⟩
  · refine (congrArg₂ (· + ·) (hR rfl x) (hR rfl x)).trans ?_
    refine (congrArg (fun a : R.obj P ⟶ R.obj P ↦ a x)
      (R.map_add (f := f ≫ i) (g := g ≫ j))).symm.trans ?_
    rw [hfg, R.map_id]
    rfl
  · refine (map_add (R.map f).hom _ _).trans ((congrArg₂ (· + ·) (hR hif _) (hR hjf _)).trans ?_)
    rw [R.map_id, R.map_zero]
    exact add_zero _
  · refine (map_add (R.map g).hom _ _).trans ((congrArg₂ (· + ·) (hR hig _) (hR hjg _)).trans ?_)
    rw [R.map_id, R.map_zero]
    exact zero_add _

variable {k : Type u} [CommRing k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The Tate modules of a functor with `ℓ`-divisible values that satisfies weakly étale descent
satisfy weakly étale descent. -/
theorem HasWeaklyEtaleDescent.rationalTate {F : CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}}
    (hF : HasWeaklyEtaleDescent F) (h : ∀ A (x : F.obj A), ∃ y, ℓ • y = x) :
    HasWeaklyEtaleDescent (F ⋙ rationalTate ℓ) where
  isAmitsurExact A B _ _ _ _ _ _ := IsAmitsurExact.rationalTate
    (P := EtaleCohomology.restrictScalars k A ⋙ F) ℓ (fun _ ↦ h _) (hF.isAmitsurExact A B)
  bijective_prod R S _ _ _ _ :=
    bijective_map_prod (GeometricCanonicalBasis.rationalTate ℓ) (hF.bijective_prod R S)

section Complex

variable {D : Type*} [Category* D]

/-- A complex of functors followed by an additive functor. -/
def mapComplex (G : FunctorComplex.{w} D) (R : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w}) [R.Additive] :
    FunctorComplex.{w} D where
  X n := G.X n ⋙ R
  differential n := Functor.whiskerRight (G.differential n) R
  differential_comp n := by
    rw [← Functor.whiskerRight_comp, G.differential_comp]
    ext1
    exact funext fun E ↦ R.map_zero _ _

/-- A map that induces isomorphisms of the cohomology of the elements killed by `ℓ` does so for the
cohomology of the Tate modules. -/
theorem isEquivAt_mapComplex_rationalTate {G : FunctorComplex.{w} D} {E E' : D} {f : E ⟶ E'} {n : ℤ}
    (hE : ∀ x : G.obj (n + 1) E, ∃ y, ℓ • y = x) (hE' : ∀ x : G.obj n E', ∃ y, ℓ • y = x)
    (h : ∀ (x : G.obj (n + 1 + 1) E) (y : G.obj (n + 1) E'), ℓ • x = 0 → ℓ • y = 0 → G.d _ E x = 0 →
      G.map _ f x = G.d _ E' y →
      ∃ w v, ℓ • w = 0 ∧ ℓ • v = 0 ∧ G.d _ E w = x ∧ G.map _ f w - G.d _ E' v = y) :
    (mapComplex G (rationalTate ℓ)).IsEquivAt n f := by
  intro x y hx hy
  let R := rationalTate.{w} ℓ
  let A (m : ℤ) : AddCommGrpCat.{w} := .of (G.obj (m + 1) E × G.obj m E')
  let p (m : ℤ) : A m ⟶ (G.X (m + 1)).obj E := AddCommGrpCat.ofHom (.fst _ _)
  let q (m : ℤ) : A m ⟶ (G.X m).obj E' := AddCommGrpCat.ofHom (.snd _ _)
  let d (m : ℤ) : A m ⟶ A (m + 1) := AddCommGrpCat.ofHom
    (((G.d (m + 1) E).comp (.fst _ _)).prod
      ((G.map (m + 1) f).comp (.fst _ _) - (G.d m E').comp (.snd _ _)))
  have hA (m : ℤ) := bijective_map_prod R (f := p m) (g := q m) Function.bijective_id
  have hp (m : ℤ) (z : R.obj (A m)) : R.map (p (m + 1)) (R.map (d m) z) =
      R.map ((G.differential (m + 1)).app E) (R.map (p m) z) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← R.map_comp, ← R.map_comp]
    rfl
  have hq (m : ℤ) (z : R.obj (A m)) : R.map (q (m + 1)) (R.map (d m) z) =
      R.map ((G.X (m + 1)).map f) (R.map (p m) z) -
        R.map ((G.differential m).app E') (R.map (q m) z) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact congrArg (fun g : R.obj (A m) ⟶ _ ↦ g z) (R.map_sub (f := p m ≫ (G.X (m + 1)).map f)
      (g := q m ≫ (G.differential m).app E'))
  obtain ⟨z, hz⟩ := (hA (n + 1)).2 (x, y)
  obtain ⟨z', rfl⟩ : ∃ z', R.map (d n) z' = z := by
    refine exists_rationalTate_map_eq (g := d (n + 1)) (fun a ↦ ?_) ?_ (fun b hb hb' ↦ ?_) ?_
    · obtain ⟨b, hb⟩ := hE a.1
      obtain ⟨c, hc⟩ := hE' a.2
      exact ⟨(b, c), Prod.ext hb hc⟩
    · refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦ Prod.ext (G.d_d (n + 1) a.1) ?_)
      change G.map _ _ (G.d _ _ a.1) - G.d _ _ (G.map _ _ a.1 - G.d _ _ a.2) = 0
      rw [map_sub, d_d, sub_zero, d_map, sub_self]
    · obtain ⟨w, v, hw, hv, h₁, h₂⟩ := h b.1 b.2 (congrArg Prod.fst hb) (congrArg Prod.snd hb)
        (congrArg Prod.fst hb') (sub_eq_zero.1 (congrArg Prod.snd hb'))
      exact ⟨(w, v), Prod.ext hw hv, Prod.ext h₁ h₂⟩
    · refine (hA (n + 1 + 1)).1 (Prod.ext ?_ ?_)
      · exact (hp _ z).trans
          ((congrArg _ (congrArg Prod.fst hz)).trans (hx.trans (map_zero _).symm))
      · refine (hq _ z).trans (Eq.trans ?_ (map_zero (R.map (q (n + 1 + 1))).hom).symm)
        exact sub_eq_zero.2 ((congrArg _ (congrArg Prod.fst hz)).trans
          (hy.trans (congrArg _ (congrArg Prod.snd hz)).symm))
  exact ⟨R.map (p n) z', R.map (q n) z', (hp n z').symm.trans (congrArg Prod.fst hz),
    (hq n z').symm.trans (congrArg Prod.snd hz)⟩

end Complex

section Tate

variable (J : FlasqueComplex.{u, v} k)

/-- The functors of a flasque complex; zero in negative degrees. -/
def extendedX : ℤ → CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}
  | .ofNat n => J.X n
  | .negSucc _ => (Functor.const _).obj (.of PUnit)

/-- A flasque complex with zeros in negative degrees. -/
def extendedComplex : FunctorComplex.{v} (CommAlgCat.{u} k) where
  X := extendedX J
  differential
    | .ofNat n => J.differential n
    | .negSucc _ => 0
  differential_comp
    | .ofNat n => J.differential_comp n
    | .negSucc _ => Limits.zero_comp

/-- The Tate modules of a flasque complex with coefficients in the algebraic closure of `ℚ_ℓ`. -/
noncomputable def tateComplex : FunctorComplex.{v} (CommAlgCat.{u} k) :=
  mapComplex (extendedComplex J) (rationalTate ℓ)

variable {J} {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] {f : R →ₐ[k] S}

/-- An equivalence of torsion cohomology induces isomorphisms of the cohomology of Tate modules. -/
theorem isEquivAt_tateComplex (hJ : ∀ n A (x : (J.X n).obj A), ∃ y, ℓ • y = x)
    (h : J.IsTorsionEquiv ℓ f) (n : ℤ) : (tateComplex ℓ J).IsEquivAt n (CommAlgCat.ofHom f) := by
  have hJ' (n : ℤ) (A) (x : ((extendedComplex J).X n).obj A) : ∃ y, ℓ • y = x := by
    match n with
    | .ofNat n => exact hJ n A x
    | .negSucc n => exact ⟨0, rfl⟩
  refine isEquivAt_mapComplex_rationalTate ℓ (hJ' _ _) (hJ' _ _) fun x y hx hy hx' hy' ↦ ?_
  have h := FlasqueComplex.isTorsionEquiv_iff.1 h n
  match n with
  | .ofNat n =>
    obtain ⟨w, v, hw, hv⟩ := h ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext hx') (Subtype.ext hy')
    exact ⟨w.1, v.1, w.2, v.2, congrArg Subtype.val hw, congrArg Subtype.val hv⟩
  | .negSucc 0 =>
    obtain ⟨w, v, hw, hv⟩ := h ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext hx') (Subtype.ext hy')
    exact ⟨w.1, 0, w.2, rfl, congrArg Subtype.val hw, congrArg Subtype.val hv⟩
  | .negSucc 1 =>
    obtain ⟨w, v, hw, hv⟩ := h ⟨x, hx⟩ 0 (Subtype.ext hx') (Subtype.ext hy')
    exact ⟨0, 0, rfl, rfl, congrArg Subtype.val hw, rfl⟩
  | .negSucc (n + 2) => exact ⟨0, 0, rfl, rfl, rfl, rfl⟩

end Tate

end ComparisonTheorems.GeometricCanonicalBasis
