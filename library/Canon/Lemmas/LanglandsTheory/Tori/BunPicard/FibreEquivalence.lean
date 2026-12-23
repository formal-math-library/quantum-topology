import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence

/-!
# Equivalences on the fibres of prestacks in groupoids

A fully faithful morphism of prestacks in groupoids that reaches every point up to a morphism over
the identity is an equivalence on the groupoid of points over each algebra. For a pair of
morphisms to a product the two components may be followed by such morphisms.

## Main results

* `LanglandsTheory.BunPicard.isEquivalence_fibre_of_fullyFaithful`.
* `LanglandsTheory.BunPicard.prodLift_comp_full`, `prodLift_comp_faithful` and
  `ReachesPoints.prodLift_comp`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

universe u

open CategoryTheory

namespace LanglandsTheory.BunPicard

section ClassicalPrestack

open DerivedGeometry DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {W X Y X' Y' : ClassicalPrestack k}

/-- A morphism over an identity of algebras is an isomorphism. -/
theorem isIso_of_isHomLift_id (X : ClassicalPrestack k) {R : CommAlgCat.{u} k} {a b : X.obj}
    (φ : a ⟶ b) [X.p.IsHomLift (𝟙 R) φ] : IsIso φ :=
  have := X.isStronglyCocartesian_of_isHomLift (𝟙 R) φ
  Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (𝟙 R) φ

/-- Every point is the image of one, up to a morphism over the identity. -/
def ReachesPoints (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) : Prop :=
  ∀ y : Y.obj, ∃ (x : X.obj) (φ : F.obj x ⟶ y), Y.p.IsHomLift (𝟙 (Y.p.obj y)) φ

/-- A morphism reaching every point composed with another one reaches every point. -/
theorem ReachesPoints.comp {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {G : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory} (hF : ReachesPoints F) (hG : ReachesPoints G) :
    ReachesPoints (F.comp G) := fun z ↦ by
  obtain ⟨y, ψ, hψ⟩ := hG z
  obtain ⟨x, φ, hφ⟩ := hF y
  have hy : Y.p.obj y = Y'.p.obj z :=
    (G.w_obj y).symm.trans (IsHomLift.domain_eq Y'.p (𝟙 (Y'.p.obj z)) ψ)
  rw [hy] at hφ
  have : Y'.p.IsHomLift (𝟙 (Y'.p.obj z)) (G.map φ) := (G.isHomLift_iff _ _).2 hφ
  refine ⟨x, G.map φ ≫ ψ, ?_⟩
  exact IsHomLift.comp_lift_id_right' Y'.p (𝟙 (Y'.p.obj z)) (G.map φ) (Y'.p.obj z) ψ

/-- **A fully faithful morphism reaching every point is an equivalence over each algebra.** -/
theorem isEquivalence_fibre_of_fullyFaithful (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    [F.toFunctor.Full] [F.toFunctor.Faithful] (hF : ReachesPoints F) (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence where
  faithful := ⟨fun h ↦ Functor.Fiber.hom_ext
    (F.toFunctor.map_injective (congrArg Subtype.val h))⟩
  full := ⟨fun {a b} ψ ↦ by
    obtain ⟨φ, hφ⟩ := F.toFunctor.map_surjective
      (show F.obj a.1 ⟶ F.obj b.1 from ψ.1)
    refine ⟨⟨φ, (F.isHomLift_iff _ _).1 ?_⟩, Subtype.ext hφ⟩
    exact hφ ▸ ψ.2⟩
  essSurj := ⟨fun y ↦ by
    obtain ⟨x, φ, hφ⟩ := hF y.1
    rw [y.2] at hφ
    have hx : X.p.obj x = R := (F.w_obj x).symm.trans (IsHomLift.domain_eq Y.p (𝟙 R) φ)
    let f : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).obj ⟨x, hx⟩ ⟶ y :=
      ⟨φ, hφ⟩
    have : IsIso φ := isIso_of_isHomLift_id Y φ (R := R)
    refine ⟨⟨x, hx⟩, ⟨⟨f, ⟨@inv _ _ _ _ φ this, ?_⟩, ?_, ?_⟩⟩⟩
    · exact IsHomLift.lift_id_inv_isIso Y.p R φ
    · exact Subtype.ext (IsIso.hom_inv_id φ)
    · exact Subtype.ext (IsIso.inv_hom_id φ)⟩

/-- The comparison of the two algebras of a point of a product is the equality of algebras. -/
theorem prod_iso_hom_eq (P : FiberProductPoint X.toFinal Y.toFinal) :
    P.iso.hom = eqToHom P.base_eq.symm := by
  have := P.isHomLift
  have h := IsHomLift.fac' (ClassicalPrestack.base k).p (𝟙 (X.p.obj P.fst)) P.iso.hom
  simp only [Category.id_comp, eqToHom_trans] at h
  exact h

variable (F₁ : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (F₂ : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) (L₁ : X.toBasedCategory ⥤ᵇ X'.toBasedCategory)
  (L₂ : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory)

/-- Following the components of a faithful pair by faithful morphisms gives a faithful pair. -/
theorem prodLift_comp_faithful [(prodLift F₁ F₂).toFunctor.Faithful] [L₁.toFunctor.Faithful]
    [L₂.toFunctor.Faithful] : (prodLift (F₁.comp L₁) (F₂.comp L₂)).toFunctor.Faithful where
  map_injective h :=
    (prodLift F₁ F₂).toFunctor.map_injective (FiberProductPoint.Hom.ext
      (L₁.toFunctor.map_injective (congrArg FiberProductPoint.Hom.fst h))
      (L₂.toFunctor.map_injective (congrArg FiberProductPoint.Hom.snd h)))

/-- Following the components of a full pair by fully faithful morphisms gives a full pair. -/
theorem prodLift_comp_full [(prodLift F₁ F₂).toFunctor.Full] [L₁.toFunctor.Full]
    [L₂.toFunctor.Full] : (prodLift (F₁.comp L₁) (F₂.comp L₂)).toFunctor.Full where
  map_surjective {a b} μ := by
    obtain ⟨m₁, h₁⟩ := L₁.toFunctor.map_surjective
      (show L₁.obj (F₁.obj a) ⟶ L₁.obj (F₁.obj b) from μ.fst)
    obtain ⟨m₂, h₂⟩ := L₂.toFunctor.map_surjective
      (show L₂.obj (F₂.obj a) ⟶ L₂.obj (F₂.obj b) from μ.snd)
    have e₁ := Functor.congr_hom L₁.w m₁
    have e₂ := Functor.congr_hom L₂.w m₂
    simp only [Functor.comp_map] at e₁ e₂
    rw [h₁] at e₁
    rw [h₂] at e₂
    have hw : X'.p.map μ.fst ≫ ((prodLift (F₁.comp L₁) (F₂.comp L₂)).obj b).iso.hom =
        ((prodLift (F₁.comp L₁) (F₂.comp L₂)).obj a).iso.hom ≫ Y'.p.map μ.snd := μ.w
    let ν : (prodLift F₁ F₂).obj a ⟶ (prodLift F₁ F₂).obj b :=
      { fst := m₁
        snd := m₂
        w := by
          have key : ∀ {A A' B B' C C' D D' : CommAlgCat.{u} k} (m : A ⟶ B) (n : C ⟶ D)
              (p : A' = A) (q : B = B') (r : C' = C) (s : D = D') (i : A' = C') (j : B' = D')
              (i' : A = C) (j' : B = D),
              (eqToHom p ≫ m ≫ eqToHom q) ≫ eqToHom j =
                eqToHom i ≫ eqToHom r ≫ n ≫ eqToHom s →
              m ≫ eqToHom j' = eqToHom i' ≫ n := by
            intros
            subst_vars
            simp_all
          have ha := ((prodLift (F₁.comp L₁) (F₂.comp L₂)).obj a).base_eq.symm
          have hb := ((prodLift (F₁.comp L₁) (F₂.comp L₂)).obj b).base_eq.symm
          have hw' : X'.p.map μ.fst ≫ eqToHom hb = eqToHom ha ≫ Y'.p.map μ.snd := hw
          exact key (X.p.map m₁) (Y.p.map m₂) _ _ _ _ ha hb
            ((prodLift F₁ F₂).obj a).base_eq.symm ((prodLift F₁ F₂).obj b).base_eq.symm
            ((congrArg (· ≫ eqToHom hb) e₁).symm.trans
              (hw'.trans (congrArg (eqToHom ha ≫ ·) e₂))) }
    obtain ⟨φ, hφ⟩ := (prodLift F₁ F₂).toFunctor.map_surjective ν
    refine ⟨φ, FiberProductPoint.Hom.ext ?_ ?_⟩
    · exact (congrArg (fun t ↦ L₁.map (FiberProductPoint.Hom.fst t)) hφ).trans h₁
    · exact (congrArg (fun t ↦ L₂.map (FiberProductPoint.Hom.snd t)) hφ).trans h₂

/-- A pair of points over one algebra is a point of the product. -/
theorem exists_prod_point (x : X.obj) (y : Y.obj) (h : Y.p.obj y = X.p.obj x) :
    ∃ P : (X.prod Y).obj, P.fst = x ∧ P.snd = y :=
  ⟨{ fst := x
     snd := y
     iso := eqToIso h.symm
     isHomLift := IsHomLift.of_fac' (𝟭 _) _ _ rfl h (by
       exact ((Category.id_comp _).trans (Category.id_comp _)).symm) }, rfl, rfl⟩

/-- A morphism of pairs over an identity, from morphisms of the components over identities. -/
theorem exists_prod_hom {P Q : (X.prod Y).obj} {R : CommAlgCat.{u} k} (φ : P.fst ⟶ Q.fst)
    (ψ : P.snd ⟶ Q.snd) [hφ : X.p.IsHomLift (𝟙 R) φ] [hψ : Y.p.IsHomLift (𝟙 R) ψ] :
    ∃ μ : P ⟶ Q, (X.prod Y).p.IsHomLift (𝟙 R) μ ∧ μ.fst = φ ∧ μ.snd = ψ := by
  refine ⟨{ fst := φ, snd := ψ, w := ?_ }, ?_, rfl, rfl⟩
  · change X.p.map φ ≫ Q.iso.hom = P.iso.hom ≫ Y.p.map ψ
    have eP : P.iso.hom = eqToHom _ := prod_iso_hom_eq P
    have eQ : Q.iso.hom = eqToHom _ := prod_iso_hom_eq Q
    rw [IsHomLift.fac' X.p (𝟙 R) φ, IsHomLift.fac' Y.p (𝟙 R) ψ, eP, eQ]
    simp only [Category.id_comp, eqToHom_trans]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  · exact IsHomLift.of_fac' (X.prod Y).p _ _ (IsHomLift.domain_eq X.p (𝟙 R) φ)
      (IsHomLift.codomain_eq X.p (𝟙 R) φ) (IsHomLift.fac' X.p (𝟙 R) φ)

/-- The components of a morphism of pairs over an identity are over it. -/
theorem isHomLift_prod_hom {P Q : (X.prod Y).obj} {R : CommAlgCat.{u} k} (μ : P ⟶ Q)
    [(X.prod Y).p.IsHomLift (𝟙 R) μ] :
    X.p.IsHomLift (𝟙 R) μ.fst ∧ Y.p.IsHomLift (𝟙 R) μ.snd := by
  have hd : X.p.obj P.fst = R := IsHomLift.domain_eq (X.prod Y).p (𝟙 R) μ
  have hc : X.p.obj Q.fst = R := IsHomLift.codomain_eq (X.prod Y).p (𝟙 R) μ
  have hf : X.p.map μ.fst = eqToHom hd ≫ 𝟙 R ≫ eqToHom hc.symm :=
    IsHomLift.fac' (X.prod Y).p (𝟙 R) μ
  have := FiberProductPoint.isHomLift_snd μ
  refine ⟨IsHomLift.of_fac' X.p _ _ hd hc hf, IsHomLift.of_fac' Y.p _ _ (P.base_eq.trans hd)
    (Q.base_eq.trans hc) ?_⟩
  have key : ∀ {A B A' B' : CommAlgCat.{u} k} (p : A' = A) (p' : A = R) (q' : R = B) (q : B = B')
      (r : A' = R) (s : R = B'), eqToHom p ≫ (eqToHom p' ≫ 𝟙 R ≫ eqToHom q') ≫ eqToHom q =
        eqToHom r ≫ 𝟙 R ≫ eqToHom s := by
    intros
    subst_vars
    simp
  exact (IsHomLift.fac' Y.p (X.p.map μ.fst) μ.snd).trans
    ((congrArg (fun t ↦ eqToHom _ ≫ t ≫ eqToHom _) hf).trans (key _ _ _ _ _ _))

variable {F₁ F₂ L₁ L₂}

/-- Following the components of a pair that reaches every point by morphisms that do gives one. -/
theorem ReachesPoints.prodLift_comp (h : ReachesPoints (prodLift F₁ F₂)) (h₁ : ReachesPoints L₁)
    (h₂ : ReachesPoints L₂) : ReachesPoints (prodLift (F₁.comp L₁) (F₂.comp L₂)) := fun P ↦ by
  obtain ⟨x, φ₁, hφ₁⟩ := h₁ P.fst
  obtain ⟨y, φ₂, hφ₂⟩ := h₂ P.snd
  rw [P.base_eq] at hφ₂
  have hx : X.p.obj x = X'.p.obj P.fst :=
    (L₁.w_obj x).symm.trans (IsHomLift.domain_eq X'.p (𝟙 (X'.p.obj P.fst)) φ₁)
  have hy : Y.p.obj y = X'.p.obj P.fst :=
    (L₂.w_obj y).symm.trans (IsHomLift.domain_eq Y'.p (𝟙 (X'.p.obj P.fst)) φ₂)
  obtain ⟨Q, hQ₁, hQ₂⟩ := exists_prod_point x y (hy.trans hx.symm)
  subst hQ₁ hQ₂
  obtain ⟨w, μ, hμ⟩ := h Q
  rw [show (X.prod Y).p.obj Q = X'.p.obj P.fst from hx] at hμ
  obtain ⟨hμ₁, hμ₂⟩ := isHomLift_prod_hom μ (R := X'.p.obj P.fst)
  have hν₁ : X'.p.IsHomLift (𝟙 (X'.p.obj P.fst)) (L₁.map μ.fst ≫ φ₁) :=
    have := (L₁.isHomLift_iff _ _).2 hμ₁
    IsHomLift.comp_lift_id_right' X'.p (𝟙 (X'.p.obj P.fst)) (L₁.map μ.fst) (X'.p.obj P.fst) φ₁
  have hν₂ : Y'.p.IsHomLift (𝟙 (X'.p.obj P.fst)) (L₂.map μ.snd ≫ φ₂) :=
    have := (L₂.isHomLift_iff _ _).2 hμ₂
    IsHomLift.comp_lift_id_right' Y'.p (𝟙 (X'.p.obj P.fst)) (L₂.map μ.snd) (X'.p.obj P.fst) φ₂
  obtain ⟨ν, hν, -, -⟩ := exists_prod_hom (P := (prodLift (F₁.comp L₁) (F₂.comp L₂)).obj w)
    (Q := P) (R := X'.p.obj P.fst) (L₁.map μ.fst ≫ φ₁) (L₂.map μ.snd ≫ φ₂) (hφ := hν₁) (hψ := hν₂)
  exact ⟨w, ν, hν⟩

end ClassicalPrestack

end LanglandsTheory.BunPicard
