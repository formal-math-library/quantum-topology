import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.LocallyTrivialSquare
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FibreSections

/-!
# Torsors along a diagram with an initial vertex

The torsors over the value of an algebra at an initial vertex of a diagram push to diagrams of
torsors over the whole of it.  On a part of the diagram made of two vertices over a common one
they are all the diagrams of torsors, once each, when the initial value is the fibre product of the
values at the three vertices, thickened on the first side and sectioned on the second.

## Main definitions

* `LanglandsSpectral.initialTorsors`: the pushed torsors.

## Main results

* `LanglandsSpectral.isEquivalence_curried_initialTorsors`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits HopfAlgebra

namespace LanglandsSpectral

open DerivedGeometry DerivedGeometry.LocallyTrivialTorsor LocallyTrivialTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J'] {q : J ⥤ CommAlgCat.{u} k} {j₀ : J}
  (hj : IsInitial j₀) (R : CommAlgCat.{u} k)

variable (H) in
/-- The torsors over the initial value. -/
abbrev InitialFamily (q : J ⥤ CommAlgCat.{u} k) (j₀ : J) (R : CommAlgCat.{u} k) : Type (u + 1) :=
  (forget k H).Fiber ((valuesAt q R).obj j₀)

/-- The algebra of each of them. -/
abbrev initialAlgebra (q : J ⥤ CommAlgCat.{u} k) (j₀ : J) (R : CommAlgCat.{u} k) :
    InitialFamily H q j₀ R ⥤ CommAlgCat.{u} k :=
  (Functor.const (InitialFamily H q j₀ R)).obj R

/-- The restrictions of the initial value. -/
def initialValues :
    (CategoryTheory.Prod.fst (InitialFamily H q j₀ R) J ⋙ Functor.Fiber.fiberInclusion) ⋙
        forget k H ⟶
      (initialAlgebra (H := H) q j₀ R).prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) where
  app x := eqToHom x.1.2 ≫ (valuesAt q R).map (hj.to x.2)
  naturality := by
    rintro ⟨c, j⟩ ⟨c', j'⟩ ⟨g, f⟩
    have := g.2
    have key : ∀ {A A' B P P' : CommAlgCat.{u} k} (e : A ⟶ A') (h : A = B) (h' : A' = B)
        (_ : e = eqToHom h ≫ 𝟙 B ≫ eqToHom h'.symm) (x : B ⟶ P) (z : P ⟶ P') (y : B ⟶ P')
        (_ : x ≫ z = y), e ≫ eqToHom h' ≫ y = (eqToHom h ≫ x) ≫ z := by
      rintro A A' B P P' e rfl rfl rfl x z y rfl
      simp
    exact key g.1.base c.2 c'.2
      (IsHomLift.fac' (forget k H) (𝟙 ((valuesAt q R).obj j₀)) g.1) _ _ _
      (((valuesAt q R).map_comp _ _).symm.trans (congrArg _ (hj.hom_ext _ _)))

/-- **The torsors pushed from the initial vertex.** -/
def initialTorsors : InitialFamily H q j₀ R × J ⥤ LocallyTrivialTorsor k H :=
  pushDiagram (CategoryTheory.Prod.fst (InitialFamily H q j₀ R) J ⋙ Functor.Fiber.fiberInclusion)
    (initialValues (H := H) (q := q) hj R)

/-- A map of torsors over the initial value lies over the identities. -/
theorem initialTorsors_map_base {c c' : InitialFamily H q j₀ R} (g : c ⟶ c') (v : J) :
    ((initialTorsors hj R).map ((g, 𝟙 v) : (c, v) ⟶ (c', v))).base =
      𝟙 ((valuesAt q R).obj v) :=
  (congrArg (fun i : q.obj v ⟶ q.obj v => (MonoidalCategory.tensor (CommAlgCat.{u} k)).map
    (X := (R, q.obj v)) (Y := (R, q.obj v)) (𝟙 R, i)) (q.map_id v)).trans
      ((MonoidalCategory.tensor (CommAlgCat.{u} k)).map_id (R, q.obj v))

variable {G : J' ⥤ J} {q' : J' ⥤ CommAlgCat.{u} k} (hG : G ⋙ q = q')

include hG in
/-- Their restrictions lie over the tensor products. -/
theorem initialTorsors_restrict_forget :
    ((𝟭 (InitialFamily H q j₀ R)).prod G ⋙ initialTorsors hj R) ⋙ forget k H =
      (initialAlgebra (H := H) q j₀ R).prod q' ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k) :=
  hG ▸ rfl

/-- **Two vertices over a common one carry all the diagrams of torsors.** -/
theorem isEquivalence_curried_initialTorsors [Algebra.Smooth k H] {a b m : J'} (ha : a ⟶ m)
    (hb : b ⟶ m) (hcov : ∀ w, Nonempty (a ⟶ w) ∨ Nonempty (b ⟶ w))
    (hm : ∀ w, Nonempty (a ⟶ w) → Nonempty (b ⟶ w) → Nonempty (m ⟶ w))
    [Quiver.IsThin J']
    (hinj : ∀ x y, ((valuesAt q R).map (hj.to (G.obj a))).hom x =
        ((valuesAt q R).map (hj.to (G.obj a))).hom y →
      ((valuesAt q R).map (hj.to (G.obj b))).hom x = ((valuesAt q R).map (hj.to (G.obj b))).hom y →
      x = y)
    (hglue : ∀ x₁ x₂, ((valuesAt q R).map (G.map ha)).hom x₁ =
        ((valuesAt q R).map (G.map hb)).hom x₂ → ∃ x,
      ((valuesAt q R).map (hj.to (G.obj a))).hom x = x₁ ∧
        ((valuesAt q R).map (hj.to (G.obj b))).hom x = x₂)
    (hsec : ∃ σ : (valuesAt q R).obj (G.obj b) ⟶ (valuesAt q R).obj j₀,
      σ ≫ (valuesAt q R).map (hj.to (G.obj b)) = 𝟙 _)
    (hsurj : Function.Surjective ((valuesAt q R).map (G.map ha)).hom)
    (hker : IsNilpotent (RingHom.ker ((valuesAt q R).map (G.map ha)).hom.toRingHom)) :
    (TorsorValues.curried (torsorsAt_forget (initialAlgebra (H := H) q j₀ R) q'
      (initialTorsors_restrict_forget hj R hG) R (𝟭 (InitialFamily H q j₀ R)) rfl)).IsEquivalence :=
    by
  subst hG
  let Φ := initialTorsors (H := H) (q := q) hj R
  let res : ∀ (c : InitialFamily H q j₀ R) (j : J), c.1 ⟶ Φ.obj (c, j) := fun c j =>
    pushHom c.1 ((initialValues (H := H) (q := q) hj R).app (c, j))
  let β : ∀ (c : InitialFamily H q j₀ R) (j : J), c.1.base ⟶ (valuesAt q R).obj j := fun c j =>
    (initialValues (H := H) (q := q) hj R).app (c, j)
  have res_map : ∀ (c : InitialFamily H q j₀ R) {j j' : J} (f : j ⟶ j'),
      res c j ≫ Φ.map ((𝟙 c, f) : (c, j) ⟶ (c, j')) = res c j' := fun c j j' f =>
    (pushHom_pushMap _ _ _).trans (Category.id_comp _)
  have map_res : ∀ {c c' : InitialFamily H q j₀ R} (g : c ⟶ c') (j : J),
      res c j ≫ Φ.map ((g, 𝟙 j) : (c, j) ⟶ (c', j)) = g.1 ≫ res c' j := fun g j =>
    pushHom_pushMap _ _ _
  have base_id : ∀ {c c' : InitialFamily H q j₀ R} (g : c ⟶ c'),
      g.1.base = eqToHom (c.2.trans c'.2.symm) := fun {c c'} g => by
    have := g.2
    rw [show g.1.base = _ from IsHomLift.fac' (forget k H) (𝟙 ((valuesAt q R).obj j₀)) g.1,
      Category.id_comp, eqToHom_trans]
  have hinj' : ∀ (c : InitialFamily H q j₀ R) x y, (res c (G.obj a)).base.hom x =
      (res c (G.obj a)).base.hom y → (res c (G.obj b)).base.hom x =
        (res c (G.obj b)).base.hom y → x = y := by
    rintro ⟨c, hc⟩ x y h₁ h₂
    have hi : Function.Injective (eqToHom hc : c.base ⟶ _).hom :=
      Function.LeftInverse.injective (g := (eqToHom hc.symm : _ ⟶ c.base).hom) fun z =>
        DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (eqToHom_trans hc hc.symm)) z
    exact hi (hinj _ _ h₁ h₂)
  have hglue' : ∀ (c : InitialFamily H q j₀ R) x₁ x₂,
      (Φ.map ((𝟙 c, G.map ha) : (c, G.obj a) ⟶ (c, G.obj m))).base.hom x₁ =
        (Φ.map ((𝟙 c, G.map hb) : (c, G.obj b) ⟶ (c, G.obj m))).base.hom x₂ →
      ∃ x, (res c (G.obj a)).base.hom x = x₁ ∧ (res c (G.obj b)).base.hom x = x₂ := by
    rintro ⟨c, hc⟩ x₁ x₂ h
    obtain ⟨x, h₁, h₂⟩ := hglue x₁ x₂ h
    refine ⟨(eqToHom hc.symm : _ ⟶ c.base).hom x, ?_, ?_⟩
    · exact (congrArg ((valuesAt q R).map (hj.to (G.obj a))).hom (DFunLike.congr_fun
        (congrArg CommAlgCat.Hom.hom (eqToHom_trans hc.symm hc)) x)).trans h₁
    · exact (congrArg ((valuesAt q R).map (hj.to (G.obj b))).hom (DFunLike.congr_fun
        (congrArg CommAlgCat.Hom.hom (eqToHom_trans hc.symm hc)) x)).trans h₂
  -- maps out of the sources are determined at the two vertices
  have hsq : ∀ c : InitialFamily H q j₀ R,
      res c (G.obj a) ≫ Φ.map ((𝟙 c, G.map ha) : (c, G.obj a) ⟶ (c, G.obj m)) =
        res c (G.obj b) ≫ Φ.map ((𝟙 c, G.map hb) : (c, G.obj b) ⟶ (c, G.obj m)) := fun c =>
    (res_map c _).trans (res_map c _).symm
  refine TorsorValues.isEquivalence_curried _ (fun {c c'} g g' h => ?_) (fun {c c'} θ hθ => ?_)
    fun S hS => ?_
  · refine Functor.Fiber.hom_ext ?_
    have e : ∀ w, g.1 ≫ res c' (G.obj w) = g'.1 ≫ res c' (G.obj w) := fun w =>
      (map_res g _).symm.trans ((congrArg (res c (G.obj w) ≫ ·) (by
        have := h w
        simp only [Functor.curry_obj_map_app, Functor.comp_map] at this
        exact (congrArg (fun i => Φ.map ((g, i) : (c, G.obj w) ⟶ (c', G.obj w)))
          (G.map_id w).symm).trans (this.trans (congrArg
            (fun i => Φ.map ((g', i) : (c, G.obj w) ⟶ (c', G.obj w))) (G.map_id w))))).trans
              (map_res g' _))
    exact (existsUnique_hom_of_square (res c' (G.obj a)) (res c' (G.obj b)) _ _ (hsq c')
      (hinj' c') (hglue' c') g.1.base (g.1 ≫ res c' (G.obj a)) (g.1 ≫ res c' (G.obj b)) rfl rfl
      (by rw [Category.assoc, Category.assoc, hsq c'])).unique ⟨rfl, rfl, rfl⟩
      ⟨(base_id g').trans (base_id g).symm, (e a).symm, (e b).symm⟩
  · let θ' : ∀ w, Φ.obj (c, G.obj w) ⟶ Φ.obj (c', G.obj w) := θ.app
    have hnat : ∀ {w w' : J'} (f : w ⟶ w'),
        Φ.map ((𝟙 c, G.map f) : (c, G.obj w) ⟶ (c, G.obj w')) ≫ θ' w' =
          θ' w ≫ Φ.map ((𝟙 c', G.map f) : (c', G.obj w) ⟶ (c', G.obj w')) :=
      fun f => θ.naturality f
    have hθ' : ∀ w, (θ' w).base = 𝟙 _ := fun w => (hθ w).trans (eqToHom_refl _ _)
    let χ : c.1.base ⟶ c'.1.base := eqToHom (c.2.trans c'.2.symm)
    have hχ : ∀ w, χ ≫ (res c' (G.obj w)).base = (res c (G.obj w) ≫ θ' w).base := fun w => by
      change χ ≫ β c' (G.obj w) = β c (G.obj w) ≫ (θ' w).base
      rw [hθ']
      exact (eqToHom_trans_assoc _ _ _).trans (Category.comp_id _).symm
    obtain ⟨g, ⟨hgb, hga, hgb'⟩, -⟩ := existsUnique_hom_of_square (res c' (G.obj a))
      (res c' (G.obj b)) _ _ (hsq c') (hinj' c') (hglue' c') χ (res c (G.obj a) ≫ θ' a)
      (res c (G.obj b) ≫ θ' b) (hχ a) (hχ b) (by
        rw [Category.assoc, Category.assoc, ← hnat ha, ← hnat hb, reassoc_of% (hsq c)])
    have hlift : Functor.IsHomLift (forget k H) (𝟙 ((valuesAt q R).obj j₀)) g :=
      IsHomLift.of_fac' _ _ _ c.2 c'.2 (hgb.trans ((congrArg (eqToHom c.2 ≫ ·)
        (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)
    refine ⟨⟨g, hlift⟩, NatTrans.ext (funext fun w => ?_)⟩
    have hat : ∀ v, g ≫ res c' (G.obj v) = res c (G.obj v) ≫ θ' v →
        Φ.map (((⟨g, hlift⟩ : c ⟶ c'), 𝟙 (G.obj v)) : (c, G.obj v) ⟶ (c', G.obj v)) = θ' v :=
      fun v hv => hom_ext_of_comp (res c (G.obj v))
        ((initialTorsors_map_base hj R _ _).trans (hθ' v).symm)
        ((map_res _ _).trans hv)
    have hw : g ≫ res c' (G.obj w) = res c (G.obj w) ≫ θ' w := by
      rcases hcov w with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · rw [← res_map c' (G.map f), reassoc_of% hga, ← hnat, reassoc_of% (res_map c (G.map f))]
      · rw [← res_map c' (G.map f), reassoc_of% hgb', ← hnat, reassoc_of% (res_map c (G.map f))]
    exact (congrArg (fun i => Φ.map (((⟨g, hlift⟩ : c ⟶ c'), i) :
      (c, G.obj w) ⟶ (c', G.obj w))) (G.map_id w)).trans (hat w hw)
  · have hSo : ∀ w, (S.obj w).base = (valuesAt q R).obj (G.obj w) := Functor.congr_obj hS
    have hSm : ∀ {w w' : J'} (f : w ⟶ w'), (S.map f).base =
        eqToHom (hSo w) ≫ (valuesAt q R).map (G.map f) ≫ eqToHom (hSo w').symm :=
      fun f => Functor.congr_hom hS f
    obtain ⟨σ, hσ⟩ := hsec
    have hsurj' : Function.Surjective (S.map ha).base.hom ∧
        IsNilpotent (RingHom.ker (S.map ha).base.hom.toRingHom) := by
      rw [hSm ha]
      generalize hSo a = ea, (hSo m).symm = em
      revert ea em
      generalize (S.obj a).base = A, (S.obj m).base = M
      rintro rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact ⟨hsurj, hker⟩
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := exists_hom_of_square (S.map ha) (S.map hb)
      ((valuesAt q R).map (hj.to (G.obj a)) ≫ eqToHom (hSo a).symm)
      ((valuesAt q R).map (hj.to (G.obj b)) ≫ eqToHom (hSo b).symm)
      (by
        rw [hSm, hSm, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc,
          eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, ← Category.assoc,
          ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          hj.hom_ext (hj.to (G.obj a) ≫ G.map ha) (hj.to (G.obj b) ≫ G.map hb)])
      (eqToHom (hSo b) ≫ σ) (by
        rw [Category.assoc, ← Category.assoc σ, hσ, Category.id_comp, eqToHom_trans, eqToHom_refl])
      hsurj'.1 hsurj'.2
    let c : InitialFamily H q j₀ R := Functor.Fiber.mk (p := forget k H)
      (a := pushObj (S.obj b) (eqToHom (hSo b) ≫ σ)) rfl
    -- the cone under the glued torsor
    have hρ : ∀ w, ∃ ρ : c.1 ⟶ S.obj w,
        ρ.base = (valuesAt q R).map (hj.to (G.obj w)) ≫ eqToHom (hSo w).symm ∧
          (∀ f : a ⟶ w, r₁ ≫ S.map f = ρ) ∧ ∀ f : b ⟶ w, r₂ ≫ S.map f = ρ := by
      have hb₀ : ∀ {v w : J'} (f : v ⟶ w) (r : c.1 ⟶ S.obj v),
          r.base = (valuesAt q R).map (hj.to (G.obj v)) ≫ eqToHom (hSo v).symm →
          (r ≫ S.map f).base = (valuesAt q R).map (hj.to (G.obj w)) ≫ eqToHom (hSo w).symm := by
        intro v w f r hr'
        have key : ∀ {A P Q P' Q' : CommAlgCat.{u} k} (r₀ : A ⟶ Q) (s₀ : Q ⟶ Q') (x : A ⟶ P)
            (y : P ⟶ P') (z : A ⟶ P') (e : Q = P) (e' : Q' = P'),
            r₀ = x ≫ eqToHom e.symm → s₀ = eqToHom e ≫ y ≫ eqToHom e'.symm → x ≫ y = z →
              r₀ ≫ s₀ = z ≫ eqToHom e'.symm := by
          rintro A P Q P' Q' r₀ s₀ x y z rfl rfl rfl rfl rfl
          simp
        exact key r.base (S.map f).base _ _ _ (hSo v) (hSo w) hr' (hSm f)
          (((valuesAt q R).map_comp _ _).symm.trans (congrArg _ (hj.hom_ext _ _)))
      have hag : ∀ {w : J'} (f : a ⟶ w) (f' : b ⟶ w), r₁ ≫ S.map f = r₂ ≫ S.map f' :=
        fun {w} f f' => by
          obtain ⟨e⟩ := hm w ⟨f⟩ ⟨f'⟩
          rw [Subsingleton.elim f (ha ≫ e), Subsingleton.elim f' (hb ≫ e), S.map_comp, S.map_comp,
            reassoc_of% hr]
      intro w
      rcases hcov w with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact ⟨r₁ ≫ S.map f, hb₀ f r₁ hr₁,
          fun f' => congrArg (r₁ ≫ S.map ·) (Subsingleton.elim _ _), fun f' => (hag f f').symm⟩
      · exact ⟨r₂ ≫ S.map f, hb₀ f r₂ hr₂, fun f' => hag f' f,
          fun f' => congrArg (r₂ ≫ S.map ·) (Subsingleton.elim _ _)⟩
    choose ρ hρb hρ₁ hρ₂ using hρ
    have hρn : ∀ {w w' : J'} (f : w ⟶ w'), ρ w ≫ S.map f = ρ w' := by
      intro w w' f
      rcases hcov w with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · rw [← hρ₁ w e]
        exact (Category.assoc _ _ _).trans
          ((congrArg (r₁ ≫ ·) (S.map_comp _ _).symm).trans (hρ₁ w' (e ≫ f)))
      · rw [← hρ₂ w e]
        exact (Category.assoc _ _ _).trans
          ((congrArg (r₂ ≫ ·) (S.map_comp _ _).symm).trans (hρ₂ w' (e ≫ f)))
    have hη : ∀ w, ∃ e : Φ.obj (c, G.obj w) ⟶ S.obj w,
        e.base = eqToHom (hSo w).symm ∧ res c (G.obj w) ≫ e = ρ w := fun w =>
      exists_hom_comp_eq _ _ _ ((congrArg (· ≫ eqToHom (hSo w).symm)
        (show β c (G.obj w) = _ from Category.id_comp _)).trans (hρb w).symm)
    choose e heb he using hη
    have : ∀ w, IsIso (e w) := fun w =>
      have : IsIso (e w).base := ⟨eqToHom (hSo w),
        (congrArg (· ≫ eqToHom (hSo w)) (heb w)).trans (eqToHom_trans _ _),
        (congrArg (eqToHom (hSo w) ≫ ·) (heb w)).trans (eqToHom_trans _ _)⟩
      isIso_of_isIso_base (e w)
    refine ⟨c, NatIso.ofComponents (fun w => asIso (e w)) fun {w w'} f => ?_,
      fun w => heb w⟩
    refine hom_ext_of_comp (res c (G.obj w)) ?_ ?_
    · have key : ∀ {P Q P' Q' : CommAlgCat.{u} k} (y : P ⟶ P') (e₁ : P ⟶ Q) (e₂ : P' ⟶ Q')
          (s₀ : Q ⟶ Q') (h : Q = P) (h' : Q' = P'), e₁ = eqToHom h.symm → e₂ = eqToHom h'.symm →
            s₀ = eqToHom h ≫ y ≫ eqToHom h'.symm → y ≫ e₂ = e₁ ≫ s₀ := by
        rintro P Q P' Q' y e₁ e₂ s₀ rfl rfl rfl rfl rfl
        simp
      exact key ((valuesAt q R).map (G.map f)) (e w).base (e w').base (S.map f).base (hSo w)
        (hSo w') (heb w) (heb w') (hSm f)
    · change res c (G.obj w) ≫ Φ.map ((𝟙 c, G.map f) : (c, G.obj w) ⟶ (c, G.obj w')) ≫ e w' =
        res c (G.obj w) ≫ e w ≫ S.map f
      rw [reassoc_of% (res_map c (G.map f)), he, reassoc_of% (he w), hρn]

end LanglandsSpectral

end
