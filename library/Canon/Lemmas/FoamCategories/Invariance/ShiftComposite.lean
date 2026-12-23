/-
Quantum shifts and horizontal composites in gl_m without unbounded weights.
-/
import Canon.Lemmas.FoamCategories.Invariance.Exchange
import Canon.Lemmas.FoamCategories.Invariance.KilledGl

/-!
# Opposite shifts of the factors of a composite

If the quantum shifts `a`, `b` add up to zero, the composite of the two shifted 1-morphisms is
the composite of the unshifted ones, naturally in both.

## Main results

* `FoamCat.killedShiftFunctor`: the quantum shift.
* `FoamCat.killedUnshiftIso`: the natural isomorphism of bifunctors.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory KacMoody Idempotents

noncomputable section

namespace FoamCat

section Graded

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [Grading B] {a b : Shifted B}

/-- Matrices of homogeneous 2-morphisms with the same entries are equal. -/
theorem shiftedMat_hom_ext {M N : Mat_ (a ⟶ b)} {f g : M ⟶ N}
    (h : ∀ p q, (f p q).1 = (g p q).1) : f = g :=
  Mat_.hom_ext _ _ fun p q => Subtype.ext (h p q)

/-- The entries of a composite of matrices of homogeneous 2-morphisms. -/
theorem shiftedMat_comp_val {M N L : Mat_ (a ⟶ b)} (f : M ⟶ N) (g : N ⟶ L) (p : M.ι) (q : L.ι) :
    ((f ≫ g) p q).1 = ∑ r, (f p r).1 ≫ (g r q).1 := by
  rw [Mat_.comp_apply]
  exact map_sum (AddSubgroup.subtype _) _ _

/-- The entries of a composite of three matrices of homogeneous 2-morphisms. -/
theorem shiftedMat_comp₃_val {M N L K : Mat_ (a ⟶ b)} (f : M ⟶ N) (g : N ⟶ L) (h : L ⟶ K)
    (p : M.ι) (q : K.ι) :
    ((f ≫ g ≫ h) p q).1 = ∑ r, (f p r).1 ≫ ∑ s, (g r s).1 ≫ (h s q).1 := by
  simp only [shiftedMat_comp_val]

/-- The translation of formal sums and images of idempotents. -/
abbrev translationKar (a b : Shifted B) (t : ℤ) :
    Karoubi (Mat_ (a ⟶ b)) ⥤ Karoubi (Mat_ (a ⟶ b)) :=
  (functorExtension₂ (Mat_ (a ⟶ b)) (Mat_ (a ⟶ b))).obj (Shifted.translation a b t).mapMat_

variable {c : Shifted B} {s t : ℤ}

/-- Composites with the idempotent of a composite. -/
theorem matCompMap_idem_comp {P P' : Karoubi (Mat_ (a ⟶ b))}
    {Q Q' : Karoubi (Mat_ (b ⟶ c))} (η : P ⟶ P') (θ : Q ⟶ Q') :
    matCompMap P.p Q.p ≫ matCompMap η.f θ.f = matCompMap η.f θ.f ∧
      matCompMap η.f θ.f ≫ matCompMap P'.p Q'.p = matCompMap η.f θ.f :=
  ⟨by rw [← matCompMap_comp, Karoubi.p_comp, Karoubi.p_comp],
    by rw [← matCompMap_comp, Karoubi.comp_p, Karoubi.comp_p]⟩

/-- Translations by opposite integers cancel in composites. -/
theorem shift_add_shift (hst : s + t = 0) (x y : ℤ) : x + s + (y + t) = x + y := by omega

/-- The idempotent of a composite as a map from the composite of the translates. -/
def unshiftMat (hst : s + t = 0) (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    matComp ((translationKar a b s).obj P).X ((translationKar b c t).obj Q).X ⟶
      matComp P.X Q.X :=
  fun p q => ⟨(matCompMap P.p Q.p p q).1, Grading.mem_of_eq
    (congrArg (· - _) (shift_add_shift hst _ _)).symm (matCompMap P.p Q.p p q).2⟩

/-- The idempotent of a composite as a map to the composite of the translates. -/
def reshiftMat (hst : s + t = 0) (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    matComp P.X Q.X ⟶
      matComp ((translationKar a b s).obj P).X ((translationKar b c t).obj Q).X :=
  fun p q => ⟨(matCompMap P.p Q.p p q).1, Grading.mem_of_eq
    (congrArg (_ - ·) (shift_add_shift hst _ _)).symm (matCompMap P.p Q.p p q).2⟩

/-- Translations by opposite integers cancel in composites, up to isomorphism. -/
def unshiftIso (hst : s + t = 0) (P : Karoubi (Mat_ (a ⟶ b))) (Q : Karoubi (Mat_ (b ⟶ c))) :
    karComp ((translationKar a b s).obj P) ((translationKar b c t).obj Q) ≅ karComp P Q where
  hom := ⟨unshiftMat hst P Q, shiftedMat_hom_ext fun p q => by
    have := congrArg (fun f => (f p q).1) (show matCompMap P.p Q.p ≫ matCompMap P.p Q.p ≫
      matCompMap P.p Q.p = matCompMap P.p Q.p by
        rw [← matCompMap_comp, ← matCompMap_comp, P.idem, P.idem, Q.idem, Q.idem])
    exact (shiftedMat_comp₃_val _ _ _ p q).trans
      ((shiftedMat_comp₃_val (matCompMap P.p Q.p) (matCompMap P.p Q.p) (matCompMap P.p Q.p)
        p q).symm.trans this)⟩
  inv := ⟨reshiftMat hst P Q, shiftedMat_hom_ext fun p q => by
    have := congrArg (fun f => (f p q).1) (show matCompMap P.p Q.p ≫ matCompMap P.p Q.p ≫
      matCompMap P.p Q.p = matCompMap P.p Q.p by
        rw [← matCompMap_comp, ← matCompMap_comp, P.idem, P.idem, Q.idem, Q.idem])
    exact (shiftedMat_comp₃_val _ _ _ p q).trans
      ((shiftedMat_comp₃_val (matCompMap P.p Q.p) (matCompMap P.p Q.p) (matCompMap P.p Q.p)
        p q).symm.trans this)⟩
  hom_inv_id := Karoubi.hom_ext _ _ <| shiftedMat_hom_ext fun p q => by
    have := congrArg (fun f => (f p q).1) (matCompMap_idem_comp (𝟙 P) (𝟙 Q)).1
    exact (shiftedMat_comp_val _ _ p q).trans
      ((shiftedMat_comp_val (matCompMap P.p Q.p) (matCompMap P.p Q.p) p q).symm.trans this)
  inv_hom_id := Karoubi.hom_ext _ _ <| shiftedMat_hom_ext fun p q => by
    have := congrArg (fun f => (f p q).1) (matCompMap_idem_comp (𝟙 P) (𝟙 Q)).1
    exact (shiftedMat_comp_val _ _ p q).trans
      ((shiftedMat_comp_val (matCompMap P.p Q.p) (matCompMap P.p Q.p) p q).symm.trans this)

/-- The cancellation of opposite translations is natural. -/
theorem unshiftIso_natural (hst : s + t = 0) {P P' : Karoubi (Mat_ (a ⟶ b))}
    {Q Q' : Karoubi (Mat_ (b ⟶ c))} (η : P ⟶ P') (θ : Q ⟶ Q') :
    karCompMap ((translationKar a b s).map η) ((translationKar b c t).map θ) ≫
        (unshiftIso hst P' Q').hom = (unshiftIso hst P Q).hom ≫ karCompMap η θ :=
  Karoubi.hom_ext _ _ <| shiftedMat_hom_ext fun p q => by
    have h := matCompMap_idem_comp η θ
    have := congrArg (fun f => (f p q).1) (h.2.trans h.1.symm)
    have e₁ := shiftedMat_comp_val (matCompMap ((translationKar a b s).map η).f
      ((translationKar b c t).map θ).f) (unshiftMat hst P' Q') p q
    have e₂ := shiftedMat_comp_val (unshiftMat hst P Q) (matCompMap η.f θ.f) p q
    have e₃ := shiftedMat_comp_val (matCompMap η.f θ.f) (matCompMap P'.p Q'.p) p q
    have e₄ := shiftedMat_comp_val (matCompMap P.p Q.p) (matCompMap η.f θ.f) p q
    exact e₁.trans (e₃.symm.trans (this.trans (e₄.trans e₂.symm)))

end Graded

variable {k : Type u} [Field k] {n m : ℕ}

variable (n) in
/-- The quantum shift modulo the unbounded weights. -/
def killedShiftFunctor (lam mu : Fin m → ℤ) (t : ℤ) :
    (killedWeight (k := k) n lam ⟶ killedWeight n mu) ⥤
      (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
  (killedShift (k := k) (α := glRoot m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot)
    (Q := glQ k m) (c := glBubble k m) (C := QuantumGroup.glCartan m)
    (hα := fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (hQ0 := fun i => by simp [glQ]) (hQ := glQ_isWeightedHomogeneous k)
    {nu | ¬ IsBounded n nu} lam mu t :)

variable {lam mu nu : Fin m → ℤ} {a b : ℤ}

/-- Opposite shifts cancel in composites of the completed 2-category. -/
def glUnshiftIso (hab : a + b = 0) (P : GlCompletedHom (k := k) lam mu)
    (Q : GlCompletedHom (k := k) mu nu) :
    karoubiHComp ((glShift lam mu a).obj P) ((glShift mu nu b).obj Q) ≅ karoubiHComp P Q where
  hom := ⟨(unshiftIso (B := CategorifiedGl.Diagrams k m) hab P Q).hom.f,
    (congrArg₂ (fun x y => x ≫ _ ≫ y) (hcomp₂_eq_matCompMap _ _) (hcomp₂_eq_matCompMap _ _)).trans
      (unshiftIso (B := CategorifiedGl.Diagrams k m) hab P Q).hom.comm⟩
  inv := ⟨(unshiftIso (B := CategorifiedGl.Diagrams k m) hab P Q).inv.f,
    (congrArg₂ (fun x y => x ≫ _ ≫ y) (hcomp₂_eq_matCompMap _ _) (hcomp₂_eq_matCompMap _ _)).trans
      (unshiftIso (B := CategorifiedGl.Diagrams k m) hab P Q).inv.comm⟩
  hom_inv_id := Karoubi.hom_ext _ _
    ((congrArg Karoubi.Hom.f
      (unshiftIso (B := CategorifiedGl.Diagrams k m) hab P Q).hom_inv_id).trans
      (hcomp₂_eq_matCompMap _ _).symm)
  inv_hom_id := Karoubi.hom_ext _ _
    ((congrArg Karoubi.Hom.f
      (unshiftIso (B := CategorifiedGl.Diagrams k m) hab P Q).inv_hom_id).trans
      (hcomp₂_eq_matCompMap _ _).symm)

/-- The cancellation of opposite shifts is natural in the completed 2-category. -/
theorem glUnshiftIso_natural (hab : a + b = 0) {P P' : GlCompletedHom (k := k) lam mu}
    {Q Q' : GlCompletedHom (k := k) mu nu} (η : P ⟶ P') (θ : Q ⟶ Q') :
    hcomp₂ ((glShift lam mu a).map η).f ((glShift mu nu b).map θ).f ≫
        (glUnshiftIso hab P' Q').hom.f = (glUnshiftIso hab P Q).hom.f ≫ hcomp₂ η.f θ.f :=
  (congrArg (· ≫ _) (hcomp₂_eq_matCompMap _ _)).trans
    ((congrArg Karoubi.Hom.f (unshiftIso_natural (B := CategorifiedGl.Diagrams k m) hab η θ)).trans
      (congrArg (_ ≫ ·) (hcomp₂_eq_matCompMap _ _).symm))

/-- Naturality of the cancellation of opposite shifts in the first factor. -/
theorem glUnshiftIso_natural_left (hab : a + b = 0) {P P' : GlCompletedHom (k := k) lam mu}
    (Q : GlCompletedHom (k := k) mu nu) (η : P ⟶ P') :
    hcomp₂ ((glShift lam mu a).map η).f ((glShift mu nu b).obj Q).p ≫
        (glUnshiftIso hab P' Q).hom.f = (glUnshiftIso hab P Q).hom.f ≫ hcomp₂ η.f Q.p := by
  have e : ((glShift mu nu b).map (𝟙 Q)).f = ((glShift mu nu b).obj Q).p :=
    congrArg Karoubi.Hom.f ((glShift mu nu b).map_id Q)
  rw [← e]
  exact glUnshiftIso_natural hab η (𝟙 Q)

/-- Naturality of the cancellation of opposite shifts in the second factor. -/
theorem glUnshiftIso_natural_right (hab : a + b = 0) (P : GlCompletedHom (k := k) lam mu)
    {Q Q' : GlCompletedHom (k := k) mu nu} (θ : Q ⟶ Q') :
    hcomp₂ ((glShift lam mu a).obj P).p ((glShift mu nu b).map θ).f ≫
        (glUnshiftIso hab P Q').hom.f = (glUnshiftIso hab P Q).hom.f ≫ hcomp₂ P.p θ.f := by
  have e : ((glShift lam mu a).map (𝟙 P)).f = ((glShift lam mu a).obj P).p :=
    congrArg Karoubi.Hom.f ((glShift lam mu a).map_id P)
  rw [← e]
  exact glUnshiftIso_natural hab (𝟙 P) θ

/-- The quantum shifts are additive. -/
instance killedShiftFunctor_additive (lam mu : Fin m → ℤ) (t : ℤ) :
    (killedShiftFunctor (k := k) n lam mu t).Additive := by
  delta killedShiftFunctor
  exact killedShift_additive (k := k) _ lam mu t

/-- Opposite shifts cancel in composites with a given 1-morphism, naturally. -/
def killedUnshiftObjIso {lam mu : Fin m → ℤ} (nu : Fin m → ℤ) (hab : a + b = 0)
    (P : killedWeight (k := k) n lam ⟶ killedWeight n mu) :
    (restrictBifunctor (killedShiftFunctor n lam mu a) (killedShiftFunctor n mu nu b)
        (precomposing (killedWeight n lam) (killedWeight n mu) (killedWeight n nu))).obj P ≅
      (precomposing (killedWeight (k := k) n lam) (killedWeight n mu) (killedWeight n nu)).obj P :=
  NatIso.ofComponents
    (fun Q => (toKilled n lam nu).mapIso (glUnshiftIso hab P.as Q.as))
    (by
      intro Q Q' θ
      obtain ⟨θ, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = θ :=
        (objectQuotientFunctor _).map_surjective θ
      exact ((toKilled n lam nu).map_comp _ _).symm.trans ((congrArg (toKilled n lam nu).map
        (Karoubi.hom_ext _ _ (glUnshiftIso_natural_right hab P.as θ))).trans
          ((toKilled n lam nu).map_comp _ _)))

/-- Opposite shifts cancel naturally in the first factor. -/
theorem killedUnshiftObjIso_natural {lam mu : Fin m → ℤ} (nu : Fin m → ℤ) (hab : a + b = 0)
    {P P' : killedWeight (k := k) n lam ⟶ killedWeight n mu} (η : P ⟶ P') :
    (restrictBifunctor (killedShiftFunctor n lam mu a) (killedShiftFunctor n mu nu b)
        (precomposing (killedWeight n lam) (killedWeight n mu) (killedWeight n nu))).map η ≫
        (killedUnshiftObjIso nu hab P').hom =
      (killedUnshiftObjIso nu hab P).hom ≫
        (precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
          (killedWeight n nu)).map η := by
  obtain ⟨η, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = η :=
    (objectQuotientFunctor _).map_surjective η
  refine NatTrans.ext (funext fun Q => ?_)
  exact ((toKilled n lam nu).map_comp _ _).symm.trans ((congrArg (toKilled n lam nu).map
    (Karoubi.hom_ext _ _ (glUnshiftIso_natural_left hab Q.as η))).trans
      ((toKilled n lam nu).map_comp _ _))

/-- **Opposite shifts cancel in composites**, as an isomorphism of bifunctors. -/
def killedUnshiftIso (lam mu nu : Fin m → ℤ) (hab : a + b = 0) :
    restrictBifunctor (killedShiftFunctor (k := k) n lam mu a) (killedShiftFunctor n mu nu b)
        (precomposing (killedWeight n lam) (killedWeight n mu) (killedWeight n nu)) ≅
      precomposing (killedWeight (k := k) n lam) (killedWeight n mu) (killedWeight n nu) :=
  NatIso.ofComponents (killedUnshiftObjIso nu hab) (killedUnshiftObjIso_natural nu hab)

end FoamCat

end
