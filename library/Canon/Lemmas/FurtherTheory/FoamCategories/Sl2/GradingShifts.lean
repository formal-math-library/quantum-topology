/-
A 2-functor with the values of the foamation commutes with the grading shifts.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.SkewHoweUniqueness
import Canon.Lemmas.FoamCategories.Invariance.ShiftCentral
import Canon.Lemmas.FoamCategories.Sl2.ZeroObject

/-!
# The values of the foamation determine the grading shifts

A grading shift is composition with a shifted identity, in `U̇_Q(sl_m)` as in the `sl_2` foam
2-category. A 2-functor with the values of the foamation sends the shifted identities to the
shifted identities, so it commutes with the shifts, at a word by the identity of its ladder.

* `FurtherTheory.SkewHowe.sumShiftIso`: the shift of formal sums is such a composition.
* `FurtherTheory.SkewHowe.exists_shiftIso`: the 2-functor commutes with the shifts, coherently.
-/

open CategoryTheory Bicategory PresentedBicategory Idempotents
open FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.SkewHowe

section Sums

attribute [local instance] FormalSums.bicategory

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
  {a b : B} (T : (a ⟶ b) ⥤ (a ⟶ b)) [T.Additive] (u : b ⟶ b) (ε : ∀ f : a ⟶ b, T.obj f ≅ f ≫ u)
  (hε : ∀ {f g : a ⟶ b} (η : f ⟶ g), T.map η ≫ (ε g).hom = (ε f).hom ≫ η ▷ u)

/-- A translation that is composition with `u` extends to formal sums as composition with `u`. -/
def matTranslateIso :
    T.mapMat_ ≅ ((postcomposing (FormalSums.of a) (FormalSums.of b) (FormalSums.of b)).obj
      (matOf u : Mat_ (b ⟶ b)) : (FormalSums.of a ⟶ FormalSums.of b) ⥤
        (FormalSums.of a ⟶ FormalSums.of b)) :=
  NatIso.ofComponents (fun M : Mat_ (a ⟶ b) =>
    { hom := matTranslateMap T u ε (𝟙 M)
      inv := matTranslateInvMap T u ε (𝟙 M)
      hom_inv_id := by
        refine (matTranslateMap_matTranslateInvMap T u ε hε (𝟙 M) (𝟙 M)).trans ?_
        rw [Category.comp_id]
        exact CategoryTheory.Functor.map_id _ M
      inv_hom_id := by
        refine (matTranslateInvMap_matTranslateMap T u ε hε (𝟙 M) (𝟙 M)).trans ?_
        rw [Category.comp_id]
        exact matCompMap_id M (matOf u) }) fun {M M'} g => by
    refine (mapMat_matTranslateMap T u ε hε g (𝟙 M')).trans ?_
    refine Eq.trans ?_ (matTranslateMap_matCompMap T u ε (𝟙 M) g).symm
    rw [Category.comp_id, Category.id_comp]

end Sums

section Shifts

variable {B : Type*} [Bicategory B]

/-- Composition with a 1-morphism `u` on the right, extended to the idempotent completion, is
composition with `u` there. -/
def postcomposingCompletionIso (a : LocalIdempotentCompletion B)
    {b c : LocalIdempotentCompletion B} (u : b.as ⟶ c.as) :
    ((functorExtension₂ (a.as ⟶ b.as) (a.as ⟶ c.as)).obj ((postcomposing a.as b.as c.as).obj u) :
      (a ⟶ b) ⥤ (a ⟶ c)) ≅ (postcomposing a b c).obj ((toKaroubi (b.as ⟶ c.as)).obj u) :=
  have h {f g : a.as ⟶ b.as} (η : f ⟶ g) : hcomp₂ η (𝟙 u) = η ▷ u := by simp [hcomp₂]
  NatIso.ofComponents (fun P : Karoubi (a.as ⟶ b.as) =>
    { hom := ⟨P.p ▷ u, by
        change P.p ▷ u ≫ P.p ▷ u ≫ hcomp₂ P.p (𝟙 u) = P.p ▷ u
        rw [h, ← comp_whiskerRight, ← comp_whiskerRight, P.idem, P.idem]⟩
      inv := ⟨P.p ▷ u, by
        change hcomp₂ P.p (𝟙 u) ≫ P.p ▷ u ≫ P.p ▷ u = P.p ▷ u
        rw [h, ← comp_whiskerRight, ← comp_whiskerRight, P.idem, P.idem]⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by
        change P.p ▷ u ≫ P.p ▷ u = P.p ▷ u
        rw [← comp_whiskerRight, P.idem])
      inv_hom_id := Karoubi.hom_ext _ _ (by
        change P.p ▷ u ≫ P.p ▷ u = hcomp₂ P.p (𝟙 u)
        rw [h, ← comp_whiskerRight, P.idem]) })
    fun {P Q} g => Karoubi.hom_ext _ _ (by
      change g.f ▷ u ≫ Q.p ▷ u = P.p ▷ u ≫ hcomp₂ g.f (𝟙 u)
      rw [h, ← comp_whiskerRight, ← comp_whiskerRight, Karoubi.comp_p, Karoubi.p_comp])

variable [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : Shifted B}

/-- The shift of a 1-morphism is its composite with the shifted identity. -/
def translationIso (t : ℤ) (f : a ⟶ b) :
    (Shifted.translation a b t).obj f ≅ f ≫ Shifted.Hom.mk (𝟙 b.as) t :=
  ⟨⟨(ρ_ f.hom).inv, Grading.mem_of_eq (sub_self _).symm (Grading.rightUnitor_inv_mem f.hom)⟩,
    ⟨(ρ_ f.hom).hom, Grading.mem_of_eq (sub_self _).symm (Grading.rightUnitor_hom_mem f.hom)⟩,
    Subtype.ext (Iso.inv_hom_id _), Subtype.ext (Iso.hom_inv_id _)⟩

/-- The comparison is natural. -/
theorem translationIso_natural (t : ℤ) {f g : a ⟶ b} (η : f ⟶ g) :
    (Shifted.translation a b t).map η ≫ (translationIso t g).hom =
      (translationIso t f).hom ≫ η ▷ Shifted.Hom.mk (𝟙 b.as) t :=
  Subtype.ext (rightUnitor_inv_naturality η.1)

variable (a b) in
/-- **The grading shift of formal sums is composition with the shifted identity.** -/
def sumShiftIso (t : ℤ) [(Shifted.translation a b t).Additive] :
    ((Shifted.translation a b t).mapMat_ :
      (FormalSums.of a ⟶ FormalSums.of b) ⥤ (FormalSums.of a ⟶ FormalSums.of b)) ≅
      (postcomposing (FormalSums.of a) (FormalSums.of b) (FormalSums.of b)).obj
        (Shifted.oneSum (a := FormalSums.of b) (b := FormalSums.of b)
          (Shifted.Hom.mk (𝟙 b.as) t)) :=
  matTranslateIso (B := Shifted B) (a := a) (b := b) (Shifted.translation a b t)
    (Shifted.Hom.mk (𝟙 b.as) t) (translationIso t) (translationIso_natural t)

end Shifts

section Units

variable {X L G k : Type*} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  [Grading (PresentedBicategory k act reg dom cod R)]
  {a b : Shifted (PresentedBicategory k act reg dom cod R)}

/-- On a sum of one summand the comparison is represented by the empty diagram. -/
theorem rep_sumShiftIso (t : ℤ) (M : FormalSums.of a ⟶ FormalSums.of b) [Subsingleton M.ι] :
    Rep (a := FormalSums.of a) (b := FormalSums.of b) ((sumShiftIso a b t).hom.app M)
        (fun _ _ => (1 : PreCell k L G)) ∧
      Rep (a := FormalSums.of a) (b := FormalSums.of b) ((sumShiftIso a b t).inv.app M)
        fun _ _ => (1 : PreCell k L G) := by
  constructor
  · refine fun (i : M.ι) (j : M.ι × PUnit) => ?_
    obtain rfl : i = j.1 := Subsingleton.elim (α := M.ι) _ _
    have e : (ρ_ (M.X j.1).1).inv ≫ ((𝟙 M : M ⟶ M) j.1 j.1).1 ▷ 𝟙 b.as = (ρ_ (M.X j.1).1).inv :=
      (congrArg (fun η : M.X j.1 ⟶ M.X j.1 => (ρ_ (M.X j.1).1).inv ≫ η.1 ▷ 𝟙 b.as)
        (Mat_.id_apply_self M j.1)).trans
          ((congrArg _ (id_whiskerRight (M.X j.1).1 (𝟙 b.as))).trans (Category.comp_id _))
    exact ⟨_, e.trans (rightUnitor_inv_eq_cell _)⟩
  · refine fun (j : M.ι × PUnit) (i : M.ι) => ?_
    obtain rfl : i = j.1 := Subsingleton.elim (α := M.ι) _ _
    have e : (ρ_ (M.X j.1).1).hom ≫ ((𝟙 M : M ⟶ M) j.1 j.1).1 = (ρ_ (M.X j.1).1).hom :=
      (congrArg (fun η : M.X j.1 ⟶ M.X j.1 => (ρ_ (M.X j.1).1).hom ≫ η.1)
        (Mat_.id_apply_self M j.1)).trans (Category.comp_id _)
    exact ⟨_, e.trans (rightUnitor_hom_eq_cell _)⟩

end Units

variable {m : ℕ}

/-- In `Foam m` the grading shift is composition with the shifted identity. -/
def foamShiftIso (a b : Foam m) (t : ℤ) :
    Foam.shift a b t ≅ (postcomposing a b b).obj (Shifted.oneSum (B := FoamDiagrams m)
      (a := b) (b := b) (Shifted.Hom.mk (𝟙 _) t)) :=
  sumShiftIso (B := FoamDiagrams m) (FormalSums.as a) (FormalSums.as b) t

/-- In `U̇_Q(sl_m)` the grading shift is composition with the shifted identity. -/
def slShiftIso (lam mu : Wt m) (t : ℤ) :
    UdotSl.shift lam mu t ≅
      (postcomposing (UdotSl.obj m lam) (UdotSl.obj m mu) (UdotSl.obj m mu)).obj
        (UdotSl.word [] mu mu rfl t) :=
  (functorExtension₂ _ _).mapIso (sumShiftIso (B := SlDiagrams ℤ m) (SlDiagrams.weightObj m lam)
    (SlDiagrams.weightObj m mu) t) ≪≫
  postcomposingCompletionIso (B := FormalSums (Shifted (SlDiagrams ℤ m)))
    (SlDiagrams.weightObj m lam) (b := SlDiagrams.weightObj m mu) (c := SlDiagrams.weightObj m mu)
    (Shifted.oneSum (Shifted.Hom.mk (𝟙 _) t))

/-- The comparison of the shift with a composite at a word of `U̇_Q(sl_m)`. -/
theorem diagram_comp_slShiftIso {w : Word m} {lam mu : Wt m}
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (s t : ℤ) :
    UdotSl.diagram 1 (UdotSl.word w lam mu hw (s + t))
        ((UdotSl.shift lam mu t).obj (UdotSl.word w lam mu hw s)) ≫
      (slShiftIso lam mu t).hom.app (UdotSl.word w lam mu hw s) =
    UdotSl.diagram 1 (UdotSl.word w lam mu hw (s + t))
      (UdotSl.word w lam mu hw s ≫ UdotSl.word [] mu mu rfl t) := by
  have hs : Subsingleton (wordSum w lam mu hw s).ι := inferInstanceAs (Subsingleton PUnit)
  have hs' : Subsingleton ((UdotSl.shift lam mu t).obj (UdotSl.word w lam mu hw s)).X.ι := hs
  have h₀ : ((UdotSl.shift lam mu t).obj (UdotSl.word w lam mu hw s)).p = 𝟙 _ :=
    CategoryTheory.Functor.map_id ((Shifted.translation (B := SlDiagrams ℤ m)
      (SlDiagrams.weightObj m lam) (SlDiagrams.weightObj m mu) t).mapMat_) (wordSum w lam mu hw s)
  have e : ((slShiftIso lam mu t).hom.app (UdotSl.word w lam mu hw s)).f =
      (sumShiftIso (B := SlDiagrams ℤ m) (SlDiagrams.weightObj m lam)
        (SlDiagrams.weightObj m mu) t).hom.app (wordSum w lam mu hw s) :=
    (congrArg₂ (· ≫ ·) ((congrArg (· ≫ _) h₀).trans (Category.id_comp _))
      (id_whiskerRight _ _)).trans (Category.comp_id _)
  have h₁ : Rep (UdotSl.diagram 1 (UdotSl.word w lam mu hw (s + t))
      ((UdotSl.shift lam mu t).obj (UdotSl.word w lam mu hw s))).f fun _ _ => (1 : SlCell m) := by
    rw [diagram_f _ rfl h₀]
    exact rep_slMatrix fun _ _ => ⟨one_mem_cells_of_eq _ rfl,
      mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self _).symm⟩
  have h₂ : Rep ((slShiftIso lam mu t).hom.app (UdotSl.word w lam mu hw s)).f
      fun _ _ => (1 : SlCell m) := e ▸ (rep_sumShiftIso t (wordSum w lam mu hw s)).1
  refine eq_of_rep (rep_comp_one_summand h₁ h₂ PUnit.unit) ?_
  rw [one_mul]
  exact (rep_split_join hw (rfl : wordAct (KacMoody.act (slRoot m)) [] mu = mu) s t).1

/-- The comparison of the shift with a composite at a ladder of `Foam m`. -/
theorem matrix_comp_foamShiftIso {a b : Foam m} (w : List (Rung m)) (s t : ℤ) {u : b ⟶ b}
    (hu : u = Shifted.oneSum (B := FoamDiagrams m) (a := b) (b := b) (Shifted.Hom.mk (𝟙 _) t)) :
    Foam.matrix 1 (Foam.ladderSum a b w (s + t)) (Foam.ladderSum a b w s ≫ u) ≫
        Foam.ladderSum a b w s ◁ eqToHom hu ≫
          (foamShiftIso a b t).inv.app (Foam.ladderSum a b w s) =
      Foam.matrix 1 (Foam.ladderSum a b w (s + t))
        ((Foam.shift a b t).obj (Foam.ladderSum a b w s)) := by
  subst hu
  rw [eqToHom_refl, whiskerLeft_id]
  erw [Category.id_comp]
  have key (p : (Foam.ladderSum a b w (s + t)).ι) (q : (Foam.ladderSum a b w s).ι) :
      ((Foam.ladderSum a b w (s + t)).X p).1.1 = ((Foam.ladderSum a b w s).X q).1.1 ∧
        ((Foam.ladderSum a b w (s + t)).X p).2 = ((Foam.ladderSum a b w s).X q).2 + t := by
    obtain ⟨e₁, e₂, -⟩ := (ladderSum_spec w (s + t)).2.1 p
    obtain ⟨e₃, e₄, -⟩ := (ladderSum_spec w s).2.1 q
    exact ⟨e₁.trans e₃.symm, e₂.trans (congrArg (· + t) e₄.symm)⟩
  exact (rep_comp_const
    (rep_matrix_one fun p (q : (Foam.ladderSum a b w s).ι × PUnit) => key p q.1)
    (rep_sumShiftIso t (Foam.ladderSum a b w s)).2
    (inferInstanceAs (Subsingleton ((Foam.ladderSum a b w s).ι × PUnit)))
    fun _ q => ⟨(q, PUnit.unit)⟩).ext (rep_matrix_one fun p q => key p q) fun _ _ => one_mul 1

section Squares

variable {C C' D D' : Type*} [Category C] [Category C'] [Category D] [Category D']

/-- Two squares of functors side by side. -/
def squareIso {S : C ⥤ C} {F : C ⥤ D} {T : D ⥤ D} {G : D ⥤ D'} {T' : D' ⥤ D'}
    (e : S ⋙ F ≅ F ⋙ T) (e' : T ⋙ G ≅ G ⋙ T') : S ⋙ F ⋙ G ≅ (F ⋙ G) ⋙ T' :=
  (Functor.associator S F G).symm ≪≫ Functor.isoWhiskerRight e G ≪≫ Functor.associator F T G ≪≫
    Functor.isoWhiskerLeft F e' ≪≫ (Functor.associator F G T').symm

end Squares

/-- Equalities of objects respect the grading shifts of `Foam m`. -/
def homCongrShiftIso {a a' b b' : Foam m} (ha : a = a') (hb : b = b') (t : ℤ) :
    Foam.shift a b t ⋙ homCongr ha hb ≅ homCongr ha hb ⋙ Foam.shift a' b' t := by
  subst ha hb
  exact Iso.refl _

/-- A pseudofunctor sends composition with `u` to composition with a 1-morphism isomorphic to the
image of `u`. -/
def mapFunctorPostcompIso {B C : Type*} [Bicategory B] [Bicategory C] (Φ : Pseudofunctor B C)
    {a b c : B} (u : b ⟶ c) {v : Φ.obj b ⟶ Φ.obj c} (e : Φ.map u ≅ v) :
    (postcomposing a b c).obj u ⋙ Φ.mapFunctor a c ≅
      Φ.mapFunctor a b ⋙ (postcomposing (Φ.obj a) (Φ.obj b) (Φ.obj c)).obj v :=
  NatIso.ofComponents (fun f => Φ.mapComp f u ≪≫ whiskerLeftIso (Φ.map f) e) fun {f g} η => by
    change Φ.map₂ (η ▷ u) ≫ (Φ.mapComp g u).hom ≫ Φ.map g ◁ e.hom =
      ((Φ.mapComp f u).hom ≫ Φ.map f ◁ e.hom) ≫ Φ.map₂ η ▷ v
    rw [← Category.assoc, map₂_whiskerRight_mapComp]
    simp [whisker_exchange]

/-- A naturality square and a square of whiskerings after a composite. -/
theorem comp_squares {C : Type*} [Category C] {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ B₁ B₂ B₃ : C}
    {a : A₁ ⟶ A₂} {b : A₂ ⟶ A₃} {c : A₃ ⟶ A₄} {d : A₄ ⟶ A₅} {e : A₅ ⟶ A₆} {g : A₆ ⟶ A₇}
    {h : A₇ ⟶ A₈} {bc : A₂ ⟶ A₄} {k : A₆ ⟶ B₁} {g' : B₁ ⟶ A₈} {k' : A₅ ⟶ B₂} {e₁ : B₂ ⟶ B₃}
    {e₂ : B₃ ⟶ B₁} {x : A₁ ⟶ B₃} {y : A₁ ⟶ A₈} (h₁ : b ≫ c = bc) (h₂ : g ≫ h = k ≫ g')
    (h₃ : e ≫ k = k' ≫ e₁ ≫ e₂) (h₄ : a ≫ bc ≫ d ≫ k' ≫ e₁ = x) (h₅ : x ≫ e₂ ≫ g' = y) :
    a ≫ b ≫ (c ≫ (d ≫ e) ≫ g) ≫ h = y := by
  subst h₁ h₄ h₅
  simp [h₂, reassoc_of% h₃]

variable {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}

/-- **A 2-functor with the values of the foamation commutes with the grading shifts**, at a word by
the identity of its ladder. -/
theorem exists_shiftIso {ι : WordImages front Φ} (hι : ι.IsCoherent N) (lam mu : Wt m) (t : ℤ) :
    ∃ σ : UdotSl.shift lam mu t ⋙ Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu) ≅
        Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu) ⋙ Foam.shift _ _ t,
      ∀ w hw s, (ι w lam mu hw (s + t)).inv ≫
          Φ.map₂ (UdotSl.diagram 1 _ ((UdotSl.shift lam mu t).obj (UdotSl.word w lam mu hw s))) ≫
            σ.hom.app (UdotSl.word w lam mu hw s) ≫
              (Foam.shift _ _ t).map (ι w lam mu hw s).hom = Foam.matrix 1 _ _ := by
  rcases eq_or_ne (Foam.labelsOf (Φ.obj (UdotSl.obj m mu))) none with h0 | h0
  · have hz (X : Φ.obj (UdotSl.obj m lam) ⟶ Φ.obj (UdotSl.obj m mu)) : Limits.IsZero X :=
      isZero_formalSum_of_act_eq_none (fun _ _ _ => le_rfl) X h0
    exact ⟨(Functor.isZero _ fun _ => hz _).iso (Functor.isZero _ fun _ => hz _),
      fun _ _ _ => (hz _).eq_of_src _ _⟩
  have hu : imageLadder front Φ [] mu mu t = Shifted.oneSum (B := FoamDiagrams m)
      (a := Φ.obj (UdotSl.obj m mu)) (b := Φ.obj (UdotSl.obj m mu)) (Shifted.Hom.mk (𝟙 _) t) :=
    dif_pos ⟨rfl, h0⟩
  refine ⟨Functor.isoWhiskerRight (slShiftIso lam mu t) _ ≪≫
    mapFunctorPostcompIso Φ (UdotSl.word [] mu mu rfl t) (ι [] mu mu rfl t ≪≫ eqToIso hu) ≪≫
    Functor.isoWhiskerLeft _ (foamShiftIso _ _ t).symm, fun w hw s => ?_⟩
  exact comp_squares
    ((Φ.map₂_comp _ _).symm.trans (congrArg _ (diagram_comp_slShiftIso hw s t)))
    ((foamShiftIso (Φ.obj (UdotSl.obj m lam)) (Φ.obj (UdotSl.obj m mu)) t).inv.naturality
      (ι w lam mu hw s).hom).symm
    ((whisker_exchange (ι w lam mu hw s).hom ((ι [] mu mu rfl t).hom ≫ eqToHom hu)).trans
      (congrArg _ (whiskerLeft_comp _ _ _)))
    (hι.2.1 w [] lam mu mu hw rfl s t) (matrix_comp_foamShiftIso (ladderOf front w) s t hu)

/-- A 2-functor with the values of the foamation commutes with the grading shifts. -/
theorem nonempty_shift_comm (h : HasFoamationValues front N Φ) (lam mu : Wt m) (t : ℤ) :
    Nonempty (UdotSl.shift lam mu t ⋙ homImage Φ h.obj_eq lam mu ≅
      homImage Φ h.obj_eq lam mu ⋙ Foam.shift _ _ t) := by
  obtain ⟨ι, hι⟩ := h.images
  obtain ⟨σ, -⟩ := exists_shiftIso hι lam mu t
  exact ⟨squareIso σ (homCongrShiftIso (h.obj_eq lam) (h.obj_eq mu) t)⟩

end FurtherTheory.SkewHowe
