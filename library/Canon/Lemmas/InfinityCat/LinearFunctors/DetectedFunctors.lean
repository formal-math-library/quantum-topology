import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.LinearFunctors.ArrowTransport
import Canon.Lemmas.InfinityCat.LinearFunctors.ArrowsInto

/-!
# Functors to a family detected by a functor

Let `p : N ⟶ N(O)` be a coCartesian fibration detected by `γ : J ⥤ O` at all objects, and `P` the
base change along `γ` of a coCartesian fibration `q : M ⟶ N(O)`.  A functor from `M` to `N` that
keeps coCartesian edges has at `m` the compatible values at the ends of all arrows out of `q(m)`,
and the values at the ends of the arrows to values of `γ` suffice.  So such functors are the same,
up to equivalence, as functors from `P` to `N` that keep coCartesian edges.

## Main results

* `InfinityCat.DetectedFunctors.areNaturallyEquivalentOver_of_isDetectedAt`: uniqueness.
* `InfinityCat.DetectedFunctors.exists_functor_of_isDetectedAt`: existence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.DetectedFunctors

variable {O J : Type u} [Category.{0} O] [Category.{0} J] {γ : J ⥤ O} {M N P : SSet.{u}}
  {q : M ⟶ nerve O} {p : N ⟶ nerve O} {a : P ⟶ M} {b : P ⟶ nerve J}

variable (p) in
/-- The base change of a family along the targets of arrows. -/
abbrev arrowTargets : pullback p (nerveMap (Arrow.rightFunc (C := O))) ⟶ nerve (Arrow O) :=
  pullback.snd _ _

variable (γ p) in
/-- The base change of a family along the targets of the arrows to values of `γ`. -/
abbrev arrowTargetsOf : pullback (arrowTargets p) (nerveMap (toArrows γ)) ⟶
    nerve (Comma (𝟭 O) (γ ⋙ 𝟭 O)) :=
  pullback.snd _ _

/-- The coCartesian sections over the arrows out of an object are those over the arrows to values of
`γ`. -/
theorem isEquivalenceOver_restriction_of_isDetectedAt (hp : IsCoCartesianFibration p)
    (h : ∀ x, IsDetectedAt γ p x) :
    IsEquivalenceOver (fibredSectionsProj Arrow.leftFunc (arrowTargets p))
      (fibredSectionsProj (toArrows γ ⋙ Arrow.leftFunc) (arrowTargetsOf γ p))
      (fibredRestriction (IsPullback.of_hasPullback (arrowTargets p) (nerveMap (toArrows γ)))) := by
  have sq := IsPullback.of_hasPullback p (nerveMap (Arrow.rightFunc (C := O)))
  have : (Arrow.leftFunc (C := O)).IsFibered := isFibered_comma_fst (𝟭 O)
  have : (toArrows γ ⋙ Arrow.leftFunc (C := O)).IsFibered := isFibered_comma_fst (γ ⋙ 𝟭 O)
  exact isEquivalenceOver_fibredRestriction _ (hp.of_isPullback sq) fun x =>
    .of_isPullback sq hp (descends_of_isDetectedAt hp (h x))

section Values

variable {L : (matchedPairs q (nerveMap Arrow.leftFunc) : SSet.{u}) ⟶ M}
  (hL : L ≫ q = ((matchedPairs _ _).ι ≫ snd _ _) ≫ nerveMap Arrow.rightFunc)
  (hLc : ∀ z, IsCoCartesianEdge q z.1.1 → IsCoCartesianEdge q (L.app _ z))
  (hq : IsCoCartesianFibration q)

include hL in
theorem comp_transport {F : M ⟶ N} (hF : F ≫ p = q) :
    (L ≫ F) ≫ p = ((matchedPairs _ _).ι ≫ snd _ _) ≫ nerveMap Arrow.rightFunc := by
  rw [Category.assoc, hF, hL]

/-- The values of a functor along all arrows. -/
def arrowValues (F : M ⟶ N) (hF : F ≫ p = q)
    (hFc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) :
    M ⟶ fibredSections Arrow.leftFunc (arrowTargets p) :=
  fibredLift (IsPullback.of_hasPullback p (nerveMap Arrow.rightFunc)) (L ≫ F) (comp_transport hL hF)
    fun k _ _ => hFc _ (hLc _ (isCoCartesianEdge_σ hq.1 k))

/-- The objects of the family with an arrow to a value of `γ`, as objects with an arrow. -/
def withArrow (γ : J ⥤ O) (q : M ⟶ nerve O) :
    (matchedPairs q (nerveMap (toArrows γ ⋙ Arrow.leftFunc)) : SSet.{u}) ⟶
      matchedPairs q (nerveMap Arrow.leftFunc) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift ((matchedPairs _ _).ι ≫ fst _ _)
    ((matchedPairs _ _).ι ≫ snd _ _ ≫ nerveMap (toArrows γ))) (by
      rintro n _ ⟨z, rfl⟩
      exact z.2)

variable (sq : IsPullback a b q (nerveMap γ))

/-- Transport along the arrows to the values of `γ`. -/
def transportTo : (matchedPairs q (nerveMap (toArrows γ ⋙ Arrow.leftFunc)) : SSet.{u}) ⟶ P :=
  sq.lift (withArrow γ q ≫ L) ((matchedPairs _ _).ι ≫ snd _ _ ≫ nerveMap (Comma.snd _ _)) (by
    rw [Category.assoc, hL]
    rfl)

theorem transportTo_comp : transportTo hL sq ≫ a = withArrow γ q ≫ L :=
  sq.lift_fst _ _ _

theorem transportTo_comp' :
    transportTo hL sq ≫ b = (matchedPairs _ _).ι ≫ snd _ _ ≫ nerveMap (Comma.snd _ _) :=
  sq.lift_snd _ _ _

include hLc in
/-- Transport keeps coCartesian edges. -/
theorem isCoCartesianEdge_transportTo (z) (hz : IsCoCartesianEdge q z.1.1) :
    IsCoCartesianEdge b ((transportTo hL sq).app (op ⦋1⦌) z) :=
  .of_isPullback sq ((congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (transportTo_comp hL sq) (op ⦋1⦌)) z)).mpr
      (hLc ((withArrow γ q).app _ z) hz))

variable (γ p) in
/-- The base change to the arrows to the values of `γ`. -/
theorem isPullback_arrowTargetsOf : IsPullback (pullback.fst _ _ ≫ pullback.fst _ _)
    (arrowTargetsOf γ p) p (nerveMap (toArrows γ) ≫ nerveMap Arrow.rightFunc) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

variable {G : P ⟶ N}

theorem transportTo_comp_comp (hG : G ≫ p = b ≫ nerveMap γ) : (transportTo hL sq ≫ G) ≫ p =
    ((matchedPairs _ _).ι ≫ snd _ _) ≫ nerveMap (toArrows γ) ≫ nerveMap Arrow.rightFunc := by
  rw [Category.assoc, hG, ← Category.assoc, transportTo_comp']
  rfl

/-- The values of a functor on the base change along the arrows to the values of `γ`. -/
def arrowValuesOf (hG : G ≫ p = b ≫ nerveMap γ)
    (hGc : ∀ e, IsCoCartesianEdge b e → IsCoCartesianEdge p (G.app _ e)) :
    M ⟶ fibredSections (toArrows γ ⋙ Arrow.leftFunc) (arrowTargetsOf γ p) :=
  fibredLift (isPullback_arrowTargetsOf γ p) (transportTo hL sq ≫ G)
    (transportTo_comp_comp hL sq hG) fun k _ _ =>
      hGc _ (isCoCartesianEdge_transportTo hL hLc sq _ (isCoCartesianEdge_σ hq.1 k))

/-- The values along arrows keep coCartesian edges. -/
theorem isCoCartesianEdge_arrowValuesOf (hp : IsCoCartesianFibration p)
    (hG : G ≫ p = b ≫ nerveMap γ)
    (hGc : ∀ e, IsCoCartesianEdge b e → IsCoCartesianEdge p (G.app _ e)) {e : M _⦋1⦌}
    (he : IsCoCartesianEdge q e) :
    IsCoCartesianEdge (fibredSectionsProj (toArrows γ ⋙ Arrow.leftFunc) (arrowTargetsOf γ p))
      ((arrowValuesOf hL hLc hq sq hG hGc).app _ e) := by
  have : (toArrows γ ⋙ Arrow.leftFunc (C := O)).IsFibered := isFibered_comma_fst (γ ⋙ 𝟭 O)
  exact isCoCartesianEdge_fibredLift _ _ _ _ hp fun _ _ =>
    hGc _ (isCoCartesianEdge_transportTo hL hLc sq _ he)

/-- The values of a functor along arrows restrict to those of its base change. -/
theorem arrowValues_restriction (F : M ⟶ N) (hF : F ≫ p = q)
    (hFc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) (hG) (hGc) :
    arrowValues hL hLc hq F hF hFc ≫ fibredRestriction (IsPullback.of_hasPullback _ _) =
      arrowValuesOf (γ := γ) (G := a ≫ F) hL hLc hq sq hG hGc := by
  refine fibredSections_hom_ext_of_isPullback (isPullback_arrowTargetsOf γ p) rfl
    fun c y h₁ h₂ => ?_
  have sq' := isPullback_matchedPairs q (nerveMap (toArrows γ ⋙ Arrow.leftFunc))
  obtain ⟨r, hr₁, hr₂⟩ : ∃ r, r ≫ (matchedPairs q (nerveMap (toArrows γ ⋙ Arrow.leftFunc))).ι ≫
      fst _ _ = c ∧ r ≫ (matchedPairs _ _).ι ≫ snd _ _ = y :=
    ⟨sq'.lift c y h₂, sq'.lift_fst _ _ _, sq'.lift_snd _ _ _⟩
  have e₁ := fibredValue_fibredRestriction (IsPullback.of_hasPullback (arrowTargets p)
    (nerveMap (toArrows γ))) (c ≫ arrowValues hL hLc hq F hF hFc) y h₁
  have e₂ := fibredValue_fibredLift (IsPullback.of_hasPullback p (nerveMap Arrow.rightFunc))
    (L ≫ F) (comp_transport hL hF) (fun k _ _ => hFc _ (hLc _ (isCoCartesianEdge_σ hq.1 k)))
    (c := c) (y := y ≫ nerveMap (toArrows γ)) (r ≫ withArrow γ q) hr₁
    (congrArg (· ≫ nerveMap (toArrows γ)) hr₂) h₁
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _) e₁).trans e₂)).trans
    (Eq.trans ?_ (fibredValue_fibredLift (isPullback_arrowTargetsOf γ p) _ _ _ r hr₁ hr₂ h₂).symm)
  exact congrArg (fun φ => r ≫ φ ≫ F) (transportTo_comp hL sq).symm

end Values

section Identities

variable {K : SSet.{u}} {f f' : K ⟶ fibredSections Arrow.leftFunc (arrowTargets p)}
  {σ : K ⟶ nerve O}
  (hf : f ≫ fibredSectionsProj _ _ = (σ ≫ nerveMap (identityArrows O)) ≫ nerveMap Arrow.leftFunc)

/-- The value of a family of coCartesian sections at the identities. -/
def atIdentities : K ⟶ N :=
  fibredValue f (σ ≫ nerveMap (identityArrows O)) hf ≫ pullback.fst _ _

theorem atIdentities_comp : atIdentities hf ≫ p = σ := by
  rw [atIdentities, Category.assoc, pullback.condition, ← Category.assoc, fibredValue_comp]
  rfl

/-- Equivalent families have equivalent values at the identities. -/
theorem areNaturallyEquivalentOver_atIdentities (hp : IsCoCartesianFibration p)
    (hf' : f' ≫ fibredSectionsProj _ _ =
      (σ ≫ nerveMap (identityArrows O)) ≫ nerveMap Arrow.leftFunc)
    (h : AreNaturallyEquivalentOver (fibredSectionsProj _ _) f f') :
    AreNaturallyEquivalentOver p (atIdentities hf) (atIdentities hf') := by
  have := hp.1
  have : (Arrow.leftFunc (C := O)).IsFibered := isFibered_comma_fst (𝟭 O)
  have sq := IsPullback.of_hasPullback p (nerveMap (Arrow.rightFunc (C := O)))
  exact (areNaturallyEquivalentOver_fibredValue (hp.of_isPullback sq) h _ hf hf').comp_of_comm _ _
    sq.w

/-- The values at the identities of a family that keeps a coCartesian edge. -/
theorem isCoCartesianEdge_atIdentities (hp : IsCoCartesianFibration p) {e : K _⦋1⦌}
    (he : IsCoCartesianEdge (fibredSectionsProj _ _) (f.app _ e)) :
    IsCoCartesianEdge p ((atIdentities hf).app _ e) := by
  have : (Arrow.leftFunc (C := O)).IsFibered := isFibered_comma_fst (𝟭 O)
  have sq := IsPullback.of_hasPullback p (nerveMap (Arrow.rightFunc (C := O)))
  exact hp.isCoCartesianEdge_app_of_isPullback sq (hasCoCartesianValues_of_isCoCartesianEdge
    (hp.of_isPullback sq) he _ (SatakeTheory.SectionFamily.app_eq_of_comp_eq
      (f := f ≫ (fibredSections _ _).ι) hf e))

/-- The value of a functor along the identities is the functor itself. -/
theorem atIdentities_arrowValues {L : (matchedPairs q (nerveMap Arrow.leftFunc) : SSet.{u}) ⟶ M}
    (hL : L ≫ q = ((matchedPairs _ _).ι ≫ snd _ _) ≫ nerveMap Arrow.rightFunc)
    (hLc : ∀ z, IsCoCartesianEdge q z.1.1 → IsCoCartesianEdge q (L.app _ z))
    (hq : IsCoCartesianFibration q)
    (hL₁ : ∀ {K : SSet.{u}} (r : K ⟶ matchedPairs q (nerveMap Arrow.leftFunc)) (c : K ⟶ M),
      r ≫ (matchedPairs _ _).ι ≫ fst _ _ = c →
      r ≫ (matchedPairs _ _).ι ≫ snd _ _ = (c ≫ q) ≫ nerveMap (identityArrows O) → r ≫ L = c)
    (F : M ⟶ N) (hF : F ≫ p = q)
    (hFc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) :
    atIdentities (σ := q) (f := arrowValues hL hLc hq F hF hFc) rfl = F := by
  have sq' := isPullback_matchedPairs q (nerveMap (Arrow.leftFunc (C := O)))
  obtain ⟨r, h₁, h₂⟩ : ∃ r, r ≫ (matchedPairs q (nerveMap Arrow.leftFunc)).ι ≫ fst _ _ = 𝟙 M ∧
      r ≫ (matchedPairs _ _).ι ≫ snd _ _ = q ≫ nerveMap (identityArrows O) :=
    ⟨sq'.lift (𝟙 M) (q ≫ nerveMap (identityArrows O)) rfl, sq'.lift_fst _ _ _, sq'.lift_snd _ _ _⟩
  refine (fibredValue_fibredLift (IsPullback.of_hasPullback p (nerveMap Arrow.rightFunc))
    (L ≫ F) (comp_transport hL hF) (fun k _ _ => hFc _ (hLc _ (isCoCartesianEdge_σ hq.1 k)))
    (c := 𝟙 M) r h₁ h₂ rfl).trans ?_
  rw [← Category.assoc, hL₁ r (𝟙 M) h₁ h₂, Category.id_comp]

end Identities

variable (γ) in
/-- The values of a functor with their identities. -/
abbrev identitiesOf : J ⥤ Comma (𝟭 O) (γ ⋙ 𝟭 O) where
  obj j := { left := γ.obj j, right := j, hom := 𝟙 _ }
  map f := { left := γ.map f, right := f }

section Detected

variable (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
  (h : ∀ x, IsDetectedAt γ p x) (sq : IsPullback a b q (nerveMap γ))

include hq hp h sq

/-- **Functors to a family detected by `γ`** are equivalent if they are on the base change. -/
theorem areNaturallyEquivalentOver_of_isDetectedAt {F F' : M ⟶ N} (hF : F ≫ p = q)
    (hF' : F' ≫ p = q) (hFc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e))
    (hFc' : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F'.app _ e))
    (e : AreNaturallyEquivalentOver p (a ≫ F) (a ≫ F')) : AreNaturallyEquivalentOver p F F' := by
  obtain ⟨L, hL, hL₁, hLc⟩ := exists_arrowTransport hq
  have : (Arrow.leftFunc (C := O)).IsFibered := isFibered_comma_fst (𝟭 O)
  have : (toArrows γ ⋙ Arrow.leftFunc (C := O)).IsFibered := isFibered_comma_fst (γ ⋙ 𝟭 O)
  have hp₁ := hp.of_isPullback (IsPullback.of_hasPullback p (nerveMap (Arrow.rightFunc (C := O))))
  have hp₂ := hp.of_isPullback (isPullback_arrowTargetsOf γ p)
  have hG (F : M ⟶ N) (hF : F ≫ p = q) : (a ≫ F) ≫ p = b ≫ nerveMap γ := by
    rw [Category.assoc, hF, sq.w]
  have hGc (F : M ⟶ N) (hFc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) (e)
      (he : IsCoCartesianEdge b e) : IsCoCartesianEdge p ((a ≫ F).app _ e) :=
    hFc _ (hq.isCoCartesianEdge_app_of_isPullback sq he)
  have e₁ : AreNaturallyEquivalentOver
      (fibredSectionsProj (toArrows γ ⋙ Arrow.leftFunc) (arrowTargetsOf γ p))
      (arrowValues hL hLc hq F hF hFc ≫ fibredRestriction (IsPullback.of_hasPullback _ _))
      (arrowValues hL hLc hq F' hF' hFc' ≫ fibredRestriction (IsPullback.of_hasPullback _ _)) := by
    rw [arrowValues_restriction hL hLc hq sq F hF hFc (hG F hF) (hGc F hFc),
      arrowValues_restriction hL hLc hq sq F' hF' hFc' (hG F' hF') (hGc F' hFc')]
    exact areNaturallyEquivalentOver_fibredLift (isPullback_arrowTargetsOf γ p) _ _ _ hp _ _
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ e)
  have e₂ := CatTransfer.areNaturallyEquivalentOver_of_comp
    (isCoCartesianFibration_fibredSections hp₁) (isCoCartesianFibration_fibredSections hp₂)
    (isEquivalenceOver_restriction_of_isDetectedAt hp h) e₁
  have e₃ := areNaturallyEquivalentOver_atIdentities (σ := q) rfl hp rfl e₂
  rwa [atIdentities_arrowValues hL hLc hq hL₁ F hF hFc,
    atIdentities_arrowValues hL hLc hq hL₁ F' hF' hFc'] at e₃

/-- **Functors to a family detected by `γ`** exist if they exist on the base change. -/
theorem exists_functor_of_isDetectedAt {G : P ⟶ N} (hG : G ≫ p = b ≫ nerveMap γ)
    (hGc : ∀ e, IsCoCartesianEdge b e → IsCoCartesianEdge p (G.app _ e)) :
    ∃ F : M ⟶ N, F ≫ p = q ∧ (∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge p (F.app _ e)) ∧
      AreNaturallyEquivalentOver p (a ≫ F) G := by
  obtain ⟨L, hL, hL₁, hLc⟩ := exists_arrowTransport hq
  have : (Arrow.leftFunc (C := O)).IsFibered := isFibered_comma_fst (𝟭 O)
  have : (toArrows γ ⋙ Arrow.leftFunc (C := O)).IsFibered := isFibered_comma_fst (γ ⋙ 𝟭 O)
  have sq₁ := IsPullback.of_hasPullback p (nerveMap (Arrow.rightFunc (C := O)))
  have sq₂ := isPullback_arrowTargetsOf γ p
  have hp₂ := hp.of_isPullback sq₂
  obtain ⟨-, -, g, hg, hgc, -, hgρ⟩ := CatTransfer.exists_inverse_preserving
    (isCoCartesianFibration_fibredSections (hp.of_isPullback sq₁))
    (isCoCartesianFibration_fibredSections hp₂) (isEquivalenceOver_restriction_of_isDetectedAt hp h)
  let S := arrowValuesOf hL hLc hq sq hG hGc
  have hS : (S ≫ g) ≫ fibredSectionsProj _ _ =
      (q ≫ nerveMap (identityArrows O)) ≫ nerveMap Arrow.leftFunc := by
    rw [Category.assoc, hg]
    rfl
  refine ⟨atIdentities hS, atIdentities_comp hS, fun e he => isCoCartesianEdge_atIdentities hS hp
    (hgc _ (isCoCartesianEdge_arrowValuesOf hL hLc hq sq hp hG hGc he)), ?_⟩
  let d : P ⟶ nerve (Comma (𝟭 O) (γ ⋙ 𝟭 O)) := b ≫ nerveMap (identitiesOf γ)
  have hd : (a ≫ q) ≫ nerveMap (identityArrows O) = d ≫ nerveMap (toArrows γ) := by
    rw [sq.w]
    rfl
  have sq' := isPullback_matchedPairs q (nerveMap (toArrows γ ⋙ Arrow.leftFunc))
  obtain ⟨r, h₁, h₂⟩ : ∃ r, r ≫ (matchedPairs q (nerveMap (toArrows γ ⋙ Arrow.leftFunc))).ι ≫
      fst _ _ = a ∧ r ≫ (matchedPairs _ _).ι ≫ snd _ _ = d :=
    ⟨sq'.lift a d sq.w, sq'.lift_fst _ _ _, sq'.lift_snd _ _ _⟩
  have hr : r ≫ transportTo hL sq = 𝟙 P := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, transportTo_comp, Category.id_comp]
      exact (Category.assoc _ _ _).symm.trans (hL₁ (r ≫ withArrow γ q) a h₁
        ((congrArg (· ≫ nerveMap (toArrows γ)) h₂).trans hd.symm))
    · rw [Category.assoc, transportTo_comp']
      exact congrArg (· ≫ nerveMap (Comma.snd _ _)) h₂
  have hv : (a ≫ S ≫ g) ≫ fibredSectionsProj _ _ =
      (d ≫ nerveMap (toArrows γ)) ≫ nerveMap Arrow.leftFunc :=
    (congrArg (a ≫ ·) hS).trans (congrArg (· ≫ nerveMap Arrow.leftFunc) hd)
  have e₂ := fibredValue_fibredRestriction (IsPullback.of_hasPullback (arrowTargets p)
    (nerveMap (toArrows γ))) (a ≫ S ≫ g) d hv
  have e₃ := fibredValue_fibredLift sq₂ (transportTo hL sq ≫ G) (transportTo_comp_comp hL sq hG)
    (fun k _ _ => hGc _ (isCoCartesianEdge_transportTo hL hLc sq _ (isCoCartesianEdge_σ hq.1 k)))
    r h₁ h₂ sq.w
  have e₄ : AreNaturallyEquivalentOver (fibredSectionsProj (toArrows γ ⋙ Arrow.leftFunc)
      (arrowTargetsOf γ p)) ((a ≫ S ≫ g) ≫ fibredRestriction (IsPullback.of_hasPullback _ _))
        (a ≫ S) :=
    CatTransfer.areNaturallyEquivalentOver_comp_left (a ≫ S) hgρ
  have := hp.1
  have e₅ := (areNaturallyEquivalentOver_fibredValue hp₂ e₄ d hv sq.w).comp_of_comm _ _ sq₂.w
  rw [atIdentities, ← Category.assoc, comp_fibredValue a (S ≫ g) hS hd hv, ← e₂, Category.assoc]
  refine (congrArg (AreNaturallyEquivalentOver p _) (e₃.trans ?_)).mp e₅
  rw [← Category.assoc, hr, Category.id_comp]

end Detected

end InfinityCat.DetectedFunctors
