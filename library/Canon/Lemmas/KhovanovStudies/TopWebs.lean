/-
The shift of the web in the top degree of a complex of webs.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Comparison.BulletScalars
import Canon.Lemmas.FoamCategories.Comparison.BulletUnit
import Canon.Lemmas.FoamCategories.Comparison.TopWords
import Canon.Lemmas.FoamCategories.Complexes.RightUnit
import Canon.Lemmas.FoamCategories.Foamation.ImageOfDiagram
import Canon.Lemmas.FoamCategories.Invariance.CrossingDegrees
import Canon.Lemmas.FoamCategories.Invariance.FoamationKilled
import Canon.Lemmas.FoamCategories.Invariance.SlideWord
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# The shift of a web at a top weight

At a weight that every `E_i` takes out of the bounded ones, with scalar foams on its identity web,
the image of a word is a sum of shifted identity webs.  So a web that is not zero determines
its shift.

* `KhovanovStudies.TopWebs.nonempty_killedWord_image`: the image of a word is the shifted web.
* `KhovanovStudies.TopWebs.shift_unique`: at a top weight the shift of a web is unique.
* `KhovanovStudies.TopWebs.top_shifted_glRickard`: the end of a shifted inverse Rickard complex.
* `KhovanovStudies.TopWebs.HasTopWeb`: the complex ends in a degree with a given shifted web, and
  `KhovanovStudies.TopWebs.HasTopWeb.hcomp`: these ends compose, degrees and shifts adding.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
open FoamCat

noncomputable section

namespace KhovanovStudies.TopWebs

variable {k : Type u} [Field k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- The image of a shifted word without unbounded weights is the shifted web of its rungs. -/
theorem nonempty_killedWord_image (hΦ : IsFoamation n Φ)
    (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    Nonempty ((hΦ.killedLift lam mu).obj (killedWord (k := k) n w lam mu hw t) ≅
      (Idempotents.toKaroubi _).obj
        (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) t)) := by
  obtain ⟨ι, -⟩ := hΦ.images
  let P : GlCompletedHom (k := k) lam mu := Shifted.shiftObj (B := CategorifiedGl.Diagrams k m)
    (homMk w hw : U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam ⟶
      U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu) t
  have hp : P.p = 𝟙 P.X := by
    funext x y
    obtain ⟨⟩ := x
    obtain ⟨⟩ := y
    exact (Mat_.id_apply_self P.X PUnit.unit).symm
  have hm : Φ.map₂ P.p = 𝟙 (Φ.map P.X) := (congrArg Φ.map₂ hp).trans (Φ.map₂_id _)
  refine ⟨?_ ≪≫ (Idempotents.toKaroubi _).mapIso (ι w lam mu hw t)⟩
  exact
    { hom := ⟨𝟙 (Φ.map P.X), by
        change Φ.map₂ P.p ≫ 𝟙 _ ≫ 𝟙 _ = _
        rw [hm]
        simp only [Category.id_comp]⟩
      inv := ⟨𝟙 (Φ.map P.X), by
        change 𝟙 _ ≫ 𝟙 _ ≫ Φ.map₂ P.p = _
        rw [hm]
        simp only [Category.id_comp]⟩
      hom_inv_id := Idempotents.Karoubi.hom_ext _ _ ((Category.id_comp _).trans hm.symm)
      inv_hom_id := Idempotents.Karoubi.hom_ext _ _ (Category.id_comp _) }

/-- The foams of `nFoam•` on the image of a shifted identity are those on the shifted identity
web. -/
theorem nonempty_bullet_unit (hΦ : IsFoamation n Φ) {lam : Fin m → ℤ} (hb : IsBounded n lam)
    (t : ℤ) :
    Nonempty ((toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).obj
        ((hΦ.killedLift lam lam).obj (killedWord (k := k) n [] lam lam rfl t)) ≅
      (toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).obj
        (qIdentity (Φ.obj (glWeight k lam)) (-t))) := by
  obtain ⟨e⟩ := nonempty_killedWord_image hΦ [] lam lam rfl t
  have ho : eraseObject (underObj (Φ.obj (glWeight k lam))) ≠ none := by
    rw [hΦ.obj_weight lam, eraseObject_foamObj, if_pos hb]
    exact Option.some_ne_none _
  have hl : LeadsTo (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam)) (rungWord n [] lam) :=
    ⟨rfl, ho⟩
  have hw : webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam)) (rungWord n [] lam) t =
      Shifted.oneSum (Shifted.Hom.mk (𝟙 (underObj (Φ.obj (glWeight k lam)))) t) := by
    rw [webSum_of_leadsTo t hl]
    exact congrArg (fun f => Shifted.oneSum (Shifted.Hom.mk f t))
      (FoamTwoCategory.word_injective rfl)
  exact ⟨(toBullet _ _).mapIso (e ≪≫ (Idempotents.toKaroubi _).mapIso (eqToIso hw) ≪≫
    eqToIso (congrArg (fun r => (Idempotents.toKaroubi _).obj
      (Shifted.oneSum (Shifted.Hom.mk (𝟙 (underObj (Φ.obj (glWeight k lam)))) r)))
        (neg_neg t).symm))⟩

/-- With scalar foams on its identity web a bounded weight keeps its identity. -/
theorem unitSurvives (hΦ : IsFoamation n Φ) {lam : Fin m → ℤ} (hb : IsBounded n lam)
    (hs : HasScalarEnd k n (eraseZeros (labels lam))) : UnitSurvives k n lam := by
  intro t e
  obtain ⟨e'⟩ := nonempty_bullet_unit hΦ hb t
  have := completedFunctor_additive Φ hΦ.additive lam lam
  have : (hΦ.killedLift lam lam).Additive := liftObjectQuotient_additive
    (completedFunctor Φ lam lam) fun _ hz => hΦ.id_completedFunctor_eq_zero hz
  have ho : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) =
      some (eraseZeros (labels lam)) := by
    rw [hΦ.obj_weight lam]
    exact (eraseObject_foamObj _ k lam).trans (if_pos hb)
  have hz : Limits.IsZero (killedWord (k := k) n [] lam lam rfl t) :=
    (Limits.IsZero.iff_id_eq_zero _).2 e
  exact hs.id_qIdentity_ne_zero ho (-t) ((Limits.IsZero.iff_id_eq_zero _).1
    (((toBullet _ _).map_isZero ((hΦ.killedLift lam lam).map_isZero hz)).of_iso e'.symm))

/-- If the images of two objects of given multiplicities are isomorphic, every level of the one
is a level of the other. -/
theorem exists_level_eq (hΦ : IsFoamation n Φ) {lam : Fin m → ℤ} (hb : IsBounded n lam)
    (hs : HasScalarEnd k n (eraseZeros (labels lam)))
    {X X' : killedWeight (k := k) n lam ⟶ killedWeight n lam} {M M' : Type} [Fintype M]
    [Fintype M'] [DecidableEq M] [DecidableEq M'] {d : M → ℤ} {d' : M' → ℤ}
    (D : Decomposition Finset.univ
      (fun a => killedWord (k := k) n [] lam lam rfl (d a)) (𝟙 X))
    (D' : Decomposition Finset.univ
      (fun a => killedWord (k := k) n [] lam lam rfl (d' a)) (𝟙 X'))
    (e : (hΦ.killedLift lam lam).obj X ≅ (hΦ.killedLift lam lam).obj X') (a : M) :
    ∃ b, d' b = d a := by
  have := completedFunctor_additive Φ hΦ.additive lam lam
  have : (hΦ.killedLift lam lam).Additive := liftObjectQuotient_additive
    (completedFunctor Φ lam lam) fun _ hz => hΦ.id_completedFunctor_eq_zero hz
  have ho : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) =
      some (eraseZeros (labels lam)) := by
    rw [hΦ.obj_weight lam]
    exact (eraseObject_foamObj _ k lam).trans (if_pos hb)
  let T : (completedObj Φ lam ⟶ completedObj Φ lam) ⥤
      Idempotents.Karoubi (bulletObj (Φ.obj (glWeight k lam)) ⟶
        bulletObj (Φ.obj (glWeight k lam))) :=
    toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))
  have : T.Additive := toBullet_additive _ _
  let G := hΦ.killedLift lam lam ⋙ T
  have : G.Additive := ⟨fun {_ _ f g} => by simp only [G, Functor.comp_map, Functor.map_add]⟩
  obtain ⟨u⟩ := nonempty_bullet_unit hΦ hb (d a)
  by_contra hne
  push Not at hne
  let i := (toBullet (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam))).mapIso e
  have hψ : i.inv ≫ G.map (D.proj a) ≫ u.hom = 0 := by
    have hX : (∑ b, G.map (D'.proj b) ≫ G.map (D'.incl b)) = 𝟙 (G.obj X') :=
      (Finset.sum_congr rfl fun b _ => (G.map_comp _ _).symm).trans
        ((G.map_sum _ _).symm.trans ((congrArg G.map D'.sum_proj_incl).trans (G.map_id _)))
    refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hX.symm).trans ?_)
    refine (Preadditive.sum_comp ..).trans (Finset.sum_eq_zero fun b _ => ?_)
    obtain ⟨v⟩ := nonempty_bullet_unit hΦ hb (d' b)
    have h0 : v.inv ≫ G.map (D'.incl b) ≫ i.inv ≫ G.map (D.proj a) ≫ u.hom = 0 :=
      hs.qIdentity_hom_eq_zero ho (fun h => hne b (by omega)) _
    refine (Category.assoc _ _ _).trans ((congrArg (G.map (D'.proj b) ≫ ·) ?_).trans
      Limits.comp_zero)
    exact (cancel_epi v.inv).1 (h0.trans Limits.comp_zero.symm)
  have hu : u.hom = 0 := by
    have h1 : G.map (D.proj a) ≫ u.hom = 0 :=
      (cancel_epi i.inv).1 (hψ.trans Limits.comp_zero.symm)
    refine (Category.id_comp _).symm.trans ?_
    refine (congrArg (· ≫ u.hom) ((G.map_comp _ _).symm.trans
      ((congrArg G.map (D.incl_proj_self a (Finset.mem_univ a))).trans (G.map_id _))).symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans Limits.comp_zero)
  exact hs.id_qIdentity_ne_zero ho (-d a)
    (u.inv_hom_id.symm.trans ((congrArg (u.inv ≫ ·) hu).trans Limits.comp_zero))

/-- A product of divided powers with a further shift. -/
theorem nonempty_glShift_divPow (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) (s t : ℤ) :
    Nonempty ((glShift lam mu t).obj (glDivPowObj (k := k) w lam mu hw s) ≅
      glDivPowObj (k := k) w lam mu hw (s + t)) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  let V := fun T : ℤ => Shifted.idemObj (U.word k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) w lam mu hw) T
    (U.divIdem k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) w lam mu hw)
    (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) w lam mu hw)
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k)
      w lam mu hw)
  exact ⟨(eqToIso (congrArg V (add_assoc (divShift (glCartan m) w) s t)) :)⟩

/-- A web that leads between two sequences is not zero. -/
theorem not_isZero_web [CharZero k] {a b : NFoam k n} {w : List WebStep} (hl : LeadsTo a b w)
    (t : ℤ) : ¬ Limits.IsZero ((Idempotents.toKaroubi (a ⟶ b)).obj (webSum a b w t)) := fun hz => by
  rw [webSum_of_leadsTo t hl] at hz
  have h' := congrArg Idempotents.Karoubi.Hom.f ((Limits.IsZero.iff_id_eq_zero _).1 hz)
  exact NFoamDiagrams.id_ne_zero _ (fun e => hl.2 (hl.1.symm.trans e)) (congrArg Subtype.val
    ((Mat_.id_apply_self (Shifted.oneSum (Shifted.Hom.mk (FoamTwoCategory.web _ hl.1) t))
      PUnit.unit).symm.trans (congrFun (congrFun h' PUnit.unit) PUnit.unit)))

/-- **At a top weight a web that is not zero determines its shift.** -/
theorem shift_unique [CharZero k] (hΦ : IsFoamation n Φ) {lam : Fin m → ℤ} (hb : IsBounded n lam)
    (hs : HasScalarEnd k n (eraseZeros (labels lam)))
    (htop : ∀ i : Fin (m - 1), ¬ IsBounded n (act (glRoot m) (1, i) lam))
    {w : List (Letter (Fin (m - 1)))} (hw : wordAct (act (glRoot m)) w lam = lam)
    (hl : LeadsTo (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam)) (rungWord n w lam))
    {t t' : ℤ}
    (e : Nonempty ((Idempotents.toKaroubi _).obj
        (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam)) (rungWord n w lam) t) ≅
      (Idempotents.toKaroubi _).obj
        (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam)) (rungWord n w lam) t'))) :
    t = t' := by
  obtain ⟨e⟩ := e
  obtain ⟨P, hP⟩ := exists_wordMultiplicity_of_top (unitSurvives hΦ hb hs) htop w
  obtain ⟨i⟩ := nonempty_killedWord_image hΦ w lam lam hw t
  obtain ⟨i'⟩ := nonempty_killedWord_image hΦ w lam lam hw t'
  obtain ⟨M, _, _, d, ⟨D⟩, hd⟩ := hP hw t
  obtain ⟨M', _, _, d', ⟨D'⟩, hd'⟩ := hP hw t'
  have key : ∀ {N : Type} [Fintype N] (f : N → ℤ) {u : ℤ},
      (∑ j, LaurentPolynomial.T (f j) : LaurentPolynomial ℤ) = LaurentPolynomial.T u * P →
      ∀ z : ℤ, (∃ j, f j = z) ↔ P.coeff (z - u) ≠ 0 := fun f u hf z => by
    have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff z) hf
    rw [sum_T_apply, LaurentPolynomial.T, show z = u + (z - u) by ring,
      AddMonoidAlgebra.coeff_single_mul_add, one_mul] at hc
    rw [show u + (z - u) = z by ring] at hc
    rw [← hc, Ne, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp
  have step : ∀ z, P.coeff (z - t) ≠ 0 ↔ P.coeff (z - t') ≠ 0 := fun z => by
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := (key d hd z).2 hz
      obtain ⟨b, hb'⟩ := exists_level_eq hΦ hb hs D D' (i ≪≫ e ≪≫ i'.symm) a
      exact (key d' hd' z).1 ⟨b, hb'.trans ha⟩
    · intro hz
      obtain ⟨a, ha⟩ := (key d' hd' z).2 hz
      obtain ⟨b, hb'⟩ := exists_level_eq hΦ hb hs D' D (i ≪≫ e ≪≫ i'.symm).symm a
      exact (key d hd z).1 ⟨b, hb'.trans ha⟩
  have hne : P.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have hM : IsEmpty M := ⟨fun a => (key d hd (d a)).1 ⟨a, rfl⟩ (by rw [h0]; rfl)⟩
    have := completedFunctor_additive Φ hΦ.additive lam lam
    have : (hΦ.killedLift lam lam).Additive := liftObjectQuotient_additive
      (completedFunctor Φ lam lam) fun _ hz => hΦ.id_completedFunctor_eq_zero hz
    exact not_isZero_web hl t (((hΦ.killedLift lam lam).map_isZero
      ((Limits.IsZero.iff_id_eq_zero _).2 (D.sum_proj_incl.symm.trans
        (Fintype.sum_empty _)))).of_iso i.symm)
  obtain ⟨z, hz, hmax⟩ := P.coeff.support.exists_max_image id hne
  rw [Finsupp.mem_support_iff] at hz
  have h₁ : P.coeff (z + t - t') ≠ 0 := (step (z + t)).1 (by rwa [add_sub_cancel_right])
  have h₂ : P.coeff (z + t' - t) ≠ 0 := (step (z + t')).2 (by rwa [add_sub_cancel_right])
  have l₁ := hmax _ (Finsupp.mem_support_iff.2 h₁)
  have l₂ := hmax _ (Finsupp.mem_support_iff.2 h₂)
  simp only [id] at l₁ l₂
  omega

/-- The image of a shifted product of divided powers whose idempotents are identities is the web
of its plain word, shifted. -/
theorem nonempty_divPow_image (hΦ : IsFoamation n Φ) (w : List (ℤˣ × Fin (m - 1) × ℕ))
    (lam mu : Fin m → ℤ) (hw : lam + Udot.wtDiv (glRoot m) w = mu)
    (hid : (seqIdem k (glRoot m) lam w [] : GlCell k m) = 1) (s : ℤ) :
    Nonempty ((completedFunctor Φ lam mu).obj (glDivPowObj (k := k) w lam mu hw s) ≅
      (Idempotents.toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))
        (rungWord n (plainWord w) lam) (divShift (glCartan m) w + s))) := by
  obtain ⟨ι, -⟩ := hΦ.images
  have hx : wordAct (act (glRoot m)) (plainWord w) lam = mu :=
    (wordAct_plainWord (glRoot m) w lam).trans hw
  let T : ℤ := divShift (glCartan m) w + s
  let P := glDivPowObj (k := k) w lam mu hw s
  have hp : P.p = 𝟙 P.X := by
    refine Eq.trans ?_ (glMatrix_one (k := k) (x := plainWord w) hx (s := T))
    exact Mat_.hom_ext _ _ fun p q => Subtype.ext ((glMatrix_glWord_apply (s := T)
      (s' := T) hx hx (one_mem_cells _ _) (by rw [sub_self]; exact one_mem_homogeneousPart)
      p q).trans (cell_congr hid.symm)).symm
  have hm : Φ.map₂ P.p = 𝟙 (Φ.map P.X) := (congrArg Φ.map₂ hp).trans (Φ.map₂_id _)
  refine ⟨?_ ≪≫ (Idempotents.toKaroubi _).mapIso (ι (plainWord w) lam mu hx T)⟩
  exact
    { hom := ⟨𝟙 (Φ.map P.X), by
        change Φ.map₂ P.p ≫ 𝟙 _ ≫ 𝟙 _ = _
        rw [hm]
        simp only [Category.id_comp]⟩
      inv := ⟨𝟙 (Φ.map P.X), by
        change 𝟙 _ ≫ 𝟙 _ ≫ Φ.map₂ P.p = _
        rw [hm]
        simp only [Category.id_comp]⟩
      hom_inv_id := Idempotents.Karoubi.hom_ext _ _ ((Category.id_comp _).trans hm.symm)
      inv_hom_id := Idempotents.Karoubi.hom_ext _ _ (Category.id_comp _) }

/-- A term that composes only with zero terms is the whole composite in its degree. -/
theorem nonempty_hcompComplex_term {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c : B}
    (K : BoundedHomComplex a b) (L : BoundedHomComplex b c) (i j : ℤ)
    (h : ∀ p q, p + q = i + j → p ≠ i → Limits.IsZero (K.1.X p) ∨ Limits.IsZero (L.1.X q)) :
    Nonempty (K.1.X i ≫ L.1.X j ≅ (hcompComplex K L).1.X (i + j)) := by
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  let back : (hcompComplex K L).1.X (i + j) ⟶ K.1.X i ≫ L.1.X j :=
    HomologicalComplex.mapBifunctorDesc fun p q hpq => if hp : p = i then
      eqToHom (by
        have hq : p + q = i + j := hpq
        obtain rfl : q = j := by omega
        subst hp
        rfl) else 0
  refine ⟨⟨HomologicalComplex.ιMapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ)
    i j (i + j) rfl, back, ?_, ?_⟩⟩
  · exact (HomologicalComplex.ι_mapBifunctorDesc _ i j rfl).trans ((dif_pos rfl).trans rfl)
  · refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq => ?_
    have hq : p + q = i + j := hpq
    by_cases hp : p = i
    · obtain rfl : q = j := by omega
      subst hp
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((HomologicalComplex.ι_mapBifunctorDesc _ p q hpq).trans
          ((dif_pos rfl).trans rfl))).trans
          (Category.id_comp _))).trans (Category.comp_id _).symm
    · exact (isZero_obj_obj (precomposing a b c) (h p q hq hp)).eq_of_src _ _

/-- Composites of images of 1-morphisms are images of their composites. -/
theorem nonempty_iso_karoubiComp {B : Type*} [Bicategory B] {a b c : LocalIdempotentCompletion B}
    {W : a.as ⟶ b.as} {V : b.as ⟶ c.as} {P : a ⟶ b} {Q : b ⟶ c}
    (e : ((Idempotents.toKaroubi (a.as ⟶ b.as)).obj W : a ⟶ b) ≅ P)
    (f : ((Idempotents.toKaroubi (b.as ⟶ c.as)).obj V : b ⟶ c) ≅ Q) :
    Nonempty (((Idempotents.toKaroubi (a.as ⟶ c.as)).obj (W ≫ V) : a ⟶ c) ≅ P ≫ Q) := by
  have h : (Idempotents.toKaroubi (a.as ⟶ c.as)).obj (W ≫ V) =
      karoubiHComp ((Idempotents.toKaroubi (a.as ⟶ b.as)).obj W)
        ((Idempotents.toKaroubi (b.as ⟶ c.as)).obj V) :=
    Idempotents.Karoubi.ext rfl ((Category.comp_id _).trans
      ((show 𝟙 (W ≫ V) = hcomp₂ (𝟙 W) (𝟙 V) by simp [hcomp₂]).trans (Category.id_comp _).symm))
  exact ⟨eqToIso h ≪≫ (whiskerRightIso e _ ≪≫ whiskerLeftIso P f :)⟩

variable (Φ) in
/-- The complex is zero above the degree `d`, where it is the web of the word `w` shifted by
`t`. -/
def HasTopWeb {lam mu : Fin m → ℤ} (K : BoundedHomComplex (completedObj Φ lam) (completedObj Φ mu))
    (d : ℤ) (w : List (Letter (Fin (m - 1)))) (t : ℤ) : Prop :=
  wordAct (act (glRoot m)) w lam = mu ∧ (∀ p, d < p → Limits.IsZero (K.1.X p)) ∧
    Nonempty ((Idempotents.toKaroubi _).obj
      (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) t) ≅ K.1.X d)

/-- The ends of two complexes compose: degrees and shifts add and the words concatenate. -/
theorem HasTopWeb.hcomp (hΦ : IsFoamation n Φ) {lam mu nu : Fin m → ℤ}
    {K : BoundedHomComplex (completedObj Φ lam) (completedObj Φ mu)}
    {L : BoundedHomComplex (completedObj Φ mu) (completedObj Φ nu)} {d e : ℤ}
    {w v : List (Letter (Fin (m - 1)))} {t s : ℤ} (hK : HasTopWeb Φ K d w t)
    (hL : HasTopWeb Φ L e v s) : HasTopWeb Φ (hcompComplex K L) (d + e) (v ++ w) (t + s) := by
  obtain ⟨hw, hKz, ⟨a⟩⟩ := hK
  obtain ⟨hv, hLz, ⟨b⟩⟩ := hL
  have hvw : wordAct (act (glRoot m)) (v ++ w) lam = nu := by rw [wordAct_append, hw, hv]
  refine ⟨hvw, fun p hp => isZero_hcompComplex_X _ _ p fun i j hij => ?_, ?_⟩
  · by_cases hi : d < i
    · exact .inl (hKz i hi)
    · exact .inr (hLz j (by omega))
  obtain ⟨ι, -, hc, -⟩ := hΦ.images
  have := exists_inv_glMatrix_one (k := k) hw hv t s
  have : IsIso (foamMatrix 1
      (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k nu)) (rungWord n (v ++ w) lam) (t + s))
      (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) t ≫
        webSum (Φ.obj (glWeight k mu)) (Φ.obj (glWeight k nu)) (rungWord n v mu) s)) := by
    rw [← hc w v lam mu nu hw hv t s]
    infer_instance
  let W := webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) t
  let V := webSum (Φ.obj (glWeight k mu)) (Φ.obj (glWeight k nu)) (rungWord n v mu) s
  obtain ⟨h⟩ := nonempty_iso_karoubiComp (W := W) (V := V) a b
  obtain ⟨c⟩ := nonempty_hcompComplex_term K L d e fun p q hpq hp => by
    by_cases hi : d < p
    · exact .inl (hKz p hi)
    · exact .inr (hLz q (by omega))
  exact ⟨(Idempotents.toKaroubi _).mapIso (asIso (foamMatrix 1 _ (W ≫ V))) ≪≫
    (h ≪≫ c :)⟩

/-- Composing with an identity on the right does not change the end of a complex. -/
theorem HasTopWeb.hcomp_identity {lam mu : Fin m → ℤ}
    {K : BoundedHomComplex (completedObj Φ lam) (completedObj Φ mu)} {d : ℤ}
    {w : List (Letter (Fin (m - 1)))} {t : ℤ} (hK : HasTopWeb Φ K d w t) :
    HasTopWeb Φ (hcompComplex K (identityComplex (completedObj Φ mu))) d w t := by
  obtain ⟨hw, hz, ⟨e⟩⟩ := hK
  let u := hcompComplexRightUnitor K
  exact ⟨hw, fun p hp => (hz p hp).of_iso ((HomologicalComplex.eval _ _ p).mapIso u),
    ⟨e ≪≫ ((HomologicalComplex.eval _ _ d).mapIso u).symm⟩⟩

/-- A product of divided powers alone in degree `0` ends with its web. -/
theorem top_glWordComplex (hΦ : IsFoamation n Φ) (w : List (ℤˣ × Fin (m - 1) × ℕ))
    (lam mu : Fin m → ℤ) (hw : lam + Udot.wtDiv (glRoot m) w = mu)
    (hid : (seqIdem k (glRoot m) lam w [] : GlCell k m) = 1) :
    (∀ p : ℤ, 0 < p → Limits.IsZero ((completedFunctor Φ lam mu).obj
        ((glWordComplex (k := k) w lam mu).X p))) ∧
      Nonempty ((Idempotents.toKaroubi _).obj (webSum (Φ.obj (glWeight k lam))
          (Φ.obj (glWeight k mu)) (rungWord n (plainWord w) lam) (divShift (glCartan m) w)) ≅
        (completedFunctor Φ lam mu).obj ((glWordComplex (k := k) w lam mu).X 0)) := by
  have := completedFunctor_additive Φ hΦ.additive lam mu
  refine ⟨fun p hp => Functor.map_isZero _
    (HomologicalComplex.isZero_single_obj_X _ 0 _ p (by omega)), ?_⟩
  obtain ⟨e₀⟩ : Nonempty ((glWordComplex (k := k) w lam mu).X 0 ≅
      glDividedPower w lam mu hw) := by
    simp only [glWordComplex, dif_pos hw]
    exact ⟨HomologicalComplex.singleObjXSelf _ 0 _⟩
  obtain ⟨e⟩ := nonempty_divPow_image hΦ w lam mu hw hid 0
  rw [add_zero] at e
  exact ⟨e.symm ≪≫ (completedFunctor Φ lam mu).mapIso
    ((eqToIso (glDividedPower_eq_glDivPowObj w lam mu hw)).symm ≪≫ e₀.symm)⟩

/-- An inverse Rickard complex has nothing above degree `0`, where it is the web of its one block,
shifted by the quantum shift applied to it. -/
theorem top_glRickard_true (hΦ : IsFoamation n Φ) (i : Fin (m - 1)) (lam : Fin m → ℤ) (ε : ℤˣ)
    (a : ℕ) (hε : rickardInvSign ((ReductiveDatum.gl m).coroot i lam) = ε)
    (ha : ((ReductiveDatum.gl m).coroot i lam).natAbs = a)
    (hid : (seqIdem k (glRoot m) lam (twoBlock ε i 0 a) [] : GlCell k m) = 1) (q : ℤ) :
    (∀ p : ℤ, 0 < p → Limits.IsZero ((completedFunctor Φ lam (glReflect i lam)).obj
        ((glShift lam (glReflect i lam) q).obj ((glRickard (k := k) i lam true).X p)))) ∧
      Nonempty ((Idempotents.toKaroubi _).obj (webSum (Φ.obj (glWeight k lam))
          (Φ.obj (glWeight k (glReflect i lam))) (rungWord n (plainWord (twoBlock ε i 0 a)) lam)
          (divShift (glCartan m) (twoBlock ε i 0 a) + (0 + q))) ≅
        (completedFunctor Φ lam (glReflect i lam)).obj
          ((glShift lam (glReflect i lam) q).obj ((glRickard (k := k) i lam true).X 0))) := by
  subst hε ha
  have := completedFunctor_additive Φ hΦ.additive lam (glReflect i lam)
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, p = Int.ofNat (r + 1) := ⟨p.toNat - 1, by simp; omega⟩
    exact Functor.map_isZero _ ((glShift lam _ q).map_isZero (isZero_reflectZero ..))
  · obtain ⟨e'⟩ := nonempty_glShift_divPow (k := k) _ lam _
      (add_wtDiv_twoBlock (glRoot m) (ReductiveDatum.gl m).coroot
        (rickardInvSign_mul ((ReductiveDatum.gl m).coroot i lam) 0)) 0 q
    obtain ⟨e⟩ := nonempty_divPow_image hΦ _ lam _
      (add_wtDiv_twoBlock (glRoot m) (ReductiveDatum.gl m).coroot
        (rickardInvSign_mul ((ReductiveDatum.gl m).coroot i lam) 0)) hid (0 + q)
    exact ⟨e.symm ≪≫ (completedFunctor Φ lam _).mapIso e'.symm⟩

/-- An inverse Rickard complex with a homological shift `h` and a quantum shift `q` ends in the
degree `-h`, with its one block shifted by `q`. -/
theorem top_shifted_glRickard (hΦ : IsFoamation n Φ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (hc : glReflect i lam = mu) (ε : ℤˣ) (a : ℕ)
    (hε : rickardInvSign ((ReductiveDatum.gl m).coroot i lam) = ε)
    (ha : ((ReductiveDatum.gl m).coroot i lam).natAbs = a)
    (hid : (seqIdem k (glRoot m) lam (twoBlock ε i 0 a) [] : GlCell k m) = 1) (h q : ℤ)
    {C : CochainComplex (GlCompletedHom (k := k) lam mu) ℤ}
    (hC : C = hc ▸ (shiftFunctor (CochainComplex (GlCompletedHom (k := k) lam (glReflect i lam)) ℤ)
      h).obj (((glShift lam (glReflect i lam) q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (glRickard i lam true))) {d t : ℤ} (hd : d + h = 0)
    (ht : divShift (glCartan m) (twoBlock ε i 0 a) + (0 + q) = t) :
    (∀ p : ℤ, d < p → Limits.IsZero ((completedFunctor Φ lam mu).obj (C.X p))) ∧
      Nonempty ((Idempotents.toKaroubi _).obj (webSum (Φ.obj (glWeight k lam))
          (Φ.obj (glWeight k mu)) (rungWord n (plainWord (twoBlock ε i 0 a)) lam) t) ≅
        (completedFunctor Φ lam mu).obj (C.X d)) := by
  subst hc ht hC
  obtain ⟨hz, ⟨e⟩⟩ := top_glRickard_true hΦ i lam ε a hε ha hid q
  exact ⟨fun p hp => hz (p + h) (by omega), ⟨e ≪≫ eqToIso (congrArg
    (fun z => (completedFunctor Φ lam (glReflect i lam)).obj
      ((glShift lam (glReflect i lam) q).obj ((glRickard (k := k) i lam true).X z))) hd).symm⟩⟩

/-- A crossing with an inverse Rickard complex ends in the degree opposite to its shift, with its
one block carrying that shift. -/
theorem top_glCrossingComplex (hΦ : IsFoamation n Φ) {n' : ℕ} (x y : Strand n') (i : Fin (m - 1))
    (lam mu : Fin m → ℤ) (hc : glReflect i lam = mu) (ε : ℤˣ) (a : ℕ)
    (hε : rickardInvSign ((ReductiveDatum.gl m).coroot i lam) = ε)
    (ha : ((ReductiveDatum.gl m).coroot i lam).natAbs = a)
    (hid : (seqIdem k (glRoot m) lam (twoBlock ε i 0 a) [] : GlCell k m) = 1) {d t : ℤ}
    (hd : d + crossingShift x y true = 0)
    (ht : divShift (glCartan m) (twoBlock ε i 0 a) + (0 + crossingShift x y true) = t) :
    (∀ p : ℤ, d < p → Limits.IsZero ((completedFunctor Φ lam mu).obj
        ((glCrossingComplex (k := k) x y true i lam mu).X p))) ∧
      Nonempty ((Idempotents.toKaroubi _).obj (webSum (Φ.obj (glWeight k lam))
          (Φ.obj (glWeight k mu)) (rungWord n (plainWord (twoBlock ε i 0 a)) lam) t) ≅
        (completedFunctor Φ lam mu).obj ((glCrossingComplex (k := k) x y true i lam mu).X d)) :=
  top_shifted_glRickard hΦ i lam mu hc ε a hε ha hid (crossingShift x y true)
    (crossingShift x y true) (dif_pos hc) hd ht

end KhovanovStudies.TopWebs

end
