/-
The terms of the complexes of link diagrams are sums of shifted webs.
-/
import Canon.Lemmas.FoamCategories.Foamation.ImageOfDiagram
import Canon.Lemmas.FoamCategories.Invariance.BlockRetracts
import Canon.Lemmas.FoamCategories.Invariance.CompletedComposition
import Canon.Lemmas.FoamCategories.Invariance.DirectComplex
import Canon.Lemmas.FoamCategories.Invariance.FoamationKilled
import Canon.Lemmas.FoamCategories.Invariance.WebSums
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# The images of products of divided powers are sums of shifted webs

The idempotent of a block of letters between bounded weights splits through one web by foams of
opposite degrees, so a foamation sends a shifted product of divided powers to a shifted web or
to zero.

* `FoamCat.exists_iso_webSum_of_retract`: the isomorphism a retract of foams gives.
* `FoamCat.IsFoamation.mem_essImage_of_hasRetract`: an idempotent diagram with a retract.
* `FoamCat.IsFoamation.mem_essImage_divPowObj`: shifted products of divided powers.
* `FoamCat.IsFoamation.exists_iso_foamComplex_term`: the terms of the complex of a diagram.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Idempotents
  FoamCat.FoamHomogeneous

noncomputable section

open scoped ZeroObject

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- Matrices of equal foams of the degree required are equal. -/
theorem foamMatrix_eq_of_foamEq {a b : NFoam k n} {w w' : List WebStep} {s s' : ℤ}
    {ρ σ : FoamCell k} (hρ : ρ ∈ foamCells k n (eraseObject (underObj a)) w w')
    (hσ : σ ∈ foamCells k n (eraseObject (underObj a)) w w')
    (dρ : ρ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (dσ : σ ∈ PreCell.homogeneousPart k FoamGen.degree (s - s'))
    (h : FoamEq k n (eraseObject (underObj a)) w w' ρ σ) :
    foamMatrix ρ (webSum a b w s) (webSum a b w' s') =
      foamMatrix σ (webSum a b w s) (webSum a b w' s') := by
  refine matrix_ext_of_index fun p q => ?_
  have hw := leadsTo_of_index p
  have hw' := leadsTo_of_index q
  revert p q
  rw [webSum_of_leadsTo s hw, webSum_of_leadsTo s' hw']
  intro p q
  rw [foamMatrix_oneSum_apply dρ p q, foamMatrix_oneSum_apply dσ p q]
  exact (FoamTwoCategory.foam_eq_foam_iff (f := FoamTwoCategory.web w hw.1)
    (g := FoamTwoCategory.web w' hw'.1) hρ hσ).2 h

/-- The image of a word through an unbounded weight is zero. -/
theorem IsFoamation.isZero_completedFunctor_of_not_bounded (hΦ : IsFoamation n Φ)
    {lam mu : Fin m → ℤ} {x : List (Letter (Fin (m - 1)))}
    (hx : wordAct (act (glRoot m)) x lam = mu) (hb : ¬ WordBounded n x lam) {T : ℤ}
    {p : glWord k x lam mu hx T ⟶ glWord k x lam mu hx T} (hp : p ≫ p = p) :
    Limits.IsZero ((completedFunctor Φ lam mu).obj
      (⟨glWord k x lam mu hx T, p, hp⟩ : GlCompletedHom (k := k) lam mu)) := by
  obtain ⟨ι, hι⟩ := hΦ.exists_isCoherent
  have hz : Limits.IsZero (Φ.map (glWord k x lam mu hx T)) := by
    refine Limits.IsZero.of_iso ?_ (ι x lam mu hx T)
    rw [webSum_of_not_leadsTo T (hι.not_leadsTo hb)]
    refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
    funext e
    exact e.elim
  refine (Limits.IsZero.iff_id_eq_zero _).2 (Idempotents.Karoubi.hom_ext _ _ ?_)
  exact hz.eq_of_src _ _

/-- **An idempotent diagram with a retract of foams goes to the shifted web**, by the two foams
of the retract after the isomorphisms of the foamation. -/
theorem exists_iso_webSum_of_retract {ι : FoamationIso Φ} (hι : IsCoherent ι) {lam mu : Fin m → ℤ}
    {x : List (Letter (Fin (m - 1)))} (hx : wordAct (act (glRoot m)) x lam = mu)
    {γ : GlCell k m} (hγ : γ ∈ glCells k lam x x)
    (hd : γ ∈ PreCell.homogeneousPart k (glDegree m) 0) {T : ℤ}
    {p : glWord k x lam mu hx T ⟶ glWord k x lam mu hx T} (hp : p ≫ p = p)
    (hpγ : p = glMatrix γ (glWord k x lam mu hx T) (glWord k x lam mu hx T))
    {W : List WebStep} {u v : FoamCell k} {d : ℤ}
    (hu : u ∈ foamCells k n (weightLabels n lam) W (rungWord n x lam))
    (hv : v ∈ foamCells k n (weightLabels n lam) (rungWord n x lam) W)
    (du : IsDeg u (-d)) (dv : IsDeg v d) (h₁ : FoamEq k n (weightLabels n lam) W W (u * v) 1)
    (h₂ : FoamEq k n (weightLabels n lam) (rungWord n x lam) (rungWord n x lam) (v * u)
      (diagramFoam n k lam γ)) :
    ∃ e : (completedFunctor Φ lam mu).obj
        (⟨glWord k x lam mu hx T, p, hp⟩ : GlCompletedHom (k := k) lam mu) ≅
        (toKaroubi _).obj (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) W (T - d)),
      e.hom.f = (ι x lam mu hx T).hom ≫ foamMatrix v (webSum _ _ (rungWord n x lam) T)
          (webSum _ _ W (T - d)) ∧
        e.inv.f = foamMatrix u (webSum _ _ W (T - d)) (webSum _ _ (rungWord n x lam) T) ≫
          (ι x lam mu hx T).inv := by
  subst hpγ
  obtain ⟨hec, hed, he⟩ := isImage_diagramFoam hι hx hx hγ (s := T) (s' := T)
    (by rwa [sub_self])
  have ho : eraseObject (underObj (Φ.obj (glWeight k lam))) = weightLabels n lam :=
    hι.eraseObject_obj
  let a := Φ.obj (glWeight k lam)
  let b := Φ.obj (glWeight k mu)
  rw [← ho] at hu hv h₁ h₂
  have duv : u ∈ PreCell.homogeneousPart k FoamGen.degree (T - d - T) := by
    rw [show T - d - T = -d by ring]; exact du.mem
  have dvu : v ∈ PreCell.homogeneousPart k FoamGen.degree (T - (T - d)) := by
    rw [sub_sub_cancel]; exact dv.mem
  have hed' : diagramFoam n k lam γ ∈ foamCells k n (eraseObject (underObj a))
      (rungWord n x lam) (rungWord n x lam) := hec
  let A := foamMatrix u (webSum a b W (T - d)) (webSum a b (rungWord n x lam) T)
  let B := foamMatrix v (webSum a b (rungWord n x lam) T) (webSum a b W (T - d))
  let E := foamMatrix (diagramFoam n k lam γ) (webSum a b (rungWord n x lam) T)
    (webSum a b (rungWord n x lam) T)
  have hue : FoamEq k n (eraseObject (underObj a)) W (rungWord n x lam)
      (u * diagramFoam n k lam γ) u := by
    refine (FoamEq.mul_left hu h₂).symm.trans ?_
    rw [← mul_assoc]
    simpa using h₁.mul_right hu
  have hev : FoamEq k n (eraseObject (underObj a)) (rungWord n x lam) W
      (diagramFoam n k lam γ * v) v := by
    refine (h₂.mul_right hv).symm.trans ?_
    rw [mul_assoc]
    simpa using FoamEq.mul_left hv h₁
  have eAB : A ≫ B = 𝟙 _ := by
    rw [foamMatrix_comp hu duv hv dvu, ← foamMatrix_one]
    exact foamMatrix_eq_of_foamEq (mul_mem_cells hu hv) (one_mem_cells _ _)
      (by rw [← sub_add_sub_cancel (T - d) T (T - d)]; exact mul_mem_homogeneousPart duv dvu)
      (one_mem_homogeneousPart_sub _) h₁
  have eBA : B ≫ A = E := by
    rw [foamMatrix_comp hv dvu hu duv]
    exact foamMatrix_eq_of_foamEq (mul_mem_cells hv hu) hed'
      (by rw [← sub_add_sub_cancel T (T - d) T]; exact mul_mem_homogeneousPart dvu duv) hed h₂
  have eAE : A ≫ E = A := by
    rw [foamMatrix_comp hu duv hed' hed]
    exact foamMatrix_eq_of_foamEq (mul_mem_cells hu hed') hu
      (by rw [← sub_add_sub_cancel (T - d) T T]; exact mul_mem_homogeneousPart duv hed) duv hue
  have eEB : E ≫ B = B := by
    rw [foamMatrix_comp hed' hed hv dvu]
    exact foamMatrix_eq_of_foamEq (mul_mem_cells hed' hv) hv
      (by rw [← sub_add_sub_cancel T T (T - d)]; exact mul_mem_homogeneousPart hed dvu) dvu hev
  have hq : Φ.map₂ (glMatrix γ (glWord k x lam mu hx T) (glWord k x lam mu hx T)) =
      (ι x lam mu hx T).hom ≫ E ≫ (ι x lam mu hx T).inv := by
    rw [show E = _ from he.symm]
    simp
  refine ⟨
    { hom := ⟨(ι x lam mu hx T).hom ≫ B, ?_⟩
      inv := ⟨A ≫ (ι x lam mu hx T).inv, ?_⟩
      hom_inv_id := ?_
      inv_hom_id := ?_ }, rfl, rfl⟩
  · change Φ.map₂ _ ≫ ((ι x lam mu hx T).hom ≫ B) ≫ 𝟙 _ = _
    rw [hq, Category.comp_id, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, eEB]
    rfl
  · change 𝟙 _ ≫ (A ≫ (ι x lam mu hx T).inv) ≫ Φ.map₂ _ = _
    rw [hq, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, eAE]
    rfl
  · refine Idempotents.Karoubi.hom_ext _ _ ?_
    change ((ι x lam mu hx T).hom ≫ B) ≫ A ≫ (ι x lam mu hx T).inv = Φ.map₂ _
    rw [hq, Category.assoc, ← Category.assoc B, eBA]
  · refine Idempotents.Karoubi.hom_ext _ _ ?_
    change (A ≫ (ι x lam mu hx T).inv) ≫ (ι x lam mu hx T).hom ≫ B = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc, eAB]

/-- **An idempotent diagram whose foam splits through a web goes to a shifted web.** -/
theorem IsFoamation.mem_essImage_of_hasRetract (hΦ : IsFoamation n Φ) {lam mu : Fin m → ℤ}
    {x : List (Letter (Fin (m - 1)))} (hx : wordAct (act (glRoot m)) x lam = mu)
    {γ : GlCell k m} (hγ : γ ∈ glCells k lam x x)
    (hd : γ ∈ PreCell.homogeneousPart k (glDegree m) 0) {T : ℤ}
    (hp : glMatrix γ (glWord k x lam mu hx T) (glWord k x lam mu hx T) ≫
      glMatrix γ (glWord k x lam mu hx T) (glWord k x lam mu hx T) =
        glMatrix γ (glWord k x lam mu hx T) (glWord k x lam mu hx T))
    (hsplit : WordBounded n x lam → ∃ W,
      HasRetract k n (weightLabels n lam) (rungWord n x lam) W (diagramFoam n k lam γ)) :
    (toKaroubi (Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k mu))).essImage
      ((completedFunctor Φ lam mu).obj
        (⟨glWord k x lam mu hx T, _, hp⟩ : GlCompletedHom (k := k) lam mu)) := by
  by_cases hb : WordBounded n x lam
  swap
  · exact mem_essImage_of_isZero (hΦ.isZero_completedFunctor_of_not_bounded hx hb hp)
  obtain ⟨W, d, u, v, hu, hv, du, dv, h₁, h₂⟩ := hsplit hb
  obtain ⟨ι, hι⟩ := hΦ.exists_isCoherent
  obtain ⟨e, -, -⟩ := exists_iso_webSum_of_retract hι hx hγ hd hp rfl hu hv du dv h₁ h₂
  exact ⟨_, ⟨e.symm⟩⟩

/-- A product of divided powers with a further shift. -/
theorem nonempty_glShift_glDivPowObj (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu) (s t : ℤ) :
    Nonempty ((glShift lam mu t).obj (glDivPowObj (k := k) w lam mu hw s) ≅
      glDivPowObj (k := k) w lam mu hw (s + t)) := by
  let _ := U.grading k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
    (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k)
  have key : ∀ {T T' : ℤ}, T = T' → Nonempty
      (Shifted.idemObj (U.word k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m) w lam mu hw) T
        (U.divIdem k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
          w lam mu hw)
        (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) w lam mu hw)
        (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k)
          w lam mu hw) ≅
      Shifted.idemObj _ T' _
        (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) w lam mu hw)
        (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k)
          w lam mu hw)) := by
    rintro T T' rfl
    exact ⟨Iso.refl _⟩
  exact key (T := divShift (QuantumGroup.glCartan m) w + s + t) (add_assoc _ _ _)

/-- The composite of two shifted products of divided powers is that of the concatenated word. -/
theorem nonempty_glDivPowObj_comp (w w' : List (ℤˣ × Fin (m - 1) × ℕ))
    {lam mu nu : Fin m → ℤ} (hw' : lam + QuantumGroup.Udot.wtDiv (glRoot m) w' = mu)
    (hw : mu + QuantumGroup.Udot.wtDiv (glRoot m) w = nu)
    (hww' : lam + QuantumGroup.Udot.wtDiv (glRoot m) (w ++ w') = nu) (s' s : ℤ) :
    Nonempty (karoubiHComp (glDivPowObj (k := k) w' lam mu hw' s')
        (glDivPowObj (k := k) w mu nu hw s) ≅
      glDivPowObj (k := k) (w ++ w') lam nu hww' (s' + s)) := by
  have e : karoubiHComp (glDivPowObj (k := k) w' lam mu hw' s')
      (glDivPowObj (k := k) w mu nu hw s) =
      karComp (glDivPowObj (k := k) w' lam mu hw' s') (glDivPowObj (k := k) w mu nu hw s) :=
    Karoubi.ext rfl ((Category.comp_id _).trans ((hcomp₂_eq_matCompMap _ _).trans
      (Category.id_comp _).symm))
  rw [e]
  let _ := U.grading k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
    (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k)
  exact Shifted.nonempty_karComp_idem_iso (B := U k (glRoot m)
      (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m))
    (divHom_append w w' lam mu nu hw' hw hww')
    (by simp only [divShift, List.map_append, List.sum_append]; ring)
    (divIdem_append w w' lam mu nu hw' hw hww')
    (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) w' lam mu hw')
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k)
      w' lam mu hw')
    (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) w mu nu hw)
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k)
      w mu nu hw)
    (U.divIdem_comp_self k _ _ _ _ (fun i => glQ_self k i) (w ++ w') lam nu hww')
    (U.divIdem_mem_deg k _ _ _ _ _ _ (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k)
      (w ++ w') lam nu hww')

/-- The idempotent of a divided power in one letter or none has degree zero. -/
theorem seqIdem_mem_homogeneousPart_zero (lam : Fin m → ℤ)
    (w : List (ℤˣ × Fin (m - 1) × ℕ)) :
    (seqIdem k (glRoot m) lam w [] : GlCell k m) ∈
      PreCell.homogeneousPart k (glDegree m) 0 := by
  suffices h : ∀ u, (seqIdem k (glRoot m) lam w u : GlCell k m) ∈
      PreCell.homogeneousPart k (glDegree m) 0 from h []
  induction w with
  | nil => exact fun _ => one_mem_homogeneousPart
  | cons a w ih =>
    intro u
    rw [seqIdem, ← add_zero (0 : ℤ)]
    exact mul_mem_homogeneousPart (blockIdem_mem_homogeneousPart (QuantumGroup.glCartan m) _
      (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) lam a.1 a.2.1 a.2.2 u _)
      (ih _)

/-- The idempotent of a shifted product of divided powers is the diagram of its blocks. -/
theorem glDivPowObj_p_eq (w : List (ℤˣ × Fin (m - 1) × ℕ)) {lam mu : Fin m → ℤ}
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu)
    (hx : wordAct (act (glRoot m)) (plainWord w) lam = mu) (t : ℤ) :
    (glDivPowObj (k := k) w lam mu hw t).p =
      glMatrix (seqIdem k (glRoot m) lam w [])
        (glWord k (plainWord w) lam mu hx (divShift (QuantumGroup.glCartan m) w + t))
        (glWord k (plainWord w) lam mu hx (divShift (QuantumGroup.glCartan m) w + t)) :=
  Mat_.hom_ext _ _ fun p q => Subtype.ext ((glMatrix_glWord_apply
    (s := divShift (QuantumGroup.glCartan m) w + t) (s' := divShift (QuantumGroup.glCartan m) w + t)
    hx hx (seqIdem_mem_cells lam w [])
    (by rw [sub_self]; exact seqIdem_mem_homogeneousPart_zero lam w) p q).trans rfl).symm

/-- **A foamation sends shifted products of divided powers to sums of shifted webs.** -/
theorem IsFoamation.mem_essImage_divPowObj (hΦ : IsFoamation n Φ)
    (hR : RespectsRelations k n m) : ∀ (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
      (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu) (t : ℤ),
      (toKaroubi (Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k mu))).essImage
        ((completedFunctor Φ lam mu).obj (glDivPowObj (k := k) w lam mu hw t)) := by
  have single : ∀ (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
      (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu) (t : ℤ),
      (WordBounded n (plainWord w) lam → ∃ W, HasRetract k n (weightLabels n lam)
        (rungWord n (plainWord w) lam) W (diagramFoam n k lam (seqIdem k (glRoot m) lam w []))) →
      (toKaroubi (Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k mu))).essImage
        ((completedFunctor Φ lam mu).obj (glDivPowObj (k := k) w lam mu hw t)) := by
    intro w lam mu hw t hsplit
    have hγ : (seqIdem k (glRoot m) lam w [] : GlCell k m) ∈
        glCells k lam (plainWord w) (plainWord w) := seqIdem_mem_cells lam w []
    have hd := seqIdem_mem_homogeneousPart_zero (k := k) lam w
    have hx : wordAct (act (glRoot m)) (plainWord w) lam = mu :=
      (wordAct_plainWord (glRoot m) w lam).trans hw
    let T := divShift (QuantumGroup.glCartan m) w + t
    have hP := glDivPowObj_p_eq (k := k) w hw hx t
    have hp := (congrArg₂ (· ≫ ·) hP hP).symm.trans
      ((glDivPowObj (k := k) w lam mu hw t).idem.trans hP)
    have e : glDivPowObj (k := k) w lam mu hw t =
        (⟨glWord k (plainWord w) lam mu hx T, _, hp⟩ : GlCompletedHom (k := k) lam mu) :=
      Karoubi.ext rfl ((Category.comp_id _).trans (hP.trans (Category.id_comp _).symm))
    rw [e]
    exact hΦ.mem_essImage_of_hasRetract hx hγ hd hp hsplit
  intro w
  induction w with
  | nil =>
    intro lam mu hw t
    refine single [] lam mu hw t fun _ => ⟨[], 0, 1, 1, one_mem_cells _ _, one_mem_cells _ _,
      of_eq isDeg_one (by simp), isDeg_one, ?_, ?_⟩
    · simp [FoamEq]
    · simp [FoamEq, seqIdem]
  | cons a w ih =>
    intro lam mu hw t
    have hw' : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = _ := rfl
    have ha : lam + QuantumGroup.Udot.wtDiv (glRoot m) w +
        QuantumGroup.Udot.wtDiv (glRoot m) [a] = mu := by
      rw [← hw]
      simp [QuantumGroup.Udot.wtDiv]
      abel
    obtain ⟨e⟩ := nonempty_glDivPowObj_comp (k := k) [a] w hw' ha hw t 0
    rw [add_zero] at e
    refine Functor.essImage.ofIso ((completedFunctorCompIso Φ _ _).symm ≪≫
      (completedFunctor Φ lam mu).mapIso e) (mem_essImage_comp (ih _ _ hw' t) ?_)
    refine single [a] _ _ ha 0 fun hb => ?_
    simp only [plainWord_cons, seqIdem, mul_one,
      show plainWord ([] : List (ℤˣ × Fin (m - 1) × ℕ)) = [] from rfl, List.append_nil] at hb ⊢
    exact hR.exists_hasRetract_blockIdem a.1 a.2.1 a.2.2 hb.source hb.target

/-- A foamation sends zero objects to zero objects of the completion. -/
theorem IsFoamation.isZero_completedFunctor_obj (hΦ : IsFoamation n Φ) {lam mu : Fin m → ℤ}
    {Z : GlCompletedHom (k := k) lam mu} (hZ : Limits.IsZero Z) :
    Limits.IsZero ((completedFunctor Φ lam mu).obj Z) := by
  have := completedFunctor_additive Φ hΦ.additive lam mu
  exact Functor.map_isZero _ hZ

/-- **The terms of a Rickard complex go to sums of shifted webs.** -/
theorem IsFoamation.mem_essImage_glRickard (hΦ : IsFoamation n Φ)
    (hR : RespectsRelations k n m) (i : Fin (m - 1)) (lam : Fin m → ℤ) (inverse : Bool)
    (t p : ℤ) :
    (toKaroubi (Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k (glReflect i lam)))).essImage
      ((completedFunctor Φ lam (glReflect i lam)).obj
        ((glShift lam (glReflect i lam) t).obj ((glRickard i lam inverse).X p))) := by
  have key : ∀ (w : List (ℤˣ × Fin (m - 1) × ℕ)) (s : ℤ)
      (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = glReflect i lam),
      (toKaroubi (Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k (glReflect i lam)))).essImage
        ((completedFunctor Φ lam (glReflect i lam)).obj
          ((glShift lam (glReflect i lam) t).obj (glDivPowObj w lam _ hw s))) := fun w s hw =>
    (nonempty_glShift_glDivPowObj w lam _ hw s t).elim fun e =>
      Functor.essImage.ofIso ((completedFunctor Φ lam (glReflect i lam)).mapIso e).symm
        (hΦ.mem_essImage_divPowObj hR w lam _ hw _)
  have zero : ∀ Z : GlCompletedHom (k := k) lam (glReflect i lam), Limits.IsZero Z →
      (toKaroubi (Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k (glReflect i lam)))).essImage
        ((completedFunctor Φ lam (glReflect i lam)).obj
          ((glShift lam (glReflect i lam) t).obj Z)) := fun Z hZ =>
    mem_essImage_of_isZero (hΦ.isZero_completedFunctor_obj
      ((glShift lam (glReflect i lam) t).map_isZero hZ))
  cases inverse
  · rcases p with s | s
    · exact key _ _ _
    · exact zero _ (isZero_reflectZero k (glRoot m) _ _ _ _ _ _ _ i lam)
  · rcases p with (_ | s) | s
    · exact key _ _ _
    · exact zero _ (isZero_reflectZero k (glRoot m) _ _ _ _ _ _ _ i lam)
    · exact key _ _ _

section Ladder

variable {s : ℕ} {Ψ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- A complex alone in degree `0` with a term that goes to a sum of webs has such terms. -/
theorem IsFoamation.mem_essImage_single (hΨ : IsFoamation n Ψ) {lam mu : Fin (2 * s) → ℤ}
    {Z : GlCompletedHom (k := k) lam mu}
    (hZ : (toKaroubi (Ψ.obj (glWeight k lam) ⟶ Ψ.obj (glWeight k mu))).essImage
      ((completedFunctor Ψ lam mu).obj Z)) (j : ℤ) :
    (toKaroubi (Ψ.obj (glWeight k lam) ⟶ Ψ.obj (glWeight k mu))).essImage
      ((completedFunctor Ψ lam mu).obj
        (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj Z).X j)) := by
  by_cases hj : j = 0
  · subst hj
    exact Functor.essImage.ofIso ((completedFunctor Ψ lam mu).mapIso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z)).symm hZ
  · exact mem_essImage_of_isZero (hΨ.isZero_completedFunctor_obj
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Z j hj))

/-- The terms of the complex of a layer are sums of shifted webs. -/
theorem IsFoamation.mem_essImage_layerComplex (hΨ : IsFoamation n Ψ)
    (hR : RespectsRelations k n (2 * s)) (l : LinkLayer n) (j : ℤ) :
    (toKaroubi ((completedObj Ψ (stageWeight s (l.dom Strand.reverse PEmpty.elim))).as ⟶
      (completedObj Ψ (stageWeight s (l.cod Strand.reverse PEmpty.elim))).as)).essImage
      ((layerComplex Ψ hΨ.additive hΨ.rickardBounded l).1.X j) := by
  have zero : ∀ lam mu : Fin (2 * s) → ℤ,
      (toKaroubi (Ψ.obj (glWeight k lam) ⟶ Ψ.obj (glWeight k mu))).essImage
        ((completedFunctor Ψ lam mu).obj 0) := fun lam mu =>
    mem_essImage_of_isZero (hΨ.isZero_completedFunctor_obj (Limits.isZero_zero _))
  have word : ∀ (w : List (ℤˣ × Fin (2 * s - 1) × ℕ)) (lam mu : Fin (2 * s) → ℤ) (j : ℤ),
      (toKaroubi (Ψ.obj (glWeight k lam) ⟶ Ψ.obj (glWeight k mu))).essImage
        ((completedFunctor Ψ lam mu).obj ((glWordComplex (k := k) w lam mu).X j)) := by
    intro w lam mu j
    refine hΨ.mem_essImage_single ?_ j
    split_ifs with hw
    · rw [glDividedPower_eq_glDivPowObj]
      exact hΨ.mem_essImage_divPowObj hR w lam mu hw 0
    · exact zero lam mu
  obtain ⟨u, f | x | x | ⟨x, y, over⟩, v⟩ := l
  · exact f.elim
  · exact word _ _ _ j
  · exact word _ _ _ j
  · change (toKaroubi _).essImage ((completedFunctor Ψ _ _).obj
      ((if hp : u.length < 2 * s - 1 then glCrossingComplex (k := k) x y over ⟨u.length, hp⟩ _ _
        else (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 0).X j))
    split
    · unfold glCrossingComplex
      split
      · rename_i h
        have key : ∀ {lam mu : Fin (2 * s) → ℤ} {i : Fin (2 * s - 1)} (h : glReflect i lam = mu),
            (toKaroubi (Ψ.obj (glWeight k lam) ⟶ Ψ.obj (glWeight k mu))).essImage
              ((completedFunctor Ψ lam mu).obj
                ((h ▸ rickardShifted (k := k) i lam over (crossingShift x y over) :
                  CochainComplex (GlCompletedHom (k := k) lam mu) ℤ).X j)) := by
          intro lam mu i h
          subst h
          exact hΨ.mem_essImage_glRickard hR i lam over _ _
        exact key h
      · exact hΨ.mem_essImage_single (zero _ _) j
    · exact hΨ.mem_essImage_single (zero _ _) j

/-- The terms of the complex of a layer are sums of shifted webs, also for a turned crossing. -/
theorem IsFoamation.mem_essImage_layerUdotComplex (hΨ : IsFoamation n Ψ)
    (hR : RespectsRelations k n (2 * s)) (l : LinkLayer n) (j : ℤ) :
    (toKaroubi ((completedObj Ψ (stageWeight s (l.dom Strand.reverse PEmpty.elim))).as ⟶
      (completedObj Ψ (stageWeight s (l.cod Strand.reverse PEmpty.elim))).as)).essImage
      ((layerUdotComplex hΨ l).1.X j) := by
  rcases layerUdotComplex_eq hΨ l with e | ⟨ls, h, e⟩ <;> rw [e]
  · exact hΨ.mem_essImage_layerComplex hR l j
  · exact mem_essImage_pathComplex (fun u => completedObj Ψ (stageWeight s u))
      (layerComplex Ψ hΨ.additive hΨ.rickardBounded)
      (fun l j => hΨ.mem_essImage_layerComplex hR l j) _ _ _ _ j

/-- **Each term of the complex of a diagram is a sum of shifted webs.** -/
theorem IsFoamation.exists_iso_foamComplex_term (hΨ : IsFoamation n Ψ)
    (hR : RespectsRelations k n (2 * s)) (D : LinkDiagram n) (i : ℤ) :
    ∃ W : Ψ.obj (glWeight k (stageWeight s ([] : List (Strand n)))) ⟶
        Ψ.obj (glWeight k (stageWeight s ([] : List (Strand n)))),
      Nonempty ((Idempotents.toKaroubi _).obj W ≅ (foamComplex hΨ D).X i) :=
  mem_essImage_pathComplex (fun u => completedObj Ψ (stageWeight s u)) (layerUdotComplex hΨ)
    (fun l j => hΨ.mem_essImage_layerUdotComplex hR l j) D.1 [] [] D.2 i

end Ladder

end FoamCat

end
