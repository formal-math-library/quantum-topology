/-
The foams into a closed ladder web and its circles.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedWebs
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.Decorations
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.StateSpaceRank
import Canon.Lemmas.FoamCategories.Sl2.DiagramCircles

/-!
# Foams into closed webs

When all the uprights of a closed ladder web begin and end with the labels `0` and `2`, the edges
labelled `1` are circles. The web is a sum of shifted empty ladders, one for each set of circles, so
that the foams into it are spanned by cups with at most one dot on each circle.

* `FurtherTheory.FreeFoam.loops_eq`: the number of circles.
* `FurtherTheory.FreeFoam.nonempty_iso_biproduct_loops`: the closed web as a sum.
* `FurtherTheory.FreeFoam.nonempty_equiv_circles`, `FurtherTheory.FreeFoam.nonempty_equiv_loops`:
  the foams into it, with the parameter free and with vanishing parameter.
-/

open CategoryTheory Limits PresentedBicategory FoamCat FoamCat.Sl2 Diagram

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m n : ℕ} {ℓ : Labels m} {w : List (Rung m)}

/-- A ladder has no crossings, and it is its only resolution. -/
theorem resolves_rungs : ∀ {w : List (Rung m)} {μ : Labels m},
    wordAct Rung.act w (some ℓ) = some μ →
      Resolves ℓ (w.map .rung) (w.map fun l => .ladder [l]) ∧
        wordAct Letter.act (w.map .rung) (some ℓ) = some μ
  | [], _, h => ⟨.nil, h⟩
  | l :: w, μ, h => by
    rw [wordAct_cons] at h
    rcases hν : wordAct Rung.act w (some ℓ) with _ | ν
    · simp [hν] at h
    · rw [hν] at h
      obtain ⟨h₁, h₂⟩ := resolves_rungs hν
      refine ⟨.ladder h₁ h₂ h (by simp) le_rfl (by simp [Letter.step]) h, ?_⟩
      rw [List.map_cons, wordAct_cons, h₂]
      exact h

/-- The resolution of a ladder is the ladder. -/
theorem resolve_rungs (w : List (Rung m)) (σ : ℕ → Bool) :
    resolve (w.map fun l => .ladder [l]) σ = w := by
  induction w generalizing σ with
  | nil => rfl
  | cons l w ih => simp [resolve, Block.web, ih]

/-- **The circles of a closed web.** When the edges labelled `0` and `2` are erased, as many circles
remain as there are coordinates of the colourings of the web. -/
theorem loops_eq (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hw : wordAct Rung.act w (some ℓ) = some ℓ)
    (ψ : LadderColourings ℓ w ≃ (Fin n → Bool)) : (linkDiagram ℓ (w.map .rung)).loops = n := by
  obtain ⟨hB, hw'⟩ := resolves_rungs hw
  set D := linkDiagram ℓ (w.map .rung)
  have h0 : D.numCrossings = 0 := by
    rw [← hB.crossingCount_eq_numCrossings h02 hw', crossingCount, List.countP_map]
    exact List.countP_eq_zero.2 fun _ _ => by simp [Block.isCrossing]
  have : IsEmpty D.Dart := ⟨fun d => by
    have := d.1.2
    omega⟩
  let s : D.State := fun _ => false
  obtain ⟨e⟩ := hB.nonempty_circle_equiv h02 hw' s (n := n) (by rwa [resolve_rungs])
  have h := Fintype.card_congr ((Equiv.emptySum _ (Fin D.loops)).symm.trans e)
  simpa using h

/-- **A closed web is the sum of shifted empty ladders**, one for each set of its circles. -/
theorem nonempty_iso_biproduct_loops (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) (t : ℤ) :
    let n := (linkDiagram ℓ (w.map .rung)).loops
    Nonempty (Foam.web w t hw ≅ ⨁ fun T : Finset (Fin n) =>
      (Foam.web [] (t + 2 * T.card - n) rfl : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ))) := by
  obtain ⟨n, ψ, q, p, h⟩ := exists_dualCups h02 hw
  rw [loops_eq h02 hw ψ]
  exact h.nonempty_iso_biproduct hw t

/-- The foams into a finite sum are families of foams into its summands. -/
def homBiproductEquiv {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {ι : Type}
    [Finite ι] (X : C) (Y : ι → C) : (X ⟶ ⨁ Y) ≃+ (∀ i, X ⟶ Y i) where
  toFun f i := f ≫ biproduct.π Y i
  invFun f := biproduct.lift f
  left_inv f := biproduct.hom_ext _ _ fun i => by simp
  right_inv f := funext fun i => by simp
  map_add' f g := funext fun i => Preadditive.add_comp _ _ _ _ _ _

/-- **The foams into a closed web** from a shifted empty ladder are free on the sets of circles with
a power of the parameter, of the right degree. -/
theorem nonempty_equiv_circles (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) (s t : ℤ) :
    let n := (linkDiagram ℓ (w.map .rung)).loops
    Nonempty (((Foam.web [] s rfl : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ)) ⟶
      Foam.web w t hw) ≃+
        ({p : Finset (Fin n) × ℕ // 2 * (p.1.card : ℤ) - n + 4 * p.2 = s - t} → ℤ)) := by
  intro n
  obtain ⟨e⟩ := nonempty_iso_biproduct_loops h02 hw t
  let F (T : Finset (Fin n)) := (nonempty_equiv_decorations ℓ s (t + 2 * T.card - n)).some
  have hS : ∀ {d} (p : Decorations ℓ d), p.1.1 = ∅ := fun p =>
    Finset.eq_empty_of_forall_notMem fun j hj => by
      have h1 := p.2.1 j hj
      rcases h02 j with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
  let i : (Σ T : Finset (Fin n), Decorations ℓ (s - (t + 2 * T.card - n))) ≃
      {p : Finset (Fin n) × ℕ // 2 * (p.1.card : ℤ) - n + 4 * p.2 = s - t} :=
    { toFun := fun p => ⟨(p.1, p.2.1.2), by
        have h := p.2.2.2
        rw [hS p.2, Finset.card_empty] at h
        push_cast at h ⊢
        linarith⟩
      invFun := fun p => ⟨p.1.1, ⟨(∅, p.1.2), by simp, by
        have h := p.2
        rw [Finset.card_empty]
        push_cast at h ⊢
        linarith⟩⟩
      left_inv := fun p => Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (hS p.2).symm rfl)))
      right_inv := fun _ => rfl }
  let c : ((Foam.web [] s rfl : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ)) ⟶ Foam.web w t hw) ≃+
      (_ ⟶ ⨁ _) := AddEquiv.mk' e.homToEquiv fun f g => Preadditive.add_comp _ _ _ f g e.hom
  exact ⟨c.trans ((homBiproductEquiv _ _).trans ((AddEquiv.piCongrRight F).trans
    (AddEquiv.mk' ((Equiv.piCurry _).symm.trans (i.arrowCongr (.refl ℤ))) fun _ _ => rfl)))⟩

/-- **The foams into a closed web.** With vanishing parameter the foams from a shifted empty ladder
to a closed web are free on the sets of circles of the right degree. -/
theorem nonempty_equiv_loops (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Rung.act w (some ℓ) = some ℓ) (s t : ℤ) :
    let n := (linkDiagram ℓ (w.map .rung)).loops
    Nonempty (((FoamZero.web [] s rfl : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⟶
      FoamZero.web w t hw) ≃+ ({T : Finset (Fin n) // 2 * (T.card : ℤ) - n = s - t} → ℤ)) := by
  obtain ⟨n, ψ, hψ⟩ := exists_checkerCube h02 hw
  obtain ⟨q, p, h⟩ := exists_dottedCups Colouring.genericVar_ne Colouring.genericVar_add
    (fun f => Colouring.eq_zero_of_eval₂_genericVar) h02 hw hψ.isCube
  rw [loops_eq h02 hw ψ]
  obtain ⟨J, hinj, hrange, -⟩ := h.exists_chainHom h02 hw s t
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun L => Finset.univ.filter fun i => L i = true
      invFun := fun T i => decide (i ∈ T)
      left_inv := fun L => by ext i; simp
      right_inv := fun T => by ext i; simp }
  let R : ((Fin n → Bool) → ℤ) →+ ({T : Finset (Fin n) // 2 * (T.card : ℤ) - n = s - t} → ℤ) :=
    AddMonoidHom.mk' (fun F T => F (e.symm T.1)) fun _ _ => rfl
  have he : ∀ L, (e L).card = xCount L := fun _ => rfl
  refine ⟨AddEquiv.ofBijective (R.comp J) ⟨(injective_iff_map_eq_zero _).2 fun η hη => ?_,
    fun F => ?_⟩⟩
  · refine hinj ((funext fun L => ?_).trans (map_zero J).symm)
    by_contra hL
    have hd := (hrange _).1 ⟨η, rfl⟩ L hL
    have := congrFun hη ⟨e L, by rw [he]; exact hd⟩
    exact hL ((congrArg (J η) (e.symm_apply_apply L)).symm.trans this)
  · obtain ⟨η, hη⟩ := (hrange fun L => if hL : 2 * ((e L).card : ℤ) - n = s - t then
      F ⟨e L, hL⟩ else 0).2 fun L hL => by
        by_contra hne
        exact hL (dif_neg hne)
    refine ⟨η, funext fun T => ?_⟩
    change J η (e.symm T.1) = _
    rw [hη]
    simp [T.2]

end FurtherTheory.FreeFoam
