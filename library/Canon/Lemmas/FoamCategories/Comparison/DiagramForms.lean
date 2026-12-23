/-
The steps between tuples of states of a diagram as single diagrams between concatenated words.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramWords
import Canon.Lemmas.FoamCategories.Comparison.ForwardForms
import Canon.Lemmas.FoamCategories.Invariance.DivPowComposite

/-!
# The forms of the summands of a diagram

The summand of a tuple of states of a sequence of layers has the form of the product of the
concatenated words of the layers, those of crossings with `E` acting last.  The step that changes
the state at one crossing is there the class of a non-zero multiple of a cup or a cap with the
words of the other layers written beside it.

* `FoamCat.killedDivComp`: composites of products of divided powers without unbounded weights.
* `FoamCat.exists_layerStateForm`: the form of one layer.
* `FoamCat.exists_pathForm`: **the form of the summands and steps of a sequence of layers**.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory KacMoody Diagram.Layered PresentedBicategory

noncomputable section

namespace FoamCat

/-- The image of a conjugate. -/
theorem conj_mapIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X X' Y Y' Z Z' : C}
    (a : X = Y) (b : X' = Y') (d : Y ≅ Z) (d' : Y' ≅ Z') (g : Y ⟶ Y') :
    (F.mapIso (eqToIso a ≪≫ d)).inv ≫ F.map (eqToHom a ≫ g ≫ eqToHom b.symm) ≫
        (F.mapIso (eqToIso b ≪≫ d')).hom = F.map (d.inv ≫ g ≫ d'.hom) := by
  subst a b
  simp

section Composite

variable {k : Type u} [CommRing k] {m : ℕ} (n : ℕ)

/-- The composite of two images is the image of the composite. -/
theorem karoubiHComp_eq_karComp {lam mu nu : Fin m → ℤ} (P : GlCompletedHom (k := k) lam mu)
    (Q : GlCompletedHom (k := k) mu nu) :
    karoubiHComp P Q = karComp (B := Shifted (CategorifiedGl.Diagrams k m)) P Q :=
  Idempotents.Karoubi.ext rfl ((Category.comp_id _).trans
    ((hcomp₂_eq_matCompMap (k := k) _ _).trans (Category.id_comp _).symm))

/-- The composite of two products of divided powers without unbounded weights is the product of
the concatenated word. -/
def killedDivComp (V W : List (ℤˣ × Fin (m - 1) × ℕ)) {lam mu nu : Fin m → ℤ}
    (hW : lam + QuantumGroup.Udot.wtDiv (glRoot m) W = mu)
    (hV : mu + QuantumGroup.Udot.wtDiv (glRoot m) V = nu) (t t' : ℤ) :
    (toKilled (k := k) n lam mu).obj (glDivPowObj W lam mu hW t) ≫
        (toKilled (k := k) n mu nu).obj (glDivPowObj V mu nu hV t') ≅
      (toKilled (k := k) n lam nu).obj
        (glDivPowObj (V ++ W) lam nu (add_wtDiv_append hW hV) (t + t')) :=
  (toKilled (k := k) n lam nu).mapIso (eqToIso (karoubiHComp_eq_karComp _ _) ≪≫
    divCompIso _ _ _ hW hV t t')

/-- Under it the composite of two morphisms is that of their representatives. -/
theorem killedDivComp_natural {V W V' W' : List (ℤˣ × Fin (m - 1) × ℕ)}
    {lam mu nu : Fin m → ℤ}
    {hW : lam + QuantumGroup.Udot.wtDiv (glRoot m) W = mu}
    {hV : mu + QuantumGroup.Udot.wtDiv (glRoot m) V = nu}
    {hW' : lam + QuantumGroup.Udot.wtDiv (glRoot m) W' = mu}
    {hV' : mu + QuantumGroup.Udot.wtDiv (glRoot m) V' = nu} {t t' t₁ t₁' : ℤ}
    (φ : glDivPowObj (k := k) W lam mu hW t ⟶ glDivPowObj (k := k) W' lam mu hW' t₁)
    (ψ : glDivPowObj (k := k) V mu nu hV t' ⟶ glDivPowObj (k := k) V' mu nu hV' t₁') :
    (killedDivComp n V W hW hV t t').inv ≫
        hcomp₂ ((toKilled n lam mu).map φ) ((toKilled n mu nu).map ψ) ≫
          (killedDivComp n V' W' hW' hV' t₁ t₁').hom =
      (toKilled (k := k) n lam nu).map (divCompMap _ _ _ hW hV φ ψ) := by
  have h₁ : hcomp₂ ((toKilled (k := k) n lam mu).map φ) ((toKilled n mu nu).map ψ) =
      (toKilled (k := k) n lam nu).map (eqToHom (karoubiHComp_eq_karComp _ _) ≫
        karCompMap φ ψ ≫ eqToHom (karoubiHComp_eq_karComp _ _).symm) := by
    refine ((toKilled (k := k) n lam nu).map_comp _ _).symm.trans (congrArg _ ?_)
    refine Idempotents.Karoubi.hom_ext _ _ ?_
    change hcomp₂ φ.f (glDivPowObj (k := k) V mu nu hV t').p ≫
      hcomp₂ (glDivPowObj (k := k) W' lam mu hW' t₁).p ψ.f = _
    rw [hcomp₂_comp_hcomp₂, Idempotents.Karoubi.comp_p, Idempotents.Karoubi.p_comp]
    simp only [Idempotents.Karoubi.comp_f, Idempotents.Karoubi.eqToHom_f]
    refine (hcomp₂_eq_matCompMap (k := k) _ _).trans ?_
    change _ = (hcomp₂ (glDivPowObj (k := k) W lam mu hW t).p
        (glDivPowObj (k := k) V mu nu hV t').p ≫ 𝟙 _) ≫
      matCompMap φ.f ψ.f ≫ matCompMap (glDivPowObj (k := k) W' lam mu hW' t₁).p
        (glDivPowObj (k := k) V' mu nu hV' t₁').p ≫ 𝟙 _
    rw [hcomp₂_eq_matCompMap, Category.comp_id, Category.comp_id]
    exact (karCompMap φ ψ).comm.symm
  exact (congrArg (fun x => _ ≫ x ≫ _) h₁).trans (conj_mapIso _ _ _ _ _ _)

end Composite

variable {n : ℕ} {k : Type u} [Field k] {s : ℕ}

variable (k s) in
/-- The diagram of the step between two states of a layer, at the weight before the layer. -/
def stateStepDiagram : ∀ l : LinkLayer n, LayerState l → LayerState l →
    PreCell k (Letter (Fin (2 * s - 1))) (Gen (Fin (2 * s - 1)) (Fin (2 * s) → ℤ)
      (LeftGen (Fin (2 * s - 1)) (Fin (2 * s) → ℤ)))
  | (p, .inr (.inr (.inr (x, y, over))), q), t, t' =>
    if hp : p.length < 2 * s - 1 then
      crossingStepDiagram k over ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ) (t'.1 : ℕ)
        (stageWeight s (p ++ [x, y] ++ q))
    else 0
  | (_, .inl f, _), _, _ => f.elim
  | (_, .inr (.inl _), _), _, _ => 0
  | (_, .inr (.inr (.inl _)), _), _, _ => 0

/-- The diagram of a step lies between the two ladders. -/
theorem crossingStepDiagram_mem {m : ℕ} {over : Bool} {i : Fin (m - 1)} {a b t t' : ℕ}
    (hb : b ≤ a + t) (hb' : b ≤ a + t') (h : bif over then t = t' + 1 else t' = t + 1)
    (mu : Fin m → ℤ) :
    crossingStepDiagram k over i a b t t' mu ∈ cells k (act (glRoot m)) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) mu (plainWord (crossingBlocks i a b t))
      (plainWord (crossingBlocks i a b t')) := by
  cases over <;> simp only [cond_true, cond_false] at h <;> subst h <;>
    simp only [crossingStepDiagram, crossingBlocks, plainWord_twoBlock, cond_true, cond_false]
  · rw [show a + (t + 1) - b = a + t - b + 1 by omega]
    exact cupDiagram_mem_cells mu _ i _ _
  · rw [show a + (t' + 1) - b = a + t' - b + 1 by omega]
    exact capDiagram_mem_cells mu _ i _ _

variable (k s) in
/-- The terms of a layer have forms at the given words in which each step is the class of a
non-zero multiple of its diagram between the idempotents. -/
def HasLayerForm (l : LinkLayer n) (W : LayerState l → List (ℤˣ × Fin (2 * s - 1) × ℕ)) : Prop :=
  ∃ (hw : ∀ t, stageWeight s (l.dom Strand.reverse PEmpty.elim) +
        QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (W t) =
          stageWeight s (l.cod Strand.reverse PEmpty.elim))
    (φ : ∀ t, layerTerm k s l t ≅ (toKilled (k := k) n _ _).obj
      (glDivPowObj (W t) _ _ (hw t) (-layerDegree l t))),
    ∀ t t', layerDegree l t' = layerDegree l t + 1 →
      ∃ (f : glDivPowObj (k := k) (W t) _ _ (hw t) (-layerDegree l t) ⟶
          glDivPowObj (k := k) (W t') _ _ (hw t') (-layerDegree l t')) (r : k) (hD : _),
        r ≠ 0 ∧ (φ t).inv ≫ layerDiff k s l t t' ≫ (φ t').hom = (toKilled n _ _).map f ∧
        divEntry f = KacMoody.divIdem (W t) _ _ (hw t) ≫
          cell (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
              (glQ k (2 * s)) (glBubble k (2 * s))) (W t) _ _ (hw t))
            (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
              (glQ k (2 * s)) (glBubble k (2 * s))) (W t') _ _ (hw t'))
            (r • stateStepDiagram k s l t t') hD ≫
          KacMoody.divIdem (W t') _ _ (hw t')

/-- **The form of a layer** at the letters with `E` last. -/
theorem exists_layerStateForm : ∀ l : LinkLayer n, IsForwardLayer l →
    (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s →
    (l.cod Strand.reverse PEmpty.elim).length ≤ 2 * s →
    Even (l.dom Strand.reverse PEmpty.elim).length →
    HasLayerForm k s l fun t => nodeWord (2 * s) (stateLetters s l t)
  | (_, .inl f, _), _, _, _, _ => f.elim
  | (p, .inr (.inl x), q), hl, hd, hc, he => by
    refine ⟨fun t => (nonempty_layerTerm_iso (k := k) _ hl hd hc he t).1,
      fun t => (nonempty_layerTerm_iso (k := k) _ hl hd hc he t).2.some, fun t t' h => ?_⟩
    simp [layerDegree] at h
  | (p, .inr (.inr (.inl x)), q), hl, hd, hc, he => by
    refine ⟨fun t => (nonempty_layerTerm_iso (k := k) _ hl hd hc he t).1,
      fun t => (nonempty_layerTerm_iso (k := k) _ hl hd hc he t).2.some, fun t t' h => ?_⟩
    simp [layerDegree] at h
  | (p, .inr (.inr (.inr (x, y, over))), q), hl, hd, _, _ => by
    simp only [Layer.dom, Piece.dom, List.length_append, List.length_cons, List.length_nil] at hd
    have hp : p.length < 2 * s - 1 := by omega
    have e : ∀ t : LayerState ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n),
        nodeWord (2 * s) (stateLetters s
          ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) t) =
          crossingBlocks ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ) :=
      fun t => nodeWord_crossingLetters hp
    rw [funext e]
    obtain ⟨hw, φ, h⟩ := exists_layerForm (k := k) (q := q) (over := over) hp hl.1 hl.2
    refine ⟨hw, φ, fun t t' htt => ?_⟩
    obtain ⟨f, r, hγ, hr, hf, hfe⟩ := h t t' htt
    have ht := t.2
    have ht' := t'.2
    have hd' : bif over then (t.1 : ℕ) = t'.1 + 1 else (t'.1 : ℕ) = t.1 + 1 := by
      cases over <;> simp [layerDegree, ColouredKR.signOf] at htt ⊢ <;> omega
    have hD := crossingStepDiagram_mem (k := k) (i := (⟨p.length, hp⟩ : Fin (2 * s - 1)))
      ht ht' hd' (stageWeight s (p ++ [x, y] ++ q))
    have hstep : stateStepDiagram k s ((p, .inr (.inr (.inr (x, y, over))), q) : LinkLayer n) t t' =
        crossingStepDiagram k over ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ) (t'.1 : ℕ)
          (stageWeight s (p ++ [x, y] ++ q)) := dif_pos hp
    refine ⟨f, r, (congrArg (r • ·) hstep).symm ▸ Submodule.smul_mem _ r hD, hr, hf, ?_⟩
    refine hfe.trans (Eq.trans (divIdem_comp_cell_comp_divIdem (hW := hw t) (hW₁ := hw t')
      (D := fun mu => r • crossingStepDiagram k over ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ)
        (t'.1 : ℕ) mu) (Submodule.smul_mem _ r hD) hγ).symm ?_)
    exact congrArg (fun z => _ ≫ z ≫ _) (cell_congr (congrArg (r • ·) hstep.symm))

/-- Maps that keep every layer compose to the identity. -/
theorem pathMap_delta_self : ∀ (ls : List (LinkLayer n)) (u v : List (Strand n))
    (h : IsTanglePath u ls v) (τ : PathState ls),
    pathMap k s ls u v h τ τ (fun i => layerDelta k s _ (τ i) (τ i)) = 𝟙 _
  | [], _, _, rfl, _ => rfl
  | l :: ls, _, v, ⟨rfl, hp⟩, τ => by
    change hcomp₂ (layerDelta k s l _ _) (pathMap k s ls _ v hp _ _ fun i =>
      layerDelta k s _ (τ i.succ) (τ i.succ)) = _
    refine (congrArg (hcomp₂ _) (pathMap_delta_self ls _ v hp fun i => τ i.succ)).trans ?_
    rw [layerDelta, dif_pos rfl, eqToHom_refl, hcomp₂_id]
    rfl

/-- A step of a layer beside one of the others, seen between concatenated products. -/
theorem exists_consStep {lam mu nu : Fin (2 * s) → ℤ}
    {X X' : killedWeight (k := k) n lam ⟶ killedWeight n mu}
    {Y Y' : killedWeight (k := k) n mu ⟶ killedWeight n nu}
    {V W V' W' : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    {hW : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W = mu}
    {hV : mu + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) V = nu}
    {hW' : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W' = mu}
    {hV' : mu + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) V' = nu} {a b a' b' c c' : ℤ}
    (hc : a + b = c) (hc' : a' + b' = c')
    {e₁ : X ≅ (toKilled n lam mu).obj (glDivPowObj W lam mu hW a)}
    {e₂ : Y ≅ (toKilled n mu nu).obj (glDivPowObj V mu nu hV b)}
    {e₁' : X' ≅ (toKilled n lam mu).obj (glDivPowObj W' lam mu hW' a')}
    {e₂' : Y' ≅ (toKilled n mu nu).obj (glDivPowObj V' mu nu hV' b')}
    {F : X ⟶ X'} {G : Y ⟶ Y'}
    {φ : glDivPowObj (k := k) W lam mu hW a ⟶ glDivPowObj (k := k) W' lam mu hW' a'}
    {ψ : glDivPowObj (k := k) V mu nu hV b ⟶ glDivPowObj (k := k) V' mu nu hV' b'}
    (hF : e₁.inv ≫ F ≫ e₁'.hom = (toKilled n lam mu).map φ)
    (hG : e₂.inv ≫ G ≫ e₂'.hom = (toKilled n mu nu).map ψ) :
    ∃ f : glDivPowObj (k := k) (V ++ W) lam nu (add_wtDiv_append hW hV) c ⟶
        glDivPowObj (k := k) (V' ++ W') lam nu (add_wtDiv_append hW' hV') c',
      (whiskerRightIso e₁ Y ≪≫ whiskerLeftIso _ e₂ ≪≫ killedDivComp n V W hW hV a b ≪≫
          eqToIso (congrArg (fun t => (toKilled n lam nu).obj
            (glDivPowObj (V ++ W) lam nu (add_wtDiv_append hW hV) t)) hc)).inv ≫
        hcomp₂ F G ≫
          (whiskerRightIso e₁' Y' ≪≫ whiskerLeftIso _ e₂' ≪≫ killedDivComp n V' W' hW' hV' a' b' ≪≫
            eqToIso (congrArg (fun t => (toKilled n lam nu).obj
              (glDivPowObj (V' ++ W') lam nu (add_wtDiv_append hW' hV') t)) hc')).hom =
        (toKilled n lam nu).map f ∧
      divEntry f = divEntry (divCompMap _ _ _ hW hV φ ψ) := by
  subst hc hc'
  refine ⟨_, ?_, rfl⟩
  rw [← killedDivComp_natural n φ ψ, ← hF, ← hG]
  simp [hcomp₂, whisker_exchange_assoc]

/-- The composite isomorphism of the terms of two factors, with the shift renamed. -/
abbrev consFormIso {lam mu nu : Fin (2 * s) → ℤ}
    {X : killedWeight (k := k) n lam ⟶ killedWeight n mu}
    {Y : killedWeight (k := k) n mu ⟶ killedWeight n nu}
    {V W : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    {hW : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W = mu}
    {hV : mu + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) V = nu} {a b c : ℤ} (hc : a + b = c)
    (e₁ : X ≅ (toKilled n lam mu).obj (glDivPowObj W lam mu hW a))
    (e₂ : Y ≅ (toKilled n mu nu).obj (glDivPowObj V mu nu hV b)) :
    X ≫ Y ≅ (toKilled n lam nu).obj
      (glDivPowObj (V ++ W) lam nu (add_wtDiv_append hW hV) c) :=
  whiskerRightIso e₁ Y ≪≫ whiskerLeftIso _ e₂ ≪≫ killedDivComp n V W hW hV a b ≪≫
    eqToIso (congrArg (fun t => (toKilled n lam nu).obj
      (glDivPowObj (V ++ W) lam nu (add_wtDiv_append hW hV) t)) hc)

/-- A step of the first layer beside the identity of the others. -/
theorem exists_headStep {lam mu nu : Fin (2 * s) → ℤ}
    {X X' : killedWeight (k := k) n lam ⟶ killedWeight n mu}
    {Y : killedWeight (k := k) n mu ⟶ killedWeight n nu}
    {V W W' : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    {hW : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W = mu}
    {hV : mu + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) V = nu}
    {hW' : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W' = mu} {a b a' c c' : ℤ}
    (hc : a + b = c) (hc' : a' + b = c')
    {e₁ : X ≅ (toKilled n lam mu).obj (glDivPowObj W lam mu hW a)}
    {e₂ : Y ≅ (toKilled n mu nu).obj (glDivPowObj V mu nu hV b)}
    {e₁' : X' ≅ (toKilled n lam mu).obj (glDivPowObj W' lam mu hW' a')}
    {F : X ⟶ X'} {G : Y ⟶ Y} (hG : G = 𝟙 Y)
    {φ : glDivPowObj (k := k) W lam mu hW a ⟶ glDivPowObj (k := k) W' lam mu hW' a'}
    (hF : e₁.inv ≫ F ≫ e₁'.hom = (toKilled n lam mu).map φ)
    {M : PreCell k (Letter (Fin (2 * s - 1))) (Gen (Fin (2 * s - 1)) (Fin (2 * s) → ℤ)
      (LeftGen (Fin (2 * s - 1)) (Fin (2 * s) → ℤ)))}
    {hM : M ∈ cells k (act (glRoot (2 * s))) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      lam (plainWord W) (plainWord W')}
    (hφ : divEntry φ = KacMoody.divIdem W lam mu hW ≫
      cell (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
          (glQ k (2 * s)) (glBubble k (2 * s))) W lam mu hW)
        (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
          (glQ k (2 * s)) (glBubble k (2 * s))) W' lam mu hW') M hM ≫
      KacMoody.divIdem W' lam mu hW') :
    ∃ (f : glDivPowObj (k := k) (V ++ W) lam nu (add_wtDiv_append hW hV) c ⟶
        glDivPowObj (k := k) (V ++ W') lam nu (add_wtDiv_append hW' hV) c')
      (hM' : _),
      (consFormIso hc e₁ e₂).inv ≫ hcomp₂ F G ≫ (consFormIso hc' e₁' e₂).hom =
        (toKilled n lam nu).map f ∧
      divEntry f = KacMoody.divIdem (V ++ W) lam nu (add_wtDiv_append hW hV) ≫
        cell (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
            (glQ k (2 * s)) (glBubble k (2 * s))) (V ++ W) lam nu (add_wtDiv_append hW hV))
          (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
            (glQ k (2 * s)) (glBubble k (2 * s))) (V ++ W') lam nu (add_wtDiv_append hW' hV))
          (whisk k (plainWord V) [] M) hM' ≫
        KacMoody.divIdem (V ++ W') lam nu (add_wtDiv_append hW' hV) := by
  subst hG
  have hG : e₂.inv ≫ 𝟙 Y ≫ e₂.hom = (toKilled n mu nu).map (𝟙 _) := by
    rw [Category.id_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  obtain ⟨f, hf, hfd⟩ := exists_consStep hc hc' hF hG
  have hM' := whisk_left_mem_cells (plainWord V) hM
  rw [← plainWord_append, ← plainWord_append] at hM'
  exact ⟨f, hM', hf, hfd.trans (divEntry_compLeft φ hM hM' hφ)⟩

/-- A step of the other layers beside the identity of the first. -/
theorem exists_tailStep {lam mu nu : Fin (2 * s) → ℤ}
    {X : killedWeight (k := k) n lam ⟶ killedWeight n mu}
    {Y Y' : killedWeight (k := k) n mu ⟶ killedWeight n nu}
    {V W V' : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    {hW : lam + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W = mu}
    {hV : mu + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) V = nu}
    {hV' : mu + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) V' = nu} {a b b' c c' : ℤ}
    (hc : a + b = c) (hc' : a + b' = c')
    {e₁ : X ≅ (toKilled n lam mu).obj (glDivPowObj W lam mu hW a)}
    {e₂ : Y ≅ (toKilled n mu nu).obj (glDivPowObj V mu nu hV b)}
    {e₂' : Y' ≅ (toKilled n mu nu).obj (glDivPowObj V' mu nu hV' b')}
    {F : X ⟶ X} (hF : F = 𝟙 X) {G : Y ⟶ Y'}
    {ψ : glDivPowObj (k := k) V mu nu hV b ⟶ glDivPowObj (k := k) V' mu nu hV' b'}
    (hG : e₂.inv ≫ G ≫ e₂'.hom = (toKilled n mu nu).map ψ)
    {pre suf : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    {D : PreCell k (Letter (Fin (2 * s - 1))) (Gen (Fin (2 * s - 1)) (Fin (2 * s) → ℤ)
      (LeftGen (Fin (2 * s - 1)) (Fin (2 * s) → ℤ)))}
    {hN : whisk k (plainWord pre) (plainWord suf) D ∈ cells k (act (glRoot (2 * s)))
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) mu (plainWord V) (plainWord V')}
    (hψ : divEntry ψ = KacMoody.divIdem V mu nu hV ≫
      cell (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
          (glQ k (2 * s)) (glBubble k (2 * s))) V mu nu hV)
        (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
          (glQ k (2 * s)) (glBubble k (2 * s))) V' mu nu hV')
        (whisk k (plainWord pre) (plainWord suf) D) hN ≫
      KacMoody.divIdem V' mu nu hV') :
    ∃ (f : glDivPowObj (k := k) (V ++ W) lam nu (add_wtDiv_append hW hV) c ⟶
        glDivPowObj (k := k) (V' ++ W) lam nu (add_wtDiv_append hW hV') c')
      (hN' : _),
      (consFormIso hc e₁ e₂).inv ≫ hcomp₂ F G ≫ (consFormIso hc' e₁ e₂').hom =
        (toKilled n lam nu).map f ∧
      divEntry f = KacMoody.divIdem (V ++ W) lam nu (add_wtDiv_append hW hV) ≫
        cell (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
            (glQ k (2 * s)) (glBubble k (2 * s))) (V ++ W) lam nu (add_wtDiv_append hW hV))
          (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
            (glQ k (2 * s)) (glBubble k (2 * s))) (V' ++ W) lam nu (add_wtDiv_append hW hV'))
          (whisk k (plainWord pre) (plainWord (suf ++ W)) D) hN' ≫
        KacMoody.divIdem (V' ++ W) lam nu (add_wtDiv_append hW hV') := by
  subst hF
  have hF : e₁.inv ≫ 𝟙 X ≫ e₁.hom = (toKilled n lam mu).map (𝟙 _) := by
    rw [Category.id_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  obtain ⟨f, hf, hfd⟩ := exists_consStep hc hc' hF hG
  have hN' := Hom₂.whisk_mem_cells_of_eq (a := lam) [] (plainWord W)
    ((wordAct_plainWord _ W lam).trans hW) (plainWord_append V W).symm (plainWord_append V' W).symm
    hN
  have hwh := whisk_whisk ([] : List (Letter (Fin (2 * s - 1)))) (plainWord pre) (plainWord W)
    (plainWord suf) D
  rw [List.nil_append, ← plainWord_append] at hwh
  exact ⟨f, hwh ▸ hN', hf, hfd.trans ((divEntry_compRight ψ hN hN' hψ).trans
    (congrArg (fun z => _ ≫ z ≫ _) (cell_congr hwh)))⟩

/-- The maps of a step at a layer after the first keep the first. -/
theorem pathMap_step_succ {l : LinkLayer n} {ls : List (LinkLayer n)} {v : List (Strand n)}
    (hp : IsTanglePath (l.cod Strand.reverse PEmpty.elim) ls v) (τ τ' : PathState (l :: ls))
    (i : Fin ls.length) :
    pathMap k s (l :: ls) _ v ⟨rfl, hp⟩ τ τ' (layerStepFamily τ τ' i.succ) =
      hcomp₂ (layerDelta k s l (τ ⟨0, Nat.succ_pos _⟩) (τ' ⟨0, Nat.succ_pos _⟩))
        (pathMap k s ls _ v hp (fun j => τ j.succ) (fun j => τ' j.succ)
          (layerStepFamily (fun j => τ j.succ) (fun j => τ' j.succ) i)) :=
  congrArg₂ hcomp₂ (if_neg i.succ_ne_zero.symm)
    (congrArg (pathMap k s ls _ v hp _ _) (funext fun _ => if_congr Fin.succ_inj rfl rfl))

/-- The letters of the layers before a layer, the last of them first. -/
def beforeLetters (s : ℕ) : ∀ (ls : List (LinkLayer n)), PathState ls → Fin ls.length →
    List (ℤˣ × ℕ × ℕ)
  | [], _, i => i.elim0
  | _ :: _, _, ⟨0, _⟩ => []
  | l :: ls, σ, ⟨i + 1, hi⟩ =>
    beforeLetters s ls (fun j => σ j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ++
      stateLetters s l (σ ⟨0, Nat.succ_pos _⟩)

variable (k s) in
/-- The summands of a sequence of layers have forms at the given words in which a step at one
layer is the class of a non-zero multiple of its diagram beside the words of the other layers, the
multiple given by that layer and its two states alone. -/
def HasPathForm (ls : List (LinkLayer n)) (u v : List (Strand n)) (h : IsTanglePath u ls v)
    (W : PathState ls → List (ℤˣ × Fin (2 * s - 1) × ℕ)) : Prop :=
  ∃ (hw : ∀ τ, stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (W τ) = stageWeight s v)
    (φ : ∀ τ, pathTerm k s ls u v h τ ≅ (toKilled (k := k) n _ _).obj
      (glDivPowObj (W τ) _ _ (hw τ) (-pathDegree τ)))
    (r : ∀ i : Fin ls.length, LayerState ls[(i : ℕ)] → LayerState ls[(i : ℕ)] → k),
    ∀ τ τ' i, (∀ j ≠ i, τ' j = τ j) → layerDegree _ (τ' i) = layerDegree _ (τ i) + 1 →
      ∃ (f : glDivPowObj (k := k) (W τ) _ _ (hw τ) (-pathDegree τ) ⟶
          glDivPowObj (k := k) (W τ') _ _ (hw τ') (-pathDegree τ'))
        (pre suf : List (ℤˣ × Fin (2 * s - 1) × ℕ)) (hD : _),
        r i (τ i) (τ' i) ≠ 0 ∧ suf = nodeWord (2 * s) (beforeLetters s ls τ i) ∧
        W τ = pre ++ nodeWord (2 * s) (stateLetters s _ (τ i)) ++ suf ∧
        W τ' = pre ++ nodeWord (2 * s) (stateLetters s _ (τ' i)) ++ suf ∧
        stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) suf =
          stageWeight s (ls[(i : ℕ)].dom Strand.reverse PEmpty.elim) ∧
        (φ τ).inv ≫ pathMap k s ls u v h τ τ' (layerStepFamily τ τ' i) ≫ (φ τ').hom =
          (toKilled n _ _).map f ∧
        divEntry f = KacMoody.divIdem (W τ) _ _ (hw τ) ≫
          cell (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
              (glQ k (2 * s)) (glBubble k (2 * s))) (W τ) _ _ (hw τ))
            (seqHom (relU (glRoot (2 * s)) (QuantumGroup.ReductiveDatum.gl (2 * s)).coroot
              (glQ k (2 * s)) (glBubble k (2 * s))) (W τ') _ _ (hw τ'))
            (whisk k (plainWord pre) (plainWord suf)
              (r i (τ i) (τ' i) • stateStepDiagram k s _ (τ i) (τ' i))) hD ≫
          KacMoody.divIdem (W τ') _ _ (hw τ')

/-- **The form of a sequence of layers** at the concatenated letters with `E` last at every
crossing. -/
theorem exists_pathForm : ∀ (ls : List (LinkLayer n)) (u v : List (Strand n))
    (h : IsTanglePath u ls v), (∀ l ∈ ls, IsForwardLayer l) → FitsStage s ls → Even u.length →
    HasPathForm k s ls u v h fun τ => nodeWord (2 * s) (diagramLetters s ls τ)
  | [], u, _, rfl, _, _, _ => by
    obtain ⟨e⟩ := nonempty_killedDividedPower_nil (k := k) (n := n) (stageWeight s u)
      (by simp [QuantumGroup.Udot.wtDiv])
    refine ⟨fun τ => by simp [diagramLetters, nodeWord, QuantumGroup.Udot.wtDiv],
      fun τ => e.symm ≪≫ (toKilled n _ _).mapIso (eqToIso
        ((glDividedPower_eq_glDivPowObj _ _ _ _).trans ?_)), fun i => i.elim0,
      fun τ τ' i => i.elim0⟩
    exact congrArg (glDivPowObj (k := k) _ _ _ _) (neg_eq_zero.2 Finset.sum_empty).symm
  | l :: ls, _, v, ⟨rfl, hp⟩, hf, hs, he => by
    obtain ⟨hd, hc⟩ := hs l List.mem_cons_self
    have he' : Even (l.cod Strand.reverse PEmpty.elim).length :=
      (IsTanglePath.even_length_iff (ls := [l]) ⟨rfl, rfl⟩).1 he
    obtain ⟨hw₁, φ₁, h₁⟩ := exists_layerStateForm (k := k) (s := s) l (hf l List.mem_cons_self)
      hd hc he
    obtain ⟨hw₂, φ₂, r₂, h₂⟩ := exists_pathForm ls _ v hp
      (fun l' h' => hf l' (List.mem_cons_of_mem l h'))
      (fun l' h' => hs l' (List.mem_cons_of_mem l h')) he'
    have happ : (fun τ => nodeWord (2 * s) (diagramLetters s (l :: ls) τ)) = fun τ =>
        nodeWord (2 * s) (diagramLetters s ls fun i => τ i.succ) ++
          nodeWord (2 * s) (stateLetters s l (τ ⟨0, Nat.succ_pos _⟩)) :=
      funext fun τ => List.filterMap_append ..
    rw [happ]
    choose f₁ r₁ hD₁ hr₁ hF₁ hfe₁ using h₁
    have hdeg : ∀ τ : PathState (l :: ls), -layerDegree l (τ ⟨0, Nat.succ_pos _⟩) +
        -pathDegree (fun i => τ i.succ) = -pathDegree τ := fun τ => by
      rw [show pathDegree τ = layerDegree l (τ ⟨0, Nat.succ_pos _⟩) + pathDegree fun i => τ i.succ
        from Fin.sum_univ_succ fun i : Fin (ls.length + 1) => layerDegree _ (τ i)]
      omega
    refine ⟨fun τ => add_wtDiv_append (hw₁ _) (hw₂ _),
      fun τ => consFormIso (hdeg τ) (φ₁ _) (φ₂ _),
      Fin.cons (α := fun i : Fin (ls.length + 1) =>
          LayerState (l :: ls)[(i : ℕ)] → LayerState (l :: ls)[(i : ℕ)] → k)
        (fun t t' => if ht : layerDegree l t' = layerDegree l t + 1 then r₁ t t' ht else 0) r₂,
      ?_⟩
    intro τ τ' i hj hi
    obtain ⟨⟨t, σ⟩, rfl⟩ := (pathStateEquiv l ls).surjective τ
    obtain ⟨⟨t', σ'⟩, rfl⟩ := (pathStateEquiv l ls).surjective τ'
    have hdeg' : ∀ (a : LayerState l) (b : PathState ls),
        -layerDegree l a + -pathDegree b = -pathDegree (pathStateEquiv l ls (a, b)) :=
      fun a b => hdeg (pathStateEquiv l ls (a, b))
    rcases i with ⟨_ | i, hlt⟩
    · obtain rfl : σ = σ' := funext fun j => (hj j.succ (Fin.succ_ne_zero j)).symm
      obtain ⟨f, hM', hf, hfd⟩ := exists_headStep (hdeg' t σ) (hdeg' t' σ) (e₂ := φ₂ σ)
        (pathMap_delta_self (k := k) (s := s) ls _ v hp σ) (hF₁ t t' hi) (hfe₁ t t' hi)
      have e : (if ht : layerDegree l t' = layerDegree l t + 1 then r₁ t t' ht else 0) =
          r₁ t t' hi := dif_pos hi
      rw [← e] at hM'
      refine ⟨f, nodeWord (2 * s) (diagramLetters s ls σ), [], hM', ?_, rfl,
        (List.append_nil _).symm, (List.append_nil _).symm, by simp [QuantumGroup.Udot.wtDiv],
        hf, hfd.trans (congrArg (fun z => _ ≫ z ≫ _) (cell_congr
          (congrArg (fun c : k => whisk k _ _ (c • stateStepDiagram k s l t t')) e.symm)))⟩
      exact e.trans_ne (hr₁ t t' hi)
    · obtain rfl : t = t' := (hj ⟨0, Nat.succ_pos _⟩ fun h =>
        (Nat.succ_ne_zero i) (congrArg Fin.val h).symm).symm
      obtain ⟨f₂, pre, suf, hD, hr, hsuf, hτ, hτ', hwt, hG, hfe⟩ := h₂ σ σ'
        ⟨i, Nat.lt_of_succ_lt_succ hlt⟩
        (fun j hne => hj j.succ fun h => hne (Fin.succ_inj.1 h)) hi
      obtain ⟨f, hN', hf, hfd⟩ := exists_tailStep (hdeg' t σ) (hdeg' t σ') (e₁ := φ₁ t)
        ((dif_pos rfl).trans (eqToHom_refl _ _) : layerDelta k s l t t = 𝟙 _) hG hfe
      refine ⟨f, pre, suf ++ nodeWord (2 * s) (stateLetters s l t), hN', hr,
        (congrArg (· ++ _) hsuf).trans (List.filterMap_append ..).symm,
        (congrArg (· ++ _) hτ).trans (List.append_assoc ..),
        (congrArg (· ++ _) hτ').trans (List.append_assoc ..), ?_, ?_, hfd⟩
      · rw [wtDiv_append_gl, add_comm (QuantumGroup.Udot.wtDiv (glRoot (2 * s)) suf), ← add_assoc,
          hw₁ t]
        exact hwt
      · exact (congrArg (fun g => _ ≫ g ≫ _) (pathMap_step_succ hp
          (pathStateEquiv l ls (t, σ)) (pathStateEquiv l ls (t, σ'))
          ⟨i, Nat.lt_of_succ_lt_succ hlt⟩)).trans hf

end FoamCat

end
