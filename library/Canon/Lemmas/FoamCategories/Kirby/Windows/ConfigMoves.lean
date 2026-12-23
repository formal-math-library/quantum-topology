/-
Changes of configurations at all shifts that commute with dots.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.MoveFamily
import Canon.Lemmas.FoamCategories.Kirby.Windows.Slide

/-!
# Changes of configurations at all shifts

When configurations differ at one segment for a family of shifts, with the same differences at
the two levels of its layer, one map of their blocks gives one for every shift.  These commute
exactly with the dots at all points outside the blocks, and are isomorphisms where the blocks are
isomorphic with free classes of maps.

## Main results

* `FoamCat.exists_configMoves`: the family of changes.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
  {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece} {s : ℕ × ℕ} {σ : Segment r}

/-- The same change read backwards. -/
theorem IsWindowChange.symm {q q' : ℕ → ℤ}
    (h : IsWindowChange u ls base s σ ν ν' W W' q q') :
    IsWindowChange u ls base s σ ν' ν W' W q' q where
  config := h.config'
  config' := h.config
  segment := h.segment
  words_eq P hP hP' := (h.words_eq P hP hP').symm
  mult_eq s' hs := (h.mult_eq s' hs).symm
  shift_eq i hi hi' := (h.shift_eq i hi hi').symm

variable {ι : Type*} {Q Q' : ι → ℕ → ℤ} {l : TangleLayer r} {b m c : ℕ}

/-- **Changes of configurations at all shifts, commuting with dots.** -/
theorem exists_configMoves {k : Type} [CommRing k] {ε ε' : ℤ} (hbase : base none = 1)
    (hl : ls[s.1]? = some l)
    (hch : ∀ t, IsWindowChange u ls base s σ ν ν' W W' (Q t) (Q' t))
    (hε : ∀ t, Q' t s.1 = Q t s.1 + ε) (hε' : ∀ t, Q' t (s.1 + 1) = Q t (s.1 + 1) + ε')
    (h₁ : ∀ t, towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) (Q t)) = b)
    (h₂ : ∀ t,
      towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W') (Q' t)) = b)
    (hm : (belowMultiplicities u ls base ν s.1).sum = m)
    (hb : ∀ t, towerAfter m (configBlock u ls base ν W (Q t) l s.1) = c)
    (hb' : ∀ t, towerAfter m (configBlock u ls base ν' W' (Q' t) l s.1) = c)
    {t₀ : ι} {G₀ : towerArrow k m (configBlock u ls base ν W (Q t₀) l s.1) (hb t₀) ⟶
      towerArrow k m (configBlock u ls base ν' W' (Q' t₀) l s.1) (hb' t₀)} (hG : G₀ ≠ 0) :
    ∃ g : ∀ t, towerArrow k u.length (stateTower ls base ν (configPieces u ls base ν W) (Q t))
        (h₁ t) ⟶ towerArrow k u.length
          (stateTower ls base ν' (configPieces u ls base ν' W') (Q' t)) (h₂ t),
      (∀ t, IsStageMove (2 * s.1) _ _ (h₁ t) (h₂ t) (g t)) ∧
      (∀ t, ∃ G : towerArrow k m (configBlock u ls base ν W (Q t) l s.1) (hb t) ⟶
          towerArrow k m (configBlock u ls base ν' W' (Q' t) l s.1) (hb' t),
        G ≠ 0 ∧ IsLift (2 * s.1) G (g t)) ∧
      ∀ (t t' : ι) (pos : ℕ) (P : ℕ ⊕ ℕ), pos ≠ 2 * s.1 + 1 → (pos = 2 * s.1 → P.isLeft) →
        (pos = 2 * s.1 + 2 → P.isRight) →
        ∀ D D', IsPointDot pos P D → IsPointDot pos P D' → D ≫ g t' = g t ≫ D' := by
  choose pre post hlen e₁ e₂ hpre hcb hcb' using fun t => (hch t).exists_window hbase hl
  obtain rfl := hm
  have hc : c = (aboveMultiplicities u ls base ν (s.1 + 1)).sum := (hb t₀).symm.trans (hcb t₀)
  subst hc
  have hpost : ∀ t, towerAfter (aboveMultiplicities u ls base ν (s.1 + 1)).sum (post t) = b := by
    intro t
    have h := h₁ t
    rwa [e₁ t, towerAfter_append, hpre t, towerAfter_append, hcb t] at h
  obtain ⟨f₀, hf₀⟩ := exists_isLift (S := stateTower ls base ν (configPieces u ls base ν W) (Q t₀))
    (S' := stateTower ls base ν' (configPieces u ls base ν' W') (Q' t₀)) (hS := h₁ t₀)
    (hS' := h₂ t₀) G₀ (e₁ t₀) (e₂ t₀) (hpre t₀) (hpost t₀)
  rw [hlen t₀] at hf₀
  obtain ⟨g, hg, hdot⟩ := exists_moveFamily (k := k)
    (T₁ := fun t => stateTower ls base ν (configPieces u ls base ν W) (Q t))
    (T₂ := fun t => stateTower ls base ν' (configPieces u ls base ν' W') (Q' t))
    (pos := 2 * s.1) (hₓ := junctionBalance ls base s.1)
    (hz := junctionBalance ls base (s.1 + 1)) (ε := ε) (ε' := ε')
    (w := sideWord (configPieces u ls base ν W s.1))
    (w' := sideWord (configPieces u ls base ν' W' s.1))
    (v := sideWord (configPieces u ls base ν W (s.1 + 1)))
    (v' := sideWord (configPieces u ls base ν' W' (s.1 + 1)))
    (y := layerStage ν l s.1) (y' := layerStage ν' l s.1)
    (m := (belowMultiplicities u ls base ν s.1).sum) h₁ h₂
    (fun t => ⟨pre t, post t, junctionBalance ls base s.1 + Q t s.1,
      junctionBalance ls base (s.1 + 1) + Q t (s.1 + 1), hlen t, hpre t, e₁ t, by
        rw [e₂ t, configBlock, stateStage, stateStage, hε t, hε' t, add_assoc, add_assoc]⟩)
    (IsLift.isStageMove hf₀ hG)
  refine ⟨g, hg, fun t => ?_, hdot⟩
  obtain ⟨x, y, z, x', y', z', m', c', hB, hB', G, hG', hlift⟩ := (hg t).exists_isLift
  have a := hlift
  obtain ⟨A, R, hA, hR, eA, eA', hlA, -⟩ := a
  obtain ⟨rfl, i₁⟩ := List.append_inj (eA.symm.trans (e₁ t)) (hlA.trans (hlen t).symm)
  have i₂ := List.append_cancel_left (eA'.symm.trans (e₂ t))
  obtain ⟨i₁, -⟩ := List.append_inj i₁ rfl
  obtain ⟨i₂, -⟩ := List.append_inj i₂ rfl
  simp only [configBlock, List.cons.injEq, and_true] at i₁ i₂
  obtain ⟨rfl, rfl, rfl⟩ := i₁
  obtain ⟨rfl, rfl, rfl⟩ := i₂
  obtain rfl := (hpre t).symm.trans hA
  obtain rfl := hB.symm.trans (hcb t)
  exact ⟨G, hG', hlift⟩

/-- **A nonzero map between free isomorphic blocks is an isomorphism.** -/
theorem HasFreeHom.isIso_of_ne_zero {k : Type} [Field k] {a c : ℕ}
    {X Y : TangleKom k (a + c)} (h : HasFreeHom (k := k) X Y)
    (i : toHtpy.obj X.1 ≅ toHtpy.obj Y.1) {g : komArrow X ⟶ komArrow Y}
    (hg : g ≠ 0) : IsIso g := by
  obtain ⟨x, rfl⟩ := (h.spanned_by_iso i).1 g
  have hx : x ≠ 0 := fun e => hg (by rw [e, zero_smul])
  have e : IsIso (x • i.hom : toHtpy.obj X.1 ⟶ toHtpy.obj Y.1) :=
    ⟨x⁻¹ • i.inv, by simp [smul_smul, inv_mul_cancel₀ hx], by
      simp [smul_smul, mul_inv_cancel₀ hx]⟩
  obtain ⟨y, h₁, h₂⟩ := e
  exact ⟨y, h₁, h₂⟩

end FoamCat

end
