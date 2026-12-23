/-
The tower of a turn that has gone all around is split.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.BornCircle

/-!
# Runs split their last towers

The slides carry the splitting of the circle of a birth to the turn that has gone all around, and
the dot of its parallel at the mark with it, up to units.  So the first halves of cups, with and
without the dot, and the last halves of caps split that tower with a circle value.

## Main results

* `FoamCat.TangleMarking.TurnRun.IsRun.exists_isSplitting`: the splitting; for left and right
  turns beside one that is absent or goes all around,
  `FoamCat.TangleMarking.TurnRun.IsRun.exists_isSplitting_left`.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- A step of a dot takes the shift after a death to that before a birth. -/
theorem IsDotStep.add_single {r : ℕ} {i : Fin r} {t t' : Fin r → ℤ} (h : IsDotStep i t t') :
    t' + Pi.single i 1 = t - Pi.single i 1 := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · have := h.self
    simp
    omega
  · simp [hj, h.other j hj]

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {k : Type}
  [Field k] {m : Fin r → ℕ} {i : Fin r} {A : ℕ} {pr : ℕ → Turn r × Turn r}
  {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2} {F : M.TurnRun k m i pr hp}

namespace TurnRun

/-- **The last tower of a run is split** by its first halves of cups, with and without the dot at
the mark, and its last halves of caps. -/
theorem IsRun.exists_isSplitting (hF : F.IsRun)
    (hstep : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1)))
    (hfree : ∀ n, n < (M.path i).length → ∀ t, t = (pr n).1 ∨ t = (pr n).2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    (hpar : M.IsRunParallel m i pr A)
    {τ₂ τ τ₁ : Fin r → ℤ} (h₂ : IsDotStep i τ₂ τ) (h₁ : IsDotStep i τ τ₁)
    {d : M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ₂ ⟶
      M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ}
    {d' : M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ₁}
    (hd : M.IsFirstDot m i (pr ((M.path i).length - 1 + 1)) A d)
    (hd' : M.IsFirstDot m i (pr ((M.path i).length - 1 + 1)) A d') :
    ∃ θ θ' : kˣ,
      IsSplitting (θ : k) (F.cupPart τ) (F.cupPart τ₂ ≫ d)
        (d' ≫ F.capPart hF τ₁ ≫ eqToHom (turnObj_congr k hp 0 h₁.add_single))
        (((θ : k) / θ') • (F.capPart hF τ ≫ eqToHom (turnObj_congr k hp 0 h₂.add_single))) ∧
      F.cupPart τ₂ ≫ d ≫ F.capPart hF τ ≫ eqToHom (turnObj_congr k hp 0 h₂.add_single) =
        (θ' : k) • 𝟙 _ := by
  have hL : 0 < (M.path i).length := Nat.zero_lt_of_lt (M.one_lt_length_path i)
  have hA : ∀ n, n ≠ 0 → A < M.turnMultiplicity m (pr n).1 (pr n).2 ((M.path i).getD 0 (0, 0)) :=
    fun n hn => Nat.lt_of_succ_lt (hpar.lt n hn)
  have hQ := hpar.straight
  have hA₁ := hA 1 one_ne_zero
  obtain ⟨f, hf⟩ := M.exists_isFirstDot (k := k) (hp 1) hA₁ h₂
  obtain ⟨f', hf'⟩ := M.exists_isFirstDot (k := k) (hp 1) hA₁ h₁
  obtain ⟨θ, θ', hsp⟩ := hF.exists_isSplitting_birth (hstep 0 hL) (hfree 0 hL) hpar h₂ h₁
    h₁.add_single h₂.add_single hf hf'
  obtain ⟨c', hc'⟩ := (hF.eqUpToUnit_comp_carry hstep hfree hA hQ h₂ hf hd).symm
  obtain ⟨c, hc⟩ := (hF.eqUpToUnit_comp_carry hstep hfree hA hQ h₁ hf' hd').symm
  have := hF.isIso_carry τ
  have := hF.isIso_carry τ₁
  have s := (hsp c c').of_iso (asIso (F.carry τ)) (Iso.refl _) (Iso.refl _)
  have hD : F.cupPart τ₂ ≫ d = (F.birth τ₂ ≫ ((c' : k) • f)) ≫ F.carry τ := by
    rw [cupPart, Category.assoc, hc', Linear.comp_smul, Category.assoc, Linear.smul_comp,
      Linear.comp_smul]
  have hE : d' ≫ inv (F.carry τ₁) = inv (F.carry τ) ≫ ((c : k) • f') := by
    rw [IsIso.comp_inv_eq, Category.assoc, Linear.smul_comp, IsIso.eq_inv_comp, hc]
  simp only [Iso.refl_inv, Iso.refl_hom, asIso_hom, asIso_inv, Category.id_comp, Category.comp_id]
    at s
  have hB : (inv (F.carry τ) ≫ (((c : k) * θ / ((c' : k) * θ')) •
      (F.death τ ≫ eqToHom (turnObj_congr k hp 0 h₂.add_single)))) =
      ((((c * θ : kˣ)) : k) / (((c' * θ' : kˣ)) : k)) •
        (F.capPart hF τ ≫ eqToHom (turnObj_congr k hp 0 h₂.add_single)) := by
    rw [capPart, Linear.comp_smul, Units.val_mul, Units.val_mul, Category.assoc]
  rw [← hD, hB, show F.birth τ ≫ F.carry τ = F.cupPart τ from rfl,
    show inv (F.carry τ) ≫ ((c : k) • f') ≫ F.death τ₁ ≫
        eqToHom (turnObj_congr k hp 0 h₁.add_single) =
      d' ≫ F.capPart hF τ₁ ≫ eqToHom (turnObj_congr k hp 0 h₁.add_single) by
    rw [capPart, Category.assoc, reassoc_of% hE]] at s
  refine ⟨c * θ, c' * θ', by rwa [Units.val_mul], ?_⟩
  have e := s.dot_death
  rw [Linear.comp_smul, Category.assoc] at e
  have hne : ((c * θ : kˣ) : k) / ((c' * θ' : kˣ) : k) ≠ 0 :=
    div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  refine (IsUnit.smul_left_cancel (Ne.isUnit hne)).1 (e.trans ?_)
  rw [smul_smul, div_mul_cancel₀ _ (Units.ne_zero _), Units.val_mul]

variable {a : ℕ}

/-- **The run of a left turn beside one that is absent or goes all around splits its last
tower.** -/
theorem IsRun.exists_isSplitting_left {ha : a ≤ m i} {β : Turn r} {hβ : M.IsTurnOn m β}
    {F : M.TurnRun k m i (M.leftPairs i a a β) (M.isTurnOn_leftPairs ha ha hβ)} (hF : F.IsRun)
    (hord : i = β.comp → a ≤ β.capAt ∧ a ≤ β.cupAt)
    (hβ' : β.reach = 0 ∨ β.reach = (M.path β.comp).length)
    {τ₂ τ τ₁ : Fin r → ℤ} (h₂ : IsDotStep i τ₂ τ) (h₁ : IsDotStep i τ τ₁)
    {d : M.turnObj k (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).1
        (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).2 τ₂ ⟶
      M.turnObj k (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).1
        (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).2 τ}
    {d' : M.turnObj k (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).1
        (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).1
        (M.isTurnOn_leftPairs ha ha hβ ((M.path i).length - 1 + 1)).2 τ₁}
    (hd : M.IsFirstDot m i (M.leftPairs i a a β ((M.path i).length - 1 + 1)) a d)
    (hd' : M.IsFirstDot m i (M.leftPairs i a a β ((M.path i).length - 1 + 1)) a d') :
    ∃ θ θ' : kˣ,
      IsSplitting (θ : k) (F.cupPart τ) (F.cupPart τ₂ ≫ d)
        (d' ≫ F.capPart hF τ₁ ≫
          eqToHom (turnObj_congr k (M.isTurnOn_leftPairs ha ha hβ) 0 h₁.add_single))
        (((θ : k) / θ') • (F.capPart hF τ ≫
          eqToHom (turnObj_congr k (M.isTurnOn_leftPairs ha ha hβ) 0 h₂.add_single))) ∧
      F.cupPart τ₂ ≫ d ≫ F.capPart hF τ ≫
          eqToHom (turnObj_congr k (M.isTurnOn_leftPairs ha ha hβ) 0 h₂.add_single) =
        (θ' : k) • 𝟙 _ :=
  hF.exists_isSplitting
    (fun n hn => M.isTurnStepData_left ha ha hβ hord hn fun _ => rfl)
    (fun n hn t ht => by
      rcases ht with rfl | rfl
      exacts [Or.inl ⟨rfl, min_eq_left hn.le⟩, Or.inr hβ'])
    (isRunParallel_left ha hβ hord hβ') h₂ h₁ hd hd'

end TurnRun

end TangleMarking

end FoamCat

end
