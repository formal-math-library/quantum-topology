/-
Lemmas only: slides over caps from slides over cups.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossedCaps

/-!
# A strand slides over a cap from its left

Bend the right end of the cap: a zigzag puts a cup below it, the two crossings pass the cap of
the zigzag and then the cup, where one of them is undone by the slide over the cup.  So the slide
over a cap from the left follows from the slide over a cup from the left, the zigzags and the
exchanges with distant arcs, when crossings are equivalences.

## Main definitions

* `FloerLinks.Webster.HasCrossingCupMoves`: a cup passes a distant crossing.

## Main results

* `FloerLinks.Webster.hasCapSlides_of_cupSlides`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : Type v) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ)
  [NeZero D]

/-- A cup passes a distant crossing. -/
abbrev HasCrossingCupMoves : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (i' : Fin (n - 1))
    (_hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i))
    (h h') (e : (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = r ∘ gapSkip j ∘ ⇑(crossingPerm i')⁻¹),
    FunctorsAgree C Q w D (.cup r j h (.positive r i (.nil _)))
      (.positive (r ∘ gapSkip j) i'
        (castRows e rfl (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _))))

variable {C k Q w D} (hfun : HasDiagramFunctors C k Q w D)

variable (hzig : HasZigzags C k Q w D) (hslide : HasLeftCupSlides C k Q w D)
  (hxcup : HasCrossingCupMoves C k Q w D) (hxcap : HasCrossingCapMoves C k Q w D)
  (hcaps : HasCapCapMoves C k Q w D) (hequiv : HasCrossingEquivalences C k Q w D)

include hfun hzig hslide hxcup hxcap hcaps hequiv in
/-- **A strand slides over a cap from its left**, as it slides over a cup. -/
theorem hasCapSlides_of_cupSlides : HasCapSlides C k Q w D := by
  intro n r j j' i₁ i₂ hi₁ hi₂ hj h h'
  refine functorsAgree_of_eq hfun fun _ hs => ?_
  have hlt := j.isLt
  obtain ⟨a, ha⟩ : ∃ a, (j' : ℕ) = a := ⟨_, rfl⟩
  -- the row with one more pair, for the zigzag
  let z : Fin (n + 3) := ⟨a + 3, by omega⟩
  let u : Fin (n + 3) := ⟨a + 2, by omega⟩
  let v : Fin (n + 3) := ⟨a + 1, by omega⟩
  let c : Fin (n + 3) := ⟨a, by omega⟩
  let x₁ : Fin (n + 4 - 1) := ⟨a, by omega⟩
  let x₂ : Fin (n + 4 - 1) := ⟨a + 1, by omega⟩
  let y : Fin (n + 4 - 1) := ⟨a + 2, by omega⟩
  obtain ⟨R, rfl, hR₁, hR₂⟩ := exists_comp_gapSkip_eq r z (r j.castSucc) (r j.succ)
  have hmid : R u.castSucc = ((R ∘ gapSkip (l := n + 2) z) j.succ) ∧
      R v.castSucc = ((R ∘ gapSkip (l := n + 2) z) j.castSucc) := by
    constructor <;> refine congrArg R (Fin.ext ?_) <;> simp only [gapSkip_val, z, u, v] <;>
      split_ifs <;> simp at * <;> omega
  obtain ⟨μ, b, hμ⟩ : ∃ μ b, (R ∘ gapSkip (l := n + 2) z) j.castSucc = (μ, b) := ⟨_, _, rfl⟩
  have h₀ : (R ∘ gapSkip (l := n + 2) z) j.succ = (μ, !b) := by rw [h, hμ]
  rw [hμ] at hR₁
  rw [h₀] at hR₂
  have heven : ∀ x : Fin (n + 4), (x : ℕ) = a + 1 ∨ (x : ℕ) = a + 3 → R x = (μ, b) := by
    rintro x (hx | hx)
    · rw [show x = v.castSucc from Fin.ext hx, hmid.2, hμ]
    · rw [show x = z.castSucc from Fin.ext hx, hR₁]
  have hodd : ∀ x : Fin (n + 4), (x : ℕ) = a + 2 ∨ (x : ℕ) = a + 4 → R x = (μ, !b) := by
    rintro x (hx | hx)
    · rw [show x = u.castSucc from Fin.ext hx, hmid.1, h₀]
    · rw [show x = z.succ from Fin.ext hx, hR₂]
  have key : ∀ x x' : Fin (n + 4), (x : ℕ) = x' ∨ (x : ℕ) = a + 1 ∧ (x' : ℕ) = a + 3 ∨
      (x : ℕ) = a + 3 ∧ (x' : ℕ) = a + 1 ∨ (x : ℕ) = a + 2 ∧ (x' : ℕ) = a + 4 ∨
      (x : ℕ) = a + 4 ∧ (x' : ℕ) = a + 2 → R x = R x' := by
    rintro x x' (hx | ⟨hx, hx'⟩ | ⟨hx, hx'⟩ | ⟨hx, hx'⟩ | ⟨hx, hx'⟩)
    · rw [Fin.ext hx]
    · rw [heven x (.inl hx), heven x' (.inr hx')]
    · rw [heven x (.inr hx), heven x' (.inl hx')]
    · rw [hodd x (.inl hx), hodd x' (.inr hx')]
    · rw [hodd x (.inr hx), hodd x' (.inl hx')]
  let R₁ := R ∘ ⇑(crossingPerm x₁)⁻¹
  let R₂ := R₁ ∘ ⇑(crossingPerm x₂)⁻¹
  let R₃ := R₂ ∘ ⇑(crossingPerm y)⁻¹
  have hR₁' : ∀ x : Fin (n + 4), a + 2 ≤ (x : ℕ) → R₁ x = R x := fun x hx =>
    swapped_apply_of_ne R x₁ x (by simp [x₁]; omega) (by simp [x₁]; omega)
  have hR₂' : ∀ x : Fin (n + 4), a + 3 ≤ (x : ℕ) → R₂ x = R₁ x := fun x hx =>
    swapped_apply_of_ne R₁ x₂ x (by simp [x₂]; omega) (by simp [x₂]; omega)
  have hR₃' : ∀ x : Fin (n + 4), (x : ℕ) ≤ a + 1 → R₃ x = R₂ x := fun x hx =>
    swapped_apply_of_ne R₂ y x (by simp [y]; omega) (by simp [y]; omega)
  -- the ends of the caps and cups
  have hz₀ : R z.succ = ((R z.castSucc).1, !(R z.castSucc).2) := by rw [hR₁, hR₂]
  have hu₀ : R u.succ = ((R u.castSucc).1, !(R u.castSucc).2) := by
    rw [heven _ (.inr rfl), hodd _ (.inl rfl)]
    simp
  have hu₁ : R₁ u.succ = ((R₁ u.castSucc).1, !(R₁ u.castSucc).2) := by
    rw [hR₁' _ (by simp [u]), hR₁' _ (by simp [u]), hu₀]
  have hz₁ : R₁ z.succ = ((R₁ z.castSucc).1, !(R₁ z.castSucc).2) := by
    rw [hR₁' _ (by simp [z]), hR₁' _ (by simp [z]), hz₀]
  have hz₂ : R₂ z.succ = ((R₂ z.castSucc).1, !(R₂ z.castSucc).2) := by
    rw [hR₂' _ (by simp [z]), hR₂' _ (by simp [z]), hz₁]
  have hval : ∀ (s t : Fin (n + 4)), (s : ℕ) = a → (t : ℕ) = a + 1 →
      R₂ s = (μ, b) ∧ R₂ t = (μ, !b) := fun s t hs ht =>
    ⟨(congrArg R (Fin.ext (by
        simp only [crossingPerm_inv_val, x₁, x₂, v, Fin.val_castSucc]
        split_ifs <;> omega))).trans (heven v.castSucc (.inl rfl)),
      (congrArg R (Fin.ext (by
        simp only [crossingPerm_inv_val, x₁, x₂, u, Fin.val_castSucc]
        split_ifs <;> omega))).trans (hodd u.castSucc (.inl rfl))⟩
  have hc₂ : R₂ c.succ = ((R₂ c.castSucc).1, !(R₂ c.castSucc).2) := by
    obtain ⟨h1, h2⟩ := hval c.castSucc c.succ rfl rfl
    rw [h1, h2]
  have hc₃ : R₃ c.succ = ((R₃ c.castSucc).1, !(R₃ c.castSucc).2) := by
    rw [hR₃' _ (by simp [c]), hR₃' _ (by simp [c]), hc₂]
  have hlo : R₃ u.castSucc = (μ, b) :=
    (congrArg R (Fin.ext (by
      simp only [crossingPerm_inv_val, x₁, x₂, y, u, z, Fin.val_castSucc]
      split_ifs <;> omega))).trans (heven z.castSucc (.inr rfl))
  have hv₃ : R₃ v.succ = ((R₃ v.castSucc).1, !(R₃ v.castSucc).2) := by
    rw [show R₃ v.succ = (μ, b) from hlo,
      hR₃' _ (by simp [v]),
      (hval c.castSucc v.castSucc rfl rfl).2]
    simp
  -- equal rows
  have p : R ∘ gapSkip (l := n + 2) u = R ∘ gapSkip (l := n + 2) z :=
    (comp_gapSkip_eq R u z rfl (by rw [hodd _ (.inl rfl), hodd _ (.inr rfl)])).symm
  have q₁ : (R ∘ gapSkip (l := n + 2) z) ∘ ⇑(crossingPerm i₁)⁻¹ =
      R₁ ∘ gapSkip (l := n + 2) z :=
    (swapped_comp_gapSkip_distant R z x₁ i₁
      (.inl ⟨by simp [x₁, z], by simp [x₁]; omega⟩)).symm
  have q₂ : (R₁ ∘ gapSkip (l := n + 2) z) ∘ ⇑(crossingPerm i₂)⁻¹ =
      R₂ ∘ gapSkip (l := n + 2) z :=
    (swapped_comp_gapSkip_distant R₁ z x₂ i₂
      (.inl ⟨by simp [x₂, z], by simp [x₂]; omega⟩)).symm
  have q₃ : (R₂ ∘ gapSkip (l := n + 2) c) ∘ ⇑(crossingPerm i₁)⁻¹ =
      R₃ ∘ gapSkip (l := n + 2) c :=
    (swapped_comp_gapSkip_distant R₂ c y i₁
      (.inr ⟨by simp [c, y], by simp [y]; omega⟩)).symm
  have g : R₁ ∘ gapSkip (l := n + 2) u = R ∘ gapSkip (l := n + 2) u ∘ ⇑(crossingPerm i₁)⁻¹ :=
    swapped_comp_gapSkip_distant R u x₁ i₁ (.inl ⟨by simp [x₁, u], by simp [x₁]; omega⟩)
  have hr : R₂ ∘ gapSkip (l := n + 2) c = R ∘ gapSkip (l := n + 2) z := by
    funext x
    refine key _ _ ?_
    simp only [crossingPerm_inv_val, gapSkip_val, c, z, x₁, x₂]
    split_ifs <;> omega
  have f : R₃ ∘ gapSkip (l := n + 2) c = R₃ ∘ gapSkip (l := n + 2) v := by
    refine (comp_gapSkip_eq R₃ c v rfl ?_).symm
    rw [show R₃ v.succ = (μ, b) from hlo,
      hR₃' _ (by simp [c]),
      (hval c.castSucc c.succ rfl rfl).1]
  have g₂ : R₁ ∘ gapSkip (l := n + 2) u = R₃ ∘ gapSkip (l := n + 2) v :=
    g.trans ((congrArg (· ∘ ⇑(crossingPerm i₁)⁻¹) (p.trans hr.symm)).trans (q₃.trans f))
  have o : (R₂ ∘ gapSkip (l := n + 2) z) ∘ gapSkip j' =
      (R₂ ∘ gapSkip (l := n + 2) c) ∘ gapSkip j :=
    comp_gapSkip_comm R₂ c z j' j (.inl ⟨by simp [c, z], ha, by simp [z]; omega⟩)
  have hd : (R₂ ∘ gapSkip (l := n + 2) z) j'.succ =
      (((R₂ ∘ gapSkip (l := n + 2) z) j'.castSucc).1,
        !((R₂ ∘ gapSkip (l := n + 2) z) j'.castSucc).2) :=
    ((congrArg (· ∘ ⇑(crossingPerm i₂)⁻¹) q₁).trans q₂) ▸ h'
  have he : (R₂ ∘ gapSkip (l := n + 2) c) j.succ =
      (((R₂ ∘ gapSkip (l := n + 2) c) j.castSucc).1,
        !((R₂ ∘ gapSkip (l := n + 2) c) j.castSucc).2) := hr.symm ▸ h
  -- the moves
  have hz := (hzig R u z (.inr rfl) hu₀ hz₀).diagramMor_comp_eqToHom hfun rfl p.symm
  have hx₁ := (hxcap R z x₁ i₁ (.inl ⟨by simp [x₁, z], by simp [x₁]; omega⟩) hz₀
    hz₁).diagramMor_comp_eqToHom hfun rfl q₁
  have hx₂ := (hxcap R₁ z x₂ i₂ (.inl ⟨by simp [x₂, z], by simp [x₂]; omega⟩) hz₁
    hz₂).diagramMor_comp_eqToHom hfun rfl q₂
  have hx₃ := (hxcap R₂ c y i₁ (.inr ⟨by simp [c, y], by simp [y]; omega⟩) hc₂
    hc₃).diagramMor_comp_eqToHom hfun rfl q₃
  have hcc := (hcaps R₂ c z j' j (by simp [c, z]) ha (by simp [z]; omega) hz₂ hd hc₂
    he).diagramMor_comp_eqToHom hfun rfl o
  have hxu := (hxcup R u x₁ i₁ (.inl ⟨by simp [x₁, u], by simp [x₁]; omega⟩) hu₀ hu₁
    g).diagramMor_comp_eqToHom hfun rfl rfl
  have hsl := (hslide R₁ u v x₂ y rfl rfl rfl hu₁ hv₃).diagramMor_comp_eqToHom hfun g₂ rfl
  have hz' := (hzig R₃ v c (.inl rfl) hv₃ hc₃).diagramMor_comp_eqToHom hfun rfl f
  simp only [diagramMor_cup, diagramMor_cap, diagramMor_positive, diagramMor_castRows,
    diagramMor_nil, Category.comp_id, eqToHom_refl,
    Category.id_comp] at hz hx₁ hx₂ hx₃ hcc hxu hsl hz' ⊢
  replace hz : cupMor hfun R u hu₀ ≫ capMor hfun R z hz₀ =
      eqToHom (congrArg (rowObj C Q w D) p) := by
    simpa using (comp_eqToHom_iff _ _ _).1 hz
  replace hz' : cupMor hfun R₃ v hv₃ ≫ capMor hfun R₃ c hc₃ =
      eqToHom (congrArg (rowObj C Q w D) f.symm) := by
    simpa using (comp_eqToHom_iff _ _ _).1 hz'
  replace hx₁ : capMor hfun R z hz₀ ≫ crossMor hfun (R ∘ gapSkip (l := n + 2) z) i₁ =
      (crossMor hfun R x₁ ≫ capMor hfun R₁ z hz₁) ≫
        eqToHom (congrArg (rowObj C Q w D) q₁.symm) := (comp_eqToHom_iff _ _ _).1 hx₁
  replace hx₂ : capMor hfun R₁ z hz₁ ≫ crossMor hfun (R₁ ∘ gapSkip (l := n + 2) z) i₂ =
      (crossMor hfun R₁ x₂ ≫ capMor hfun R₂ z hz₂) ≫
        eqToHom (congrArg (rowObj C Q w D) q₂.symm) := (comp_eqToHom_iff _ _ _).1 hx₂
  replace hx₃ : capMor hfun R₂ c hc₂ ≫ crossMor hfun (R₂ ∘ gapSkip (l := n + 2) c) i₁ =
      (crossMor hfun R₂ y ≫ capMor hfun R₃ c hc₃) ≫
        eqToHom (congrArg (rowObj C Q w D) q₃.symm) := (comp_eqToHom_iff _ _ _).1 hx₃
  replace hcc : capMor hfun R₂ z hz₂ ≫ capMor hfun (R₂ ∘ gapSkip (l := n + 2) z) j' hd =
      (capMor hfun R₂ c hc₂ ≫ capMor hfun (R₂ ∘ gapSkip (l := n + 2) c) j he) ≫
        eqToHom (congrArg (rowObj C Q w D) o.symm) := (comp_eqToHom_iff _ _ _).1 hcc
  replace hxu : cupMor hfun R u hu₀ ≫ crossMor hfun R x₁ =
      crossMor hfun (R ∘ gapSkip (l := n + 2) u) i₁ ≫
        eqToHom (congrArg (rowObj C Q w D) g.symm) ≫ cupMor hfun R₁ u hu₁ := hxu
  replace hsl : cupMor hfun R₁ u hu₁ ≫ crossMor hfun R₁ x₂ ≫ crossMor hfun R₂ y =
      eqToHom (congrArg (rowObj C Q w D) g₂) ≫ cupMor hfun R₃ v hv₃ := hsl
  have hY : crossMor hfun R₂ y ≫ uncrossMor hfun R₂ y = 𝟙 (rowObj C Q w D R₂) :=
    (crossMor_uncrossMor hfun hequiv R₂ y).1
  have hY' : uncrossMor hfun R₂ y ≫ crossMor hfun R₂ y = 𝟙 (rowObj C Q w D R₃) :=
    (crossMor_uncrossMor hfun hequiv R₂ y).2
  have hsl' : cupMor hfun R₁ u hu₁ ≫ crossMor hfun R₁ x₂ =
      eqToHom (congrArg (rowObj C Q w D) g₂) ≫ cupMor hfun R₃ v hv₃ ≫ uncrossMor hfun R₂ y := by
    rw [← reassoc_of% hsl, hY]
    exact congrArg _ (Category.comp_id _).symm
  have hback : uncrossMor hfun R₂ y ≫ capMor hfun R₂ c hc₂ =
      capMor hfun R₃ c hc₃ ≫ eqToHom (congrArg (rowObj C Q w D) q₃.symm) ≫
        uncrossMor hfun (R₂ ∘ gapSkip (l := n + 2) c) i₁ :=
    calc uncrossMor hfun R₂ y ≫ capMor hfun R₂ c hc₂
        = uncrossMor hfun R₂ y ≫ (capMor hfun R₂ c hc₂ ≫
            crossMor hfun (R₂ ∘ gapSkip (l := n + 2) c) i₁) ≫
              uncrossMor hfun (R₂ ∘ gapSkip (l := n + 2) c) i₁ := by
          rw [Category.assoc, (crossMor_uncrossMor hfun hequiv _ i₁).1, Category.comp_id]
      _ = (uncrossMor hfun R₂ y ≫ crossMor hfun R₂ y) ≫ capMor hfun R₃ c hc₃ ≫
            eqToHom (congrArg (rowObj C Q w D) q₃.symm) ≫
              uncrossMor hfun (R₂ ∘ gapSkip (l := n + 2) c) i₁ := by
          rw [hx₃]
          simp only [Category.assoc]
      _ = _ := by rw [hY']; exact Category.id_comp _
  calc (crossMor hfun (R ∘ gapSkip (l := n + 2) z) i₁ ≫ crossMor hfun _ i₂ ≫
        capMor hfun _ j' h') ≫ eqToHom (congrArg (rowObj C Q w D) hs)
      = eqToHom (congrArg (rowObj C Q w D) p.symm) ≫
          (cupMor hfun R u hu₀ ≫ capMor hfun R z hz₀) ≫
            crossMor hfun (R ∘ gapSkip (l := n + 2) z) i₁ ≫ crossMor hfun _ i₂ ≫
              capMor hfun _ j' h' ≫ eqToHom (congrArg (rowObj C Q w D) hs) := by
        rw [hz]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
    _ = eqToHom (congrArg (rowObj C Q w D) p.symm) ≫ (cupMor hfun R u hu₀ ≫
          crossMor hfun R x₁) ≫ crossMor hfun R₁ x₂ ≫ capMor hfun R₂ c hc₂ ≫
            capMor hfun (R₂ ∘ gapSkip (l := n + 2) c) j he ≫
              eqToHom (congrArg (rowObj C Q w D) (congrArg (· ∘ gapSkip j) hr)) := by
        rw [crossMor_congr hfun q₁ i₂, Category.assoc, reassoc_of% hx₁,
          capMor_congr hfun ((congrArg (· ∘ ⇑(crossingPerm i₂)⁻¹) q₁).trans q₂) j' h' hd]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [reassoc_of% hx₂]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [reassoc_of% hcc]
        simp only [eqToHom_trans]
    _ = eqToHom (congrArg (rowObj C Q w D) p.symm) ≫
          crossMor hfun (R ∘ gapSkip (l := n + 2) u) i₁ ≫
            eqToHom (congrArg (rowObj C Q w D) (g.symm.trans g₂)) ≫
              (cupMor hfun R₃ v hv₃ ≫ uncrossMor hfun R₂ y ≫ capMor hfun R₂ c hc₂) ≫
                capMor hfun (R₂ ∘ gapSkip (l := n + 2) c) j he ≫
                  eqToHom (congrArg (rowObj C Q w D) (congrArg (· ∘ gapSkip j) hr)) := by
        rw [hxu]
        simp only [Category.assoc]
        rw [reassoc_of% hsl']
        simp only [eqToHom_trans_assoc]
    _ = capMor hfun (R ∘ gapSkip (l := n + 2) z) j h := by
        rw [hback, reassoc_of% hz', capMor_congr hfun hr.symm j h he,
          crossMor_congr hfun (p.trans hr.symm) i₁]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [reassoc_of% (crossMor_uncrossMor hfun hequiv (R₂ ∘ gapSkip (l := n + 2) c) i₁).1]

end FloerLinks.Webster

end
