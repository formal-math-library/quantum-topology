import Canon.Lemmas.FreeFermion.Suspension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Pullbacks and the square of two suspension coordinates

Pullback of phases is functorial and homotopy invariant and commutes with the suspension. On a
square of two coordinates with equal signs the exchange of the coordinates is homotopic, by
rotations keeping the boundary, to the reversal of one of them.
-/

namespace FreeFermion

open Matrix
open scoped unitInterval

variable {G : Symm} {X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X''] {τ : G.ι → C(X, X)} {τ' : G.ι → C(X', X')} {τ'' : G.ι → C(X'', X'')}
  {Y : Set X} {Y' : Set X'} {Y'' : Set X''} {e : G.ι → ℤˣ}

/-- Pullbacks compose. -/
lemma Phases.map_map (f : C(X', X)) (g : C(X'', X')) (hf : Data.IsMap τ' Y' τ Y f)
    (hg : Data.IsMap τ'' Y'' τ' Y' g) (hfg : Data.IsMap τ'' Y'' τ Y (f.comp g))
    (z : Phases G τ Y) : Phases.map g hg (Phases.map f hf z) = Phases.map (f.comp g) hfg z := by
  have : (Phases.map g hg).comp (Phases.map f hf) = Phases.map (f.comp g) hfg :=
    Phases.hom_ext fun d => by
      simp only [AddMonoidHom.comp_apply, Phases.map_cls]
      rfl
  exact DFunLike.congr_fun this z

/-- Pullback along the identity. -/
lemma Phases.map_id (f : C(X, X)) (hf : Data.IsMap τ Y τ Y f) (h : ∀ x, f x = x)
    (z : Phases G τ Y) : Phases.map f hf z = z := by
  have : Phases.map f hf = AddMonoidHom.id _ :=
    Phases.hom_ext fun d => by
      rw [Phases.map_cls, AddMonoidHom.id_apply]
      congr 1
      simp [Data.comap, h]
  exact DFunLike.congr_fun this z

/-- Homotopic maps of pairs have the same pullback. -/
lemma Phases.map_homotopy (F : C(X' × I, X))
    (hF : Data.IsMap (cylinderAct τ') (Y' ×ˢ Set.univ) τ Y F)
    {f₀ f₁ : C(X', X)} (h₀ : ∀ x, F (x, 0) = f₀ x) (h₁ : ∀ x, F (x, 1) = f₁ x)
    (hf₀ : Data.IsMap τ' Y' τ Y f₀) (hf₁ : Data.IsMap τ' Y' τ Y f₁) :
    Phases.map f₀ hf₀ = Phases.map f₁ hf₁ :=
  Phases.hom_ext fun d => by
    rw [Phases.map_cls, Phases.map_cls]
    convert Phases.cls_homotopy (d.comap F hF) using 2
    · simp [Data.comap, cylinderSection, h₀]
    · simp [Data.comap, cylinderSection, h₁]

/-- The suspension commutes with pullback. -/
lemma map_beta (f : C(X', X)) (hf : Data.IsMap (extAct e τ') Y' (extAct e τ) Y f)
    (hf' : Data.IsMap (suspAct τ' e) (suspSet Y') (suspAct τ e) (suspSet Y)
      (f.prodMap (ContinuousMap.id SI)))
    (z : Phases (G.ext e) (extAct e τ) Y) :
    Phases.map (f.prodMap (ContinuousMap.id SI)) hf' (beta G τ e Y z) =
      beta G τ' e Y' (Phases.map f hf z) := by
  have : (Phases.map (f.prodMap (ContinuousMap.id SI)) hf').comp (beta G τ e Y) =
      (beta G τ' e Y').comp (Phases.map f hf) :=
    Phases.hom_ext fun d => by
      simp only [AddMonoidHom.comp_apply, beta_cls, Phases.map_cls]
      rfl
  exact DFunLike.congr_fun this z

/-- The larger absolute value of two numbers. -/
noncomputable def supAbs (a b : ℝ) : ℝ := max |a| |b|

/-- A rotation by the angle `θ` and rescaling which keeps the larger absolute value. -/
noncomputable def squareTurn (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (supAbs p.1 p.2 / supAbs (Real.cos θ * p.1 - Real.sin θ * p.2)
      (Real.sin θ * p.1 + Real.cos θ * p.2)) •
    (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

/-- The larger absolute value is unchanged by a common sign. -/
lemma supAbs_neg (a b : ℝ) : supAbs (-a) (-b) = supAbs a b := by simp [supAbs]

/-- Only zero has both absolute values zero. -/
lemma eq_zero_of_supAbs {a b : ℝ} (h : supAbs a b = 0) : a = 0 ∧ b = 0 :=
  ⟨abs_nonpos_iff.1 ((le_max_left _ _).trans h.le), abs_nonpos_iff.1 ((le_max_right _ _).trans h.le)⟩

/-- Turning keeps the larger absolute value. -/
lemma supAbs_squareTurn (θ : ℝ) (p : ℝ × ℝ) :
    supAbs (squareTurn θ p).1 (squareTurn θ p).2 = supAbs p.1 p.2 := by
  set a := Real.cos θ * p.1 - Real.sin θ * p.2 with hadef
  set b := Real.sin θ * p.1 + Real.cos θ * p.2 with hbdef
  have hr0 : 0 ≤ supAbs a b := le_max_of_le_left (abs_nonneg _)
  have hp0 : 0 ≤ supAbs p.1 p.2 := le_max_of_le_left (abs_nonneg _)
  show supAbs (supAbs p.1 p.2 / supAbs a b * a) (supAbs p.1 p.2 / supAbs a b * b) = _
  rw [supAbs, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg _),
    abs_of_nonneg (div_nonneg hp0 hr0)]
  rcases eq_or_ne (supAbs a b) 0 with h | h
  · obtain ⟨ha, hb⟩ := eq_zero_of_supAbs h
    have hp1 : p.1 = 0 := by
      linear_combination Real.cos θ * (hadef.symm.trans ha) + Real.sin θ * (hbdef.symm.trans hb) -
        p.1 * Real.cos_sq_add_sin_sq θ
    have hp2 : p.2 = 0 := by
      linear_combination Real.cos θ * (hbdef.symm.trans hb) - Real.sin θ * (hadef.symm.trans ha) -
        p.2 * Real.cos_sq_add_sin_sq θ
    simp [supAbs, hp1, hp2, ha, hb]
  · exact div_mul_cancel₀ _ h

/-- Turning commutes with signs. -/
lemma squareTurn_smul (θ : ℝ) {r : ℝ} (hr : r = 1 ∨ r = -1) (p : ℝ × ℝ) :
    squareTurn θ (r • p) = r • squareTurn θ p := by
  rcases hr with rfl | rfl
  · simp
  · simp only [neg_smul, one_smul, squareTurn, Prod.fst_neg, Prod.snd_neg]
    rw [show Real.cos θ * -p.1 - Real.sin θ * -p.2 = -(Real.cos θ * p.1 - Real.sin θ * p.2) by ring,
      show Real.sin θ * -p.1 + Real.cos θ * -p.2 = -(Real.sin θ * p.1 + Real.cos θ * p.2) by ring,
      supAbs_neg, supAbs_neg, ← Prod.neg_mk, smul_neg]

/-- No turn. -/
lemma squareTurn_zero (p : ℝ × ℝ) : squareTurn 0 p = p := by
  rcases eq_or_ne (supAbs p.1 p.2) 0 with h | h
  · obtain ⟨h1, h2⟩ := eq_zero_of_supAbs h
    obtain ⟨a, b⟩ := p
    simp_all [squareTurn]
  · simp [squareTurn, div_self h]

/-- A quarter turn. -/
lemma squareTurn_quarter (p : ℝ × ℝ) : squareTurn (Real.pi / 2) p = (-p.2, p.1) := by
  have hs : supAbs (-p.2) p.1 = supAbs p.1 p.2 := by simp [supAbs, max_comm]
  rcases eq_or_ne (supAbs p.1 p.2) 0 with h | h
  · obtain ⟨h1, h2⟩ := eq_zero_of_supAbs h
    simp [squareTurn, h1, h2]
  · simp [squareTurn, hs, div_self h]

/-- Turning is continuous in the angle and the point. -/
lemma continuous_squareTurn :
    Continuous fun q : (ℝ × ℝ) × ℝ => squareTurn q.2 q.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨a, b⟩, θ⟩
  by_cases h : supAbs (Real.cos θ * a - Real.sin θ * b) (Real.sin θ * a + Real.cos θ * b) = 0
  · have h0 : squareTurn θ (a, b) = 0 := by simp [squareTurn, h]
    have hz : supAbs a b = 0 := by
      have := supAbs_squareTurn θ (a, b)
      simpa [h0, supAbs] using this.symm
    rw [ContinuousAt, show squareTurn ((a, b), θ).2 ((a, b), θ).1 = 0 from h0]
    refine squeeze_zero_norm (a := fun q : (ℝ × ℝ) × ℝ => supAbs q.1.1 q.1.2) (fun q => ?_) ?_
    · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (supAbs_squareTurn q.2 q.1).le
    · rw [← hz]
      exact Continuous.tendsto (by unfold supAbs; fun_prop) ((a, b), θ)
  · have hn : Continuous fun q : (ℝ × ℝ) × ℝ => supAbs q.1.1 q.1.2 := by unfold supAbs; fun_prop
    have hd : Continuous fun q : (ℝ × ℝ) × ℝ => supAbs (Real.cos q.2 * q.1.1 - Real.sin q.2 * q.1.2)
        (Real.sin q.2 * q.1.1 + Real.cos q.2 * q.1.2) := by unfold supAbs; fun_prop
    have hv : Continuous fun q : (ℝ × ℝ) × ℝ => ((Real.cos q.2 * q.1.1 - Real.sin q.2 * q.1.2,
        Real.sin q.2 * q.1.1 + Real.cos q.2 * q.1.2) : ℝ × ℝ) := by fun_prop
    exact ((hn.continuousAt (x := ((a, b), θ))).div₀ (hd.continuousAt (x := ((a, b), θ))) h).smul
      (hv.continuousAt (x := ((a, b), θ)))

/-- The turned square on a product. -/
noncomputable def turnSquare (X : Type) [TopologicalSpace X] :
    C(((X × SI) × SI) × I, (X × SI) × SI) where
  toFun q :=
    ((q.1.1.1, ⟨(squareTurn (Real.pi / 2 * q.2) (q.1.1.2, q.1.2)).1, by
      have h := supAbs_squareTurn (Real.pi / 2 * q.2) ((q.1.1.2 : ℝ), (q.1.2 : ℝ))
      have h1 : supAbs (q.1.1.2 : ℝ) q.1.2 ≤ 1 :=
        max_le (abs_le.2 q.1.1.2.2) (abs_le.2 q.1.2.2)
      exact abs_le.1 ((le_max_left _ _).trans (h.le.trans h1))⟩),
      ⟨(squareTurn (Real.pi / 2 * q.2) (q.1.1.2, q.1.2)).2, by
      have h := supAbs_squareTurn (Real.pi / 2 * q.2) ((q.1.1.2 : ℝ), (q.1.2 : ℝ))
      have h1 : supAbs (q.1.1.2 : ℝ) q.1.2 ≤ 1 :=
        max_le (abs_le.2 q.1.1.2.2) (abs_le.2 q.1.2.2)
      exact abs_le.1 ((le_max_right _ _).trans (h.le.trans h1))⟩)
  continuous_toFun := by
    have hc : Continuous fun q : ((X × SI) × SI) × I =>
        squareTurn (Real.pi / 2 * q.2) ((q.1.1.2 : ℝ), (q.1.2 : ℝ)) :=
      continuous_squareTurn.comp (((continuous_subtype_val.comp (by fun_prop)).prodMk
        (continuous_subtype_val.comp (by fun_prop))).prodMk (by fun_prop))
    exact ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_fst.comp hc).subtype_mk _)).prodMk ((continuous_snd.comp hc).subtype_mk _)

/-- Exchange of the two coordinates. -/
def swapSquare (X : Type) [TopologicalSpace X] : C((X × SI) × SI, (X × SI) × SI) :=
  ⟨fun p => ((p.1.1, p.2), p.1.2), by fun_prop⟩

/-- Reversal of the inner coordinate. -/
noncomputable def flipInner (X : Type) [TopologicalSpace X] : C(X × SI, X × SI) :=
  (ContinuousMap.id X).prodMap (siAct (-1))

/-- Reversing twice does nothing. -/
lemma flipInner_flipInner (p : X × SI) : flipInner X (flipInner X p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [flipInner, siAct]

/-- Reversal commutes with the actions. -/
lemma isMap_flipInner (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (Y : Set X) :
    Data.IsMap (suspAct τ e) (suspSet Y) (suspAct τ e) (suspSet Y) (flipInner X) := by
  refine ⟨fun i p => Prod.ext rfl (Subtype.ext ?_), fun p hp => ?_⟩
  · simp [flipInner, suspAct, siAct]
  · rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (by simpa [flipInner, siAct] using hp)

/-- The exchange commutes with actions by equal signs. -/
lemma isMap_swapSquare (τ : G.ι → C(X, X)) (f e : G.ι → ℤˣ) (Y : Set X) :
    Data.IsMap (suspAct (suspAct τ f) e) (suspSet (suspSet Y))
      (suspAct (suspAct τ e) f) (suspSet (suspSet Y)) (swapSquare X) :=
  ⟨fun _ _ => rfl, fun _ hp => by
    rcases hp with (hp | hp) | hp
    exacts [Or.inl (Or.inl hp), Or.inr hp, Or.inl (Or.inr hp)]⟩

/-- With equal signs, exchanging the coordinates acts on phases as reversing one of them. -/
lemma map_swapSquare (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (Y : Set X)
    (h : Data.IsMap (suspAct (suspAct τ e) e) (suspSet (suspSet Y)) (suspAct (suspAct τ e) e)
      (suspSet (suspSet Y)) ((flipInner X).prodMap (ContinuousMap.id SI))) :
    Phases.map (swapSquare X) (isMap_swapSquare τ e e Y) =
      Phases.map ((flipInner X).prodMap (ContinuousMap.id SI)) h := by
  let F : C(((X × SI) × SI) × I, (X × SI) × SI) :=
    ((flipInner X).prodMap (ContinuousMap.id SI)).comp (turnSquare X)
  have hT : Data.IsMap (cylinderAct (suspAct (suspAct τ e) e)) (suspSet (suspSet Y) ×ˢ Set.univ)
      (suspAct (suspAct τ e) e) (suspSet (suspSet Y)) (turnSquare X) := by
    refine ⟨fun i q => ?_, fun q hq => ?_⟩
    · have hr : ((e i : ℤ) : ℝ) = 1 ∨ ((e i : ℤ) : ℝ) = -1 := by
        rcases Int.units_eq_one_or (e i) with h | h <;> simp [h]
      have ht := squareTurn_smul (Real.pi / 2 * q.2) hr ((q.1.1.2 : ℝ), (q.1.2 : ℝ))
      simp only [Prod.smul_mk, smul_eq_mul] at ht
      refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_)
      · exact congrArg Prod.fst ht
      · exact congrArg Prod.snd ht
    · rcases hq.1 with (hy | hs) | ht
      · exact Or.inl (Or.inl hy)
      all_goals
        have h := supAbs_squareTurn (Real.pi / 2 * q.2) ((q.1.1.2 : ℝ), (q.1.2 : ℝ))
        have h1 : supAbs (q.1.1.2 : ℝ) q.1.2 = 1 := le_antisymm
          (max_le (abs_le.2 q.1.1.2.2) (abs_le.2 q.1.2.2)) (by
            first
            | exact hs.ge.trans (le_max_left _ _)
            | exact ht.ge.trans (le_max_right _ _))
        rw [h1] at h
        rcases max_choice |(squareTurn (Real.pi / 2 * q.2) ((q.1.1.2 : ℝ), (q.1.2 : ℝ))).1|
            |(squareTurn (Real.pi / 2 * q.2) ((q.1.1.2 : ℝ), (q.1.2 : ℝ))).2| with hm | hm <;>
          rw [supAbs, hm] at h
        exacts [Or.inl (Or.inr h), Or.inr h]
  refine (Phases.map_homotopy F ⟨fun i q => ?_, fun q hq => h.mapsTo (hT.mapsTo hq)⟩
    (fun p => ?_) (fun p => ?_) h (isMap_swapSquare τ e e Y)).symm
  · simp only [F, ContinuousMap.comp_apply, hT.comm, h.comm]
  · refine congrArg ((flipInner X).prodMap (ContinuousMap.id SI)) ?_
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_) <;>
      simp [turnSquare, squareTurn_zero]
  · refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_) <;>
      simp [F, turnSquare, squareTurn_quarter, flipInner, siAct, swapSquare]

end FreeFermion
