/-
Borders with at most one unknown and one equation, and transport along a family that has one
border.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Small borders

A linear map is framed by the border without unknowns and equations when it is bijective.  A
family that is framed by one border carries an orientation of its first map to the product of two
relative signs.

## Main results

* `SkeinCount.isFraming_noBorder_iff`: the framings without unknowns and equations.
* `SkeinCount.transportSign_noBorder`: transport on trivial spaces.
* `SkeinCount.relSign_singleBorder`: the relative sign of a border with one unknown and one equation
  and of the border without them.
* `SkeinCount.transportSign_singleBorder`: transport along a family with one border.
-/

open Set SingularInstanton

noncomputable section

namespace SkeinCount

universe u v

variable {U : Type u} {T : Type v}

/-- The border without unknowns and equations. -/
def noBorder : Border U T := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- The border with one unknown, along `ψ`, and the equation given by `q`. -/
def singleBorder (ψ : T) (q : U → ℝ) : Border U T := ⟨1, 1, fun _ => ψ, fun u _ => q u, 0⟩

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {Q0 : Set (U → ℝ)}

/-- The border without unknowns and equations frames the bijective maps. -/
theorem isFraming_noBorder_iff {D : U → T} {U0 : Set U} {T0 : Set T} :
    (noBorder : Border U T).IsFraming D U0 T0 Q0 ↔ ∀ f ∈ T0, ∃! w, w ∈ U0 ∧ D w = f := by
  have h : ∀ (x : U × (Fin 0 → ℝ)) (f : T) (y : Fin 0 → ℝ),
      Border.extend D Fin.elim0 (fun _ => Fin.elim0) 0 x = (f, y) ↔ D x.1 = f := fun x f y => by
    rw [Border.extend, Prod.mk.injEq, and_iff_left (Subsingleton.elim _ _)]
    simp
  rw [noBorder, Border.isFraming_mk_iff]
  constructor
  · rintro ⟨-, -, -, -, h1⟩ f hf
    obtain ⟨x, ⟨hx, hD⟩, hu⟩ := h1 f hf 0
    exact ⟨x.1, ⟨hx, (h x f 0).1 hD⟩, fun w hw =>
      congrArg Prod.fst (hu (w, 0) ⟨hw.1, (h (w, 0) f 0).2 hw.2⟩)⟩
  · intro h1
    refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _, fun f hf y => ?_⟩
    obtain ⟨w, hw, hu⟩ := h1 f hf
    exact ⟨(w, 0), ⟨hw.1, (h (w, 0) f y).2 hw.2⟩, fun x hx =>
      Prod.ext (hu _ ⟨hx.1, (h x f y).1 hx.2⟩) (Subsingleton.elim _ _)⟩

/-- The border without unknowns and equations is a complex framing when it is a framing. -/
theorem isComplexFraming_noBorder {D : U → T} {J : U → U} {JT : T → T} {U0 : Set U} {T0 : Set T}
    (h : (noBorder : Border U T).IsFraming D U0 T0 Q0) :
    (noBorder : Border U T).IsComplexFraming D J JT U0 T0 Q0 := by
  refine ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, ?_, fun _ _ i => i.elim0, h⟩
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext
    (funext fun j : Fin 0 => j.elim0) (Prod.ext (funext fun _ => funext fun i : Fin 0 => i.elim0)
      (funext fun i : Fin 0 => i.elim0))))))

/-- **Trivial spaces.** Maps of trivial spaces are bijective, and transport along them carries the
orientation `1` to itself. -/
theorem transportSign_noBorder [Subsingleton U] [Subsingleton T] (D : ℝ → U → T) :
    (∀ t, (noBorder : Border U T).IsFraming (D t) univ univ Q0) ∧
      TransportSign D univ univ Q0 noBorder noBorder 1 := by
  have h : ∀ t, (noBorder : Border U T).IsFraming (D t) univ univ Q0 := fun t =>
    isFraming_noBorder_iff.2 fun f _ => ⟨0, ⟨trivial, Subsingleton.elim _ _⟩, fun _ _ =>
      Subsingleton.elim _ _⟩
  have hs : ∀ t, relSign (D t) (univ : Set U) (univ : Set T) Q0 noBorder noBorder = 1 := fun t =>
    relSign_self (U0 := ⊤) (T0 := ⊤) (h t) trivial trivial (Subsingleton.elim _ _)
  refine ⟨h, fun t _ => ⟨⟨⊤, rfl, ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ =>
    Subsingleton.elim _ _⟩⟩, ⊤, rfl⟩, 0, ![0, 1], fun _ => noBorder, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp, fun _ t _ => h t,
    fun _ _ _ _ => ⟨?_, fun q _ => ?_⟩, ?_⟩
  · exact continuousOn_pi.2 fun j : Fin 0 => j.elim0
  · exact continuousOn_const.congr fun _ _ => congrArg q (Subsingleton.elim _ 0)
  · simp [hs]

omit [AddCommGroup U] [Module ℝ U] in
/-- The solutions of an equation with one added unknown and one added equation. -/
theorem extend_single_iff {D : U → T} {ψ : T} {q : U → ℝ} {x : U × (Fin 1 → ℝ)} {f : T}
    {y : Fin 1 → ℝ} :
    Border.extend D (fun _ => ψ) (fun u _ => q u) 0 x = (f, y) ↔
      D x.1 + x.2 0 • ψ = f ∧ q x.1 = y 0 := by
  rw [Border.extend, Prod.mk.injEq, Fin.sum_univ_one, funext_iff]
  simp

/-- The framings with one unknown and one equation. -/
theorem isFraming_singleBorder {D : U → T} {U0 : Set U} {T0 : Set T} {ψ : T} {q : U → ℝ}
    (hψ : ψ ∈ T0) (hq : q ∈ Q0) (hl : IsLinearMap ℝ q)
    (h : ∀ f ∈ T0, ∀ y : ℝ, ∃! x : U × ℝ, x.1 ∈ U0 ∧ D x.1 + x.2 • ψ = f ∧ q x.1 = y) :
    (singleBorder ψ q).IsFraming D U0 T0 Q0 := by
  rw [singleBorder, Border.isFraming_mk_iff]
  refine ⟨fun _ => hψ, fun _ => hq, fun v _ w _ => funext fun _ => hl.map_add v w,
    fun a w _ => funext fun _ => hl.map_smul a w, fun f hf y => ?_⟩
  obtain ⟨x, ⟨hx, hD⟩, hu⟩ := h f hf (y 0)
  refine ⟨(x.1, fun _ => x.2), ⟨hx, extend_single_iff.2 hD⟩, fun z hz => ?_⟩
  have h1 := hu (z.1, z.2 0) ⟨hz.1, extend_single_iff.1 hz.2⟩
  have h2 : z.1 = x.1 := congrArg Prod.fst h1
  refine Prod.ext h2 (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact congrArg Prod.snd h1

variable {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}

/-- The relative sign of a border with one unknown and one equation and of the border without them:
it is minus the sign of the value of the equation on the solution for the vector of the border. -/
theorem relSign_singleBorder (hD : IsLinearMap ℝ fun u : U0 => D u) {ψ : T} {q : U → ℝ}
    (h : (singleBorder ψ q).IsFraming D U0 T0 Q0)
    (h0 : (noBorder : Border U T).IsFraming D U0 T0 Q0) {w : U} (hw : w ∈ U0) (hwψ : D w = ψ) :
    relSign D (U0 : Set U) T0 Q0 (singleBorder ψ q) noBorder = -(SignType.sign (q w) : ℤ) := by
  have hu := h0.isUniquelySolvable_pad (μ := 1) (ν := 1) 1 rfl rfl
  have e1 : (noBorder : Border U T).padψ 1 = fun _ => 0 := rfl
  have e2 : (noBorder : Border U T).padQ 1 = fun _ _ => 0 := rfl
  have e3 : (noBorder : Border U T).padM 1 1 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have f1 : (singleBorder ψ q).padψ 1 = fun _ => ψ := by
    funext i
    fin_cases i
    rfl
  have f2 : (singleBorder ψ q).padQ 1 = fun u _ => q u := by
    funext u i
    fin_cases i
    rfl
  have f3 : (singleBorder ψ q).padM 1 1 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hq0 : q 0 = 0 := by
    have h1 := congrFun (h.2.2.2.1 0 0 U0.zero_mem) (0 : Fin 1)
    rw [zero_smul, zero_smul] at h1
    exact h1
  have hψ : ψ ∈ T0 := h.1 (0 : Fin 1)
  rw [relSign_eq hD h h0 (μ := 1) (ν := 1) (a := 0) (b := 1) rfl rfl rfl rfl, f1, f2, f3]
  rw [e1, e2, e3] at hu ⊢
  have s1 : Border.solve D (U0 : Set U) (fun _ : Fin 1 => (0 : T)) (fun _ (_ : Fin 1) => (0 : ℝ))
      1 (ψ, 0) = (w, 0) := by
    refine Border.solve_eq (hu.existsUnique _ hψ _) ⟨hw, Prod.ext ?_ (funext fun i => ?_)⟩
    · simp [Border.extend, hwψ]
    · simp [Border.extend]
  have s2 : Border.solve D (U0 : Set U) (fun _ : Fin 1 => (0 : T)) (fun _ (_ : Fin 1) => (0 : ℝ))
      1 (0, fun _ => 1) = (0, fun _ => 1) := by
    have hD0 : D 0 = 0 := hD.map_zero
    refine Border.solve_eq (hu.existsUnique _ T0.zero_mem _)
      ⟨U0.zero_mem, Prod.ext ?_ (funext fun i => ?_)⟩
    · simp [Border.extend, hD0]
    · simp [Border.extend]
  have hm : Border.compMatrix D (U0 : Set U) (fun _ : Fin 1 => ψ) (fun _ => 0) (fun u _ => q u)
      (fun _ (_ : Fin 1) => 0) 0 1 = Matrix.fromBlocks 1 1 (q w • 1) 0 := by
    ext l k
    have hs : (Pi.single (0 : Fin 1) 1 : Fin 1 → ℝ) = fun _ => 1 := by
      funext i
      fin_cases i
      rfl
    rcases l with l | l <;> rcases k with k | k <;> fin_cases l <;> fin_cases k <;>
      simp [Border.compMatrix, s1, s2, hs, hq0, Matrix.neg_mulVec]
  rw [hm, Matrix.det_fromBlocks_one₁₁]
  simp [Left.sign_neg]

/-- Transport along a family that is framed by one border with one unknown and one equation. -/
theorem transportSign_singleBorder {D : ℝ → U → T}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u) {ψ : T} {q : U → ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, (singleBorder ψ q).IsFraming (D t) U0 T0 Q0)
    (hc : ∀ f ∈ T0, ∀ y : ℝ, ∃ (w : ℝ → U) (p : ℝ → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, w t ∈ U0 ∧ D t (w t) + p t • ψ = f ∧ q (w t) = y) ∧
        ContinuousOn p (Icc 0 1) ∧ ∀ l ∈ Q0, ContinuousOn (fun t => l (w t)) (Icc 0 1))
    (f₀ f₁ : Border U T) :
    TransportSign D (U0 : Set U) T0 Q0 f₀ f₁
      (relSign (D 0) (U0 : Set U) T0 Q0 f₀ (singleBorder ψ q) *
        relSign (D 1) (U0 : Set U) T0 Q0 (singleBorder ψ q) f₁) := by
  refine ⟨fun t ht => ⟨⟨U0, rfl, hD t ht⟩, T0, rfl⟩, 0, ![0, 1], fun _ => singleBorder ψ q, rfl,
    rfl, Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp, fun i t ht => ?_,
    fun i f hf (y : Fin 1 → ℝ) => ?_, by simp⟩
  · fin_cases i
    exact hg t ht
  · fin_cases i
    obtain ⟨w, p, hx, h1, h2⟩ := hc f hf (y 0)
    have h3 : ∀ t ∈ Icc (0 : ℝ) 1, Border.solve (D t) (U0 : Set U) (fun _ : Fin 1 => ψ)
        (fun u _ => q u) 0 (f, y) = (w t, fun _ => p t) := fun t ht =>
      Border.solve_eq (((Border.isFraming_mk_iff _ _ _).1 (hg t ht)).2.2.2.2 f hf y)
        ⟨(hx t ht).1, extend_single_iff.2 (hx t ht).2⟩
    exact ⟨(continuousOn_pi.2 fun _ => h1).congr fun t ht => congrArg Prod.snd (h3 t ht),
      fun l hl => (h2 l hl).congr fun t ht => congrArg (fun z => l z.1) (h3 t ht)⟩

end SkeinCount
