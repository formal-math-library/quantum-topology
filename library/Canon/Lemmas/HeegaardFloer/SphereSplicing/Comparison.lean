/-
Comparison of two borders that follow a third one.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockBorder
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# Borders that follow a common border

Let the border `b`, followed by equations `e₀` without unknowns, frame a linear map, and let `e` be
another border of the same index.  Solve the equations extended by `b` and `e₀` for the values of
`e₀` and for the vectors of `e`.  The equations of `e` have a square matrix on these solutions: when
it is invertible, `b` followed by `e` is a framing too, and the sign of its determinant is the
relative sign of the two.  So a change of the map and of `b` that moves these values little keeps
the relative sign.

## Main definitions

* `HeegaardFloer.SphereSplicing.AreSolutions`, `HeegaardFloer.SphereSplicing.comparison`: the
  solutions and the matrix.

## Main results

* `HeegaardFloer.SphereSplicing.AreSolutions.isFraming`: the framing.
* `HeegaardFloer.SphereSplicing.AreSolutions.relSign_eq`: the relative sign.
* `HeegaardFloer.SphereSplicing.exists_pos_relSign_append`: near solutions.
-/

open Set SingularInstanton FloerAnalysis.Orientation
open FarFloer.Signs (carryBorder)

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {U T : Type*}

/-- The matrix of the border `e` on the elements `t l`, followed by the unknowns of `e`, each joined
with minus the element `s j`. -/
def comparison (e : Border U T) {n₀ : ℕ} (hn : e.n = n₀ + e.m) (t : Fin n₀ → U) (s : Fin e.m → U) :
    Matrix (Fin e.n) (Fin e.n) ℝ :=
  Matrix.of fun i k =>
    Fin.addCases (fun l => e.Q (t l) i) (fun j => e.M i j - e.Q (s j) i) (Fin.cast hn k)

private theorem comparison_left (e : Border U T) {n₀ : ℕ} (hn : e.n = n₀ + e.m) (t : Fin n₀ → U)
    (s : Fin e.m → U) (i : Fin e.n) (l : Fin n₀) :
    comparison e hn t s i (Fin.cast hn.symm (Fin.castAdd e.m l)) = e.Q (t l) i := by
  simp [comparison]

private theorem comparison_right (e : Border U T) {n₀ : ℕ} (hn : e.n = n₀ + e.m) (t : Fin n₀ → U)
    (s : Fin e.m → U) (i : Fin e.n) (j : Fin e.m) :
    comparison e hn t s i (Fin.cast hn.symm (Fin.natAdd n₀ j)) = e.M i j - e.Q (s j) i := by
  simp [comparison]

variable [AddCommGroup T] [Module ℝ T]

/-- The elements `t l` and `s j`, with unknowns of `b`, solve the equations extended by `b` and
`e₀`: the `t l` for the values of `e₀`, the `s j` for the vectors of `e`. -/
structure AreSolutions (D : U → T) (U0 : Set U) (b e₀ e : Border U T) (t : Fin e₀.n → U)
    (s : Fin e.m → U) : Prop where
  left_mem : ∀ l, t l ∈ U0
  right_mem : ∀ j, s j ∈ U0
  extend_left : ∀ l, ∃ p, Border.extend D b.ψ b.Q b.M (t l, p) = 0
  extend_right : ∀ j, ∃ p, Border.extend D b.ψ b.Q b.M (s j, p) = (e.ψ j, 0)
  left_eq : ∀ l, e₀.Q (t l) = Pi.single l 1
  right_eq : ∀ j, e₀.Q (s j) = 0

/-- The map extended by `b` followed by `e`. -/
theorem extend_append (D : U → T) (b e : Border U T) (u : U) (p : Fin b.m → ℝ) (q : Fin e.m → ℝ) :
    Border.extend D (b.append e).ψ (b.append e).Q (b.append e).M
        (u, (Fin.append p q : Fin (b.m + e.m) → ℝ)) =
      (D u + ∑ j, p j • b.ψ j + ∑ j, q j • e.ψ j,
        (Fin.append (b.Q u + b.M.mulVec p) (e.Q u + e.M.mulVec q) : Fin (b.n + e.n) → ℝ)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', φ, R, N⟩ := e
  refine Prod.ext ?_ ?_
  · show D u + ∑ j : Fin (m + m'), (Fin.append p q : Fin (m + m') → ℝ) j • Fin.append ψ φ j = _
    rw [Fin.sum_univ_add, ← add_assoc]
    simp only [Fin.append_left, Fin.append_right]
    rfl
  · funext i
    show Fin.append (Q u) (R u) i + (Matrix.of fun i j => Fin.addCases (fun i₁ =>
      Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (N i₂) j) i :
        Matrix (Fin (n + n')) (Fin (m + m')) ℝ).mulVec (Fin.append p q) i = _
    induction i using Fin.addCases <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add] <;> rfl

omit [AddCommGroup T] [Module ℝ T] in
private theorem append_M (b e : Border U T) :
    (∀ i j, (b.append e).M (Fin.castAdd e.n i) (Fin.castAdd e.m j) = b.M i j) ∧
    (∀ i j, (b.append e).M (Fin.castAdd e.n i) (Fin.natAdd b.m j) = 0) ∧
    (∀ i j, (b.append e).M (Fin.natAdd b.n i) (Fin.castAdd e.m j) = 0) ∧
    ∀ i j, (b.append e).M (Fin.natAdd b.n i) (Fin.natAdd b.m j) = e.M i j := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', φ, R, N⟩ := e
  have key (i : Fin (n + n')) (j : Fin (m + m')) :
      (Border.append ⟨m, n, ψ, Q, M⟩ ⟨m', n', φ, R, N⟩ : Border U T).M i j =
        Fin.addCases (motive := fun _ => ℝ) (fun i => Fin.addCases (M i) 0 j)
          (fun i => Fin.addCases 0 (N i) j) i := rfl
  refine ⟨fun i j => (key _ _).trans ?_, fun i j => (key _ _).trans ?_,
    fun i j => (key _ _).trans ?_, fun i j => (key _ _).trans ?_⟩ <;> simp <;> rfl

variable [AddCommGroup U] [Module ℝ U] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
  {Q0 : Set (U → ℝ)} {D : U → T} {b e₀ e : Border U T} {t : Fin e₀.n → U} {s : Fin e.m → U}

private theorem mem_of_append (hf : (b.append e).IsFraming D U0 T0 Q0) :
    (∀ j, b.ψ j ∈ T0) ∧ (∀ i, (fun u => b.Q u i) ∈ Q0) ∧ IsLinearMap ℝ fun u : U0 => b.Q u := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', φ, R, N⟩ := e
  obtain ⟨h1, h2, h3, h4, -⟩ := hf
  refine ⟨fun j => ?_, fun i => ?_, fun u v => funext fun i => ?_, fun c u => funext fun i => ?_⟩
  · have h : Fin.append ψ φ (Fin.castAdd m' j) ∈ T0 := h1 (Fin.castAdd m' j)
    rwa [Fin.append_left] at h
  · have h : (fun u => Fin.append (Q u) (R u) (Fin.castAdd n' i)) ∈ Q0 := h2 (Fin.castAdd n' i)
    simpa only [Fin.append_left] using! h
  · have h : Fin.append (Q (u + v)) (R (u + v)) (Fin.castAdd n' i) =
        Fin.append (Q u) (R u) (Fin.castAdd n' i) + Fin.append (Q v) (R v) (Fin.castAdd n' i) :=
      congrFun (h3 u u.2 v v.2) (Fin.castAdd n' i)
    simpa only [Fin.append_left] using! h
  · have h : Fin.append (Q (c • u)) (R (c • u)) (Fin.castAdd n' i) =
        c • Fin.append (Q u) (R u) (Fin.castAdd n' i) := congrFun (h4 c u u.2) (Fin.castAdd n' i)
    simpa only [Fin.append_left] using! h

private theorem isLinearMap_right (hf : (b.append e).IsFraming D U0 T0 Q0) :
    IsLinearMap ℝ fun u : U0 => e.Q u := by
  refine ⟨fun u v => funext fun i => ?_, fun c u => funext fun i => ?_⟩
  · have h : (Fin.append (b.Q (u + v)) (e.Q (u + v)) : Fin (b.n + e.n) → ℝ) (Fin.natAdd b.n i) =
        (Fin.append (b.Q u) (e.Q u) : Fin (b.n + e.n) → ℝ) (Fin.natAdd b.n i) +
          (Fin.append (b.Q v) (e.Q v) : Fin (b.n + e.n) → ℝ) (Fin.natAdd b.n i) :=
      congrFun (hf.2.2.1 u u.2 v v.2) (Fin.natAdd b.n i)
    simpa only [Fin.append_right] using! h
  · have h : (Fin.append (b.Q (c • u)) (e.Q (c • u)) : Fin (b.n + e.n) → ℝ) (Fin.natAdd b.n i) =
        c • (Fin.append (b.Q u) (e.Q u) : Fin (b.n + e.n) → ℝ) (Fin.natAdd b.n i) :=
      congrFun (hf.2.2.2.1 c u u.2) (Fin.natAdd b.n i)
    simpa only [Fin.append_right] using! h

/-- The map extended by a border, as a linear map. -/
private def extendMap (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hb : IsLinearMap ℝ fun u : U0 => b.Q u) :
    U0 × (Fin b.m → ℝ) →ₗ[ℝ] T × (Fin b.n → ℝ) :=
  LinearMap.prod ((IsLinearMap.mk' _ hD).coprod (Fintype.linearCombination ℝ b.ψ))
    ((IsLinearMap.mk' _ hb).coprod b.M.mulVecLin)

private theorem extendMap_apply (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hb : IsLinearMap ℝ fun u : U0 => b.Q u) (u : U0) (p : Fin b.m → ℝ) :
    extendMap hD hb (u, p) = Border.extend D b.ψ b.Q b.M ((u : U), p) :=
  rfl

/-- **A border that follows `b` gives a framing** when its matrix on the solutions is invertible. -/
theorem AreSolutions.isFraming (h : AreSolutions D U0 b e₀ e t s)
    (hD : IsLinearMap ℝ fun u : U0 => D u) (hm : e₀.m = 0) (hn : e.n = e₀.n + e.m)
    (hg : (b.append e₀).IsFraming D U0 T0 Q0) (hψ : ∀ j, e.ψ j ∈ T0)
    (hQ : ∀ i, (fun u => e.Q u i) ∈ Q0) (hl : IsLinearMap ℝ fun u : U0 => e.Q u)
    (hdet : (comparison e hn t s).det ≠ 0) : (b.append e).IsFraming D U0 T0 Q0 := by
  obtain ⟨hb1, hb2, hb3⟩ := mem_of_append hg
  refine FarFloer.Taubes.isFraming_of_injective hD hg ?_ ?_ ?_ ?_ ?_ ?_
  · show b.n + e.n + (b.m + e₀.m) = b.n + e₀.n + (b.m + e.m)
    omega
  · intro j
    change (Fin.append b.ψ e.ψ : Fin (b.m + e.m) → T) j ∈ T0
    induction j using Fin.addCases <;> simp [hb1, hψ]
  · intro i
    change (fun u => (Fin.append (b.Q u) (e.Q u) : Fin (b.n + e.n) → ℝ) i) ∈ Q0
    induction i using Fin.addCases <;> simp [hb2, hQ]
  · intro u hu v hv
    have h1 : b.Q (u + v) = b.Q u + b.Q v := hb3.map_add ⟨u, hu⟩ ⟨v, hv⟩
    have h2 : e.Q (u + v) = e.Q u + e.Q v := hl.map_add ⟨u, hu⟩ ⟨v, hv⟩
    change (Fin.append (b.Q (u + v)) (e.Q (u + v)) : Fin (b.n + e.n) → ℝ) =
      Fin.append (b.Q u) (e.Q u) + Fin.append (b.Q v) (e.Q v)
    funext i
    induction i using Fin.addCases <;> simp [h1, h2]
  · intro c u hu
    have h1 : b.Q (c • u) = c • b.Q u := hb3.map_smul c ⟨u, hu⟩
    have h2 : e.Q (c • u) = c • e.Q u := hl.map_smul c ⟨u, hu⟩
    change (Fin.append (b.Q (c • u)) (e.Q (c • u)) : Fin (b.n + e.n) → ℝ) =
      c • Fin.append (b.Q u) (e.Q u)
    funext i
    induction i using Fin.addCases <;> simp [h1, h2]
  · rintro ⟨u, r⟩ hu hr
    obtain ⟨p, q, rfl⟩ : ∃ (p : Fin b.m → ℝ) (q : Fin e.m → ℝ), r = Fin.append p q :=
      ⟨_, _, (Fin.append_castAdd_natAdd (m := b.m) (n := e.m) (f := r)).symm⟩
    have h1 := (extend_append D b e u p q).symm.trans hr
    have hR := isLinearMap_right hg
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    change (Fin.append _ _ : Fin (b.n + e.n) → ℝ) = 0 at h3
    have h4 : b.Q u + b.M.mulVec p = 0 := funext fun i => by
      simpa using congrFun h3 (Fin.castAdd e.n i)
    have h5 : e.Q u + e.M.mulVec q = 0 := funext fun i => by
      simpa using congrFun h3 (Fin.natAdd b.n i)
    choose P hP using h.extend_left
    choose P' hP' using h.extend_right
    set E := extendMap hD hb3
    set y := e₀.Q u with hy
    let t' : Fin e₀.n → U0 := fun l => ⟨t l, h.left_mem l⟩
    let s' : Fin e.m → U0 := fun j => ⟨s j, h.right_mem j⟩
    set x : U0 × (Fin b.m → ℝ) := (⟨u, hu⟩, p) - ∑ l, y l • (t' l, P l) + ∑ j, q j • (s' j, P' j)
      with hx
    have hx1 : x.1 = ⟨u, hu⟩ - ∑ l, y l • t' l + ∑ j, q j • s' j := by
      simp [hx, Prod.fst_sum]
    have hEx : E x = 0 := by
      have e1 : E (⟨u, hu⟩, p) = (-∑ j, q j • e.ψ j, 0) :=
        Prod.ext (eq_neg_of_add_eq_zero_left h2) h4
      have e2 : ∀ l, E (t' l, P l) = 0 := hP
      have e3 : ∀ j, E (s' j, P' j) = (e.ψ j, 0) := hP'
      rw [hx, map_add, map_sub, map_sum, map_sum, e1]
      simp only [map_smul, e2, e3, smul_zero, Finset.sum_const_zero, sub_zero]
      refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
    have hRx : e₀.Q (x.1 : U) = 0 := by
      have e1 : ∀ l, IsLinearMap.mk' _ hR (t' l) = Pi.single l 1 := h.left_eq
      have e2 : ∀ j, IsLinearMap.mk' _ hR (s' j) = 0 := h.right_eq
      have e3 : IsLinearMap.mk' _ hR ⟨u, hu⟩ = y := rfl
      show IsLinearMap.mk' _ hR x.1 = 0
      rw [hx1, map_add, map_sub, map_sum, map_sum, e3]
      simp only [map_smul, e1, e2, smul_zero, Finset.sum_const_zero, add_zero]
      rw [← pi_eq_sum_univ' y, sub_self]
    have hx0 : x = 0 := by
      have e1 := (hg.2.2.2.2 0 T0.zero_mem 0).unique
        (y₁ := ((x.1 : U), (Fin.append x.2 0 : Fin (b.m + e₀.m) → ℝ))) (y₂ := 0)
        ⟨x.1.2, ?_⟩ ⟨U0.zero_mem, ?_⟩
      · obtain ⟨e2, e3⟩ := Prod.mk.inj e1
        refine Prod.ext (Subtype.ext e2) (funext fun j => ?_)
        change (Fin.append x.2 0 : Fin (b.m + e₀.m) → ℝ) = 0 at e3
        simpa using congrFun e3 (Fin.castAdd e₀.m j)
      · refine (extend_append D b e₀ _ _ _).trans ?_
        obtain ⟨e2, e3⟩ := Prod.mk.inj hEx
        change D (x.1 : U) + ∑ j, x.2 j • b.ψ j = 0 at e2
        change b.Q (x.1 : U) + b.M.mulVec x.2 = 0 at e3
        refine Prod.ext (by simp [e2]) (funext fun i => ?_)
        rw [e3, hRx]
        change (Fin.append _ _ : Fin (b.n + e₀.n) → ℝ) i = 0
        induction i using Fin.addCases <;> simp
      · have e1 : D 0 = 0 := hD.map_zero
        have e2 : b.Q 0 = 0 := hb3.map_zero
        have e3 : e₀.Q 0 = 0 := hR.map_zero
        have e4 : (0 : Fin (b.m + e₀.m) → ℝ) = Fin.append 0 0 := funext fun j => by
          induction j using Fin.addCases <;> simp
        refine (congrArg (fun r => Border.extend D (b.append e₀).ψ (b.append e₀).Q (b.append e₀).M
          ((0 : U), r)) e4).trans ((extend_append D b e₀ _ _ _).trans ?_)
        refine Prod.ext (by simp [e1]) (funext fun i => ?_)
        change (Fin.append _ _ : Fin (b.n + e₀.n) → ℝ) i = 0
        induction i using Fin.addCases <;> simp [e2, e3]
    have hu0 : (⟨u, hu⟩ : U0) = ∑ l, y l • t' l - ∑ j, q j • s' j := by
      have e1 := hx1.symm.trans (congrArg Prod.fst hx0)
      rw [Prod.fst_zero, sub_add, sub_eq_zero] at e1
      exact e1
    have hyq : (Fin.append y q : Fin (e₀.n + e.m) → ℝ) = 0 := by
      have e1 : (comparison e hn t s).mulVec
          (fun k => (Fin.append y q : Fin (e₀.n + e.m) → ℝ) (Fin.cast hn k)) = 0 := by
        rw [← h5]
        have e2 : e.Q u = ∑ l, y l • e.Q (t l) - ∑ j, q j • e.Q (s j) := by
          have e3 := congrArg (IsLinearMap.mk' _ hl) hu0
          rw [map_sub, map_sum, map_sum] at e3
          simp only [map_smul] at e3
          exact e3
        funext i
        rw [e2]
        simp only [Matrix.mulVec, dotProduct, comparison, Matrix.of_apply]
        rw [← Equiv.sum_comp (finCongr hn.symm)]
        simp only [Fin.sum_univ_add, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
          Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, mul_sub,
          Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.mulVec, dotProduct, mul_comm]
        ring
      have e2 := Matrix.eq_zero_of_mulVec_eq_zero hdet e1
      funext k
      simpa using congrFun e2 (Fin.cast hn.symm k)
    have hy0 : y = 0 := funext fun l => by simpa using congrFun hyq (Fin.castAdd e.m l)
    have hq0 : q = 0 := funext fun j => by simpa using congrFun hyq (Fin.natAdd e₀.n j)
    have e1 : ((⟨u, hu⟩ : U0), p) = 0 := by
      rw [← hx0, hx, hy0, hq0]
      simp
    obtain ⟨e2, rfl⟩ := Prod.mk.inj e1
    obtain rfl : u = 0 := congrArg Subtype.val e2
    rw [hq0]
    refine Prod.ext rfl (funext fun j => ?_)
    change (Fin.append (0 : Fin b.m → ℝ) (0 : Fin e.m → ℝ) : Fin (b.m + e.m) → ℝ) j = 0
    induction j using Fin.addCases <;> simp

/-- The order of the unknowns and equations in which a comparison is a block matrix. -/
private def blocks (m n m' n' : ℕ) :
    Fin m ⊕ (Fin n ⊕ (Fin m' ⊕ Fin n')) ≃ Fin (m + m') ⊕ Fin (n + n') where
  toFun := Sum.elim (fun j => .inl (j.castAdd m')) (Sum.elim (fun i => .inr (i.castAdd n'))
    (Sum.elim (fun j => .inl (j.natAdd m)) fun i => .inr (i.natAdd n)))
  invFun := Sum.elim (Fin.addCases .inl fun j => .inr (.inr (.inl j)))
    (Fin.addCases (fun i => .inr (.inl i)) fun i => .inr (.inr (.inr i)))
  left_inv := by rintro (j | i | j | i) <;> simp
  right_inv := by
    rintro (j | i)
    · induction j using Fin.addCases <;> simp
    · induction i using Fin.addCases <;> simp

/-- Equations without unknowns, with `r` further unknowns and equations. -/
private def padded (T : Type*) [AddCommGroup T] {n₀ : ℕ} (R : U → Fin n₀ → ℝ) (r : ℕ) :
    Border U T :=
  ⟨r, n₀ + r, 0, fun u => Fin.append (R u) 0,
    Matrix.of fun i j => Fin.addCases (fun _ => 0) (fun i => if i = j then 1 else 0) i⟩

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
private theorem padded_mulVec {n₀ : ℕ} (R : U → Fin n₀ → ℝ) (r : ℕ) (z : Fin r → ℝ) :
    (padded T R r).M.mulVec z = (Fin.append 0 z : Fin (n₀ + r) → ℝ) := by
  funext i
  change ((Matrix.of fun (i : Fin (n₀ + r)) (j : Fin r) => Fin.addCases (motive := fun _ => ℝ)
    (fun _ => 0) (fun i => if i = j then 1 else 0) i).mulVec z) i = _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Matrix.mulVec, dotProduct]

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
private theorem append_pad {m n n₀ r : ℕ} (ψ : Fin m → T) (Q : U → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (φ : Fin 0 → T) (R : U → Fin n₀ → ℝ)
    (N : Matrix (Fin n₀) (Fin 0) ℝ) :
    let g : Border U T := Border.append ⟨m, n, ψ, Q, M⟩ ⟨0, n₀, φ, R, N⟩
    let G : Border U T := Border.append ⟨m, n, ψ, Q, M⟩ (padded T R r)
    g.padψ (m + r) = G.ψ ∧ g.padQ (n + (n₀ + r)) = G.Q ∧ g.padM (m + r) (n + (n₀ + r)) = G.M := by
  intro g G
  refine ⟨funext fun j => ?_, funext fun u => funext fun i => ?_, Matrix.ext fun i j => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact (dif_pos (show (j : ℕ) < m + 0 from j.isLt)).trans
        ((Fin.append_left ψ φ j).trans (Fin.append_left ψ 0 j).symm)
    · exact (dif_neg (show ¬ (m + (j : ℕ) < m + 0) by omega)).trans (Fin.append_right ψ 0 j).symm
  · refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) fun i => ?_) i
    · refine (dif_pos (show (i : ℕ) < n + n₀ by omega)).trans ?_
      show Fin.append (Q u) (R u) (Fin.castAdd n₀ i) =
        Fin.append (Q u) (Fin.append (R u) (0 : Fin r → ℝ)) (Fin.castAdd (n₀ + r) i)
      rw [Fin.append_left, Fin.append_left]
    · refine (dif_pos (show n + (i : ℕ) < n + n₀ by omega)).trans ?_
      show Fin.append (Q u) (R u) (Fin.natAdd n i) =
        Fin.append (Q u) (Fin.append (R u) (0 : Fin r → ℝ)) (Fin.natAdd n (Fin.castAdd r i))
      rw [Fin.append_right, Fin.append_right, Fin.append_left]
    · refine (dif_neg (show ¬ (n + (n₀ + (i : ℕ)) < n + n₀) by omega)).trans ?_
      show 0 = Fin.append (Q u) (Fin.append (R u) (0 : Fin r → ℝ)) (Fin.natAdd n (Fin.natAdd n₀ i))
      rw [Fin.append_right, Fin.append_right, Pi.zero_apply]
  · obtain ⟨a1, a2, a3, a4⟩ := append_M (U := U) ⟨m, n, ψ, Q, M⟩ ⟨0, n₀, φ, R, N⟩
    obtain ⟨c1, c2, c3, c4⟩ := append_M (U := U) ⟨m, n, ψ, Q, M⟩ (padded T R r)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact (dif_pos (show (i : ℕ) < n + n₀ by omega)).trans
        ((dif_pos (show (j : ℕ) < m + 0 from j.isLt)).trans ((a1 i j).trans (c1 i j).symm))
    · exact (dif_pos (show (i : ℕ) < n + n₀ by omega)).trans
        ((dif_neg (show ¬ (m + (j : ℕ) < m + 0) by omega)).trans (c2 i j).symm)
    · refine Eq.trans ?_ (c3 i j).symm
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact (dif_pos (show n + (i : ℕ) < n + n₀ by omega)).trans
          ((dif_pos (show (j : ℕ) < m + 0 from j.isLt)).trans (a3 i j))
      · exact (dif_neg (show ¬ (n + (n₀ + (i : ℕ)) < n + n₀) by omega)).trans
          (if_neg fun h => absurd h.1 (show ¬ (m + 0 ≤ (j : ℕ)) by omega))
    · refine Eq.trans ?_ (c4 i j).symm
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact (dif_pos (show n + (i : ℕ) < n + n₀ by omega)).trans
          ((dif_neg (show ¬ (m + (j : ℕ) < m + 0) by omega)).trans (by simp [padded, Border.M]))
      · refine (dif_neg (show ¬ (n + (n₀ + (i : ℕ)) < n + n₀) by omega)).trans ?_
        simp only [padded, Border.M, Matrix.of_apply, Fin.addCases_right, Fin.ext_iff]
        refine if_congr ?_ rfl rfl
        show m + 0 ≤ m + (j : ℕ) ∧ n + (n₀ + (i : ℕ)) - (n + n₀) = m + (j : ℕ) - (m + 0) ↔ _
        omega

private theorem single_castAdd {m n : ℕ} (i : Fin m) :
    (Pi.single (Fin.castAdd n i) 1 : Fin (m + n) → ℝ) = Fin.append (Pi.single i 1) 0 := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp [Pi.single_apply, Fin.ext_iff]
  · simp [Pi.single_apply, Fin.ext_iff]
    omega

private theorem single_natAdd {m n : ℕ} (i : Fin n) :
    (Pi.single (Fin.natAdd m i) 1 : Fin (m + n) → ℝ) = Fin.append 0 (Pi.single i 1) := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp [Pi.single_apply, Fin.ext_iff]
    omega
  · simp [Pi.single_apply, Fin.ext_iff]

private theorem append_zero {m n : ℕ} : (Fin.append 0 0 : Fin (m + n) → ℝ) = 0 := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp

/-- **The relative sign of two borders that follow `b`** is the sign of the determinant. -/
theorem AreSolutions.relSign_eq (h : AreSolutions D U0 b e₀ e t s)
    (hD : IsLinearMap ℝ fun u : U0 => D u) (hm : e₀.m = 0) (hn : e.n = e₀.n + e.m)
    (hg : (b.append e₀).IsFraming D U0 T0 Q0) (hf : (b.append e).IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (b.append e) (b.append e₀) =
      (SignType.sign (comparison e hn t s).det : ℤ) := by
  have hO := isLinearMap_right hf
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m₀, n₀, φ, R, N⟩ := e₀
  obtain ⟨r, n', χ, O, K⟩ := e
  change m₀ = 0 at hm
  change n' = n₀ + r at hn
  subst hm hn
  set f : Border U T := Border.append ⟨m, n, ψ, Q, M⟩ ⟨r, n₀ + r, χ, O, K⟩
  set g : Border U T := Border.append ⟨m, n, ψ, Q, M⟩ ⟨0, n₀, φ, R, N⟩
  rw [SingularInstanton.relSign_eq hD hf hg (μ := m + r) (ν := n + (n₀ + r)) (a := 0) (b := r)
    rfl rfl rfl (Nat.add_assoc n n₀ r).symm]
  refine congrArg (fun a : ℝ => (SignType.sign a : ℤ)) ?_
  let G : Border U T := Border.append ⟨m, n, ψ, Q, M⟩ (padded T R r)
  obtain ⟨q1, q2, q3⟩ := append_pad (T := T) (r := r) ψ Q M φ R N
  have p1 : f.padψ (m + r) = f.ψ := funext fun j => dif_pos j.isLt
  have p2 : f.padQ (n + (n₀ + r)) = f.Q := funext fun u => funext fun i => dif_pos i.isLt
  have p3 : f.padM (m + r) (n + (n₀ + r)) = f.M :=
    Matrix.ext fun i j => (dif_pos i.isLt).trans (dif_pos j.isLt)
  have hG : Border.IsUniquelySolvable D U0 T0 G.ψ G.Q G.M := by
    rw [← q1, ← q2, ← q3]
    exact hg.isUniquelySolvable_pad r rfl (Nat.add_assoc n n₀ r).symm
  rw [p1, p2, p3, q1, q2, q3]
  choose P hP using h.extend_left
  choose P' hP' using h.extend_right
  have hx (i : Fin n) : ∃ u ∈ U0, ∃ p : Fin m → ℝ,
      Border.extend D ψ Q M (u, p) = (0, Pi.single i 1) ∧ R u = 0 := by
    obtain ⟨⟨u, q⟩, hu, hq⟩ := (hg.2.2.2.2 0 T0.zero_mem
      (Fin.append (Pi.single i 1) 0 : Fin (n + n₀) → ℝ)).exists
    obtain ⟨p, z, rfl⟩ : ∃ (p : Fin m → ℝ) (z : Fin 0 → ℝ), q = Fin.append p z :=
      ⟨_, _, (Fin.append_castAdd_natAdd (m := m) (n := 0) (f := q)).symm⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj
      ((extend_append D ⟨m, n, ψ, Q, M⟩ ⟨0, n₀, φ, R, N⟩ u p z).symm.trans hq)
    have h3 : D u + ∑ j, p j • ψ j = 0 :=
      (add_eq_left.2 (Finset.sum_empty (f := fun j => z j • φ j))).symm.trans h1
    refine ⟨u, hu, p, Prod.ext h3 (funext fun k => ?_), funext fun k => ?_⟩
    · have h4 := congrFun h2 (Fin.castAdd n₀ k)
      simp only [Fin.append_left] at h4
      exact h4
    · have h4 := congrFun h2 (Fin.natAdd n k)
      simp only [Fin.append_right, Pi.add_apply, Pi.zero_apply] at h4
      exact (add_eq_left.2 (Finset.sum_empty (f := fun j => N k j * z j))).symm.trans h4
  choose x hxU X hX hxR using hx
  let fψ : Fin (m + r) → T := f.ψ
  let Gψ : Fin (m + r) → T := G.ψ
  let fQ : U → Fin (n + (n₀ + r)) → ℝ := f.Q
  let fM : Matrix (Fin (n + (n₀ + r))) (Fin (m + r)) ℝ := f.M
  let GQ : U → Fin (n + (n₀ + r)) → ℝ := G.Q
  let GM : Matrix (Fin (n + (n₀ + r))) (Fin (m + r)) ℝ := G.M
  have hsol (w : T) (hw : w ∈ T0) (u : U) (hu : u ∈ U0) (p : Fin m → ℝ) (z : Fin r → ℝ)
      (y : Fin n → ℝ) (hy : Border.extend D ψ Q M (u, p) = (w, y)) :
      Border.solve D (U0 : Set U) Gψ GQ GM (w, Fin.append y (Fin.append (R u) z)) =
        (u, Fin.append p z) := by
    refine Border.solve_eq (hG.existsUnique w hw _) ⟨hu, ?_⟩
    refine (extend_append D ⟨m, n, ψ, Q, M⟩ (padded T R r) u p z).trans ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj hy
    refine Prod.ext ?_ (congrArg₂ Fin.append h2 ?_)
    · refine (add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)).trans h1
      exact smul_zero (z j)
    · rw [padded_mulVec]
      funext i
      change (Fin.append (R u) 0 : Fin (n₀ + r) → ℝ) i + (Fin.append 0 z : Fin (n₀ + r) → ℝ) i = _
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hval (u : U) (p : Fin m → ℝ) (z : Fin r → ℝ) :
      fQ u - GQ u + (fM - GM).mulVec (Fin.append p z) =
        Fin.append 0 (O u + K.mulVec z - Fin.append (R u) z) := by
    have e1 : fQ u + fM.mulVec (Fin.append p z) =
        Fin.append (Q u + M.mulVec p) (O u + K.mulVec z) :=
      congrArg Prod.snd (extend_append D ⟨m, n, ψ, Q, M⟩ ⟨r, n₀ + r, χ, O, K⟩ u p z)
    have e2 : GQ u + GM.mulVec (Fin.append p z) = Fin.append (Q u + M.mulVec p)
        (Fin.append (R u) 0 + Fin.append 0 z) := by
      rw [← padded_mulVec (T := T) R r z]
      exact congrArg Prod.snd (extend_append D ⟨m, n, ψ, Q, M⟩ (padded T R r) u p z)
    rw [Matrix.sub_mulVec, sub_add_sub_comm, e1, e2]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [← Matrix.det_submatrix_equiv_self (blocks m n r (n₀ + r))]
  let A : Matrix (Fin m) (Fin n ⊕ (Fin r ⊕ Fin (n₀ + r))) ℝ := Matrix.of fun l k =>
    Sum.elim (fun i => X i l) (Sum.elim (fun j => P' j l) (Fin.addCases (fun i => P i l) 0)) k
  let B : Matrix (Fin r ⊕ Fin (n₀ + r)) (Fin n) ℝ := Matrix.of fun l k =>
    Sum.elim (fun _ => 0) (fun i => O (x k) i) l
  let Z : Matrix (Fin r) (Fin (n₀ + r)) ℝ := Matrix.of fun l k =>
    Fin.addCases (fun _ => 0) (fun j => if l = j then 1 else 0) k
  let W : Matrix (Fin (n₀ + r)) (Fin r) ℝ := Matrix.of fun i j => O (s j) i
  let V : Matrix (Fin (n₀ + r)) (Fin (n₀ + r)) ℝ := Matrix.of fun i k =>
    Fin.addCases (fun l => O (t l) i) (fun j => K i j) k
  have hblock : (Border.compMatrix D (U0 : Set U) fψ Gψ fQ GQ fM GM).submatrix
      (blocks m n r (n₀ + r)) (blocks m n r (n₀ + r)) =
        Matrix.fromBlocks 1 A 0 (Matrix.fromBlocks 1 0 B (Matrix.fromBlocks 1 Z W V)) := by
    have hD0 : D 0 = 0 := hD.map_zero
    have hQ0 : Q 0 = 0 := (mem_of_append hf).2.2.map_zero
    have hR0 : R 0 = 0 := (isLinearMap_right hg).map_zero
    have hO0 : O 0 = 0 := hO.map_zero
    have c1 (j : Fin m) : Border.solve D (U0 : Set U) Gψ GQ GM
        (fψ (Fin.castAdd r j) - Gψ (Fin.castAdd r j), 0) =
          (0, (Fin.append 0 0 : Fin (m + r) → ℝ)) := by
      have e1 : fψ (Fin.castAdd r j) - Gψ (Fin.castAdd r j) = 0 := sub_eq_zero.2
        ((Fin.append_left ψ χ j).trans (Fin.append_left ψ 0 j).symm)
      have e2 := hsol 0 T0.zero_mem 0 U0.zero_mem 0 0 0 (by simp [Border.extend, hD0, hQ0])
      rwa [hR0, append_zero, append_zero, ← e1] at e2
    have c2 (i : Fin n) : Border.solve D (U0 : Set U) Gψ GQ GM
        (0, Pi.single (Fin.castAdd (n₀ + r) i) 1) =
          (x i, (Fin.append (X i) 0 : Fin (m + r) → ℝ)) := by
      have e3 := hsol 0 T0.zero_mem (x i) (hxU i) (X i) 0 _ (hX i)
      rwa [hxR, append_zero, ← single_castAdd] at e3
    have c3 (j : Fin r) : Border.solve D (U0 : Set U) Gψ GQ GM
        (fψ (Fin.natAdd m j) - Gψ (Fin.natAdd m j), 0) =
          (s j, (Fin.append (P' j) 0 : Fin (m + r) → ℝ)) := by
      have e1 : fψ (Fin.natAdd m j) - Gψ (Fin.natAdd m j) = χ j := by
        have e2 : fψ (Fin.natAdd m j) = χ j := Fin.append_right ψ χ j
        have e3 : Gψ (Fin.natAdd m j) = 0 := Fin.append_right ψ 0 j
        rw [e2, e3, sub_zero]
      have e2 : R (s j) = 0 := h.right_eq j
      have e4 : χ j ∈ T0 := Fin.append_right ψ χ j ▸ hf.1 (Fin.natAdd m j)
      have e3 := hsol (χ j) e4 (s j) (h.right_mem j) (P' j) 0 0 (hP' j)
      rwa [e2, append_zero, append_zero, ← e1] at e3
    have c4 (l : Fin n₀) : Border.solve D (U0 : Set U) Gψ GQ GM
        (0, Pi.single (Fin.natAdd n (Fin.castAdd r l)) 1) =
          (t l, (Fin.append (P l) 0 : Fin (m + r) → ℝ)) := by
      have e2 : R (t l) = Pi.single l 1 := h.left_eq l
      have e3 := hsol 0 T0.zero_mem (t l) (h.left_mem l) (P l) 0 0 (hP l)
      rwa [e2, ← single_castAdd, ← single_natAdd] at e3
    have c5 (j : Fin r) : Border.solve D (U0 : Set U) Gψ GQ GM
        (0, Pi.single (Fin.natAdd n (Fin.natAdd n₀ j)) 1) =
          (0, (Fin.append 0 (Pi.single j 1) : Fin (m + r) → ℝ)) := by
      have e2 := hsol 0 T0.zero_mem 0 U0.zero_mem 0 (Pi.single j 1) 0
        (by simp [Border.extend, hD0, hQ0])
      rwa [hR0, ← single_natAdd, ← single_natAdd] at e2
    have hentry (l k : Fin (m + r) ⊕ Fin (n + (n₀ + r))) (u : U) (p : Fin m → ℝ) (z : Fin r → ℝ)
        (hk : Border.solve D (U0 : Set U) Gψ GQ GM (Sum.elim (fun j => (fψ j - Gψ j, 0))
          (fun i => (0, Pi.single i 1)) k) = (u, Fin.append p z)) :
        Border.compMatrix D (U0 : Set U) fψ Gψ fQ GQ fM GM l k = (1 : Matrix _ _ ℝ) l k +
          Sum.elim (Fin.append p z)
            (Fin.append 0 (O u + K.mulVec z - Fin.append (R u) z)) l := by
      rw [← hval]
      simp only [Border.compMatrix, Matrix.of_apply]
      rw [hk]
    have n1 {a c : ℕ} (i : Fin a) (j : Fin c) : Fin.natAdd c i ≠ Fin.castAdd a j := fun h => by
      have h1 := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
    have n2 {a c : ℕ} (i : Fin a) (j : Fin c) : Fin.castAdd a j ≠ Fin.natAdd c i := (n1 i j).symm
    ext l k
    rcases k with j | i | j | k
    · refine (hentry _ (.inl (j.castAdd r)) _ _ _ (c1 j)).trans ?_
      rcases l with j' | i' | j' | i' <;>
        simp [blocks, Matrix.one_apply, hO0, hR0, n1, append_zero]
    · refine (hentry _ (.inr (i.castAdd (n₀ + r))) _ _ _ (c2 i)).trans ?_
      rcases l with j' | i' | j' | i' <;>
        simp [blocks, Matrix.one_apply, A, B, hxR, n1, append_zero]
    · have hR : R (s j) = 0 := h.right_eq j
      refine (hentry _ (.inl (j.natAdd m)) _ _ _ (c3 j)).trans ?_
      rcases l with j' | i' | j' | i' <;>
        simp [blocks, Matrix.one_apply, A, W, hR, n2, append_zero]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · have hR : R (t k) = Pi.single k 1 := h.left_eq k
        refine (hentry _ (.inr ((k.castAdd r).natAdd n)) _ _ _ (c4 k)).trans ?_
        rcases l with j' | i' | j' | i' <;>
          simp [blocks, Matrix.one_apply, A, Z, V, hR, n2, ← single_castAdd, Pi.single_apply]
      · refine (hentry _ (.inr ((k.natAdd n₀).natAdd n)) _ _ _ (c5 k)).trans ?_
        rcases l with j' | i' | j' | i' <;>
          simp [blocks, Matrix.one_apply, A, Z, V, hO0, hR0, n2, ← single_natAdd, Pi.single_apply]
  refine (congrArg Matrix.det hblock).trans ?_
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, Matrix.det_fromBlocks_one₁₁]
  refine congrArg Matrix.det (Matrix.ext fun i k => ?_)
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
    simp [comparison, V, W, Z, Matrix.mul_apply] <;> rfl

open SkeinCount in
/-- A border without unknowns and equations at the end changes nothing. -/
theorem isFraming_append_of_eq_zero (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hb : b.IsFraming D U0 T0 Q0) (hm : e.m = 0) (hn : e.n = 0) :
    (b.append e).IsFraming D U0 T0 Q0 ∧ relSign D (U0 : Set U) T0 Q0 (b.append e) b = 1 := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', φ, R, N⟩ := e
  obtain rfl : m' = 0 := hm
  obtain rfl : n' = 0 := hn
  set b : Border U T := ⟨m, n, ψ, Q, M⟩
  set e : Border U T := ⟨0, 0, φ, R, N⟩
  have h1 (j : Fin (m + 0)) : (b.append e).ψ j = b.ψ j := Fin.append_left ψ φ j
  have h2 (u : U) (i : Fin (n + 0)) : (b.append e).Q u i = b.Q u i := Fin.append_left _ _ i
  have h3 (i : Fin (n + 0)) (j : Fin (m + 0)) : (b.append e).M i j = b.M i j :=
    (append_M b e).1 i j
  refine ⟨isFraming_reindex (f := b.append e) (g := b) (Equiv.refl (Fin m)) (Equiv.refl (Fin n))
    h1 h2 h3 hb, ?_⟩
  rw [relSign_reindex (f := b.append e) (g := b) hD rfl rfl 1 1 h1 h2 h3 hb]
  simp

open SkeinCount in
private theorem isFraming_noBorder_append (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hf : e.IsFraming D U0 T0 Q0) : (Border.append noBorder e).IsFraming D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0 (Border.append noBorder e) e = 1 := by
  obtain ⟨m, n, ψ, Q, M⟩ := e
  set e : Border U T := ⟨m, n, ψ, Q, M⟩
  set L : Border U T := Border.append noBorder e
  have hm : L.m = e.m := Nat.zero_add m
  have hn : L.n = e.n := Nat.zero_add n
  have h1 (j) : L.ψ j = e.ψ (Fin.cast hm j) := by
    change (Fin.append Fin.elim0 ψ : Fin (0 + m) → T) j = ψ (Fin.cast hm j)
    rw [Fin.elim0_append]
    rfl
  have h2 (u i) : L.Q u i = e.Q u (Fin.cast hn i) := by
    change (Fin.append Fin.elim0 (Q u) : Fin (0 + n) → ℝ) i = Q u (Fin.cast hn i)
    rw [Fin.elim0_append]
    rfl
  have h3 (i j) : L.M i j = e.M (Fin.cast hn i) (Fin.cast hm j) := by
    rw [← (append_M noBorder e).2.2.2]
    exact congrArg₂ L.M (Fin.ext (Nat.zero_add _).symm) (Fin.ext (Nat.zero_add _).symm)
  refine ⟨isFraming_reindex (finCongr hm) (finCongr hn) h1 h2 h3 hf, ?_⟩
  rw [relSign_reindex hD hm hn 1 1 h1 h2 h3 hf]
  simp

open SkeinCount in
/-- The relative sign of two framings, the second without unknowns, is the sign of the
determinant. -/
theorem relSign_eq_sign_det_comparison (h : AreSolutions D U0 noBorder e₀ e t s)
    (hD : IsLinearMap ℝ fun u : U0 => D u) (hm : e₀.m = 0) (hn : e.n = e₀.n + e.m)
    (hg : e₀.IsFraming D U0 T0 Q0) (hf : e.IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 e e₀ = (SignType.sign (comparison e hn t s).det : ℤ) := by
  obtain ⟨hf', ef⟩ := isFraming_noBorder_append hD hf
  obtain ⟨hg', eg⟩ := isFraming_noBorder_append hD hg
  rw [← h.relSign_eq hD hm hn hg' hf', ← relSign_trans hD hf' hf hg', ef, one_mul,
    ← relSign_trans hD hf hg' hg, eg, mul_one]

private theorem existsUnique_of_m_eq_zero (he : e.IsFraming D U0 T0 Q0) (hm : e.m = 0) {w : T}
    (hw : w ∈ T0) (y : Fin e.n → ℝ) : ∃! u, u ∈ U0 ∧ D u = w ∧ e.Q u = y := by
  obtain ⟨m, n, ψ, Q, M⟩ := e
  change m = 0 at hm
  subst hm
  have key (u : U) (p : Fin 0 → ℝ) : Border.extend D ψ Q M (u, p) = (w, y) ↔ D u = w ∧ Q u = y := by
    simp [Border.extend, Prod.ext_iff, Matrix.mulVec_eq_sum]
  obtain ⟨⟨u, p⟩, ⟨hu, h⟩, huniq⟩ := he.2.2.2.2 w hw y
  exact ⟨u, ⟨hu, (key u p).1 h⟩, fun v hv =>
    congrArg Prod.fst (huniq (v, p) ⟨hv.1, (key v p).2 hv.2⟩)⟩

private theorem exists_pos_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    ∃ δ > 0, ∀ B : Matrix (Fin n) (Fin n) ℝ, (∀ i k, |B i k - A i k| < δ) →
      B.det ≠ 0 ∧ SignType.sign B.det = SignType.sign A.det := by
  have hc : Continuous fun B : Fin n → Fin n → ℝ => (Matrix.of B).det * A.det :=
    (Continuous.matrix_det continuous_id).mul_const _
  obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 (isOpen_Ioi.preimage hc) A
    (show 0 < A.det * A.det from mul_self_pos.2 hA)
  refine ⟨δ, hδ, fun B h => ?_⟩
  have h1 : 0 < B.det * A.det :=
    hB ((dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun k => h i k)
  refine ⟨left_ne_zero_of_mul h1.ne', ?_⟩
  rcases lt_or_gt_of_ne hA with h2 | h2
  · rw [sign_neg h2, sign_neg (neg_of_mul_pos_left h1 h2.le)]
  · rw [sign_pos h2, sign_pos (pos_of_mul_pos_left h1 h2.le)]

variable {U₁ T₁ : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁]

/-- **Comparison after a common border.**  Let `f` and `g` frame `D₁`, with no unknown in `g`, and
let `c` followed by `g` frame `D`.  If the equations of `f` have nearly the same values on the
solutions over `D` as on those over `D₁`, then `c` followed by `f` frames `D`, and the relative
signs agree. -/
theorem exists_pos_relSign_append {D₁ : U₁ → T₁} {V0 : Submodule ℝ U₁} {S0 : Submodule ℝ T₁}
    {P0 : Set (U₁ → ℝ)} (hD₁ : IsLinearMap ℝ fun u : V0 => D₁ u) {f g : Border U₁ T₁}
    (hf : f.IsFraming D₁ V0 S0 P0) (hg : g.IsFraming D₁ V0 S0 P0) (hg0 : g.m = 0) :
    ∃ δ > 0, ∀ {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
      {c : Border U T} {E : T₁ → T} {E' : U → U₁}, (IsLinearMap ℝ fun u : U0 => D u) →
      (∀ j, E (f.ψ j) ∈ T0) → (∀ i, (fun u => f.Q (E' u) i) ∈ Q0) →
      (IsLinearMap ℝ fun u : U0 => f.Q (E' u)) →
      (c.append (carryBorder E E' g)).IsFraming D U0 T0 Q0 →
      (∀ j, ∃ u ∈ U0, ∃ q, D u + ∑ k, q k • c.ψ k = E (f.ψ j) ∧ c.Q u + c.M.mulVec q = 0 ∧
        g.Q (E' u) = 0 ∧ ∃ ζ ∈ V0, D₁ ζ = f.ψ j ∧ g.Q ζ = 0 ∧
          ∀ i, |f.Q (E' u) i - f.Q ζ i| < δ) →
      (∀ l, ∃ u ∈ U0, ∃ q, D u + ∑ k, q k • c.ψ k = 0 ∧ c.Q u + c.M.mulVec q = 0 ∧
        g.Q (E' u) = Pi.single l 1 ∧ ∃ ζ ∈ V0, D₁ ζ = 0 ∧ g.Q ζ = Pi.single l 1 ∧
          ∀ i, |f.Q (E' u) i - f.Q ζ i| < δ) →
      (c.append (carryBorder E E' f)).IsFraming D U0 T0 Q0 ∧
        relSign D (U0 : Set U) T0 Q0 (c.append (carryBorder E E' f))
          (c.append (carryBorder E E' g)) = relSign D₁ (V0 : Set U₁) S0 P0 f g := by
  have hn : f.n = g.n + f.m := by simpa [hg0] using hf.index_eq hD₁ hg
  choose s₀ hs₀ hsu using fun j => existsUnique_of_m_eq_zero hg hg0 (hf.1 j) 0
  choose t₀ ht₀ htu using fun l => existsUnique_of_m_eq_zero hg hg0 S0.zero_mem (Pi.single l 1)
  have h₀ : AreSolutions D₁ V0 SkeinCount.noBorder g f t₀ s₀ :=
    ⟨fun l => (ht₀ l).1, fun j => (hs₀ j).1, fun l => ⟨0, Prod.ext
      (by simp [Border.extend, (ht₀ l).2.1]) (funext fun i : Fin 0 => i.elim0)⟩, fun j => ⟨0,
        Prod.ext (by simp [Border.extend, (hs₀ j).2.1]) (funext fun i : Fin 0 => i.elim0)⟩,
      fun l => (ht₀ l).2.2, fun j => (hs₀ j).2.2⟩
  have hsign := relSign_eq_sign_det_comparison h₀ hD₁ hg0 hn hg hf
  have hdet : (comparison f hn t₀ s₀).det ≠ 0 := fun h => by
    rw [h, sign_zero] at hsign
    exact (isUnit_relSign hD₁ hf hg).ne_zero hsign
  obtain ⟨δ, hδ, hB⟩ := exists_pos_det hdet
  refine ⟨δ, hδ, fun {D U0 T0 Q0 c E E'} hD hE hQ hl hc hs ht => ?_⟩
  choose s hsU p hp1 hp2 hs1 ζ hζ hζ1 hζ2 hζ3 using hs
  choose t htU q hq1 hq2 ht1 η hη hη1 hη2 hη3 using ht
  have h : AreSolutions D U0 c (carryBorder E E' g) (carryBorder E E' f) t s :=
    ⟨htU, hsU, fun l => ⟨q l, Prod.ext (hq1 l) (hq2 l)⟩, fun j => ⟨p j, Prod.ext (hp1 j) (hp2 j)⟩,
      ht1, hs1⟩
  obtain ⟨h1, h2⟩ := hB (comparison (carryBorder E E' f) hn t s) fun i k => by
    obtain ⟨k, rfl⟩ := (finCongr hn.symm).surjective k
    refine Fin.addCases (fun l => ?_) (fun j => ?_) k
    · have h2 := hη3 l i
      rw [htu l (η l) ⟨hη l, hη1 l, hη2 l⟩] at h2
      rw [finCongr_apply, comparison_left]
      exact (congrArg (fun x => |x - f.Q (t₀ l) i|)
        (comparison_left (carryBorder E E' f) hn t s i l)).trans_lt h2
    · have h2 := hζ3 j i
      rw [hsu j (ζ j) ⟨hζ j, hζ1 j, hζ2 j⟩, abs_sub_comm, ← sub_sub_sub_cancel_left] at h2
      rw [finCongr_apply, comparison_right]
      exact (congrArg (fun x => |x - (f.M i j - f.Q (s₀ j) i)|)
        (comparison_right (carryBorder E E' f) hn t s i j)).trans_lt h2
  have hF := h.isFraming hD hg0 hn hc hE hQ hl h1
  exact ⟨hF, (h.relSign_eq hD hg0 hn hc hF).trans
    ((congrArg (fun a : SignType => (a : ℤ)) h2).trans hsign.symm)⟩

end HeegaardFloer.SphereSplicing
