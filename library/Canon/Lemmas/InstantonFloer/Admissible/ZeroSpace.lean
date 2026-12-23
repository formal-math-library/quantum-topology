/-
Framings of a map between zero spaces: their signs are those of their determinants.
-/
import Mathlib.Tactic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Framings of the zero space

Over a map between zero spaces a framing is an invertible matrix, and it gives the orientation of
the empty border when its determinant is positive.

## Main results

* `SingularInstanton.isFraming_iff_of_subsingleton`: the framings.
* `SingularInstanton.relSign_eq_sign_det`: their signs.
* `SingularInstanton.relSign_append_of_subsingleton`: the signs of joined framings.
-/

open FloerAnalysis.Orientation

noncomputable section

namespace SingularInstanton

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] [Subsingleton U]
  [Subsingleton T] {D : U → T} {Q0 : Set (U → ℝ)} {b c e : Border U T}

/-- The framings of a map between zero spaces are the invertible matrices. -/
theorem isFraming_iff_of_subsingleton {n : ℕ} {ψ : Fin n → T} {Q : U → Fin n → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    Border.IsFraming (⟨n, n, ψ, Q, M⟩ : Border U T) D ((⊤ : Submodule ℝ U) : Set U)
      ((⊤ : Submodule ℝ T) : Set T) Q0 ↔
        (∀ i, (fun u => Q u i) ∈ Q0) ∧ (∀ u, Q u = 0) ∧ IsUnit M := by
  have key (h0 : ∀ u, Q u = 0) (x : U × (Fin n → ℝ)) :
      Border.extend D ψ Q M x = (0, M.mulVec x.2) :=
    Prod.ext (Subsingleton.elim _ _) (by simp [Border.extend, h0])
  constructor
  · rintro ⟨-, hQ, -, hs, hu⟩
    have h0 : ∀ u, Q u = 0 := fun u => by
      have h1 : Q ((0 : ℝ) • u) = (0 : ℝ) • Q u := hs 0 u trivial
      rwa [zero_smul, Subsingleton.elim (0 : U) u, zero_smul] at h1
    refine ⟨hQ, h0, Matrix.mulVec_injective_iff_isUnit.1 fun p q hpq => ?_⟩
    exact congrArg Prod.snd ((hu 0 trivial (M.mulVec p)).unique (y₁ := ((0 : U), p))
      (y₂ := ((0 : U), q)) ⟨trivial, key h0 _⟩ ⟨trivial, (key h0 _).trans (by rw [hpq])⟩)
  · rintro ⟨hQ, h0, hM⟩
    refine ⟨fun _ => trivial, hQ, fun u _ v _ => ?_, fun c u _ => ?_, fun f _ y => ?_⟩
    · change Q _ = Q _ + Q _
      simp [h0]
    · change Q _ = _ • Q _
      simp [h0]
    · obtain ⟨p, hp⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM y
      refine ⟨(0, p), ⟨trivial, (key h0 _).trans (Prod.ext (Subsingleton.elim _ _) hp)⟩,
        fun x hx => Prod.ext (Subsingleton.elim _ _) (Matrix.mulVec_injective_iff_isUnit.2 hM ?_)⟩
      exact (congrArg Prod.snd ((key h0 x).symm.trans hx.2)).trans hp.symm

omit [Subsingleton U] in
/-- A map to a zero space is linear. -/
private theorem isLinearMap_zero (D : U → T) (U0 : Submodule ℝ U) :
    IsLinearMap ℝ fun u : U0 => D u :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- A framing has as many unknowns as equations, and its sign is that of its determinant. -/
theorem relSign_eq_sign_det {m n : ℕ} {ψ : Fin m → T} {Q : U → Fin n → ℝ}
    {M : Matrix (Fin n) (Fin m) ℝ}
    (he : e.IsFraming D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0)
    (hm : e.m = 0) (hn : e.n = 0)
    (hb : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D ((⊤ : Submodule ℝ U) : Set U)
      ((⊤ : Submodule ℝ T) : Set T) Q0) :
    ∃ h : n = m, relSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0
      (⟨m, n, ψ, Q, M⟩ : Border U T) e =
        SignType.sign (M.submatrix (Fin.cast h.symm) id).det := by
  have hD := isLinearMap_zero D ⊤
  obtain rfl : n = m := by
    have := hb.index_eq hD he
    change n + e.m = e.n + m at this
    omega
  obtain ⟨hQ, h0, -⟩ := isFraming_iff_of_subsingleton.1 hb
  have h1 : Border.IsFraming (⟨n, n, ψ, Q, 1⟩ : Border U T) D ((⊤ : Submodule ℝ U) : Set U)
      ((⊤ : Submodule ℝ T) : Set T) Q0 := isFraming_iff_of_subsingleton.2 ⟨hQ, h0, isUnit_one⟩
  have h2 : (⟨n, n, ψ, Q, M⟩ : Border U T) = ⟨n, n, ψ, fun u => M.mulVec (Q u), M * 1⟩ := by
    rw [mul_one, show (fun u => M.mulVec (Q u)) = Q from funext fun u => by simp [h0]]
  have h3 : relSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0
      (⟨n, n, ψ, Q, 1⟩ : Border U T) e = 1 := by
    have h4 := (h1.isUniquelySolvable_pad 0 (μ := n) (ν := n) rfl rfl).det_compMatrix_self hD
    rw [relSign_eq hD h1 he (μ := n) (ν := n) (a := 0) (b := n) rfl rfl (by omega) (by omega),
      show e.padψ n = Border.padψ (⟨n, n, ψ, Q, 1⟩ : Border U T) n from Subsingleton.elim _ _,
      show e.padQ n = Border.padQ (⟨n, n, ψ, Q, 1⟩ : Border U T) n from
        funext fun u => funext fun i => by simp [Border.padQ, hn, Border.Q, h0],
      show e.padM n n = Border.padM (⟨n, n, ψ, Q, 1⟩ : Border U T) n n from
        Matrix.ext fun i j => by
          simp [Border.padM, hn, hm, Border.M, Matrix.one_apply, Fin.ext_iff]]
    exact (congrArg (fun r : ℝ => ((SignType.sign r : SignType) : ℤ)) h4).trans (by simp)
  rw [h2] at hb ⊢
  rw [← relSign_mul hD hb h1 he rfl (by change n + e.m = e.n + n; omega),
    relSign_changeRows hD hb h1, h3, mul_one]
  exact ⟨rfl, rfl⟩

/-- The signs of two framings multiply when one follows the other. -/
theorem relSign_append_of_subsingleton
    (he : e.IsFraming D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0)
    (hm : e.m = 0) (hn : e.n = 0)
    (hb : b.IsFraming D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0)
    (hc : c.IsFraming D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0) :
    (b.append c).IsFraming D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 ∧
    relSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 (b.append c) e =
      relSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 b e *
        relSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 c e := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := c
  obtain ⟨rfl, h⟩ := relSign_eq_sign_det he hm hn hb
  obtain ⟨rfl, h'⟩ := relSign_eq_sign_det he hm hn hc
  obtain ⟨b1, b2, b3⟩ := isFraming_iff_of_subsingleton.1 hb
  obtain ⟨c1, c2, c3⟩ := isFraming_iff_of_subsingleton.1 hc
  let A : Matrix (Fin (n + n')) (Fin (n + n')) ℝ := Matrix.of fun i j =>
    Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (M' i₂) j) i
  have hA : A.det = M.det * M'.det := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,
      show A.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks M 0 0 M' from
        Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> simp [A],
      Matrix.det_fromBlocks_zero₂₁]
  have hf : Border.IsFraming (⟨n + n', n + n', Fin.append ψ ψ',
      fun u => Fin.append (Q u) (Q' u), A⟩ : Border U T) D ((⊤ : Submodule ℝ U) : Set U)
        ((⊤ : Submodule ℝ T) : Set T) Q0 := by
    rw [Matrix.isUnit_iff_isUnit_det] at b3 c3
    refine isFraming_iff_of_subsingleton.2 ⟨Fin.addCases (by simpa using b1) (by simpa using c1),
      fun u => funext (Fin.addCases (by simp [b2]) (by simp [c2])),
      (Matrix.isUnit_iff_isUnit_det _).2 (hA ▸ b3.mul c3)⟩
  obtain ⟨_, hs⟩ := relSign_eq_sign_det he hm hn hf
  refine ⟨hf, ?_⟩
  rw [h, h']
  refine hs.trans ?_
  change ((SignType.sign A.det : SignType) : ℤ) =
    ((SignType.sign M.det : SignType) : ℤ) * ((SignType.sign M'.det : SignType) : ℤ)
  rw [hA, sign_mul]
  push_cast
  rfl

/-- The signs of two framings to the empty border multiply when one follows the other. -/
theorem relSign_append_eq_of_subsingleton (hm : e.m = 0) (hn : e.n = 0) {s t : ℤ} (hs : s ≠ 0)
    (ht : t ≠ 0)
    (hb : relSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 b e = s)
    (hc : relSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 c e = t) :
    relSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 (b.append c) e =
      s * t := by
  obtain ⟨h, he, -⟩ := isFraming_of_relSign_ne_zero (hb.trans_ne hs)
  rw [(relSign_append_of_subsingleton he hm hn h
    (isFraming_of_relSign_ne_zero (hc.trans_ne ht)).1).2, hb, hc]

/-- Framings are carried into each other with the product of their signs to the empty border. -/
theorem transportSign_iff_of_subsingleton {D : ℝ → U → T} (hm : e.m = 0) {r s t : ℤ} (hs : s ≠ 0)
    (hb : relSign (D 0) ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 b e = s)
    (hc : relSign (D 0) ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 c e = t) :
    TransportSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 b c r ↔
      r = s * t := by
  have hD : ∀ t, D t = D 0 := fun t => funext fun _ => Subsingleton.elim _ _
  have hl (t : ℝ) := isLinearMap_zero (D t) (⊤ : Submodule ℝ U)
  have he := (isFraming_of_relSign_ne_zero (hb.trans_ne hs)).2.1
  have h1 : TransportSign D ((⊤ : Submodule ℝ U) : Set U) ((⊤ : Submodule ℝ T) : Set T) Q0 b c
      (s * t) :=
    ⟨fun t _ => .of_isLinearMap (hl t), 0, ![0, 1], fun _ => e, rfl, rfl,
      Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp, fun _ t _ => by rwa [hD t],
      fun _ f _ y => ⟨continuousOn_pi.2 fun j => (Nat.not_lt_zero _ (j.2.trans_eq hm)).elim,
        fun q _ => (continuousOn_const (c := q 0)).congr fun t _ =>
          congrArg q (Subsingleton.elim _ _)⟩, by
        rw [hb, hD 1, relSign_comm (hl 0), hc]
        simp⟩
  exact ⟨fun h => h.subsingleton (fun t _ => hl t) h1, fun h => h ▸ h1⟩

end SingularInstanton
