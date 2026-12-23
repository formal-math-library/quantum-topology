/-
Stokes's theorem for fibre BV integrals with a quadratic exponent.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Pushforward
import Canon.Lemmas.FurtherNotions.BVBFV.AdaptedDarboux
import Canon.Lemmas.FurtherNotions.BVBFV.DarbouxBasis
import Canon.Lemmas.FurtherNotions.BVBFV.WickParts

/-!
# Stokes's theorem for fibre BV integrals

The fibre integral of the Laplacian of a half-density `T eˢ P`, with `S` quadratic and `P` a
polynomial, is the Laplacian of its fibre integral.  In a Darboux basis adapted to the fibre the
Laplacian is that of the base and a sum of derivatives along the lines of the Lagrangian; these have
average zero.

## Main results

* `FurtherNotions.FibreStokes.exists_isPushforward_exp_mul`
* `FurtherNotions.FibreStokes.isPushforward_laplacian`
-/

open Module BVBFV FurtherNotions.OddSymplectic FurtherNotions.WickParts

noncomputable section

namespace FurtherNotions.FibreStokes

/-- A function of degree zero is even. -/
theorem twist_of_hasDegree_zero {W : GradedSpace.{0}} {S : List W.Point → ℂ} (hS : HasDegree 0 S)
    (a : ℤ) : twist a S = S := by
  rw [twist_of_hasDegree hS, koszulSign, mul_zero]
  simp

/-- The derivative of the exponential of an even function times a function. -/
theorem insertion_exp_mul {W : GradedSpace.{0}} {S : List W.Point → ℂ}
    (hS : ∀ b, twist b S = S) (x : W.Point) (P : List W.Point → ℂ) :
    insertion x (mul (exp S) P) = mul (exp S) (mul (insertion x S) P + insertion x P) := by
  have hx : insertion x (exp S) = mul (insertion x S) (exp S) := funext fun m => exp_cons hS x m
  funext l
  refine (mul_cons _ _ _ _).trans ?_
  rw [hx, twist_exp hS, ← mul_comm_of_even (twist_exp hS), mul_assoc', mul_add']
  rfl

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {m : ℕ} {u : GradedBasis V₀}
  {e f : Fin m → Σ g, V g} {v : GradedBasis V}

/-- The restriction of a polynomial to a fibre is bounded. -/
theorem isBounded_comap {P : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} {n : ℕ}
    (hP : ∀ l, n < l.length → P l = 0) : IsBounded n (comap (fibreInclusion Φ e) P) :=
  isBounded_of_length fun l hl => List.sum_eq_zero fun z hz => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    exact hP k (by rwa [length_of_mem_choices _ l hk])

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {d d' : κ → ℤ} {x : ∀ i, V₀ (d i)}
  {ξ : ∀ i, V₀ (d' i)}

/-- **The Laplacian on a fibre**: the Laplacian of the base and derivatives along the lines. -/
theorem comap_laplacian (hb : IsOddSymplectic b)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (had : IsAdapted b Φ L u e f v) (hx : IsDarbouxBasis b₀ x ξ fun _ => 1)
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hF : F ∈ formalFunctionals _ ℂ) :
    comap (fibreInclusion Φ e) (laplacian b F) =
      ∑ i, insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (x i)))
          (insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (ξ i)))
            (comap (fibreInclusion Φ e) F)) +
        ∑ r, insertion (linePoint (fun r => (e r).1) _ r)
          (comap (fibreInclusion Φ e) (insertion (leftPoint B (isotropic b e f r)) F)) := by
  have hline : ∀ (r : Fin m) (G : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ),
      comap (fibreInclusion Φ e) (insertion (leftPoint B (e r).2) G) =
        insertion (linePoint (fun r => (e r).1) _ r) (comap (fibreInclusion Φ e) G) := fun r G =>
    funext fun l => ((comap_fibreInclusion_line Φ e G r 1 l).trans (by rw [one_smul])).symm
  have hpar : ∀ (g : ℤ) (y : V₀ g) (G : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ),
      comap (fibreInclusion Φ e) (insertion (leftPoint B (Φ g y)) G) =
        insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B y))
          (comap (fibreInclusion Φ e) G) := fun g y G =>
    funext fun l => (comap_fibreInclusion_inl Φ e G ⟨g⟩ y l).symm
  rw [(isDarbouxBasis_adapted hb hΦ hL had hx).laplacian_eq hb hF, comap_finset_sum,
    Fintype.sum_sum_type]
  simp only [map_one, one_smul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun r _ => ?_)
  · exact (hpar _ _ _).trans (congrArg _ (hpar _ _ _))
  · exact hline r _

variable {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} {ħ : ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ}

/-- Without the form on the lines a quadratic exponent is bounded by zero. -/
theorem isBounded_sub_lineQuadratic (hS : S ∈ formalFunctionals _ ℂ)
    (h2 : ∀ l, l.length ≠ 2 → S l = 0) {c : ℂ}
    (hSe : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] = c * (q r s : ℂ)) :
    IsBounded 0 (comap (fibreInclusion Φ e) S - lineQuadratic (fun r => (e r).1) q c _) := by
  intro l hl
  by_cases hlen : l.length = 2
  · obtain ⟨⟨i, x⟩, ⟨j, y⟩, rfl⟩ := List.length_eq_two.1 hlen
    rcases i with i | r
    · rcases j with j | s <;> simp [excess] at hl
    rcases j with j | s
    · simp [excess] at hl
    have hx : comap (fibreInclusion Φ e) S [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] =
        S [leftPoint B ((show ℝ from x) • (e r).2), leftPoint B ((show ℝ from y) • (e s).2)] :=
      (comap_fibreInclusion_line Φ e S r x _).trans
        ((comap_fibreInclusion_line Φ e _ s y []).trans (comap_nil _ _))
    have h₁ := hS.2.1 [] [leftPoint B ((show ℝ from y) • (e s).2)] (Sum.inl ⟨(e r).1⟩)
      (show ℝ from x) (e r).2
    have h₂ := hS.2.1 [leftPoint B (e r).2] [] (Sum.inl ⟨(e s).1⟩) (show ℝ from y) (e s).2
    rw [Pi.sub_apply, hx, sub_eq_zero]
    refine h₁.trans ((congrArg _ (h₂.trans (congrArg _ (hSe r s)))).trans ?_)
    exact (by intros; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring :
      ∀ x y z : ℝ, x • (y • (c * (z : ℂ))) = c * ((x * y * z : ℝ) : ℂ)) _ _ _
  · rw [Pi.sub_apply, comap_of_length_ne _ h2 l hlen, lineQuadratic_of_length_ne _ l hlen, sub_zero]

variable {c : ℂ} {P : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} {n : ℕ}

/-- The restriction of `eˢ P` to a fibre, without the weight of the lines. -/
def cofactor (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g) (q : Matrix (Fin m) (Fin m) ℝ)
    (c : ℂ) (S P : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ) :
    List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → ℂ :=
  mul (exp (comap (fibreInclusion Φ e) S - lineQuadratic (fun r => (e r).1) q c _))
    (comap (fibreInclusion Φ e) P)

/-- The cofactor of a formal function is a formal function. -/
theorem cofactor_mem (hS : S ∈ formalFunctionals _ ℂ)
    (hsym : ∀ r s, q r s = koszulSign ℝ (e r).1 (e s).1 * q s r)
    (hP : P ∈ formalFunctionals _ ℂ) : cofactor Φ e q c S P ∈ formalFunctionals _ ℂ :=
  mul_mem (exp_mem (Submodule.sub_mem _ (comap_mem _ hS) (lineQuadratic_mem hsym _)))
    (comap_mem _ hP)

/-- The cofactor of a polynomial is bounded. -/
theorem isBounded_cofactor (hS : S ∈ formalFunctionals _ ℂ) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    (hSe : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] = c * (q r s : ℂ))
    (hn : ∀ l, n < l.length → P l = 0) : IsBounded n (cofactor Φ e q c S P) :=
  ((isBounded_sub_lineQuadratic hS h2 hSe).exp.mul (isBounded_comap hn)).mono (zero_add _).le

/-- The restriction of `eˢ P` to a fibre. -/
theorem comap_exp_mul (hS : ∀ a, twist a S = S)
    (hq : ∀ r s, q r s ≠ 0 → Even ((e r).1 + (e s).1)) :
    comap (fibreInclusion Φ e) (mul (exp S) P) =
      mul (exp (lineQuadratic (fun r => (e r).1) q c _)) (cofactor Φ e q c S P) := by
  have hk := twist_lineQuadratic (W := (GradedSpace.ofDegrees V₀).prod B) hq c
  rw [cofactor, comap_mul, comap_exp _ hS, ← mul_assoc', ← exp_add hk fun a => ?_, add_sub_cancel]
  rw [sub_eq_add_neg, twist_add, ← comap_twist, hS, ← neg_one_smul ℂ (lineQuadratic _ _ _ _),
    twist_smul, hk]

/-- The derivative of `eˢ P` without the factor `eˢ`. -/
def exponentDerivative (S P : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ)
    (y : ((GradedSpace.ofDegrees V).prod B).Point) :
    List ((GradedSpace.ofDegrees V).prod B).Point → ℂ :=
  mul (insertion y S) P + insertion y P

/-- **The Laplacian of `eˢ P` on a fibre.** -/
theorem comap_laplacian_exp_mul (hb : IsOddSymplectic b)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (had : IsAdapted b Φ L u e f v) (hx : IsDarbouxBasis b₀ x ξ fun _ => 1)
    (hS : S ∈ formalFunctionals _ ℂ) (hev : ∀ a, twist a S = S)
    (hq : ∀ r s, q r s ≠ 0 → Even ((e r).1 + (e s).1)) (hP : P ∈ formalFunctionals _ ℂ) :
    comap (fibreInclusion Φ e) (laplacian b (mul (exp S) P)) =
      mul (exp (lineQuadratic (fun r => (e r).1) q c _))
        (∑ i, insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (x i)))
            (insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (ξ i)))
              (cofactor Φ e q c S P)) +
          ∑ r, (insertion (linePoint (fun r => (e r).1) _ r) (cofactor Φ e q c S
              (exponentDerivative S P (leftPoint B (isotropic b e f r)))) +
            mul (source q c _ r) (cofactor Φ e q c S
              (exponentDerivative S P (leftPoint B (isotropic b e f r)))))) := by
  have hk := twist_lineQuadratic (W := (GradedSpace.ofDegrees V₀).prod B) hq c
  have hpar : ∀ (z : ((GradedSpace.ofDegrees V₀).prod B).Point)
      (G : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → ℂ),
      insertion (parameterPoint (fun r => (e r).1) _ z)
          (mul (exp (lineQuadratic (fun r => (e r).1) q c _)) G) =
        mul (exp (lineQuadratic (fun r => (e r).1) q c _))
          (insertion (parameterPoint (fun r => (e r).1) _ z) G) := fun z G => by
    rw [insertion_exp_mul hk, show insertion (parameterPoint (fun r => (e r).1) _ z)
      (lineQuadratic (fun r => (e r).1) q c _) = 0 from ?_, zero_mul', zero_add]
    funext l
    rcases l with _ | ⟨_, _ | _⟩ <;> rfl
  rw [comap_laplacian hb hΦ hL had hx (mul_mem (exp_mem hS) hP), mul_add', mul_finset_sum',
    mul_finset_sum']
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun r _ => ?_)
  · rw [comap_exp_mul hev hq, hpar, hpar]
  · rw [insertion_exp_mul hev, comap_exp_mul hev hq, insertion_exp_mul hk, add_comm]
    rfl

/-- The derivative of `eˢ P` is again a polynomial times `eˢ`. -/
theorem exponentDerivative_of_lt (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    (hn : ∀ l, n < l.length → P l = 0) (y : ((GradedSpace.ofDegrees V).prod B).Point)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) (hl : n + 1 < l.length) :
    exponentDerivative S P y l = 0 := by
  refine (congrArg₂ (· + ·) (List.sum_eq_zero fun r hr => ?_) (hn (y :: l) ?_)).trans (add_zero 0)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    have h := (length_and_degree_of_mem_splits hs).1
    by_cases h1 : s.1.length = 1
    · rw [hn s.2.1 (by omega), mul_zero, mul_zero]
    · rw [show insertion y S s.1 = 0 from h2 _ (by simpa using h1), zero_mul, mul_zero]
  · rw [List.length_cons]
    omega

/-- The matrix of a quadratic exponent of degree zero keeps parity and is graded symmetric. -/
theorem even_and_symm (hS : S ∈ formalFunctionals _ ℂ) (hdeg : HasDegree 0 S) (hc : c ≠ 0)
    (hSe : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] = c * (q r s : ℂ)) (r s : Fin m) :
    (q r s ≠ 0 → Even ((e r).1 + (e s).1)) ∧
      q r s = koszulSign ℝ (e r).1 (e s).1 * q s r := by
  refine ⟨fun hrs => ?_, ?_⟩
  · by_contra hodd
    have := hSe r s
    rw [apply_pair_of_hasDegree hdeg _ _ fun h0 => hodd (by simp [h0])] at this
    exact hrs (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hc))
  · have h : S [leftPoint B (e r).2, leftPoint B (e s).2] =
        koszulSign ℂ (e r).1 (e s).1 * S [leftPoint B (e s).2, leftPoint B (e r).2] :=
      hS.2.2 [] [] _ _
    rw [hSe, hSe, show koszulSign ℂ (e r).1 (e s).1 =
      ((koszulSign ℝ (e r).1 (e s).1 : ℝ) : ℂ) by simp [koszulSign], mul_left_comm,
      ← Complex.ofReal_mul] at h
    exact Complex.ofReal_injective (mul_left_cancel₀ hc h)

variable {Q : ∀ g h, V g → V h → ℝ} {T : GradedBasis V → ℂ}
  {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}
  (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
  (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
  (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hħ : ħ ≠ 0)
  (hS : S ∈ formalFunctionals _ ℂ) (hdeg : HasDegree 0 S) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
  (hQS : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
    S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ))
  (hP : P ∈ formalFunctionals _ ℂ) (hn : ∀ l, n < l.length → P l = 0)

include hb hb₀ hΦ hL hħ hS hdeg h2 hQS hP hn

/-- **The fibre integral of `T eˢ P` exists** when `S` is nondegenerate on the Lagrangian. -/
theorem exists_isPushforward_exp_mul (hQe : IsEvenForm Q) (hT : IsHalfDensity T)
    (hQ : ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, Q g h x w = 0) → x = 0) :
    ∃ Ψ₀, IsPushforward b Φ L Q ħ (fun v => T v • mul (exp S) P) Ψ₀ := by
  have hne : (Complex.I / ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  choose m e f v hv using fun u => hb.exists_adapted_basis hb₀ hΦ hL u
  set q : ∀ u, Matrix (Fin (m u)) (Fin (m u)) ℝ := fun u r s =>
    Q (e u r).1 (e u s).1 (e u r).2 (e u s).2
  have hSe : ∀ u r s, S [leftPoint B (e u r).2, leftPoint B (e u s).2] =
      Complex.I / ħ * (q u r s : ℂ) := fun u r s => hQS _ _ _ ((hv u).mem r) _ ((hv u).mem s)
  have hq := fun u => even_and_symm hS hdeg hne (hSe u)
  have hev := twist_of_hasDegree_zero hdeg
  refine ⟨fun u => gaussianNormalisation (fun r => (e u r).1) (q u) ħ •
    gaussianExpectation (fun r => (e u r).1) (q u) ħ _
      (T (v u) • cofactor Φ (e u) (q u) (Complex.I / ħ) S P), hb, hb₀.pullback hΦ, hL, hQe,
    fun v w => (congrArg (· • _) (hT v w)).trans (smul_assoc _ _ _),
    fun v => Submodule.smul_mem _ _ (mul_mem (exp_mem hS) hP), fun u => ⟨m u, e u, f u, v u,
    T (v u) • cofactor Φ (e u) (q u) (Complex.I / ħ) S P, (hv u).mem, (hv u).span_eq, (hv u).orth,
    (hv u).dual, (hv u).range_iff,
    (hv u).det_ne_zero hħ hS hdeg hQS hQ fun _ _ => rfl,
    Submodule.smul_mem _ _ (cofactor_mem hS (fun r s => (hq u r s).2) hP), ?_,
    ((isBounded_cofactor hS h2 (hSe u) hn).smul _).summable, rfl⟩⟩
  show comap (fibreInclusion Φ (e u)) (T (v u) • mul (exp S) P) = _
  rw [comap_smul, comap_exp_mul hev fun r s => (hq u r s).1, BVBFV.mul_smul']

/-- **The Laplacian of `eˢ P` on a fibre and its average**: beside the weight of the lines there is
a polynomial factor, and its average is the Laplacian of that of `eˢ P`. -/
theorem exists_cofactor_laplacian (had : IsAdapted b Φ L u e f v)
    (hq : ∀ r s, q r s = Q (e r).1 (e s).1 (e r).2 (e s).2) (hdet : q.det ≠ 0) :
    ∃ G ∈ formalFunctionals _ ℂ, IsBounded (n + 2) G ∧
      comap (fibreInclusion Φ e) (laplacian b (mul (exp S) P)) =
        mul (exp (lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _)) G ∧
      gaussianExpectation (fun r => (e r).1) q ħ _ G =
        laplacian b₀ (gaussianExpectation (fun r => (e r).1) q ħ _
          (cofactor Φ e q (Complex.I / ħ) S P)) := by
  obtain ⟨κ, _, _, d, d', x, ξ, hx⟩ := exists_isDarbouxBasis hb₀
  have hne : (Complex.I / ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have hSe : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] = Complex.I / ħ * (q r s : ℂ) :=
    fun r s => (hQS _ _ _ (had.mem r) _ (had.mem s)).trans (by rw [hq])
  have hpar : ∀ r s, q r s ≠ 0 → Even ((e r).1 + (e s).1) := fun r s =>
    (even_and_symm hS hdeg hne hSe r s).1
  have hsym : ∀ r s, q r s = koszulSign ℝ (e r).1 (e s).1 * q s r := fun r s =>
    (even_and_symm hS hdeg hne hSe r s).2
  have hev := twist_of_hasDegree_zero hdeg
  have hinv : ∀ r s, q⁻¹ r s ≠ 0 → Even ((e r).1 + (e s).1) := fun r s =>
    even_of_inv_apply_ne_zero hdet hpar
  set g := cofactor Φ e q (Complex.I / ħ) S P
  have hg : g ∈ formalFunctionals _ ℂ := cofactor_mem hS hsym hP
  have hgN : IsBounded n g := isBounded_cofactor hS h2 hSe hn
  set c : Fin m → List (((GradedSpace.ofDegrees V₀).prod B).prod
      (lineSpace fun r => (e r).1)).Point → ℂ := fun r => cofactor Φ e q (Complex.I / ħ) S
    (exponentDerivative S P (leftPoint B (isotropic b e f r)))
  have hc : ∀ r, c r ∈ formalFunctionals _ ℂ := fun r => cofactor_mem hS hsym
    (Submodule.add_mem _ (mul_mem (insertion_mem hS _) hP) (insertion_mem hP _))
  have hcN : ∀ r, IsBounded (n + 1 : ℕ) (c r) := fun r =>
    isBounded_cofactor hS h2 hSe (exponentDerivative_of_lt h2 hn _)
  set p : κ → List (((GradedSpace.ofDegrees V₀).prod B).prod
      (lineSpace fun r => (e r).1)).Point → ℂ := fun i =>
    insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (x i)))
      (insertion (parameterPoint (fun r => (e r).1) _ (leftPoint B (ξ i))) g)
  set t : Fin m → List (((GradedSpace.ofDegrees V₀).prod B).prod
      (lineSpace fun r => (e r).1)).Point → ℂ := fun r =>
    insertion (linePoint (fun r => (e r).1) _ r) (c r) +
      mul (source q (Complex.I / ħ) _ r) (c r)
  have hpN : ∀ i, IsBounded (n + 2) (p i) := fun i =>
    ((hgN.insertion _).insertion _).mono (show (n : ℤ) - -1 - -1 ≤ n + 2 by omega)
  have htN : ∀ r, IsBounded (n + 2) (t r) := fun r =>
    (((hcN r).insertion _).mono (show ((n + 1 : ℕ) : ℤ) - 1 ≤ n + 2 by push_cast; omega)).add
      (((isBounded_source _ r).mul (hcN r)).mono (by push_cast; omega))
  refine ⟨∑ i, p i + ∑ r, t r, Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => insertion_mem
      (insertion_mem hg _) _) (Submodule.sum_mem _ fun r _ => Submodule.add_mem _
        (insertion_mem (hc r) _) (mul_mem (insertion_mem (lineQuadratic_mem hsym _) _) (hc r))),
    (IsBounded.sum fun i _ => hpN i).add (IsBounded.sum fun r _ => htN r),
    comap_laplacian_exp_mul hb hΦ hL had hx hS hev hpar hP, ?_⟩
  rw [hx.laplacian_eq hb₀ (gaussianExpectation_mem hgN hg),
    gaussianExpectation_add (IsBounded.sum fun i _ => hpN i) (IsBounded.sum fun r _ => htN r),
    gaussianExpectation_sum _ hpN, gaussianExpectation_sum _ htN,
    Finset.sum_eq_zero (f := fun r => gaussianExpectation _ _ _ _ (t r)) fun r _ =>
      gaussianExpectation_parts hpar hdet hsym hħ (hc r) (hcN r) r, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_one, one_smul, insertion_gaussianExpectation hinv hg,
    insertion_gaussianExpectation hinv (insertion_mem hg _)]

omit hb hb₀ hΦ hL h2 hP hn in
/-- **An operator passes the fibre integral** of `T eˢ P` if it does so in every adapted basis. -/
theorem isPushforward_of_forall_cofactor
    {A : (List ((GradedSpace.ofDegrees V).prod B).Point → ℂ) →
      List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    {A₀ : (List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ) →
      List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}
    (hA : ∀ (a : ℂ) F, A (a • F) = a • A F) (hA₀ : ∀ (a : ℂ) F, A₀ (a • F) = a • A₀ F)
    (hAm : ∀ F ∈ formalFunctionals _ ℂ, A F ∈ formalFunctionals _ ℂ)
    (hcof : ∀ {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g} {v : GradedBasis V}
      {q : Matrix (Fin m) (Fin m) ℝ}, IsAdapted b Φ L u e f v →
      (∀ r s, q r s = Q (e r).1 (e s).1 (e r).2 (e s).2) → q.det ≠ 0 →
      ∃ G ∈ formalFunctionals _ ℂ, (∃ N, IsBounded N G) ∧
        comap (fibreInclusion Φ e) (A (mul (exp S) P)) =
          mul (exp (lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _)) G ∧
        gaussianExpectation (fun r => (e r).1) q ħ _ G =
          A₀ (gaussianExpectation (fun r => (e r).1) q ħ _
            (cofactor Φ e q (Complex.I / ħ) S P)))
    (h : IsPushforward b Φ L Q ħ (fun v => T v • mul (exp S) P) Ψ₀) :
    IsPushforward b Φ L Q ħ (fun v => A (T v • mul (exp S) P)) fun u => A₀ (Ψ₀ u) := by
  obtain ⟨hb, hb₀, hL, hQ, hΨ, hΨv, h⟩ := h
  refine ⟨hb, hb₀, hL, hQ, fun v w => (congrArg A (hΨ v w)).trans (hA _ _), fun v => hAm _ (hΨv v),
    fun u => ?_⟩
  obtain ⟨m, e, f, v, g₀, hmem, hspan, horth, hdual, hrange, hdet, -, hg₀, -, hval⟩ := h u
  set q : Matrix (Fin m) (Fin m) ℝ := fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2
  obtain ⟨G, hG, ⟨N, hN⟩, hGA, hav⟩ := hcof (q := q) ⟨hmem, hspan, horth, hdual, hrange⟩
    (fun _ _ => rfl) hdet
  have hpar : ∀ r s, q r s ≠ 0 → Even ((e r).1 + (e s).1) := fun r s =>
    (even_and_symm hS hdeg (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ))
      (fun r s => hQS _ _ _ (hmem r) _ (hmem s)) r s).1
  have hg₀' : g₀ = T v • cofactor Φ e q (Complex.I / ħ) S P :=
    eq_of_exp_mul_eq (twist_lineQuadratic hpar (Complex.I / ħ)) (by
      rw [BVBFV.mul_smul', ← comap_exp_mul (twist_of_hasDegree_zero hdeg) hpar, ← comap_smul]
      exact hg₀.symm)
  refine ⟨m, e, f, v, T v • G, hmem, hspan, horth, hdual, hrange, hdet,
    Submodule.smul_mem _ _ hG, ?_, (hN.smul (T v)).summable, ?_⟩
  · show comap (fibreInclusion Φ e) (A (T v • mul (exp S) P)) = _
    rw [hA, comap_smul, hGA, BVBFV.mul_smul']
  · show A₀ (Ψ₀ u) = gaussianNormalisation (fun r => (e r).1) q ħ •
      gaussianExpectation (fun r => (e r).1) q ħ _ (T v • G)
    rw [hval, hg₀', gaussianExpectation_smul, gaussianExpectation_smul, hA₀, hA₀, hav]

/-- **Stokes's theorem for fibre integrals**: the fibre integral of a Laplacian is the Laplacian of
the fibre integral. -/
theorem isPushforward_laplacian (h : IsPushforward b Φ L Q ħ (fun v => T v • mul (exp S) P) Ψ₀) :
    IsPushforward b Φ L Q ħ (fun v => laplacian b (T v • mul (exp S) P))
      fun u => laplacian b₀ (Ψ₀ u) :=
  isPushforward_of_forall_cofactor hħ hS hdeg hQS (laplacian_smul hb) (laplacian_smul hb₀)
    (fun _ => laplacian_mem hb)
    (fun had hq hdet =>
      have ⟨G, hG, hGN, h₁, h₂⟩ :=
        exists_cofactor_laplacian hb hb₀ hΦ hL hħ hS hdeg h2 hQS hP hn had hq hdet
      ⟨G, hG, ⟨_, hGN⟩, h₁, h₂⟩) h

end FurtherNotions.FibreStokes
