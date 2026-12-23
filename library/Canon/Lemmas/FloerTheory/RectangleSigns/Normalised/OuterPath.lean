/-
The orientation of a long rectangle while a strip moves out at its last vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Window
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.HeightConstant
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.OuterPieces
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.OuterStrip

/-!
# Moving a strip out of a long rectangle

A strip glued to the second triangle of a long rectangle is moved to the end: all the time the
pushed borders of the pieces frame the rectangle, so their orientation stays.

## Main results

* `FloerTheory.RectangleSigns.exists_inverse_outer`: one bound for the second triangle with the
  strip.
* `FloerTheory.RectangleSigns.eventually_sgn_outer_eq`: the orientation stays.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip StripBorder stripForms)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE SignFunction IsTrianglePotential
  IsTriangleStaticPotential IsTriangleModelSign IsTriangleFraming IsOutgoingSign triangleModelMap
  triangleSpaces triangleSectionSubmodule outgoingField sideBorder sideShift movedTarget
  movedTarget_mem sideBorder_one sideField_one exists_equiv_of_isFraming)
open FarFloer.ContactIndependence (triangleStrip)
open ContinuousLinearMap (IsFredholm)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

section Rectangle

variable {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
  {o : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}

/-- An orientation of the rectangle does not see bracketing. -/
theorem IsRectangleModelSign.append_assoc (ho : IsRectangleModelSign hh φ o)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsRectanglePotential h φ B)
    {f g k : RectangleBorder d hh}
    (hf : IsRectangleFraming (f.append (g.append k)) (rectangleModelMap hh B)) :
    o B ((f.append g).append k) = o B (f.append (g.append k)) := by
  obtain ⟨hf', hrel⟩ := relSign_append_assoc (U0 := (⊤ : Submodule ℝ (RectangleW d hh)))
    (T0 := (⊤ : Submodule ℝ (RectangleE d h))) (Q0 := boundedForms (RectangleW d hh))
    (banachRealisation_realises (rectangleModelMap hh B)).isLinearMap hf
  rw [ho.mul_relSign B _ _ hB hf' hf]
  exact (((congrArg _ hrel)).trans (mul_one _)).symm

/-- Moving framings of moving potentials of the rectangle keep their orientation. -/
theorem sgn_eq_of_moving_framings (ho : IsRectangleModelSign hh φ o) (hφ : IsGenericEnds φ)
    {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential h φ (B τ))
    (hc : ContinuousOn (fun τ => rectangleModelMap hh (B τ)) (Icc 0 1)) {m n : ℕ}
    {ψ : ℝ → Fin m → RectangleE d h} {Q : ℝ → RectangleW d hh → Fin n → ℝ}
    {ℓ : ℝ → Fin n → RectangleW d hh →L[ℝ] ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (hfr : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectangleFraming (⟨m, n, ψ τ, Q τ, M⟩ : RectangleBorder d hh)
      (rectangleModelMap hh (B τ)))
    (hℓ : ∀ τ i w, Q τ w i = ℓ τ i w) (hψc : ∀ j, ContinuousOn (fun τ => ψ τ j) (Icc 0 1))
    (hℓc : ∀ i, ContinuousOn (fun τ => ℓ τ i) (Icc 0 1)) :
    o (B 1) ⟨m, n, ψ 1, Q 1, M⟩ = o (B 0) ⟨m, n, ψ 0, Q 0, M⟩ := by
  have hG : TransportSign (fun t => ⇑(rectangleModelMap hh (B t)))
      ((⊤ : Submodule ℝ (RectangleW d hh)) : Set (RectangleW d hh))
      (⊤ : Submodule ℝ (RectangleE d h)) (boundedForms (RectangleW d hh))
      (⟨m, n, ψ 0, Q 0, M⟩ : RectangleBorder d hh) ⟨m, n, ψ 1, Q 1, M⟩ 1 :=
    (banachRealisation (RectangleW d hh) (RectangleE d h)).transportSign_of_varying
      (Dt := fun t => ⇑(rectangleModelMap hh (B t))) (Lt := fun t => rectangleModelMap hh (B t))
      (M := fun _ => M) (eψ := ψ) (ℓ := ℓ)
      (fun t _ => banachRealisation_realises _) (fun t ht => ((hB t ht).isFredholm_index hφ hh).1)
      hc hfr (fun t _ j _ => rfl) (continuousOn_pi.2 hψc) (fun t _ i u => hℓ t i u)
      (continuousOn_pi.2 hℓc) continuousOn_const
  have := ho.transport B _ _ 1 hB hc (hfr 0 (left_mem_Icc.2 zero_le_one))
    (hfr 1 (right_mem_Icc.2 zero_le_one)) hG
  rwa [one_mul] at this

end Rectangle

/-- Composing with a fixed map keeps moving forms continuous. -/
theorem continuousOn_form_comp {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ → X →L[ℝ] ℝ} {K : Set ℝ} (R : W →L[ℝ] X)
    (hg : ContinuousOn g K) : ContinuousOn (fun τ => (g τ).comp R) K :=
  ((ContinuousLinearMap.compL ℝ W X ℝ).flip R).continuous.comp_continuousOn hg

variable {a b m c e e' : Fin d → ℝ} {R : ℝ}
  {S₁ S₂ S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Right-hand sides of a windowed border vanish outside the window. -/
theorem ae_tgt_eq_zero_of_windowed {g : StripBorder d} {ρ : ℝ}
    (hg : FarFloer.Signs.IsTriangleWindowed g ρ) (j : Fin g.m)
    (h : g.ψ j ∈ FarFloer.Signs.triangleTargetSubmodule d) :
    ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), ρ ≤ |y.2| →
      ((triangleSpaces d).tgt ⟨g.ψ j, h⟩ : TriangleE d) y = 0 := by
  filter_upwards [FarFloer.Signs.triangleTargetEmb_ae_eq (p := 4) four_ne_top ⟨g.ψ j, h⟩,
    FarFloer.Signs.ae_mem_openStrip] with y hy hy' hρ
  refine hy.trans ?_
  show _ • g.ψ j y = 0
  rw [hg.vector j y (FarFloer.Signs.openStrip_subset_triangleStrip hy') (Or.inl hρ), smul_zero]

/-- **Bounded inverses of the second triangle with the strip at its last corner**, one bound for
all late times. -/
theorem exists_inverse_outer (hm : IsGeneric m) (hc : IsGeneric c) (he : IsGeneric e)
    (he' : IsGeneric e') (hS₂ : IsTrianglePotential m c e S₂)
    (h₂ : IsTriangleStaticPotential m c e R S₂) (hS' : IsPotential e e' S')
    (h' : IsStatic e e' R S') {g g' : StripBorder d} (hg : IsTriangleFraming g S₂)
    (hg' : IsModelFraming g' S') {x : Fin g.n → ℝ × ℝ} {p : Fin g.n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hgQ : ∀ i u, g.Q u i = p i (u (x i))) {y : Fin g'.n → ℝ × ℝ}
    {q : Fin g'.n → (Fin d → ℂ) →L[ℝ] ℝ} (hgQ' : ∀ i u, g'.Q u i = q i (u (y i))) :
    ∃ C L : ℝ, ∀ V ≥ L, IsTrianglePotential m c e' (outgoingField S₂ S' V) →
      ∃ A : (TriangleW d × (Fin (g.m + g'.m) → ℝ)) ≃L[ℝ] TriangleE d × (Fin (g.n + g'.n) → ℝ),
        (∀ z, A z = bordered (triangleModelMap d (outgoingField S₂ S' V))
          (Fin.append (fun j => (triangleSpaces d).tgt ⟨g.ψ j, hg.1 j⟩)
            fun j => (triangleSpaces d).tgt
              ⟨movedTarget 1 V (g'.ψ j), movedTarget_mem (hg'.1 j) 1 V⟩)
          (fun i => (Fin.append p q i).comp (pointEval two_lt_four four_ne_top
            (Fin.append x (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i)))
          (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (g.M i₁) 0 j)
            (fun i₂ => Fin.addCases 0 (g'.M i₂) j) i) z) ∧
        ‖(A.symm : TriangleE d × (Fin (g.n + g'.n) → ℝ) →L[ℝ]
          TriangleW d × (Fin (g.m + g'.m) → ℝ))‖ ≤ C := by
  obtain ⟨m₂, n₂, ψ₂, Q₂, M₂⟩ := g
  obtain ⟨m', n', ψ', Q', M'⟩ := g'
  change Fin n₂ → ℝ × ℝ at x
  change Fin n₂ → (Fin d → ℂ) →L[ℝ] ℝ at p
  change Fin n' → ℝ × ℝ at y
  change Fin n' → (Fin d → ℂ) →L[ℝ] ℝ at q
  change ∀ (i : Fin n₂) u, Q₂ u i = p i (u (x i)) at hgQ
  change ∀ (i : Fin n') u, Q' u i = q i (u (y i)) at hgQ'
  obtain ⟨C, L, hCL⟩ := FarFloer.Signs.exists_hasInverse_sideField (σ := 1) (R := R)
    (V := diagI e) (K := ({()} : Set Unit)) isCompact_singleton hm hc he he he'
    (S := fun _ => S₂) (S' := fun _ => S') (fun _ _ => hS₂)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hS')
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le)
    (fun _ _ => FarFloer.Signs.isJunction_outgoing h₂ h') (fun _ _ => hg) (fun _ _ => hg')
  refine ⟨C, L, fun V hV hX => ?_⟩
  obtain ⟨-, hψ, ℓ, hℓ, A, hA, hAn⟩ :=
    (hCL V hV () rfl m c e' (by rw [sideField_one]; exact hX)).1
  refine ⟨A, fun z => ?_, hAn⟩
  have e₁ : (fun j : Fin (m₂ + m') => (triangleSpaces d).tgt
      ⟨Fin.append ψ₂ (fun j => movedTarget 1 V (ψ' j)) j, hψ j⟩) =
      Fin.append (fun j => (triangleSpaces d).tgt ⟨ψ₂ j, hg.1 j⟩)
        fun j => (triangleSpaces d).tgt
          ⟨movedTarget 1 V (ψ' j), movedTarget_mem (hg'.1 j) 1 V⟩ := funext fun j => by
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
    | right j =>
      simp only [Fin.append_right]
  have e₂ : ∀ (i : Fin (n₂ + n')) (w : TriangleW d), ℓ i w =
      (Fin.append p q i : (Fin d → ℂ) →L[ℝ] ℝ) (rep w (Fin.append x
        (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i)) := by
    intro i w
    refine (hℓ i w).trans ?_
    show Fin.append (Q₂ (rep w))
      (Q' (HeegaardFloer.stripShift (-sideShift 1 V) (rep w))) i = _
    induction i using Fin.addCases with
    | left i => simpa using hgQ i (rep w)
    | right i =>
      simpa [HeegaardFloer.stripShift] using
        hgQ' i (HeegaardFloer.stripShift (-sideShift 1 V) (rep w))
  refine (hA z).trans ?_
  simp only [sideField_one]
  exact congrArg₂ (fun v l => bordered (triangleModelMap d (outgoingField S₂ S' V)) v l
      (Matrix.of fun (i : Fin (n₂ + n')) (j : Fin (m₂ + m')) => Fin.addCases
        (fun i₁ => Fin.addCases (M₂ i₁) 0 j) (fun i₂ => Fin.addCases 0 (M' i₂) j) i) z)
    e₁ (show (ℓ : Fin (n₂ + n') → TriangleW d →L[ℝ] ℝ) = _ from
      funext fun i => ContinuousLinearMap.ext fun w => e₂ i w)

/-- **The orientation stays while the strip moves out.** -/
theorem eventually_sgn_outer_eq (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he' : IsGeneric e') {sgn' : NeckSignFunction d}
    (hr' : ∀ T, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e'] (sgn' T))
    (hS₁ : IsTrianglePotential a b m S₁) (h₁ : IsTriangleStaticPotential a b m R S₁)
    (h₂ : IsTriangleStaticPotential m c e R S₂) (hS' : IsPotential e e' S')
    (h' : IsStatic e e' R S') {f : StripBorder d} (hf : IsTriangleFraming f S₁)
    {x : Fin f.n → ℝ × ℝ} {p : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hfQ : ∀ i u, f.Q u i = p i (u (x i))) {r V₀ C : ℝ}
    (hx : ∀ i, x i ∈ puncturedStrip ({0} : Finset ℝ) ∧ |(x i).2| ≤ r)
    (hf0 : ∀ j, ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), r ≤ |y.2| →
      ((triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩ : TriangleE d) y = 0)
    (hV₀ : R ≤ V₀) (hpot : ∀ V ≥ V₀, IsTrianglePotential m c e' (outgoingField S₂ S' V) ∧
      ∀ T : ℝ, 2 * R + 2 ≤ T →
        IsRectanglePotential (2 * T) ![a, b, c, e'] (gluedPotential T S₁ (outgoingField S₂ S' V)))
    {m₂ n₂ : ℕ} {v : ℝ → Fin m₂ → TriangleE d} {z : ℝ → Fin n₂ → ℝ × ℝ}
    {q : Fin n₂ → (Fin d → ℂ) →L[ℝ] ℝ} {M : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hinv : ∀ V ≥ V₀, ∃ A : (TriangleW d × (Fin m₂ → ℝ)) ≃L[ℝ] TriangleE d × (Fin n₂ → ℝ),
      (∀ u, A u = bordered (triangleModelMap d (outgoingField S₂ S' V)) (v V)
        (fun i => (q i).comp (pointEval two_lt_four four_ne_top (z V i))) M u) ∧
      ‖(A.symm : TriangleE d × (Fin n₂ → ℝ) →L[ℝ] TriangleW d × (Fin m₂ → ℝ))‖ ≤ C)
    (hv : ∀ V ≥ V₀, ∀ j, ∀ᵐ y ∂puncturedMeasure ({0} : Finset ℝ), y.2 ≤ -r → v V j y = 0)
    (hz : ∀ V ≥ V₀, ∀ i, z V i ∈ puncturedStrip ({0} : Finset ℝ) ∧ -r ≤ (z V i).2)
    (hvc : ∀ j, ContinuousOn (fun V => v V j) (Ici V₀))
    (hzc : ∀ i, ContinuousOn (fun V => ((q i).comp (pointEval two_lt_four four_ne_top (z V i)) :
      TriangleW d →L[ℝ] ℝ)) (Ici V₀)) :
    ∀ᶠ T : NeckLength in atTop, ∀ V ≥ V₀,
      IsRectangleFraming (neckBorder T (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) (v V)
          (fun i => (p i).comp (pointEval two_lt_four four_ne_top (x i)))
          (fun i => (q i).comp (pointEval two_lt_four four_ne_top (z V i))) f.M M)
        (rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ (outgoingField S₂ S' V))) ∧
      sgn' T (gluedPotential T S₁ (outgoingField S₂ S' V))
          (neckBorder T (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) (v V)
            (fun i => (p i).comp (pointEval two_lt_four four_ne_top (x i)))
            (fun i => (q i).comp (pointEval two_lt_four four_ne_top (z V i))) f.M M) =
        sgn' T (gluedPotential T S₁ (outgoingField S₂ S' V₀))
          (neckBorder T (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) (v V₀)
            (fun i => (p i).comp (pointEval two_lt_four four_ne_top (x i)))
            (fun i => (q i).comp (pointEval two_lt_four four_ne_top (z V₀ i))) f.M M) := by
  set ℓ₁ : Fin f.n → TriangleW d →L[ℝ] ℝ :=
    fun i => (p i).comp (pointEval two_lt_four four_ne_top (x i))
  obtain ⟨q₁, hq₁⟩ := exists_equiv_of_isFraming (triangleSpaces d)
    (FarFloer.Signs.realises_triangleModelMap ha hb hm hS₁)
    (FarFloer.Signs.isFredholm_triangleModelMap hS₁ ha hb hm) hf (ℓ := ℓ₁) fun i u => by
      simp [ℓ₁, hfQ, triangleSpaces, FarFloer.Signs.triangleRealisation,
        FarFloer.Signs.rep_triangleSectionEmb]
  set M₀ := ‖(q₁.symm : TriangleE d × (Fin f.n → ℝ) →L[ℝ] TriangleW d × (Fin f.m → ℝ))‖ + |C|
  obtain ⟨Cp, hCp, hpatch⟩ := exists_isPatched_outerStrip_neck (e' := e') (S' := S') h₁ h₂ hS₁
  obtain ⟨η, hη, hsmall⟩ := FarFloer.Signs.exists_pos_forall_mul_lt
    (K := 2 * Cp * M₀ * (1 + (f.m : ℝ) + m₂)) (by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N, hN⟩ := hpatch η hη
  have hR : 0 ≤ R := by linarith [h₁.1]
  filter_upwards [tendsto_neckLength.eventually_ge_atTop (max N (max (2 * R + 2) (4 * |r|)))]
    with T hT
  simp only [max_le_iff] at hT
  obtain ⟨hTN, hTR, hTr⟩ := hT
  have hT4 : (4 : ℝ) < T := T.2
  have hr2 : r < (T : ℝ) / 2 := by linarith [le_abs_self r, abs_nonneg r]
  set P := trianglePatching d T
  set e₁ : Fin f.m → TriangleE d := fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩
  have hb₁ := isBlock_trianglePatching_first (T := T) (e := e₁)
    (fun j => (hf0 j).mono fun y hy h => hy (by linarith [le_abs_self y.2]))
    (fun i => (hx i).1) (fun i => by linarith [(hx i).2, le_abs_self (x i).2]) p hη.le
  have hfr : ∀ V ≥ V₀, IsRectangleFraming
      (neckBorder T e₁ (v V) ℓ₁
        (fun i => (q i).comp (pointEval two_lt_four four_ne_top (z V i))) f.M M)
      (rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ (outgoingField S₂ S' V))) :=
    fun V hV => by
      obtain ⟨A, hA, hAn⟩ := hinv V hV
      have hB := (hpot V hV).2 T hTR
      exact isFraming_insertedBlocks (X := TriangleW d) (X' := TriangleW d)
        (W := RectangleW d (neckHeight_le T)) (Y := TriangleE d) (Y' := TriangleE d)
        (E := RectangleE d (2 * (T : ℝ))) (P := P) (M := f.M) (M' := M)
        (hN T hTN V (hR.trans (hV₀.trans hV)) (hpot V hV).1 hB)
        (hB.isFredholm_index (isGenericEnds_vec ha hb hc he') (neckHeight_le T)).1 hb₁
        (isBlock_trianglePatching_second (T := T)
          (fun j => (hv V hV j).mono fun y hy h => hy (by linarith))
          (fun i => (hz V hV i).1) (fun i => by linarith [(hz V hV i).2]) q hη.le)
        q₁ A hq₁ hA (M₀ := M₀) (le_add_of_nonneg_right (abs_nonneg C))
        ((hAn.trans (le_abs_self C)).trans
          (le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg _))) hη.le
        (hsmall η le_rfl).le
  intro V hV
  refine ⟨hfr V hV, ?_⟩
  set W : ℝ → ℝ := fun τ => (1 - τ) * V₀ + τ * V with hW
  have hWc : Continuous W := by fun_prop
  have hWm : MapsTo W (Icc 0 1) (Ici V₀) := fun τ hτ => by
    simp only [mem_Ici, W]
    nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hV)]
  have hψc : ∀ j, ContinuousOn (fun τ => Fin.append (fun j => P.cutE (e₁ j))
      (fun j => P.cutE' (v (W τ) j)) j) (Icc 0 1) := fun j => by
    induction j using Fin.addCases with
    | left j => exact continuousOn_const.congr fun τ _ => Fin.append_left _ _ j
    | right j =>
      exact (P.cutE'.continuous.comp_continuousOn
        ((hvc j).comp hWc.continuousOn hWm)).congr fun τ _ => Fin.append_right _ _ j
  have hℓc : ∀ i, ContinuousOn (fun τ => Fin.append (fun i => (ℓ₁ i).comp P.resW)
      (fun i => ((q i).comp (pointEval two_lt_four four_ne_top (z (W τ) i))).comp P.resW') i)
      (Icc 0 1) := fun i => by
    induction i using Fin.addCases with
    | left i => exact continuousOn_const.congr fun τ _ => Fin.append_left _ _ i
    | right i =>
      exact (continuousOn_form_comp P.resW'
        ((hzc i).comp hWc.continuousOn hWm)).congr fun τ _ => Fin.append_right _ _ i
  have key := sgn_eq_of_moving_framings (hr' T) (isGenericEnds_vec ha hb hc he')
    (B := fun τ => gluedPotential T S₁ (outgoingField S₂ S' (W τ)))
    (fun τ hτ => (hpot _ (hWm hτ)).2 T hTR)
    (continuousOn_rectangleModelMap_outerStrip h₂ hS' h' hWc.continuousOn
      (fun τ hτ => hV₀.trans (hWm hτ)) fun τ hτ => (hpot _ (hWm hτ)).2 T hTR)
    (ψ := fun τ => Fin.append (fun j => P.cutE (e₁ j)) fun j => P.cutE' (v (W τ) j))
    (Q := fun τ w => Fin.append (fun i => ℓ₁ i (P.resW w))
      fun i => ((q i).comp (pointEval two_lt_four four_ne_top (z (W τ) i))) (P.resW' w))
    (ℓ := fun τ => Fin.append (fun i => (ℓ₁ i).comp P.resW)
      fun i => ((q i).comp (pointEval two_lt_four four_ne_top (z (W τ) i))).comp P.resW')
    (M := (neckBorder T e₁ (v V₀) ℓ₁
      (fun i => (q i).comp (pointEval two_lt_four four_ne_top (z V₀ i))) f.M M).M)
    (fun τ hτ => hfr _ (hWm hτ))
    (fun τ i w => by induction i using Fin.addCases <;> simp)
    hψc hℓc
  simp only [W, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero] at key
  exact key

end FloerTheory.RectangleSigns

end
