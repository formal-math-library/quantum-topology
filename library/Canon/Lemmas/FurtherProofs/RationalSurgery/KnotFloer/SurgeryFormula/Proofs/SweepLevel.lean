/-
The homotopy of one label from the three moves of a sweep.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepJumps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepComposite

/-!
# A sweep at one label

The points beside a cut of the second curve are the points of the labels, and the first two moves
are read at the one of them that lies across the curve from `z`, so their multiplicity there is
that at `z` moved by the label.  The triangles of the number `t` at the corner of the residue `r`
have one label on each generator, the jump of `t` moved by `N` times the windows from that of `r`
to the cut.  At the corner of the next residue those of `t + N` have this label less that of the
last product.  So below `N₀` the composite of the moves after the counts at `z` of the number `t` is
homotopic to the counts at `w` of `t + N`; the first two moves are composed under a bound that
leaves room for the finitely many labels.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_sweep_null`: the map and the homotopies.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
  FloerAnalysis.Weighted FurtherProofs.RationalSurgery.FloerAnalysis.Weighted
  FloerAnalysis.FlavourLevels
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)
open FloerAnalysis.Degeneration (Gen Disc exponent exponentOf exponentOf_eq)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The exponent of a unique non-negative multiplicity. -/
private theorem exponentOf_cast_eq_iff {l : ℕ} {P : Fin l → ℤ → Prop} {r : Fin l} {f : ℤ}
    (h : ∀ k, P r k ↔ k = f) (h0 : 0 ≤ f) (j : ℤ) : (exponentOf P r : ℤ) = j ↔ P r j := by
  rw [exponentOf, Finsupp.equivFunOnFinite_symm_apply_apply,
    show Classical.epsilon (P r) = f from (h _).1 (Classical.epsilon_spec ⟨f, (h f).2 rfl⟩),
    Int.toNat_of_nonneg h0, h]
  exact eq_comm

/-- **A coefficient at a label is a number of curves.** -/
private theorem natCard_eq_twistedCoeff {N : ℕ} {T : Type*} {g : T → Fin 3 →₀ ℕ} {P : T → Prop}
    (hf : (support fun t => weight (baseValue N) (g t)).Finite) {n : ℤ} (hn : n < N) {J : ℤ}
    (h : ∀ t, P t ↔ (g t 0 : ℤ) = n ∧ (g t 2 : ℤ) - (g t 1 : ℤ) = J) :
    (Nat.card {t // P t} : ZMod 2) =
      twistedCoeff N n (J : ZMod 0) (∑ᶠ t, weight (twistedValue N 0) (g t)) :=
  (congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight h))).trans (twistedCoeff_finsum
    (finite_support_of_values
      (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep 0)) hf) hn J).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {w : Fin 3 → S} {N₀ m : ℕ}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Discs of label zero are counted by their multiplicity at the first point. -/
theorem coefficientsAt_middleDifferential (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hfin : ∀ x y, (support (discWeight (baseValue N₀) α β w J (x := x) (y := y))).Finite)
    (hnn : ∀ x y (u : Disc α β J x y) r k,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (w r) u.1.1 k → 0 ≤ k)
    (h₁ : ∀ x y (u : Disc α β J x y), exponent α β w u.1.1 1 = exponent α β w u.1.1 2)
    (h₀ : w 0 ∉ circleSet α ∪ circleSet β) (x y : Gen α β) {n : ℤ} (hn : n < N₀) :
    coefficientsAt (middleDifferential N₀ m α β w J) x y n =
      (Nat.card {u : Disc α β J x y //
        IsClassMultiplicity (range ∘ α) (range ∘ β) (w 0) u.1.1 n} : ZMod 2) := by
  simp only [coefficientsAt, middleDifferential, Matrix.of_apply, Weighted.discSum, discWeight]
  rw [twistedCoeff_finsum (finite_support_of_values
    (fun _ => weight_labelledValue_eq_zero (baseValue N₀) (labelStep m)) (hfin x y)) hn]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_))
  obtain ⟨f, -, -, -, hf⟩ := Plus.exists_discDomain hα hβ u.1.1
  rw [h₁ x y u, sub_self, eq_self_iff_true, and_true]
  exact exponentOf_cast_eq_iff (P := fun r k => IsClassMultiplicity _ _ (w r) u.1.1 k)
    (hf _ (fun h => h₀ (Or.inl h)) fun h => h₀ (Or.inr h))
    (hnn x y u 0 _ ((hf _ (fun h => h₀ (Or.inl h)) (fun h => h₀ (Or.inr h)) _).2 rfl)) n

/-- The exponent of a disc at a point off the circles is its multiplicity there. -/
private theorem exponent_eq_iff (hα : IsCurveFamily α) (hβ : IsCurveFamily β) {x y : Gen α β}
    (φ : Degeneration.Cls α β x y) {s : Fin 3} (hs : w s ∉ circleSet α ∪ circleSet β)
    (hnn : ∀ k, IsClassMultiplicity (range ∘ α) (range ∘ β) (w s) φ k → 0 ≤ k) (k : ℤ) :
    (exponent α β w φ s : ℤ) = k ↔ IsClassMultiplicity (range ∘ α) (range ∘ β) (w s) φ k := by
  obtain ⟨f, -, -, -, hf⟩ := Plus.exists_discDomain hα hβ φ
  have h := hf (w s) (fun h => hs (Or.inl h)) fun h => hs (Or.inr h)
  exact exponentOf_cast_eq_iff (P := fun r k => IsClassMultiplicity _ _ (w r) φ k) h
    (hnn _ ((h _).2 rfl)) k

/-- The exponent of a triangle at a point off the circles is its multiplicity there. -/
private theorem triangleExponent_eq_iff (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x.1 y.1 v.1)
    {s : Fin 3} (hs : w s ∉ circleSet α ∪ circleSet β ∪ circleSet γ)
    (hnn : ∀ k, IsTriangleMultiplicity (w s) ψ k → 0 ≤ k) (k : ℤ) :
    (triangleExponent α β γ w ψ s : ℤ) = k ↔ IsTriangleMultiplicity (w s) ψ k := by
  obtain ⟨f, -, hf⟩ := Plus.exists_triangleDomain hα hβ hγ ψ
  have h := hf (w s) (fun h => hs (Or.inl (Or.inl h))) (fun h => hs (Or.inl (Or.inr h)))
    fun h => hs (Or.inr h)
  exact exponentOf_cast_eq_iff (P := fun r k => IsTriangleMultiplicity (w r) ψ k) h
    (hnn _ ((h _).2 rfl)) k

section Coefficients

variable {Ja : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The number of the discs of a multiplicity and a label as a coefficient. -/
private theorem natCard_eq_discCoeff {x y : Gen α β} {P : Disc α β Ja x y → Prop}
    (hf : (support (discWeight (baseValue N₀) α β w Ja (x := x) (y := y))).Finite) {n : ℤ}
    (hn : n < N₀) {l : ZMod 0} {J : ℤ} (hl : labelShift l = J)
    (h : ∀ t : Disc α β Ja x y, P t ↔ (exponent α β w t.1.1 0 : ℤ) = n ∧
      (exponent α β w t.1.1 2 : ℤ) - (exponent α β w t.1.1 1 : ℤ) = J) :
    (Nat.card {t // P t} : ZMod 2) =
      twistedCoeff N₀ n l (middleDifferential N₀ 0 α β w Ja x y) := by
  subst hl
  simp only [middleDifferential, Matrix.of_apply, Weighted.discSum, discWeight]
  exact natCard_eq_twistedCoeff hf hn h

/-- The number of the triangles of a multiplicity and a label as a coefficient. -/
private theorem natCard_eq_cornerCoeff {x : Gen α β} {θ : Gen β γ} {v : Gen α γ}
    {P : Weighted.Triangle α β γ K x θ v → Prop}
    (hf : (support (triangleWeight (baseValue N₀) α β γ w K (x := x) (y := θ) (v := v))).Finite)
    {n : ℤ} (hn : n < N₀) {l : ZMod 0} {J : ℤ} (hl : labelShift l = J)
    (h : ∀ t : Weighted.Triangle α β γ K x θ v,
      P t ↔ (triangleExponent α β γ w t.1.1 0 : ℤ) = n ∧
        (triangleExponent α β γ w t.1.1 2 : ℤ) - (triangleExponent α β γ w t.1.1 1 : ℤ) = J) :
    (Nat.card {t // P t} : ZMod 2) =
      twistedCoeff N₀ n l (secondCornerMap N₀ 0 α β γ w K θ x v) := by
  subst hl
  simp only [secondCornerMap, Matrix.of_apply, Weighted.triangleSum, triangleWeight]
  exact natCard_eq_twistedCoeff hf hn h

end Coefficients

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φ : Fin t₀ → E3 → Y} {ι : S → Y} {F : WindingFrame S (t₀ + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {δ : Circle → S}
  {Hb : Fin (t₀ + 1) → ℝ → ℝ} {M : Fin (t₀ + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
  {a : ℕ} {β₁ β₂ : Fin (t₀ + 1) → Circle → S}
  {Ja Ja₀ Ja₁ Ja₂ Ja₃ J₀ J₁ J₂ J₀₁ J₁₂ J₂₃ : ℝ → ∀ x : SymmetricProductSpace S (t₀ + 1),
    TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
  {K₀ K₁ K₂ K₃ T₁ T₂ T₃ P₁ P₂ P₃ : ℂ → ∀ x : SymmetricProductSpace S (t₀ + 1),
    TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}

omit [RiemannSurface S] [Nonempty S] in
/-- A number moved by `N` times a multiple of `q` has its jump moved. -/
private theorem hasSweepJump_add_mul {x : SymmetricProductSpace S (t₀ + 1)} {x₀ : ℝ} {i : ℤ}
    (E J k : ℤ) : HasSweepJump F δ M Hw q N x₀ i x (E + N * q * k) J ↔
      HasSweepJump F δ M Hw q N x₀ i x E (J + k) := by
  unfold HasSweepJump
  push_cast
  constructor <;> intro h <;> linear_combination h

section Labels

variable (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L δ)
  {G : ℝ × ℝ → S} (hG : IsBand G) (hGδ : ∀ y, δ (Circle.exp y) = G (y, 0))
  (hmid : IsMiddleCluster F q a ε b L) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a₀ (a₀ + 2 * π))
  (hM : F.IsBandLifts Hb M) (hHw : IsFractionalLift F a₀ δ₀ q N ε b L δ (M F.μ) R Hw)
  (hpos : IsPositiveAt G 0) {i : ℤ}
  (hcut : δ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower) {ρ : ℝ} (hρ : 0 < ρ)
  (hseg : ∀ s : ℝ, |s| ≤ ρ → s ≠ 0 → G (cutPosition x₀ q i, s) ∉
    circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ))
  {p : Fin 3 → S} (hp₁ : p 1 = G (cutPosition x₀ q i, -ρ))
  (hp₂ : p 2 = G (cutPosition x₀ q i, ρ)) {Q : Set S} (hQ : IsPreconnected Q)
  (hQm : G (cutPosition x₀ q i, -ρ) ∈ Q)

include D hG hGδ hM hHw hpos hcut hρ hseg hp₁ hp₂ hQ hQm

/-- The exponents of a disc of the second family: at a point joined to the lower side of the cut
it is that there, and the label is the jump. -/
private theorem exists_disc_label (hQw : p 0 ∈ Q)
    (hQoff : Q ⊆ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))ᶜ) {x x'}
    (u : Disc F.lower (fractionalFamily F δ) Ja x x')
    (hnn : ∀ r k, IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) (p r)
      u.1.1 k → 0 ≤ k) :
    ∃ J : ℤ, (exponent F.lower (fractionalFamily F δ) p u.1.1 2 : ℤ) -
        exponent F.lower (fractionalFamily F δ) p u.1.1 1 = J ∧
      (exponent F.lower (fractionalFamily F δ) p u.1.1 1 : ℤ) =
        exponent F.lower (fractionalFamily F δ) p u.1.1 0 ∧
      (∀ n : ℤ, IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) (p 0) u.1.1 n ↔
        (exponent F.lower (fractionalFamily F δ) p u.1.1 0 : ℤ) = n) ∧
      ∀ E J', HasSweepJump F δ M Hw q N x₀ i x.1 E (J' + J) ↔
        HasSweepJump F δ M Hw q N x₀ i x'.1 E J' := by
  obtain ⟨J, hJ, htr⟩ := D.exists_jump_disc hG hGδ hM hHw hpos hcut hρ hseg hp₁ hp₂ u.1.1 hnn
  have hl := F.isCurveFamily_lower
  have hfam := D.isCurveFamily_family
  have h0 := exponent_eq_iff (w := p) hl hfam u.1.1 (hQoff hQw) (hnn 0)
  have h1 := exponent_eq_iff (w := p) hl hfam u.1.1 (s := 1)
    (by rw [hp₁]; exact hQoff hQm) (hnn 1)
  refine ⟨J, hJ, (h1 _).2 ?_, fun n => (h0 n).symm, htr⟩
  rw [hp₁]
  exact (isClassMultiplicity_iff_of_isPreconnected hl hfam hQ hQoff hQw hQm u.1.1 _).1
    ((h0 _).1 rfl)

include hmid hx₀

/-- The multiplicities at `z` and `w` and the label of a triangle at a residue. -/
private theorem exists_triangle_label (hQz : F.zPoint ∈ Q)
    (hQoff : Q ⊆ (circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core)ᶜ)
    (hp₀ : p 0 = F.wPoint ∨ p 0 = G (cutPosition x₀ q i, ρ)) {s : Fin q}
    {θ : Gen (fractionalFamily F δ) F.core}
    (hθ : torusParam (fractionalFamily F δ) θ.1 F.μ = strandParam a₀ δ₀ q N (q * a + (s : ℕ)) 0)
    {x : Gen F.lower (fractionalFamily F δ)} {v : Gen F.lower F.core}
    (u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core K₀ x θ v)
    (hnn : ∀ r k, IsTriangleMultiplicity (p r) u.1.1 k → 0 ≤ k) :
    ∃ iz iw J : ℤ, (∀ k, IsTriangleMultiplicity F.zPoint u.1.1 k ↔ k = iz) ∧
      (∀ k, IsTriangleMultiplicity F.wPoint u.1.1 k ↔ k = iw) ∧
      (triangleExponent F.lower (fractionalFamily F δ) F.core p u.1.1 1 : ℤ) = iz ∧
      (triangleExponent F.lower (fractionalFamily F δ) F.core p u.1.1 2 : ℤ) -
        triangleExponent F.lower (fractionalFamily F δ) F.core p u.1.1 1 = J ∧
      (∀ k : ℤ, (triangleExponent F.lower (fractionalFamily F δ) F.core p u.1.1 0 : ℤ) = k ↔
        IsTriangleMultiplicity (p 0) u.1.1 k) ∧
      HasSweepJump F δ M Hw q N x₀ i x.1
        (q * (iz - iw + F.coreGrading Hb v.1 + a) + (s : ℕ) + N * sweepOffset q N i (s : ℕ)) J := by
  have hl := F.isCurveFamily_lower
  have hfam := D.isCurveFamily_family
  have hcore := F.isCurveFamily_core
  obtain ⟨f, -, hf⟩ := Plus.exists_triangleDomain hl hfam hcore u.1.1
  have hp := fun {P : S} (hP : P ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core) =>
    hf P (fun h => hP (Or.inl (Or.inl h))) (fun h => hP (Or.inl (Or.inr h)))
      fun h => hP (Or.inr h)
  have hw : F.wPoint ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core :=
    D.point_notMem (x := -(1 / 4)) (by norm_num) (by norm_num)
      fun j => hmid.radius_ne D.strands.pos j (by norm_num)
  obtain ⟨J, hJ, hJ'⟩ := D.exists_jump_triangle hG hGδ hmid hx₀ hM hHw hpos hcut hρ hseg hp₁ hp₂
    ⟨Int.natCast_nonneg _, by exact_mod_cast s.2⟩ hθ u.1.1 hnn
    ((hp (hQoff hQz) _).2 rfl) ((hp hw _).2 rfl)
  have h0 : p 0 ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core := by
    rcases hp₀ with e | e <;> rw [e]
    · exact hw
    · intro h
      exact hseg ρ (abs_of_pos hρ).le hρ.ne' (by simp only [mem_union] at h ⊢; tauto)
  refine ⟨_, _, J, hp (hQoff hQz), hp hw, ?_, hJ,
    fun k => triangleExponent_eq_iff hl hfam hcore u.1.1 h0 (hnn 0) k, hJ'⟩
  rw [triangleExponent_eq_iff hl hfam hcore u.1.1 (s := 1) (by rw [hp₁]; exact hQoff hQm) (hnn 1),
    hp₁]
  exact (isTriangleMultiplicity_iff_of_isPreconnected hl hfam hcore hQ hQoff hQz hQm u.1.1 _).1
    ((hp (hQoff hQz) _).2 rfl)

end Labels

/-- The exponents of a triangle at two points in one region. -/
private theorem triangleExponent_eq_of_isPreconnected (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) {x : Gen α β} {y : Gen β γ} {v : Gen α γ}
    (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x.1 y.1 v.1)
    {T : Set S} (hT : IsPreconnected T) (hTC : T ⊆ (circleSet α ∪ circleSet β ∪ circleSet γ)ᶜ)
    {r s : Fin 3} (hr : w r ∈ T) (hs : w s ∈ T) :
    triangleExponent α β γ w ψ r = triangleExponent α β γ w ψ s := by
  simp only [triangleExponent, exponentOf, Finsupp.equivFunOnFinite_symm_apply_apply]
  exact congrArg (fun P : ℤ → Prop => (Classical.epsilon P).toNat) (funext fun i => propext
    (isTriangleMultiplicity_iff_of_isPreconnected hα hβ hγ hT hTC hr hs ψ i))

/-- **A sweep at one label.**  For a sweep whose first two moves are read across a cut from `z` and
the third at `w`, with the labels beside the cut, there are counts between the copies, below `N₀`
carried by triangles of the moves, that commute there and on each class a homotopy from these
after the counts at `z` of the number `t` at the corner of a residue to the counts at `w` of the
number `t + N` at the corner of the residue one window further on. -/
theorem IsFractionalSystem.exists_sweep_null
    (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L δ) (hN : N ≠ 0)
    (hmid : IsMiddleCluster F q a ε b L) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a₀ (a₀ + 2 * π))
    (hM : F.IsBandLifts Hb M) (hHw : IsFractionalLift F a₀ δ₀ q N ε b L δ (M F.μ) R Hw)
    {G : ℝ × ℝ → S} (hG : IsBand G) (hGδ : ∀ y, δ (Circle.exp y) = G (y, 0))
    (hpos : IsPositiveAt G 0) {i : ℤ}
    (hcut : δ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower) {ρ : ℝ} (hρ : 0 < ρ)
    (hseg : ∀ s : ℝ, |s| ≤ ρ → s ≠ 0 → G (cutPosition x₀ q i, s) ∉
      circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ))
    (hside : ∀ s : ℝ, |s| ≤ ρ → G (cutPosition x₀ q i, s) ∉ circleSet β₁ ∪ circleSet β₂)
    (hzw : ∀ s : ℝ, |s| ≤ 1 / 4 → F.band F.μ (F.s₀, s) ∉ circleSet β₂)
    {Q : Set S} (hQ : IsPreconnected Q) (hQz : F.zPoint ∈ Q)
    (hQm : G (cutPosition x₀ q i, -ρ) ∈ Q)
    (hQoff : Q ⊆ (circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core ∪
      circleSet β₁ ∪ circleSet β₂)ᶜ)
    {r r' : Fin q} {ℓ : ZMod 0}
    (hℓ : sweepOffset q N i (r' : ℕ) + 1 = sweepOffset q N i (r : ℕ) + q * labelShift ℓ)
    {θ θ' : Gen (fractionalFamily F δ) F.core}
    (hθ : torusParam (fractionalFamily F δ) θ.1 F.μ = strandParam a₀ δ₀ q N (q * a + (r : ℕ)) 0)
    (hθ' : torusParam (fractionalFamily F δ) θ'.1 F.μ = strandParam a₀ δ₀ q N (q * a + (r' : ℕ)) 0)
    {y₁ : Gen (fractionalFamily F δ) β₁} {y₂ : Gen (fractionalFamily F δ) β₂}
    {τ₁ : Gen F.core β₁} {τ₂ : Gen β₁ β₂} {τ₃ : Gen β₂ F.core}
    [Fintype (Gen F.lower (fractionalFamily F δ))] [Fintype (Gen F.lower F.core)]
    [Fintype (Gen F.lower β₁)] [Fintype (Gen F.lower β₂)] [Fintype (Gen F.core β₁)]
    [Fintype (Gen β₁ β₂)] [Fintype (Gen β₂ F.core)] [Fintype (Gen (fractionalFamily F δ) F.core)]
    [Fintype (Gen (fractionalFamily F δ) β₁)] [Fintype (Gen (fractionalFamily F δ) β₂)]
    (h : SweepInputs N₀ 0 F.lower (fractionalFamily F δ) F.core β₁ β₂ F.core
      ![G (cutPosition x₀ q i, ρ), G (cutPosition x₀ q i, -ρ), G (cutPosition x₀ q i, ρ)]
      ![F.wPoint, G (cutPosition x₀ q i, -ρ), G (cutPosition x₀ q i, ρ)]
      Ja Ja₀ Ja₁ Ja₂ Ja₃ J₀ J₁ J₂ J₀₁ J₁₂ J₂₃ K₀ K₁ K₂ K₃ T₁ T₂ T₃ P₁ P₂ P₃
      θ y₁ y₂ θ' τ₁ τ₂ τ₃ ℓ) :
    ∃ kz : Gen F.lower F.core → Gen F.lower F.core → ℤ → ZMod 2,
      (∀ x y n, n < 0 → kz x y n = 0) ∧
      (∀ x v, ∀ n < (N₀ : ℤ), kz x v n ≠ 0 → ∃ (v₁ : Gen F.lower β₁) (v₂ : Gen F.lower β₂)
        (u₁ : Weighted.Triangle F.lower F.core β₁ T₁ x τ₁ v₁)
        (u₂ : Weighted.Triangle F.lower β₁ β₂ T₂ v₁ τ₂ v₂)
        (u₃ : Weighted.Triangle F.lower β₂ F.core T₃ v₂ τ₃ v) (n₁ n₂ n₃ : ℤ),
        IsTriangleMultiplicity F.zPoint u₁.1.1 n₁ ∧ IsTriangleMultiplicity F.zPoint u₂.1.1 n₂ ∧
          IsTriangleMultiplicity F.wPoint u₃.1.1 n₃ ∧ n₁ + n₂ + n₃ = n) ∧
      ∀ (c₀ c₀' : Gen F.lower F.core → Gen F.lower F.core → ℤ → ZMod 2),
      (∀ x y, ∀ n < (N₀ : ℤ), c₀ x y n = (Nat.card {u : Disc F.lower F.core Ja₃ x y //
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.wPoint u.1.1 n} : ZMod 2)) →
      (∀ x y, ∀ n < (N₀ : ℤ), c₀' x y n = (Nat.card {u : Disc F.lower F.core Ja₀ x y //
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.zPoint u.1.1 n} : ZMod 2)) →
      (∀ x y, ∀ n < (N₀ : ℤ), convolve c₀' kz x y n = convolve kz c₀ x y n) ∧
      ∀ (lab : Gen F.lower (fractionalFamily F δ) → ℤ)
        (cb : Gen F.lower (fractionalFamily F δ) → Gen F.lower (fractionalFamily F δ) → ℤ → ZMod 2)
        (fz fh : Gen F.lower (fractionalFamily F δ) → Gen F.lower F.core → ℤ → ZMod 2) (t : ℤ),
      (∀ x x', ∀ n < (N₀ : ℤ), cb x x' n =
        (Nat.card {u : Disc F.lower (fractionalFamily F δ) Ja x x' //
          IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) F.wPoint u.1.1 n} :
            ZMod 2)) →
      (∀ x x', ∀ n < (N₀ : ℤ), cb x x' n ≠ 0 → lab x = lab x') →
      (∀ x v, lab x = t → ∀ j < (N₀ : ℤ), fz x v j =
        (Nat.card {u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core K₀ x θ v //
          IsTriangleMultiplicity F.zPoint u.1.1 j ∧ ∃ k, IsTriangleMultiplicity F.wPoint u.1.1 k ∧
            q * (j - k + F.coreGrading Hb v.1 + a) + (r : ℕ) = t} : ZMod 2)) →
      (∀ x v, lab x = t → ∀ j < (N₀ : ℤ), fh x v j =
        (Nat.card {u : Weighted.Triangle F.lower (fractionalFamily F δ) F.core K₃ x θ' v //
          IsTriangleMultiplicity F.wPoint u.1.1 j ∧ ∃ k, IsTriangleMultiplicity F.zPoint u.1.1 k ∧
            q * (k - j + F.coreGrading Hb v.1 + a) + (r' : ℕ) = t + N} : ZMod 2)) →
      ∃ H : {x // lab x = t} → Gen F.lower F.core → ℤ → ZMod 2, (∀ x v n, n < 0 → H x v n = 0) ∧
        ∀ (x : {x // lab x = t}) v, ∀ n < (N₀ : ℤ),
          convolve (fun x : {x // lab x = t} => fz x) kz x v n + fh x v n =
            convolve (fun x x' : {x // lab x = t} => cb x x') H x v n + convolve H c₀ x v n := by
  classical
  set y := cutPosition x₀ q i with hy
  set wz : Fin 3 → S := ![G (y, ρ), G (y, -ρ), G (y, ρ)] with hwz
  set ww : Fin 3 → S := ![F.wPoint, G (y, -ρ), G (y, ρ)] with hww
  have hl := F.isCurveFamily_lower
  have hfam := D.isCurveFamily_family
  have hcore := F.isCurveFamily_core
  have hq := D.strands.pos
  have hβ₁ := (h.second N₀).family
  have hβ₂ := h.third.family
  -- the segments and their unions
  set P : Set S := (fun s => G (y, s)) '' Icc (-ρ) ρ with hP
  have hPc : IsPreconnected P := isPreconnected_Icc.image _
    (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hPm : G (y, -ρ) ∈ P := ⟨-ρ, ⟨le_rfl, by linarith⟩, rfl⟩
  have hPp : G (y, ρ) ∈ P := ⟨ρ, ⟨by linarith, le_rfl⟩, rfl⟩
  have hPoff : P ⊆ (circleSet F.lower ∪ circleSet F.core ∪ circleSet β₁ ∪ circleSet β₂)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ h
    have hs' := abs_le.2 hs
    rcases h with ((h | h) | h) | h
    · rcases eq_or_ne s 0 with rfl | hne
      · exact hcut (by rwa [hGδ])
      · exact hseg s hs' hne (Or.inl (Or.inl h))
    · rcases eq_or_ne s 0 with rfl | hne
      · exact D.cut_notMem_core hx₀ i (by rwa [hGδ])
      · exact hseg s hs' hne (Or.inl (Or.inr h))
    · exact hside s hs' (Or.inl h)
    · exact hside s hs' (Or.inr h)
  set Z : Set S := (fun s => F.band F.μ (F.s₀, s)) '' Icc (-(1 / 4)) (1 / 4) with hZ
  have hZc : IsPreconnected Z := isPreconnected_Icc.image _
    ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hZz : F.zPoint ∈ Z := ⟨1 / 4, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hZw : F.wPoint ∈ Z := ⟨-(1 / 4), ⟨le_rfl, by norm_num⟩, rfl⟩
  have hZoff : Z ⊆ (circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪ circleSet β₂)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ h
    have hs' := abs_le.2 hs
    rcases h with (h | h) | h
    · exact F.notMem_lower (hs'.trans_lt (by norm_num)) h
    · exact D.segment_notMem hs' (fun j => hmid.radius_ne hq j hs') h
    · exact hzw s hs' h
  -- from `z` across the cut
  have hQP : IsPreconnected (Q ∪ P) := IsPreconnected.union _ hQm hPm hQ hPc
  have hQPoff : Q ∪ P ⊆ (circleSet F.lower ∪ circleSet F.core ∪ circleSet β₁ ∪ circleSet β₂)ᶜ :=
    union_subset (hQoff.trans (compl_subset_compl.2 fun _ hp => by
      simp only [mem_union] at hp ⊢; tauto))
      hPoff
  -- from `w` to `z` and on to the cut
  have hZQ : IsPreconnected (Z ∪ Q) := IsPreconnected.union _ hZz hQz hZc hQ
  have hZQoff : Z ∪ Q ⊆ (circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪ circleSet β₂)ᶜ :=
    union_subset hZoff
      (hQoff.trans (compl_subset_compl.2 fun _ hp => by
      simp only [mem_union] at hp ⊢; tauto))
  have hW : IsPreconnected (Z ∪ (Q ∪ P)) :=
    IsPreconnected.union _ hZz (Or.inl hQz) hZc hQP
  have hWoff : Z ∪ (Q ∪ P) ⊆ (circleSet F.lower ∪ circleSet β₂)ᶜ :=
    union_subset (hZoff.trans (compl_subset_compl.2 fun _ hp => by
      simp only [mem_union] at hp ⊢; tauto))
      (hQPoff.trans (compl_subset_compl.2 fun _ hp => by
      simp only [mem_union] at hp ⊢; tauto))
  have hw0 : F.wPoint ∉ circleSet F.lower ∪ circleSet F.core := fun h =>
    D.point_notMem (x := -(1 / 4)) (by norm_num) (by norm_num)
      (fun j => hmid.radius_ne hq j (by norm_num)) (h.imp_left Or.inl)
  have hside₀ : G (y, ρ) ∉ circleSet F.lower ∪ circleSet F.core := fun h =>
    hseg ρ (abs_of_pos hρ).le hρ.ne' (Or.inl h)
  -- the maps of the moves and the discs between have label zero
  have hT₁ : ∀ N' : ℕ, IsUntwisted (secondCornerMap N' 0 F.lower F.core β₁ wz T₁ τ₁) := fun N' =>
    isUntwisted_secondCornerMap hl hcore hβ₁ hPc
      (hPoff.trans (compl_subset_compl.2 subset_union_left)) hPm hPp
      fun x v => (h.first N').triangles.finite x τ₁ v
  have hT₂ : ∀ N' : ℕ, IsUntwisted (secondCornerMap N' 0 F.lower β₁ β₂ wz T₂ τ₂) := fun N' =>
    isUntwisted_secondCornerMap hl hβ₁ hβ₂ hPc
      (hPoff.trans (compl_subset_compl.2 fun _ hp => by
      simp only [mem_union] at hp ⊢; tauto))
      hPm hPp fun x v => (h.second N').triangles.finite x τ₂ v
  have hT₃ : IsUntwisted (secondCornerMap N₀ 0 F.lower β₂ F.core ww T₃ τ₃) :=
    isUntwisted_secondCornerMap hl hβ₂ hcore hPc
      (hPoff.trans (compl_subset_compl.2 fun _ hp => by
      simp only [mem_union] at hp ⊢; tauto))
      hPm hPp fun x v => h.third.triangles.finite x τ₃ v
  have hPcore : P ⊆ (circleSet F.lower ∪ circleSet F.core)ᶜ :=
    hPoff.trans (compl_subset_compl.2 (subset_union_left.trans subset_union_left))
  have hP₂ : P ⊆ (circleSet F.lower ∪ circleSet β₂)ᶜ :=
    hPoff.trans (compl_subset_compl.2 fun _ hp => by
      simp only [mem_union] at hp ⊢; tauto)
  have hE₂ : ∀ N' : ℕ, IsUntwisted (middleDifferential N' 0 F.lower β₂ wz Ja₂) := fun N' =>
    isUntwisted_middleDifferential (h.second N').triangles.finite_ac fun x y u =>
      discExponent_eq_of_isPreconnected hl hβ₂ hPc hP₂ hPm hPp u.1.1
  have hEw₂ : IsUntwisted (middleDifferential N₀ 0 F.lower β₂ ww Ja₂) :=
    isUntwisted_middleDifferential h.third.triangles.finite_ab fun x y u =>
      discExponent_eq_of_isPreconnected hl hβ₂ hPc hP₂ hPm hPp u.1.1
  have hEu₀ : IsUntwisted (middleDifferential N₀ 0 F.lower F.core wz Ja₀) :=
    isUntwisted_middleDifferential (h.first N₀).triangles.finite_ab fun x y u =>
      discExponent_eq_of_isPreconnected hl hcore hPc hPcore hPm hPp u.1.1
  have hEu₃ : IsUntwisted (middleDifferential N₀ 0 F.lower F.core ww Ja₃) :=
    isUntwisted_middleDifferential h.third.triangles.finite_ac fun x y u =>
      discExponent_eq_of_isPreconnected hl hcore hPc hPcore hPm hPp u.1.1
  have hE₀ := fun x y (n : ℤ) (hn : n < N₀) =>
    (coefficientsAt_middleDifferential (m := 0) hl hcore (w := wz) (J := Ja₀)
      (h.first N₀).triangles.finite_ab (h.first N₀).triangles.nonneg_ab
      (fun x y u => discExponent_eq_of_isPreconnected hl hcore hPc hPcore hPm hPp u.1.1)
      hside₀ x y hn).trans
    (congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun u =>
      isClassMultiplicity_iff_of_isPreconnected hl hcore hQP
        (hQPoff.trans (compl_subset_compl.2 (subset_union_left.trans subset_union_left)))
        (Or.inr hPp) (Or.inl hQz) u.1.1 n)))
  have hE₃ := coefficientsAt_middleDifferential (m := 0) hl hcore (w := ww) (J := Ja₃)
    h.third.triangles.finite_ac h.third.triangles.nonneg_ac
    (fun x y u => discExponent_eq_of_isPreconnected hl hcore hPc hPcore hPm hPp u.1.1)
    hw0
  -- the readings of the discs of the family between agree
  have hE : middleDifferential N₀ 0 F.lower β₂ wz Ja₂ =
      middleDifferential N₀ 0 F.lower β₂ ww Ja₂ :=
    middleDifferential_congr hl hβ₂ fun s => by
      fin_cases s
      exacts [Or.inr ⟨Z ∪ (Q ∪ P), hW, hWoff, Or.inr (Or.inr hPp), Or.inl hZw⟩, Or.inl rfl,
        Or.inl rfl]
  set Tm := sweepMap N₀ 0 F.lower F.core β₁ β₂ F.core wz ww T₁ T₂ T₃ τ₁ τ₂ τ₃
  have hTm : IsUntwisted Tm := isUntwisted_mul (isUntwisted_mul (hT₁ N₀) (hT₂ N₀)) hT₃
  refine ⟨coefficientsAt Tm, fun x y n hn => twistedCoeff_of_neg hn _ _,
    fun x v n hn hne => ?_, fun c₀ c₀' hc₀ hc₀' => ?_⟩
  · obtain ⟨v₁, v₂, u₁, u₂, u₃, n₁, n₂, n₃, h₁, h₂, h₃, e⟩ :=
      h.exists_triangles_of_coefficientsAt (hT₁ N₀) (hT₂ N₀) hn hne
    exact ⟨v₁, v₂, u₁, u₂, u₃, n₁, n₂, n₃,
      (isTriangleMultiplicity_iff_of_isPreconnected hl hcore hβ₁ hQP
        (hQPoff.trans (compl_subset_compl.2 subset_union_left)) (Or.inr hPp) (Or.inl hQz)
        u₁.1.1 n₁).1 h₁,
      (isTriangleMultiplicity_iff_of_isPreconnected hl hβ₁ hβ₂ hQP
        (hQPoff.trans (compl_subset_compl.2 fun _ hp => by
      simp only [mem_union] at hp ⊢; tauto))
        (Or.inr hPp) (Or.inl hQz) u₂.1.1 n₂).1 h₂, h₃, e⟩
  refine ⟨fun x z n hn => ?_, fun lab cb fz fh t hcb hlab hfz hfh => ?_⟩
  · have e := congrArg (fun M => twistedCoeff N₀ n 0 (M x z)) (h.comm hE)
    rw [← convolve_twistedCoeff_left hEu₀ _ 0 x z hn,
      ← convolve_twistedCoeff_right _ hEu₃ 0 x z hn] at e
    refine Eq.trans ?_ (e.trans ?_)
    · exact convolve_congr_of_nonneg
        (fun x v k _ hk => by rw [hc₀' x v k (hk.trans_lt hn), hE₀ x v k (hk.trans_lt hn)])
        (fun _ _ _ _ _ => rfl) x z
    · exact convolve_congr_of_nonneg (fun _ _ _ _ _ => rfl)
        (fun v z k _ hk => (hE₃ v z (hk.trans_lt hn)).trans (hc₀ v z k (hk.trans_lt hn)).symm) x z
  -- the labels and the bound
  set good : Gen F.lower (fractionalFamily F δ) → Prop := fun x =>
    ∃ J, HasSweepJump F δ M Hw q N x₀ i x.1 (t + N * sweepOffset q N i (r : ℕ)) J with hgood
  set jmp : Gen F.lower (fractionalFamily F δ) → ℤ := fun x =>
    if h : good x then h.choose else 0 with hjmp
  have hjump : ∀ {x}, good x → ∀ J, HasSweepJump F δ M Hw q N x₀ i x.1
      (t + N * sweepOffset q N i (r : ℕ)) J ↔ J = jmp x := fun {x} hx J => by
    have := hx.choose_spec
    simp only [jmp, dif_pos hx]
    exact ⟨fun h => h.unique hq hN this, fun h => h ▸ this⟩
  set N' : ℕ := N₀ + 2 * ∑ x, (jmp x).natAbs with hN'
  have hroom : ∀ x x' (n : ℤ), n < N₀ → n + jmp x < N' ∧ n + (jmp x - jmp x') < N' ∧
      N₀ + jmp x ≤ N' := fun x x' n hn => by
    have hle : ∀ x, (jmp x).natAbs ≤ ∑ x, (jmp x).natAbs := fun x =>
      Finset.single_le_sum (f := fun x => (jmp x).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    have h1 := hle x
    have h2 := hle x'
    omega
  -- the discs of the first pair
  have hZQ' : Z ∪ Q ⊆ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))ᶜ :=
    hZQoff.trans (compl_subset_compl.2 subset_union_left)
  have hdisc : ∀ x x' (u : Disc F.lower (fractionalFamily F δ) Ja x x'),
      (good x ↔ good x') ∧ (exponent F.lower (fractionalFamily F δ) ww u.1.1 1 : ℤ) =
          exponent F.lower (fractionalFamily F δ) ww u.1.1 0 ∧
      (∀ n : ℤ, IsClassMultiplicity (range ∘ F.lower) (range ∘ fractionalFamily F δ) F.wPoint
        u.1.1 n ↔ (exponent F.lower (fractionalFamily F δ) ww u.1.1 0 : ℤ) = n) ∧
      (good x → (exponent F.lower (fractionalFamily F δ) ww u.1.1 2 : ℤ) -
          exponent F.lower (fractionalFamily F δ) ww u.1.1 1 = jmp x - jmp x') := by
    intro x x' u
    obtain ⟨J, hJ, h10, h0, htr⟩ := exists_disc_label D hG hGδ hM hHw hpos hcut hρ hseg (p := ww)
      rfl rfl hZQ (Or.inr hQm) (Or.inl hZw) hZQ' u ((h.third.rectangles.discs_ab x x').2 u)
    have hiff : good x ↔ good x' := ⟨fun ⟨J', h'⟩ => ⟨J' - J, (htr _ _).1 (by simpa using h')⟩,
      fun ⟨J', h'⟩ => ⟨J' + J, (htr _ J').2 h'⟩⟩
    refine ⟨hiff, h10, h0, fun hx => ?_⟩
    have e : jmp x' + J = jmp x :=
      (hjump hx _).1 ((htr _ _).2 ((hjump (hiff.1 hx) _).2 rfl))
    omega
  have hDlab : ∀ {N'' : ℕ} {w' : Fin 3 → S}, w' 1 = ww 1 → w' 2 = ww 2 → ∀ x x' l,
      (support (discWeight (baseValue N'') F.lower (fractionalFamily F δ) w' Ja
        (x := x) (y := x'))).Finite → good x →
      (middleDifferential N'' 0 F.lower (fractionalFamily F δ) w' Ja x x').coeff l ≠ 0 →
      good x' ∧ l = (jmp x : ZMod 0) - (jmp x' : ZMod 0) := by
    intro N'' w' e1 e2 x x' l hfin hx hl'
    simp only [middleDifferential, Matrix.of_apply, Weighted.discSum, discWeight] at hl'
    have hu : ∀ e, weight (baseValue N'') e = 0 → weight (twistedValue N'' 0) e = 0 := fun _ =>
      weight_labelledValue_eq_zero _ _
    rw [coeff_finsum (finite_support_of_values hu hfin)] at hl'
    obtain ⟨u, hu'⟩ := not_forall.1 fun hz => hl' (finsum_eq_zero_of_forall_eq_zero hz)
    obtain ⟨hiff, -, -, hd⟩ := hdisc x x' u
    have he : ∀ s, w' s = ww s → exponent F.lower (fractionalFamily F δ) w' u.1.1 s =
        exponent F.lower (fractionalFamily F δ) ww u.1.1 s := fun s e => by
      simp [exponent, exponentOf, e]
    have hlab' : (exponent F.lower (fractionalFamily F δ) w' u.1.1 2 : ZMod 0) -
        exponent F.lower (fractionalFamily F δ) w' u.1.1 1 =
          (jmp x : ZMod 0) - (jmp x' : ZMod 0) := by
      rw [he 2 e2, he 1 e1]
      exact hd hx
    rw [weight_twistedValue, AddMonoidAlgebra.coeff_single, hlab'] at hu'
    exact ⟨hiff.1 hx, by_contra fun hne => hu' (Finsupp.single_eq_of_ne hne)⟩
  -- the triangles at a corner
  have hQ₀ : Q ⊆ (circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core)ᶜ :=
    hQoff.trans (compl_subset_compl.2 (subset_union_left.trans subset_union_left))
  have hnnz := fun x v u => ((h.first N').rectangles.triangles₁ x θ v).2 u
  have hnnw := fun x v u => (h.third.rectangles.triangles₄ x θ' v).2 u
  have hnext : t + N + N * sweepOffset q N i (r' : ℕ) =
      t + N * sweepOffset q N i (r : ℕ) + N * q * labelShift ℓ := by linear_combination N * hℓ
  set lz : Gen F.lower (fractionalFamily F δ) → ZMod 0 := fun x => (jmp x : ZMod 0) with hlz
  have hσ : ∀ x, labelShift (lz x) = jmp x := fun _ => rfl
  have hσ₂ : ∀ x x', labelShift (lz x - lz x') = jmp x - jmp x' := fun _ _ => rfl
  have hσℓ : ∀ x, labelShift (lz x - ℓ) = jmp x - labelShift ℓ := fun _ => rfl
  -- the exponents at the point across the cut are those at the cut
  have hdz : ∀ {x x'} (u : Disc F.lower (fractionalFamily F δ) Ja x x') (e : Fin 3 → Fin 3),
      (∀ s, wz s = ww (e s)) → ∀ s, exponent F.lower (fractionalFamily F δ) wz u.1.1 s =
        exponent F.lower (fractionalFamily F δ) ww u.1.1 (e s) := fun u e he s => by
    simp [exponent, exponentOf, he s]
  have htz : ∀ {x v} (u : Weighted.Triangle F.lower (fractionalFamily F δ) β₂ K₂ x y₂ v)
      (e : Fin 3 → Fin 3), (∀ s, wz s = ww (e s)) → ∀ s,
        triangleExponent F.lower (fractionalFamily F δ) β₂ wz u.1.1 s =
          triangleExponent F.lower (fractionalFamily F δ) β₂ ww u.1.1 (e s) := fun u e he s => by
    simp [triangleExponent, exponentOf, he s]
  have hzw₂ : ∀ s, wz s = ww (![2, 1, 2] s) := fun s => by fin_cases s <;> rfl
  have hc : ∀ x x', good x → ∀ n < (N₀ : ℤ), cb x x' n =
      twistedCoeff N' (n + labelShift (lz x - lz x')) (lz x - lz x')
        (middleDifferential N' 0 F.lower (fractionalFamily F δ) wz Ja x x') := by
    intro x x' hx n hn
    rw [hσ₂]
    refine (hcb x x' n hn).trans (natCard_eq_discCoeff ((h.first N').rectangles.discs_ab x x').1
      (hroom x x' n hn).2.1 (hσ₂ x x') fun u => ?_)
    obtain ⟨-, h10, h0, hd⟩ := hdisc x x' u
    have := hd hx
    rw [h0, hdz u _ hzw₂ 0, hdz u _ hzw₂ 1, hdz u _ hzw₂ 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    omega
  have hc' : ∀ x x', good x → ∀ n < (N₀ : ℤ), cb x x' n = twistedCoeff N₀ n (lz x - lz x')
      (middleDifferential N₀ 0 F.lower (fractionalFamily F δ) ww Ja x x') := by
    intro x x' hx n hn
    refine (hcb x x' n hn).trans (natCard_eq_discCoeff (h.third.rectangles.discs_ab x x').1 hn
      (hσ₂ x x') fun u => ?_)
    obtain ⟨-, -, h0, hd⟩ := hdisc x x' u
    rw [h0]
    exact ⟨fun e => ⟨e, hd hx⟩, And.left⟩
  have hgood' : ∀ x x', ¬ good x → good x' → ∀ n < (N₀ : ℤ), cb x x' n = 0 := by
    intro x x' hx hx' n hn
    have : IsEmpty (Disc F.lower (fractionalFamily F δ) Ja x x') :=
      ⟨fun u => hx ((hdisc x x' u).1.2 hx')⟩
    rw [hcb x x' n hn, Nat.card_of_isEmpty, Nat.cast_zero]
  have hf : ∀ x v, lab x = t → good x → ∀ n < (N₀ : ℤ), fz x v n =
      twistedCoeff N' (n + labelShift (lz x)) (lz x)
        (secondCornerMap N' 0 F.lower (fractionalFamily F δ) F.core wz K₀ θ x v) := by
    intro x v hxt hx n hn
    rw [hσ]
    refine (hfz x v hxt n hn).trans (natCard_eq_cornerCoeff
      ((h.first N').rectangles.triangles₁ x θ v).1 (hroom x x n hn).1 (hσ x) fun u => ?_)
    obtain ⟨iz, iw, J, hiz, hiw, h1, hJ, -, hJ'⟩ := exists_triangle_label D hG hGδ hmid hx₀ hM
      hHw hpos hcut hρ hseg (p := wz) rfl rfl hQ hQm hQz hQ₀ (Or.inr rfl) hθ u (hnnz x v u)
    have e02 : triangleExponent F.lower (fractionalFamily F δ) F.core wz u.1.1 0 =
        triangleExponent F.lower (fractionalFamily F δ) F.core wz u.1.1 2 := by
      simp [triangleExponent, exponentOf, hwz]
    rw [e02]
    constructor
    · rintro ⟨hj, k, hk, he⟩
      obtain rfl := (hiz n).1 hj
      obtain rfl := (hiw k).1 hk
      rw [he] at hJ'
      have := (hjump hx J).1 hJ'
      omega
    · rintro ⟨he, he'⟩
      obtain rfl : n = iz := by omega
      exact ⟨(hiz n).2 rfl, iw, (hiw iw).2 rfl,
        by linarith [hJ'.eq ((hjump hx J).2 (by omega))]⟩
  have hf₀ : ∀ x v, lab x = t → ¬ good x → ∀ n < (N₀ : ℤ), fz x v n = 0 := by
    intro x v hxt hx n hn
    rw [hfz x v hxt n hn, Nat.card_eq_zero.2 (Or.inl ?_), Nat.cast_zero]
    refine ⟨fun ⟨u, hm, k, hk, he⟩ => hx ?_⟩
    obtain ⟨iz, iw, J, hiz, hiw, -, -, -, hJ'⟩ := exists_triangle_label D hG hGδ hmid hx₀ hM
      hHw hpos hcut hρ hseg (p := wz) rfl rfl hQ hQm hQz hQ₀ (Or.inr rfl) hθ u (hnnz x v u)
    obtain rfl := (hiz n).1 hm
    obtain rfl := (hiw k).1 hk
    exact ⟨J, he ▸ hJ'⟩
  have hmid₂ : ∀ x v, good x → ∀ n < (N₀ : ℤ),
      twistedCoeff N₀ n (lz x)
          (secondCornerMap N₀ 0 F.lower (fractionalFamily F δ) β₂ ww K₂ y₂ x v) =
        twistedCoeff N' (n + labelShift (lz x)) (lz x)
          (secondCornerMap N' 0 F.lower (fractionalFamily F δ) β₂ wz K₂ y₂ x v) := by
    intro x v hx n hn
    rw [hσ]
    refine (natCard_eq_cornerCoeff (h.third.rectangles.triangles₁ x y₂ v).1 hn (hσ x)
      fun _ => Iff.rfl).symm.trans (natCard_eq_cornerCoeff
        ((h.second N').rectangles.triangles₄ x y₂ v).1 (hroom x x n hn).1 (hσ x) fun u => ?_)
    have h10 := triangleExponent_eq_of_isPreconnected (w := ww) hl hfam hβ₂ u.1.1 hZQ hZQoff
      (r := 1) (s := 0) (Or.inr hQm) (Or.inl hZw)
    rw [htz u _ hzw₂ 0, htz u _ hzw₂ 1, htz u _ hzw₂ 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    omega
  have hf' : ∀ x v, lab x = t → good x → ∀ n < (N₀ : ℤ), fh x v n =
      twistedCoeff N₀ n (lz x - ℓ)
        (secondCornerMap N₀ 0 F.lower (fractionalFamily F δ) F.core ww K₃ θ' x v) := by
    intro x v hxt hx n hn
    refine (hfh x v hxt n hn).trans (natCard_eq_cornerCoeff
      (h.third.rectangles.triangles₄ x θ' v).1 hn (hσℓ x) fun u => ?_)
    obtain ⟨iz, iw, J, hiz, hiw, -, hJ, h0, hJ'⟩ := exists_triangle_label D hG hGδ hmid hx₀ hM
      hHw hpos hcut hρ hseg (p := ww) rfl rfl hQ hQm hQz hQ₀ (Or.inl rfl) hθ' u (hnnw x v u)
    rw [h0, hJ]
    refine and_congr_right fun hm => ?_
    obtain rfl : n = iw := (hiw n).1 hm
    constructor
    · rintro ⟨k, hk, he⟩
      obtain rfl := (hiz k).1 hk
      rw [he, hnext, hasSweepJump_add_mul] at hJ'
      have := (hjump hx _).1 hJ'
      omega
    · intro he
      have h2 : HasSweepJump F δ M Hw q N x₀ i x.1
          (t + N + N * sweepOffset q N i (r' : ℕ)) J := by
        rw [hnext, hasSweepJump_add_mul]
        exact (hjump hx _).2 (by omega)
      exact ⟨iz, (hiz iz).2 rfl, by linarith [hJ'.eq h2]⟩
  have hf'₀ : ∀ x v, lab x = t → ¬ good x → ∀ n < (N₀ : ℤ), fh x v n = 0 := by
    intro x v hxt hx n hn
    rw [hfh x v hxt n hn, Nat.card_eq_zero.2 (Or.inl ?_), Nat.cast_zero]
    refine ⟨fun ⟨u, hm, k, hk, he⟩ => hx ?_⟩
    obtain ⟨iz, iw, J, hiz, hiw, -, -, -, hJ'⟩ := exists_triangle_label D hG hGδ hmid hx₀ hM
      hHw hpos hcut hρ hseg (p := ww) rfl rfl hQ hQm hQz hQ₀ (Or.inl rfl) hθ' u (hnnw x v u)
    obtain rfl := (hiz k).1 hk
    obtain rfl := (hiw n).1 hm
    rw [he, hnext, hasSweepJump_add_mul] at hJ'
    exact ⟨_, hJ'⟩
  have hroom' : ∀ x, lab x = t → good x → (N₀ : ℤ) + labelShift (lz x) ≤ N' := fun x _ _ => by
    rw [hσ]
    exact (hroom x x (N₀ - 1) (by omega)).2.2
  have hgrade : ∀ x x' l, good x →
      (middleDifferential N' 0 F.lower (fractionalFamily F δ) wz Ja x x').coeff l ≠ 0 →
      good x' ∧ l = lz x - lz x' := fun x x' l hx hl' =>
    @hDlab N' wz rfl rfl x x' l ((h.first N').rectangles.discs_ab x x').1 hx hl'
  have hgrade' : ∀ x x' l, good x →
      (middleDifferential N₀ 0 F.lower (fractionalFamily F δ) ww Ja x x').coeff l ≠ 0 →
      good x' ∧ l = lz x - lz x' := fun x x' l hx hl' =>
    @hDlab N₀ ww rfl rfl x x' l (h.third.rectangles.discs_ab x x').1 hx hl'
  have hclass : ∀ x x', lab x = t → ∀ n < (N₀ : ℤ), cb x x' n ≠ 0 → lab x' = t :=
    fun x x' hx n hn hne => (hlab x x' n hn hne).symm.trans hx
  have hN'' : N₀ ≤ N' := Nat.le_add_right _ _
  have hwz' : wz 0 = wz 2 := rfl
  obtain ⟨K, hK, hnull⟩ := h.exists_null (cls := fun x => lab x = t) (good := good) (l := lz)
    (c := cb) (f := fz) (f' := fh) hwz' hN'' hT₁ hT₂ hT₃ (hE₂ N') hEw₂ hEu₃ hE hroom' hgrade
    hgrade' (fun x x' _ => hc x x') (fun x x' _ => hc' x x') hgood' hclass
    hf hf₀ hmid₂ hf' hf'₀
  refine ⟨K, hK, fun x v n hn => ?_⟩
  have e₃ : convolve K (coefficientsAt (middleDifferential N₀ 0 F.lower F.core ww Ja₃)) x v n =
      convolve K c₀ x v n :=
    convolve_congr_of_nonneg (fun _ _ _ _ _ => rfl)
      (fun v' v k _ hk => (hE₃ v' v (hk.trans_lt hn)).trans (hc₀ v' v k (hk.trans_lt hn)).symm) x v
  rw [← e₃]
  exact hnull x v n hn

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
