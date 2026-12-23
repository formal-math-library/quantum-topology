/-
Homotopies from one operator over a bordism to different complex linear operators.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReadBordism

/-!
# Homotopies to different complex linear operators

An operator over a bordism is orientated by a homotopy to a complex linear operator.  Complex linear
operators may have different limits at the ends.  If the signs of the borders at the ends are taken
from coherent signs over the cylinders, then all these homotopies give the same orientation.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_transportSign_iff`: **the
  transported signs** for all such homotopies.
-/

open scoped BoundedContinuousFunction Manifold Topology
open Set Filter Manifold MeasureTheory SingularInstanton
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open InstantonKnot (BorderFunction HasParity ImaginaryForm Orients complexSigns)

set_option maxSynthPendingDepth 3

private theorem exists_eq_elim {A : Type*} (x : Fin 1 ⊕ Fin 1 → A) :
    ∃ a b, x = Sum.elim (fun _ => a) fun _ => b :=
  ⟨x (.inl 0), x (.inr 0), funext fun e => by
    rcases e with e | e <;> obtain rfl := Subsingleton.elim e 0 <;> rfl⟩

section Placed

variable {U T W E W₁ E₁ W₂ E₂ ι : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}
  {N : Seminorm ℝ U0} {N' : Seminorm ℝ T0} {l : Filter ι}
  {P : ι → InstantonKnot.Pieces W E (W₁ × W₂) (E₁ × E₂)} {L : W₁ →L[ℝ] E₁}
  {σ : BorderFunction W₁ E₁} {m n : ℕ} {ψ : ι → Fin m → T} {Q : ι → U → Fin n → ℝ}
  {M : Matrix (Fin n) (Fin m) ℝ} {s : ℤ} {𝒟 : Set (W₁ →L[ℝ] E₁)}

/-- The order of the border of an operator is the parity of its class. -/
private theorem _root_.FloerAnalysis.Orientation.Realisation.HasPlacedSign.neg_one_pow_eq
    (h : R.HasPlacedSign N N' l P L σ ψ Q M s) {d : ZMod 2} (hd : HasParity 𝒟 d) (hL : L ∈ 𝒟)
    (k : ℕ) : (-1 : ℤ) ^ (k * (m + n)) = (-1) ^ (k * d.val) := by
  obtain ⟨S, r, rfl, hi, -⟩ := h
  rw [mul_comm, pow_mul, mul_comm, pow_mul, ← InstantonKnot.neg_one_pow_val, hd hL hi]

/-- The signs of borders are `1` and `-1`. -/
private theorem _root_.FloerAnalysis.Orientation.Realisation.HasPlacedSign.isUnit
    (h : R.HasPlacedSign N N' l P L σ ψ Q M s) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟) : IsUnit s := by
  obtain ⟨S, r, rfl, hi, rfl, -⟩ := h
  exact .of_mul_eq_one _ (hσ.mul_self hL hi)

end Placed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3)} {W : F.Ends N (Sum.elim (fun _ => -1) fun _ => 1)}
  {τ : M → ℝ} {c : Fin 1 ⊕ Fin 1 → ℝ} {hτ : W.IsClock τ c} {ε : ℝ} {U Y : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y] {U0 : Submodule ℝ U}
  {Y0 : Submodule ℝ Y} {Q0 Q : Set (U → ℝ)}
  {R : Realisation U0 Y0 Q0 F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  {ν : Seminorm ℝ U0} {μ : Seminorm ℝ Y0} {w : F.TwoForm} {v : ∀ e, (N e).UnitForm} {𝓛 : Type*}
  {β : ∀ e, 𝓛 → (N e).ZeroTerm} {C : Set 𝓛}
  {σ : ∀ e, 𝓛 → 𝓛 → BorderFunction (N e).bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 (N e).frame.cylinder.volume)}
  {K : 𝓛 → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}

/-- **The transported signs** of borders of an operator `K x` and of its limits are the same for all
homotopies to complex linear operators `K y`. -/
theorem exists_forall_transportSign_iff (hw : W.IsAtEnds v w)
    (hσ : ∀ e, SliceDatum.AreCoherentSigns (v e) (fun s => β e s - ε • .id ℝ _) C (σ e))
    (hK : ∀ s, K s ∈ W.operators fun e => β e s) {x : 𝓛} {g : Border U Y}
    {S : F.imaginaryForms.jets × (Fin g.m → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin g.n → ℝ)}
    (hg : R.Reads (F.withWeight (hτ.isExponent.const_mul ε) (K x)) g S)
    (hgQ : ∀ i, (fun u => g.Q u i) ∈ Q) : ∃ s : ℤ, ∀ y ∈ C, ∀ {b : ∀ e, ℝ →ᵇ (N e).ZeroTerm},
        (∀ e t, b e t = (1 - endTransition t) • β e x + endTransition t • β e y) →
        ∀ {m n : Fin 1 ⊕ Fin 1 → ℕ} {ψ : ∀ e, ℝ → Fin (m e) → Y} {q : ∀ e, ℝ → U → Fin (n e) → ℝ}
          {M₀ : ∀ e, Matrix (Fin (n e)) (Fin (m e)) ℝ} {s' : Fin 1 ⊕ Fin 1 → ℤ},
        (∀ e t i, (fun u => q e t u i) ∈ Q) →
        (∀ e, R.HasPlacedSign ν μ atTop (fun r => (W.pieces e r).swap)
          ((N e).line (b e - .const ℝ (ε • .id ℝ _))) (σ e x y)
          (fun r => ψ e (2 * r + 3 + Sum.elim (fun _ => -1) (fun _ => 1) e * c e))
          (fun r => q e (2 * r + 3 + Sum.elim (fun _ => -1) (fun _ => 1) e * c e)) (M₀ e) (s' e)) →
        IsUnit (s * (s' (.inl 0) * s' (.inr 0))) ∧ ∀ {A : ℝ → U → Y} {A₀ A₁ : U → Y},
          IsDeformation hτ (K x) (K y) ε R ν μ A A₀ A₁ Q → ∀ {f : Border U Y},
          R.HasReadSign (F.withWeight (hτ.isExponent.const_mul ε) (K y))
            (complexSigns w.jetStructure w.lpStructure) f 1 → (∀ i, (fun u => f.Q u i) ∈ Q) →
          Even f.m → ∀ t : ℤ, (∀ᶠ a in atTop, TransportSign (fun r => A (a * (1 - 2 * r))) U0 Y0 Q
            (g.append ⟨m (.inl 0), n (.inl 0), ψ (.inl 0) a, q (.inl 0) a, M₀ (.inl 0)⟩)
            (f.append ⟨m (.inr 0), n (.inr 0), ψ (.inr 0) a, q (.inr 0) a, M₀ (.inr 0)⟩) t) ↔
              t = s * (s' (.inl 0) * s' (.inr 0)) := by
  refine (exists_eq_elim N).elim fun N₁ h => h.elim fun N₀ h0 => ?_
  subst h0
  have hw' : Ends.IsAtEnds W (fun | .inl _ => v (.inl 0) | .inr _ => v (.inr 0)) w := by
    refine (congrArg (Ends.IsAtEnds W · w) (funext ?_)).mp hw
    rintro (e | e) <;> obtain rfl := Subsingleton.elim e 0 <;> rfl
  have hK' (s : 𝓛) : K s ∈ Cobordism.operators W (β (.inl 0) s) (β (.inr 0) s) := by
    refine (congrArg (K s ∈ Ends.operators W ·) (funext ?_)).mp (hK s)
    rintro (e | e) <;> obtain rfl := Subsingleton.elim e 0 <;> rfl
  refine (Cobordism.exists_forall_areRelativeSigns hw' (hσ (.inl 0)) (hσ (.inr 0)) x x).elim
    fun δ hδ => ((hσ (.inl 0)).exists_hasParity x).elim fun d hd => ⟨(-1) ^ (g.m * d.val) * δ S,
      fun y hy b hb m n ψ q M₀ s' hq hp => ⟨?_, fun {A A₀ A₁} hA f hf hfQ hfm t => ?_⟩⟩
  · have h0 := Cobordism.withWeight_mem hτ (hK' x) ε
    rw [← hg.corner_eq] at h0
    have h1 := (hδ y hy y hy).orients.mul_self h0 hg.isInvertible
    have h2 (e : Fin 1 ⊕ Fin 1) : IsUnit (s' e) :=
      (hp e).isUnit ((hσ e).orients x y) (SliceDatum.line_transition_mem (hb e) ε).1
    exact ((isUnit_one.neg.pow _).mul (.of_mul_eq_one _ h1)).mul ((h2 _).mul (h2 _))
  have h6 := hp (.inl 0)
  have h7 := hp (.inr 0)
  simp only [Sum.elim_inl, Sum.elim_inr, neg_one_mul, one_mul, ← sub_eq_add_neg, add_sub_assoc,
    add_assoc] at h6 h7
  have h8 := hA.transportSign_iff (hK' x) (hK' y) (hδ y hy y hy) (hb (.inl 0)) (hb (.inr 0))
    ⟨S, hg, rfl⟩ hgQ hf hfQ hfm (hq _) (hq _) h6 h7 t
  rwa [(hp (.inl 0)).neg_one_pow_eq (hd y hy)
    (SliceDatum.line_transition_mem (hb (.inl 0)) ε).1, ← mul_assoc] at h8

end FurtherProofs.Orbifold.QuaternionBundle.Ends
