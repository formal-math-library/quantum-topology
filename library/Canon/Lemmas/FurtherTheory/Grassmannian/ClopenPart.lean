/-
Parts of projective varieties that are open and closed in the classical topology.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ClosedInterior
import Canon.Lemmas.FurtherTheory.Grassmannian.NonsingularUnion
import Canon.Lemmas.FurtherTheory.Grassmannian.RegularMap
import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity

/-!
# Open and closed parts of projective varieties

A difference of two Zariski closed sets that is closed in the classical topology is Zariski closed.

## Main results

* `FurtherTheory.isZariskiClosedPair_sdiff`
-/

open Module Module.Grassmannian MvPolynomial Set Topology

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

variable {n a b : ℕ}

/-- A polynomial in the Plücker coordinates is a polynomial in the rows of the coframes. -/
theorem exists_eval_pairCoord (q : MvPolynomial ((Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ)) ℂ) :
    ∃ p : MvPolynomial ((Fin a ⊕ Fin b) × Fin n) ℂ, ∀ A : Fin a ⊕ Fin b → Fin n → ℂ,
      eval (fun s => A s.1 s.2) p =
        eval (pairCoord (rowForm (A ∘ Sum.inl)) (rowForm (A ∘ Sum.inr))) q := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨C c, fun A => by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', fun A => by rw [map_add, map_add, hp, hq]⟩
  | mul_X p s hp =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ : ∃ q' : MvPolynomial ((Fin a ⊕ Fin b) × Fin n) ℂ,
        ∀ A : Fin a ⊕ Fin b → Fin n → ℂ, eval (fun s => A s.1 s.2) q' =
          pairCoord (rowForm (A ∘ Sum.inl)) (rowForm (A ∘ Sum.inr)) s := by
      rcases s with v | v
      · refine ⟨(Matrix.of fun i j => ∑ k, X (Sum.inl i, k) * C (v j k)).det, fun A => ?_⟩
        rw [RingHom.map_det, pairCoord, Sum.elim_inl, pluckerCoord]
        congr 1
        ext i j
        simp [rowForm]
      · refine ⟨(Matrix.of fun i j => ∑ k, X (Sum.inr i, k) * C (v j k)).det, fun A => ?_⟩
        rw [RingHom.map_det, pairCoord, Sum.elim_inr, pluckerCoord]
        congr 1
        ext i j
        simp [rowForm]
    exact ⟨p' * q', fun A => by rw [map_mul, map_mul, hp, hq, eval_X]⟩

/-- Rows with a non-zero Plücker coordinate are a coframe of a point. -/
theorem exists_isCoframe_of_pluckerCoord_ne_zero {c : ℕ} {f : Fin c → Fin n → ℂ}
    {v : Fin c → Fin n → ℂ} (hv : pluckerCoord (rowForm f) v ≠ 0) :
    ∃ W : Grassmannian ℂ (Fin n → ℂ) c, W.IsCoframe (rowForm f) := by
  refine exists_isCoframe_rowForm (LinearIndependent.of_comp
    (LinearMap.pi fun j => LinearMap.applyₗ (v j) : Dual ℂ (Fin n → ℂ) →ₗ[ℂ] Fin c → ℂ) ?_)
  exact Matrix.linearIndependent_rows_of_det_ne_zero hv

/-- A point whose coframes are limits of those of the members of a closed set belongs to it. -/
theorem mem_of_mem_closure_coframeSpace
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} (hS : IsClosed S)
    {A : Fin a ⊕ Fin b → Fin n → ℂ} (hA : A ∈ closure (coframeSpace S))
    {W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
    (h₁ : W.1.IsCoframe (rowForm (A ∘ Sum.inl))) (h₂ : W.2.IsCoframe (rowForm (A ∘ Sum.inr))) :
    W ∈ S := by
  choose π _ hπ₁ hπ₂ using fun A : coframeSpace (univ : Set (Grassmannian ℂ (Fin n → ℂ) a ×
    Grassmannian ℂ (Fin n → ℂ) b)) => A.2
  have hπ : Continuous π :=
    (continuous_of_isCoframe (A := fun A : coframeSpace univ => Matrix.of (A.1 ∘ Sum.inl))
      (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val)
      fun A => rowForm_eq_rowForms (A.1 ∘ Sum.inl) ▸ hπ₁ A).prodMk
    (continuous_of_isCoframe (A := fun A : coframeSpace univ => Matrix.of (A.1 ∘ Sum.inr))
      (continuous_pi fun i => (continuous_apply (Sum.inr i)).comp continuous_subtype_val)
      fun A => rowForm_eq_rowForms (A.1 ∘ Sum.inr) ▸ hπ₂ A)
  have hπeq : ∀ A W, W.1.IsCoframe (rowForm (A.1 ∘ Sum.inl)) →
      W.2.IsCoframe (rowForm (A.1 ∘ Sum.inr)) → π A = W := fun A W h₁ h₂ =>
    Prod.ext (Grassmannian.ext ((hπ₁ A).symm.trans h₁)) (Grassmannian.ext ((hπ₂ A).symm.trans h₂))
  have hW := hπeq ⟨A, W, mem_univ _, h₁, h₂⟩ W h₁ h₂
  have h : (⟨A, W, mem_univ _, h₁, h₂⟩ : coframeSpace univ) ∈ closure (π ⁻¹' S) := by
    refine closure_subtype.2 (closure_mono ?_ hA)
    rintro B ⟨U, hU, h₁, h₂⟩
    have hB := hπeq ⟨B, U, mem_univ _, h₁, h₂⟩ U h₁ h₂
    exact ⟨⟨B, U, mem_univ _, h₁, h₂⟩, (congrArg (· ∈ S) hB).mpr hU, rfl⟩
  have h' : π ⟨A, W, mem_univ _, h₁, h₂⟩ ∈ S := (hS.preimage hπ).closure_subset h
  exact (congrArg (· ∈ S) hW).mp h'

/-- A difference of two Zariski closed sets that is closed in the classical topology is Zariski
closed. -/
theorem isZariskiClosedPair_sdiff
    {S T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsZariskiClosedPair S) (hT : IsZariskiClosedPair T) (h : IsClosed (S \ T)) :
    IsZariskiClosedPair (S \ T) := by
  refine ⟨{p | ∀ W ∈ S \ T, ∀ φ ψ, W.1.IsCoframe φ → W.2.IsCoframe ψ → eval (pairCoord φ ψ) p = 0},
    fun W₀ φ₀ ψ₀ hφ₀ hψ₀ => ⟨fun hW p hp => hp W₀ hW φ₀ ψ₀ hφ₀ hψ₀, fun hW₀ => ?_⟩⟩
  obtain ⟨v, hv⟩ := hφ₀.exists_pluckerCoord_ne_zero
  obtain ⟨w, hw⟩ := hψ₀.exists_pluckerCoord_ne_zero
  obtain ⟨φ₁, hφ₁, hv₁, -⟩ := exists_isCoframe_pluckerCoord_eq_one hφ₀ hv
  obtain ⟨ψ₁, hψ₁, hw₁, -⟩ := exists_isCoframe_pluckerCoord_eq_one hψ₀ hw
  -- the coframe whose entries are Plücker coordinates
  let R (φ : Fin a → Dual ℂ (Fin n → ℂ)) (ψ : Fin b → Dual ℂ (Fin n → ℂ)) :
      Fin a ⊕ Fin b → Fin n → ℂ :=
    Sum.elim (fun i j => pluckerCoord φ (Function.update v i (Pi.single j 1)))
      fun i j => pluckerCoord ψ (Function.update w i (Pi.single j 1))
  have hR : ∀ {c : ℕ} {W : Grassmannian ℂ (Fin n → ℂ) c} {φ : Fin c → Dual ℂ (Fin n → ℂ)}
      {v : Fin c → Fin n → ℂ}, W.IsCoframe φ → pluckerCoord φ v = 1 →
        W.IsCoframe (rowForm fun i j => pluckerCoord φ (Function.update v i (Pi.single j 1))) :=
    fun hφ hv => by
      have := isCoframe_rowForms_pluckerCoord hφ (hv ▸ one_ne_zero)
      simpa only [hv, div_one, rowForm_eq_rowForms] using this
  obtain ⟨PS, hPS⟩ := hS
  obtain ⟨PT, hPT⟩ := hT
  choose m hm using exists_eval_pairCoord (n := n) (a := a) (b := b)
  -- the coframes of the difference
  let I : Set (MvPolynomial ((Fin a ⊕ Fin b) × Fin n) ℂ) := m '' PS
  let J : Set (MvPolynomial ((Fin a ⊕ Fin b) × Fin n) ℂ) :=
    {q | ∃ p ∈ PT, ∃ v w, q = m (p * (X (Sum.inl v) * X (Sum.inr w)))}
  have hIJ : ∀ A : Fin a ⊕ Fin b → Fin n → ℂ, A ∈ coframeSpace (S \ T) ↔
      (∀ q ∈ I, eval (fun s => A s.1 s.2) q = 0) ∧ ∃ q ∈ J, eval (fun s => A s.1 s.2) q ≠ 0 := by
    refine fun A => ⟨?_, ?_⟩
    · rintro ⟨W, hW, h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        rw [hm]
        exact (hPS W _ _ h₁ h₂).1 hW.1 p hp
      · have hT := hW.2
        rw [hPT W _ _ h₁ h₂] at hT
        push Not at hT
        obtain ⟨p, hp, hpW⟩ := hT
        obtain ⟨v, hv⟩ := h₁.exists_pluckerCoord_ne_zero
        obtain ⟨w, hw⟩ := h₂.exists_pluckerCoord_ne_zero
        refine ⟨_, ⟨p, hp, v, w, rfl⟩, ?_⟩
        rw [hm, map_mul, map_mul, eval_X, eval_X]
        exact mul_ne_zero hpW (mul_ne_zero hv hw)
    · rintro ⟨hI, _, ⟨p, hp, v, w, rfl⟩, hA⟩
      rw [hm, map_mul, map_mul, eval_X, eval_X] at hA
      obtain ⟨W₁, h₁⟩ := exists_isCoframe_of_pluckerCoord_ne_zero
        (left_ne_zero_of_mul (right_ne_zero_of_mul hA))
      obtain ⟨W₂, h₂⟩ := exists_isCoframe_of_pluckerCoord_ne_zero
        (right_ne_zero_of_mul (right_ne_zero_of_mul hA))
      refine ⟨(W₁, W₂), ⟨(hPS (W₁, W₂) _ _ h₁ h₂).2 fun q hq => ?_, fun hT => ?_⟩, h₁, h₂⟩
      · rw [← hm]
        exact hI _ ⟨q, hq, rfl⟩
      · exact left_ne_zero_of_mul hA ((hPT (W₁, W₂) _ _ h₁ h₂).1 hT p hp)
  have hmem : (fun s : (Fin a ⊕ Fin b) × Fin n => R φ₁ ψ₁ s.1 s.2) ∈
      closure {x | (∀ q ∈ I, eval x q = 0) ∧ ∃ q ∈ J, eval x q ≠ 0} := by
    refine mem_closure_of_forall_eval_eq_zero fun F hF => ?_
    let p : MvPolynomial ((Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ)) ℂ := bind₁ (fun s => s.1.elim
      (fun i => X (Sum.inl (Function.update v i (Pi.single s.2 1))))
      fun i => X (Sum.inr (Function.update w i (Pi.single s.2 1)))) F
    have hp : ∀ φ ψ, eval (pairCoord φ ψ) p = eval (fun s => R φ ψ s.1 s.2) F := fun φ ψ => by
      rw [← aeval_eq_eval, aeval_bind₁, ← aeval_eq_eval]
      congr 2
      ext ⟨s | s, j⟩ <;> simp [pairCoord, R]
    obtain ⟨q, N, M, hq, hq1, hq0⟩ := exists_isBihomogeneous v w p
    rw [← hp, ← hq1 _ hv₁ hw₁]
    have hqW : eval (pairCoord φ₀ ψ₀) q = 0 := hW₀ q fun W hW φ ψ hφ hψ => by
      refine eval_pairCoord_eq_zero_of_normalised hq hq0 (fun φ' ψ' hφ' hψ' hv' hw' => ?_) hφ hψ
      rw [hq1 _ hv' hw', hp]
      have := (hIJ (R φ' ψ')).1 ⟨W, hW, hR hφ' hv', hR hψ' hw'⟩
      exact hF _ this.1 this.2
    obtain ⟨c, d, -, -, h⟩ := exists_pairCoord_eq_biscale hφ₀ hψ₀ hφ₁ hψ₁
    rw [h, hq, hqW, mul_zero]
  have hcurry : Continuous fun (x : (Fin a ⊕ Fin b) × Fin n → ℂ) i j => x (i, j) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
  have hRW : R φ₁ ψ₁ ∈ closure (coframeSpace (S \ T)) :=
    map_mem_closure (f := fun x i j => x (i, j)) hcurry hmem fun x hx => by
      rw [hIJ]
      simp only [Prod.mk.eta]
      exact hx
  have h₁ := hR hφ₁ hv₁
  have h₂ := hR hψ₁ hw₁
  exact mem_of_mem_closure_coframeSpace h hRW h₁ h₂

end FurtherTheory
