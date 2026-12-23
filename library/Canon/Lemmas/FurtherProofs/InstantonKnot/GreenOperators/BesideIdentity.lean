/-
Signs of operators on a part of the values, beside the identity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ValueMaps

/-!
# Operators on a part of the values

Let the Hilbert space `H'` be a part of `H`.  Operators over a line on paths in `H'` are continued
by the identity to paths in `H`.  Coherent signs are continued along with them.

## Main definition

* `FurtherProofs.InstantonKnot.besideIdentity J P S`: the operator `S` beside the identity.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_besideIdentity`: **the signs of operators beside
  the identity.**
-/

open MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {σ : ℝ} {hσ : σ * σ = 1} {𝓛 : Type*}

/-- The operator `S` on paths in a part of the values, beside the identity. -/
def besideIdentity (J : H' →L[ℝ] H) (P : H →L[ℝ] H') {p q : ℕ}
    (S : SquarePaths H' × (Fin p → ℝ) →L[ℝ] SquarePaths H' × (Fin q → ℝ)) :
    SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ) :=
  (J.compLpL 2 volume).prodMap (.id ℝ (Fin q → ℝ)) ∘L S ∘L
      (P.compLpL 2 volume).prodMap (.id ℝ (Fin p → ℝ)) +
    .inl ℝ _ _ ∘L (.id ℝ (SquarePaths H) - J.compLpL 2 volume ∘L P.compLpL 2 volume) ∘L .fst ℝ _ _

private theorem comp_compLpL {V V' V'' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup V''] [NormedSpace ℝ V'']
    (L : V' →L[ℝ] V'') (L' : V →L[ℝ] V') (f : SquarePaths V) :
    L.compLpL 2 volume (L'.compLpL 2 volume f) = (L ∘L L').compLpL 2 volume f := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLpL (p := 2) (L'.compLpL 2 volume f), L'.coeFn_compLpL (p := 2) f,
    (L ∘L L').coeFn_compLpL (p := 2) f] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- The direct sum of an operator and of the identity, carried to a space with a part `E'`. -/
private theorem carried_together_id {X E E' K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup K] [NormedSpace ℝ K] {L : X ≃L[ℝ] E' × K} {Φ : X ≃L[ℝ] E}
    {J : E' →L[ℝ] E} {P : E →L[ℝ] E'} {k : K →L[ℝ] E} (h : ∀ f, (L (Φ.symm f)).1 = P f)
    (h' : ∀ g, Φ (L.symm g) = J g.1 + k g.2) {p q : ℕ}
    (S : E' × (Fin p → ℝ) →L[ℝ] E' × (Fin q → ℝ)) (f : E) (a : Fin p → ℝ) :
    carried Φ Φ (carried L.symm L.symm (together S (withoutBorder (.id ℝ K)))) (f, a) =
      (J (S (P f, a)).1 + (f - J (P f)), (S (P f, a)).2 + 0) := by
  have h1 {n : ℕ} (a : Fin n → ℝ) (b : Fin 0 → ℝ) : append n 0 (a, b) = a :=
    Fin.append_right_nil a b rfl
  have h2 := together_apply (S₁ := S) (S₂ := withoutBorder (.id ℝ K)) (L (Φ.symm f)) a 0
  have h3 := h' (L (Φ.symm f))
  rw [h1, h1, h] at h2
  rw [L.symm_apply_apply, Φ.apply_symm_apply, h] at h3
  have h4 : carried Φ Φ (carried L.symm L.symm (together S (withoutBorder (.id ℝ K)))) (f, a) =
      (Φ (L.symm (together S (withoutBorder (.id ℝ K)) (L (Φ.symm f), a)).1),
        (together S (withoutBorder (.id ℝ K)) (L (Φ.symm f), a)).2) := rfl
  rw [h4, h2, h', sub_eq_of_eq_add' h3]
  exact Prod.ext rfl (add_zero (S (P f, a)).2).symm

variable {J : H' →L[ℝ] H} {P : H →L[ℝ] H'} (hP : Function.RightInverse J P)

/-- The space `H` is the direct sum of the part `H'` and of the kernel of the projection. -/
private def partEquiv : WithLp 2 (H' × P.ker) ≃L[ℝ] H :=
  (prodContinuousLinearEquiv 2 ℝ H' P.ker).trans (.symm (.equivOfRightInverse P J hP))

private theorem fst_lpProd_symm (f : SquarePaths H) :
    (lpProd H' P.ker volume ((pathEquiv (partEquiv hP)).symm f)).1 = P.compLpL 2 volume f :=
  comp_compLpL _ _ f

private theorem pathEquiv_lpProd_symm (f : SquarePaths H' × SquarePaths P.ker) :
    pathEquiv (partEquiv hP) ((lpProd H' P.ker volume).symm f) =
      J.compLpL 2 volume f.1 + P.ker.subtypeL.compLpL 2 volume f.2 := by
  refine (map_add (pathEquiv (partEquiv hP)) _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (comp_compLpL _ _ f.1).trans (congrArg (fun L : H' →L[ℝ] H => L.compLpL 2 volume f.1) ?_)
    exact ContinuousLinearMap.ext fun x => add_zero (J x)
  · refine (comp_compLpL _ _ f.2).trans
      (congrArg (fun L : P.ker →L[ℝ] H => L.compLpL 2 volume f.2) ?_)
    refine ContinuousLinearMap.ext fun x => ?_
    change J 0 + (x : H) = x
    rw [map_zero, zero_add]

variable [CompleteSpace H] [CompleteSpace H'] {R : PathOperator H'} {β : 𝓛 → H' →L[ℝ] H'}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H') (SquarePaths H')}

/-- The signs of direct sums with the identity of paths in another space. -/
private theorem exists_beside_id (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (h : IsGreenLine hσ R β τ) :
    ∃ τ', IsGreenLine hσ (greenSum R (0 : PathOperator K)) (fun s => termSum (β s) 0) τ' ∧
      ∀ {s t p q} {S : SquarePaths H' × (Fin p → ℝ) →L[ℝ] SquarePaths H' × (Fin q → ℝ)},
        corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible →
          τ' s t (greenTogether S (withoutBorder (.id ℝ (SquarePaths K)))) = τ s t S := by
  have h0 : IsGreen (0 : PathOperator K) :=
    ⟨⟨0, fun θ c s _ _ _ f => by simp⟩, fun _ => by simp⟩
  have h1 : greenOperator (0 : PathOperator K) (.const ℝ 0) = .id ℝ _ := by
    rw [greenOperator, ContinuousLinearMap.comp_zero, add_zero]
  have hi : (ContinuousLinearMap.id ℝ (SquarePaths K)).IsInvertible := ⟨.refl ℝ _, rfl⟩
  have hi' : (greenOperator (0 : PathOperator K) (.const ℝ 0)).IsInvertible := by
    rw [h1]
    exact hi
  have ht (f : Filter ℝ) : Filter.Tendsto (fun _ => (0 : K →L[ℝ] K)) f (nhds 0) :=
    tendsto_const_nhds
  have hM : greenOperator (0 : PathOperator K) (.const ℝ 0) ∈
      greenHull σ (0 : PathOperator K) 0 0 :=
    ⟨greenOperator (0 : PathOperator K) (.const ℝ 0), ⟨.const ℝ 0, ht _, ht _, rfl⟩, by
      rw [sub_self]
      exact zero_mem _⟩
  rw [h1] at hM
  have hg (a : Set.Ioi (0 : ℝ)) := (h0.isGlueing hσ a hi' hi' hi').hull
  -- The identity commutes with cutting and with glueing.
  obtain ⟨ς, h2, h3⟩ := exists_isSignedLine_const
    (l := (Filter.atTop : Filter (Set.Ioi (0 : ℝ)))) 𝓛 hM hi (.of_forall hg)
    (.of_forall fun a η hη => .of_forall fun r => by
      repeat' first
        | exact le_of_eq_of_le (norm_eq_zero.2 (sub_eq_zero.2
            (ContinuousLinearMap.ext fun _ => rfl))) hη.le
        | exact le_of_eq_of_le (norm_eq_zero.2 (sub_eq_zero.2 rfl))
            (mul_nonneg hη.le (norm_nonneg _))
        | exact lt_of_eq_of_lt (norm_eq_zero.2 (sub_eq_zero.2
            (ContinuousLinearMap.ext fun _ => rfl))) hη
        | constructor
        | refine ⟨?_, ?_⟩
        | intro _)
  have h4 : IsGreenLine hσ (0 : PathOperator K) (fun _ : 𝓛 => 0) fun _ _ => ς :=
    ⟨h0, fun _ => hi', h2⟩
  have hp (s t : 𝓛) : HasParity (greenHull σ (0 : PathOperator K) 0 0) ((0 : ZMod 2) + 0) := by
    rw [add_zero]
    exact (h2.isOperatorClass s t).hasParity_zero hM hi
  obtain ⟨τ', h5, h6, -⟩ := h.exists_sum h4 (d := fun _ => 0) hp
  refine ⟨τ', h5, fun {s t p q S} hS hS' => ?_⟩
  refine (h6 (S₂ := withoutBorder (.id ℝ (SquarePaths K))) hS hM hS'
    (isInvertible_withoutBorder hi)).trans ?_
  simp only [h3]
  simp

/-- **The signs of operators beside the identity.** -/
theorem IsGreenLine.exists_besideIdentity (h : IsGreenLine hσ R β τ) (hP : ∀ x, P (J x) = x) :
    ∃ τ', IsGreenLine hσ (J.compLpL 2 volume ∘L R ∘L P.compLpL 2 volume)
      (fun s => J ∘L β s ∘L P) τ' ∧ ∀ {s t p q}
        {S : SquarePaths H' × (Fin p → ℝ) →L[ℝ] SquarePaths H' × (Fin q → ℝ)},
          corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible →
            τ' s t (besideIdentity J P S) = τ s t S := by
  obtain ⟨τ₁, h2, h3⟩ := exists_beside_id P.ker h
  have h4 := h2.congr (partEquiv hP)
  have h5 := fst_lpProd_symm hP
  have h6 := pathEquiv_lpProd_symm hP
  have h7 : operatorEquiv (partEquiv hP) (greenSum R 0) =
      J.compLpL 2 volume ∘L R ∘L P.compLpL 2 volume := by
    refine ContinuousLinearMap.ext fun f => (h6 _).trans ?_
    refine (congrArg₂ (· + ·) ?_ (map_zero (P.ker.subtypeL.compLpL 2 volume))).trans (add_zero _)
    exact congrArg (fun f => J.compLpL 2 volume (R f)) (h5 f)
  have h8 (s : 𝓛) : (partEquiv hP).arrowCongr (partEquiv hP) (termSum (β s) 0) =
      J ∘L β s ∘L P := ContinuousLinearMap.ext fun x => add_zero (J (β s (P x)))
  rw [h7] at h4
  simp only [h8] at h4
  refine ⟨_, h4, fun {s t p q S} hS hS' => ?_⟩
  clear h4 h7 h8
  generalize pathEquiv (partEquiv hP) = Φ at *
  have h8 : besideIdentity J P S = carried Φ Φ (greenTogether S
      (withoutBorder (.id ℝ (SquarePaths P.ker)))) :=
    ContinuousLinearMap.ext fun ⟨f, a⟩ => (carried_together_id h5 h6 S f a).symm
  rw [h8]
  exact ((τ₁ s t).carried_apply Φ Φ _).trans (h3 hS hS')

end FurtherProofs.InstantonKnot
