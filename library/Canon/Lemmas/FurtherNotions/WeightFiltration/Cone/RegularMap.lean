import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.Variety

/-!
# Regular maps on the variety of a cone

A map from the variety of a cone to a product of two Grassmannians is regular when it is given by
homogeneous polynomials in the homogeneous coordinates.

## Main definitions

* `FurtherNotions.WeightFiltration.IsPluckerMultiple f W`: the family `f` is a multiple of the family of
  the Plücker coordinates of `W`.

## Main results

* `FurtherNotions.WeightFiltration.exists_isRegularPairMap_conePoints`
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {m a b : ℕ}

/-- The family `f` is a multiple, possibly zero, of the Plücker coordinates of `W`. -/
def IsPluckerMultiple (f : (Fin a → Fin m → ℂ) → ℂ) (W : Grassmannian ℂ (Fin m → ℂ) a) : Prop :=
  ∃ φ, W.IsCoframe φ ∧ ∃ c : ℂ, ∀ v, f v = c * pluckerCoord φ v

namespace IsPluckerMultiple

variable {f : (Fin a → Fin m → ℂ) → ℂ} {W W' : Grassmannian ℂ (Fin m → ℂ) a}

/-- A multiple of the Plücker coordinates of `W` is a multiple of those of every coframe of `W`. -/
theorem exists_eq_mul (h : IsPluckerMultiple f W) {φ : Fin a → Dual ℂ (Fin m → ℂ)}
    (hφ : W.IsCoframe φ) : ∃ c : ℂ, ∀ v, f v = c * pluckerCoord φ v := by
  obtain ⟨ψ, hψ, c, hc⟩ := h
  obtain ⟨d, hd⟩ := hφ.pluckerCoord_proportional hψ
  exact ⟨c * d, fun v => by rw [hc, hd, mul_assoc]⟩

/-- Multiples of a multiple of the Plücker coordinates of `W` are such multiples. -/
theorem smul (h : IsPluckerMultiple f W) (c : ℂ) : IsPluckerMultiple (fun v => c * f v) W := by
  obtain ⟨φ, hφ, d, hd⟩ := h
  exact ⟨φ, hφ, c * d, fun v => by rw [mul_assoc, ← hd]⟩

/-- The Plücker coordinates determine the subspace. -/
theorem eq (h : IsPluckerMultiple f W) (h' : IsPluckerMultiple f W') {w : Fin a → Fin m → ℂ}
    (hw : f w ≠ 0) : W = W' := by
  obtain ⟨φ, hφ, c, hc⟩ := h
  obtain ⟨φ', hφ', c', hc'⟩ := h'
  have hc0 : c ≠ 0 := fun h0 => hw (by rw [hc, h0, zero_mul])
  have hc0' : c' ≠ 0 := fun h0 => hw (by rw [hc', h0, zero_mul])
  have hφw : pluckerCoord φ w ≠ 0 := fun h0 => hw (by rw [hc, h0, mul_zero])
  have hφw' : pluckerCoord φ' w ≠ 0 := fun h0 => hw (by rw [hc', h0, mul_zero])
  have h₁ := isCoframe_rowForms_pluckerCoord hφ hφw
  have h₂ := isCoframe_rowForms_pluckerCoord hφ' hφw'
  have hratio : ∀ u, pluckerCoord φ u / pluckerCoord φ w = pluckerCoord φ' u / pluckerCoord φ' w :=
    fun u => by
      rw [← mul_div_mul_left _ _ hc0, ← hc, ← hc, hc', hc', mul_div_mul_left _ _ hc0']
  simp only [hratio] at h₁
  exact Grassmannian.ext (h₁.symm.trans h₂)

end IsPluckerMultiple

variable {n : ℕ} {C : Set (Fin n → ℂ)}
  {T : Set (Grassmannian ℂ (Fin m → ℂ) a × Grassmannian ℂ (Fin m → ℂ) b)}

/-- **Regular maps in homogeneous coordinates.**  Let families `F k`, `G k` of homogeneous
polynomials be given whose values at each point of a cone are multiples of the Plücker coordinates
of the two subspaces of one member of `T`, and for some `k` both are not zero.  This member is the
value of a regular map from the variety of the cone to `T`. -/
theorem exists_isRegularPairMap_conePoints {κ : Type*} {d e : κ → ℕ}
    {F : κ → (Fin a → Fin m → ℂ) → MvPolynomial (Fin n) ℂ}
    {G : κ → (Fin b → Fin m → ℂ) → MvPolynomial (Fin n) ℂ}
    (hF : ∀ k v, (F k v).IsHomogeneous (d k)) (hG : ∀ k w, (G k w).IsHomogeneous (e k))
    (hne : ∀ x ∈ C, ∃ k, (∃ v, eval x (F k v) ≠ 0) ∧ ∃ w, eval x (G k w) ≠ 0)
    (h : ∀ x ∈ C, ∃ t ∈ T, ∀ k, IsPluckerMultiple (fun v => eval x (F k v)) t.1 ∧
      IsPluckerMultiple (fun w => eval x (G k w)) t.2) :
    ∃ g : conePoints C → T, IsRegularPairMap _ _ g ∧ Continuous g ∧
      ∀ (s : conePoints C) (φ), s.1.1.IsCoframe φ → ∀ t,
        (∀ k, IsPluckerMultiple (fun v => eval (homogeneousCoord φ) (F k v)) t.1 ∧
          IsPluckerMultiple (fun w => eval (homogeneousCoord φ) (G k w)) t.2) → (g s).1 = t := by
  choose χ hχ using fun s : conePoints C => exists_isCoframe s.1.1
  choose t ht htF using fun s : conePoints C => h _ (s.2 _ (hχ s))
  -- the values at all homogeneous coordinates of a point
  have key : ∀ (s : conePoints C) (φ), s.1.1.IsCoframe φ → ∀ k,
      IsPluckerMultiple (fun v => eval (homogeneousCoord φ) (F k v)) (t s).1 ∧
        IsPluckerMultiple (fun w => eval (homogeneousCoord φ) (G k w)) (t s).2 := by
    intro s φ hφ k
    obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul (hχ s) hφ
    simp only [hc, eval_smul_of_isHomogeneous (hF k _), eval_smul_of_isHomogeneous (hG k _)]
    exact ⟨(htF s k).1.smul _, (htF s k).2.smul _⟩
  have hreg : IsRegularPairMap (conePoints C) T fun s => ⟨t s, ht s⟩ := by
    intro s
    obtain ⟨k, ⟨v, hv⟩, w, hw⟩ := hne _ (s.2 _ (hχ s))
    have heval : ∀ (φ : Fin 1 → Dual ℂ (Fin n → ℂ)) (ψ : Fin 0 → Dual ℂ (Fin n → ℂ))
        (p : MvPolynomial (Fin n) ℂ), eval (pairCoord φ ψ)
          (rename (fun j => Sum.inl fun _ => Pi.single j 1) p) = eval (homogeneousCoord φ) p := by
      intro φ ψ p
      rw [eval_rename, show pairCoord φ ψ ∘ (fun j => Sum.inl fun _ => Pi.single j 1) =
        homogeneousCoord φ from funext fun j => (homogeneousCoord_eq_pluckerCoord φ j).symm]
    refine ⟨fun v => rename (fun j => Sum.inl fun _ => Pi.single j 1) (F k v),
      fun w => rename (fun j => Sum.inl fun _ => Pi.single j 1) (G k w), fun φ ψ hφ _ => ?_,
      fun y φ ψ φ' ψ' hφ _ hφ' hψ' => ?_⟩
    · simp only [heval]
      obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul hφ (hχ s)
      rw [hc, eval_smul_of_isHomogeneous (hF k v)] at hv
      rw [hc, eval_smul_of_isHomogeneous (hG k w)] at hw
      exact ⟨⟨v, right_ne_zero_of_mul hv⟩, w, right_ne_zero_of_mul hw⟩
    · simp only [heval]
      obtain ⟨c, hc⟩ := (key y φ hφ k).1.exists_eq_mul hφ'
      obtain ⟨d, hd⟩ := (key y φ hφ k).2.exists_eq_mul hψ'
      exact ⟨fun v v' => by rw [hc, hc]; ring, fun w w' => by rw [hd, hd]; ring⟩
  refine ⟨_, hreg, continuous_of_isRegularPairMap hreg, fun s φ hφ t' ht' => ?_⟩
  obtain ⟨k, ⟨v, hv⟩, w, hw⟩ := hne _ (s.2 φ hφ)
  exact Prod.ext ((key s φ hφ k).1.eq (ht' k).1 hv) ((key s φ hφ k).2.eq (ht' k).2 hw)

end FurtherNotions.WeightFiltration
