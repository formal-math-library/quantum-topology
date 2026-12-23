/-
The sign of a complex linear operator with conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border

/-!
# Conditions on the kernel of a complex linear operator

A complex linear operator with finitely many further unknowns and conditions is an isomorphism if
the conditions are an isomorphism on its kernel and the further unknowns.  Then its sign is the sign
of the determinant of this isomorphism.

## Main result

* `FurtherProofs.PropertyP.complexSign_border_eq_sign_det`: the sign.
-/

namespace FurtherProofs.PropertyP

variable {E F V W U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {D : E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V} {κ : U →L[ℝ] E} {Ψ : V →L[ℝ] U × W}
  {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {K : W →L[ℝ] W} {K' : V →L[ℝ] V} {K₀ : U →L[ℝ] U}

/-- **The sign of a complex linear operator with conditions**: `κ` is an injective complex linear
map to its kernel, and `Ψ` is a complex linear isomorphism from the values of the conditions to the
unknowns. -/
theorem complexSign_border_eq_sign_det (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (hK : K ∘L K = -.id ℝ W) (hK' : K' ∘L K' = -.id ℝ V) (hD : D ∘L J = J' ∘L D)
    (h : (border D l m).IsInvertible) (hκ : Function.Injective κ)
    (hker : ∀ u, D (κ u) = 0) (hκJ : κ ∘L K₀ = J ∘L κ)
    (hΨ : IsComplexIso K' (K₀.prodMap K) Ψ) :
    complexSign (J.prodMap K) (J'.prodMap K') (border D l m) =
      SignType.sign (LinearMap.det ((l ∘L κ).coprod m ∘L Ψ).toLinearMap) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  set B : V →L[ℝ] V := (l ∘L κ).coprod m ∘L Ψ with hB
  obtain ⟨h1, h2, h3⟩ := isInvertible_border_iff.1 h
  -- the conditions are an isomorphism
  have hBi : B.IsInvertible := by
    have h4 : Function.Injective B := (injective_iff_map_eq_zero B).2 fun v hv => by
      have h4 := h2 (κ (Ψ v).1) (Ψ v).2 (hker _) hv
      have h5 : Ψ v = 0 := Prod.ext (hκ (h4.1.trans (map_zero κ).symm)) h4.2
      exact hΨ.isInvertible.injective (h5.trans (map_zero Ψ).symm)
    exact ⟨(LinearEquiv.ofInjectiveEndo B.toLinearMap h4).toContinuousLinearEquiv, rfl⟩
  have hBB : ∀ v, B (B.inverse v) = v := hBi.self_apply_inverse
  -- the kernel
  have hker' : ∀ x, D x = 0 → ∃ u, κ u = x := fun x hx => by
    set y := Ψ (B.inverse (l x))
    have h4 : l (κ y.1) + m y.2 = l x := hBB (l x)
    have h5 := h2 (x - κ y.1) (-y.2) (by rw [map_sub, hx, hker, sub_zero]) (by
      rw [map_sub, map_neg, ← h4]
      abel)
    exact ⟨y.1, (sub_eq_zero.1 h5.1).symm⟩
  set l' : E →L[ℝ] V := B.inverse ∘L l
  set m' : W →L[ℝ] V := B.inverse ∘L m
  have hl : B ∘L l' = l := ContinuousLinearMap.ext fun x => hBB _
  have hm : B ∘L m' = m := ContinuousLinearMap.ext fun x => hBB _
  have hinv : ∀ y, l' (κ y.1) + m' y.2 = Ψ.inverse y := fun y => by
    refine hBi.injective ?_
    have h4 : B (Ψ.inverse y) = l (κ y.1) + m y.2 := by
      rw [hB, ContinuousLinearMap.comp_apply, hΨ.isInvertible.self_apply_inverse]
      rfl
    rw [map_add, h4]
    exact congrArg₂ (· + ·) (hBB _) (hBB _)
  have hcomm : ∀ y, Ψ.inverse (K₀ y.1, K y.2) = K' (Ψ.inverse y) := fun y =>
    DFunLike.congr_fun hΨ.inverse.comm y
  have hm' : ∀ w, m' (K w) = K' (m' w) := fun w => by
    have h4 := hcomm (0, w)
    rw [← hinv, ← hinv] at h4
    simpa using h4
  have hl' : ∀ u, l' (κ (K₀ u)) = K' (l' (κ u)) := fun u => by
    have h4 := hcomm (u, 0)
    rw [← hinv, ← hinv] at h4
    simpa using h4
  have hDJ : IsAlmostComplex J J' D := by
    rw [IsAlmostComplex, hD, sub_self]
    exact zero_mem _
  have h4 : (border D l' m').IsInvertible := by
    have h5 : border D l' m' = (ContinuousLinearMap.id ℝ F).prodMap B.inverse ∘L border D l m := by
      ext <;> simp [l', m']
    rw [h5]
    exact (ContinuousLinearMap.IsInvertible.prodMap ⟨.refl ℝ F, rfl⟩ hBi.inverse).comp h
  have key := complexSign_border_comp hJ hJ' hK hK' h4 hDJ hBi
  rw [hl, hm] at key
  rw [key]
  -- the conditions can be made complex linear
  have hJx : ∀ x, J (J x) = -x := DFunLike.congr_fun hJ
  have hKv : ∀ v, K' (K' v) = -v := DFunLike.congr_fun hK'
  set l₁ : E →L[ℝ] V := (1 / 2 : ℝ) • (l' - K' ∘L l' ∘L J)
  have hl₁ : ∀ x, D x = 0 → l₁ x = l' x := fun x hx => by
    obtain ⟨u, rfl⟩ := hker' x hx
    have h5 : J (κ u) = κ (K₀ u) := (DFunLike.congr_fun hκJ u).symm
    show (1 / 2 : ℝ) • (l' (κ u) - K' (l' (J (κ u)))) = _
    rw [h5, hl', hKv, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  rw [← complexSign_border_congr hJ hJ' hK hK' h4 hDJ hl₁, complexSign_of_isComplexIso
    (prodMap_comp_self hJ hK) ⟨isInvertible_border_congr h4 hl₁, ?_⟩, one_mul]
  refine ContinuousLinearMap.ext fun x => Prod.ext (DFunLike.congr_fun hD x.1) ?_
  show (1 / 2 : ℝ) • (l' (J x.1) - K' (l' (J (J x.1)))) + m' (K x.2) =
    K' ((1 / 2 : ℝ) • (l' x.1 - K' (l' (J x.1))) + m' x.2)
  rw [hJx, hm', map_add, map_smul, map_sub, hKv, map_neg, map_neg]
  congr 2
  abel

end FurtherProofs.PropertyP
