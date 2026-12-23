/-
Symmetries with a square root keep the complex signs of pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairsTogether

/-!
# Symmetries with a square root

A symmetry of operators may become a square if one adds a further summand on which it does nothing.
If the square root respects the complex structures of pairs, then the symmetry keeps the complex
signs of pairs.

## Main result

* `FurtherProofs.InstantonKnot.pairSign_carried_of_square`: **such symmetries keep the signs**.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Map

variable {X Y X' Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] {A s : X →L[ℝ] X} {B t : Y →L[ℝ] Y} {f : X →L[ℝ] Y} {A' s' : X' →L[ℝ] X'}
  {B' t' : Y' →L[ℝ] Y'} {f' : Y' →L[ℝ] X'}

/-- Maps which commute with two operators respect the complex structure of pairs. -/
private theorem pairStructure_map (hA : ∀ u, B (f u) = f (A u)) (hs : ∀ u, t (f u) = f (s u))
    (x : X × X) :
    pairStructure B t (f x.1, f x.2) = (f (pairStructure A s x).1, f (pairStructure A s x).2) := by
  simp only [pairStructure_apply, hA, hs, map_sub]

/-- The square of the complex structure on a smaller space. -/
private theorem pairStructure_comp_self_of_map (hf : Function.Injective f)
    (hA : ∀ u, B (f u) = f (A u)) (hs : ∀ u, t (f u) = f (s u))
    (h : pairStructure B t ∘L pairStructure B t = -.id ℝ (Y × Y)) :
    pairStructure A s ∘L pairStructure A s = -.id ℝ (X × X) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 := DFunLike.congr_fun h (f x.1, f x.2)
  rw [ContinuousLinearMap.comp_apply, pairStructure_map hA hs, pairStructure_map hA hs] at h1
  refine Prod.ext (hf ((congrArg Prod.fst h1).trans ?_)) (hf ((congrArg Prod.snd h1).trans ?_)) <;>
    simp

/-- Operators on smaller spaces are complex linear in pairs, too. -/
private theorem isAlmostComplex_of_map (hA : ∀ u, B (f u) = f (A u)) (hs : ∀ u, t (f u) = f (s u))
    (hA' : ∀ w, A' (f' w) = f' (B' w)) (hs' : ∀ w, s' (f' w) = f' (t' w)) {K L : Y →L[ℝ] Y'}
    {D D' : X →L[ℝ] X'} (hD : ∀ u, D u = f' (K (f u))) (hD' : ∀ u, D' u = f' (L (f u)))
    (h : IsAlmostComplex (pairStructure B t) (pairStructure B' t') (K.prodMap L)) :
    IsAlmostComplex (pairStructure A s) (pairStructure A' s') (D.prodMap D') := by
  have h1 : f.prodMap f ∘L pairStructure A s = pairStructure B t ∘L f.prodMap f :=
    ContinuousLinearMap.ext fun x => (pairStructure_map hA hs x).symm
  have h2 : f'.prodMap f' ∘L pairStructure B' t' = pairStructure A' s' ∘L f'.prodMap f' :=
    ContinuousLinearMap.ext fun x => (pairStructure_map hA' hs' x).symm
  exact (congrArg (IsAlmostComplex _ _) (ContinuousLinearMap.ext fun x =>
    Prod.ext (hD x.1).symm (hD' x.2).symm)).mp ((h.comp_right h1).comp_left h2)

end Map

variable {E₁ F₁ E₂ F₂ E F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A₁ s₁ : E₁ →L[ℝ] E₁} {A₁' s₁' : F₁ →L[ℝ] F₁}
  {A₂ s₂ : E₂ →L[ℝ] E₂} {A₂' s₂' : F₂ →L[ℝ] F₂} {A s : E →L[ℝ] E} {A' s' : F →L[ℝ] F}
  {e : (E₁ × E₂) ≃L[ℝ] E} {e' : (F₁ × F₂) ≃L[ℝ] F} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
  {a₁ : E₁ ≃L[ℝ] E₁} {b₁ : F₁ ≃L[ℝ] F₁} {p q p' q' r m : ℕ}
  {S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)} {S' : E₁ × (Fin p' → ℝ) →L[ℝ] F₁ × (Fin q' → ℝ)}
  {R : E₂ × (Fin r → ℝ) →L[ℝ] F₂ × (Fin m → ℝ)}

/-- Limits of operators of finite rank, side by side. -/
theorem mem_approximable_of_sum {L : E₁ →L[ℝ] F₁} {L' : E₂ →L[ℝ] F₂} {K : E →L[ℝ] F}
    (hL : L ∈ approximable E₁ F₁) (hL' : L' ∈ approximable E₂ F₂)
    (h : ∀ u, K (e u) = e' (L.prodMap L' u)) : K ∈ approximable E F :=
  (congrArg (· ∈ approximable E F) (ContinuousLinearMap.ext fun y =>
    (h (e.symm y)).symm.trans (congrArg K (e.apply_symm_apply y)))).mp
      (comp_mem_approximable e'.toContinuousLinearMap (mem_approximable_comp
        (prodMap_mem_approximable hL hL') e.symm.toContinuousLinearMap))

/-- The complex structures of the summands. -/
private theorem pairStructure_comp_self_of_sum (hA : ∀ u, A (e u) = e (A₁.prodMap A₂ u))
    (hs : ∀ u, s (e u) = e (s₁.prodMap s₂ u))
    (hJ : pairStructure A s ∘L pairStructure A s = -.id ℝ (E × E)) :
    pairStructure A₁ s₁ ∘L pairStructure A₁ s₁ = -.id ℝ (E₁ × E₁) ∧
      pairStructure A₂ s₂ ∘L pairStructure A₂ s₂ = -.id ℝ (E₂ × E₂) := by
  have h := pairStructure_comp_self_of_map (f := (e : E₁ × E₂ →L[ℝ] E)) e.injective hA hs hJ
  exact ⟨pairStructure_comp_self_of_map (f := .inl ℝ E₁ E₂) LinearMap.inl_injective
    (fun u => Prod.ext rfl (map_zero A₂)) (fun u => Prod.ext rfl (map_zero s₂)) h,
    pairStructure_comp_self_of_map (f := .inr ℝ E₁ E₂) LinearMap.inr_injective
      (fun u => Prod.ext (map_zero A₁) rfl) (fun u => Prod.ext (map_zero s₁) rfl) h⟩

/-- Operators on sums, in coordinates of the sum. -/
private theorem symm_map (h : ∀ w, A' (e' w) = e' (A₁'.prodMap A₂' w)) (y : F) :
    A₁'.prodMap A₂' (e'.symm y) = e'.symm (A' y) :=
  e'.eq_symm_apply.2 ((h _).symm.trans (congrArg A' (e'.apply_symm_apply y)))

/-- Sums of operators in other coordinates. -/
theorem corner_carried_together (u : E₁ × E₂) :
    corner (carried e e' (together S R)) (e u) = e' ((corner S).prodMap (corner R) u) := by
  rw [corner_carried, corner_together]
  exact congrArg (fun v => e' ((corner S).prodMap (corner R) v)) (e.symm_apply_apply u)

/-- Sums of operators which are complex linear in pairs, and their summands. -/
private theorem isAlmostComplex_of_sum (hA : ∀ u, A (e u) = e (A₁.prodMap A₂ u))
    (hs : ∀ u, s (e u) = e (s₁.prodMap s₂ u)) (hA' : ∀ w, A' (e' w) = e' (A₁'.prodMap A₂' w))
    (hs' : ∀ w, s' (e' w) = e' (s₁'.prodMap s₂' w)) {D D' : E₁ →L[ℝ] F₁} {L L' : E₂ →L[ℝ] F₂}
    {K K' : E →L[ℝ] F} (hK : ∀ u, K (e u) = e' (D.prodMap L u))
    (hK' : ∀ u, K' (e u) = e' (D'.prodMap L' u))
    (h : IsAlmostComplex (pairStructure A s) (pairStructure A' s') (K.prodMap K')) :
    IsAlmostComplex (pairStructure (A₁.prodMap A₂) (s₁.prodMap s₂)) (pairStructure
        (A₁'.prodMap A₂') (s₁'.prodMap s₂')) ((D.prodMap L).prodMap (D'.prodMap L')) ∧
      IsAlmostComplex (pairStructure A₁ s₁) (pairStructure A₁' s₁') (D.prodMap D') ∧
      IsAlmostComplex (pairStructure A₂ s₂) (pairStructure A₂' s₂') (L.prodMap L') := by
  have h1 := isAlmostComplex_of_map (f := (e : E₁ × E₂ →L[ℝ] E))
    (f' := (e'.symm : F →L[ℝ] F₁ × F₂)) hA hs (symm_map hA') (symm_map hs')
    (fun u => e'.eq_symm_apply.2 (hK u).symm) (fun u => e'.eq_symm_apply.2 (hK' u).symm) h
  exact ⟨h1, isAlmostComplex_of_map (f := .inl ℝ E₁ E₂) (f' := .fst ℝ F₁ F₂)
    (fun u => Prod.ext rfl (map_zero A₂)) (fun u => Prod.ext rfl (map_zero s₂)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h1,
    isAlmostComplex_of_map (f := .inr ℝ E₁ E₂) (f' := .snd ℝ F₁ F₂)
      (fun u => Prod.ext (map_zero A₁) rfl) (fun u => Prod.ext (map_zero s₁) rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h1⟩

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- The signs of sums of operators in other coordinates. -/
private theorem exists_pairSign_carried_together
    (hJ : pairStructure A s ∘L pairStructure A s = -.id ℝ (E × E))
    (hJ' : pairStructure A' s' ∘L pairStructure A' s' = -.id ℝ (F × F))
    (hA : ∀ u, A (e u) = e (A₁.prodMap A₂ u)) (hs : ∀ u, s (e u) = e (s₁.prodMap s₂ u))
    (hA' : ∀ w, A' (e' w) = e' (A₁'.prodMap A₂' w)) (hs' : ∀ w, s' (e' w) = e' (s₁'.prodMap s₂' w))
    (hS : S.IsInvertible) (hR : R.IsInvertible)
    (hc : IsAlmostComplex (pairStructure A s) (pairStructure A' s')
      ((corner (carried e e' (together S R))).prodMap (corner (carried e e' (together S R))))) :
    ∃ c : ℤ, c * c = 1 ∧ ∀ S' : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ), S'.IsInvertible →
      IsAlmostComplex (pairStructure A s) (pairStructure A' s') ((corner (carried e e'
        (together S R))).prodMap (corner (carried e e' (together S' R)))) →
      pairSign (pairStructure A s) (pairStructure A' s') (carried e e' (together S R))
        (carried e e' (together S' R)) =
          c * pairSign (pairStructure A₁ s₁) (pairStructure A₁' s₁') S S' := by
  have g := pairStructure_comp_self_of_sum hA hs hJ
  have g' := pairStructure_comp_self_of_sum hA' hs' hJ'
  have hS₀ (S' : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)) (u) :=
    corner_carried_together (e := e) (e' := e') (S := S') (R := R) u
  obtain ⟨c, hc, h1⟩ := exists_pairSign_together g.1 g'.1 g.2 g'.2 hS hR
    (isAlmostComplex_of_sum hA hs hA' hs' (hS₀ S) (hS₀ S) hc).2.2 p q
  refine ⟨c, hc, fun S' hS' h => ?_⟩
  have h2 := isAlmostComplex_of_sum hA hs hA' hs' (hS₀ S) (hS₀ S') h
  rw [← corner_together, ← corner_together] at h2
  rw [← h1 S' hS' h2.2.1]
  exact pairSign_carried
    (pairStructure_comp_self_of_map (f := (e : E₁ × E₂ →L[ℝ] E)) e.injective hA hs hJ)
    (pairStructure_comp_self_of_map (f := (e' : F₁ × F₂ →L[ℝ] F)) e'.injective hA' hs' hJ')
    (isInvertible_together hS hR) (isInvertible_together hS' hR) h2.1
    (pairStructure_map (f := (e : E₁ × E₂ →L[ℝ] E)) hA hs)
    (pairStructure_map (f := (e' : F₁ × F₂ →L[ℝ] F)) hA' hs')

section

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- The square commutes with the summands of operators with which its root commutes. -/
private theorem square_comm (ha : ∀ u, a (a (e u)) = e (a₁ u.1, u.2))
    (hA : ∀ u, A (e u) = e (A₁.prodMap A₂ u)) (hAa : ∀ u, A (a u) = a (A u)) (u : E₁) :
    A₁ (a₁ u) = a₁ (A₁ u) := by
  have h := (hA (a₁ u, 0)).symm.trans ((congrArg A (ha (u, 0)).symm).trans ((hAa _).trans
    ((congrArg a ((hAa _).trans (congrArg a (hA (u, 0))))).trans (ha _))))
  exact congrArg Prod.fst (e.injective h)

/-- Sums of operators which are complex linear up to limits of operators of finite rank. -/
private theorem isAlmostComplex_carried_together (hA : ∀ u, A (e u) = e (A₁.prodMap A₂ u))
    (hA' : ∀ w, A' (e' w) = e' (A₁'.prodMap A₂' w)) (hS : IsAlmostComplex A₁ A₁' (corner S))
    (hR : IsAlmostComplex A₂ A₂' (corner R)) :
    IsAlmostComplex A A' (corner (carried e e' (together S R))) :=
  mem_approximable_of_sum (e := e) (e' := e') hS hR fun u => by
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hA,
      corner_carried_together, corner_carried_together, hA', ← map_sub]
    rfl

/-- Isomorphisms which respect complex structures carry complex linear operators along. -/
private theorem isAlmostComplex_comp (hA : ∀ u, A (a u) = a (A u))
    (hA' : ∀ w, A' (b w) = b (A' w)) {L : E →L[ℝ] F} (hL : IsAlmostComplex A A' L) :
    IsAlmostComplex A A' (b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap) := by
  refine (hL.comp_right (ContinuousLinearMap.ext fun u => a.injective ?_)).comp_left
    (ContinuousLinearMap.ext fun w => (hA' w).symm)
  change a (a.symm (A u)) = a (A (a.symm u))
  rw [← hA, a.apply_symm_apply, a.apply_symm_apply]

/-- The square carries sums of operators along. -/
private theorem carried_carried (ha : ∀ u, a (a (e u)) = e (a₁ u.1, u.2))
    (hb : ∀ w, b (b (e' w)) = e' (b₁ w.1, w.2)) (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)) :
    carried a b (carried a b (carried e e' (together S R))) =
      carried e e' (together (carried a₁ b₁ S) R) := by
  refine ContinuousLinearMap.ext fun ⟨y, d⟩ => ?_
  obtain ⟨⟨x, z⟩, rfl⟩ := e.surjective y
  obtain ⟨x, rfl⟩ := a₁.surjective x
  obtain ⟨⟨c, d⟩, rfl⟩ := (append p r).surjective d
  have h : a.symm (a.symm (e (a₁ x, z))) = e (x, z) := by
    rw [← ha (x, z), a.symm_apply_apply, a.symm_apply_apply]
  simp [carried, h, together_apply, hb]

end

variable [CompleteSpace E] [CompleteSpace F]

/-- **Symmetries with a square root** keep the complex signs of pairs: with a further summand, `a₁`
and `b₁` are the squares of `a` and `b`, which respect the complex structures of pairs. -/
theorem pairSign_carried_of_square
    (hJ : pairStructure A s ∘L pairStructure A s = -.id ℝ (E × E))
    (hJ' : pairStructure A' s' ∘L pairStructure A' s' = -.id ℝ (F × F))
    (hA : ∀ u, A (e u) = e (A₁.prodMap A₂ u)) (hs : ∀ u, s (e u) = e (s₁.prodMap s₂ u))
    (hA' : ∀ w, A' (e' w) = e' (A₁'.prodMap A₂' w)) (hs' : ∀ w, s' (e' w) = e' (s₁'.prodMap s₂' w))
    (hAa : ∀ u, A (a u) = a (A u)) (hsa : ∀ u, s (a u) = a (s u)) (hAb : ∀ w, A' (b w) = b (A' w))
    (hsb : ∀ w, s' (b w) = b (s' w)) (ha : ∀ u, a (a (e u)) = e (a₁ u.1, u.2))
    (hb : ∀ w, b (b (e' w)) = e' (b₁ w.1, w.2)) (hR : R.IsInvertible)
    (cR : IsAlmostComplex A₂ A₂' (corner R)) {𝒟 : Set (E →L[ℝ] F)}
    (hab : ∀ L ∈ 𝒟, b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap ∈ 𝒟)
    (h𝒟 : ∀ L ∈ 𝒟, ∀ L' ∈ 𝒟, IsAlmostComplex A A' L → IsAlmostComplex A A' L' →
      IsAlmostComplex (pairStructure A s) (pairStructure A' s') (L.prodMap L'))
    (hS : S.IsInvertible)
    (kS : IsAlmostComplex A₁ A₁' (corner S) ∧ corner (carried e e' (together S R)) ∈ 𝒟)
    (hS' : S'.IsInvertible)
    (kS' : IsAlmostComplex A₁ A₁' (corner S') ∧ corner (carried e e' (together S' R)) ∈ 𝒟) :
    pairSign (pairStructure A₁ s₁) (pairStructure A₁' s₁') S (carried a₁ b₁ S') =
      pairSign (pairStructure A₁ s₁) (pairStructure A₁' s₁') S S' := by
  have g := (pairStructure_comp_self_of_sum hA hs hJ).1
  have g' := (pairStructure_comp_self_of_sum hA' hs' hJ').1
  have hA₁ := square_comm ha hA hAa
  have hA₁' := square_comm hb hA' hAb
  have k {p q : ℕ} {X : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)}
      (hX : IsAlmostComplex A₁ A₁' (corner X) ∧ corner (carried e e' (together X R)) ∈ 𝒟) :
      IsAlmostComplex A₁ A₁' (corner (carried a₁ b₁ X)) ∧
        corner (carried e e' (together (carried a₁ b₁ X) R)) ∈ 𝒟 := by
    rw [← carried_carried ha hb, corner_carried, corner_carried, corner_carried]
    exact ⟨isAlmostComplex_comp hA₁ hA₁' hX.1, hab _ (hab _ hX.2)⟩
  have f₀ {p q p' q' : ℕ} {X : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)}
      {X' : E₁ × (Fin p' → ℝ) →L[ℝ] F₁ × (Fin q' → ℝ)}
      (hX : IsAlmostComplex A₁ A₁' (corner X) ∧ corner (carried e e' (together X R)) ∈ 𝒟)
      (hX' : IsAlmostComplex A₁ A₁' (corner X') ∧ corner (carried e e' (together X' R)) ∈ 𝒟) :
      IsAlmostComplex (pairStructure A s) (pairStructure A' s')
        ((corner (carried e e' (together X R))).prodMap (corner (carried e e' (together X' R)))) :=
    h𝒟 _ hX.2 _ hX'.2 (isAlmostComplex_carried_together hA hA' hX.1 cR)
      (isAlmostComplex_carried_together hA hA' hX'.1 cR)
  have f {p q p' q' : ℕ} {X : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)}
      {X' : E₁ × (Fin p' → ℝ) →L[ℝ] F₁ × (Fin q' → ℝ)}
      (hX : IsAlmostComplex A₁ A₁' (corner X) ∧ corner (carried e e' (together X R)) ∈ 𝒟)
      (hX' : IsAlmostComplex A₁ A₁' (corner X') ∧ corner (carried e e' (together X' R)) ∈ 𝒟) :
      IsAlmostComplex (pairStructure A₁ s₁) (pairStructure A₁' s₁')
        ((corner X).prodMap (corner X')) :=
    (isAlmostComplex_of_sum hA hs hA' hs' corner_carried_together corner_carried_together
      (f₀ hX hX')).2.1
  -- the sign of `S` beside itself
  have h1 : pairSign (pairStructure A₁ s₁) (pairStructure A₁' s₁') S (carried a₁ b₁ S) =
      pairSign (pairStructure A₁ s₁) (pairStructure A₁' s₁') S S := by
    have h2 := isAlmostComplex_carried_together hA hA' kS.1 cR
    have i : (carried e e' (together S R)).IsInvertible :=
      isInvertible_carried (isInvertible_together hS hR)
    have h3 := pairSign_carried_carried (a := a) (b := b) hJ hJ' i
      (pairStructure_map (f := (a : E →L[ℝ] E)) hAa hsa)
      (pairStructure_map (f := (b : F →L[ℝ] F)) hAb hsb) (f₀ kS kS)
      (by
        rw [corner_carried (a := a) (b := b)]
        exact h𝒟 _ kS.2 _ (hab _ kS.2) h2 (isAlmostComplex_comp hAa hAb h2))
      (by
        rw [carried_carried ha hb]
        exact f₀ kS (k kS))
    rw [carried_carried ha hb] at h3
    obtain ⟨c, hc, h4⟩ := exists_pairSign_carried_together hJ hJ' hA hs hA' hs' hS hR (f₀ kS kS)
    rw [h4 _ (isInvertible_carried hS) (f₀ kS (k kS)), h4 S hS (f₀ kS kS)] at h3
    linear_combination c * h3 - (pairSign (pairStructure A₁ s₁) (pairStructure A₁' s₁') S
      (carried a₁ b₁ S) - pairSign (pairStructure A₁ s₁) (pairStructure A₁' s₁') S S) * hc
  -- the symmetry may be applied to the first operator
  obtain ⟨c, -, h2⟩ := exists_pairSign_eq_mul g g' hS (isInvertible_carried (a := a₁) (b := b₁) hS)
  have h3 {p q : ℕ} {X : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)}
      (hX : IsAlmostComplex A₁ A₁' (corner X) ∧ corner (carried e e' (together X R)) ∈ 𝒟)
      (i : X.IsInvertible) := (pairSign_carried g g' hS i (f kS hX)
        (pairStructure_map (f := (a₁ : E₁ →L[ℝ] E₁)) hA₁ (square_comm ha hs hsa))
        (pairStructure_map (f := (b₁ : F₁ →L[ℝ] F₁)) hA₁' (square_comm hb hs' hsb))).symm.trans
          (h2 (isInvertible_carried i) (f kS (k hX)) (f (k kS) (k hX)))
  have h4 := h3 kS hS
  have h5 : c = 1 := by
    rw [h1] at h4
    rcases pairSign_eq_one_or g g' hS hS (f kS kS) with h | h <;> rw [h] at h4 <;> linarith
  rw [h3 kS' hS', h5, one_mul]

end FurtherProofs.InstantonKnot
