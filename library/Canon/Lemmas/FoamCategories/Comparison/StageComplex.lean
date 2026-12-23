/-
The image of the complex of a diagram with values in the terms of a split family.
-/
import Canon.Lemmas.FoamCategories.Comparison.ReflectedDiagram
import Canon.Lemmas.FoamCategories.Comparison.ResolutionModel

/-!
# The homology of the image of a diagram from its values

Let a covariant functor take on the summands of the complex of a diagram the homology of the
terms of tuples of states of split factors, these terms having homological degree zero, and on the
differentials the steps with units and signs.  Then the homology of the image is the homology of
the tensor product of the factors, moved by the constant between the two degrees.

* `FoamCat.nonempty_homology_of_values`: **the homology**.
-/

open CategoryTheory CategoryTheory.Bicategory KacMoody FoamCat.ColouredKR

noncomputable section

namespace FoamCat

/-- Factors of homological degree zero have no homology in other degrees. -/
theorem ColouredKR.homologyPart_eq_bot_of_degree {k σ : Type} [CommRing k] {wt : σ → ℤ} {m : ℕ}
    {F : Fin m → Factor k σ} (h0 : ∀ l g, (F l).homDegree g = 0) (ε : ZMod 2) {d : ℤ}
    (hd : d ≠ 0) (j : ℤ) : homologyPart F wt ε d j = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [show x = 0 from Finsupp.ext fun g => ((hx.1 g).1 fun h => hd (h.2.symm.trans
    (Finset.sum_eq_zero fun l _ => h0 l (g l))))]
  exact map_zero _

variable {k : Type} [Field k] {n s m : ℕ} {σ : Type} {wt : σ → ℤ} {F : Fin m → Factor k σ}
  {S : Fin m → Type} [∀ l, Fintype (S l)] {P : ∀ l, StateSplit (F l) (S l)}

/-- **The homology of the image of a diagram from its values on the summands and the steps.** -/
theorem nonempty_homology_of_values (D : LinkDiagram n) (hD : ∀ l ∈ D.1, IsForwardLayer l)
    (G : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) ⥤ ModuleCat.{0} k) [G.Additive]
    (hν : ∀ l (u : S l → S l → kˣ), ∃ ν : S l → kˣ,
      ∀ t t', (P l).degree t' = (P l).degree t + 1 → ν t' = u t t' * ν t)
    {γ : ℤ} (hT : IsTotalComplex F wt γ)
    (hflip : ∀ l g h, (F l).d g h ≠ 0 → (F l).parity h = (F l).parity g + 1)
    (hG : ∀ l, (F l).IsDeltaGraded wt) (hterm : ∀ l t g, ((P l).term t).homDegree g = 0)
    (E : PathState D.1 ≃ ∀ l, S l) (a : ℤ)
    (hdeg : ∀ τ, ∑ l, (P l).degree (E τ l) = pathDegree τ + a) (ε : ZMod 2) (j : ℤ)
    (u : ∀ l, S l → S l → kˣ) {π : Fin m → ℕ} (hπ : Function.Injective π)
    (r : (∀ l, S l) → (∀ l, S l) → k)
    (hr : ∀ x x' : ∀ l, S l, ∀ i, (∀ l ≠ i, x' l = x l) →
      (P i).degree (x' i) = (P i).degree (x i) + 1 →
        r x x' = (u i (x i) (x' i) : k) * ((Int.negOnePow
          ((∑ l ∈ Finset.univ.filter (fun l => π l < π i), (P l).degree (x l)) +
            ∑ l ∈ Finset.univ.filter (· < i), (P l).degree (x l)) : ℤ) : k))
    (value : ∀ τ, G.obj (pathTerm k s D.1 [] [] D.2 τ) ≃ₗ[k]
      homologyPart (splitTerms P (E τ)) wt (ε + ∑ l, (P l).parityShift) 0
        (j + ∑ l, -(P l).qShift (E τ l)))
    (hstep : ∀ τ τ', pathDegree τ' = pathDegree τ + 1 →
      ∀ (y : G.obj (pathTerm k s D.1 [] [] D.2 τ)) (x : Total (splitTerms P (E τ))),
        (value τ y : Total (splitTerms P (E τ)) ⧸ boundaryPart (splitTerms P (E τ))) =
          Submodule.Quotient.mk x →
        (value τ' (G.map (pathStep k s D.1 [] [] D.2 τ τ') y) :
            Total (splitTerms P (E τ')) ⧸ boundaryPart (splitTerms P (E τ'))) =
          Submodule.Quotient.mk (r (E τ) (E τ') • splitStep P (E τ) (E τ') x))
    (i : ℤ) :
    Nonempty ((((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (killedDiagram k s D).1).homology i) ≃ₗ[k] totalHomology F wt ε (i + a) j) := by
  classical
  let X := fun (i : ℤ) (t : ∀ l, S l) => homologyPart (splitTerms P t) wt
    (ε + ∑ l, (P l).parityShift) (i + a + ∑ l, -(P l).degree (t l))
    (j + ∑ l, -(P l).qShift (t l))
  have hcast : ∀ i τ, pathDegree τ = i → homologyPart (splitTerms P (E τ)) wt
      (ε + ∑ l, (P l).parityShift) 0 (j + ∑ l, -(P l).qShift (E τ l)) = X i (E τ) := fun i τ h => by
    have e : (0 : ℤ) = i + a + ∑ l, -(P l).degree (E τ l) := by
      rw [Finset.sum_neg_distrib, hdeg τ, h, add_neg_cancel]
    simp only [X]
    rw [← e]
  have h₀ : ∀ i τ, pathDegree τ ≠ i → Subsingleton (X i (E τ)) := fun i τ h => by
    rw [Submodule.subsingleton_iff_eq_bot]
    refine homologyPart_eq_bot_of_degree (fun l g => hterm l _ g) _ ?_ _
    rw [Finset.sum_neg_distrib, hdeg τ]
    omega
  let e : ∀ i τ, pathDegree τ = i → (G.obj (pathTerm k s D.1 [] [] D.2 τ) ≃ₗ[k] X i (E τ)) :=
    fun i τ h => (value τ).trans (LinearEquiv.ofEq _ _ (hcast i τ h))
  let W := fun (i : ℤ) (τ : PathState D.1) => ↥(X i (E τ))
  let _ : ∀ i τ, AddCommGroup (W i τ) := fun i τ => Submodule.addCommGroup _
  let _ : ∀ i τ, Module k (W i τ) := fun i τ => Submodule.module _
  let St : ∀ i τ τ', X i (E τ) →ₗ[k] X (i + 1) (E τ') := fun i τ τ' =>
    if h : pathDegree τ = i ∧ pathDegree τ' = i + 1 then
      (e (i + 1) τ' h.2).toLinearMap ∘ₗ (G.map (pathStep k s D.1 [] [] D.2 τ τ')).hom ∘ₗ
        (e i τ h.1).symm.toLinearMap
    else 0
  obtain ⟨Ψ, hΨ⟩ := exists_mappedEquiv (k := k) (s := s) D hD G (W := W) e h₀ St
    fun i τ τ' h h' x => by simp [St, h, h']
  have key : ∀ (i : ℤ) τ τ' (z : X i (E τ)) (x : Total (splitTerms P (E τ))),
      (z : Total (splitTerms P (E τ)) ⧸ boundaryPart (splitTerms P (E τ))) =
        Submodule.Quotient.mk x →
      (St i τ τ' z : Total (splitTerms P (E τ')) ⧸ boundaryPart (splitTerms P (E τ'))) =
        Submodule.Quotient.mk (r (E τ) (E τ') • splitStep P (E τ) (E τ') x) := by
    intro i τ τ' z x hz
    by_cases hd : pathDegree τ' = pathDegree τ + 1
    · by_cases h : pathDegree τ = i
      · have h' : pathDegree τ' = i + 1 := by omega
        simp only [St, dif_pos (And.intro h h'), LinearMap.comp_apply]
        exact hstep τ τ' hd _ x ((congrArg Subtype.val ((e i τ h).apply_symm_apply z)).trans hz)
      · have hz0 : z = 0 := @Subsingleton.elim _ (h₀ i τ h) _ _
        subst hz0
        simp only [St, dif_neg fun hh : pathDegree τ = i ∧ pathDegree τ' = i + 1 => h hh.1]
        refine Eq.trans ?_ (hstep τ τ' hd 0 x (by rw [map_zero]; exact hz))
        exact (congrArg Subtype.val
          ((congrArg (value τ') (map_zero _)).trans (map_zero _))).symm
    · have hne : ¬ ∃ i, (∀ l ≠ i, E τ' l = E τ l) ∧
          (P i).degree (E τ' i) = (P i).degree (E τ i) + 1 := by
        rintro ⟨c, hc, hc'⟩
        refine hd ?_
        have := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ c)
          (fun l => (P l).degree (E τ' l))
        rw [hdeg, hc', Finset.sum_congr rfl fun l hl => by
          rw [hc l (by simpa using hl)]] at this
        have h2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ c)
          (fun l => (P l).degree (E τ l))
        rw [hdeg] at h2
        omega
      rw [splitStep_eq_zero hG hne, LinearMap.zero_apply, smul_zero]
      simp only [St, dif_neg fun hh : pathDegree τ = i ∧ pathDegree τ' = i + 1 =>
        hd (by omega)]
      rfl
  let Ψ' := fun i => (Ψ i).trans (LinearEquiv.piCongrLeft k (fun t => X i t) E)
  have hΨ' : ∀ i y τ, Ψ' i y (E τ) = Ψ i y τ := fun i y τ =>
    Equiv.piCongrLeft_apply_apply (fun t => ↥(X i t)) E (Ψ i y) τ
  let K := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (killedDiagram k s D).1
  have hpos : ∀ i : ℤ, (fun t => X (i + -a) t) = fun t => homologyPart (splitTerms P t) wt
      (ε + ∑ l, (P l).parityShift) (i + ∑ l, -(P l).degree (t l))
      (j + ∑ l, -(P l).qShift (t l)) := fun i => by
    simp only [X, neg_add_cancel_right]
  suffices f : Nonempty (K.homology i ≃ₗ[k] totalHomology F wt ε (i - -a) j) by
    rwa [sub_neg_eq_add] at f
  refine nonempty_homology_equiv_totalHomology_of_units P hν hT hflip hG K (-a) ε j u hπ r hr
    (fun i => (Ψ' (i + -a)).trans (LinearEquiv.piCongrRight fun t =>
      LinearEquiv.ofEq _ _ (congrFun (hpos i) t)))
    (fun i i' hi y x hx t' => ?_) i
  obtain rfl := hi
  have hi' : i + 1 + -a = i + -a + 1 := by omega
  obtain ⟨τ', rfl⟩ := E.surjective t'
  have hd := hΨ (i + -a) y τ'
  show ((Ψ' (i + 1 + -a) (K.d (i + -a) (i + 1 + -a) y) (E τ')) :
      Total (splitTerms P (E τ')) ⧸ boundaryPart (splitTerms P (E τ'))) = _
  rw [hΨ']
  generalize i + 1 + -a = i₁ at hi' ⊢
  subst hi'
  rw [hd, Submodule.coe_sum, ← Submodule.mkQ_apply, map_sum, ← E.sum_comp]
  refine Finset.sum_congr rfl fun τ _ => key _ τ τ' _ _ ?_
  exact (congrArg Subtype.val (hΨ' (i + -a) y τ)).symm.trans (hx (E τ))

end FoamCat

end
