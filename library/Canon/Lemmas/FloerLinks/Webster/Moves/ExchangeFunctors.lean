/-
Distant cups, caps and crossings exchanged, from products of their bimodules.
-/
import Canon.Lemmas.FloerLinks.Webster.DiagramFunctor
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FloerLinks.Webster.Moves.CupExchange
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeBimodules
import Canon.Lemmas.FloerLinks.Webster.Moves.TensorShift

/-!
# Exchanges of distant cups, caps and crossings

On every block the two sides of such an exchange are shifted derived tensor products with two
products of bimodules. So the functors agree once the products are isomorphic and neither has
higher `Tor` between its factors. Where a cup followed by a distant cap passes through a block
that the other order does not have, both sides vanish.

## Main results

* `FloerLinks.Webster.hasFirstCrossingCup_of_exchange`,
  `FloerLinks.Webster.hasFirstCrossingCap_of_exchange`,
  `FloerLinks.Webster.hasFirstCupCap_of_exchange`: the exchanges at the left end of a row from
  the statements about their bimodules there.
* `FloerLinks.Webster.functorsAgree_cup_cup`, `FloerLinks.Webster.functorsAgree_cap_cap`:
  two fields of `HasDiagramMoves`.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

/-- The functor of a diagram whose lower row is renamed, through one of the diagram. -/
theorem exists_isDiagramFunctor_of_castRows {n m : ℕ} {r r' : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} (e : r = r') (T : Diagram r s)
    {Φ : Cat C Q D (labels C w r') ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w (castRows e rfl T) Φ) :
    ∃ Ψ, IsDiagramFunctor C D Q w T Ψ ∧
      Nonempty (Φ ≅ castFunctor (congrArg (labels C w) e).symm ⋙ Ψ) := by
  subst e
  exact ⟨Φ, h, ⟨(Functor.leftUnitor Φ).symm⟩⟩

/-- The functor of a single slice after another one. -/
theorem nonempty_iso_comp_of_nil {l : ℕ} {ls : Fin l → I → ℕ} {m : ℕ}
    {s : Fin m → (I → ℕ) × Bool} {l' : ℕ} {ls' : Fin l' → I → ℕ}
    {Φ : Cat C Q D ls ⥤ Cat C Q D (labels C w s)} {Φ₁ : Cat C Q D ls ⥤ Cat C Q D ls'}
    {Φ₂ Φ₂₁ : Cat C Q D ls' ⥤ Cat C Q D (labels C w s)}
    {Φ₂₂ : Cat C Q D (labels C w s) ⥤ Cat C Q D (labels C w s)}
    (e : Φ ≅ Φ₁ ⋙ Φ₂) (e' : Φ₂ ≅ Φ₂₁ ⋙ Φ₂₂)
    (h : IsDiagramFunctor C D Q w (.nil s) Φ₂₂) : Nonempty (Φ ≅ Φ₁ ⋙ Φ₂₁) := by
  obtain ⟨e₀⟩ := splitsFirst h
  exact ⟨e ≪≫ Functor.isoWhiskerLeft Φ₁
    (e' ≪≫ Functor.isoWhiskerLeft Φ₂₁ e₀ ≪≫ Functor.rightUnitor Φ₂₁)⟩

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- An identification moves to the other side of an isomorphism. -/
theorem nonempty_comp_castFunctor_iso {l l' : ℕ} {ls : Fin l → I → ℕ}
    {ls' ls₁' : Fin l' → I → ℕ} (e : ls' = ls₁') {F : Cat C Q D ls ⥤ Cat C Q D ls'}
    {G : Cat C Q D ls ⥤ Cat C Q D ls₁'} (i : F ≅ G ⋙ castFunctor e.symm) :
    Nonempty (F ⋙ castFunctor e ≅ G) := by
  subst e
  exact ⟨F.rightUnitor ≪≫ i ≪≫ G.rightUnitor⟩

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Functors that vanish on a block agree there. -/
theorem nonempty_iso_of_isZero {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    {μ : Multiset I} {Φ Φ' : Cat C Q D ls ⥤ Cat C Q D ls'}
    (h : ∀ X, IsZero ((Φ.obj X) μ)) (h' : ∀ X, IsZero ((Φ'.obj X) μ)) :
    Nonempty (Φ ⋙ Pi.eval _ μ ≅ Φ' ⋙ Pi.eval _ μ) :=
  ⟨NatIso.ofComponents (fun X => (h X).iso (h' X)) fun {X _} _ => (h X).eq_of_src _ _⟩

omit [Fintype I] [NeZero D] in
/-- Two cups vanish on the blocks too small for both. -/
theorem isZero_cup_cup {l : ℕ} {ls : Fin (l + 4) → I → ℕ} {i : Fin (l + 3)}
    {j₀ : Fin (l + 1)}
    {Φ₁ : Cat C Q D ((ls ∘ gapSkip (l := l + 2) i) ∘ gapSkip j₀) ⥤
      Cat C Q D (ls ∘ gapSkip (l := l + 2) i)}
    {Φ₂ : Cat C Q D (ls ∘ gapSkip (l := l + 2) i) ⥤ Cat C Q D ls}
    (h₁ : IsCup C D Q w (ls ∘ gapSkip (l := l + 2) i) j₀ Φ₁)
    (h₂ : IsCup C D Q w (l := l + 2) ls i Φ₂) {μ : Multiset I}
    (hμ : ¬capContent C w (ls ∘ gapSkip (l := l + 2) i) j₀ +
      capContent C w (l := l + 2) ls i ≤ μ)
    (X : Cat C Q D ((ls ∘ gapSkip (l := l + 2) i) ∘ gapSkip j₀)) :
    IsZero (((Φ₁ ⋙ Φ₂).obj X) μ) := by
  by_cases hi : capContent C w (l := l + 2) ls i ≤ μ
  · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + capContent C w (l := l + 2) ls i :=
      ⟨_, (tsub_add_cancel_of_le hi).symm⟩
    exact (isTensorShift_cup h₂ ν).isZero_of_isZero
      (h₁.2 ν (fun h => hμ (add_le_add_left h _)) X)
  · exact h₂.2 μ hi _

variable (hres : ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)

section Sequences

variable {n : ℕ}

include hres

/-- The functors of a cup and a distant crossing in either order. -/
theorem nonempty_iso_crossing_cup {ls : Fin (n + 2) → I → ℕ} {j : Fin (n + 1)}
    {i : Fin (n + 2 - 1)} {i' : Fin (n - 1)}
    (hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i))
    (e : (ls ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = (ls ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)
    (hprod : ∀ (ν : Multiset I)
      (eν : ν + capContent C w (ls ∘ ⇑(crossingPerm i)⁻¹) j = ν + capContent C w ls j),
      ProductsAgree (cupBimodule C Q D w ls j ν)
        (crossingBimodule C D Q ls i (ν + capContent C w ls j))
        (crossingBimodule C D Q (ls ∘ gapSkip j) i' ν)
        (castBimodule e rfl rfl eν (cupBimodule C Q D w (ls ∘ ⇑(crossingPerm i)⁻¹) j ν)))
    {Φ₁ : Cat C Q D (ls ∘ gapSkip j) ⥤ Cat C Q D ls}
    {Φ₂ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹)}
    {Φ₁' : Cat C Q D (ls ∘ gapSkip j) ⥤ Cat C Q D ((ls ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)}
    {Φ₂' : Cat C Q D ((ls ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j) ⥤
      Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹)}
    (h₁ : IsCup C D Q w ls j Φ₁) (h₂ : IsPositiveCrossing C D Q ls i Φ₂)
    (h₁' : IsPositiveCrossing C D Q (ls ∘ gapSkip j) i' Φ₁')
    (h₂' : IsCup C D Q w (ls ∘ ⇑(crossingPerm i)⁻¹) j Φ₂') :
    Nonempty (Φ₁ ⋙ Φ₂ ≅ Φ₁' ⋙ castFunctor e.symm ⋙ Φ₂') := by
  have hlab : (ls ∘ ⇑(crossingPerm i)⁻¹) j.castSucc = ls j.castSucc := congrArg ls
    (Fin.ext (by rw [crossingPerm_inv_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega))
  have hcap : capContent C w (ls ∘ ⇑(crossingPerm i)⁻¹) j = capContent C w ls j :=
    congrArg (content C w) hlab
  refine ⟨NatIso.pi' fun μ => Nonempty.some ?_⟩
  by_cases hμ : capContent C w ls j ≤ μ
  · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + capContent C w ls j := ⟨_, (tsub_add_cancel_of_le hμ).symm⟩
    exact nonempty_comp_iso_of_productsAgree hres (isTensorShift_cup h₁ ν)
      (isTensorShift_crossing h₂ _) (isTensorShift_crossing h₁' ν)
      ((isTensorShift_cup h₂' ν).cast_source e (congrArg (ν + ·) hcap))
      (hprod ν (congrArg (ν + ·) hcap))
      (by rw [hlab]; omega) (by rw [hlab]; omega)
  · exact nonempty_iso_of_isZero
      (fun X => (isTensorShift_crossing h₂ μ).isZero_of_isZero (h₁.2 μ hμ X))
      fun X => h₂'.2 μ (hcap ▸ hμ) _

/-- The functors of a cap and a distant crossing in either order. -/
theorem nonempty_iso_crossing_cap {ls : Fin (n + 2) → I → ℕ} {j : Fin (n + 1)}
    {i : Fin (n + 2 - 1)} {i' : Fin (n - 1)}
    (hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i))
    (e : (ls ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹ = (ls ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j)
    (hprod : ∀ (ν : Multiset I)
      (eν : ν + capContent C w (ls ∘ ⇑(crossingPerm i)⁻¹) j = ν + capContent C w ls j),
      ProductsAgree (capBimodule C Q D w ls j ν)
        (crossingBimodule C D Q (ls ∘ gapSkip j) i' ν)
        (crossingBimodule C D Q ls i (ν + capContent C w ls j))
        (castBimodule rfl eν e.symm rfl (capBimodule C Q D w (ls ∘ ⇑(crossingPerm i)⁻¹) j ν)))
    {Φ₁ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip j)}
    {Φ₂ : Cat C Q D (ls ∘ gapSkip j) ⥤ Cat C Q D ((ls ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)}
    {Φ₁' : Cat C Q D ls ⥤ Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹)}
    {Φ₂' : Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹) ⥤
      Cat C Q D ((ls ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j)}
    (h₁ : IsCap C D Q w ls j Φ₁) (h₂ : IsPositiveCrossing C D Q (ls ∘ gapSkip j) i' Φ₂)
    (h₁' : IsPositiveCrossing C D Q ls i Φ₁')
    (h₂' : IsCap C D Q w (ls ∘ ⇑(crossingPerm i)⁻¹) j Φ₂') :
    Nonempty (Φ₁ ⋙ Φ₂ ⋙ castFunctor e ≅ Φ₁' ⋙ Φ₂') := by
  have hcap : capContent C w (ls ∘ ⇑(crossingPerm i)⁻¹) j = capContent C w ls j :=
    congrArg (fun p => content C w (ls p))
      (Fin.ext (by rw [crossingPerm_inv_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega))
  suffices h : Nonempty (Φ₁ ⋙ Φ₂ ≅ Φ₁' ⋙ Φ₂' ⋙ castFunctor e.symm) by
    obtain ⟨i⟩ := h
    exact nonempty_comp_castFunctor_iso e (F := Φ₁ ⋙ Φ₂) (G := Φ₁' ⋙ Φ₂')
      (i ≪≫ (Functor.associator _ _ _).symm)
  refine ⟨NatIso.pi' fun μ => Nonempty.some ?_⟩
  exact nonempty_comp_iso_of_productsAgree hres (isTensorShift_cap h₁ μ)
    (isTensorShift_crossing h₂ μ) (isTensorShift_crossing h₁' _)
    ((isTensorShift_cap h₂' μ).cast_target e.symm (congrArg (μ + ·) hcap))
    (hprod μ (congrArg (μ + ·) hcap)) rfl rfl

variable {ls : Fin (n + 4) → I → ℕ} {i j : Fin (n + 3)} {i₀ j₀ : Fin (n + 1)}
  (hdi : ls i.succ = dualWeight C w (ls i.castSucc))
  (hdj : ls j.succ = dualWeight C w (ls j.castSucc))
  (e : (ls ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀ = (ls ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀)

/-- The functors of a cup and a distant cap in either order. -/
theorem nonempty_iso_cup_cap
    (hij : ((i : ℕ) + 2 ≤ j ∧ (i₀ : ℕ) = i ∧ (j₀ : ℕ) + 2 = j) ∨
      ((j : ℕ) + 2 ≤ i ∧ (i₀ : ℕ) + 2 = i ∧ (j₀ : ℕ) = j))
    (hprod : ∀ (ν ν' : Multiset I)
      (eν : ν' + capContent C w (l := n + 2) ls j = ν + capContent C w (l := n + 2) ls i),
      IsTorAcyclic (TensorProductAlgebra Q ls (ν + capContent C w (l := n + 2) ls i))
          (cupBimodule C Q D w (l := n + 2) ls i ν).carrier
          (castBimodule rfl eν rfl rfl (capBimodule C Q D w (l := n + 2) ls j ν')).carrier ∧
        (¬capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ ≤ ν →
          Subsingleton (prodBimodule (cupBimodule C Q D w (l := n + 2) ls i ν)
            (castBimodule rfl eν rfl rfl (capBimodule C Q D w (l := n + 2) ls j ν'))).carrier) ∧
        ∀ (μ : Multiset I) (eμ : μ + capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ = ν)
          (eμ' : μ + capContent C w (ls ∘ gapSkip (l := n + 2) j) i₀ = ν'),
          ProductsAgree (cupBimodule C Q D w (l := n + 2) ls i ν)
            (castBimodule rfl eν rfl rfl (capBimodule C Q D w (l := n + 2) ls j ν'))
            (castBimodule rfl eμ rfl rfl (capBimodule C Q D w (ls ∘ gapSkip (l := n + 2) i) j₀ μ))
            (castBimodule e rfl rfl eμ' (cupBimodule C Q D w (ls ∘ gapSkip (l := n + 2) j) i₀ μ)))
    {Φ₁ : Cat C Q D (ls ∘ gapSkip (l := n + 2) i) ⥤ Cat C Q D ls}
    {Φ₂ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip (l := n + 2) j)}
    {Φ₁' : Cat C Q D (ls ∘ gapSkip (l := n + 2) i) ⥤
      Cat C Q D ((ls ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀)}
    {Φ₂' : Cat C Q D ((ls ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀) ⥤
      Cat C Q D (ls ∘ gapSkip (l := n + 2) j)}
    (c₁ : IsCup C D Q w (l := n + 2) ls i Φ₁) (c₂ : IsCap C D Q w (l := n + 2) ls j Φ₂)
    (c₁' : IsCap C D Q w (ls ∘ gapSkip (l := n + 2) i) j₀ Φ₁')
    (c₂' : IsCup C D Q w (ls ∘ gapSkip (l := n + 2) j) i₀ Φ₂') :
    Nonempty (Φ₁ ⋙ Φ₂ ≅ Φ₁' ⋙ castFunctor e.symm ⋙ Φ₂') := by
  have hlab₁ : (ls ∘ gapSkip (l := n + 2) i) j₀.castSucc = ls j.castSucc := congrArg ls
    (Fin.ext (by rw [gapSkip_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega))
  have hlab₂ : (ls ∘ gapSkip (l := n + 2) j) i₀.castSucc = ls i.castSucc := congrArg ls
    (Fin.ext (by rw [gapSkip_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega))
  have hci : capContent C w (ls ∘ gapSkip (l := n + 2) j) i₀ =
      capContent C w (l := n + 2) ls i := congrArg (content C w) hlab₂
  have hcj : capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ =
      capContent C w (l := n + 2) ls j := congrArg (content C w) hlab₁
  refine ⟨NatIso.pi' fun μ => Nonempty.some ?_⟩
  by_cases hμ : capContent C w (l := n + 2) ls i ≤ μ
  · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + capContent C w (l := n + 2) ls i :=
      ⟨_, (tsub_add_cancel_of_le hμ).symm⟩
    have hswap : ν + capContent C w (l := n + 2) ls i + capContent C w (l := n + 2) ls j =
        ν + capContent C w (l := n + 2) ls j + capContent C w (l := n + 2) ls i :=
      add_right_comm _ _ _
    have hci' : ν + capContent C w (ls ∘ gapSkip (l := n + 2) j) i₀ =
        ν + capContent C w (l := n + 2) ls i := by rw [hci]
    have hcj' : ν + capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ =
        ν + capContent C w (l := n + 2) ls j := by rw [hcj]
    obtain ⟨-, -, hP⟩ := hprod _ _ hswap
    exact nonempty_comp_iso_of_productsAgree hres (isTensorShift_cup c₁ _)
      ((isTensorShift_cap c₂ _).cast_blocks hswap rfl)
      ((isTensorShift_cap c₁' ν).cast_blocks hcj' rfl)
      ((isTensorShift_cup c₂' ν).cast_source e hci') (hP ν hcj' hci')
      (by rw [hlab₂]; omega) (by rw [hlab₂]; omega)
  · refine nonempty_iso_of_isZero (fun X => ?_) fun X => c₂'.2 μ (hci ▸ hμ) _
    by_cases hν : capContent C w (l := n + 2) ls i ≤ μ + capContent C w (l := n + 2) ls j
    · obtain ⟨ν, hν⟩ : ∃ ν, μ + capContent C w (l := n + 2) ls j =
          ν + capContent C w (l := n + 2) ls i :=
        ⟨_, (tsub_add_cancel_of_le hν).symm⟩
      obtain ⟨t, hz, -⟩ := hprod ν μ hν
      have hν' : ¬capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ ≤ ν := fun h => by
        obtain ⟨m, rfl⟩ : ∃ m, ν = m + capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ :=
          ⟨_, (tsub_add_cancel_of_le h).symm⟩
        rw [hcj, add_right_comm] at hν
        exact hμ (le_of_le_of_eq le_add_self (add_right_cancel hν).symm)
      have := hz hν'
      exact ((isTensorShift_cup c₁ ν).comp (hres _ _)
        ((isTensorShift_cap c₂ μ).cast_blocks hν rfl) (hres _ _) t).isZero (hres _ _) X
    · exact (isTensorShift_cap c₂ μ).isZero_of_isZero (c₁.2 _ hν X)

include hdi hdj

/-- The functors of two distant cups in either order. -/
theorem nonempty_iso_cup_cup (hprod : HasCupCupExchange C Q D w)
    (hij : (i : ℕ) + 2 ≤ j) (hi : (i₀ : ℕ) = i) (hj : (j₀ : ℕ) + 2 = j)
    {Φ₁ : Cat C Q D ((ls ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀) ⥤
      Cat C Q D (ls ∘ gapSkip (l := n + 2) i)}
    {Φ₂ : Cat C Q D (ls ∘ gapSkip (l := n + 2) i) ⥤ Cat C Q D ls}
    {Φ₁' : Cat C Q D ((ls ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀) ⥤
      Cat C Q D (ls ∘ gapSkip (l := n + 2) j)}
    {Φ₂' : Cat C Q D (ls ∘ gapSkip (l := n + 2) j) ⥤ Cat C Q D ls}
    (c₁ : IsCup C D Q w (ls ∘ gapSkip (l := n + 2) i) j₀ Φ₁)
    (c₂ : IsCup C D Q w (l := n + 2) ls i Φ₂)
    (c₁' : IsCup C D Q w (ls ∘ gapSkip (l := n + 2) j) i₀ Φ₁')
    (c₂' : IsCup C D Q w (l := n + 2) ls j Φ₂') :
    Nonempty (Φ₁ ⋙ Φ₂ ≅ (castFunctor e.symm ⋙ Φ₁') ⋙ Φ₂') := by
  have hlab₁ : (ls ∘ gapSkip (l := n + 2) i) j₀.castSucc = ls j.castSucc := congrArg ls
    (Fin.ext (by rw [gapSkip_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega))
  have hlab₂ : (ls ∘ gapSkip (l := n + 2) j) i₀.castSucc = ls i.castSucc := congrArg ls
    (Fin.ext (by rw [gapSkip_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega))
  have hsum : capContent C w (ls ∘ gapSkip (l := n + 2) j) i₀ +
        capContent C w (l := n + 2) ls j =
      capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ + capContent C w (l := n + 2) ls i := by
    simp only [capContent]
    rw [hlab₁, hlab₂, add_comm]
  refine ⟨NatIso.pi' fun μ => Nonempty.some ?_⟩
  by_cases hμ : capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ +
      capContent C w (l := n + 2) ls i ≤ μ
  · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ +
        capContent C w (l := n + 2) ls i := ⟨_, by rw [add_assoc, tsub_add_cancel_of_le hμ]⟩
    have hblock : ν + capContent C w (ls ∘ gapSkip (l := n + 2) j) i₀ +
          capContent C w (l := n + 2) ls j =
        ν + capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ + capContent C w (l := n + 2) ls i :=
      (add_assoc ν _ _).trans ((congrArg (ν + ·) hsum).trans (add_assoc ν _ _).symm)
    exact nonempty_comp_iso_of_productsAgree hres (isTensorShift_cup c₁ ν)
      (isTensorShift_cup c₂ _) ((isTensorShift_cup c₁' ν).cast_source e rfl)
      ((isTensorShift_cup c₂' _).cast_blocks rfl hblock)
      (hprod ls i j i₀ j₀ ν hdi hdj hij hi hj e hblock)
      (by rw [hlab₁, hlab₂]; omega) (by rw [hlab₁, hlab₂]; omega)
  · exact nonempty_iso_of_isZero (isZero_cup_cup c₁ c₂ hμ)
      fun X => isZero_cup_cup c₁' c₂' (fun h => hμ (hsum ▸ h)) _

/-- The functors of two distant caps in either order. -/
theorem nonempty_iso_cap_cap (hprod : HasCapCapExchange C Q D w)
    (hij : (i : ℕ) + 2 ≤ j) (hi : (i₀ : ℕ) = i) (hj : (j₀ : ℕ) + 2 = j)
    {Φ₁ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip (l := n + 2) j)}
    {Φ₂ : Cat C Q D (ls ∘ gapSkip (l := n + 2) j) ⥤
      Cat C Q D ((ls ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀)}
    {Φ₁' : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip (l := n + 2) i)}
    {Φ₂' : Cat C Q D (ls ∘ gapSkip (l := n + 2) i) ⥤
      Cat C Q D ((ls ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀)}
    (c₁ : IsCap C D Q w (l := n + 2) ls j Φ₁)
    (c₂ : IsCap C D Q w (ls ∘ gapSkip (l := n + 2) j) i₀ Φ₂)
    (c₁' : IsCap C D Q w (l := n + 2) ls i Φ₁')
    (c₂' : IsCap C D Q w (ls ∘ gapSkip (l := n + 2) i) j₀ Φ₂') :
    Nonempty (Φ₁ ⋙ Φ₂ ⋙ castFunctor e ≅ Φ₁' ⋙ Φ₂') := by
  have hlab₁ : (ls ∘ gapSkip (l := n + 2) i) j₀.castSucc = ls j.castSucc := congrArg ls
    (Fin.ext (by rw [gapSkip_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega))
  have hlab₂ : (ls ∘ gapSkip (l := n + 2) j) i₀.castSucc = ls i.castSucc := congrArg ls
    (Fin.ext (by rw [gapSkip_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega))
  have hblock : ∀ μ, μ + capContent C w (ls ∘ gapSkip (l := n + 2) i) j₀ +
        capContent C w (l := n + 2) ls i =
      μ + capContent C w (ls ∘ gapSkip (l := n + 2) j) i₀ + capContent C w (l := n + 2) ls j :=
    fun μ => by
      simp only [capContent]
      rw [hlab₁, hlab₂, add_right_comm]
  suffices h : Nonempty (Φ₁ ⋙ Φ₂ ≅ Φ₁' ⋙ Φ₂' ⋙ castFunctor e.symm) by
    obtain ⟨i⟩ := h
    exact nonempty_comp_castFunctor_iso e (F := Φ₁ ⋙ Φ₂) (G := Φ₁' ⋙ Φ₂')
      (i ≪≫ (Functor.associator _ _ _).symm)
  refine ⟨NatIso.pi' fun μ => Nonempty.some ?_⟩
  exact nonempty_comp_iso_of_productsAgree hres (isTensorShift_cap c₁ _) (isTensorShift_cap c₂ μ)
    ((isTensorShift_cap c₁' _).cast_blocks (hblock μ) rfl)
    ((isTensorShift_cap c₂' μ).cast_target e.symm rfl)
    (hprod ls i j i₀ j₀ μ hdi hdj hij hi hj e.symm (hblock μ)) rfl rfl

end Sequences

variable (hw : C.IsLongestWord w)

include hres hw

/-- A crossing passes a cup on the first two ends, from the statement about their bimodules
there. -/
theorem hasFirstCrossingCup_of_exchange
    (hprod : ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (i : Fin (l + 2 - 1))
      (i' : Fin (l - 1)) (ν : Multiset I), (j : ℕ) = 0 → (i' : ℕ) + 2 = i →
      lam j.succ = dualWeight C w (lam j.castSucc) →
      ∀ (e : (lam ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = (lam ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)
        (eν : ν + capContent C w (lam ∘ ⇑(crossingPerm i)⁻¹) j = ν + capContent C w lam j),
        ProductsAgree (cupBimodule C Q D w lam j ν)
          (crossingBimodule C D Q lam i (ν + capContent C w lam j))
          (crossingBimodule C D Q (lam ∘ gapSkip j) i' ν)
          (castBimodule e rfl rfl eν (cupBimodule C Q D w (lam ∘ ⇑(crossingPerm i)⁻¹) j ν))) :
    HasFirstCrossingCup C k Q w D := by
  intro n r j i i' hj hi h h' e _ _ Φ Φ' hΦ hΦ'
  obtain ⟨Φ₁, Φ₂, h₁, hΦ₂, ⟨a⟩⟩ := splitsFirst hΦ
  obtain ⟨Φ₂₁, Φ₂₂, h₂, h₀, ⟨a'⟩⟩ := splitsFirst hΦ₂
  obtain ⟨a⟩ := nonempty_iso_comp_of_nil a a' h₀
  obtain ⟨Φ₁', Φ₂', h₁', hΦ₂', ⟨b⟩⟩ := splitsFirst hΦ'
  obtain ⟨Ψ, hΨ, ⟨c⟩⟩ := exists_isDiagramFunctor_of_castRows e _ hΦ₂'
  obtain ⟨Ψ₁, Ψ₂, h₂', h₀', ⟨c'⟩⟩ := splitsFirst hΨ
  obtain ⟨e₀⟩ := splitsFirst h₀'
  obtain ⟨iso⟩ := nonempty_iso_crossing_cup hres (ls := labels C w r)
    (Or.inr ⟨by omega, hi⟩) (congrArg (labels C w) e)
    (fun ν eν => hprod _ j i i' ν hj hi (labels_arc hw h) (congrArg (labels C w) e) eν)
    h₁ h₂ h₁' h₂'
  exact ⟨Functor.rightUnitor Φ ≪≫ a ≪≫ iso ≪≫ (b ≪≫ Functor.isoWhiskerLeft Φ₁'
    (c ≪≫ Functor.isoWhiskerLeft _ (c' ≪≫ Functor.isoWhiskerLeft Ψ₁ e₀ ≪≫
      Functor.rightUnitor Ψ₁))).symm ≪≫ (Functor.leftUnitor Φ').symm⟩

/-- A crossing passes a cap on the first two ends, from the statement about their bimodules
there. -/
theorem hasFirstCrossingCap_of_exchange
    (hprod : ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (i : Fin (l + 2 - 1))
      (i' : Fin (l - 1)) (ν : Multiset I), (j : ℕ) = 0 → (i' : ℕ) + 2 = i →
      lam j.succ = dualWeight C w (lam j.castSucc) →
      ∀ (e : (lam ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = (lam ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)
        (eν : ν + capContent C w (lam ∘ ⇑(crossingPerm i)⁻¹) j = ν + capContent C w lam j),
        ProductsAgree (capBimodule C Q D w lam j ν)
          (crossingBimodule C D Q (lam ∘ gapSkip j) i' ν)
          (crossingBimodule C D Q lam i (ν + capContent C w lam j))
          (castBimodule rfl eν e rfl (capBimodule C Q D w (lam ∘ ⇑(crossingPerm i)⁻¹) j ν))) :
    HasFirstCrossingCap C k Q w D := by
  intro n r j i i' hj hi h h' _ hs Φ Φ' hΦ hΦ'
  obtain ⟨Φ₁, Φ₂, h₁, hΦ₂, ⟨a⟩⟩ := splitsFirst hΦ
  obtain ⟨Φ₂₁, Φ₂₂, h₂, h₀, ⟨a'⟩⟩ := splitsFirst hΦ₂
  obtain ⟨a⟩ := nonempty_iso_comp_of_nil a a' h₀
  obtain ⟨Φ₁', Φ₂', h₁', hΦ₂', ⟨b⟩⟩ := splitsFirst hΦ'
  obtain ⟨Ψ₁, Ψ₂, h₂', h₀', ⟨b₁⟩⟩ := splitsFirst hΦ₂'
  obtain ⟨b⟩ := nonempty_iso_comp_of_nil b b₁ h₀'
  obtain ⟨iso⟩ := nonempty_iso_crossing_cap hres (ls := labels C w r)
    (Or.inr ⟨by omega, hi⟩) (congrArg (labels C w) hs)
    (fun ν eν => hprod _ j i i' ν hj hi (labels_arc hw h) (congrArg (labels C w) hs).symm eν)
    h₁ h₂ h₁' h₂'
  exact ⟨Functor.isoWhiskerRight a _ ≪≫ Functor.associator _ _ _ ≪≫ iso ≪≫ b.symm ≪≫
    (Functor.leftUnitor Φ').symm⟩

/-- Distant cups commute. -/
theorem functorsAgree_cup_cup (hprod : HasCupCupExchange C Q D w)
    {n : ℕ} (r : Fin (n + 4) → (I → ℕ) × Bool) (i j : Fin (n + 3))
    (i₀ j₀ : Fin (n + 1)) (hij : (i : ℕ) + 2 ≤ j) (hi : (i₀ : ℕ) = i) (hj : (j₀ : ℕ) + 2 = j)
    (h₁ h₂ h₃ h₄) :
    FunctorsAgree C Q w D
      (.cup (r ∘ gapSkip (l := n + 2) i) j₀ h₁ (.cup (n := n + 2) r i h₂ (.nil r)))
      (.cup (r ∘ gapSkip (l := n + 2) j) i₀ h₃ (.cup (n := n + 2) r j h₄ (.nil r))) := by
  intro hr _ Φ Φ' hΦ hΦ'
  obtain ⟨Φ₁, Φ₂, c₁, hΦ₂, ⟨a⟩⟩ := splitsFirst hΦ
  obtain ⟨Φ₂₁, Φ₂₂, c₂, h₀, ⟨a'⟩⟩ := splitsFirst hΦ₂
  obtain ⟨a⟩ := nonempty_iso_comp_of_nil a a' h₀
  obtain ⟨Φ₁', Φ₂', c₁', hΦ₂', ⟨b⟩⟩ := splitsFirst hΦ'
  obtain ⟨Ψ₁, Ψ₂, c₂', h₀', ⟨b₁⟩⟩ := splitsFirst hΦ₂'
  obtain ⟨b⟩ := nonempty_iso_comp_of_nil b b₁ h₀'
  obtain ⟨iso⟩ := nonempty_iso_cup_cup hres (hprod := hprod) (ls := labels C w r)
    (labels_arc hw h₂) (labels_arc hw h₄)
    (congrArg (labels C w) hr).symm hij hi hj c₁ c₂ c₁' c₂'
  exact ⟨Functor.rightUnitor Φ ≪≫ a ≪≫ iso ≪≫ Functor.associator _ _ _ ≪≫
    (Functor.isoWhiskerLeft _ b).symm⟩

/-- Distant caps commute. -/
theorem functorsAgree_cap_cap (hprod : HasCapCapExchange C Q D w)
    {n : ℕ} (r : Fin (n + 4) → (I → ℕ) × Bool) (i j : Fin (n + 3))
    (i₀ j₀ : Fin (n + 1)) (hij : (i : ℕ) + 2 ≤ j) (hi : (i₀ : ℕ) = i) (hj : (j₀ : ℕ) + 2 = j)
    (h₁ h₂ h₃ h₄) :
    FunctorsAgree C Q w D
      (.cap (n := n + 2) r j h₁ (.cap (r ∘ gapSkip (l := n + 2) j) i₀ h₂ (.nil _)))
      (.cap (n := n + 2) r i h₃ (.cap (r ∘ gapSkip (l := n + 2) i) j₀ h₄ (.nil _))) := by
  intro _ hs Φ Φ' hΦ hΦ'
  obtain ⟨Φ₁, Φ₂, c₁, hΦ₂, ⟨a⟩⟩ := splitsFirst hΦ
  obtain ⟨Φ₂₁, Φ₂₂, c₂, h₀, ⟨a'⟩⟩ := splitsFirst hΦ₂
  obtain ⟨a⟩ := nonempty_iso_comp_of_nil a a' h₀
  obtain ⟨Φ₁', Φ₂', c₁', hΦ₂', ⟨b⟩⟩ := splitsFirst hΦ'
  obtain ⟨Ψ₁, Ψ₂, c₂', h₀', ⟨b₁⟩⟩ := splitsFirst hΦ₂'
  obtain ⟨b⟩ := nonempty_iso_comp_of_nil b b₁ h₀'
  obtain ⟨iso⟩ := nonempty_iso_cap_cap hres (hprod := hprod) (ls := labels C w r)
    (labels_arc hw h₃) (labels_arc hw h₁)
    (congrArg (labels C w) hs) hij hi hj c₁ c₂ c₁' c₂'
  exact ⟨Functor.isoWhiskerRight a _ ≪≫ Functor.associator _ _ _ ≪≫ iso ≪≫ b.symm ≪≫
    (Functor.leftUnitor Φ').symm⟩

/-- A cup on the first two ends and a cap on the next two commute, from the statement about their
bimodules there. -/
theorem hasFirstCupCap_of_exchange
    (hprod : ∀ {l : ℕ} (lam : Fin (l + 4) → I → ℕ) (i j : Fin (l + 3)) (i₀ j₀ : Fin (l + 1)),
      (i : ℕ) = 0 → (j : ℕ) = 2 → (i₀ : ℕ) = 0 → (j₀ : ℕ) = 0 →
      lam i.succ = dualWeight C w (lam i.castSucc) →
      lam j.succ = dualWeight C w (lam j.castSucc) →
      ∀ (e : (lam ∘ gapSkip (l := l + 2) j) ∘ gapSkip i₀ =
          (lam ∘ gapSkip (l := l + 2) i) ∘ gapSkip j₀) (ν ν' : Multiset I)
        (eν : ν' + capContent C w (l := l + 2) lam j = ν + capContent C w (l := l + 2) lam i),
        IsTorAcyclic (TensorProductAlgebra Q lam (ν + capContent C w (l := l + 2) lam i))
            (cupBimodule C Q D w (l := l + 2) lam i ν).carrier
            (castBimodule rfl eν rfl rfl (capBimodule C Q D w (l := l + 2) lam j ν')).carrier ∧
          (¬capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀ ≤ ν →
            Subsingleton (prodBimodule (cupBimodule C Q D w (l := l + 2) lam i ν)
              (castBimodule rfl eν rfl rfl
                (capBimodule C Q D w (l := l + 2) lam j ν'))).carrier) ∧
          ∀ (μ : Multiset I) (eμ : μ + capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀ = ν)
            (eμ' : μ + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀ = ν'),
            ProductsAgree (cupBimodule C Q D w (l := l + 2) lam i ν)
              (castBimodule rfl eν rfl rfl (capBimodule C Q D w (l := l + 2) lam j ν'))
              (castBimodule rfl eμ rfl rfl
                (capBimodule C Q D w (lam ∘ gapSkip (l := l + 2) i) j₀ μ))
              (castBimodule e rfl rfl eμ'
                (cupBimodule C Q D w (lam ∘ gapSkip (l := l + 2) j) i₀ μ))) :
    HasFirstCupCap C k Q w D := by
  intro n r i j i₀ j₀ hi hj hi₀ hj₀ h₁ h₂ h₃ h₄ e _ _ Φ Φ' hΦ hΦ'
  obtain ⟨Φ₁, Φ₂, c₁, hΦ₂, ⟨a⟩⟩ := splitsFirst hΦ
  obtain ⟨Φ₂₁, Φ₂₂, c₂, h₀, ⟨a'⟩⟩ := splitsFirst hΦ₂
  obtain ⟨a⟩ := nonempty_iso_comp_of_nil a a' h₀
  obtain ⟨Φ₁', Φ₂', c₁', hΦ₂', ⟨b⟩⟩ := splitsFirst hΦ'
  obtain ⟨Ψ, hΨ, ⟨d⟩⟩ := exists_isDiagramFunctor_of_castRows e _ hΦ₂'
  obtain ⟨Ψ₁, Ψ₂, c₂', h₀', ⟨d'⟩⟩ := splitsFirst hΨ
  obtain ⟨e₀⟩ := splitsFirst h₀'
  have he : (labels C w r ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀ =
      (labels C w r ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀ := congrArg (labels C w) e
  have hdi : labels C w r i.succ = dualWeight C w (labels C w r i.castSucc) :=
    labels_arc (n := n + 2) hw h₁
  have hdj : labels C w r j.succ = dualWeight C w (labels C w r j.castSucc) :=
    labels_arc (n := n + 2) hw h₂
  obtain ⟨iso⟩ := nonempty_iso_cup_cap hres (ls := labels C w r) he
    (Or.inl ⟨by omega, by omega, by omega⟩)
    (hprod (labels C w r) i j i₀ j₀ hi hj hi₀ hj₀ hdi hdj he)
    c₁ c₂ c₁' c₂'
  exact ⟨Functor.rightUnitor Φ ≪≫ a ≪≫ iso ≪≫ (b ≪≫ Functor.isoWhiskerLeft Φ₁'
    (d ≪≫ Functor.isoWhiskerLeft _ (d' ≪≫ Functor.isoWhiskerLeft Ψ₁ e₀ ≪≫
      Functor.rightUnitor Ψ₁))).symm ≪≫ (Functor.leftUnitor Φ').symm⟩

end FloerLinks.Webster

end
