/-
The bimodule statements behind the exchanges of distant crossings, cups and caps.
-/
import Canon.FoamCategories.Webster.Braiding
import Canon.FoamCategories.Webster.Cups
import Canon.Lemmas.FloerLinks.Webster.BimoduleTensor
import Canon.Lemmas.FloerLinks.Webster.TorAcyclicBimodule

/-!
# Exchanges of distant bimodules

For a crossing, a cup or a cap and another one at distant places the two orders of the heights
ought to give products of bimodules that are isomorphic, without higher `Tor` over the algebra
between. The rows and blocks of the two orders are equal only propositionally, so one side is read
through equalities.

## Main definitions

* `FloerLinks.Webster.castBimodule`: a bimodule of blocks read for equal rows and blocks.
* `FloerLinks.Webster.HasCupProjective`: the bimodule of a cup is projective at the top.
* `FloerLinks.Webster.HasCrossingCupExchange`, `FloerLinks.Webster.HasCrossingCapExchange`,
  `FloerLinks.Webster.HasCupCupExchange`, `FloerLinks.Webster.HasCapCapExchange`,
  `FloerLinks.Webster.HasCupCapExchange`: the statements.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ}

/-- A bimodule of two blocks, read for equal rows and blocks. -/
def castBimodule {l l' : ℕ} {ls ms : Fin l → I → ℕ} {ls' ms' : Fin l' → I → ℕ}
    {ν μ ν' μ' : Multiset I} (hs : ls = ms) (hν : ν = μ) (hs' : ls' = ms') (hν' : ν' = μ')
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ) :
    RightGradedModuleCat.GradedBimodule (grading C Q D ms μ) (grading C Q D ms' μ') ℤ := by
  subst hs hν hs' hν'
  exact P

variable [Fintype I] [DecidableEq I] [NeZero D] [Fact (IsParameterPolynomials C Q)]

variable (C Q D) in
/-- The bimodule of a cup at a place with dual labels is projective over the algebra at the
top. -/
def HasCupProjective (w : List I) : Prop :=
  ∀ {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (ν : Multiset I),
    lamPlus j.succ = dualWeight C w (lamPlus j.castSucc) →
    Module.Projective (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
      (cupBimodule C Q D w lamPlus j ν).carrier

/-- Two products of bimodules of blocks between the same outer blocks have no higher `Tor` and are
isomorphic. -/
def ProductsAgree {l₁ l₂ l₂' l₃ : ℕ} {a : Fin l₁ → I → ℕ} {b : Fin l₂ → I → ℕ}
    {b' : Fin l₂' → I → ℕ} {c : Fin l₃ → I → ℕ} {α β β' γ : Multiset I}
    (G : RightGradedModuleCat.GradedBimodule (grading C Q D a α) (grading C Q D b β) ℤ)
    (H : RightGradedModuleCat.GradedBimodule (grading C Q D b β) (grading C Q D c γ) ℤ)
    (G' : RightGradedModuleCat.GradedBimodule (grading C Q D a α) (grading C Q D b' β') ℤ)
    (H' : RightGradedModuleCat.GradedBimodule (grading C Q D b' β') (grading C Q D c γ) ℤ) :
    Prop :=
  IsTorAcyclic (TensorProductAlgebra Q b β) G.carrier H.carrier ∧
    IsTorAcyclic (TensorProductAlgebra Q b' β') G'.carrier H'.carrier ∧
      Nonempty (prodBimodule G H ≅ prodBimodule G' H')

variable (C Q D) in
/-- A crossing exchanges with a distant cup. -/
def HasCrossingCupExchange (w : List I) : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (i : Fin (l + 2 - 1))
    (i' : Fin (l - 1)) (ν : Multiset I),
    lam j.succ = dualWeight C w (lam j.castSucc) →
    (((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i)) →
    ∀ (e : (lam ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = (lam ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)
      (eν : ν + capContent C w (lam ∘ ⇑(crossingPerm i)⁻¹) j = ν + capContent C w lam j),
      ProductsAgree (cupBimodule C Q D w lam j ν)
        (crossingBimodule C D Q lam i (ν + capContent C w lam j))
        (crossingBimodule C D Q (lam ∘ gapSkip j) i' ν)
        (castBimodule e rfl rfl eν (cupBimodule C Q D w (lam ∘ ⇑(crossingPerm i)⁻¹) j ν))

variable (C Q D) in
/-- A crossing exchanges with a distant cap. -/
def HasCrossingCapExchange (w : List I) : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) (i : Fin (l + 2 - 1))
    (i' : Fin (l - 1)) (ν : Multiset I),
    lam j.succ = dualWeight C w (lam j.castSucc) →
    (((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i)) →
    ∀ (e : (lam ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = (lam ∘ gapSkip j) ∘ ⇑(crossingPerm i')⁻¹)
      (eν : ν + capContent C w (lam ∘ ⇑(crossingPerm i)⁻¹) j = ν + capContent C w lam j),
      ProductsAgree (capBimodule C Q D w lam j ν)
        (crossingBimodule C D Q (lam ∘ gapSkip j) i' ν)
        (crossingBimodule C D Q lam i (ν + capContent C w lam j))
        (castBimodule rfl eν e rfl (capBimodule C Q D w (lam ∘ ⇑(crossingPerm i)⁻¹) j ν))

variable (C Q D) in
/-- Two distant cups exchange. -/
def HasCupCupExchange (w : List I) : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 4) → I → ℕ) (i j : Fin (l + 3)) (i₀ j₀ : Fin (l + 1))
    (ν : Multiset I),
    lam i.succ = dualWeight C w (lam i.castSucc) → lam j.succ = dualWeight C w (lam j.castSucc) →
    (i : ℕ) + 2 ≤ j → (i₀ : ℕ) = i → (j₀ : ℕ) + 2 = j →
    ∀ (e : (lam ∘ gapSkip (l := l + 2) j) ∘ gapSkip i₀ =
        (lam ∘ gapSkip (l := l + 2) i) ∘ gapSkip j₀)
      (eν : ν + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀ +
          capContent C w (l := l + 2) lam j =
        ν + capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀ +
          capContent C w (l := l + 2) lam i),
      ProductsAgree (cupBimodule C Q D w (lam ∘ gapSkip (l := l + 2) i) j₀ ν)
        (cupBimodule C Q D w (l := l + 2) lam i
          (ν + capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀))
        (castBimodule e rfl rfl rfl (cupBimodule C Q D w (lam ∘ gapSkip (l := l + 2) j) i₀ ν))
        (castBimodule rfl rfl rfl eν (cupBimodule C Q D w (l := l + 2) lam j
          (ν + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀)))

variable (C Q D) in
/-- Two distant caps exchange. -/
def HasCapCapExchange (w : List I) : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 4) → I → ℕ) (i j : Fin (l + 3)) (i₀ j₀ : Fin (l + 1))
    (ν : Multiset I),
    lam i.succ = dualWeight C w (lam i.castSucc) → lam j.succ = dualWeight C w (lam j.castSucc) →
    (i : ℕ) + 2 ≤ j → (i₀ : ℕ) = i → (j₀ : ℕ) + 2 = j →
    ∀ (e : (lam ∘ gapSkip (l := l + 2) i) ∘ gapSkip j₀ =
        (lam ∘ gapSkip (l := l + 2) j) ∘ gapSkip i₀)
      (eν : ν + capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀ +
          capContent C w (l := l + 2) lam i =
        ν + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀ +
          capContent C w (l := l + 2) lam j),
      ProductsAgree
        (capBimodule C Q D w (l := l + 2) lam j
          (ν + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀))
        (capBimodule C Q D w (lam ∘ gapSkip (l := l + 2) j) i₀ ν)
        (castBimodule rfl eν rfl rfl (capBimodule C Q D w (l := l + 2) lam i
          (ν + capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀)))
        (castBimodule rfl rfl e rfl (capBimodule C Q D w (lam ∘ gapSkip (l := l + 2) i) j₀ ν))

variable (C Q D) in
/-- A cup exchanges with a distant cap: from the block `ν` to the block `ν'` the cup before the
cap is the cap before the cup, and it is zero when the cap before the cup does not meet `ν`. -/
def HasCupCapExchange (w : List I) : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 4) → I → ℕ) (i j : Fin (l + 3)) (i₀ j₀ : Fin (l + 1))
    (ν ν' : Multiset I),
    lam i.succ = dualWeight C w (lam i.castSucc) → lam j.succ = dualWeight C w (lam j.castSucc) →
    (((i : ℕ) + 2 ≤ j ∧ (i₀ : ℕ) = i ∧ (j₀ : ℕ) + 2 = j) ∨
      ((j : ℕ) + 2 ≤ i ∧ (i₀ : ℕ) + 2 = i ∧ (j₀ : ℕ) = j)) →
    ∀ (e : (lam ∘ gapSkip (l := l + 2) j) ∘ gapSkip i₀ =
        (lam ∘ gapSkip (l := l + 2) i) ∘ gapSkip j₀)
      (eν : ν' + capContent C w (l := l + 2) lam j = ν + capContent C w (l := l + 2) lam i),
      IsTorAcyclic (TensorProductAlgebra Q lam (ν + capContent C w (l := l + 2) lam i))
          (cupBimodule C Q D w (l := l + 2) lam i ν).carrier
          (castBimodule rfl eν rfl rfl (capBimodule C Q D w (l := l + 2) lam j ν')).carrier ∧
        (¬ capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀ ≤ ν →
          Subsingleton (prodBimodule (cupBimodule C Q D w (l := l + 2) lam i ν)
            (castBimodule rfl eν rfl rfl (capBimodule C Q D w (l := l + 2) lam j ν'))).carrier) ∧
        ∀ (μ : Multiset I) (eμ : μ + capContent C w (lam ∘ gapSkip (l := l + 2) i) j₀ = ν)
          (eμ' : μ + capContent C w (lam ∘ gapSkip (l := l + 2) j) i₀ = ν'),
          ProductsAgree (cupBimodule C Q D w (l := l + 2) lam i ν)
            (castBimodule rfl eν rfl rfl (capBimodule C Q D w (l := l + 2) lam j ν'))
            (castBimodule rfl eμ rfl rfl (capBimodule C Q D w (lam ∘ gapSkip (l := l + 2) i) j₀ μ))
            (castBimodule e rfl rfl eμ' (cupBimodule C Q D w (lam ∘ gapSkip (l := l + 2) j) i₀ μ))

end FloerLinks.Webster

end
