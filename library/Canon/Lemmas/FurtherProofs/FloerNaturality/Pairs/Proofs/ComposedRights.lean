/-
Composites of the morphisms of two exchanges of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ComposedHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ComposedPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.RightMorphism

/-!
# Composites of exchanges of pairs

The morphism of an exchange of pairs with one more handle, over which a dual circle is exchanged for
the circle of the cut, is the composite of the old exchange and that of the dual circle, in both
orders.

## Main results

* `FurtherProofs.FloerNaturality.rightHom_comp_rightHom`: two exchanges in a row;
* `FurtherProofs.FloerNaturality.rightHom_bend_sum`,
  `FurtherProofs.FloerNaturality.rightHom_bend_sum'`: the two orders.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}

/-- A lower family and two upper ones of a guarded family. -/
theorem IsGuardedFamily.triple {ι : Type*} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    {β : ι → CircleFamily E} {o : ι} {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → ι}
    (h : IsGuardedFamily χ m β o c σ) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hi : σ i = o) (hj : σ j ≠ o) (hl : σ l ≠ o) :
    IsGuardedFamily χ m ![β (σ i), β (σ j), β (σ l)] 0 ![c i, c j, c l] ![0, 1, 2] := by
  have hc := h.comp (injective_vec₃ hij hjl hil) (by norm_num)
  have e : c ∘ ![i, j, l] = ![c i, c j, c l] := funext fun a => by fin_cases a <;> rfl
  refine ⟨e ▸ hc.areFamilies, fun a => ?_, ?_⟩
  · fin_cases a
    exacts [h.joined i, h.joined j, h.joined l]
  · convert hc.isGuarded using 1
    exacts [e.symm, by ext a; fin_cases a <;> simp [*], by ext a; fin_cases a <;> simp [*]]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- **Two exchanges of pairs in a row** are one exchange, when the product of the top generators is
a top generator. -/
theorem rightHom_comp_rightHom {P Q R : BodyPair F} (hPQ : P.IsExchange Q) (hQR : Q.IsExchange R)
    (hPR : P.IsExchange R) {g : ℕ} {b b' b'' : Fin g → SimpleClosedCurve (𝓡 2) F}
    (hb : IsDoubleExchangeSystem P.lower P.upper Q.upper R.upper b b' b'')
    (ht : HasTopTriple E m d P.upper Q.upper R.upper) (v : PairVertex d m f P)
    (w : PairVertex d m f Q) (u : PairVertex d m f R) :
    rightHom hk hd hPQ v w ≫ rightHom hk hd hQR w u = rightHom hk hd hPR v u := by
  obtain ⟨χ, hχ⟩ := nonempty_pairPairings R hk (d := d)
  obtain ⟨a, b, b', b'', hg, H, Z, hZ⟩ := exists_isDoubleExchange hk hd hPQ hQR hb ht hχ f
  obtain ⟨Δ⟩ := hg.areFamilies.multi.nonempty_multiAnalyticData
  have key : ∀ {a₀} (e : bodyCircles d m Q.lower = a₀),
      ∃ hX : IsExchangeClass m f (pairTuples d m Q) (pairTuples d m R) (IsPairSetting d m Q)
        (IsPairSetting d m R) a₀ (bodyCircles d m Q.upper) (bodyCircles d m R.upper)
        (IsExchangeFamily d m Q R),
        exchangeHom hX (w.rename e) (u.rename ((congrArg (bodyCircles d m) hQR.lower_eq).trans e)) =
          rightHom hk hd hQR w u := by
    rintro _ rfl
    exact ⟨_, rfl⟩
  obtain ⟨hX, e⟩ := key (congrArg (bodyCircles d m) hPQ.lower_eq)
  rw [← e]
  refine exchangeHom_comp (isExchangeClass_isExchangeFamily hk hd hPQ) hX
    (isExchangeClass_isExchangeFamily hk hd hPR) hg.areFamilies
    ⟨χ, hQR.pairPairings_subset hχ, hg.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide)⟩ ⟨χ, hχ, ?_⟩
    ⟨χ, hχ, hg.triple (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide) rfl (by decide)
      (by decide)⟩ (H.haveComposites rfl rfl rfl rfl (hZ Δ)) (hZ Δ) v _ _
  rw [exchangeSides, hPQ.lower_eq]
  exact hg.triple (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide) rfl (by decide)
    (by decide)

open BodyPair

variable {K : Cut F} (e : K.Dual) {P Q : BodyPair K.base} (h : P.IsExchange Q)

/-- **The exchange of a dual circle** after another one. -/
theorem rightHom_bend_sum (v : PairVertex d m f (bend K e P)) (w : PairVertex d m f (bend K e Q))
    (u : PairVertex d m f (sum K Q)) : rightHom hk hd (bodyPairs.exchange_bend_sum K e h) v u =
      rightHom hk hd (bodyPairs.exchange_bend K e h) v w ≫
        rightHom hk hd (bodyPairs.exchange_bend_sum K e (bodyPairs.exchange_refl Q)) w u := by
  obtain ⟨g, b, b', hb⟩ := h.exists_system
  obtain ⟨c, c', c'', hc⟩ := (hb.exists_double_handle P.normal_lower e).1
  exact (rightHom_comp_rightHom hk hd _ _ _ hc (hb.hasTopTriple e hk hd).1 v w u).symm

/-- **The exchange of a dual circle** before another one. -/
theorem rightHom_bend_sum' (v : PairVertex d m f (bend K e P)) (w : PairVertex d m f (sum K P))
    (u : PairVertex d m f (sum K Q)) : rightHom hk hd (bodyPairs.exchange_bend_sum K e h) v u =
      rightHom hk hd (bodyPairs.exchange_bend_sum K e (bodyPairs.exchange_refl P)) v w ≫
        rightHom hk hd (bodyPairs.exchange_sum K h) w u := by
  obtain ⟨g, b, b', hb⟩ := h.exists_system
  obtain ⟨c, c', c'', hc⟩ := (hb.exists_double_handle P.normal_lower e).2
  exact (rightHom_comp_rightHom hk hd _ _ _ hc (hb.hasTopTriple e hk hd).2 v w u).symm

end FurtherProofs.FloerNaturality
