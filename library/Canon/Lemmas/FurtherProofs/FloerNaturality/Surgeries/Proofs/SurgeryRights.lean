/-
Exchanges of pairs of handlebodies with torsion Chern classes as surgeries.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.DoubleSurgeries

/-!
# Exchanges as surgeries

An exchange of pairs of handlebodies with torsion Chern classes is a surgery, and it has the same
morphism.  So the exchange of a dual circle commutes with surgeries.

## Main results

* `FurtherProofs.FloerNaturality.rightHom_eq_upperSurgeryHom`: the morphism of an exchange.
* `FurtherProofs.FloerNaturality.rightHom_comp_upperSurgeryHom`: the exchange of a dual circle.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The morphism of exchanges depends on the families of one of two classes only. -/
theorem exchangeHom_eq_of_le {E : PointedDiagram} {m : Fin E.k} {f : Flavour} {S S' : TupleSystem E}
    {Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {a₀ b₀ b₀' : CircleFamily E}
    {R R' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
    (hX : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R)
    (hX' : IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R')
    (h : ∀ {c : Fin 3 → CircleFamily E}, R c ![0, 1, 2] → R' c ![0, 1, 2])
    (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f S' Q' a₀ b₀') :
    exchangeHom hX v w = exchangeHom hX' v w := by
  obtain ⟨t⟩ := TurnVertex.nonempty hX
  let t' : TurnVertex S S' R' := { t with mem := h t.mem }
  have e : exchangeHom hX' (t.source hX) (t.target hX) = t.hom hX :=
    exchangeHom_eq_hom hX' t'
  rw [← vertexIso_comp_exchangeHom hX v (t.source hX),
    ← vertexIso_comp_exchangeHom hX' v (t.source hX),
    ← exchangeHom_comp_vertexIso hX _ (t.target hX),
    ← exchangeHom_comp_vertexIso hX' _ (t.target hX), exchangeHom_eq_hom, e]

open BasedSurface

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {f : Flavour} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- **The morphism of an exchange** of pairs with torsion Chern classes is that of a surgery. -/
theorem rightHom_eq_upperSurgeryHom {P Q : BodyPair F} (h : P.IsExchange Q)
    (h' : P.IsUpperSurgery Q) (v : PairVertex d m f P) (w : PairVertex d m f Q) :
    rightHom hk hd h v w = upperSurgeryHom hk hd h' v w :=
  (exchangeHom_eq_of_le _ _ (fun hc => ⟨0, h'.right.zero_mem_pairPairings hk,
    (isAdmissibleFamily_iff hk 0).1 hc⟩) v _).symm

open BodyPair

/-- **The exchange of a dual circle commutes with surgeries.** -/
theorem rightHom_comp_upperSurgeryHom {K : Cut F} (e : K.Dual) {P Q : BodyPair K.base}
    (h : P.IsUpperSurgery Q) (v : PairVertex d m f (bend K e P)) (w : PairVertex d m f (sum K P))
    (w' : PairVertex d m f (bend K e Q)) (u : PairVertex d m f (sum K Q)) :
    rightHom hk hd (bodyPairs.exchange_bend_sum K e (bodyPairs.exchange_refl P)) v w ≫
        upperSurgeryHom hk hd (h.sum K) w u =
      upperSurgeryHom hk hd (h.bend K e) v w' ≫
        rightHom hk hd (bodyPairs.exchange_bend_sum K e (bodyPairs.exchange_refl Q)) w' u := by
  obtain ⟨g, x, y, hx⟩ := h.isSurgery.exists_system
  have hx' : IsExchangeSystem Q.upper P.upper Q.upper x y := ⟨hx.left, hx.right, hx.disjoint,
    fun i => (hx.exchange i).imp_right fun h => ⟨hx.right.isOfSystem.2.2.2.2.1 i, h.2⟩⟩
  obtain ⟨⟨c, c', c'', hc⟩, b, b', b'', hb⟩ := hx'.exists_double_handle Q.normal_upper e
  have ht := hx'.hasTopTriple e hk hd
  have hP := rightHom_eq_upperSurgeryHom hk hd
    (bodyPairs.exchange_bend_sum K e (bodyPairs.exchange_refl P))
    ((IsUpperSurgery.refl h.left).bend_sum K e) v w
  have hQ := rightHom_eq_upperSurgeryHom hk hd
    (bodyPairs.exchange_bend_sum K e (bodyPairs.exchange_refl Q))
    ((IsUpperSurgery.refl h.right).bend_sum K e) w' u
  have h₁ := upperSurgeryHom_comp_upperSurgeryHom hk hd ((IsUpperSurgery.refl h.left).bend_sum K e)
    (h.sum K) (h.bend_sum K e) hb ht.2 v w u
  have h₂ := upperSurgeryHom_comp_upperSurgeryHom hk hd (h.bend K e)
    ((IsUpperSurgery.refl h.right).bend_sum K e) (h.bend_sum K e) hc ht.1 v w' u
  exact (congrArg (· ≫ upperSurgeryHom hk hd (h.sum K) w u) hP).trans
    (h₁.trans (h₂.symm.trans (congrArg (upperSurgeryHom hk hd (h.bend K e) v w' ≫ ·) hQ.symm)))

end FurtherProofs.FloerNaturality
