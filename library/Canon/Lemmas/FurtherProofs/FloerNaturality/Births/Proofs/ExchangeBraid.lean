/-
The braid relation of the exchange automorphism.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutCubes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeAutomorphism

/-!
# The braid relation

Three disjoint handles are attached in all six orders. Two ways from one order to the opposite one
give the braid relation of the exchange automorphism and the one that a bend carries back.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.exchange_braid`.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {ε : T.naturalAut}

/-- **The braid relation** of the exchange automorphism and the one that a bend carries back. -/
theorem exchange_braid (hε : ∀ (S : HandleSquare) {F₀ : BasedSurface} {P : T.Pair F₀}
    (x : T.Arrow P S.L'.base), x.first S = (x.act ε).second S) :
    ε * shift ε * ε = shift ε * ε * shift ε := naturalAut_ext fun F => by
  obtain ⟨F', K, e, hg, hc, hd⟩ := exists_handles F 3
  obtain ⟨L, d, h, M, f, b, t, hL, hde, hM, hfd, ht, hf, hbt⟩ := Cut.exists_cube e hc hd
  -- the bends in one of the six orders
  let A : ∀ {F₀ : BasedSurface} {P : T.Pair F₀} (i j k hij hik hjk),
      T.Arrow P (M i j k hij hik hjk).base → T.Arrow P F' := fun i j k hij hik hjk x =>
    ((x.bend (M i j k hij hik hjk) (f i j k hij hik hjk)).bend (L i j hij) (d i j hij)).bend
      (K i) (e i)
  -- the first two handles are exchanged
  have low : ∀ {F₀ : BasedSurface} {P : T.Pair F₀} (i j k hij hik hjk)
      (x : T.Arrow P (M i j k hij hik hjk).base), A i j k hij hik hjk x =
        A i k j hik hij hjk.symm ((x.act ε).move (b i j k hij hik hjk)) :=
    fun i j k hij hik hjk x => by
    have hdis : Disjoint (d i j hij).curve.range (d i k hik).curve.range := by
      rw [← (hde i j hij).image_curve, ← (hde i k hik).image_curve]
      exact (K i).disjoint_image_toFun (hde i j hij).disjoint (hde i k hik).disjoint (hd hjk).2.2
    exact congrArg (Arrow.bend (K i) (e i)) (hε ⟨hM i j k hij hik hjk, hfd i k j hik hij hjk.symm,
      hfd i j k hij hik hjk, hdis⟩ x)
  -- the last two handles are exchanged
  have up : ∀ {F₀ : BasedSurface} {P : T.Pair F₀} (i j k hij hik hjk)
      (x : T.Arrow P (M i j k hij hik hjk).base), A i j k hij hik hjk x =
        A j i k hij.symm hjk hik ((x.act (shift ε)).move (t i j k hij hik hjk)) :=
    fun i j k hij hik hjk x => by
    have h1 := hε ⟨hL i j hij, hde j i hij.symm, hde i j hij, (hd hij).2.2⟩
      (x.bend (M i j k hij hik hjk) (f i j k hij hik hjk))
    refine h1.trans ?_
    show ((((x.bend _ _).act ε).move (h i j hij)).bend _ _).bend _ _ = A j i k _ _ _ _
    rw [← act_shift_bend, Arrow.move_bend (ht i j k hij hik hjk) (hf i j k hij hik hjk)]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hj : Nonempty (Diffeo F (M 0 1 2 h01 h02 h12).base) := by
    obtain ⟨g, hg'⟩ := F.exists_isSurfaceOfType
    obtain ⟨h1, h2⟩ := (K 0).cap.isSurfaceOfType_surface (hg g hg') (K 0).isConnected
    obtain ⟨h3, h4⟩ := (L 0 1 h01).cap.isSurfaceOfType_surface h2 (L 0 1 h01).isConnected
    obtain ⟨h5, h6⟩ := (M 0 1 2 h01 h02 h12).cap.isSurfaceOfType_surface h4
      (M 0 1 2 h01 h02 h12).isConnected
    exact nonempty_diffeo hg' h6
  refine ⟨_, hj.some, fun {F₀ P} x => ?_⟩
  have h1 := (low 0 1 2 h01 h02 h12 x).symm.trans (up 0 1 2 h01 h02 h12 x)
  have h2 : (t 0 1 2 h01 h02 h12).trans ((b 1 0 2 h01.symm h12 h02).trans
      (t 1 2 0 h12 h01.symm h02.symm)) = (b 0 1 2 h01 h02 h12).trans
        ((t 0 2 1 h02 h01 h12.symm).trans (b 2 0 1 h02.symm h12.symm h01)) :=
    Diffeo.ext (hbt 0 1 2 h01 h02 h12)
  rw [up 0 2 1, low 2 0 1, low 1 0 2, up 1 2 0, ← (shift ε).2, ← ε.2, ← ε.2, ← ε.2, ← (shift ε).2,
    ← (shift ε).2, ← Arrow.move_trans, ← Arrow.move_trans, ← Arrow.move_trans, ← Arrow.move_trans,
    h2] at h1
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Arrow.act_mul,
    Arrow.act_mul, Arrow.act_mul, Arrow.act_mul]
  exact Arrow.eq_of_move (Arrow.eq_of_bend rfl (Arrow.eq_of_bend rfl (Arrow.eq_of_bend rfl h1)))

end BendTheory

end FurtherProofs.FloerNaturality

end
