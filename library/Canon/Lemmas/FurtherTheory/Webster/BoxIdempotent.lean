import Canon.Lemmas.FurtherTheory.Webster.BoxMiddle
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Congruence
import Canon.Lemmas.KLR.StendhalJuxtaposition

/-!
# The box of a cap as an idempotent between its red ends

The box of a cap is given by the idempotent of a divided-power sequence in one of the three parts of
the plane that two red strands leave. It is the middle one, so the box is a diagram of the strands
between the red ends.

## Main results

* `FurtherTheory.Webster.capBox_eq_boxHom`: the box of a cap.
-/

universe u v

namespace FurtherTheory.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KhovanovStudies.WebsterCupWord
open KLR.StendhalAlgebra.ofTensorKLR (segStart splitTriples mem_splitTriples)
open KLRAlgebra (Seq)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)} {g : Multiset I}

/-- A block of all strands between the red ends draws the diagrams of the box. -/
theorem mk_blockHom_eq {N : Multiset I} (hN : N = g)
    {S : Finset (StendhalTriple (capPair lamPlus j) N)} {p : ℕ} (hp : p = 0)
    (hS : StendhalAlgebra.IsBlock (capPair lamPlus j) g S p)
    (h : ∀ s, s ∈ S ↔ (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card N)
    (E : KLRAlgebra Q g) :
    (⟨N, TensorProductAlgebra.flip Q (capPair lamPlus j) (TensorProductAlgebra.mk Q _
        (StendhalAlgebra.blockHom Q hS E))⟩ :
      Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g) =
      ⟨g, TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q E)⟩ := by
  subst hN hp
  obtain rfl : S = betweenTriples lamPlus j N := Finset.ext fun s => by
    rw [h, mem_betweenTriples]
    constructor
    · exact fun hs => ⟨s.seq, (eq_between hs.1 hs.2).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, rfl⟩
  rfl

/-- A diagram with nothing outside the red ends is one between them. -/
theorem mk_ofTensorKLR_mulSingle {ν : Fin 3 → Multiset I} (h0 : ν 0 = 0) (h2 : ν 2 = 0)
    (E : KLRAlgebra Q (ν 1)) :
    (⟨∑ b, ν b, TensorProductAlgebra.flip Q (capPair lamPlus j) (TensorProductAlgebra.mk Q _
        (StendhalAlgebra.ofTensorKLR Q (capPair lamPlus j) ν
          (PiTensorProduct.tprod k (Pi.mulSingle 1 E))))⟩ :
      Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g) =
      ⟨ν 1, TensorProductAlgebra.flip Q _ (boxHom lamPlus j _ Q E)⟩ := by
  have hsum : ∑ b, ν b = ν 1 := by rw [Fin.sum_univ_three, h0, h2, zero_add, add_zero]
  have hs1 : segStart ν 1 = 0 := by
    have : Finset.Iio (1 : Fin 3) = {0} := by decide
    rw [segStart, this, Finset.sum_singleton, h0, Multiset.card_zero]
  have hs2 : segStart ν 2 = Multiset.card (∑ b, ν b) := by
    have : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
    rw [segStart, this, Finset.sum_pair (by decide), h0, hsum, Multiset.card_zero, zero_add]
  rw [StendhalAlgebra.ofTensorKLR_mulSingle]
  refine mk_blockHom_eq hsum hs1 _ (fun s => ?_) _
  rw [mem_splitTriples]
  constructor
  · exact fun h => ⟨(h.1 0).trans hs1, (h.1 1).trans hs2⟩
  · refine fun h => ⟨fun m => ?_, fun b => ?_⟩
    · fin_cases m
      · exact h.1.trans hs1.symm
      · exact h.2.trans hs2.symm
    · have h3 : ∀ {N m : Multiset I} (_ : N = m) {p : ℕ} (_ : p = 0)
          (hle : p + Multiset.card m ≤ Multiset.card N) (t : Seq N),
          Finset.univ.val.map (fun a => t.1 (StendhalAlgebra.blockPos p hle a)) = m := by
        rintro N _ rfl _ rfl hle t
        exact (congrArg (fun f => Multiset.map f _) (funext fun a =>
          congrArg t.1 (Fin.ext (zero_add _)))).trans t.2
      have h4 : ∀ {m : Multiset I} (_ : m = 0) (f : Fin (Multiset.card m) → I),
          Finset.univ.val.map f = m := by
        rintro _ rfl f
        rfl
      fin_cases b
      · exact h4 h0 _
      · exact h3 hsum hs1 _ s.seq
      · exact h4 h2 _

variable (C Q lamPlus j) in
/-- The box of a cap is the idempotent of its divided-power sequence between the red ends. -/
theorem capBox_eq_boxHom (w : List I) :
    capBox C Q lamPlus j w =
      ⟨_, TensorProductAlgebra.flip Q _ (boxHom lamPlus j _ Q (KLRAlgebra.dividedSeqIdem Q
        (extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ))))⟩ := by
  let place : (Fin 3 → Σ' ν : Multiset I, KLRAlgebra Q ν) →
      Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g :=
    fun B => ⟨∑ b, (B b).1, TensorProductAlgebra.flip Q (capPair lamPlus j)
      (TensorProductAlgebra.mk Q _ (StendhalAlgebra.ofTensorKLR Q (capPair lamPlus j)
        (fun b => (B b).1) (PiTensorProduct.tprod k fun b => (B b).2)))⟩
  set L := extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ)
  have e : capBox C Q lamPlus j w = place fun b => seqData Q (![[], L, []] b) :=
    (show capBox C Q lamPlus j w = place fun b => seqData Q
      (StendhalAlgebra.dividedIdem.block L (redPlaces C w (lamPlus j.castSucc)) b) from rfl).trans
      (congrArg place (funext fun b => congrArg (seqData Q)
        (congrFun (block_redPlaces w (lamPlus j.castSucc)) b)))
  have h1 : (fun b => (seqData Q (![[], L, []] b)).2) =
      Pi.mulSingle (M := fun b => KLRAlgebra Q (seqData Q (![[], L, []] b)).1) 1
        (KLRAlgebra.dividedSeqIdem Q L) := by
    funext b
    fin_cases b <;> rfl
  exact (e.trans (congrArg (fun z => (⟨_, TensorProductAlgebra.flip Q (capPair lamPlus j)
      (TensorProductAlgebra.mk Q _ (StendhalAlgebra.ofTensorKLR Q (capPair lamPlus j) _
        (PiTensorProduct.tprod k z)))⟩ :
      Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g)) h1)).trans
        (mk_ofTensorKLR_mulSingle (ν := fun b => (seqData Q (![[], L, []] b)).1) rfl rfl _)

end FurtherTheory.Webster
