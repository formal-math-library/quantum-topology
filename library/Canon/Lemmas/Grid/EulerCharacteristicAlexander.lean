/-
The Euler characteristic of the hat grid homology of a link and its Alexander polynomial.
-/
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Braid.ArtinReverse
import Canon.Lemmas.Braid.ClosedBraidEmptyWord
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.EulerCharacteristicBurau
import Canon.Lemmas.Grid.GridCurve

/-!
# The Euler characteristic of the hat grid homology of a link and its Alexander polynomial

A grid diagram that presents a link `K` with more than one component presents it as a closed
braid, whose group is presented by the Artin relators of the braid word of the diagram, the
generators being inverses of meridians, and also by those of the reversed word.  The homomorphism
to `ℤˡ` that counts the linking with the components therefore sends the generator of a strand,
inverted, to the basis vector of the number of the component of the strand, and the Alexander
module of the link is that of the presentation with all variables inverted.  Hence the graded
Euler characteristic of the hat version of grid homology, with all variables inverted, is a unit
times the product of the `1 - t_k` times every multivariable Alexander polynomial of `K`
(`Grid.Diagram.exists_isUnit_mapDomain_neg_gradedEulerChar_eq_of_presentsAt`).
-/

open scoped Manifold

namespace Grid

namespace Diagram

open AddMonoidAlgebra Module

variable {m l : ℕ} (G : Diagram (m + 1)) (start : Fin l → Fin (m + 1))
  (e : G.Component ≃ Fin l) (he : ∀ k, e (G.comp (start k)) = k)
  (k : Type*) [CommRing k] [IsDomain k] [IsNoetherianRing k] {S : EmptyRectB (m + 1) → ℤˣ}

include he in
/-- **The Euler characteristic of the hat version and the Alexander polynomial, up to a unit.**
Let `G` be a grid diagram presenting the link `K`, with `l > 1` components, the `O` of the
column `start k` on the `k`-th component.  For signs that can serve over `k`, the graded Euler
characteristic of the hat version of grid homology, with all variables inverted, is a unit times
the product of the `1 - t_k` times every multivariable Alexander polynomial of `K`. -/
theorem exists_isUnit_mapDomain_neg_gradedEulerChar_eq_of_presentsAt (hl : 1 < l)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (hG : G.PresentsAt start K) (hS : IsSignFunction k S)
    {Δ₀ : AddMonoidAlgebra ℤ (Fin l → ℤ)} (hΔ₀ : K.IsMultivariableAlexanderPolynomial Δ₀) :
    ∃ U : AddMonoidAlgebra ℤ (Fin l → ℚ), IsUnit U ∧
      mapDomain (fun v : Fin l → ℚ => -v)
          (mapDomain (G.regrade start)
            (gradedEulerChar k fun (d : ℤ) (s : G.Component → ℚ) =>
              G.gridHomology k S (Finset.univ.image start) d s)) =
        U * ((∏ k : Fin l, (1 - single (Pi.single k 1 : Fin l → ℚ) (1 : ℤ))) *
          mapDomain (fun (u : Fin l → ℤ) (i : Fin l) => (u i : ℚ)) Δ₀) := by
  obtain ⟨L, hL, hiso⟩ := hG
  obtain ⟨C, f, hC, hLC, hrow⟩ := G.exists_isClosedBraidFrom_isotopic L start hL
  have hKC : K.IsotopicB C.toSphere := hiso.symm.trans hLC.toSphere
  obtain ⟨x, ψ, hψ, hker, hmer, hord⟩ := (hKC.isMultivariableAlexanderPolynomial_iff Δ₀).1 hΔ₀
  -- the strands are labelled by the numbers of their components
  set lab : Fin (m + 1) → Fin l := fun c => e (G.comp c) with hlab
  have hlabnext : ∀ c, lab (G.next c) = lab c := fun c => by
    simp only [hlab]
    rw [G.comp_next]
  have hbase : ∀ c, G.strandLabel lab (f c) = c := fun c =>
    G.strandLabel_base hC.1 (fun j hj => by
      obtain ⟨c', q', hj', hcyc⟩ := hrow j hj
      refine ⟨c', ?_, hcyc⟩
      rw [hj', Equiv.symm_apply_apply, G.lab_next_pow hlabnext]
      exact he c') c
  have hpow : ∀ (i : ℕ) (a : Fin G.braidStrands),
      G.strandLabel lab ((Braid.strandPerm G.braidWord ^ i) a) = G.strandLabel lab a := by
    intro i a
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, G.strandLabel_strandPerm hlabnext, ih]
  have hcyc : ∀ (c : Fin l) (p : Fin G.braidStrands),
      (Braid.strandPerm G.braidWord).SameCycle (f c) p → G.strandLabel lab p = c := by
    intro c p h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    rw [← hi, hpow, hbase]
  -- there are at least two strands
  have hfinj : Function.Injective f := fun a b hab =>
    (hC.1 (f a)).unique (Equiv.Perm.SameCycle.refl _ _) (hab ▸ Equiv.Perm.SameCycle.refl _ _)
  have hn2 : 2 ≤ G.braidStrands := by
    have h1 := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_fin, Fintype.card_fin] at h1
    omega
  -- the presentation by the Artin relators of the reversed word
  obtain ⟨E, hE⟩ := hC.exists_mulEquiv_presentedGroup_of_two_le hn2 x ψ hmer
  obtain ⟨Er, hEr⟩ := Braid.exists_mulEquiv_presentedGroup_reverse G.braidWord
  have hcol : ∀ p : Fin G.braidStrands, ψ ((Er.trans E) (PresentedGroup.of p)) =
      Multiplicative.ofAdd (Pi.single (e (G.comp (G.O.symm (G.strandRow p)))) 1) := by
    intro p
    obtain ⟨c, hc, -⟩ := hC.1 p
    obtain ⟨g, hg⟩ := hEr p
    have h1 : G.strandLabel lab p = c := hcyc c p hc
    have h2 : e (G.comp (G.O.symm (G.strandRow p))) = c := h1
    rw [MulEquiv.trans_apply, hg, map_mul, map_mul, map_inv, map_inv, map_mul, map_mul, map_inv,
      map_inv, mul_comm, inv_mul_cancel_left, hE c p hc, h2, ← ofAdd_neg, neg_neg]
  -- a strand of another component than the last column
  have hnt : Nontrivial (Fin l) := Fin.nontrivial_iff_two_le.2 hl
  obtain ⟨k', hk'⟩ := exists_ne (e (G.comp (Fin.last m)))
  have hj₁ : G.comp (G.O.symm (G.strandRow (f k'))) ≠ G.comp (Fin.last m) := by
    intro h
    apply hk'
    rw [← hbase k']
    exact congrArg e h
  exact G.exists_isUnit_mapDomain_neg_gradedEulerChar_eq start e he k hS (Er.trans E) ψ hψ hcol
    (f k') hj₁ hord

end Diagram

end Grid
