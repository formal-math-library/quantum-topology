/-
The integral lattices of surfaces whose banded points may have odd colours are free.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BasisOfSum
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkMaps
import Canon.Lemmas.FurtherNotions.GilmerMasbaum.Proofs.WideInterval
import Canon.WRT.IntegralLattice.Proofs.Freeness

/-!
# The lattices for odd colours are free

Two banded points of a connected surface lie on one arc, so the space of the surface is the direct
sum of those of the surface with one point instead of the two, over the colours admissible with
them, and the lattices split too.  With one point or none the colour is even, as the sum is.

## Main results

* `FurtherNotions.GilmerMasbaum.free_connectedLattice`.
-/

open BordismB Function Module WRT
open Canon (TLCat)
open FurtherTheorems.GraphLikeBasis
open TuraevViro (Admissible)
open WRT.PointStateSpace (connectedLattice)

noncomputable section

namespace FurtherNotions.GilmerMasbaum

/-- **The lattice of a connected surface with points of any colours of even sum** is free of finite
rank. -/
theorem free_connectedLattice {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {S : ExtendedSurface} [ConnectedSpace S.surface.carrier]
    (P : BandedPoints S) (hP : ∀ i, P.colour i + 2 ≤ p) (hs : Even (∑ i, P.colour i)) :
    Module.Free (integralRing p A) (connectedLattice p A P) ∧
      Module.Finite (integralRing p A) (connectedLattice p A P) := by
  induction h : P.count using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  subst h
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases le_or_gt P.count 1 with h1 | h1
  · -- no two points
    have hP' : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p := fun i => by
      have : Subsingleton (Fin P.count) := Fin.subsingleton_iff_le_one.2 h1
      rw [Fintype.sum_subsingleton _ i] at hs
      refine ⟨hs, ?_⟩
      have := hP i
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := hodd
      omega
    obtain ⟨n, b, hb, -⟩ := exists_basis_lattice_proved p hp hp₅ A hA S P hP'
    let b' := Basis.span (b.linearIndependent.restrict_scalars' (integralRing p A))
    rw [← hb]
    exact ⟨.of_basis b', .of_basis b'⟩
  -- two points on an arc
  have hp₃ : 3 ≤ p := by omega
  let i₁ : Fin P.count := ⟨0, by omega⟩
  let i₂ : Fin P.count := ⟨1, by omega⟩
  obtain ⟨γ, hγ⟩ := exists_isWideInterval P (i₁ := i₁) (i₂ := i₂) (by simp [i₁, i₂])
  obtain ⟨ψ, hψ⟩ := exists_isCableSlide (P.colour i₁) (P.colour i₂)
  obtain ⟨n, e, j, hn, hj, he, hcol⟩ := exists_fusedPoints P hγ.ne
  obtain ⟨χ, hχ⟩ := hγ.exists_isWideEquiv hj he rfl hψ hp₃ hA
  set δ : ℂ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hδ
  have hV : ∀ m, ∃ x : TLCat.of δ m ⟶ TLCat.of δ (P.colour i₁ + P.colour i₂),
      Admissible p (P.colour i₁) (P.colour i₂) m → IsVertexDiagram (P.colour i₁) (P.colour i₂) x :=
    fun m => by
    by_cases hm : Admissible p (P.colour i₁) (P.colour i₂) m
    · obtain ⟨D, hD⟩ := exists_vertexMatching hm
      exact ⟨_, fun _ => ⟨D, rfl, hD⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose V hV using hV
  obtain ⟨t, r, htr, hrt, hsum⟩ := hχ.exists_forkMaps hp₃ hA hδ hp hodd (hP i₁) (hP i₂) hV
  set C : Finset ℕ := {m ∈ Finset.range p | Admissible p (P.colour i₁) (P.colour i₂) m} with hC
  have hadm : ∀ m : C, Admissible p (P.colour i₁) (P.colour i₂) m := fun m =>
    (Finset.mem_filter.1 m.2).2
  have ih' := fun m : C => ih n hn (fusedPoints P e j m) (fun l => by
      rcases (hcol m).1 l with h | ⟨i, h⟩ <;> rw [h]
      exacts [(hadm m).2.2.1, hP i]) (by
      have h1 := (hcol m).2
      obtain ⟨a, ha⟩ := hs
      obtain ⟨a', ha'⟩ := (hadm m).2.2.2.2.2.2.1
      rw [Nat.even_iff]
      omega) rfl
  have hfree := fun m : C => (ih' m).1
  have hfin := fun m : C => (ih' m).2
  obtain ⟨b, -⟩ := exists_basis_of_sum (R := integralRing p A) (C := C)
    (fun m => ((t m).restrictScalars (integralRing p A)).restrict
      (p := connectedLattice p A (fusedPoints P e j m)) (q := connectedLattice p A P)
      (htr m (hadm m)).2.1)
    (fun m => ((r m).restrictScalars (integralRing p A)).restrict
      (p := connectedLattice p A P) (q := connectedLattice p A (fusedPoints P e j m))
      (htr m (hadm m)).2.2.1) (fun _ => 1)
    (fun m y => (Subtype.ext ((htr m (hadm m)).2.2.2.1 y)).trans (one_smul _ y).symm)
    (fun m m' hm y => Subtype.ext (hrt m m' (hadm m) (hadm m') (fun h => hm (Subtype.ext h)) y))
    (fun y => Subtype.ext (by
      simp only [inv_one, one_smul, Submodule.coe_sum]
      exact (Finset.sum_coe_sort C fun m => t m (r m y)).trans (hsum y)))
    fun m => Free.chooseBasis (integralRing p A) (connectedLattice p A (fusedPoints P e j m))
  exact ⟨.of_basis b, .of_basis b⟩

end FurtherNotions.GilmerMasbaum
