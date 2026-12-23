/-
Smooth closed curves crossing in pairs on a compact surface of Euclidean 3-space bounded by a
link.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertSymplecticSystem
import Canon.Lemmas.Surface.ChordsArcsBoundary

/-!
# A symplectic system of closed curves on a surface bounded by a link

A compact smooth surface `F` in `ℝ³` of genus `g` whose boundary is a link `L` with `m + 1`
components carries, for every component `i₀`, `2g` smooth closed curves `α k`, `β k` off the
link such that `α k` and `β k` cross exactly once, transversally, all other pairs are disjoint,
and the classes of the curves together with the classes of the components of `L` other than
`i₀` generate the first homology of `F` (`Knot.exists_symplectic_curves_of_link`).

The surface has `g` pairwise disjoint smooth discs (`Knot.exists_smooth_discs`).  By the
classification of surfaces, these discs carry chords that cross, joined by arcs outside the
discs such that the loops made of a chord and an arc generate the first homology together with
all boundary circles but one (`Surface.IsOfType.exists_chords_arcs_boundary`).  The arcs are
made smooth (`Knot.exists_smooth_path`), and each chord closes up with its arc to a smooth
closed curve with the same class (`Knot.exists_symplectic_curves_of_chords_of_motive`).
-/

open scoped Manifold ContDiff Topology unitInterval
open Metric Set

namespace Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Closed curves crossing in pairs on a surface bounded by a link.**  Let `F` be a subset
of `ℝ³` that is a smooth surface near each of its points off the link `L` and a smooth surface
with edge `L` near each point of `L`, of type `(g, m + 1, 0)`, where `m + 1` is the number of
components of `L`; let `i₀` be a component.  Then there are `2g` closed curves `α k`, `β k` in
`F` off `L`, smooth as periodic curves of `ℝ³`, such that `α k` and `β k` cross exactly once,
transversally, curves with different indices are disjoint, and the classes of these curves
together with the classes of the components of `L` other than `i₀`, as closed curves of `F`,
generate the abelianised fundamental group of `F`. -/
theorem exists_symplectic_curves_of_link {m : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (hint : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p)
    {g : ℕ} (hType : Surface.IsOfType F g (m + 1) 0) (i₀ : Fin (m + 1)) :
    ∃ α β : Fin g → C(Circle, F),
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k z, (α k z : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier) ∧
      (∀ k z, (β k z : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier) ∧
      (∀ k, ∃ s₀ t₀ : ℝ,
        (α k (Circle.exp s₀) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t₀) ∧
        (∀ s t : ℝ, (α k (Circle.exp s) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t) →
          (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi)) ∧
        LinearIndependent ℝ
          ![deriv (fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) s₀,
            deriv (fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) t₀]) ∧
      (∀ k l, k ≠ l → ∀ z w,
        (α k z : EuclideanSpace ℝ (Fin 3)) ≠ α l w ∧ (α k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w ∧
          (β k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w) ∧
      ∀ (x₀ : F) (γα γβ : Fin g → FundamentalGroup F x₀) (d : Fin (m + 1) → C(Circle, F))
        (γd : Fin (m + 1) → FundamentalGroup F x₀),
        (∀ k, FundamentalGroup.RepresentsLoop (γα k) (α k)) →
        (∀ k, FundamentalGroup.RepresentsLoop (γβ k) (β k)) →
        (∀ i t, (d i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L i t) →
        (∀ i, FundamentalGroup.RepresentsLoop (γd i) (d i)) →
          Subgroup.closure (Set.range (fun k => Abelianization.of (γα k)) ∪
            Set.range (fun k => Abelianization.of (γβ k)) ∪
            (fun i => Abelianization.of (γd i)) '' {i | i ≠ i₀}) = ⊤ := by
  classical
  have hC : IsClosed L.carrier := L.isClosed_carrier
  have hconn : ConnectedSpace F := hType.connectedSpace
  have hpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  have hne : (F \ L.carrier).Nonempty := by
    obtain ⟨x⟩ := hType.nonempty
    exact nonempty_diff_of_isSurfaceWithEdgeAt ⟨x, x.2⟩ hedge
  obtain ⟨ψ, hmem, hψsm, hψder, hψemb, hψdisj⟩ := exists_smooth_discs hC hint hne g
  have hdisj : Pairwise fun k l =>
      Disjoint ((fun x => (⟨ψ k x, (hmem k x).1⟩ : F)) '' closedBall 0 1)
        ((fun x => (⟨ψ l x, (hmem l x).1⟩ : F)) '' closedBall 0 1) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact Set.disjoint_left.1 (hψdisj hkl) ⟨a, ha, rfl⟩ ⟨b, hb, congrArg Subtype.val hab⟩
  -- the components of the link, as closed curves of the surface
  have hLC : ∀ i t, L i t ∈ L.carrier := fun i t => Set.mem_iUnion.2 ⟨i, t, rfl⟩
  have hLF : ∀ i t, L i t ∈ F := fun i t =>
    IsSurfaceWithEdgeAt.mem (hedge _ (hLC i t)) (hLC i t)
  have hbex : ∀ i, ∃ γ : C(Circle, F), ∀ t : ℝ, γ (Circle.exp t) = ⟨L i t, hLF i t⟩ := fun i =>
    exists_circleMap_of_periodic ((L.contDiff i).continuous.subtype_mk _)
      (fun t => Subtype.ext (L.periodic i t))
  choose b hb using hbex
  have hbinj : ∀ i j z w, b i z = b j w → i = j ∧ z = w := by
    intro i j z w h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [hb, hb] at h
    obtain ⟨hij, k, hk⟩ := L.injective (congrArg Subtype.val h)
    refine ⟨hij, Circle.exp_eq_exp.2 ⟨k, ?_⟩⟩
    linarith
  have hbnp : ∀ i z, ¬ Surface.IsPlanarAt (b i z) := by
    intro i z
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    have hp : ((b i (Circle.exp s) : F) : EuclideanSpace ℝ (Fin 3)) ∈ L.carrier := by
      rw [hb]
      exact hLC i s
    exact IsSurfaceWithEdgeAt.not_isPlanarAt (hedge _ hp) hp
  have hplanar : ∀ p : F, Surface.IsPlanarAt p → (p : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier :=
    fun p hpl hp => IsSurfaceWithEdgeAt.not_isPlanarAt (hedge p hp) hp hpl
  obtain ⟨P, hPn, hPi, hcross, ca, cb, hcapl, hcbpl, hcad, hcbd, hcacb, hcc, hgen⟩ :=
    hType.exists_chords_arcs_boundary (fun k x => (⟨ψ k x, (hmem k x).1⟩ : F)) hψemb hdisj b
      hbinj hbnp i₀
  obtain ⟨α, β, hαsm, hβsm, hαC, hβC, hcr, hdj, hΦ⟩ :=
    exists_symplectic_curves_of_chords_of_motive
      (fun γ _ hη => exists_smooth_path hC hint γ hη)
      (fun k x => (⟨ψ k x, (hmem k x).1⟩ : F)) hψemb hψsm hψder hdisj P hPn hPi hcross ca cb
      (fun k t => hplanar _ (hcapl k t)) (fun k t => hplanar _ (hcbpl k t)) hcad hcbd hcacb hcc
      (fun x₀ A B => ∀ γ : Fin (m + 1) → FundamentalGroup F x₀,
        (∀ i, FundamentalGroup.RepresentsLoop (γ i) (b i)) →
          Subgroup.closure (Set.range A ∪ Set.range B ∪
            (fun i => Abelianization.of (γ i)) '' {i | i ≠ i₀}) = ⊤)
      (fun x₀ qa qb γ hγ => hgen x₀ qa qb γ hγ)
  refine ⟨α, β, hαsm, hβsm, fun k z => ?_, fun k z => ?_, hcr, hdj,
    fun x₀ γα γβ d γd hγα hγβ hd hγd => ?_⟩
  · rcases hαC k z with h | ⟨x, hx⟩
    · exact h
    · rw [hx]
      exact (hmem k x).2
  · rcases hβC k z with h | ⟨x, hx⟩
    · exact h
    · rw [hx]
      exact (hmem k x).2
  · have hdb : ∀ i, d i = b i := by
      intro i
      ext z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hd, hb]
    exact hΦ x₀ γα γβ hγα hγβ γd fun i => hdb i ▸ hγd i

end Knot
