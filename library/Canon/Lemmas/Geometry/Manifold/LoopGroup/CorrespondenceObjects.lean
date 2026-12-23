/-
The loop group space of a compact quasi-Hamiltonian space, as an object.
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceFibre

/-!
# Fibre products as objects

The loop group space of a compact quasi-Hamiltonian space, stated for the objects of the
equivalence theorem.

## Main results

* `LieGroup.QuasiHamiltonianSpace.exists_isFibreProduct`.
-/

open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)]

/-- The fibre product of a compact quasi-Hamiltonian space with the connections is a loop group
space with proper moment map of which it is the holonomy manifold. -/
theorem QuasiHamiltonianSpace.exists_isFibreProduct {m : OrthogonalStructure 𝓘(ℝ, E) G}
    (_hm : ∀ X, X ≠ 0 → 0 < m.form X X) {d : ℕ} (M : QuasiHamiltonianSpace.{v} m d)
    [CompactSpace M.carrier] :
    ∃ (N : HamiltonianLoopSpace.{v} m s) (q : N.carrier → M.carrier),
      N.IsFibreProduct M q ∧ M.IsHolonomyManifoldOf N q ∧ IsProperMap N.momentMap := by
  obtain ⟨F, i₁, i₂, i₃, ch, mf, act, hval, hinj, htan, -, hN, hp, hH⟩ :=
    M.isQuasiHamiltonian.exists_loopSpace (s := s) _hm
  refine ⟨⟨F, {p : M.carrier × LoopConnection E s // M.momentMap p.1 = loopHolonomy p.2 1},
    _, _, hN⟩, fun x => x.1.1, ⟨hH.1.contMDiff, fun x y e => Subtype.ext e,
    fun p => ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hp' => ⟨⟨p, hp'⟩, rfl⟩⟩, fun x v α => ?_⟩, hH, hp⟩
  have hd : ∀ u, mfderiv 𝓘(ℝ, F) ((𝓡 d).prod 𝓘(ℝ, LoopConnection E s)) Subtype.val x u =
      (mfderiv 𝓘(ℝ, F) (𝓡 d) (fun z => z.1.1) x u,
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, LoopConnection E s) (fun z => z.1.2) x u) := fun u =>
    DFunLike.congr_fun (mfderiv_prodMk
      ((hH.1.contMDiff x).mdifferentiableAt (by simp))
      ((hN.contMDiff_momentMap x).mdifferentiableAt (by simp))) u
  rw [← htan x v α]
  refine ⟨fun ⟨u, hu, _⟩ => ⟨u, (hd u).trans (Prod.ext hu.1 hu.2)⟩, fun ⟨u, hu⟩ => ?_⟩
  rw [hd] at hu
  refine ⟨u, ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩, fun u' hu' => hinj x ?_⟩
  rw [hd, hd, hu]
  exact Prod.ext hu'.1 hu'.2

end LieGroup

end
