import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Action.Proofs.Transitive
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ChainSystems
import Canon.Surface.CutSystem.Action.Proofs.Smoothing
import Canon.Surface.Wajnryb.Proofs.Stabiliser.CurveAction

/-!
# Transitivity on members of cut systems

A mapping class carries any tuple of distinct members of a cut system onto any other such tuple.
So any member, any two and any three members of a cut system are a translate of the first, of the
first two and of the first three odd curves of a chain.

## Main results

* `FurtherProofs.DInvariant.Surface.CutSystem.exists_smul_tuple_eq`
* `FurtherProofs.DInvariant.Surface.Wajnryb.exists_smul_oddClasses_eq`
* `FurtherProofs.DInvariant.Surface.Wajnryb.exists_pair`,
  `FurtherProofs.DInvariant.Surface.Wajnryb.exists_triple` -/

noncomputable section

open Set Function

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

namespace CutSystem

/-- A mapping class carries a tuple of distinct members of one cut system onto a tuple of
distinct members of another. -/
theorem exists_smul_tuple_eq [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S) {k : ℕ}
    {s t : CutSystem S g} {a b : Fin k → CurveClass S} (ha : Injective a) (hb : Injective b)
    (has : ∀ i, a i ∈ s.curves) (hbt : ∀ i, b i ∈ t.curves) :
    ∃ m : HomeoMod o (∅ : Set S), ∀ i, m • a i = b i := by
  classical
  obtain ⟨x, hx, hxc, hs⟩ := s.exists_smooth
  obtain ⟨y, hy, hyc, ht⟩ := t.exists_smooth
  choose σ hσ using fun i => hs ▸ has i
  choose τ hτ using fun i => ht ▸ hbt i
  have hσi : Injective σ := fun i j e => ha ((hσ i).symm.trans (e ▸ hσ j))
  have hτi : Injective τ := fun i j e => hb ((hτ i).symm.trans (e ▸ hτ j))
  let e : {z // z ∈ range σ} ≃ {z // z ∈ range τ} :=
    (Equiv.ofInjective σ hσi).symm.trans (Equiv.ofInjective τ hτi)
  let π : Equiv.Perm (Fin g) := e.extendSubtype
  have hπ : ∀ i, π (σ i) = τ i := fun i => by
    rw [Equiv.extendSubtype_apply_of_mem e _ (mem_range_self i)]
    simp only [e, Equiv.trans_apply, Equiv.ofInjective_symm_apply]
    rfl
  have hyπ : Canon.IsCutSystem (y ∘ π) := by
    refine ⟨fun i j hij => hyc.1 (π.injective.ne hij), ?_⟩
    rw [show (⋃ i, ((y ∘ π) i).range) = ⋃ i, (y i).range from
      π.surjective.iUnion_comp fun i => (y i).range]
    exact hyc.2
  obtain ⟨T, hT, hTx⟩ := Canon.exists_isTwistGenerated_image_eq o.toOther hyπ hxc
  obtain ⟨f, rfl, hf⟩ := exists_diffeomorph_eq_of_isTwistGenerated o hT
  let F : homeoGroup o (∅ : Set S) :=
    ⟨f.toHomeomorph, Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (h := f.toHomeomorph) (fun z _ => f.mdifferentiable (by simp) z) fun z _ => hf z,
      fun z hz => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz,
      image_empty _⟩
  refine ⟨QuotientGroup.mk F, fun i => ?_⟩
  rw [← hσ i, ← hτ i, CurveClass.mk_smul_mk]
  refine CurveClass.mk_eq_mk_iff.2 ?_
  show IsotopicWithCompactSupport (f '' (x (σ i)).range) (y (τ i)).range
  rw [hTx (σ i), comp_apply, hπ i]
  exact .refl _

end CutSystem

namespace Wajnryb

variable {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {c : ℕ → Set S}

/-- Some mapping class carries the classes of the first `k` odd curves of a chain onto any `k`
distinct members of a cut system. -/
theorem exists_smul_oddClasses_eq [CompactSpace S] (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) {k : ℕ}
    (hk : k ≤ g) (hsc : ∀ i : Fin k, IsSimpleClosedCurve (c (2 * i + 1))) {s : CutSystem S g}
    {a : Fin k → CurveClass S} (ha : Injective a) (has : ∀ i, a i ∈ s.curves) :
    ∃ m : HomeoMod Sg.orientation (∅ : Set S),
      ∀ i : Fin k, m • CurveClass.mk (c (2 * i + 1)) (hsc i) = a i := by
  refine CutSystem.exists_smul_tuple_eq Sg.orientation
    (s := alternateSystem Sg hg hc (le_refl g)) (fun i j e => ?_) ha
    (fun i => ⟨2 * i + 1, hsc i, ⟨by omega, by omega, .inl ⟨by omega, i, rfl⟩⟩, rfl⟩) has
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · exact absurd e (chainClass_ne Sg hg hc (by omega) (by omega) (by omega))
  · exact Fin.ext h
  · exact absurd e.symm (chainClass_ne Sg hg hc (by omega) (by omega) (by omega))

variable {G : Type*} [Group G] {Sg : ClosedOriented S g} [CompactSpace S]
  {φ : G →* HomeoMod Sg.orientation (∅ : Set S)} {q w : G}

/-- Two members of a cut system are a translate of the first two odd curves. -/
theorem exists_pair (hg : 2 ≤ g) (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hφ : Surjective φ) (h1 : IsSimpleClosedCurve (c 1)) (h3 : IsSimpleClosedCurve (c 3))
    (hq : φ q • CurveClass.mk (c 1) h1 = CurveClass.mk (c 3) h3)
    {s : CutSystem S g} {a b : CurveClass S} (ha : a ∈ s.curves) (hb : b ∈ s.curves)
    (hab : a ≠ b) :
    ∃ u : G, φ u • CurveClass.mk (c 1) h1 = a ∧ φ (u * q) • CurveClass.mk (c 1) h1 = b := by
  have hg' : 2 ≤ g := hg
  obtain ⟨m, hm⟩ := exists_smul_oddClasses_eq Sg hg' hc (k := 2) (by omega)
    (fun i => by fin_cases i <;> assumption) (a := ![a, b]) (s := s)
    (fun i j e => by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i => by fin_cases i <;> assumption)
  obtain ⟨u, rfl⟩ := hφ m
  exact ⟨u, hm 0, by rw [map_mul, mul_smul, hq]; exact hm 1⟩

/-- Three members of a cut system are a translate of the first three odd curves. -/
theorem exists_triple (hg : 3 ≤ g) (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hφ : Surjective φ) (h1 : IsSimpleClosedCurve (c 1)) (h3 : IsSimpleClosedCurve (c 3))
    (h5 : IsSimpleClosedCurve (c 5))
    (hq : φ q • CurveClass.mk (c 1) h1 = CurveClass.mk (c 3) h3)
    (hw : φ w • CurveClass.mk (c 3) h3 = CurveClass.mk (c 5) h5)
    {s : CutSystem S g} {a b d : CurveClass S} (ha : a ∈ s.curves) (hb : b ∈ s.curves)
    (hd : d ∈ s.curves) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ u : G, φ u • CurveClass.mk (c 1) h1 = a ∧ φ (u * q) • CurveClass.mk (c 1) h1 = b ∧
      φ (u * w * q) • CurveClass.mk (c 1) h1 = d := by
  have hg' : 2 ≤ g := by omega
  obtain ⟨m, hm⟩ := exists_smul_oddClasses_eq Sg hg' hc (k := 3) (by omega)
    (fun i => by fin_cases i <;> assumption) (a := ![a, b, d]) (s := s)
    (fun i j e => by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i => by fin_cases i <;> assumption)
  obtain ⟨u, rfl⟩ := hφ m
  refine ⟨u, hm 0, ?_, ?_⟩
  · rw [map_mul, mul_smul, hq]
    exact hm 1
  · rw [map_mul, map_mul, mul_smul, hq, mul_smul, hw]
    exact hm 2

end Wajnryb

end FurtherProofs.DInvariant.Surface
