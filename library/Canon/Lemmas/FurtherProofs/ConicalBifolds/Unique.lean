/-
Conical bifolds along smooth surfaces are unique up to isotopy.
-/
import Canon.Lemmas.Manifold.EquationSystem.TwoSystems
import Canon.Lemmas.FurtherProofs.BifoldPart.Atlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootChange

/-!
# Bifolds in normal coordinates are unique

Two bifolds in normal coordinates along one smooth surface differ by an isotopy of the manifold
which keeps the points of the surface.  Where they agree already the isotopy does nothing, and there
the surface may have singular points.

## Main result

* `InstantonWeb.BifoldAtlas.exists_isotopy_isIsoAt`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace InstantonWeb.BifoldAtlas

open FurtherProofs.Orbifold FurtherProofs.ConicalBifolds

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {S : Set M} {A A' : BifoldAtlas n I M S}

/-- **Bifolds in normal coordinates along a smooth surface are unique** up to isotopy.  They agree
already near the closed set `C`, where the surface may have singular points.  The isotopy keeps the
points of `S`, and those of a set `w` which is given near `S` by real values of equations of `S`. -/
theorem exists_isotopy_isIsoAt {C O w : Set M} (hS : ∀ p ∈ S \ C, ∃ v : M → ℂ,
      (∀ᶠ x in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v x ∧ (v x = 0 ↔ x ∈ S) ∧ (x ∈ w → (v x).im = 0)) ∧
        Surjective (mfderiv I 𝓘(ℝ, ℂ) v p)) (hA : ∀ p ∈ S \ C, A.IsConicalAt p)
    (hA' : ∀ p ∈ S \ C, A'.IsConicalAt p) (hC : IsClosed C) (hO : IsOpen O) (hSO : S \ C ⊆ O)
    (hCc : IsCompact (closure Cᶜ)) (hAC : ∀ p ∈ C, A.IsIsoAt A' id p) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t, ∀ p ∈ C ∪ S ∪ Oᶜ ∪ w, ψ t p = p) ∧ ∀ p, A.IsIsoAt A' (ψ 1) p := by
  have hS' (p) (hp : p ∈ S \ C) : ∃ v : M → ℂ, (∀ᶠ x in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v x ∧
      (v x = 0 ↔ x ∈ S)) ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) v p) :=
    (hS p hp).imp fun v hv => ⟨hv.1.mono fun x hx => ⟨hx.1, hx.2.1⟩, hv.2⟩
  obtain ⟨U, f, hf, hpU, hr⟩ := exists_isEquationSystem hC hS' hA
  obtain ⟨U', f', hf', hpU', hr'⟩ := exists_isEquationSystem hC hS' hA'
  have hsm {ι : Type _} {V : ι → Set M} {g : ι → M → ℂ} (hg : IsEquationSystem I S V g) {k : ι}
      {x : M} (hx : x ∈ V k) : (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g k) y) ∧
        (g k x = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) (g k) x)) :=
    ⟨eventually_of_mem ((hg.isOpen k).mem_nhds hx) fun y hy =>
      (hg.contMDiffOn k).contMDiffAt ((hg.isOpen k).mem_nhds hy),
      fun h => hg.surjective hx ((hg.eq_zero_iff hx).1 h)⟩
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hSc : IsClosed S := isOpen_compl_iff.1 (FurtherProofs.BifoldPart.regularPart A).isOpen
  have hP : IsOpen {p | A.IsIsoAt A' id p} := isOpen_iff_eventually.2 fun p hp => hp.eventually
  obtain ⟨K, hK, hSK, hKO⟩ := exists_compact_between (hCc.of_isClosed_subset (hSc.sdiff hP)
      fun p hp => subset_closure fun h => hp.2 (hAC p h)) (hO.inter hC.isOpen_compl)
    fun p hp => ⟨hSO ⟨hp.1, fun h => hp.2 (hAC p h)⟩, fun h => hp.2 (hAC p h)⟩
  obtain ⟨ψ, hψ, hψK, h⟩ := hf.exists_isotopy_of_isClosed (w := w) hf' hSc hC
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpU _⟩) (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpU' _⟩) hP hK
    (disjoint_left.2 fun p hp => (hKO hp).2)
    (fun p hp => by_contra fun h => hp.2 (hSK ⟨hp.1.1, h⟩)) (fun p q x hx hp hq => by
      obtain ⟨i, j, θ, y, hy, rfl, hθy, hθ, e⟩ := hx
      obtain ⟨r, h1⟩ := hr p i y hy hp
      obtain ⟨r', h2⟩ := hr' q j (θ y) hθy (e.self_of_nhds ▸ hq)
      exact h1.isConformalAt ((h2.comp hθ).congr (e.mono fun _ h => h.symm)) (hA p p.2).finrank_eq
        (hsm hf hp).1 (hsm hf hp).2 (hsm hf' hq).1 (hsm hf' hq).2)
    fun p hp => hS p ⟨hp.1, (hKO (interior_subset hp.2)).2⟩
  refine ⟨ψ, hψ, fun t p hp => hψK t p ?_, fun p => ?_⟩
  · obtain ((hp | hp) | hp) | hp := hp
    exacts [.inl fun h => (hKO h).2 hp, .inr (.inl hp), .inl fun h => hp (hKO h).1, .inr (.inr hp)]
  by_cases hpC : p ∈ C
  · refine (hAC p hpC).congr ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => (hKO h).2 hpC] with q hq
      using hψK 1 q (.inl hq)
  by_cases hpS : p ∈ S
  swap
  · exact (isIsoAt_iff_of_notMem hpS fun h =>
      hpS ((ψ 1).injective (hψK 1 _ (.inr (.inl h))) ▸ h)).2 ((ψ 1).isLocalDiffeomorph p)
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  set q : ↥(S \ C) := ⟨A.chart i x, hpS, hpC⟩
  have hq : ψ 1 (A.chart i x) = q := hψK 1 _ (.inr (.inl hpS))
  have hqU : ψ 1 (A.chart i x) ∈ U' q := hq ▸ hpU' q
  obtain ⟨j, y, hy, hyq⟩ := A'.exists_chart q
  obtain ⟨r, h1⟩ := hr q i x hx (hpU q)
  obtain ⟨r', h2⟩ := hr' q j y hy (hyq ▸ hpU' q)
  obtain ⟨r'', h3⟩ := h1.exists_of_isConformalAt (h q q _ hpC (hpU q) hqU)
  obtain ⟨φ, hxφ, hφx, hφ, hφ', he⟩ := (h3.postcomp ((ψ 1).isLocalDiffeomorph
    _)).exists_openPartialHomeomorph h2 (hyq.trans hq.symm) (hA q q.2).finrank_eq
      (hA q q.2).finrank_eq (hsm hf' hqU).1 (hsm hf' hqU).2
  exact ⟨i, j, φ, x, hx, rfl, hφx.symm ▸ hy, ⟨{ φ with
    contMDiffOn_toFun := hφ
    contMDiffOn_invFun := hφ' }, hxφ, fun _ _ => rfl⟩, eventually_of_mem
      (φ.open_source.mem_nhds hxφ) he⟩

end InstantonWeb.BifoldAtlas
