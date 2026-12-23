/-
Nodes of nearby Morse members of a family of functions on a four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.LinearField
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Shared
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.Transport

/-!
# Nodes of nearby members

Every pseudo-gradient can be changed near the critical points to one linear there in adapted
charts.  If every Morse function has a node of such a field and any two nodes of one function
are joined, then so are the nodes of nearby Morse members of a family: after a flow they share
the field, hence its node.

## Main results

* `HandleCalculus.exists_isPseudoGradient_adapted`: a pseudo-gradient made adapted;
* `HandleCalculus.IsAdaptedAt.isLinearZero`: an adapted zero is linear, of the index of the chart;
* `HandleCalculus.Cerf.eventually_areNodesJoined`: nearby Morse members are joined.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin n)} {p : M}

omit [IsManifold (𝓡 n) ∞ M] in
/-- Being adapted at a point depends only on the field near it. -/
theorem IsAdaptedAt.congr (h : IsAdaptedAt f X p)
    (hXY : ∀ᶠ x in 𝓝 p, Y x = X x) : IsAdaptedAt f Y p := by
  obtain ⟨i, e, he, hX⟩ := h
  exact ⟨i, e, he, (hX.and hXY).mono fun x hx => by rw [hx.2]; exact hx.1⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- An adapted zero is a linear zero of the index of its chart. -/
theorem IsAdaptedAt.isLinearZero (h : IsAdaptedAt f X p) :
    ∃ (i : ℕ) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      IsAdaptedChart f p i e ∧ IsLinearZero X p i := by
  obtain ⟨i, e, he, hX⟩ := h
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hX
  refine ⟨i, e, he, he.le, e.restr U, restr_mem_maximalAtlas _ he.mem_atlas hUo, ?_, he.map_center,
    fun x hx l => ?_⟩
  · rw [e.restr_source' U hUo]
    exact ⟨he.mem_source, hpU⟩
  · rw [e.restr_source' U hUo] at hx
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z l) (hU x hx.2)

/-- A pseudo-gradient with finitely many zeros can be changed off a given closed set without
critical points to one adapted at every critical point. -/
theorem exists_isPseudoGradient_adapted_of_finite [T2Space M] [SigmaCompactSpace M]
    (hf : IsMorseFunction (𝓡 n) f) (hfin : {p | IsCriticalPoint (𝓡 n) f p}.Finite)
    (hX : IsPseudoGradient f X) {L : Set M} (hLc : IsClosed L)
    (hL : ∀ q, IsCriticalPoint (𝓡 n) f q → q ∉ L) :
    ∃ Z, IsPseudoGradient f Z ∧ EqOn Z X L ∧
      ∀ q, IsCriticalPoint (𝓡 n) f q → IsAdaptedAt f Z q := by
  have : Finite {p // IsCriticalPoint (𝓡 n) f p} := hfin.to_subtype
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  choose i e he using fun q : {p // IsCriticalPoint (𝓡 n) f p} => exists_isAdaptedChart hf q.2
  have ho : ∀ q : {p // IsCriticalPoint (𝓡 n) f p}, IsOpen (U q.1 ∩ Lᶜ) := fun q =>
    (hU q.1).2.inter hLc.isOpen_compl
  set e' := fun q : {p // IsCriticalPoint (𝓡 n) f p} => (e q).restr (U q.1 ∩ Lᶜ)
  have hs : ∀ q, (e' q).source = (e q).source ∩ (U q.1 ∩ Lᶜ) := fun q =>
    (e q).restr_source' _ (ho q)
  have hnormal : ∀ q, IsNormalChart f q.1 (i q) (e' q) := fun q =>
    (he q).toIsNormalChart.restr (ho q) ⟨(hU q.1).1, hL _ q.2⟩
  have hdis' : ∀ q q', q ≠ q' → Disjoint (e' q).source (e' q').source := fun q q' hne => by
    simp only [hs]
    exact (hdis q.2 q'.2 fun h => hne (Subtype.ext h)).mono (fun _ h => h.2.1) fun _ h => h.2.1
  have hdL : ∀ q, Disjoint (e' q).source L := fun q => by
    simp only [hs]
    exact Set.disjoint_left.2 fun x hx => hx.2.2
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  choose K hKn hKc hKs using fun q => exists_mem_nhds_isClosed_subset
    ((e' q).open_source.mem_nhds (hnormal q).mem_source)
  obtain ⟨Z, hZ, hZL, hZlin⟩ := exists_isLinearChart_of_finite hX hf hfin hnormal hdis' hKc hKs
    (fun q => mem_interior_iff_mem_nhds.2 (hKn q)) hdL
  refine ⟨Z, hZ, hZL, fun q hq => ⟨_, e ⟨q, hq⟩, he ⟨q, hq⟩, ?_⟩⟩
  filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds (hZlin ⟨q, hq⟩).mem_source]
    with x hx
  exact PiLp.ext fun l => (hZlin ⟨q, hq⟩).differential_apply x hx l

/-- A pseudo-gradient can be changed off a given closed set without critical points to one
adapted at every critical point. -/
theorem exists_isPseudoGradient_adapted [CompactSpace M] [T2Space M]
    (hf : IsMorseFunction (𝓡 n) f) (hX : IsPseudoGradient f X) {L : Set M} (hLc : IsClosed L)
    (hL : ∀ q, IsCriticalPoint (𝓡 n) f q → q ∉ L) :
    ∃ Z, IsPseudoGradient f Z ∧ EqOn Z X L ∧
      ∀ q, IsCriticalPoint (𝓡 n) f q → IsAdaptedAt f Z q :=
  exists_isPseudoGradient_adapted_of_finite hf hf.finite_setOf_isCriticalPoint hX hLc hL

namespace Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- If every Morse function has a node of an adapted field and any two nodes of one Morse
function are joined, then the nodes of nearby Morse members of a family are joined. -/
theorem eventually_areNodesJoined
    (hex : ∀ g : M → ℝ, IsMorseFunction (𝓡 4) g → ∃ X φ, ∃ N : Node M, IsPseudoGradient g X ∧
      (∀ q, IsCriticalPoint (𝓡 4) g q → IsAdaptedAt g X q) ∧ IsFieldNode X φ N)
    (hfix : ∀ g : M → ℝ, IsMorseFunction (𝓡 4) g → AreNodesJoined g g) {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {t₀ : ℝ}
    (hf : IsMorseFunction (𝓡 4) (F t₀)) : ∀ᶠ t in 𝓝 t₀, AreNodesJoined (F t₀) (F t) := by
  obtain ⟨Ψ, -, hΨf, -, -, -, hshare⟩ := exists_flowMap_shared hF hf
  obtain ⟨X, φ, N₀, hX, hXad, hN₀⟩ := hex _ hf
  filter_upwards [hshare X hX hXad, eventually_isMorseFunction hF hf] with t hXt hft
  obtain ⟨N₁, hN₁, hmove⟩ := IsNodeOf.exists_isMove (Ψ t) (hΨf t) hft.1
    (N := N₀) ⟨X, φ, hXt, hN₀⟩
  intro N N' hN hN'
  exact .trans _ _ _ (hfix _ hf N N₀ hN ⟨X, φ, hX, hN₀⟩)
    (.trans _ _ _ (.rel _ _ hmove) (hfix _ hft N₁ N' hN₁ hN'))

end Cerf

end HandleCalculus
