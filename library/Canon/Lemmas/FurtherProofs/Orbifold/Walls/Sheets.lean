/-
Hypersurfaces which consist of given sheets over a part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Crossing
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line

/-!
# Necks with given sheets

Over a part of a hypersurface, for instance where it crosses others, its neighbourhood may be given:
there it consists of sheets near which the bundle is a cylinder, for another metric.  Elsewhere the
bundle is only isomorphic to a cylinder.

## Main definition

* `FurtherProofs.Orbifold.IsSheeted F A δ N c n C W`: the bundle is a cylinder over the part `W`
  of the hypersurface.

## Main results

* `exists_sheet`: two cylinders over one part of a hypersurface.
* `FurtherProofs.Orbifold.exists_isSheeted`
-/

open scoped Manifold Quaternion Topology
open Set Manifold Function

noncomputable section

/-- **Sheets of a hypersurface.**  Over the part `W` the cylinder `c` is the cylinder `c₁`. -/
theorem exists_sheet {M X Z : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Z]
    {δ : ℝ} (hδ : 0 < δ) {c : OpenPartialHomeomorph (ℝ × Z) M}
    (hc : c.source = Ioo (-δ) δ ×ˢ univ) {c₁ : OpenPartialHomeomorph (ℝ × X) M} {O : Set X}
    (hc₁ : c₁.source = Ioo (-δ) δ ×ˢ O) {W : Set Z} (hW : IsOpen W)
    (h : ∀ u ∈ W, ∃ y ∈ O, ∀ s ∈ Ioo (-δ) δ, c (s, u) = c₁ (s, y)) :
    ∃ i : OpenPartialHomeomorph X Z, i.target = W ∧
      ∀ y ∈ i.source, y ∈ O ∧ ∀ s ∈ Ioo (-δ) δ, c (s, i y) = c₁ (s, y) := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_iff_pos.2 hδ, hδ⟩
  have hs {s : ℝ} (hs : s ∈ Ioo (-δ) δ) (u : Z) : (s, u) ∈ c.source := hc ▸ ⟨hs, trivial⟩
  have hs₁ {s : ℝ} (hs : s ∈ Ioo (-δ) δ) {y : X} (hy : y ∈ O) : (s, y) ∈ c₁.source := hc₁ ▸ ⟨hs, hy⟩
  let t := c₁.trans c.symm
  -- the transition map keeps the times
  have key {y : X} (hy : (0, y) ∈ t.source) (hyW : (t (0, y)).2 ∈ W) :
      y ∈ O ∧ ∀ s ∈ Ioo (-δ) δ, c (s, (t (0, y)).2) = c₁ (s, y) := by
    obtain ⟨z, hz, h1⟩ := h _ hyW
    have h2 : (t (0, y)).1 ∈ Ioo (-δ) δ := (hc.le (c.map_target hy.2)).1
    have h3 : c₁ ((t (0, y)).1, z) = c₁ (0, y) := (h1 _ h2).symm.trans (c.right_inv hy.2)
    obtain rfl : z = y := congrArg Prod.snd (c₁.injOn (hs₁ h2 hz) hy.1 h3)
    exact ⟨hz, h1⟩
  have key' {u : Z} (hu : u ∈ W) : ∃ y, (0, y) ∈ t.source ∧ c₁ (0, y) = c (0, u) ∧
      (t (0, y)).2 = u := by
    obtain ⟨y, hy, h1⟩ := h u hu
    have h2 := (h1 0 h0).symm
    refine ⟨y, ⟨hs₁ h0 hy, ?_⟩, h2, ?_⟩
    · show c₁ (0, y) ∈ c.target
      exact h2 ▸ c.map_source (hs h0 u)
    · show (c.symm (c₁ (0, y))).2 = u
      rw [h2, c.left_inv (hs h0 u)]
  have hinv {y : X} (hy : y ∈ O) : (c₁.symm (c₁ (0, y))).2 = y :=
    congrArg Prod.snd (c₁.left_inv (hs₁ h0 hy))
  refine ⟨{ toFun y := (t (0, y)).2
            invFun u := (c₁.symm (c (0, u))).2
            source := {y | (0, y) ∈ t.source ∩ t ⁻¹' (univ ×ˢ W)}
            target := W
            map_source' y hy := hy.2.2
            map_target' u hu := ?_
            left_inv' y hy := ?_
            right_inv' u hu := ?_
            open_source := (t.isOpen_inter_preimage (isOpen_univ.prod hW)).preimage (by fun_prop)
            open_target := hW
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, rfl, fun y hy => key hy.1 hy.2.2⟩
  · obtain ⟨y, hy, h1, h2⟩ := key' hu
    have h3 := key hy (h2 ▸ hu)
    rw [← h1, hinv h3.1]
    exact ⟨hy, trivial, h2 ▸ hu⟩
  · have h1 := key hy.1 hy.2.2
    rw [h1.2 0 h0, hinv h1.1]
  · obtain ⟨y, hy, h1, h2⟩ := key' hu
    rw [← h1, hinv (key hy (h2 ▸ hu)).1, h2]
  · exact continuous_snd.comp_continuousOn
      (t.continuousOn.comp (by fun_prop : Continuous fun y : X => ((0 : ℝ), y)).continuousOn
        fun y hy => hy.1)
  · refine continuous_snd.comp_continuousOn (c₁.continuousOn_symm.comp
      (c.continuousOn.comp (by fun_prop : Continuous fun u : Z => ((0 : ℝ), u)).continuousOn
        fun u _ => hs h0 u) fun u hu => ?_)
    obtain ⟨y, hy, h1, -⟩ := key' hu
    exact h1 ▸ c₁.map_source hy.1

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}

/-- Near the hypersurface `c (0, y)` the bundle `F` is the cylinder over the slice `N`, up to the
isometries `n` of the fibres.  Over the neighbourhood `W` of the closed part `C` it is the cylinder
itself, for the metric `A`. -/
structure IsSheeted (F : QuaternionBundle T) (A : T.Stretch) (δ : ℝ) (N : SliceDatum (𝓡 3))
    (c : OpenPartialHomeomorph (ℝ × N.Slice) M) (n : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (C W : Set N.Slice) : Prop where
  source_eq : c.source = Ioo (-δ) δ ×ˢ univ
  isPositive : N.frame.cylinder.IsPositive T c
  map_mul (x : ℝ × N.Slice) (p q : ℍ[ℝ]) : n x (p * q) = n x p * n x q
  isCovered : N.bundle.cylinder.IsCovered F.toMetricBundle c n
  isClosed : IsClosed C
  isOpen : IsOpen W
  subset : C ⊆ W
  eq_refl {p : ℝ × N.Slice} : p.2 ∈ W → n p = .refl ℝ ℍ[ℝ]
  isIdentification : N.bundle.cylinder.toMetricBundle.IsIdentification
    (F.stretch A).toMetricBundle (c.restrOpen (univ ×ˢ W) (isOpen_univ.prod isOpen))
  isStraight {p : ℝ × N.Slice} : p ∈ c.source → p.2 ∈ W → ∀ a > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
    IsStraight ((1 + (a - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c p)))

variable {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)} {κ : Type*} [Finite κ]
  {X : κ → Type*} [∀ k, TopologicalSpace (X k)] [∀ k, OrbifoldSpace (𝓡 3) (X k)]
  {S : ∀ k, MetricFrame (𝓡 3) (X k) 3} {P : ∀ k, QuaternionBundle (S k)}

/-- **Necks with given sheets.**  Near the hypersurface `c (0, y)` the bundle `F` is isomorphic to a
cylinder over the slice `N`.  The sheets `W k` of the hypersurface have the neighbourhoods `c₁ k`,
where for the metric `A` the bundle is a cylinder.  Then there is a bundle over the hypersurface
which is isomorphic to that of `N`, and which near the closed part `C` agrees with the sheets. -/
theorem exists_isSheeted {δ : ℝ} (hδ : 0 < δ) {c : OpenPartialHomeomorph (ℝ × N.Slice) M}
    (hc : c.source = Ioo (-δ) δ ×ˢ univ) (hT : N.frame.cylinder.IsPositive T c)
    {n : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hn : ∀ x p q, n x (p * q) = n x p * n x q)
    (hF : N.bundle.cylinder.IsCovered F.toMetricBundle c n) {A : T.Stretch} {O : ∀ k, Set (X k)}
    {c₁ : ∀ k, OpenPartialHomeomorph (ℝ × X k) M} (hc₁ : ∀ k, (c₁ k).source = Ioo (-δ) δ ×ˢ O k)
    (hP : ∀ k, (P k).cylinder.toMetricBundle.IsIdentification (F.stretch A).toMetricBundle (c₁ k))
    (hA : ∀ k, ∀ p ∈ (c₁ k).source, ∀ a > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
      ((1 + (a - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c₁ k p))))
    {W : κ → Set N.Slice} (hW : ∀ k, IsOpen (W k)) (hd : Pairwise (onFun Disjoint W))
    (hWc : ∀ k, ∀ u ∈ W k, ∃ y ∈ O k, ∀ s ∈ Ioo (-δ) δ, c (s, u) = c₁ k (s, y)) {C : Set N.Slice}
    (hC : IsClosed C) (hCW : C ⊆ ⋃ k, W k) :
    ∃ (T' : MetricFrame (𝓡 3) N.Slice 3) (B : QuaternionBundle T') (V : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (n' : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (W' : Set N.Slice), N.frame.IsPositive T' (.refl _) ∧
      (∀ x p q, V x (p * q) = V x p * V x q) ∧ N.bundle.IsCovered B.toMetricBundle (.refl _) V ∧
      ∀ S, IsSheeted F A δ { Slice := N.Slice, frame := T', bundle := B, term := S } c n' C W' := by
  choose i hi hi' using fun k => exists_sheet hδ hc (hc₁ k) (hW k) (hWc k)
  have h1 (k : κ) : (P k).cylinder.toMetricBundle.IsIdentification (F.stretch A).toMetricBundle
      (((OpenPartialHomeomorph.refl ℝ).prod (i k)).trans c) := by
    refine ((hP k).restrOpen (isOpen_univ.prod (i k).open_source)).of_eqOnSource ⟨?_, ?_⟩
    · ext p
      have h2 : p ∈ (((OpenPartialHomeomorph.refl ℝ).prod (i k)).trans c).source ↔
          p.2 ∈ (i k).source ∧ p.1 ∈ Ioo (-δ) δ := by
        simp [hc]
      have h3 : p ∈ ((c₁ k).restrOpen (univ ×ˢ (i k).source)
          (isOpen_univ.prod (i k).open_source)).source ↔
          (p.1 ∈ Ioo (-δ) δ ∧ p.2 ∈ O k) ∧ p.2 ∈ (i k).source := by
        simp [hc₁]
      rw [h2, h3]
      exact ⟨fun h => ⟨⟨h.2, (hi' k _ h.1).1⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩
    · rintro p hp
      have h2 : p.2 ∈ (i k).source ∧ p.1 ∈ Ioo (-δ) δ := by simpa [hc] using hp
      exact (hi' k _ h2.1).2 _ h2.2
  obtain ⟨S₁, B₁, V, n₁, W₁, hW₁, hCW₁, hS₁, hV, hB₁, hn₁, hF₁, hnW₁, hA₁⟩ :=
    QuaternionBundle.exists_bundle_of_crossing hδ hc hT hn hF
      (i := i) (fun k l hkl => by simpa only [onFun, hi] using hd hkl) h1 hC (by simpa only [hi])
  refine ⟨S₁, B₁, V, n₁, W₁ ∩ ⋃ k, W k, hS₁.symm, hV, hB₁, fun S => ⟨hc, ?_, hn₁, hF₁, hC,
    hW₁.inter (isOpen_iUnion hW), subset_inter hCW₁ hCW, fun hp => hnW₁ _ hp.1, ?_,
    fun {p} hp hpW => ?_⟩⟩
  · have h5 := hS₁.cylinder_refl.trans hT
    rwa [OpenPartialHomeomorph.refl_trans] at h5
  · refine (hA₁.restrOpen (isOpen_univ.prod (isOpen_iUnion hW))).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    ext p
    simp [and_assoc]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hpW.2
    obtain ⟨y, hy, h5⟩ := hWc k _ hk
    have hp1 : p.1 ∈ Ioo (-δ) δ := (hc.le hp).1
    have h6 := hA k (p.1, y) (by rw [hc₁]; exact ⟨hp1, hy⟩)
    rwa [← h5 _ hp1] at h6

end FurtherProofs.Orbifold
