/-
The counts of triangles of each multiplicity along a regular homotopy.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.PathParity

/-!
# The levels of a regular homotopy

Between corners with antichains of domains the triangles of index minus one of a regular homotopy
are finitely many in each multiplicity up to the bound.  Their numbers are a null homotopy of the
sum of the counts of rigid triangles of the two families, up to the same multiplicity (Ozsváth and
Szabó, Proposition 8.13).

## Main definitions

* `FurtherProofs.FloerNaturality.PathLevelTriangle`: the triangles of one multiplicity.

## Main results

* `FurtherProofs.FloerNaturality.IsRegularHomotopy.finite_pathLevelTriangle`: they are finitely
  many.
* `FurtherProofs.FloerNaturality.convolve_pathLevelTriangle`: the homotopy.
-/

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Degeneration FurtherTheory.TriangleLevels
open FloerAnalysis.FlavourLevels (HasDomainAntichain IsClassClosed)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Configurations

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (α β γ : Fin d → Circle → S) (p : S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- The triangles of index minus one of a path of families of multiplicity `n` at the point. -/
abbrev PathLevelTriangle (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) : Type _ :=
  {t : PathTriangles (range ∘ α) (range ∘ β) (range ∘ γ) H x.1 y.1 v.1 //
    IsTriangleMultiplicity p t.1.1 n}

variable {α β γ p Jab Jbc Jac H}

/-- The configurations of a path that splice to the multiplicity `n`, sorted by that of the first
piece. -/
theorem exists_equiv_pathConfigurations
    (off : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k))
    (nonneg_ab : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') (n : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 n → 0 ≤ n)
    (nonneg_bc : ∀ (y y' : Gen β γ) (t : Disc β γ Jbc y y') (n : ℤ),
      IsClassMultiplicity (range ∘ β) (range ∘ γ) p t.1.1 n → 0 ≤ n)
    (nonneg_ac : ∀ (v v' : Gen α γ) (t : Disc α γ Jac v v') (n : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ γ) p t.1.1 n → 0 ≤ n)
    (nonneg : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ)
      (t : PathTriangles (range ∘ α) (range ∘ β) (range ∘ γ) H x.1 y.1 v.1) (n : ℤ),
      IsTriangleMultiplicity p t.1.1 n → 0 ≤ n)
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) :
    Nonempty ((((Σ (x' : Gen α β) (k : ↥(Finset.Icc (0 : ℤ) n)),
        DiscLevels.LevelDisc α β p Jab x x' k.1 × PathLevelTriangle α β γ p H x' y v (n - k.1)) ⊕
      (Σ (y' : Gen β γ) (k : ↥(Finset.Icc (0 : ℤ) n)),
        DiscLevels.LevelDisc β γ p Jbc y y' k.1 × PathLevelTriangle α β γ p H x y' v (n - k.1))) ⊕
      (Σ (v' : Gen α γ) (k : ↥(Finset.Icc (0 : ℤ) n)),
        PathLevelTriangle α β γ p H x y v' k.1 × DiscLevels.LevelDisc α γ p Jac v' v (n - k.1))) ≃
      {t : PathConfigurations (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac H x y v //
        IsTriangleMultiplicity p
          (pathGlue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac H x y v t) n}) := by
  have h₁ : ∀ k, p ∉ (range ∘ α) k := fun k => (off k).1
  have h₂ : ∀ k, p ∉ (range ∘ β) k := fun k => (off k).2.1
  have h₃ : ∀ k, p ∉ (range ∘ γ) k := fun k => (off k).2.2
  refine ⟨Equiv.ofBijective (fun s => match s with
    | .inl (.inl s) => ⟨.inl (.inl ⟨s.1, s.2.2.1.1, s.2.2.2.1⟩), ?_⟩
    | .inl (.inr s) => ⟨.inl (.inr ⟨s.1, s.2.2.1.1, s.2.2.2.1⟩), ?_⟩
    | .inr s => ⟨.inr ⟨s.1, s.2.2.1.1, s.2.2.2.1⟩, ?_⟩) ⟨?_, ?_⟩⟩
  · have := isTriangleMultiplicity_spliceFirst h₁ h₂ h₃ s.2.2.1.2 s.2.2.2.2
    rwa [add_sub_cancel] at this
  · have := isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ s.2.2.1.2 s.2.2.2.2
    rwa [add_sub_cancel] at this
  · have := isTriangleMultiplicity_spliceThird h₁ h₂ h₃ s.2.2.1.2 s.2.2.2.2
    rwa [add_sub_cancel] at this
  · rintro ((⟨x', ⟨k, hk⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨x', ⟨k, hk⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩) |
        ⟨x', ⟨k, hk⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩)
      ((⟨x'', ⟨k', hk'⟩, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ | ⟨x'', ⟨k', hk'⟩, ⟨a', ha'⟩, ⟨b', hb'⟩⟩) |
        ⟨x'', ⟨k', hk'⟩, ⟨a', ha'⟩, ⟨b', hb'⟩⟩) e <;>
      simp only at e <;> cases e
    · obtain rfl : k = k' :=
        (CLS.existsUnique_hasClassMultiplicity h₁ h₂ a.1.1).unique ha ha'
      rfl
    · obtain rfl : k = k' :=
        (CLS.existsUnique_hasClassMultiplicity h₂ h₃ a.1.1).unique ha ha'
      rfl
    · obtain rfl : k = k' :=
        (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ a.1.1).unique ha ha'
      rfl
  · rintro ⟨(⟨x', a, b⟩ | ⟨y', a, b⟩) | ⟨v', a, b⟩, ht⟩
    · obtain ⟨k, hk, -⟩ := CLS.existsUnique_hasClassMultiplicity h₁ h₂ a.1.1
      obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity h₁ h₂ h₃ b.1.1
      have e : k + m = n := (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique
        (isTriangleMultiplicity_spliceFirst h₁ h₂ h₃ hk hm) ht
      have := nonneg_ab x x' a k hk
      have := nonneg x' y v b m hm
      exact ⟨.inl (.inl ⟨x', ⟨k, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, ⟨a, hk⟩, b,
        by rwa [show n - k = m by omega]⟩), rfl⟩
    · obtain ⟨k, hk, -⟩ := CLS.existsUnique_hasClassMultiplicity h₂ h₃ a.1.1
      obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity h₁ h₂ h₃ b.1.1
      have e : k + m = n := (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique
        (isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ hk hm) ht
      have := nonneg_bc y y' a k hk
      have := nonneg x y' v b m hm
      exact ⟨.inl (.inr ⟨y', ⟨k, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, ⟨a, hk⟩, b,
        by rwa [show n - k = m by omega]⟩), rfl⟩
    · obtain ⟨k, hk, -⟩ := existsUnique_isTriangleMultiplicity h₁ h₂ h₃ a.1.1
      obtain ⟨m, hm, -⟩ := CLS.existsUnique_hasClassMultiplicity h₁ h₃ b.1.1
      have e : k + m = n := (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ _).unique
        (isTriangleMultiplicity_spliceThird h₁ h₂ h₃ hk hm) ht
      have := nonneg x y v' a k hk
      have := nonneg_ac v' v b m hm
      exact ⟨.inr ⟨v', ⟨k, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, ⟨a, hk⟩, b,
        by rwa [show n - k = m by omega]⟩, rfl⟩

end Configurations

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {b : ℕ} {T T₀ T₁ : ℝ} {K K' : D.FamilyOn}
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : IsRegularHomotopy Δ p i j l (J i j) (J j l) (J i l) b T K K' H)
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T₀ K)
  (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T₁ K')
  (hreg : IsRegularUpTo p i j l (b : ℤ) K) (hreg' : IsRegularUpTo p i j l (b : ℤ) K')
  [Subsingleton (Fin D.k)] (m : Fin D.k)

/-- With one basepoint its multiplicity is the only one. -/
theorem multiplicityLE_of_isTriangleMultiplicity {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {ψ : D.TriClass x y v} {n b : ℤ} (hψ : IsTriangleMultiplicity (D.w m) ψ n)
    (hn : n ≤ b) : MultiplicityLE b ψ := fun m' k hk => by
  obtain rfl := Subsingleton.elim m' m
  exact ((existsUnique_isTriangleMultiplicity (D.w_notMem_circle' _ i) (D.w_notMem_circle' _ j)
    (D.w_notMem_circle' _ l) ψ).unique hk hψ).trans_le hn

include hp hp' hJij hJjl hJil hH hK hK' hreg hreg'

/-- **Finitely many triangles of index minus one** of each multiplicity up to the bound, between
corners with an antichain of triangle domains. -/
theorem IsRegularHomotopy.finite_pathLevelTriangle {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (hanti : HasTriangleAntichain ∅ x y v) {n : ℤ} (hn : n ≤ b) :
    Finite (PathLevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) H x y v n) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let f := Infinite.natEmbedding
    (PathLevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) H x y v n)
  have hle : ∀ ψ : D.TriClass x y v, IsTriangleMultiplicity (D.w m) ψ n → MultiplicityLE b ψ :=
    fun ψ hψ => multiplicityLE_of_isTriangleMultiplicity m hψ hn
  have htime : ∀ a, (f a).1.2.1.1 ∈ Icc (0 : ℝ) 1 := fun a => Ioo_subset_Icc_self
    (hH.time_mem_Ioo hij hjl hil hp hp' hJij.path hJjl.path hJil.path hK hK' hreg hreg'
      (hle _ (f a).2) (by norm_num) (f a).1.1.2 (f a).1.2)
  obtain ⟨s, -, χ, hχ, hs⟩ := isCompact_Icc.tendsto_subseq htime
  obtain ⟨M, hM⟩ := exists_multiplicity_bound_of_antichain Δ hij hjl hil hanti (-1) fun _ => n
  obtain ⟨C, hC⟩ := exists_energy_le_triangles Δ G hij hjl hil (fun _ => hJij.path)
    (fun _ => hJjl.path) (fun _ => hJil.path) (K := fun τ : Icc (0 : ℝ) 1 => H τ)
    (hH.continuous.comp continuous_subtype_val) fun τ => hH.isTriangleFamily τ
  obtain ⟨φ, c, U, hU, hφ, hev, hlim⟩ := exists_subseq_tendsto_of_index_le Δ hij hjl hil hJij.path
    hJjl.path hJil.path (K := fun a => H (f (χ a)).1.2.1.1) (fun a => hH.isTriangleFamily _)
    (hH.isTriangleFamily s) ((hH.continuous.tendsto s).comp hs) he
    (hJij.hasPositiveIndex hp hp') (hJjl.hasPositiveIndex hp hp') (hJil.hasPositiveIndex hp hp')
    (μ₀ := -1) (b₀ := b) (fun x y v ψ μ ⟨u, hu⟩ hψ hμ => hH.neg_one_le_index hij hjl hil hp hp'
      hJij.path hJjl.path hJil.path hψ hμ ⟨(s, u), hu⟩) m G (ψ := fun a => (f (χ a)).1.1.1)
    (u := fun a => (f (χ a)).1.2.1.2) (fun a => (f (χ a)).1.2.2)
    (fun a => ⟨-1, le_rfl, (f (χ a)).1.1.2⟩) (fun a => hle _ (f (χ a)).2) (A := C * M) fun a => by
      rw [ENNReal.coe_mul, ENNReal.coe_natCast]
      exact hC ⟨_, htime (χ a)⟩ x y v _ _ (f (χ a)).1.2.2 M (hM _ (f (χ a)).1.1.2
        (fun m' => Subsingleton.elim m m' ▸ (f (χ a)).2) fun z hz k hk' =>
          (Δ.multiplicity_nonneg_of_triangle (hH.isTriangleFamily _) (f (χ a)).1.2.2
            (Δ.marked_finite_and_off.2 z hz) hk').1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  have hc : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c (-1) ∧
      MultiplicityLE b c := hn₀ n₀ le_rfl ▸ ⟨(f (χ (φ n₀))).1.1.2, hle _ (f (χ (φ n₀))).2⟩
  have := hH.discreteTopology hij hjl hil hp hp' hJij.path hJjl.path hJil.path hc.2 hc.1
  have hmem : ∀ a, (f (χ (φ (a + n₀)))).1.2.1 ∈ pathModuli H c := fun a =>
    hn₀ (a + n₀) (Nat.le_add_left _ _) ▸ (f (χ (φ (a + n₀)))).1.2.2
  have ht : Tendsto (fun a => (⟨_, hmem a⟩ : pathModuli H c)) atTop (𝓝 ⟨(s, U), hU⟩) :=
    tendsto_subtype_rng.2 (((hs.comp hφ.tendsto_atTop).prodMk_nhds hlim).comp
      (tendsto_add_atTop_nat n₀))
  rw [nhds_discrete] at ht
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (tendsto_pure.1 ht)
  have key : ∀ s s' : PathLevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) H
      x y v n, s.1.2.1 = s'.1.2.1 → s = s' := by
    rintro ⟨⟨⟨ψ, hψ⟩, ⟨u, hu⟩⟩, hs⟩ ⟨⟨⟨ψ', hψ'⟩, ⟨u', hu'⟩⟩, hs'⟩ (rfl : u = u')
    obtain rfl : ψ = ψ' := hu.snd.1.symm.trans hu'.snd.1
    rfl
  exact (hχ (hφ (Nat.add_lt_add_right n₁.lt_succ_self n₀))).ne (f.injective (key _ _
    (congrArg Subtype.val ((hn₁ n₁ le_rfl).trans (hn₁ (n₁ + 1) n₁.le_succ).symm))))

/-- **The homotopy of the counts.**  Between sets with antichains that are closed under classes the
numbers of triangles of index minus one of each multiplicity up to the bound are a null homotopy
of the sum of the counts of rigid triangles of the two families. -/
theorem convolve_pathLevelTriangle (hk : D.k = 1) {Gab : Set (D.Generator i j)}
    {Gbc : Set (D.Generator j l)} {Gac : Set (D.Generator i l)}
    (hab : HasDomainAntichain (D.pair i j hij) Gab) (hab' : IsClassClosed (D.pair i j hij) Gab)
    (hbc : HasDomainAntichain (D.pair j l hjl) Gbc) (hbc' : IsClassClosed (D.pair j l hjl) Gbc)
    (hac : HasDomainAntichain (D.pair i l hil) Gac) (hac' : IsClassClosed (D.pair i l hil) Gac)
    (hanti : ∀ x ∈ Gab, ∀ y ∈ Gbc, ∀ v ∈ Gac, HasTriangleAntichain ∅ x y v)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hx : x ∈ Gab) (hy : y ∈ Gbc) (hv : v ∈ Gac) {n : ℤ} (hn : n ≤ b) :
    let h := fun (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (k : ℤ) =>
      (Nat.card (PathLevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) H x y v k) : ZMod 2)
    let c := fun (L : D.FamilyOn) => triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (D.w m) L x.1 y.1 v.1 n
    FlavourLevels.convolve (DiscLevels.count (D.curve i) (D.curve j) (D.w m) (J i j))
        (fun x' v => h x' y v) x v n +
      FlavourLevels.convolve (DiscLevels.count (D.curve j) (D.curve l) (D.w m) (J j l))
        (fun y' v => h x y' v) y v n +
      FlavourLevels.convolve (fun x v' => h x y v')
        (DiscLevels.count (D.curve i) (D.curve l) (D.w m) (J i l)) x v n + (c K + c K') = 0 := by
  classical
  intro h c
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  have := Fintype.ofFinite (Gen (D.curve i) (D.curve j))
  have := Fintype.ofFinite (Gen (D.curve j) (D.curve l))
  have := Fintype.ofFinite (Gen (D.curve i) (D.curve l))
  have hi := D.isCurveFamily_curve i
  have hj := D.isCurveFamily_curve j
  have hl := D.isCurveFamily_curve l
  have cij := D.transverse i j hij
  have cjl := D.transverse j l hjl
  have cil := D.transverse i l hil
  have hoff := fun k => (⟨D.w_notMem_circle' m i k, D.w_notMem_circle' m j k,
    D.w_notMem_circle' m l k⟩ : D.w m ∉ range (D.curve i k) ∧ D.w m ∉ range (D.curve j k) ∧
      D.w m ∉ range (D.curve l k))
  -- the discs of each multiplicity at the corners
  have hfin : ∀ {a b : Fin N} (h : a ≠ b) {P : D.PathOn} (_ : Δ.IsRegularPath p a b h P)
      {S : Set (D.Generator a b)}, HasDomainAntichain (D.pair a b h) S →
      IsClassClosed (D.pair a b h) S → ∀ u u' : D.Generator a b, u ∈ S ∨ u' ∈ S → ∀ k,
      Finite (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) P u u' k) ∧
        (Nonempty (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) P u u' k) →
          u ∈ S ∧ u' ∈ S) :=
    fun {a b} h P hP S hS hS' u u' hu k => by
      have hmem : Nonempty (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) P u u' k) →
          u ∈ S ∧ u' ∈ S := fun ⟨t⟩ => by
        have := hS' u u' ⟨t.1.1.1⟩
        tauto
      refine ⟨?_, hmem⟩
      rcases isEmpty_or_nonempty (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) P u u' k)
        with h' | h'
      · infer_instance
      · obtain ⟨r, w, hw⟩ := (Δ.pairData a b h).exists_range_eq_marked
        exact (Δ.pairData a b h).finite_levelDisc hp hp' hP.path hP.isMinusRegular hk m hw hS
          (hmem h').1 (hmem h').2 k
  have fab := fun x' => hfin hij hJij hab hab' x x' (Or.inl hx)
  have fbc := fun y' => hfin hjl hJjl hbc hbc' y y' (Or.inl hy)
  have fac := fun v' => hfin hil hJil hac hac' v' v (Or.inr hv)
  have hpath := fun {x y v} (hx : x ∈ Gab) (hy : y ∈ Gbc) (hv : v ∈ Gac) {k : ℤ} (hk : k ≤ b) =>
    hH.finite_pathLevelTriangle hij hjl hil hp hp' hJij hJjl hJil hK hK' hreg hreg' m
      (hanti x hx y hy v hv) hk
  obtain ⟨E⟩ := exists_equiv_pathConfigurations (H := H) hoff
    (Δ.disc_nonneg_basepoint m hij hJij.path) (Δ.disc_nonneg_basepoint m hjl hJjl.path)
    (Δ.disc_nonneg_basepoint m hil hJil.path)
    (fun x y v t k hk => (Δ.multiplicity_nonneg_of_triangle (hH.isTriangleFamily _) t.2.2
      (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) hk).1) x y v n
  have i₁ : ∀ (x' : Gen (D.curve i) (D.curve j)) (k : ↥(Finset.Icc (0 : ℤ) n)),
      Finite (DiscLevels.LevelDisc (D.curve i) (D.curve j) (D.w m) (J i j) x x' k.1 ×
        PathLevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) H x' y v (n - k.1)) :=
    fun x' k => by
      have := (fab x' k.1).1
      rcases isEmpty_or_nonempty (DiscLevels.LevelDisc (D.curve i) (D.curve j) (D.w m) (J i j)
        x x' k.1) with h' | h'
      · infer_instance
      · have := hpath ((fab x' k.1).2 h').2 hy hv (k := n - k.1)
          (by have := (Finset.mem_Icc.1 k.2).1; omega)
        infer_instance
  have i₂ : ∀ (y' : Gen (D.curve j) (D.curve l)) (k : ↥(Finset.Icc (0 : ℤ) n)),
      Finite (DiscLevels.LevelDisc (D.curve j) (D.curve l) (D.w m) (J j l) y y' k.1 ×
        PathLevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) H x y' v (n - k.1)) :=
    fun y' k => by
      have := (fbc y' k.1).1
      rcases isEmpty_or_nonempty (DiscLevels.LevelDisc (D.curve j) (D.curve l) (D.w m) (J j l)
        y y' k.1) with h' | h'
      · infer_instance
      · have := hpath hx ((fbc y' k.1).2 h').2 hv (k := n - k.1)
          (by have := (Finset.mem_Icc.1 k.2).1; omega)
        infer_instance
  have i₃ : ∀ (v' : Gen (D.curve i) (D.curve l)) (k : ↥(Finset.Icc (0 : ℤ) n)),
      Finite (PathLevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) H x y v' k.1 ×
        DiscLevels.LevelDisc (D.curve i) (D.curve l) (D.w m) (J i l) v' v (n - k.1)) :=
    fun v' k => by
      have := (fac v' (n - k.1)).1
      rcases isEmpty_or_nonempty (DiscLevels.LevelDisc (D.curve i) (D.curve l) (D.w m) (J i l)
        v' v (n - k.1)) with h' | h'
      · infer_instance
      · have := hpath hx hy ((fac v' (n - k.1)).2 h').1 (k := k.1)
          (by have := (Finset.mem_Icc.1 k.2).2; omega)
        infer_instance
  have := Finite.of_equiv _ E
  have fK := hreg.finite_levelTriangle Δ hij hjl hil hp hp' hJij hJjl hJil m hK
    (hanti x hx y hy v hv) hn
  have fK' := hreg'.finite_levelTriangle Δ hij hjl hil hp hp' hJij hJjl hJil m hK'
    (hanti x hx y hy v hv) hn
  -- in each class the configurations and the triangles of the two families are evenly many
  let g : {t : PathConfigurations (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        (J i j) (J j l) (J i l) H x y v // IsTriangleMultiplicity (D.w m)
          (pathGlue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
            (J i j) (J j l) (J i l) H x y v t) n} ⊕
      (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v n ⊕
        MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K' x y v n) →
      D.TriClass x y v := Sum.elim (fun t => pathGlue (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) (J i j) (J j l) (J i l) H x y v t.1)
      (Sum.elim (fun t => t.1.1.1) fun t => t.1.1.1)
  have total := BrokenCount.natCard_eq_zero_of_fibers g fun ψ => by
    by_cases hψ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleMultiplicity (D.w m) ψ n
    · have : Finite {t // pathGlue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          (J i j) (J j l) (J i l) H x y v t = ψ} := Finite.of_injective
        (fun t => (⟨t.1, t.2.symm ▸ hψ.2⟩ : {t : PathConfigurations (range ∘ D.curve i)
          (range ∘ D.curve j) (range ∘ D.curve l) (J i j) (J j l) (J i l) H x y v //
            IsTriangleMultiplicity (D.w m) (pathGlue (range ∘ D.curve i) (range ∘ D.curve j)
              (range ∘ D.curve l) (J i j) (J j l) (J i l) H x y v t) n}))
        fun t t' e => Subtype.ext (congrArg Subtype.val e :)
      have hL : ∀ L : D.FamilyOn, Finite (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
          (D.curve l) (D.w m) L x y v n) → Finite (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ) :=
        fun L _ => Finite.of_injective
          (fun u => (⟨⟨⟨ψ, hψ.1⟩, u⟩, hψ.2⟩ : MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
            (D.curve l) (D.w m) L x y v n)) fun u u' e => by
              simpa using congrArg Subtype.val e
      have := hL K fK
      have := hL K' fK'
      rw [← natCast_card_pathGlue_add_eq_zero hij hjl hil hp hp' hJij hJjl hJil hH m hK hK' hreg
        hreg' hψ.1 (multiplicityLE_of_isTriangleMultiplicity m hψ.2 hn), ← Nat.cast_add,
        ← Nat.cast_add, ← Nat.card_sum, ← Nat.card_sum]
      refine congrArg Nat.cast (Nat.card_eq_of_bijective (fun
        | .inl t => ⟨.inl ⟨t.1, t.2.symm ▸ hψ.2⟩, t.2⟩
        | .inr (.inl u) => ⟨.inr (.inl ⟨⟨⟨ψ, hψ.1⟩, u⟩, hψ.2⟩), rfl⟩
        | .inr (.inr u) => ⟨.inr (.inr ⟨⟨⟨ψ, hψ.1⟩, u⟩, hψ.2⟩), rfl⟩) ⟨?_, ?_⟩).symm
      · rintro (⟨t, ht⟩ | u | u) (⟨t', ht'⟩ | u' | u') e <;>
          have e' := congrArg Subtype.val e <;> cases e' <;> rfl
      · rintro ⟨⟨t, h⟩ | ⟨⟨⟨ψ', h'⟩, u⟩, h⟩ | ⟨⟨⟨ψ', h'⟩, u⟩, h⟩, ht⟩
        · exact ⟨.inl ⟨t, ht⟩, rfl⟩
        · obtain rfl : ψ' = ψ := ht
          exact ⟨.inr (.inl u), rfl⟩
        · obtain rfl : ψ' = ψ := ht
          exact ⟨.inr (.inr u), rfl⟩
    · have : IsEmpty {t // g t = ψ} := by
        refine ⟨?_⟩
        rintro ⟨⟨t, h⟩ | ⟨⟨⟨ψ', h'⟩, u⟩, h⟩ | ⟨⟨⟨ψ', h'⟩, u⟩, h⟩, rfl⟩
        · refine hψ ⟨?_, h⟩
          rcases t with ((t | t) | t)
          · exact Polygon.isTriangleIndex_spliceFirst hi hj hl cij cjl cil t.2.1.1.2 t.2.2.1.2
          · exact Polygon.isTriangleIndex_spliceSecond hi hj hl cij cjl cil t.2.1.1.2 t.2.2.1.2
          · exact Polygon.isTriangleIndex_spliceThird hi hj hl cij cjl cil t.2.1.1.2 t.2.2.1.2
        · exact hψ ⟨h', h⟩
        · exact hψ ⟨h', h⟩
      simp
  rw [← total, Nat.card_sum, Nat.card_sum, ← Nat.card_congr E]
  simp only [FlavourLevels.convolve, finsum_eq_sum_of_fintype, Nat.card_sum, Nat.cast_add,
    Nat.card_sigma, Nat.cast_sum, Nat.card_prod, Nat.cast_mul, h, c,
    MinusTriangle.triangleLevelCount_eq_natCard hi hj hl cij cjl cil hoff]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) rfl <;>
    refine Finset.sum_congr rfl fun w _ => ?_ <;>
    rw [← Finset.sum_coe_sort (Finset.Icc 0 n)] <;>
    refine Finset.sum_congr rfl fun k _ => ?_
  · rw [DiscLevels.levelCount_eq_natCard hi hj cij ((D.pair i j hij).w_notMem m)
      (Finset.mem_Icc.1 k.2).1 (fab _ _).1]
  · rw [DiscLevels.levelCount_eq_natCard hj hl cjl ((D.pair j l hjl).w_notMem m)
      (Finset.mem_Icc.1 k.2).1 (fbc _ _).1]
  · rw [DiscLevels.levelCount_eq_natCard hi hl cil ((D.pair i l hil).w_notMem m)
      (by have := (Finset.mem_Icc.1 k.2).2; omega) (fac _ _).1]

end FurtherProofs.FloerNaturality
