/-
The continuation map between two paths that are regular in low index on a set of generators.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Counts
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.StripFamilies
import Canon.Lemmas.FloerTheory.Naturality.InducedBijection
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.FloerAnalysis.Flavours.TriangularMaps
import Canon.Lemmas.HeegaardFloer.DiagramPushforward
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.Invariance.SelfMatching

/-!
# Continuation maps of paths that are regular in low index on a set of generators

On a diagram with one basepoint let a set of generators be closed under classes of discs and let it
have a domain antichain, as the generators of a `Spin^c` structure for which the diagram is
admissible.  Let two paths of the data be regular in low index on this set; nothing is asked of the
discs between other generators.  Then every family over the strip between the two paths whose strips
between these generators are cut out transversally has a chain map on them.  It is bijective and
induces a bijection in homology, for each flavour.

## Main definition

* `FurtherTheory.FloerNaturality.stripCount D m K S`: the counts of the strips of a family.

## Main results

* `FurtherTheory.FloerNaturality.exists_bijective_of_isStripFamily`: the map of a given family.
* `FurtherTheory.FloerNaturality.exists_isStripFamily`: such families exist.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram}

/-- The numbers modulo two of the strips of index zero of the family `K` between the generators in
`S`, by their multiplicity at the basepoint `w m`. -/
abbrev stripCount (D : PointedDiagram) (m : Fin D.k)
    (K : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (S : Set D.Generator)
    (x y : S) : ℤ → ZMod 2 :=
  continuationCount (range ∘ D.lower) (range ∘ D.upper) (D.w m) K x.1.1 y.1.1

/-- The count of continuation is the number of the solutions over the classes of index zero. -/
theorem continuationCount_eq_pointCount (m : Fin D.k)
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) (n : ℤ) :
    continuationCount (range ∘ D.lower) (range ∘ D.upper) (D.w m) (fun s t => K t s) x.1 y.1 n =
      DiscLevels.pointCount (familyPoints K) (D.w m) x y n := by
  have hiff : ∀ φ : Cls D.lower D.upper x y,
      ((∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          φ μ ↔ μ = 0) ∧
        ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          (D.w m) φ k ↔ k = n) ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n := fun φ =>
    ⟨fun h => ⟨(h.1 0).2 rfl, (h.2 n).2 rfl⟩, fun h =>
      ⟨fun μ => ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
          D.isCurveFamily_upper D.crosses φ).unique h' h.1, fun e => e ▸ h.1⟩,
        fun k => ⟨fun h' => (existsUnique_mult φ (D.w_notMem m)).unique h' h.2, fun e => e ▸ h.2⟩⟩⟩
  unfold continuationCount DiscLevels.pointCount
  rw [← Nat.card_coe_set_eq]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.symm (Equiv.ofBijective
    (fun t => ⟨t.1.2.1, t.1.1.1, ((hiff _).2 ⟨t.1.1.2, t.2⟩).1, ((hiff _).2 ⟨t.1.1.2, t.2⟩).2,
      t.1.2.2⟩) ⟨?_, ?_⟩)))
  · rintro ⟨⟨⟨φ, hφ⟩, u, hu⟩, hn⟩ ⟨⟨⟨ψ, hψ⟩, v, hv⟩, hn'⟩ h
    obtain rfl : u = v := congrArg Subtype.val h
    obtain rfl : φ = ψ := hu.2.choose_spec.1.symm.trans hv.2.choose_spec.1
    rfl
  · rintro ⟨u, φ, hμ, hn, hu⟩
    exact ⟨⟨⟨⟨φ, ((hiff φ).1 ⟨hμ, hn⟩).1⟩, u, hu⟩, ((hiff φ).1 ⟨hμ, hn⟩).2⟩, rfl⟩

variable {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  (hk : D.k = 1) (m : Fin D.k) (hp : 2 < p) (hp' : p ≠ ⊤) (hS : FlavourLevels.IsClassClosed D S)
  (f : Flavour) (hanti : FlavourLevels.HasDomainAntichain D S)
  (hstrong : (-1 : ℤ) ∈ f.levels → FlavourLevels.HasStrongDomainAntichain D S)

include hk hp hp' hS hanti hstrong

/-- **The map of a joining** that is regular in low index on a set of generators: it is a bijective
chain map, and it induces a bijection in homology. -/
theorem IsLowRegularJoining.exists_bijective_inducesOnHomology
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (H : IsLowRegularJoining A p S K J J' T) :
    ∃ g : levelHomology (FlavourLevels.setCount D m J S) f.levels →ₗ[(ZMod 2)[X]]
        levelHomology (FlavourLevels.setCount D m J' S) f.levels,
      FloerAnalysis.InducesOnHomology (levelMap (stripCount D m (fun s t => K t s) S) f.levels) g ∧
        Function.Bijective (levelMap (stripCount D m (fun s t => K t s) S) f.levels) ∧
        Function.Bijective g := by
  have hS' : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S :=
    fun x hx y h => (hS x y h).1 hx
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have := D.finite_generator
  have : Finite S := Subtype.finite
  have hF0 : stripCount D m (fun s t => K t s) S =
      fun a b => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1 :=
    funext fun a => funext fun b => funext fun n => continuationCount_eq_pointCount m K a.1 b.1 n
  rw [hF0]
  set F : S → S → ℤ → ZMod 2 := fun a b => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1
  have hF : ∀ a b n, n < 0 → F a b n = 0 := fun a b n hn => H.pointCount_of_neg m b.1 hn
  have hc : ∀ P a b n, n < 0 → FlavourLevels.setCount D m P S a b n = 0 :=
    fun P => FlavourLevels.setCount_of_neg m P _
  have hcomm := H.convolve_comm hk m hp hp' hS hanti
  have hdiag : ∀ x, F x x 0 = 1 := fun x => H.pointCount_self_zero hk m hanti x.2
  by_cases h : (-1 : ℤ) ∈ f.levels
  · have hs : FlavourLevels.HasFiniteSupport F :=
      H.hasFiniteSupport_pointCount hk m hp hp' hS (hstrong h)
    have hsJ : FlavourLevels.HasFiniteSupport (FlavourLevels.setCount D m J S) :=
      H.bot.hasFiniteSupport_setCount hp hp' H.isPath_bot hk hS' hw (hstrong h) m
    have hsJ' : FlavourLevels.HasFiniteSupport (FlavourLevels.setCount D m J' S) :=
      H.top.hasFiniteSupport_setCount hp hp' H.isPath_top hk hS' hw (hstrong h) m
    obtain ⟨wt, hwt⟩ := H.exists_weight_lt hk m ⊤ (hstrong h).eq_zero
    have hbij : Function.Bijective (levelMap F f.levels) :=
      FlavourLevels.bijective_levelMap_of_isTriangular (e := Equiv.refl _) (E := wt)
        ⟨fun x => (hdiag x).symm ▸ isUnit_one,
          fun x y n hne => hwt x y n (AddSubmonoid.mem_top n) hne⟩ (hs.isSummable _)
    obtain ⟨g, hg, hgb⟩ := FloerTheory.InducesOnHomology.exists_bijective_of_convolve_eq
      f hsJ.neg hsJ'.neg hs.neg (hsJ.isSummable _) (hsJ'.isSummable _) (hs.isSummable _)
      ((hsJ.convolve hs).isSummable _) hcomm hbij
    exact ⟨g, hg, hbij, hgb⟩
  · have hb := bddBelow_levels_of_neg_one_notMem' h
    obtain ⟨wt, hwt⟩ := H.exists_weight_lt hk m ⊥ hanti.eq_zero
    have hbij : Function.Bijective (levelMap F f.levels) :=
      FlavourLevels.bijective_levelMap_of_triangular_zero (e := Equiv.refl _) (E := wt) hF
        (fun x => (hdiag x).symm ▸ isUnit_one)
        (fun x y hne => (hwt x y 0 (zero_mem _) hne).imp_left And.left) hb
    obtain ⟨g, hg, hgb⟩ := FloerTheory.InducesOnHomology.exists_bijective_of_convolve_eq
      f (hc J) (hc J') hF
      (FlavourLevels.isSummable_of_bddBelow (hc J) hb)
      (FlavourLevels.isSummable_of_bddBelow (hc J') hb)
      (FlavourLevels.isSummable_of_bddBelow hF hb)
      (FlavourLevels.isSummable_of_bddBelow (fun x y n hn => by
        simp [FlavourLevels.convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]) hb)
      hcomm hbij
    exact ⟨g, hg, hbij, hgb⟩

variable (hr : IsLowRegular p S J) (hr' : IsLowRegular p S J')

include hr hr'

/-- **The map of a given family.**  Let the strips of a family over the strip between the generators
in `S` be cut out transversally.  Then its map is a bijective chain map, and it induces a bijection
in homology. -/
theorem exists_bijective_of_isStripFamily
    {U : Set (EndomorphismField 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {K : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric U J J' T
      K)
    (htr : ∀ x ∈ S, ∀ y ∈ S,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, IsTransverseStrip K φ u) :
    ∃ g : levelHomology (FlavourLevels.setCount D m J S) f.levels →ₗ[(ZMod 2)[X]]
        levelHomology (FlavourLevels.setCount D m J' S) f.levels,
      FloerAnalysis.InducesOnHomology (levelMap (stripCount D m K S) f.levels) g ∧
        Function.Bijective (levelMap (stripCount D m K S) f.levels) ∧ Function.Bijective g := by
  obtain ⟨N, R, H, hN⟩ := exists_isLowRegularJoining_of_isStripFamily A hp hp' hr hr' h htr
  have hcount : stripCount D m K S = stripCount D m (fun s t => N t s) S := by
    funext x y n
    unfold stripCount continuationCount
    simp only [continuationModuli_congr (K := K) (K' := fun s t => N t s)
      fun s hs t => (hN s hs t).symm]
  rw [hcount]
  exact H.exists_bijective_inducesOnHomology hk m hp hp' hS f hanti hstrong

omit hanti hstrong in
/-- **Families exist.**  Two paths of the data that are regular in low index on `S` are joined by a
family over the strip with transversally cut out moduli spaces, of which those of index zero between
generators in `S` are finite. -/
theorem exists_isStripFamily (hJ : A.IsPath J) (hJ' : A.IsPath J') :
    ∃ K, IsStripFamily (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric univ J
        J' 1 K ∧
      IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) ∧
      ∀ x ∈ S, ∀ (y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
          (continuationModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  obtain ⟨N, H, htr⟩ := exists_isLowRegularJoining A hp hp' hr hr' hJ hJ'
  exact ⟨_, isStripFamily_of_isPathJoining A H.joins H.isPath, htr, fun x hx y φ hφ =>
    H.finite_familyPoints hp hp' hk (fun x hx y h => (hS x y h).1 hx) hx hφ⟩

end FurtherTheory.FloerNaturality

end
