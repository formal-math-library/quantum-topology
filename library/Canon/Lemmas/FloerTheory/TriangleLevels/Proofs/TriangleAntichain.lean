/-
The triangles of each multiplicity between generators with antichains of domains.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.WeightedLeibniz
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.PositiveCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# Levels from antichains of domains

A diagram that is admissible for one `Spinᶜ` structure only controls the classes between its
generators: two classes of one index and one multiplicity at the basepoints whose domains are
comparable have one domain.  On sets closed under classes of discs this leaves finitely many discs
and triangles of each multiplicity, which is what the Leibniz rule uses (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Lemma 4.12 and
Theorem 8.12).

## Main definitions

* `FloerTheory.TriangleLevels.HasTriangleAntichain`: comparable triangle domains are equal.

## Main results

* `FloerTheory.TriangleLevels.finite_levelTriangle_of_antichain`: finitely many triangles.
* `FloerTheory.TriangleLevels.levelEndsAt_of_antichain`: the levels about three corners.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.FlavourLevels (HasDomainAntichain IsClassClosed)
open scoped Manifold ContDiff ENNReal NNReal

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp

noncomputable section

namespace FloerTheory.TriangleLevels

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- Two triangle classes with the same corners, index and multiplicities at the basepoints whose
domains are comparable off the circles and off `E` have one domain off the circles. -/
def HasTriangleAntichain (E : Set D.Surface) (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) : Prop :=
  ∀ (ψ ψ' : D.TriClass x y v) (μ : ℤ),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' μ →
    (∀ m k, IsTriangleMultiplicity (D.w m) ψ k → IsTriangleMultiplicity (D.w m) ψ' k) →
    (∀ q ∉ ⋃ a, familySet D.curve a, q ∉ E → ∀ k k', IsTriangleMultiplicity q ψ k →
      IsTriangleMultiplicity q ψ' k' → k ≤ k') →
    ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k →
      IsTriangleMultiplicity q ψ' k

/-- An antichain read off a larger set is one read off a smaller. -/
theorem HasTriangleAntichain.mono {E E' : Set D.Surface} {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} (hE : E' ⊆ E)
    (h : HasTriangleAntichain E x y v) : HasTriangleAntichain E' x y v :=
  fun ψ ψ' μ h₁ h₂ h₃ h₄ => h ψ ψ' μ h₁ h₂ h₃ fun q hq hqE => h₄ q hq fun hq' => hqE (hE hq')

variable (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

include hij hjl hil in
/-- Where comparable triangle domains are equal, the non-negative classes of one index and one
multiplicity at each basepoint are bounded at the marked points. -/
theorem exists_multiplicity_bound_of_antichain {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (hanti : HasTriangleAntichain ∅ x y v) (μ : ℤ) (n : Fin D.k → ℤ) :
    ∃ M : ℕ, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      (∀ m, IsTriangleMultiplicity (D.w m) ψ (n m)) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) := by
  classical
  have hoff := Δ.marked_finite_and_off
  have : Finite Δ.marked := hoff.1.to_subtype
  choose f hfc _ hf using fun ψ : D.TriClass x y v =>
    D.exists_triangleDomain_of_class hij hjl hil ψ
  set S := {ψ : D.TriClass x y v |
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
      (∀ m, IsTriangleMultiplicity (D.w m) ψ (n m)) ∧
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k}
  set e : S → Δ.marked → ℕ := fun ψ z => (f ψ.1 z).toNat with he
  have h0 : ∀ (ψ : S) (z : Δ.marked), ((e ψ z : ℕ) : ℤ) = f ψ.1 z := fun ψ z =>
    Int.toNat_of_nonneg (ψ.2.2.2 z z.2 _ ((hf _ _ (hoff.2 z z.2) _).2 rfl))
  have hfin : (range e).Finite := by
    refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
    rintro _ ⟨ψ, rfl⟩ _ ⟨ψ', rfl⟩ hne hle
    refine hne (funext fun z => Int.ofNat_inj.1 ?_)
    have hz := hoff.2 z z.2
    rw [h0, h0]
    refine (hf _ _ hz _).1 (hanti ψ.1 ψ'.1 μ ψ.2.1 ψ'.2.1 (fun m k hk => ?_)
      (fun q hq _ k k' hk hk' => ?_) z hz _ ((hf _ _ hz _).2 rfl))
    · have hm := D.w_notMem_familySet m
      rw [((hf _ _ hm _).1 hk).trans ((hf _ _ hm _).1 (ψ.2.2.1 m)).symm]
      exact ψ'.2.2.1 m
    · obtain ⟨z', hz', hzq⟩ := Δ.meetsEveryRegion q hq
      have hc : ∀ χ, f χ q = f χ z' := fun χ => (isPreconnected_connectedComponentIn).constant
        ((hfc χ).mono (connectedComponentIn_subset _ _))
        (mem_connectedComponentIn hq) hzq
      rw [(hf _ _ hq _).1 hk, (hf _ _ hq _).1 hk', hc, hc, ← h0 ψ ⟨z', hz'⟩, ← h0 ψ' ⟨z', hz'⟩]
      exact Int.ofNat_le.2 (hle ⟨z', hz'⟩)
  have := Fintype.ofFinite Δ.marked
  refine ⟨∑ g ∈ hfin.toFinset, ∑ z, g z, fun ψ hμ hn hnn z hz k hk => ?_⟩
  rw [(hf _ _ (hoff.2 z hz) _).1 hk, ← h0 ⟨ψ, hμ, hn, hnn⟩ ⟨z, hz⟩]
  exact Int.ofNat_le.2 ((Finset.single_le_sum (f := e ⟨ψ, hμ, hn, hnn⟩) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ⟨z, hz⟩)).trans
      (Finset.single_le_sum (f := fun g : Δ.marked → ℕ => ∑ z, g z) (fun _ _ => Nat.zero_le _)
        (hfin.mem_toFinset.2 ⟨_, rfl⟩)))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1) (m : Fin D.k)

include hij hjl hil hp hp' hJij hJjl hJil hK hk

/-- **Finitely many triangles of each multiplicity** between corners with an antichain of triangle
domains. -/
theorem finite_levelTriangle_of_antichain {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (hanti : HasTriangleAntichain ∅ x y v) (n : ℤ) :
    Finite (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v n) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' hJij
    hJjl hJil hindex hK g he le_rfl
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  obtain ⟨M, hM⟩ := exists_multiplicity_bound_of_antichain Δ hij hjl hil hanti 0 fun _ => n
  obtain ⟨C, hC⟩ := Δ.exists_energy_le_triangle g hJij.path hJjl.path hJil.path hfam
  have h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ :=
    fun _ _ _ _ _ hne hμ =>
      Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij
        hJjl hJil hne hμ
  refine Δ.finite_rigidTriangles_of_energy hij hjl hil hJij.path hJjl.path hJil.path hfam g he
    hcharts (hJij.hasPositiveIndex hp hp') (hJjl.hasPositiveIndex hp hp')
    (hJil.hasPositiveIndex hp hp') h0 zero_le_one x y v
    (fun ψ => IsTriangleMultiplicity (D.w m) ψ n) n.toNat (C * M) (fun ψ _ _ hn m' k hk' => ?_)
    (fun ψ hμ hn u hu => ?_) fun ψ hψ => Δ.discreteTopology_triangleModuli (J := ⟨K, hfam⟩) hij
      hjl hil hJij.path hJjl.path hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T) (hindex T hT)
      hreg hψ
  · obtain rfl := Subsingleton.elim m' m
    exact ((existsUnique_isTriangleMultiplicity (D.w_notMem_circle' _ i) (D.w_notMem_circle' _ j)
      (D.w_notMem_circle' _ l) ψ).unique hk' hn).trans_le (Int.self_le_toNat n)
  · rw [ENNReal.coe_mul, ENNReal.coe_natCast]
    exact hC x y v ψ u hu (Δ.triangle_energy_ne_top g hij hjl hil hJij.path hJjl.path hJil.path
      hfam hu) M (hM ψ hμ (fun m' => Subsingleton.elim m m' ▸ hn) fun z hz k hk' =>
        (Δ.multiplicity_nonneg_of_triangle hfam hu (Δ.marked_finite_and_off.2 z hz) hk').1)

variable {Gab : Set (D.Generator i j)} {Gbc : Set (D.Generator j l)} {Gac : Set (D.Generator i l)}
  (hab : HasDomainAntichain (D.pair i j hij) Gab) (hab' : IsClassClosed (D.pair i j hij) Gab)
  (hbc : HasDomainAntichain (D.pair j l hjl) Gbc) (hbc' : IsClassClosed (D.pair j l hjl) Gbc)
  (hac : HasDomainAntichain (D.pair i l hil) Gac) (hac' : IsClassClosed (D.pair i l hil) Gac)
  (hanti : ∀ x ∈ Gab, ∀ y ∈ Gbc, ∀ v ∈ Gac, HasTriangleAntichain ∅ x y v)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  (hx : x ∈ Gab) (hy : y ∈ Gbc) (hv : v ∈ Gac)

include hab hab' hbc hbc' hac hac' hanti hx hy hv

/-- **The levels about three corners** of sets with antichains that are closed under classes. -/
theorem levelEndsAt_of_antichain :
    LevelEndsAt (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l) (J i l) K x y v := by
  obtain ⟨-, T, -, hfam⟩ := id hK
  have hfin : ∀ {a b : Fin N} (h : a ≠ b) {P : D.PathOn} (_ : Δ.IsRegularPath p a b h P)
      {S : Set (D.Generator a b)}, HasDomainAntichain (D.pair a b h) S → ∀ {u u' : D.Generator a b},
      u ∈ S → u' ∈ S → ∀ k,
      Finite (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) P u u' k) :=
    fun {a b} h P hP S hS u u' hu hu' k => by
      obtain ⟨J₀, ⟨hmarked, -, -, -, -, -, -⟩, -⟩ := (Δ.pairData a b h).exists_isNearlySymmetric
      obtain ⟨r, w, hw⟩ := hmarked.fin_embedding
      exact (Δ.pairData a b h).finite_levelDisc hp hp' hP.path hP.isMinusRegular hk m hw hS hu hu' k
  have hnonneg : ∀ {a b : Fin N} (h : a ≠ b) {P : D.PathOn} (_ : Δ.IsRegularPath p a b h P)
      (u u' : D.Generator a b) (t : Disc (D.curve a) (D.curve b) P u u') (n : ℤ),
      IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) t.1.1 n → 0 ≤ n :=
    fun {a b} h P hP u u' t n hn => by
      obtain ⟨⟨φ, hφ⟩, A, s, hs, rfl⟩ := t
      exact GLUA.isClassMultiplicity_nonneg (Δ.pairData a b h).toNearlySymmetricData hP.path hs
        ((D.pair a b h).w_notMem m) hn
  have ht := fun {x y v} (hx : x ∈ Gab) (hy : y ∈ Gbc) (hv : v ∈ Gac) =>
    finite_levelTriangle_of_antichain Δ hij hjl hil hp hp' hJij hJjl hJil hK hk m
      (hanti x hx y hy v hv)
  refine
    { off := fun k => ⟨D.w_notMem_circle' m i k, D.w_notMem_circle' m j k,
        D.w_notMem_circle' m l k⟩
      nonneg_ab := hnonneg hij hJij
      nonneg_bc := hnonneg hjl hJjl
      nonneg_ac := hnonneg hil hJil
      nonneg := fun x y v t n hn => (Δ.multiplicity_nonneg_of_triangle hfam t.2.2
        (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) hn).1
      finite_ab := fun x' k => ?_
      finite_bc := fun y' k => ?_
      finite_ac := fun v' k => ?_
      finite_first := fun x' ⟨t⟩ => ht ((hab' x x' ⟨t.1.1⟩).1 hx) hy hv
      finite_second := fun y' ⟨t⟩ => ht hx ((hbc' y y' ⟨t.1.1⟩).1 hy) hv
      finite_third := fun v' ⟨t⟩ => ht hx hy ((hac' v' v ⟨t.1.1⟩).2 hv) }
  · rcases isEmpty_or_nonempty (Disc (D.curve i) (D.curve j) (J i j) x x') with h | ⟨⟨t⟩⟩
    · exact inferInstance
    · exact hfin hij hJij hab hx ((hab' x x' ⟨t.1.1⟩).1 hx) k
  · rcases isEmpty_or_nonempty (Disc (D.curve j) (D.curve l) (J j l) y y') with h | ⟨⟨t⟩⟩
    · exact inferInstance
    · exact hfin hjl hJjl hbc hy ((hbc' y y' ⟨t.1.1⟩).1 hy) k
  · rcases isEmpty_or_nonempty (Disc (D.curve i) (D.curve l) (J i l) v' v) with h | ⟨⟨t⟩⟩
    · exact inferInstance
    · exact hfin hil hJil hac ((hac' v' v ⟨t.1.1⟩).2 hv) hv k

end FloerTheory.TriangleLevels

end
