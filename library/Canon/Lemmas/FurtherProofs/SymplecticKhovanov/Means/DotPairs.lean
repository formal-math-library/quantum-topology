/-
The ends of the discs with a dot and further conditions over one class.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.DotEnds

/-!
# Ends of discs with two groups of conditions

A set of discs is cut out by conditions `D` at a fixed time, the dot, and by conditions `G` that do
not change under translation.  Its ends over one class are the pairs of such a disc and a rigid one,
and the pairs of a disc with the conditions `D` and one with the conditions `G`, which has the time
as a further condition: each in either order.

## Main definitions

* `SeidelSmith.CutPairs`: the pairs of two consecutive discs that conditions isolate.
* `SeidelSmith.dotPairSign`: the signs of the ends at which the dot leaves.

## Main results

* `SeidelSmith.exists_isEndSystem_of_dotPairs`: the ends.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt IsEndSystem IsDirectedAt)

noncomputable section

namespace SeidelSmith

variable {d k l : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

section Pairs

variable {x y z : ↥(Tα ∩ Tβ)}

/-- The pairs of two consecutive discs over the class `χ`, isolated by the conditions `G` and
`G'`. -/
abbrev CutPairs (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(closedBall (0 : ℂ) 1, X))
    (G' : C(closedBall (0 : ℂ) 1, X) → Fin l → ℝ) (S' : Set C(closedBall (0 : ℂ) 1, X))
    (χ : WhitneyClass Tα Tβ (x : X) z) : Type _ :=
  {t : Σ y, SignedDiscs o J G S x y × SignedDiscs o J G' S' y z //
    juxtapose t.2.1.1.1 t.2.2.1.1 = χ}

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (J)

/-- The disc `u` lies in `S` and has the index `k`, and the disc `v` that follows it lies in `S'`
and has the index `l`. -/
structure IsCutPair (k l : ℕ) (S S' : Set C(closedBall (0 : ℂ) 1, X))
    (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : WhitneyClass Tα Tβ (y : X) z)
    (u v : C(closedBall (0 : ℂ) 1, X)) : Prop where
  mem_left : u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ
  regular_left : IsRegularOfIndex p Tα Tβ J (x : X) y u k
  mem_right : v ∈ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ
  regular_right : IsRegularOfIndex p Tα Tβ J (y : X) z v l

end Pairs

/-- Near the disc `u` and the disc `v` that follows it the conditions `D` are a mean of the first
disc and `G` one of the second. -/
def HasPairGerms {E : Type*} [MetricSpace E] (e : X → E) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y z : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : WhitneyClass Tα Tβ (y : X) z)
    (D : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(closedBall (0 : ℂ) 1, X))
    (G : C(closedBall (0 : ℂ) 1, X) → Fin l → ℝ) (S' : Set C(closedBall (0 : ℂ) 1, X))
    (u v : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  (∃ f : MeanCondition d X k,
    f.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) D u ∧ f.IsGermBefore e
      (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z (juxtapose φ ψ)) D S u v) ∧
  ∃ h : MeanCondition d X l,
    h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ) G v ∧ h.IsGermAfter e
      (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z (juxtapose φ ψ)) G S' u v

variable {o : CoherentOrientation 𝒥 Tα Tβ} {D : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin l → ℝ} {T : C(closedBall (0 : ℂ) 1, X) → ℝ}
  {S S' S₀ : Set C(closedBall (0 : ℂ) 1, X)}

/-- The signs of the ends at which the disc with the conditions `D` stays and the one with the
conditions `G'` moves off, and given signs `σ` of other ends. -/
def dotPairSign {m : ℕ} {G' : C(closedBall (0 : ℂ) 1, X) → Fin m → ℝ} {x z : ↥(Tα ∩ Tβ)}
    {χ : WhitneyClass Tα Tβ (x : X) z} {ι : Type*} (σ : ι → ℤ) :
    CutPairs o J D S₀ G' S' χ ⊕ CutPairs o J G' S' D S₀ χ ⊕ ι → ℤ :=
  Sum.elim (fun t => -(cutSign o J t.1.2.1.1.1 D t.1.2.1.1.2 *
      cutSign o J t.1.2.2.1.1 G' t.1.2.2.1.2))
    (Sum.elim (fun t => (-1) ^ (k * m) * (cutSign o J t.1.2.1.1.1 G' t.1.2.1.1.2 *
      cutSign o J t.1.2.2.1.1 D t.1.2.2.1.2)) σ)

/-- The signs of the ends are `1` or `-1`. -/
theorem dotPairSign_eq_one_or {m : ℕ} {G' : C(closedBall (0 : ℂ) 1, X) → Fin m → ℝ}
    {x z : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (x : X) z} {ι : Type*} {σ : ι → ℤ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (i : CutPairs o J D S₀ G' S' χ ⊕ CutPairs o J G' S' D S₀ χ ⊕ ι) :
    dotPairSign σ i = 1 ∨ dotPairSign σ i = -1 := by
  simp only [← Int.isUnit_iff] at hσ ⊢
  rcases i with t | t | i
  · exact ((Int.isUnit_iff.2 (hasCutSign_cutSign t.1.2.1.2.2).1).mul
      (Int.isUnit_iff.2 (hasCutSign_cutSign t.1.2.2.2.2).1)).neg
  · exact (isUnit_one.neg.pow _).mul ((Int.isUnit_iff.2 (hasCutSign_cutSign t.1.2.1.2.2).1).mul
      (Int.isUnit_iff.2 (hasCutSign_cutSign t.1.2.2.2.2).1))
  · exact hσ i

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E : Type*} [MetricSpace E] {e : X → E}

/-- **The ends of the discs with a dot and further conditions over one class** are the pairs of such
a disc and a rigid one, the pairs of a dotted disc and one with the further conditions and the time,
each in either order, and given discs of the boundary. -/
theorem exists_isEndSystem_of_dotPairs [T2Space X] [SecondCountableTopology X] [Finite ↥(Tα ∩ Tβ)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (he : Topology.IsEmbedding e) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    (hP : ∀ x y φ, P x y φ → x ≠ y) (hne : ∀ w ∈ S₀ ∪ S', ∃ z z', w z ≠ w z')
    (hdisj : Disjoint S₀ S')
    (htr : ∀ w t, G (translate t w) = G w ∧ (translate t w ∈ S' ↔ w ∈ S'))
    (hTt : ∀ w ∈ S', ∀ t, T (translate t w) = T w + t)
    (hO : ∀ x y, Finite (SignedOrbits o J P x y))
    (hS : ∀ x y, Finite (SignedDiscs o J (fun w => Fin.append (D w) (G w)) (S ∩ S') x y))
    (hS₀ : ∀ x y, Finite (SignedDiscs o J D S₀ x y))
    (hS₁ : ∀ x y, Finite (SignedDiscs o J (fun w => Fin.append (G w) fun _ : Fin 1 => T w)
      {w ∈ S' | T w = 0} x y))
    (hregD : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y),
      ∀ w ∈ S₀ ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
        IsRegularOfIndex p Tα Tβ J (x : X) y w k → ∃ h : MeanCondition d X k,
          h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) D w ∧
            h.IsRegularAt p Tα Tβ J (x : X) y w)
    (hregT : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y),
      ∀ w ∈ {w ∈ S' | T w = 0} ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
        IsRegularOfIndex p Tα Tβ J (x : X) y w (l + 1) → ∃ h : MeanCondition d X (l + 1),
          h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
            (fun w => Fin.append (G w) fun _ : Fin 1 => T w) w ∧
            h.IsRegularAt p Tα Tβ J (x : X) y w)
    {x z : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (x : X) z}
    (hG : IsCutOut J χ (fun w => Fin.append (D w) (G w))
      (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
    (hreg : ∀ w ∈ S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      IsRegularOfIndex p Tα Tβ J (x : X) z w (k + l + 1) ∧ ∃ h : MeanCondition d X (k + l),
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)
          (fun w => Fin.append (D w) (G w)) w ∧ h.IsRegularAt p Tα Tβ J (x : X) z w)
    -- a rigid disc that moves off
    (hlate : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsLatePair (k + l) J p P (S ∩ S') φ ψ u v → ∃ h : MeanCondition d X (k + l),
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
          (fun w => Fin.append (D w) (G w)) u ∧ h.IsRegularAt p Tα Tβ J (x : X) y u ∧
          h.IsGermBefore e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)
            (fun w => Fin.append (D w) (G w)) (S ∩ S') u v)
    (hearly : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsEarlyPair (k + l) J p P (S ∩ S') φ ψ u v → ∃ h : MeanCondition d X (k + l),
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ)
          (fun w => Fin.append (D w) (G w)) v ∧ h.IsRegularAt p Tα Tβ J (y : X) z v ∧
          h.IsGermAfter e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)
            (fun w => Fin.append (D w) (G w)) (S ∩ S') u v)
    -- a disc with a dot of its own
    (hdot : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsCutPair J p k (l + 1) S₀ {w ∈ S' | T w = 0} φ ψ u v → HasPairGerms e J φ ψ D S G S' u v)
    (hdot' : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsCutPair J p (l + 1) k {w ∈ S' | T w = 0} S₀ φ ψ u v → HasPairGerms e J φ ψ G S' D S u v)
    -- the discs of the boundary
    {ι : Type*} [Finite ι] {b : ι → C(closedBall (0 : ℂ) 1, X)}
    {L : ι → ↥(S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) → ℝ} {σ : ι → ℤ}
    (hb : ∀ i, IsWhitneyDisk Tα Tβ (x : X) z (b i)) (hbi : Function.Injective b)
    (hbL : ∀ i, IsSignedEnd (positiveCoordinates o J χ (fun w => Fin.append (D w) (G w))
        (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
      (nearDiscs e (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) (b i)) (L i) (σ i))
    -- compactness
    (hseq : ∀ w : ℕ → ↥(S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      ∃ j : ℕ → ℕ, StrictMono j ∧ ((∃ w', Tendsto (w ∘ j) atTop (𝓝 w')) ∨
        (∃ i, Tendsto (fun n => (w (j n)).1) atTop (𝓝 (b i))) ∨
        ∃ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : _) (u : _) (v : _),
          juxtapose φ ψ = χ ∧
          (((IsLatePair (k + l) J p P (S ∩ S') φ ψ u v ∨
              IsCutPair J p k (l + 1) S₀ {w ∈ S' | T w = 0} φ ψ u v) ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 r
              (stripCurve e (w (j n)).1)) ∨
          (IsEarlyPair (k + l) J p P (S ∩ S') φ ψ u v ∨
              IsCutPair J p (l + 1) k {w ∈ S' | T w = 0} S₀ φ ψ u v) ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, IsSplicedAt (stripCurve e u) (stripCurve e v) ε r 0
              (stripCurve e (w (j n)).1)))) :
    ∃ c : LatePairs o J P (fun w => Fin.append (D w) (G w)) (S ∩ S') χ ⊕
        EarlyPairs o J P (fun w => Fin.append (D w) (G w)) (S ∩ S') χ ⊕
        CutPairs o J D S₀ (fun w => Fin.append (G w) fun _ : Fin 1 => T w) {w ∈ S' | T w = 0} χ ⊕
        CutPairs o J (fun w => Fin.append (G w) fun _ : Fin 1 => T w) {w ∈ S' | T w = 0} D S₀ χ ⊕
        ι → ℝ → ↥(S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      IsEndSystem c ∧
      (∀ i, ∀ t > 0, IsDirectedAt (positiveCoordinates o J χ (fun w => Fin.append (D w) (G w))
        (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)) (c i)
          (pairSign (dotPairSign σ) i) t) ∧
      (∀ i, ∃ v ∈ i.1.2.2.1.2, ∀ ε > 0, ∀ᶠ t in atTop,
        c (.inl i) t ∈ laterDiscs e _ i.1.2.1.1.2 v ε) ∧
      (∀ i, ∃ u ∈ i.1.2.1.1.2, ∀ ε > 0, ∀ᶠ t in atTop,
        c (.inr (.inl i)) t ∈ earlierDiscs e _ u i.1.2.2.1.2 ε) ∧
      (∀ i, ∀ ε > 0, ∀ᶠ t in atTop,
        c (.inr (.inr (.inl i))) t ∈ laterDiscs e _ i.1.2.1.1.2 i.1.2.2.1.2 ε) ∧
      (∀ i, ∀ ε > 0, ∀ᶠ t in atTop,
        c (.inr (.inr (.inr (.inl i)))) t ∈ earlierDiscs e _ i.1.2.1.1.2 i.1.2.2.1.2 ε) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop,
        c (.inr (.inr (.inr (.inr i)))) t ∈ nearDiscs e _ (b i) ε := by
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X) := hJ.complex.1
  have hci : ∀ {m : ℕ} {G : C(closedBall (0 : ℂ) 1, X) → Fin m → ℝ}
      {S : Set C(closedBall (0 : ℂ) 1, X)} {x y : ↥(Tα ∩ Tβ)} (t : SignedDiscs o J G S x y),
      IsRegularOfIndex p Tα Tβ J (x : X) y t.1.2 m := fun {m G S x y} t =>
    hT.isRegularOfIndex hJ hI x.2 y.2 t.2.1.2 hp hp'
      (hasCutSign_cutSign t.2.2).2.choose_spec.2.isCutOutWithIndex
  -- two discs with the time zero are different up to translation
  have htime : ∀ {v v' : C(closedBall (0 : ℂ) 1, X)}, v ∈ {w ∈ S' | T w = 0} →
      v' ∈ {w ∈ S' | T w = 0} → IsTranslate v v' → v = v' := fun {v v'} hv hv' h => by
    obtain ⟨c, rfl⟩ := GLUB.exists_translate_eq h
    have h1 : T (translate c v) = 0 := hv'.2
    rw [hTt v hv.1, show T v = 0 from hv.2, zero_add] at h1
    rw [h1, FarFloer.Signs.translate_zero_eq]
  choose L₁ hL₁ using fun i : CutPairs o J D S₀ (fun w => Fin.append (G w) fun _ : Fin 1 => T w)
      {w ∈ S' | T w = 0} χ => show ∃ L, IsSignedEnd (positiveCoordinates o J χ
        (fun w => Fin.append (D w) (G w))
        (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
      (laterDiscs e (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) i.1.2.1.1.2
        i.1.2.2.1.2) L (dotPairSign σ (.inl i)) by
    obtain ⟨⟨y, a, c⟩, hac⟩ := i
    obtain ⟨⟨f, hf, hfn⟩, h, hh, hhn⟩ := hdot y _ _ _ _ hac ⟨a.2.1, hci a, c.2.1, hci c⟩
    rw [show juxtapose _ _ = χ from hac] at hfn hhn
    exact exists_isSignedEnd_laterDiscs_append hp hp' hα hβ hT hJ hF he h𝒥 hac a.2.1.2
      (hne _ (.inl a.2.1.1)) c.2.1.2 (hne _ (.inr c.2.1.1.1)) hG (fun w hw => (hreg w hw).1) htr
        a.2.2 c.2.2 (hTt _ c.2.1.1.1) hf hh hfn hhn
  choose L₂ hL₂ using fun i : CutPairs o J (fun w => Fin.append (G w) fun _ : Fin 1 => T w)
      {w ∈ S' | T w = 0} D S₀ χ => show ∃ L, IsSignedEnd (positiveCoordinates o J χ
        (fun w => Fin.append (D w) (G w))
        (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
      (earlierDiscs e (S ∩ S' ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) i.1.2.1.1.2
        i.1.2.2.1.2) L (dotPairSign σ (.inr (.inl i))) by
    obtain ⟨⟨y, a, c⟩, hac⟩ := i
    obtain ⟨⟨h, hh, hhn⟩, f, hf, hfn⟩ := hdot' y _ _ _ _ hac ⟨a.2.1, hci a, c.2.1, hci c⟩
    rw [show juxtapose _ _ = χ from hac] at hfn hhn
    exact exists_isSignedEnd_earlierDiscs_append hp hp' hα hβ hT hJ hF he h𝒥 hac a.2.1.2
      (hne _ (.inr a.2.1.1.1)) c.2.1.2 (hne _ (.inl c.2.1.1)) hG (fun w hw => (hreg w hw).1) htr
        c.2.2 a.2.2 (hTt _ a.2.1.1.1) hf hh hfn hhn
  refine exists_isEndSystem_of_pairs_sum hp hp' hα hβ hT hJ hF he h𝒥 hP
    (fun w hw => hne w (.inr hw.2)) hO hS hG hreg hlate hearly
    (fun i => ⟨i.1.2.1.2.1.2.2.1, fun h => disjoint_left.1 hdisj i.1.2.1.2.1.1 h.2⟩)
    (fun i => ⟨i.1.2.2.2.1.2.2.1, hne _ (.inr i.1.2.2.2.1.1.1)⟩) ?_ hL₁
    (fun i => ⟨i.1.2.1.2.1.2.2.1, hne _ (.inr i.1.2.1.2.1.1.1)⟩)
    (fun i => ⟨i.1.2.2.2.1.2.2.1, fun h => disjoint_left.1 hdisj i.1.2.2.2.1.1 h.2⟩) ?_ hL₂ hb hbi
    hbL ?_
  · rintro ⟨⟨y, a, c⟩, hac⟩ ⟨⟨y', a', c'⟩, hac'⟩ hij ⟨hu, hv⟩
    obtain rfl := (eq_and_eq_of_isWhitneyDisk a.2.1.2.2.1 (hu ▸ a'.2.1.2.2.1)).2
    obtain rfl := SignedDiscs.eq_of_eq hu
    obtain rfl := SignedDiscs.eq_of_eq (htime c'.2.1.1 c.2.1.1 hv).symm
    exact hij rfl
  · rintro ⟨⟨y, a, c⟩, hac⟩ ⟨⟨y', a', c'⟩, hac'⟩ hij ⟨hu, hv⟩
    obtain rfl := (eq_and_eq_of_isWhitneyDisk c.2.1.2.2.1 (hv ▸ c'.2.1.2.2.1)).1
    obtain rfl := SignedDiscs.eq_of_eq hv
    obtain rfl := SignedDiscs.eq_of_eq (htime a'.2.1.1 a.2.1.1 hu).symm
    exact hij rfl
  · intro w
    have hcs := fun {m : ℕ} {G : C(closedBall (0 : ℂ) 1, X) → Fin m → ℝ} {x y : ↥(Tα ∩ Tβ)} {φ}
        {w : C(closedBall (0 : ℂ) 1, X)}
        (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hk) {h : MeanCondition d X m} =>
      cutSign_ne_zero (o := o) (G := G) (h := h) hp hp' hα hβ hT hJ hF h𝒥 hw hk
    obtain ⟨j, hj, h | h | ⟨y, φ, ψ, u, v, hχ, ⟨h | h, hs⟩ | ⟨h | h, hs⟩⟩⟩ := hseq w
    · exact ⟨j, hj, .inl h⟩
    · exact ⟨j, hj, .inr (.inl h)⟩
    · exact ⟨j, hj, .inr (.inr (.inr (.inr ⟨y, φ, ψ, u, v, hχ, .inl ⟨h, hs⟩⟩)))⟩
    · obtain ⟨f, hf, hfr⟩ := hregD _ _ _ _ h.mem_left h.regular_left
      obtain ⟨g, hg, hgr⟩ := hregT _ _ _ _ h.mem_right h.regular_right
      exact ⟨j, hj, .inr (.inr (.inl ⟨⟨⟨y,
        ⟨(φ, u), h.mem_left, hcs h.mem_left.2 h.regular_left hf hfr⟩,
        ⟨(ψ, v), h.mem_right, hcs h.mem_right.2 h.regular_right hg hgr⟩⟩, hχ⟩, hs⟩))⟩
    · exact ⟨j, hj, .inr (.inr (.inr (.inr ⟨y, φ, ψ, u, v, hχ, .inr ⟨h, hs⟩⟩)))⟩
    · obtain ⟨f, hf, hfr⟩ := hregD _ _ _ _ h.mem_right h.regular_right
      obtain ⟨g, hg, hgr⟩ := hregT _ _ _ _ h.mem_left h.regular_left
      exact ⟨j, hj, .inr (.inr (.inr (.inl ⟨⟨⟨y,
        ⟨(φ, u), h.mem_left, hcs h.mem_left.2 h.regular_left hg hgr⟩,
        ⟨(ψ, v), h.mem_right, hcs h.mem_right.2 h.regular_right hf hfr⟩⟩, hχ⟩, hs⟩)))⟩

end SeidelSmith
