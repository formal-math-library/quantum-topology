/-
The ends of the discs with conditions over one class.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Commutes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.DistinctEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Isolated
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Matrices
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.NearDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RigidSign

/-!
# Pairs of discs as ends

The discs with conditions over one class, of index one more than the number of the conditions, form
curves.  These leave every compact set where a rigid disc moves off to one of the ends of the strip,
and near given discs.  So the ends are the pairs of a disc with the conditions and a rigid disc, in
either order, with the product of the two signs up to a sign that depends on the order alone, and
the given discs.

## Main definitions

* `SeidelSmith.pairSign`: the signs of the ends.
* `SeidelSmith.IsLatePair`, `SeidelSmith.IsEarlyPair`: a disc of a set followed or preceded by a
  rigid disc.

## Main results

* `SeidelSmith.exists_isEndSystem_of_pairs`: the ends of the discs with conditions over a class.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open EmbeddedKahler (IsCutOutWithIndex)
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt IsEndSystem IsDirectedAt)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}

/-- A disc with conditions that have a sign is cut out. -/
theorem HasFieldSign.isCutOutWithIndex {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
    {w : C(closedBall (0 : ℂ) 1, X)} {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin k → ℝ} {ε : ℤ}
    (h : HasFieldSign o J φ w Λ ε) : IsCutOutWithIndex J φ w k := by
  obtain ⟨-, r, Q, -, hr, hmap, hlin, hb, -, -⟩ := h
  exact ⟨r, _, hr.1, fun q hq => (hmap q hq).trans (Transverse.diskExtension_stripPoint w q).symm,
    hlin, rfl, rfl, hb⟩

/-- A number that counts a disc is its sign. -/
theorem hasCutSign_cutSign {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {w : C(closedBall (0 : ℂ) 1, X)}
    (h : cutSign o J φ G w ≠ 0) : (cutSign o J φ G w = 1 ∨ cutSign o J φ G w = -1) ∧
      HasCutSign o J φ G w (cutSign o J φ G w) := by
  unfold cutSign at h ⊢
  split_ifs at h ⊢ with h₁ h₂
  exacts [⟨.inl rfl, h₁⟩, ⟨.inr rfl, h₂⟩, absurd rfl h]

/-- A disc that conditions isolate determines its class. -/
theorem SignedDiscs.eq_of_eq {x y : ↥(Tα ∩ Tβ)} {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
    {S : Set C(closedBall (0 : ℂ) 1, X)} {t t' : SignedDiscs o J G S x y} (h : t.1.2 = t'.1.2) :
    t = t' := by
  obtain ⟨-, hw, h1, -⟩ := t.2.1.2
  obtain ⟨-, hw', h2, -⟩ := t'.2.1.2
  exact Subtype.ext (Prod.ext
    (h1.symm.trans ((congrArg (Quot.mk _) (Subtype.ext h)).trans h2)) h)

/-- The ends of a disc are unique. -/
theorem eq_and_eq_of_isWhitneyDisk {x y x' y' : ↥(Tα ∩ Tβ)} {w : C(closedBall (0 : ℂ) 1, X)}
    (h : IsWhitneyDisk Tα Tβ (x : X) y w) (h' : IsWhitneyDisk Tα Tβ (x' : X) y' w) :
    x = x' ∧ y = y' :=
  ⟨Subtype.ext ((h.1 StripPath.bottomPoint rfl).symm.trans (h'.1 _ rfl)),
    Subtype.ext ((h.2.1 StripPath.topPoint rfl).symm.trans (h'.2.1 _ rfl))⟩

/-- The disc of an orbit with a sign. -/
theorem exists_disc_of_diskSign_ne_zero {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
    {O : Set C(closedBall (0 : ℂ) 1, X)} (h : o.diskSign J φ O ≠ 0) :
    ∃ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ, {w | IsTranslate u w} = O ∧
      IsCutOutWithIndex J φ u 1 := by
  obtain ⟨φ', hO', u, hu, hc⟩ := mem_rigidStrips_of_diskSign_ne_zero h
  have hO := mem_unparametrizedModuli_of_diskSign_ne_zero h
  obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO' hO
  obtain ⟨h1, h2⟩ := GLUB.eq_setOf_isTranslate hO hu
  exact ⟨u, h2, h1.symm, hc⟩

/-- An orbit that is counted has the sign `1` or `-1`. -/
theorem isUnit_diskSign {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
    {O : Set C(closedBall (0 : ℂ) 1, X)} (h : o.diskSign J φ O ≠ 0) :
    IsUnit (o.diskSign J φ O) := by
  unfold CoherentOrientation.diskSign at h ⊢
  split_ifs at h ⊢
  exacts [isUnit_one, isUnit_one.neg, absurd rfl h]

/-- The signs of the ends over the class `χ`: those of the pairs of a disc with the conditions and a
rigid disc that moves off, and given signs `σ` of other ends. -/
def pairSign {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
    {x z : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (x : X) z} {ι : Type*} (σ : ι → ℤ) :
    LatePairs o J P G S χ ⊕ EarlyPairs o J P G S χ ⊕ ι → ℤ :=
  Sum.elim (fun t => -(cutSign o J t.1.2.1.1.1 G t.1.2.1.1.2 *
      o.diskSign J t.1.2.2.1.1 t.1.2.2.1.2))
    (Sum.elim (fun t => (-1) ^ k * (o.diskSign J t.1.2.1.1.1 t.1.2.1.1.2 *
      cutSign o J t.1.2.2.1.1 G t.1.2.2.1.2)) σ)

/-- The signs of the ends are `1` or `-1`. -/
theorem pairSign_eq_one_or {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
    {x z : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (x : X) z} {ι : Type*} {σ : ι → ℤ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (i : LatePairs o J P G S χ ⊕ EarlyPairs o J P G S χ ⊕ ι) :
    pairSign σ i = 1 ∨ pairSign σ i = -1 := by
  simp only [← Int.isUnit_iff] at hσ ⊢
  rcases i with t | t | i
  · exact ((Int.isUnit_iff.2 (hasCutSign_cutSign t.1.2.1.2.2).1).mul
      (isUnit_diskSign t.1.2.2.2.2)).neg
  · exact (isUnit_one.neg.pow k).mul ((isUnit_diskSign t.1.2.1.2.2).mul
      (Int.isUnit_iff.2 (hasCutSign_cutSign t.1.2.2.2.2).1))
  · exact hσ i

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E : Type*} [MetricSpace E] {e : X → E} {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
  {S : Set C(closedBall (0 : ℂ) 1, X)} {u v : C(closedBall (0 : ℂ) 1, X)}

section Pairs

variable (p) (J) (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (k)
  (S : Set C(closedBall (0 : ℂ) 1, X)) {x y z : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
  (ψ : WhitneyClass Tα Tβ (y : X) z) (u v : C(closedBall (0 : ℂ) 1, X))

/-- The disc `u` lies in `S` and has the index `k`, and the disc `v` that follows it is rigid. -/
structure IsLatePair : Prop where
  mem_left : u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ
  regular_left : IsRegularOfIndex p Tα Tβ J (x : X) y u k
  mem_right : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ
  regular_right : IsRegularOfIndex p Tα Tβ J (y : X) z v 1
  prop : P y z ψ

/-- The disc `v` lies in `S` and has the index `k`, and the disc `u` that precedes it is rigid. -/
structure IsEarlyPair : Prop where
  mem_left : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ
  regular_left : IsRegularOfIndex p Tα Tβ J (x : X) y u 1
  prop : P x y φ
  mem_right : v ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ
  regular_right : IsRegularOfIndex p Tα Tβ J (y : X) z v k

end Pairs

variable (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
  (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- A disc with a sign has it for each mean that the conditions are near the disc. -/
theorem HasCutSign.hasFieldSign [T2Space X] {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' u k) {ε : ℤ} (h : HasCutSign o J φ G u ε)
    {g : MeanCondition d X k}
    (hg : g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G u) :
    HasFieldSign o J φ u (g.slope (stripForm u)) ε := by
  obtain ⟨h, hh, hs⟩ := h
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hu.2.1 hu.2.2.2
  exact HasFieldSign.congr hT hJ hS hc hu hξ hs fun v hv =>
    (hh.slope_eq hT hJ hS hc hu hξ hreg hg hv).symm

/-- A disc is counted if the conditions on it are transverse and as many as its index. -/
theorem cutSign_ne_zero [T2Space X] (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) {a a' : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (a : X) a'}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' u k) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G u)
    (hr : h.IsRegularAt p Tα Tβ J (a : X) a' u) : cutSign o J φ G u ≠ 0 := by
  obtain ⟨ε, hε, hc⟩ := exists_hasCutSign (o := o) hp hp' hα hβ hT hJ hF h𝒥 hu hreg hh hr
  rw [hc.cutSign_eq hp hp' hα hβ hT hJ hF hu hreg]
  rcases hε with rfl | rfl <;> decide

section Pair

variable (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) {a a' a'' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {ψ : WhitneyClass Tα Tβ (a' : X) a''}
  {χ : WhitneyClass Tα Tβ (a : X) a''} (hχ : juxtapose φ ψ = χ)
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
  (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a' : X) a'' ψ)
  (hG : IsCutOut J χ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ))
  (hreg : ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
    IsRegularOfIndex p Tα Tβ J (a : X) a'' w (k + 1)) {h : MeanCondition d X k}
include he h𝒥 hχ hu hv hG hreg

/-- **The end where a rigid disc moves off later.** -/
theorem exists_isSignedEnd_of_isGermBefore [T2Space X] (hneu : ∃ z z', u z ≠ u z')
    (hcu : cutSign o J φ G u ≠ 0) (hrv : IsRegularOfIndex p Tα Tβ J (a' : X) a'' v 1)
    (hnev : ∃ z z', v z ≠ v z')
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G u)
    (hn : h.IsGermBefore e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) G S u v) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ G
        (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ))
      (laterDiscs e (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) u v) L
        (-(cutSign o J φ G u * o.diskSign J ψ {w | IsTranslate v w})) := by
  subst hχ
  obtain ⟨h1, h2⟩ := hasCutSign_cutSign hcu
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X) := hJ.complex.1
  have hru := hT.isRegularOfIndex hJ hI a.2 a'.2 hu hp hp' h2.choose_spec.2.isCutOutWithIndex
  have hs := h2.hasFieldSign hp hp' hα hβ hT hJ hF hu hru hh
  obtain ⟨hu', rfl⟩ := (mem_moduliSpace_iff hJ.1 a.2 a'.2).1 hu
  obtain ⟨hv', rfl⟩ := (mem_moduliSpace_iff hJ.1 a'.2 a''.2).1 hv
  obtain ⟨ε, hε, hn⟩ := hn
  refine exists_isSignedEnd_laterDiscs_of_rigid he hp hp' hα hβ hT hJ hF h𝒥 hG hreg hu' hv' rfl hneu
    hnev hru hrv ⟨v, hv, rfl⟩ (IsTranslate.refl v) hh.1 h1 hs ⟨ε, hε, 0, fun b _ w hw hspl => ?_⟩
  rw [← hh.2.self_of_nhdsWithin hu]
  exact (hn b w hw hspl).imp_right fun h => (and_iff_left hw).trans h

/-- **The end where a rigid disc moves off earlier.** -/
theorem exists_isSignedEnd_of_isGermAfter [T2Space X]
    (hru : IsRegularOfIndex p Tα Tβ J (a : X) a' u 1) (hneu : ∃ z z', u z ≠ u z')
    (hnev : ∃ z z', v z ≠ v z') (hcv : cutSign o J ψ G v ≠ 0)
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a' : X) a'' ψ) G v)
    (hn : h.IsGermAfter e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) G S u v) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ G
        (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ))
      (earlierDiscs e (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) u v) L
        ((-1) ^ k * (o.diskSign J φ {w | IsTranslate u w} * cutSign o J ψ G v)) := by
  subst hχ
  obtain ⟨h1, h2⟩ := hasCutSign_cutSign hcv
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X) := hJ.complex.1
  have hrv := hT.isRegularOfIndex hJ hI a'.2 a''.2 hv hp hp' h2.choose_spec.2.isCutOutWithIndex
  have hs := h2.hasFieldSign hp hp' hα hβ hT hJ hF hv hrv hh
  obtain ⟨hu', rfl⟩ := (mem_moduliSpace_iff hJ.1 a.2 a'.2).1 hu
  obtain ⟨hv', rfl⟩ := (mem_moduliSpace_iff hJ.1 a'.2 a''.2).1 hv
  obtain ⟨ε, hε, hn⟩ := hn
  refine exists_isSignedEnd_earlierDiscs_of_rigid he hp hp' hα hβ hT hJ hF h𝒥 hG hreg hu' hv' rfl
    hneu hnev hru hrv ⟨u, hu, rfl⟩ (IsTranslate.refl u) hh.1 h1 hs
    ⟨ε, hε, 0, fun b _ w hw hspl => ?_⟩
  rw [← hh.2.self_of_nhdsWithin hv]
  exact (hn b w hw hspl).imp_right fun h => (and_iff_left hw).trans h

end Pair

/-- **The ends of the discs with conditions over one class** are the pairs of a disc with the
conditions and a rigid disc, in either order, given pairs of other discs, and the discs of the
boundary. -/
theorem exists_isEndSystem_of_pairs_sum [T2Space X] [SecondCountableTopology X] [Finite ↥(Tα ∩ Tβ)]
    (he : Topology.IsEmbedding e) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    (hP : ∀ x y φ, P x y φ → x ≠ y) (hne : ∀ w ∈ S, ∃ z z', w z ≠ w z')
    (hO : ∀ x y, Finite (SignedOrbits o J P x y)) (hS : ∀ x y, Finite (SignedDiscs o J G S x y))
    {x z : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (x : X) z}
    (hG : IsCutOut J χ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
    (hreg : ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      IsRegularOfIndex p Tα Tβ J (x : X) z w (k + 1) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G w ∧
          h.IsRegularAt p Tα Tβ J (x : X) z w)
    -- a rigid disc that moves off later
    (hlate : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsLatePair k J p P S φ ψ u v → ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G u ∧
          h.IsRegularAt p Tα Tβ J (x : X) y u ∧
          h.IsGermBefore e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G S u v)
    -- a rigid disc that moves off earlier
    (hearly : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsEarlyPair k J p P S φ ψ u v → ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ) G v ∧
          h.IsRegularAt p Tα Tβ J (y : X) z v ∧
          h.IsGermAfter e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G S u v)
    -- the other pairs of a disc and a late disc
    {κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂] {y₁ : κ₁ → X} {u₁ v₁ : κ₁ → C(closedBall (0 : ℂ) 1, X)}
    {L₁ : κ₁ → ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) → ℝ} {σ₁ : κ₁ → ℤ}
    (hu₁ : ∀ i, IsWhitneyDisk Tα Tβ (x : X) (y₁ i) (u₁ i) ∧ u₁ i ∉ S)
    (hv₁ : ∀ i, IsWhitneyDisk Tα Tβ (y₁ i) (z : X) (v₁ i) ∧ ∃ p q, v₁ i p ≠ v₁ i q)
    (hd₁ : Pairwise fun i j => ¬(u₁ i = u₁ j ∧ IsTranslate (v₁ j) (v₁ i)))
    (hL₁ : ∀ i, IsSignedEnd (positiveCoordinates o J χ G
        (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
      (laterDiscs e (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) (u₁ i) (v₁ i)) (L₁ i)
        (σ₁ i))
    -- the other pairs of an early disc and a disc
    {y₂ : κ₂ → X} {u₂ v₂ : κ₂ → C(closedBall (0 : ℂ) 1, X)}
    {L₂ : κ₂ → ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) → ℝ} {σ₂ : κ₂ → ℤ}
    (hu₂ : ∀ i, IsWhitneyDisk Tα Tβ (x : X) (y₂ i) (u₂ i) ∧ ∃ p q, u₂ i p ≠ u₂ i q)
    (hv₂ : ∀ i, IsWhitneyDisk Tα Tβ (y₂ i) (z : X) (v₂ i) ∧ v₂ i ∉ S)
    (hd₂ : Pairwise fun i j => ¬(IsTranslate (u₂ j) (u₂ i) ∧ v₂ i = v₂ j))
    (hL₂ : ∀ i, IsSignedEnd (positiveCoordinates o J χ G
        (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
      (earlierDiscs e (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) (u₂ i) (v₂ i)) (L₂ i)
        (σ₂ i))
    -- the discs of the boundary
    {ι : Type*} [Finite ι] {b : ι → C(closedBall (0 : ℂ) 1, X)}
    {L : ι → ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) → ℝ} {σ : ι → ℤ}
    (hb : ∀ i, IsWhitneyDisk Tα Tβ (x : X) z (b i)) (hbi : Function.Injective b)
    (hbL : ∀ i, IsSignedEnd (positiveCoordinates o J χ G
        (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
      (nearDiscs e (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) (b i)) (L i) (σ i))
    -- compactness
    (hseq : ∀ w : ℕ → ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      ∃ j : ℕ → ℕ, StrictMono j ∧ ((∃ w', Tendsto (w ∘ j) atTop (𝓝 w')) ∨
        (∃ i, Tendsto (fun n => (w (j n)).1) atTop (𝓝 (b i))) ∨
        (∃ i, ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, IsSplicedAt (stripCurve e (u₁ i)) (stripCurve e (v₁ i))
          ε 0 r (stripCurve e (w (j n)).1)) ∨
        (∃ i, ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, IsSplicedAt (stripCurve e (u₂ i)) (stripCurve e (v₂ i))
          ε r 0 (stripCurve e (w (j n)).1)) ∨
        ∃ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : _) (u : _) (v : _),
          juxtapose φ ψ = χ ∧
          ((IsLatePair k J p P S φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
              IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 r (stripCurve e (w (j n)).1)) ∨
            IsEarlyPair k J p P S φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
              IsSplicedAt (stripCurve e u) (stripCurve e v) ε r 0 (stripCurve e (w (j n)).1)))) :
    ∃ l : LatePairs o J P G S χ ⊕ EarlyPairs o J P G S χ ⊕ κ₁ ⊕ κ₂ ⊕ ι → ℝ →
        ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      IsEndSystem l ∧
      (∀ i, ∀ t > 0, IsDirectedAt (positiveCoordinates o J χ G
        (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)) (l i)
          (pairSign (Sum.elim σ₁ (Sum.elim σ₂ σ)) i) t) ∧
      (∀ i, ∃ v ∈ i.1.2.2.1.2, ∀ ε > 0, ∀ᶠ t in atTop,
        l (.inl i) t ∈ laterDiscs e _ i.1.2.1.1.2 v ε) ∧
      (∀ i, ∃ u ∈ i.1.2.1.1.2, ∀ ε > 0, ∀ᶠ t in atTop,
        l (.inr (.inl i)) t ∈ earlierDiscs e _ u i.1.2.2.1.2 ε) ∧
      (∀ i, ∀ ε > 0, ∀ᶠ t in atTop,
        l (.inr (.inr (.inl i))) t ∈ laterDiscs e _ (u₁ i) (v₁ i) ε) ∧
      (∀ i, ∀ ε > 0, ∀ᶠ t in atTop,
        l (.inr (.inr (.inr (.inl i)))) t ∈ earlierDiscs e _ (u₂ i) (v₂ i) ε) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop,
        l (.inr (.inr (.inr (.inr i)))) t ∈ nearDiscs e _ (b i) ε := by
  obtain ⟨hC, hM⟩ := hG.isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF h𝒥 hreg
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X) := hJ.complex.1
  -- the rigid discs
  choose r hrM hrO hrc using fun {a b : ↥(Tα ∩ Tβ)} (t : SignedOrbits o J P a b) =>
    exists_disc_of_diskSign_ne_zero t.2.2
  have hri : ∀ {a b : ↥(Tα ∩ Tβ)} (t : SignedOrbits o J P a b),
      IsRegularOfIndex p Tα Tβ J (a : X) b (r t) 1 := fun {a b} t =>
    hT.isRegularOfIndex hJ hI a.2 b.2 (hrM t) hp hp' (hrc t)
  have hne' : ∀ {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b} {w}, P a b φ →
      w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ → ∃ z z', w z ≠ w z' := fun hφ hw =>
    ((mem_moduliSpace_iff hJ.1 (Subtype.prop _) (Subtype.prop _)).1 hw).1.exists_ne fun h =>
      hP _ _ _ hφ (Subtype.ext h)
  -- the discs with the conditions
  have hci : ∀ {a b : ↥(Tα ∩ Tβ)} (t : SignedDiscs o J G S a b),
      IsRegularOfIndex p Tα Tβ J (a : X) b t.1.2 k := fun {a b} t =>
    hT.isRegularOfIndex hJ hI a.2 b.2 t.2.1.2 hp hp'
      (hasCutSign_cutSign t.2.2).2.choose_spec.2.isCutOutWithIndex
  -- a pair is determined by its discs
  have hoa : ∀ {a b : ↥(Tα ∩ Tβ)} {t t' : SignedOrbits o J P a b}, IsTranslate (r t) (r t') →
      t = t' := fun {a b t t'} h => by
    have h1 : t.1.2 = t'.1.2 := (hrO t).symm.trans (h.setOf_eq.symm.trans (hrO t'))
    exact Subtype.ext (Prod.ext (Stab.eq_of_mem_unparametrizedModuli
      (mem_unparametrizedModuli_of_diskSign_ne_zero t.2.2)
        (h1 ▸ mem_unparametrizedModuli_of_diskSign_ne_zero t'.2.2)) h1)
  -- the discs of a broken limit have signs
  have hds : ∀ {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b} {w},
      w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ →
      IsRegularOfIndex p Tα Tβ J (a : X) b w 1 → P a b φ →
        o.diskSign J φ {v | IsTranslate w v} ≠ 0 := fun hw h1 hφ => by
    rcases (hasFreeSign_diskSign (o := o) (h := .none d X) he hp hp' hα hβ hT hJ hF h𝒥 ⟨_, hw, rfl⟩
      (IsTranslate.refl _) hw h1 (hne' hφ hw) fun _ h => h.elim).1 with h | h <;> rw [h] <;> decide
  have hsh : ∀ {a b : ↥(Tα ∩ Tβ)} (t : SignedOrbits o J P a b) (v : C(closedBall (0 : ℂ) 1, X)),
      {w | IsTranslate v w} = t.1.2 → ∃ c : ℝ,
        stripCurve e v = fun s l => stripCurve e (r t) s (l + c) := fun t v hv => by
      obtain ⟨c, hc⟩ := GLUB.exists_translate_eq
        ((Set.ext_iff.1 ((hrO t).trans hv.symm) _).2 (IsTranslate.refl _) : IsTranslate (r t) v)
      refine ⟨c, funext fun s => funext fun l => congrArg e ?_⟩
      rw [← hc, GLUB.translate_stripPointIn]
  choose g₁ hg₁ _ hn₁ using fun i : LatePairs o J P G S χ => hlate i.1.1 i.1.2.1.1.1 i.1.2.2.1.1
    i.1.2.1.1.2 (r i.1.2.2) i.2 ⟨i.1.2.1.2.1, hci _, hrM _, hri _, i.1.2.2.2.1⟩
  choose l₁ hl₁ using fun i : LatePairs o J P G S χ => exists_isSignedEnd_of_isGermBefore he hp hp'
    hα hβ hT hJ hF h𝒥 i.2 i.1.2.1.2.1.2 (hrM i.1.2.2) hG (fun w hw => (hreg w hw).1)
      (hne _ i.1.2.1.2.1.1) i.1.2.1.2.2 (hri _) (hne' i.1.2.2.2.1 (hrM _)) (hg₁ i) (hn₁ i)
  choose g₂ hg₂ _ hn₂ using fun i : EarlyPairs o J P G S χ => hearly i.1.1 i.1.2.1.1.1 i.1.2.2.1.1
    (r i.1.2.1) i.1.2.2.1.2 i.2 ⟨hrM _, hri _, i.1.2.1.2.1, i.1.2.2.2.1, hci _⟩
  choose l₂ hl₂ using fun i : EarlyPairs o J P G S χ => exists_isSignedEnd_of_isGermAfter he hp hp'
    hα hβ hT hJ hF h𝒥 i.2 (hrM i.1.2.1) i.1.2.2.2.1.2 hG (fun w hw => (hreg w hw).1) (hri _)
      (hne' i.1.2.1.2.1 (hrM _)) (hne _ i.1.2.2.2.1.1) i.1.2.2.2.2 (hg₂ i) (hn₂ i)
  simp only [hrO] at hl₁ hl₂
  have key := exists_isEndSystem_of_discs (x := (x : X)) (z := (z : X)) he hM hC
    (y₁ := Sum.elim (fun i : LatePairs o J P G S χ => (i.1.1 : X)) y₁)
    (u₁ := Sum.elim (fun i => i.1.2.1.1.2) u₁) (v₁ := Sum.elim (fun i => r i.1.2.2) v₁)
    (L₁ := Sum.elim l₁ L₁) (σ₁ := Sum.elim (fun i => pairSign (ι := ι) σ (.inl i)) σ₁)
    (Sum.rec (fun i => i.1.2.1.2.1.2.2.1) fun i => (hu₁ i).1)
    (Sum.rec (fun i => (hrM i.1.2.2).2.1) fun i => (hv₁ i).1)
    (Sum.rec (fun i => hne' i.1.2.2.2.1 (hrM _)) fun i => (hv₁ i).2) ?_ (Sum.rec hl₁ hL₁)
    (y₂ := Sum.elim (fun i : EarlyPairs o J P G S χ => (i.1.1 : X)) y₂)
    (u₂ := Sum.elim (fun i => r i.1.2.1) u₂) (v₂ := Sum.elim (fun i => i.1.2.2.1.2) v₂)
    (L₂ := Sum.elim l₂ L₂) (σ₂ := Sum.elim (fun i => pairSign (ι := ι) σ (.inr (.inl i))) σ₂)
    (Sum.rec (fun i => (hrM i.1.2.1).2.1) fun i => (hu₂ i).1)
    (Sum.rec (fun i => i.1.2.2.2.1.2.2.1) fun i => (hv₂ i).1)
    (Sum.rec (fun i => hne' i.1.2.1.2.1 (hrM _)) fun i => (hu₂ i).2) ?_ (Sum.rec hl₂ hL₂)
    hb hbi hbL ?_
  · obtain ⟨l, hl, hd, h1, h2, h3⟩ := key
    let E : LatePairs o J P G S χ ⊕ EarlyPairs o J P G S χ ⊕ κ₁ ⊕ κ₂ ⊕ ι ≃
        (LatePairs o J P G S χ ⊕ κ₁) ⊕ (EarlyPairs o J P G S χ ⊕ κ₂) ⊕ ι :=
      { toFun := Sum.elim (fun i => .inl (.inl i)) (Sum.elim (fun i => .inr (.inl (.inl i)))
          (Sum.elim (fun i => .inl (.inr i)) (Sum.elim (fun i => .inr (.inl (.inr i)))
            fun i => .inr (.inr i))))
        invFun := Sum.elim (Sum.elim .inl fun i => .inr (.inr (.inl i)))
          (Sum.elim (Sum.elim (fun i => .inr (.inl i)) fun i => .inr (.inr (.inr (.inl i))))
            fun i => .inr (.inr (.inr (.inr i))))
        left_inv := by rintro (i | i | i | i | i) <;> rfl
        right_inv := by rintro ((i | i) | (i | i) | i) <;> rfl }
    refine ⟨fun i => l (E i), hl.comp_equiv E, fun i t ht => ?_,
      fun i => ⟨r i.1.2.2, hrO i.1.2.2 ▸ IsTranslate.refl _, h1 (.inl i)⟩,
      fun i => ⟨r i.1.2.1, hrO i.1.2.1 ▸ IsTranslate.refl _, h2 (.inl i)⟩, fun i => h1 (.inr i),
      fun i => h2 (.inr i), h3⟩
    rcases i with i | i | i | i | i <;> exact hd _ t ht
  · rintro (⟨⟨y, a, b⟩, hab⟩ | i) (⟨⟨y', a', b'⟩, hab'⟩ | j) hij ⟨hu, hv⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hu hv
    · obtain rfl := (eq_and_eq_of_isWhitneyDisk a.2.1.2.2.1 (hu ▸ a'.2.1.2.2.1)).2
      obtain rfl := SignedDiscs.eq_of_eq hu
      obtain rfl := hoa hv.symm
      exact hij rfl
    · exact (hu₁ j).2 (hu ▸ a.2.1.1)
    · exact (hu₁ i).2 (hu ▸ a'.2.1.1)
    · exact hd₁ (fun h => hij (congrArg Sum.inr h)) ⟨hu, hv⟩
  · rintro (⟨⟨y, a, b⟩, hab⟩ | i) (⟨⟨y', a', b'⟩, hab'⟩ | j) hij ⟨hu, hv⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hu hv
    · obtain rfl := (eq_and_eq_of_isWhitneyDisk b.2.1.2.2.1 (hv ▸ b'.2.1.2.2.1)).1
      obtain rfl := SignedDiscs.eq_of_eq hv
      obtain rfl := hoa hu.symm
      exact hij rfl
    · exact (hv₂ j).2 (hv ▸ b.2.1.1)
    · exact (hv₂ i).2 (hv ▸ b'.2.1.1)
    · exact hd₂ (fun h => hij (congrArg Sum.inr h)) ⟨hu, hv⟩
  · intro w
    obtain ⟨j, hj, h | h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨y, φ, ψ, u, v, hχ, h⟩⟩ := hseq w
    · exact ⟨j, hj, .inl h⟩
    · exact ⟨j, hj, .inr (.inr (.inr h))⟩
    · exact ⟨j, hj, .inr (.inl ⟨.inr i, h⟩)⟩
    · exact ⟨j, hj, .inr (.inr (.inl ⟨.inr i, h⟩))⟩
    · rcases h with ⟨⟨hu, hku, hv, h1v, hψ⟩, hs⟩ | ⟨⟨hu, h1u, hφ, hv, hkv⟩, hs⟩
      · obtain ⟨g, hg, hgr, -⟩ := hlate y φ ψ u v hχ ⟨hu, hku, hv, h1v, hψ⟩
        let i : LatePairs o J P G S χ := ⟨⟨y, ⟨(φ, u), hu,
          cutSign_ne_zero hp hp' hα hβ hT hJ hF h𝒥 hu.2 hku hg hgr⟩,
          ⟨(ψ, {w | IsTranslate v w}), hψ, hds hv h1v hψ⟩⟩, hχ⟩
        obtain ⟨c, hc⟩ := hsh i.1.2.2 v rfl
        refine ⟨j, hj, .inr (.inl ⟨.inl i, fun ε hε => ?_⟩)⟩
        obtain ⟨ε', hε', hsub⟩ := exists_isSplicedAt_of_shift
          (GLUB.hasLimits_stripCurve he.continuous hu.2.2.1)
          (GLUB.hasLimits_stripCurve he.continuous (hrM i.1.2.2).2.1) 0 c hε
        filter_upwards [hs ε' hε'] with n ⟨b, hn⟩
        have := hsub _ 0 b (by simpa only [add_zero, ← hc] using hn)
        exact ⟨b - c, by rwa [sub_zero] at this⟩
      · obtain ⟨g, hg, hgr, -⟩ := hearly y φ ψ u v hχ ⟨hu, h1u, hφ, hv, hkv⟩
        let i : EarlyPairs o J P G S χ := ⟨⟨y, ⟨(φ, {w | IsTranslate u w}), hφ, hds hu h1u hφ⟩,
          ⟨(ψ, v), hv, cutSign_ne_zero hp hp' hα hβ hT hJ hF h𝒥 hv.2 hkv hg hgr⟩⟩, hχ⟩
        obtain ⟨c, hc⟩ := hsh i.1.2.1 u rfl
        refine ⟨j, hj, .inr (.inr (.inl ⟨.inl i, fun ε hε => ?_⟩))⟩
        obtain ⟨ε', hε', hsub⟩ := exists_isSplicedAt_of_shift
          (GLUB.hasLimits_stripCurve he.continuous (hrM i.1.2.1).2.1)
          (GLUB.hasLimits_stripCurve he.continuous hv.2.2.1) c 0 hε
        filter_upwards [hs ε' hε'] with n ⟨b, hn⟩
        have := hsub _ b 0 (by simpa only [add_zero, ← hc] using hn)
        exact ⟨b - c, by rwa [sub_zero] at this⟩

/-- **The ends of the discs with conditions over one class** are the pairs of a disc with the
conditions and a rigid disc, in either order, and the discs of the boundary. -/
theorem exists_isEndSystem_of_pairs [T2Space X] [SecondCountableTopology X] [Finite ↥(Tα ∩ Tβ)]
    (he : Topology.IsEmbedding e) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    (hP : ∀ x y φ, P x y φ → x ≠ y) (hne : ∀ w ∈ S, ∃ z z', w z ≠ w z')
    (hO : ∀ x y, Finite (SignedOrbits o J P x y)) (hS : ∀ x y, Finite (SignedDiscs o J G S x y))
    {x z : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (x : X) z}
    (hG : IsCutOut J χ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
    (hreg : ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      IsRegularOfIndex p Tα Tβ J (x : X) z w (k + 1) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G w ∧
          h.IsRegularAt p Tα Tβ J (x : X) z w)
    -- a rigid disc that moves off later
    (hlate : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsLatePair k J p P S φ ψ u v → ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G u ∧
          h.IsRegularAt p Tα Tβ J (x : X) y u ∧
          h.IsGermBefore e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G S u v)
    -- a rigid disc that moves off earlier
    (hearly : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) ψ u v, juxtapose φ ψ = χ →
      IsEarlyPair k J p P S φ ψ u v → ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ) G v ∧
          h.IsRegularAt p Tα Tβ J (y : X) z v ∧
          h.IsGermAfter e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G S u v)
    -- the discs of the boundary
    {ι : Type*} [Finite ι] {b : ι → C(closedBall (0 : ℂ) 1, X)}
    {L : ι → ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) → ℝ} {σ : ι → ℤ}
    (hb : ∀ i, IsWhitneyDisk Tα Tβ (x : X) z (b i)) (hbi : Function.Injective b)
    (hbL : ∀ i, IsSignedEnd (positiveCoordinates o J χ G
        (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
      (nearDiscs e (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) (b i)) (L i) (σ i))
    -- compactness
    (hseq : ∀ w : ℕ → ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      ∃ j : ℕ → ℕ, StrictMono j ∧ ((∃ w', Tendsto (w ∘ j) atTop (𝓝 w')) ∨
        (∃ i, Tendsto (fun n => (w (j n)).1) atTop (𝓝 (b i))) ∨
        ∃ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : _) (u : _) (v : _),
          juxtapose φ ψ = χ ∧
          ((IsLatePair k J p P S φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
              IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 r (stripCurve e (w (j n)).1)) ∨
            IsEarlyPair k J p P S φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
              IsSplicedAt (stripCurve e u) (stripCurve e v) ε r 0 (stripCurve e (w (j n)).1)))) :
    ∃ l : LatePairs o J P G S χ ⊕ EarlyPairs o J P G S χ ⊕ ι → ℝ →
        ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      IsEndSystem l ∧
      (∀ i, ∀ t > 0, IsDirectedAt (positiveCoordinates o J χ G
        (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)) (l i) (pairSign σ i) t) ∧
      (∀ i, ∃ v ∈ i.1.2.2.1.2, ∀ ε > 0, ∀ᶠ t in atTop,
        l (.inl i) t ∈ laterDiscs e _ i.1.2.1.1.2 v ε) ∧
      (∀ i, ∃ u ∈ i.1.2.1.1.2, ∀ ε > 0, ∀ᶠ t in atTop,
        l (.inr (.inl i)) t ∈ earlierDiscs e _ u i.1.2.2.1.2 ε) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ t in atTop, l (.inr (.inr i)) t ∈ nearDiscs e _ (b i) ε := by
  obtain ⟨l, hl, hd, h1, h2, -, -, h3⟩ := exists_isEndSystem_of_pairs_sum hp hp' hα hβ hT hJ hF he
    h𝒥 hP hne hO hS hG hreg hlate hearly (κ₁ := Empty) (κ₂ := Empty) (y₁ := nofun) (u₁ := nofun)
    (v₁ := nofun) (L₁ := nofun) (σ₁ := nofun) nofun nofun nofun nofun (y₂ := nofun) (u₂ := nofun)
    (v₂ := nofun) (L₂ := nofun) (σ₂ := nofun) nofun nofun nofun nofun hb hbi hbL fun w => by
      obtain ⟨j, hj, h | h | h⟩ := hseq w
      exacts [⟨j, hj, .inl h⟩, ⟨j, hj, .inr (.inl h)⟩, ⟨j, hj, .inr (.inr (.inr (.inr h)))⟩]
  let E : LatePairs o J P G S χ ⊕ EarlyPairs o J P G S χ ⊕ ι ≃
      LatePairs o J P G S χ ⊕ EarlyPairs o J P G S χ ⊕ Empty ⊕ Empty ⊕ ι :=
    .sumCongr (.refl _) (.sumCongr (.refl _) ((Equiv.emptySum Empty ι).symm.trans
      (Equiv.emptySum Empty (Empty ⊕ ι)).symm))
  refine ⟨fun i => l (E i), hl.comp_equiv E, fun i t ht => ?_, h1, h2, h3⟩
  rcases i with i | i | i <;> exact hd _ t ht

end SeidelSmith
