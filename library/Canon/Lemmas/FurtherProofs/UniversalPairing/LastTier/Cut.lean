/-
Labels of unions that can be compared when one part is exchanged.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.ClosedLabels
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.OneSided

/-!
# Exchange of one part of a union

Let the points of a flat bundle on a union of two manifolds with boundary `S` be the pairs of points
of its two restrictions with the same state.  Suppose that the label of a point less the label of
its first part does not change when the first part is exchanged for one with the same mark.  Then
the label is the sum of the labels of the two parts and of a function of their marks.

## Main definitions

* `UniversalPairing.Labelling.full`: marks that contain the restriction to `S` and the state.
* `UniversalPairing.ClosedLabelling.Restriction`: the two parts of the points of a union.

## Main results

* `UniversalPairing.ClosedLabelling.Restriction.exists_isCut`: the labels of a union.
-/

open Function Set FiniteGauge BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {G : Type} [Group G] {M T : Type*}

namespace Labelling

/-- The labelling whose marks contain the restriction to `S` and the state. -/
def full {A : SigmaManifold S} (α : Labelling G M T A) :
    Labelling G M ((PathTransport S.carrier G × M) × T) A where
  __ := α
  mark {ρ} f := ((ρ.comap (boundaryInclusion A), α.state f), α.mark f)

end Labelling

variable {A : Bool → SigmaManifold S}

/-- Two manifolds have the same moments for all full marks when they have the same moments for all
marks. -/
theorem markMoment_full_eq {α : ∀ x, Labelling G M T (A x)} {τ : PathTransport S.carrier G} {μ : M}
    {i : ℕ} (h : ∀ t, markMoment α false τ μ t i = markMoment α true τ μ t i)
    (t : (PathTransport S.carrier G × M) × T) :
    markMoment (fun x => (α x).full) false τ μ t i =
      markMoment (fun x => (α x).full) true τ μ t i := by
  by_cases ht : t.1 = (τ, μ)
  · have key x : markMoment (fun x => (α x).full) x τ μ t i = markMoment α x τ μ t.2 i :=
      boundaryMean_congr _ _ fun ρ hρ => finsum_congr fun f => by
        have h : (α x).state f = μ ∧ (α x).full.mark f = t ↔
            (α x).state f = μ ∧ (α x).mark f = t.2 :=
          and_congr_right fun hf => Prod.ext_iff.trans (and_iff_right (by rw [ht, ← hρ, ← hf]; rfl))
        by_cases hf : (α x).state f = μ ∧ (α x).mark f = t.2
        · exact (if_pos (h.2 hf)).trans (if_pos hf).symm
        · exact (if_neg (h.not.2 hf)).trans (if_neg hf).symm
    rw [key, key, h]
  · have key : ∀ x, markMoment (fun x => (α x).full) x τ μ t i = 0 := fun x => by
      refine (boundaryMean_congr _ _ (F' := fun _ => 0) fun ρ hρ =>
        (finsum_congr fun f => if_neg ?_).trans finsum_zero).trans ?_
      · rintro ⟨hf, rfl⟩
        exact ht (by rw [← hρ, ← hf]; rfl)
      · simp [boundaryMean, bundleIntegral]
    rw [key, key]

namespace ClosedLabelling

/-- The points of the bundles on the unions of two manifolds with the same boundary are the pairs of
points of the two restrictions with the same state. -/
structure Restriction (Λ : ClosedLabelling (m + 1) G) (α : ∀ x, Labelling G M T (A x)) where
  /-- The two parts of a point. -/
  parts {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j) {ρ : PathTransport X.carrier G} :
    Λ.Point X ρ → (α x).Point (ρ.comap (unionLeft h)) × (α y).Point (ρ.comap (unionRight h))
  bijOn {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j) (ρ : PathTransport X.carrier G) :
    BijOn (parts h (ρ := ρ)) univ {p | (α x).state p.1 = (α y).state p.2}

namespace Restriction

variable {Λ : ClosedLabelling (m + 1) G} {α : ∀ x, Labelling G M T (A x)} (R : Λ.Restriction α)

/-- The first part of a point, with its bundle. -/
def left {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j) {ρ : PathTransport X.carrier G}
    (f : Λ.Point X ρ) : Σ σ, (α x).Point σ :=
  ⟨_, (R.parts h f).1⟩

/-- The second part of a point, with its bundle. -/
def right {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j) {ρ : PathTransport X.carrier G}
    (f : Λ.Point X ρ) : Σ σ, (α y).Point σ :=
  ⟨_, (R.parts h f).2⟩

/-- Points with the same state over bundles that agree on `S` are the parts of one point. -/
theorem exists_parts {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
    (f : Σ σ, (α x).Point σ) (g : Σ σ, (α y).Point σ)
    (hS : f.1.comap (boundaryInclusion (A x)) = g.1.comap (boundaryInclusion (A y)))
    (hs : (α x).state f.2 = (α y).state g.2) :
    ∃ (ρ : PathTransport X.carrier G) (p : Λ.Point X ρ), R.left h p = f ∧ R.right h p = g := by
  obtain ⟨σ, f⟩ := f
  obtain ⟨σ', g⟩ := g
  obtain ⟨ρ, rfl, rfl⟩ := exists_comap_union h hS
  obtain ⟨p, -, hp⟩ := (R.bijOn h ρ).surjOn (a := (f, g)) hs
  exact ⟨ρ, p, by rw [left, hp], by rw [right, hp]⟩

/-- The bundles of the two parts of a point agree on `S`. -/
theorem comap_left_eq {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
    {ρ : PathTransport X.carrier G} (p : Λ.Point X ρ) :
    (R.left h p).1.comap (boundaryInclusion (A x)) =
      (R.right h p).1.comap (boundaryInclusion (A y)) := by
  have hc : (unionLeft h).comp (boundaryInclusion (A x)) =
      (unionRight h).comp (boundaryInclusion (A y)) :=
    ContinuousMap.ext fun s => (h.2.2.2.2.2.2.2.1 _ _).2 ⟨s, rfl, rfl⟩
  exact (ρ.comap_comp _ _).symm.trans ((congrArg ρ.comap hc).trans (ρ.comap_comp _ _))

/-- The two parts of a point have the same state. -/
theorem state_left_eq {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
    {ρ : PathTransport X.carrier G} (p : Λ.Point X ρ) :
    (α x).state (R.left h p).2 = (α y).state (R.right h p).2 :=
  (R.bijOn h ρ).mapsTo (mem_univ p)

/-- **Labels of unions from the exchange of one part.**  The label does not depend on the order of
the parts, and the label of a point less that of its first part depends on the first part through
the marks alone. -/
theorem exists_isCut
    (hflip : ∀ {x y a b X i j a' b' X' i' j'} (h : (A x).IsUnionAlong (A y) a b X i j)
      (h' : (A y).IsUnionAlong (A x) a' b' X' i' j') {ρ : PathTransport X.carrier G}
      {ρ' : PathTransport X'.carrier G} (p : Λ.Point X ρ) (p' : Λ.Point X' ρ'),
      R.left h p = R.right h' p' → R.right h p = R.left h' p' → Λ.label p = Λ.label p')
    (hone : ∀ {x x' y a b X i j a' b' X' i' j'} (h : (A x).IsUnionAlong (A y) a b X i j)
      (h' : (A x').IsUnionAlong (A y) a' b' X' i' j') {ρ : PathTransport X.carrier G}
      {ρ' : PathTransport X'.carrier G} (p : Λ.Point X ρ) (p' : Λ.Point X' ρ'),
      R.right h p = R.right h' p' → (α x).mark (R.left h p).2 = (α x').mark (R.left h' p').2 →
        Λ.label p - (α x).label (R.left h p).2 = Λ.label p' - (α x').label (R.left h' p').2) :
    ∃ κ, Λ.IsCut (fun x => (α x).full) κ := by
  classical
  let P := Σ x, Σ σ, (α x).Point σ
  let s : P → PathTransport S.carrier G × M := fun p =>
    (p.2.1.comap (boundaryInclusion (A p.1)), (α p.1).state p.2.2)
  -- the label of the union of two points
  let Q : P → P → ℝ → Prop := fun f g d => ∃ a b X i j,
    ∃ (h : (A f.1).IsUnionAlong (A g.1) a b X i j) (ρ : PathTransport X.carrier G)
      (p : Λ.Point X ρ), R.left h p = f.2 ∧ R.right h p = g.2 ∧ Λ.label p = d
  have hex : ∀ f g, s f = s g → ∃ d, Q f g d := fun f g hs => by
    obtain ⟨X, a, b, i, j, h⟩ := SigmaManifold.exists_isUnion (A f.1) (A g.1)
    obtain ⟨ρ, p, h1, h2⟩ := R.exists_parts h f.2 g.2 (Prod.ext_iff.1 hs).1 (Prod.ext_iff.1 hs).2
    exact ⟨_, a, b, X, i, j, h, ρ, p, h1, h2, rfl⟩
  have hQ : ∀ {f f' g d d'}, Q f g d → Q f' g d' → (α f.1).mark f.2.2 = (α f'.1).mark f'.2.2 →
      d - (α f.1).label f.2.2 = d' - (α f'.1).label f'.2.2 := by
    rintro ⟨x, f⟩ ⟨x', f'⟩ ⟨y, g⟩ d d' ⟨a, b, X, i, j, h, ρ, p, h1, h2, rfl⟩
      ⟨a', b', X', i', j', h', ρ', p', h1', h2', rfl⟩ hm
    have := hone h h' p p' (h2.trans h2'.symm) (by rw [h1, h1']; exact hm)
    rwa [h1, h1'] at this
  let L : P → P → ℝ := fun f g => if H : ∃ d, Q f g d then H.choose else 0
  have hL : ∀ {f g d}, Q f g d → L f g = d := fun {f g d} h => by
    have h' : Q f g (L f g) := by
      rw [show L f g = _ from dif_pos ⟨d, h⟩]
      exact Exists.choose_spec ⟨d, h⟩
    exact sub_left_injective (hQ h' h rfl)
  have hsymm : ∀ f g, s f = s g → L f g = L g f := fun f g hs => by
    obtain ⟨d, hd⟩ := hex f g hs
    obtain ⟨d', hd'⟩ := hex g f hs.symm
    rw [hL hd, hL hd']
    obtain ⟨a, b, X, i, j, h, ρ, p, h1, h2, rfl⟩ := hd
    obtain ⟨a', b', X', i', j', h', ρ', p', h1', h2', rfl⟩ := hd'
    exact hflip h h' p p' (h1.trans h2'.symm) (h2.trans h1'.symm)
  obtain ⟨κ, hκ, key⟩ := exists_eq_add_add s (fun f : P => (α f.1).mark f.2.2)
    (fun f => (α f.1).label f.2.2) L hsymm fun f f' g hs hs' hm => by
      obtain ⟨d, hd⟩ := hex f g hs
      obtain ⟨d', hd'⟩ := hex f' g hs'
      rw [hL hd, hL hd']
      exact hQ hd hd' hm
  refine ⟨κ, hκ, fun {x y a b X i j} h ρ =>
    ⟨(Equiv.Set.univ _).symm.trans (R.bijOn h ρ).equiv, fun p => ?_⟩⟩
  exact (hL ⟨a, b, X, i, j, h, ρ, p, rfl, rfl, rfl⟩).symm.trans (key ⟨x, R.left h p⟩
    ⟨y, R.right h p⟩ (Prod.ext (R.comap_left_eq h p) (R.state_left_eq h p)))

end Restriction

end ClosedLabelling

end UniversalPairing
