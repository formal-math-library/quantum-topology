/-
A based diagram embedded in another as one of two separated pieces.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.SplitPair
import Canon.Lemmas.FloerAnalysis.Stab.BlockChart
import Canon.Lemmas.FloerAnalysis.Stab.MapPoints

/-!
# Split pieces

A based diagram `B` is a split piece of a based diagram `D` when, on a compact core `K`, it is a
biholomorphic copy of part of `D`, the upper circles of `D` that are not images lie in a disjoint
compact left core `C`, and outside the two cores there are only the regions of some marked points
of the neck.  Lower circles may run from one core into the other.  This generalises a split
stabilisation, whose left core holds one upper circle and one point.  A tuple on the upper torus
of `D` is then a left tuple and a tuple of `B`.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsSplitPiece`: split pieces.
* `FloerTheory.BorderedUniqueness.glueTuple`: the union of a left tuple and a tuple of the piece.
* `FloerTheory.BorderedUniqueness.IsSplitPiece.pairGenerator`: the generators of pairs.

## Main results

* `FloerTheory.BorderedUniqueness.IsSplitPiece.exists_eq_glueTuple`: tuples on the upper torus.
* `FloerTheory.BorderedUniqueness.IsSplitPiece.injective_pairGenerator`: pairs are distinct.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FarFloer.Based SymmetricProductSpace

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {B D : BasedDiagram} {dL : ℕ}

/-- The regions of the marked points `Z` of a based diagram. -/
def markedRegions (D : BasedDiagram) (Z : Set D.Surface) : Set D.Surface :=
  ⋃ z ∈ Z, connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) z

/-- The diagram `B` is a *split piece* of `D` along the partial biholomorphism `f`, with the core
`K`, the left core `C` and the neck points `Z`: the circles of `D` are numbered by `σ` and `τ`,
those of `inr` being continued by `f` from those of `B`. -/
structure IsSplitPiece (B D : BasedDiagram) (f : OpenPartialHomeomorph B.Surface D.Surface)
    (K : Set B.Surface) (C : Set D.Surface) (Z : Set D.Surface)
    (σ τ : Fin dL ⊕ Fin B.d ≃ Fin D.d) : Prop where
  /-- The map is holomorphic. -/
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source
  /-- Its inverse is holomorphic. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target
  /-- The core is compact. -/
  isCompact : IsCompact K
  /-- It lies in the domain. -/
  subset_source : K ⊆ f.source
  /-- The left core is compact. -/
  isCompact_left : IsCompact C
  /-- It is disjoint from the image. -/
  disjoint : Disjoint f.target C
  /-- Inside the core the lower circles of the piece are those of the diagram. -/
  lower_core : ∀ k, f '' (range (B.lower k) ∩ K) = range (D.lower (σ (Sum.inr k))) ∩ f '' K
  /-- The upper circles of the piece lie inside the core. -/
  upper_subset : ∀ k, range (B.upper k) ⊆ interior K
  /-- They go onto circles. -/
  upper_eq : ∀ k, f '' range (B.upper k) = range (D.upper (τ (Sum.inr k)))
  /-- The other upper circles lie inside the left core. -/
  upper_left : ∀ i, range (D.upper (τ (Sum.inl i))) ⊆ interior C
  /-- The neck points lie off the circles. -/
  neck_subset : Z ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper)
  /-- They lie outside the two cores. -/
  neck_disjoint : Disjoint Z (f '' interior K ∪ interior C)
  /-- Off the circles and outside the cores there are only the regions of the neck points. -/
  neck_of_notMem : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
    p ∉ f '' interior K ∪ interior C → p ∈ markedRegions D Z
  /-- Outside the core of the piece there are only the regions of its basepoints. -/
  base_of_notMem : ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper),
    p ∉ interior K → p ∈ B.baseRegion

/-- The union of a left tuple and the image of a tuple of the piece. -/
def glueTuple {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {a b : ℕ}
    (f : OpenPartialHomeomorph S S')
    (p : SymmetricProductSpace S' a × SymmetricProductSpace S b) :
    SymmetricProductSpace S' (a + b) :=
  Stab.appendTuple (p.1, Stab.mapPoints b f p.2)

/-- The union of images of ordered tuples is the image of their concatenation. -/
theorem glueTuple_mk {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {a b : ℕ}
    (f : OpenPartialHomeomorph S S') (p : Fin a → S') (q : Fin b → S) :
    glueTuple f (mk p, mk q) = mk (Fin.append p (f ∘ q)) := by
  rw [glueTuple, show Stab.mapPoints b f (mk q) = SymmetricProductSpace.map f (mk q) from rfl,
    map_mk, Stab.appendTuple_mk]

namespace IsSplitPiece

variable {f : OpenPartialHomeomorph B.Surface D.Surface} {K : Set B.Surface} {C Z : Set D.Surface}
  {σ τ : Fin dL ⊕ Fin B.d ≃ Fin D.d}

/-- The diagram has the circles of the left and of the piece. -/
theorem d_eq (σ : Fin dL ⊕ Fin B.d ≃ Fin D.d) : D.d = dL + B.d := by
  simpa using (Fintype.card_congr σ).symm

/-- The circle of `D` with a given place in a concatenation. -/
def place (σ : Fin dL ⊕ Fin B.d ≃ Fin D.d) : Fin (dL + B.d) ≃ Fin (dL + B.d) :=
  (finSumFinEquiv.symm.trans σ).trans (finCongr (d_eq σ))

/-- A concatenation with its points on the circles of a numbering lies on the torus. -/
theorem mk_append_mem_torus {c : Fin D.d → Set D.Surface} {σ : Fin dL ⊕ Fin B.d ≃ Fin D.d}
    {p : Fin dL → D.Surface} {q : Fin B.d → D.Surface} (hp : ∀ i, p i ∈ c (σ (Sum.inl i)))
    (hq : ∀ k, q k ∈ c (σ (Sum.inr k))) :
    SymmetricProductSpace.mk (Fin.append p q) ∈ torus fun i : Fin (dL + B.d) => c (Fin.cast (d_eq σ).symm i) := by
  refine ⟨Fin.append p q ∘ (place σ).symm, fun i => ?_,
    (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨place σ, ?_⟩⟩
  · obtain ⟨j, rfl⟩ := (place σ).surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [place] using hp j
    · simpa [place] using hq j
  · funext i
    simp

variable (h : IsSplitPiece B D f K C Z σ τ)

include h

/-- The circle of a left upper number misses the image. -/
theorem upper_left_subset (i : Fin dL) : range (D.upper (τ (Sum.inl i))) ⊆ C :=
  (h.upper_left i).trans interior_subset

/-- The upper circles of the piece lie in the domain. -/
theorem upper_source (k : Fin B.d) : range (B.upper k) ⊆ f.source :=
  ((h.upper_subset k).trans interior_subset).trans h.subset_source

/-- **A tuple on the upper torus splits** into a left tuple and a tuple on the upper torus of the
piece. -/
theorem exists_eq_glueTuple {z : SymmetricProductSpace D.Surface (dL + B.d)}
    (hz : z ∈ torus (range ∘ (D.recount (d_eq τ)).upper)) :
    ∃ x : SymmetricProductSpace D.Surface dL, ∃ y : SymmetricProductSpace B.Surface B.d,
      x ∈ torus (fun i => range (D.upper (τ (Sum.inl i)))) ∧ y ∈ torus (range ∘ B.upper) ∧
        z = glueTuple f (x, y) := by
  obtain ⟨p, hp, rfl⟩ := hz
  have hp' : ∀ i, p (place τ (finSumFinEquiv i)) ∈ range (D.upper (τ i)) := fun i => by
    simpa [place, BasedDiagram.recount] using hp (place τ (finSumFinEquiv i))
  have hex : ∀ k, ∃ q, q ∈ range (B.upper k) ∧ f q = p (place τ (Fin.natAdd dL k)) := fun k => by
    have := (h.upper_eq k).ge (by simpa using hp' (Sum.inr k))
    obtain ⟨q, hq, hqe⟩ := this
    exact ⟨q, hq, hqe⟩
  choose q hq hqe using hex
  refine ⟨SymmetricProductSpace.mk fun i => p (place τ (Fin.castAdd B.d i)), SymmetricProductSpace.mk q,
    ⟨_, fun i => by simpa using hp' (Sum.inl i), rfl⟩, ⟨q, hq, rfl⟩, ?_⟩
  rw [glueTuple_mk]
  refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨place τ, funext fun i => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hqe]

/-- The union of a left tuple on upper circles and a tuple on those of the piece lies on the
upper torus. -/
theorem glueTuple_mem_upper {x : SymmetricProductSpace D.Surface dL}
    {y : SymmetricProductSpace B.Surface B.d}
    (hx : x ∈ torus (fun i => range (D.upper (τ (Sum.inl i)))))
    (hy : y ∈ torus (range ∘ B.upper)) :
    glueTuple f (x, y) ∈ torus (range ∘ (D.recount (d_eq τ)).upper) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  rw [glueTuple_mk]
  exact mk_append_mem_torus (c := range ∘ D.upper) hp fun k => (h.upper_eq k).le ⟨_, hq k, rfl⟩

/-- The union of a left tuple on lower circles and a tuple in the core on those of the piece lies
on the lower torus. -/
theorem glueTuple_mem_lower {x : SymmetricProductSpace D.Surface dL}
    {y : SymmetricProductSpace B.Surface B.d}
    (hx : x ∈ torus (fun i => range (D.lower (σ (Sum.inl i)))))
    (hy : y ∈ torus (range ∘ B.lower)) (hyK : ∀ a ∈ points y, a ∈ K) :
    glueTuple f (x, y) ∈ torus (range ∘ (D.recount (d_eq σ)).lower) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  rw [glueTuple_mk]
  refine mk_append_mem_torus (c := range ∘ D.lower) hp fun k => ?_
  have hk : q k ∈ K := hyK _ (by rw [points_mk]; exact List.mem_ofFn.2 ⟨k, rfl⟩)
  exact ((h.lower_core k).le ⟨_, ⟨hq k, hk⟩, rfl⟩).1

/-- The points of a tuple on the upper torus of the piece lie in the core. -/
theorem mem_core_of_mem_upper {y : SymmetricProductSpace B.Surface B.d}
    (hy : y ∈ torus (range ∘ B.upper)) {a : B.Surface} (ha : a ∈ points y) : a ∈ K := by
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (by simpa only [points_mk, Multiset.mem_coe] using ha)
  exact interior_subset (h.upper_subset k (hq k))

/-- A left tuple on upper circles lies in the left core. -/
theorem mem_left_of_mem_upper {x : SymmetricProductSpace D.Surface dL}
    (hx : x ∈ torus (fun i => range (D.upper (τ (Sum.inl i))))) {a : D.Surface}
    (ha : a ∈ points x) : a ∈ C := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (by simpa only [points_mk, Multiset.mem_coe] using ha)
  exact h.upper_left_subset i (hp i)

omit h in
/-- The left generators: tuples with a point on each left lower and each left upper circle. -/
abbrev LeftGenerator (σ τ : Fin dL ⊕ Fin B.d ≃ Fin D.d) : Type :=
  ↥(torus (fun i => range (D.lower (σ (Sum.inl i)))) ∩
    torus (fun i => range (D.upper (τ (Sum.inl i)))))

/-- **The generator of a pair**: the union of a left generator and a generator of the piece. -/
def pairGenerator (p : LeftGenerator σ τ × B.Generator) : (D.recount (d_eq σ)).Generator :=
  ⟨glueTuple f (p.1.1, p.2.1),
    h.glueTuple_mem_lower p.1.2.1 p.2.2.1 fun _ ha => h.mem_core_of_mem_upper p.2.2.2 ha,
    h.glueTuple_mem_upper p.1.2.2 p.2.2.2⟩

/-- The generator of a pair is the union. -/
theorem coe_pairGenerator (p : LeftGenerator σ τ × B.Generator) :
    (h.pairGenerator p : SymmetricProductSpace D.Surface (dL + B.d)) =
      glueTuple f (p.1.1, p.2.1) :=
  rfl

/-- **Different pairs give different generators.** -/
theorem injective_pairGenerator : Function.Injective h.pairGenerator := by
  intro p p' he
  have he' : glueTuple f (p.1.1, p.2.1) = glueTuple f (p'.1.1, p'.2.1) := congrArg Subtype.val he
  have hs : ∀ q : LeftGenerator σ τ × B.Generator,
      ((q.2.1 : SymmetricProductSpace B.Surface B.d)) ∈ (Stab.mapPoints B.d f).source :=
    fun q a ha => h.subset_source (h.mem_core_of_mem_upper q.2.2.2 ha)
  have hi := Stab.injOn_appendTuple h.disjoint.symm
    (x₁ := (p.1.1, Stab.mapPoints B.d f p.2.1))
    ⟨fun a ha => h.mem_left_of_mem_upper p.1.2.2 ha, (Stab.mapPoints B.d f).map_source (hs p)⟩
    (x₂ := (p'.1.1, Stab.mapPoints B.d f p'.2.1))
    ⟨fun a ha => h.mem_left_of_mem_upper p'.1.2.2 ha, (Stab.mapPoints B.d f).map_source (hs p')⟩
    he'
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hi))
    (Subtype.ext ((Stab.mapPoints B.d f).injOn (hs p) (hs p') (congrArg Prod.snd hi)))

end IsSplitPiece

end FloerTheory.BorderedUniqueness

end
