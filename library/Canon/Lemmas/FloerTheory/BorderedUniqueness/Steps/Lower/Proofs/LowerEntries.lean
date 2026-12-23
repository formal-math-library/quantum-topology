/-
Lemmas only: the triangles of a half slide from the pairs over the left regions.
-/
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerApplications.Based.TR.DiagramFacts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.BlockCount
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.NearExclusion
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.CornerDiscs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MapData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.NeckCounts

/-!
# Entries of a half slide

At a split family of a half let a numbered source pair lie over the first two vertices of thin
triangles on the left, with test points that tell the thin triangles apart from the other left
classes.  Along families tending to the split one the rigid triangles from `θ` and this pair to
numbered target pairs are those of the capped piece over the third vertices of the thin triangles,
and none otherwise: such triangles avoid the marks outside the places as only numbered pairs reach
numbered pairs, so a limit splits, and its left part is thin.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_forall_multiplicity_eq_zero_lower`: near the
  split family the triangles avoid the test points.
* `FloerTheory.BorderedUniqueness.Lower.eventually_ncard_lowerTriangles_eq`: the entries.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FarFloer.Based
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Helpers

/-- A tuple of a torus with circles in a set has its points there. -/
private theorem mem_of_mem_torus {S : Type*} [TopologicalSpace S] {d : ℕ} {c : Fin d → Circle → S}
    {K : Set S} (hc : circleSet c ⊆ K) {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (range ∘ c)) : ∀ p ∈ points z, p ∈ K := by
  obtain ⟨t, ht, rfl⟩ := hz
  intro p hp
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
  exact hc (mem_iUnion.2 ⟨k, ht k⟩)

/-- Gluing in an open set is gluing. -/
private theorem pieceGlue_eq {V : Set (GluedSurface L H)} (hV : IsOpen V)
    (R : SymmetricProductSpace (GluedSurface L H) H.genus)
    (Lt : SymmetricProductSpace (GluedSurface L H) L.genus) :
    pieceGlue R Lt =
      castTuple (add_comm H.genus L.genus)
        (gluePair (OpenPartialHomeomorph.ofSet V hV) (R, Lt)) :=
  congrArg (castTuple _) (SymmetricProductSpace.ext (by
    rw [points_gluePair, points_gluePair]; simp))

/-- The two tuples of a pair in two disjoint sets are determined. -/
private theorem eq_of_pieceGlue_eq {U V : Set (GluedSurface L H)} (hV : IsOpen V)
    (hd : Disjoint V U) {p p' : SymmetricProductSpace (GluedSurface L H) H.genus}
    {q q' : SymmetricProductSpace (GluedSurface L H) L.genus}
    (hp : ∀ r ∈ points p, r ∈ V) (hq : ∀ r ∈ points q, r ∈ U)
    (hp' : ∀ r ∈ points p', r ∈ V) (hq' : ∀ r ∈ points q', r ∈ U)
    (he : pieceGlue p q = pieceGlue p' q') : p = p' ∧ q = q' := by
  rw [pieceGlue_eq hV, pieceGlue_eq hV] at he
  exact Prod.ext_iff.1 (injOn_gluePair (e := OpenPartialHomeomorph.ofSet V hV) hd
    (x₁ := (p, q)) ⟨hp, hq⟩ (x₂ := (p', q')) ⟨hp', hq'⟩
    (SymmetricProductSpace.ext (((points_castTuple _ _).symm.trans (congrArg points he)).trans
      (points_castTuple _ _))))

/-- A family numbered as the glued lower circles, listed by the capped piece and the left one. -/
private theorem exists_perm_select {T : Type*} (c : Fin (L.genus + H.genus) → T) (i : Fin 2) :
    ∃ e : Fin (L.genus + H.genus) ≃ Fin (H.genus + L.genus),
      ∀ o, c o = Fin.append (cappedSelect c i) (leftSelect c i) (e o) := by
  refine ⟨(pieceLower L H i).symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv), fun o => ?_⟩
  obtain ⟨x, rfl⟩ := (pieceLower L H i).surjective o
  cases x <;> simp

/-- A tuple with an equal number of places, numbered otherwise. -/
private theorem castTuple_mk_of_equiv {S : Type*} [TopologicalSpace S] {n n' : ℕ} (hn : n = n')
    (e : Fin n' ≃ Fin n) {f : Fin n → S} {g : Fin n' → S} (h : ∀ o, g o = f (e o)) :
    castTuple hn (SymmetricProductSpace.mk f) = SymmetricProductSpace.mk g := by
  subst hn
  exact (SymmetricProductSpace.mk_eq_mk_iff f g).2 ⟨e, funext h⟩

/-- A tuple numbered as the glued lower circles is the pair of its two parts. -/
private theorem pieceGlue_select (c : Fin (L.genus + H.genus) → GluedSurface L H) (i : Fin 2) :
    pieceGlue (SymmetricProductSpace.mk (cappedSelect c i))
      (SymmetricProductSpace.mk (leftSelect c i)) = SymmetricProductSpace.mk c := by
  obtain ⟨e, he⟩ := exists_perm_select c i
  rw [pieceGlue, gluePair_mk]
  exact castTuple_mk_of_equiv _ e fun o => by simpa using he o

/-- A tuple on the circles selected on a capped piece knows the piece. -/
private theorem eq_of_mem_cappedSelect {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hc : ∀ ⦃k l⦄, k ≠ l → Disjoint (range (c k)) (range (c l))) {i j : Fin 2}
    {z : SymmetricProductSpace (GluedSurface L H) H.genus}
    (hi : z ∈ torus (range ∘ cappedSelect c i)) (hj : z ∈ torus (range ∘ cappedSelect c j)) :
    j = i := by
  obtain ⟨f, hf, rfl⟩ := hj
  obtain ⟨g, hg, he⟩ := hi
  set k₀ : Fin H.genus := finSumFinEquiv (Sum.inl 0)
  obtain ⟨k, hk⟩ : ∃ k, g k = f k₀ := SymmetricProductSpace.mem_points_mk.1
    (he.symm ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k₀, rfl⟩)
  have heq : pieceLower L H j (Sum.inr k₀) = pieceLower L H i (Sum.inr k) :=
    by_contra fun hne => disjoint_left.1 (hc hne) (hf k₀) (hk ▸ hg k)
  have h' : cappedIndex L H j k₀ = cappedIndex L H i k := (lowerIndex L H).symm.injective heq
  rcases hs : finSumFinEquiv.symm k with a | a <;> simp [cappedIndex, k₀, hs] at h'
  exact h'

/-- A class of discs with multiplicity zero at given points avoids them. -/
private theorem isWFree_of_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} {a b : Fin d → Circle → S} {w : Fin k → S}
    (hw : ∀ o, w o ∉ circleSet a ∧ w o ∉ circleSet b) {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    (h0 : ∀ o, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) (w o) φ 0) :
    IsWFree (range ∘ a) (range ∘ b) w φ := fun o _ =>
  ⟨fun hn => (CLS.existsUnique_hasClassMultiplicity
    (fun j hj => (hw o).1 (mem_iUnion.2 ⟨j, hj⟩))
    (fun j hj => (hw o).2 (mem_iUnion.2 ⟨j, hj⟩)) φ).unique hn (h0 o), fun hn => hn ▸ h0 o⟩

/-- A class with multiplicity zero at points has multiplicity zero on their regions. -/
private theorem multiplicity_zero_of_region {d : ℕ} {A B : Fin d → Circle → GluedSurface L H}
    {C : Set (GluedSurface L H)} (hA : CurveFamily.IsCurveFamily A)
    (hB : CurveFamily.IsCurveFamily B)
    (hAC : circleSet A ⊆ C) (hBC : circleSet B ⊆ C)
    {x y : SymmetricProductSpace (GluedSurface L H) d}
    {φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x y} {p q : GluedSurface L H}
    (hp : p ∈ connectedComponentIn Cᶜ q) (hq : q ∉ C)
    (h0 : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ A) (range ∘ B) p φ 0) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ A) (range ∘ B) q φ 0 := by
  have hsub : (⋃ k, range (A k) ∪ range (B k)) ⊆ C :=
    iUnion_subset fun k => union_subset ((subset_iUnion (fun k => range (A k)) k).trans hAC)
      ((subset_iUnion (fun k => range (B k)) k).trans hBC)
  refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn (a := range ∘ A) (b := range ∘ B)
    (fun k => (isCompact_range (hA.continuous k)).isClosed)
    (fun k => (isCompact_range (hB.continuous k)).isClosed)
    (fun h => connectedComponentIn_subset _ _ hp (hsub h)) ?_ h0
  exact connectedComponentIn_mono _ (compl_subset_compl.2 hsub)
    (connectedComponentIn_eq hp ▸ mem_connectedComponentIn hq)

/-- So has a class of triangles. -/
private theorem triangle_multiplicity_zero_of_region {d : ℕ}
    {A B Γ : Fin d → Circle → GluedSurface L H} (hA : CurveFamily.IsCurveFamily A)
    (hB : CurveFamily.IsCurveFamily B) (hΓ : CurveFamily.IsCurveFamily Γ)
    {C : Set (GluedSurface L H)} (hsub : circleSet A ∪ circleSet B ∪ circleSet Γ ⊆ C)
    {x y v : SymmetricProductSpace (GluedSurface L H) d}
    {χ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ Γ)) x y v}
    {p q : GluedSurface L H} (hp : p ∈ connectedComponentIn Cᶜ q) (hq : q ∉ C)
    (h0 : IsTriangleMultiplicity p χ 0) : IsTriangleMultiplicity q χ 0 := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep χ
  obtain ⟨f, hwind, hf⟩ := FloerAnalysis.HS.exists_isTriangleDomain hA hB hΓ hu
  have hqd : q ∈ (univ \ (circleSet A ∪ circleSet B)) \ circleSet Γ :=
    ⟨⟨trivial, fun h => hq (hsub (Or.inl h))⟩, fun h => hq (hsub (Or.inr h))⟩
  have hpC := connectedComponentIn_subset _ _ hp
  have he : f p = f q := hf.const q hqd p (connectedComponentIn_mono (F := Cᶜ) _ (fun a ha =>
    show a ∈ (univ \ (circleSet A ∪ circleSet B)) \ circleSet Γ from
      ⟨⟨trivial, fun h => ha (hsub (Or.inl h))⟩, fun h => ha (hsub (Or.inr h))⟩) hp)
  have hmk : ∀ r ∉ C, ∀ n, IsTriangleMultiplicity r
      (Quot.mk _ ⟨u, hu⟩ :
        TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ Γ)) x y v) n ↔
      n = f r := fun r hr n => by
    have h₁ : r ∉ circleSet A := fun h => hr (hsub (Or.inl (Or.inl h)))
    have h₂ : r ∉ circleSet B := fun h => hr (hsub (Or.inl (Or.inr h)))
    have h₃ : r ∉ circleSet Γ := fun h => hr (hsub (Or.inr h))
    exact (isTriangleMultiplicity_mk_iff (fun k hk => h₁ (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => h₂ (mem_iUnion.2 ⟨k, hk⟩)) (fun k hk => h₃ (mem_iUnion.2 ⟨k, hk⟩)) hu).trans
      ⟨fun h' => h'.unique SymmetricProductSpace.isQuotientMap_mk.surjective (hwind r h₁ h₂ h₃),
        fun e => e ▸ hwind r h₁ h₂ h₃⟩
  exact (hmk q hq 0).2 (((hmk p hpC 0).1 h0).trans he)

/-- The index of a class of discs of a diagram is unique. -/
private theorem maslov_unique {N : ℕ} {D : MultiDiagram N} {a b : Fin N} (hab : a ≠ b)
    {g g' : D.Generator a b} {φ : D.DiscClass g g'} {μ μ' : ℤ}
    (h : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ μ)
    (h' : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ μ') : μ = μ' :=
  (TR.existsUnique_isMaslovIndex (D := D.pair a b hab) φ).unique h h'

/-- A disc that is constant ends where it starts. -/
private theorem eq_of_forall_eq {d : ℕ} {A B : Fin d → Circle → GluedSurface L H}
    {g g' : SymmetricProductSpace (GluedSurface L H) d}
    {φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) g g'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ)
      (complexStructurePath (SymmetricProductSpace (GluedSurface L H) d))
      (torus (range ∘ A)) (torus (range ∘ B)) g g' φ) (hc : ∀ z z', u z = u z') : g = g' := by
  have hW := hu.2.choose
  exact (hW.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans
    ((hc _ _).trans (hW.2.1 ⟨Complex.I, by simp⟩ rfl))

end Helpers

variable {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H} {h : IsLowerTriple b b'}
  {θ : Fin (L.genus + H.genus) → GluedSurface L H} {A : Type} {eL : A → L.Generator}
  {Y Y' : Type} {t : Y → ZMod 2} {t' : Y' → ZMod 2}
  {r : Y → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus}
  {r' : Y' → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus}
  {e : {p : A × Y // chosenIdem L eL p.1 = t p.2} → h.source.Generator}
  {e' : {p : A × Y' // chosenIdem L eL p.1 = t' p.2} → h.target.Generator}
  {U₀ V₀ Kl Kr : Fin 2 → Set (GluedSurface L H)}

/-- Circles selected from a family are circles of it, and the upper circles of the pieces are
glued upper circles. -/
private theorem select_subset (c : Fin (L.genus + H.genus) → Circle → GluedSurface L H)
    (i : Fin 2) :
    circleSet (cappedSelect c i) ⊆ circleSet c ∧ circleSet (leftSelect c i) ⊆ circleSet c ∧
      circleSet (leftUpper L H) ⊆ circleSet (gluedBased L H).upper ∧
      circleSet (cappedBased L H i).upper ⊆ circleSet (gluedBased L H).upper :=
  ⟨iUnion_subset fun _ => subset_iUnion (fun q => range (c q)) _,
    iUnion_subset fun _ => subset_iUnion (fun q => range (c q)) _,
    iUnion_subset fun l _ hp =>
      mem_iUnion.2 ⟨_, (congrArg range (upper_pieceUpper L H (Sum.inl l)).symm).subset hp⟩,
    iUnion_subset fun l _ hp =>
      mem_iUnion.2 ⟨_, (congrArg range (upper_pieceUpper L H (Sum.inr l)).symm).subset hp⟩⟩

/-- A point off the three families is off the circles of the glued triple and of the triple left
to a piece. -/
private theorem notMem_familySet {q : GluedSurface L H}
    (hq : q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper) (i : Fin 2) :
    (id q : h.glued.Surface) ∉ ⋃ a, familySet h.glued.curve a ∧
      (id q : (h.left i).Surface) ∉ ⋃ a, familySet (h.left i).curve a := by
  constructor <;> intro hm <;> obtain ⟨a, ha⟩ := mem_iUnion.1 hm <;> refine hq ?_ <;>
    fin_cases a
  exacts [Or.inl (Or.inl ha), Or.inl (Or.inr ha), Or.inr ha,
    Or.inl (Or.inl ((select_subset b i).2.1 ha)), Or.inl (Or.inr ((select_subset b' i).2.1 ha)),
    Or.inr ((select_subset b i).2.2.1 ha)]

/-- Marks that meet every region outside the places do so near every point outside them. -/
private theorem eventually_mem_region {U V : Fin 2 → Set (GluedSurface L H)}
    (hP : IsLowerPlaces h U V Kl Kr) {i : Fin 2} {m : ℕ} {w : Fin m → GluedSurface L H}
    (hmeet : ∀ q ∉ Kl i ∪ Kr i, q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
      ∃ o, w o ∈ connectedComponentIn
        (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)ᶜ q)
    {p : GluedSurface L H} (hp : p ∉ V i ∪ U i) :
    ∀ᶠ q in 𝓝 p, q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
      ∃ o, q ∈ connectedComponentIn
        (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)ᶜ (w o) := by
  have hpK : p ∉ Kl i ∪ Kr i := fun hm =>
    hp (hm.symm.imp (fun h => hP.right_subset i h) fun h => hP.left_subset i h)
  filter_upwards [((hP.isClosed_left i).union (hP.isClosed_right i)).isOpen_compl.mem_nhds hpK]
    with q hqK hq
  obtain ⟨o, ho⟩ := hmeet q hqK hq
  exact ⟨o, connectedComponentIn_eq ho ▸ mem_connectedComponentIn hq⟩

/-- **Exclusion.**  Along families tending to a split family of a half, eventually the triangles of
index zero from `θ` and a pair over `yL` that avoid the marks outside the places have multiplicity
zero at test points in the left place at which the left classes of index at most zero have. -/
theorem eventually_forall_multiplicity_eq_zero_lower
    (hd : IsLowerMapData h θ eL t t' r r' e e' U₀ V₀ Kl Kr)
    {U V : Fin 2 → Set (GluedSurface L H)} (hP : IsLowerPlaces h U V Kl Kr) {i : Fin 2}
    {y₀ : SymmetricProductSpace (GluedSurface L H) H.genus}
    (hy₀ : y₀ ∈ torus (range ∘ cappedSelect b' i) ∩ torus (range ∘ (cappedBased L H i).upper))
    {yL : Fin L.genus → GluedSurface L H}
    (hyL : SymmetricProductSpace.mk yL ∈
      torus (range ∘ leftSelect b' i) ∩ torus (range ∘ leftUpper L H))
    (hxU : ∀ l, leftSelect θ i l ∈ U i) (hyU : ∀ l, yL l ∈ U i)
    {m : ℕ} {w : Fin m → GluedSurface L H} (hbase : gluedBasepoint L H ∈ range w)
    (hwout : ∀ o, w o ∉ U i ∪ V i ∧
      w o ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)
    (hmeet : ∀ q ∉ Kl i ∪ Kr i, q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
      ∃ o, w o ∈ connectedComponentIn
        (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)ᶜ q)
    {kb : ℕ} {wb : Fin kb → GluedSurface L H} {Q : Set (GluedSurface L H)}
    (hwb : range wb = range w ∪ Q) (hQU : Q ⊆ U i)
    (hoff : Disjoint Q (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper))
    (htests : ∀ (v : SymmetricProductSpace (GluedSurface L H) L.genus)
      (χ : TriangleClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i))
        (torus (range ∘ leftUpper L H)) (SymmetricProductSpace.mk (leftSelect θ i))
        (SymmetricProductSpace.mk yL) v) (ν : ℤ),
      IsTriangleIndex (range ∘ leftSelect b i) (range ∘ leftSelect b' i)
        (range ∘ leftUpper L H) χ ν → ν ≤ 0 →
      (∀ q ∈ Q, ∀ n, IsTriangleMultiplicity q χ n → 0 ≤ n) →
      (∀ q : GluedSurface L H, q ∉ Kl i ∪ Kr i →
        q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
        IsTriangleMultiplicity q χ 0) →
      ∀ q ∈ Q, IsTriangleMultiplicity q χ 0)
    (Δ : MultiAnalyticData h.glued)
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hP₀ : P 0 = complexStructurePath
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
    (hPΔ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    {T : ℝ} {F₀ : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hF₀ : IsTriangleFamily (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
      (range ∘ h.glued.curve 2) Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F₀)
    (hdisc₁ : IsSplitDiscs i b' (U i) (V i) w (P 1))
    (hdisc₂ : IsSplitDiscs i b (U i) (V i) w (P 2))
    (htri : IsSplitTriangles h i (U i) (V i) w F₀)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hF : ∀ n, IsTriangleFamily (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
      (range ∘ h.glued.curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
    (hFlim : Tendsto F atTop (𝓝 F₀)) :
    ∀ᶠ n in atTop, ∀ (x : h.glued.Generator 0 1) (y : h.glued.Generator 1 2)
      (v : h.glued.Generator 0 2) (c : h.glued.TriClass x y v),
      x.1 = SymmetricProductSpace.mk θ →
      y.1 = pieceGlue y₀ (SymmetricProductSpace.mk yL) →
      IsWFreeTriangle (fun o => (id (w o) : h.glued.Surface)) c →
      IsTriangleIndex (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (range ∘ h.glued.curve 2) c 0 →
      (triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (F n) c).Nonempty →
      ∀ q ∈ Q, IsTriangleMultiplicity (id q : h.glued.Surface) c 0 := by
  have hU := hP.isOpen_left i
  have hV := hP.isOpen_right i
  have hUV := hP.disjoint i
  have hn : H.genus + L.genus = (gluedBased L H).d := add_comm H.genus L.genus
  have hupV : circleSet (cappedBased L H i).upper ⊆ V i :=
    (iUnion_subset fun k => (upper_subset_cores L H i).1 k).trans
      ((hP.rightCore_subset i).trans (hP.right_subset i))
  have hθR : SymmetricProductSpace.mk (cappedSelect θ i) ∈
      torus (range ∘ cappedSelect b i) ∩ torus (range ∘ cappedSelect b' i) :=
    ⟨⟨_, fun k => (hd.theta_mem _).1, rfl⟩, ⟨_, fun k => (hd.theta_mem _).2, rfl⟩⟩
  have hθL : SymmetricProductSpace.mk (leftSelect θ i) ∈
      torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftSelect b' i) :=
    ⟨⟨_, fun k => (hd.theta_mem _).1, rfl⟩, ⟨_, fun k => (hd.theta_mem _).2, rfl⟩⟩
  have hθV : ∀ a ∈ points (SymmetricProductSpace.mk (cappedSelect θ i)), a ∈ V i := fun a ha => by
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact hP.right_subset i (hP.capped_inter i ⟨mem_iUnion.2 ⟨k, (hd.theta_mem _).1⟩,
      mem_iUnion.2 ⟨k, (hd.theta_mem _).2⟩⟩)
  have hmkU : ∀ {f : Fin L.genus → GluedSurface L H}, (∀ l, f l ∈ U i) →
      ∀ a ∈ points (SymmetricProductSpace.mk f), a ∈ U i := fun hf a ha => by
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact hf k
  -- the test points
  have hwoff : ∀ o, wb o ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper :=
    fun o => by
      rcases (hwb ▸ mem_range_self o : wb o ∈ range w ∪ Q) with ⟨o', ho⟩ | hq
      exacts [ho ▸ (hwout o').2, disjoint_left.1 hoff hq]
  have hside : ∀ o, wb o ∉ V i ∨ wb o ∈ range w := fun o => by
    rcases (hwb ▸ mem_range_self o : wb o ∈ range w ∪ Q) with hq | hq
    exacts [Or.inr hq, Or.inl fun hv => disjoint_left.1 hUV (hQU hq) hv]
  have hmem : ∀ q ∈ range w ∪ Q, ∃ o, wb o = q := fun q hq => by
    rwa [← hwb] at hq
  filter_upwards [eventually_forall_multiplicity_eq_zero (D := h.glued) (DL := h.left i) Δ
    (i := 0) (j := 1) (l := 2) (i' := 0) (j' := 1) (l' := 2)
    (w := fun o => (id (w o) : h.glued.Surface)) (pD := fun o => (id (wb o) : h.glued.Surface))
    (pL := fun o => (id (wb o) : (h.left i).Surface)) (Z := {o | wb o ∈ Q})
    (r₁ := fun g gL => ∃ gR,
      gR ∈ torus (range ∘ cappedSelect b i) ∩ torus (range ∘ cappedSelect b' i) ∧
      (∀ a ∈ points gR, a ∈ V i) ∧ (∀ a ∈ points gL.1, a ∈ U i) ∧ g.1 = pieceGlue gR gL.1)
    (r₂ := fun g gL => ∃ gR,
      gR ∈ torus (range ∘ cappedSelect b' i) ∩ torus (range ∘ (cappedBased L H i).upper) ∧
      (∀ a ∈ points gR, a ∈ V i) ∧ (∀ a ∈ points gL.1, a ∈ U i) ∧ g.1 = pieceGlue gR gL.1)
    (r₃ := fun g gL => ∃ gR,
      gR ∈ torus (range ∘ cappedSelect b i) ∩ torus (range ∘ (cappedBased L H i).upper) ∧
      (∀ a ∈ points gR, a ∈ V i) ∧ (∀ a ∈ points gL.1, a ∈ U i) ∧ g.1 = pieceGlue gR gL.1)
    (Start := fun x y => x.1 = SymmetricProductSpace.mk θ ∧
      y.1 = pieceGlue y₀ (SymmetricProductSpace.mk yL))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd.admissible
    (fun o => (notMem_familySet (h := h) (hwout o).2 i).1)
    (by rintro _ ⟨o, rfl⟩; exact hbase)
    (fun o => (notMem_familySet (h := h) (hwoff o) i).1)
    (fun o => (notMem_familySet (h := h) (hwoff o) i).2) hPΔ hF₀
    (fun g g' φ gL ⟨gR, hgR, hgRV, hgLU, hg⟩ hφ u hu hne => by
      rw [hP₀] at hu
      obtain ⟨g'R, g'L, φL, hg'RV, hg'LU, hg', -, hle, hm⟩ :=
        exists_split_cornerDisc i hU hV hUV h hbase hwout
          (fun p hp => eventually_mem_region hP hmeet hp) hn
          ((hP.inter_subset i).trans (union_subset_union (hP.left_subset i) (hP.right_subset i)))
          (hd.piece_index i) ⟨gR, hgR⟩ gL g g' φ hgRV hgLU (hg.trans (pieceGlue_eq hV _ _))
          hφ u hu hne
      exact ⟨g'L, φL, ⟨g'R.1, g'R.2, hg'RV, hg'LU, hg'.trans (pieceGlue_eq hV _ _).symm⟩,
        fun o n hk => hm (wb o) (hside o) (hwoff o) n hk, hle⟩)
    (fun g g' φ gL ⟨gR, hgR, hgRV, hgLU, hg⟩ hφ u hu hne => by
      obtain ⟨g'R, g'L, φL, ν, μ, hg'R, hg'L, hg'RV, hg'LU, hg', -, hμ, hν, hle, -, hm⟩ :=
        hdisc₁ gR gL.1 g.1 g'.1 φ hgR gL.2 hgRV hgLU hg g.2 g'.2 hφ u hu hne
      refine ⟨⟨g'L, hg'L⟩, φL, ⟨g'R, hg'R, hg'RV, hg'LU, hg'⟩,
        fun o n hk => hm (wb o) (hside o)
          (fun hh => hwoff o (hh.imp (fun hh => Or.inr hh) id)) n hk, fun μ' ν' h₁ h₂ => ?_⟩
      obtain rfl : μ' = μ := maslov_unique (D := h.glued) (a := 1) (b := 2) (by decide) h₁ hμ
      obtain rfl : ν' = ν := maslov_unique (D := h.left i) (a := 1) (b := 2) (by decide)
        (g := gL) (g' := ⟨g'L, hg'L⟩) h₂ hν
      exact hle)
    (fun g g' φ gL ⟨gR, hgR, hgRV, hgLU, hg⟩ hφ u hu hne => by
      obtain ⟨g'R, g'L, φL, ν, μ, hg'R, hg'L, hg'RV, hg'LU, hg', -, hμ, hν, hle, -, hm⟩ :=
        hdisc₂ gR gL.1 g.1 g'.1 φ hgR gL.2 hgRV hgLU hg g.2 g'.2 hφ u hu hne
      refine ⟨⟨g'L, hg'L⟩, φL, ⟨g'R, hg'R, hg'RV, hg'LU, hg'⟩,
        fun o n hk => hm (wb o) (hside o)
          (fun hh => hwoff o (hh.imp (fun hh => Or.inl hh) id)) n hk, fun μ' ν' h₁ h₂ => ?_⟩
      obtain rfl : μ' = μ := maslov_unique (D := h.glued) (a := 0) (b := 2) (by decide) h₁ hμ
      obtain rfl : ν' = ν := maslov_unique (D := h.left i) (a := 0) (b := 2) (by decide)
        (g := gL) (g' := ⟨g'L, hg'L⟩) h₂ hν
      exact hle)
    (fun x y v c xL yL' ⟨xR, hxR, hxRV, hxLU, hx⟩ ⟨yR, hyR, hyRV, hyLU, hy⟩ hc u hu => by
      obtain ⟨vR, vL, χ, hvR, hvL, hvRV, hvLU, hv, hm, hle⟩ := htri xR yR xL.1 yL'.1 x.1 y.1 v.1 c
        hxR hyR xL.2 yL'.2 hxRV hyRV hxLU hyLU hx hy hc u hu
      exact ⟨⟨vL, hvL⟩, χ, ⟨vR, hvR, hvRV, hvLU, hv⟩,
        fun o n hk => hm (wb o) (hside o) (hwoff o) n hk, hle⟩)
    (fun x y ⟨hx, hy⟩ => ⟨⟨_, hθL⟩, ⟨_, hyL⟩,
      ⟨_, hθR, hθV, hmkU hxU, hx.trans (pieceGlue_select θ i).symm⟩,
      ⟨y₀, hy₀, fun a ha => hupV (mem_of_mem_torus subset_rfl hy₀.2 a ha), hmkU hyU, hy⟩,
      fun vL χ ν hν hν0 hpos hfix o ho => htests vL.1 χ ν hν hν0
        (fun q hq n hn => by
          obtain ⟨o', rfl⟩ := hmem q (Or.inr hq)
          exact hpos o' n hn)
        (fun q hqK hq => by
          obtain ⟨o', ho'⟩ := hmeet q hqK hq
          obtain ⟨o'', hwo⟩ := hmem (w o') (Or.inl (mem_range_self o'))
          exact triangle_multiplicity_zero_of_region ((h.left i).isCurveFamily_curve 0)
            ((h.left i).isCurveFamily_curve 1) ((h.left i).isCurveFamily_curve 2)
            (union_subset_union (union_subset_union (select_subset b i).2.1
              (select_subset b' i).2.1) (select_subset b i).2.2.1) ho' hq
            (hwo ▸ hfix o'' ⟨o', hwo.symm⟩))
        _ ho⟩)
    hJ hF hFlim] with n hn' x y v c hx hy hc hμ hne q hq
  obtain ⟨o, rfl⟩ := hmem q (Or.inr hq)
  exact hn' x y v c ⟨hx, hy⟩ hc hμ hne o hq

/-- **Entries of a half slide.**  Near a split family of a half the triangles from `θ` and a
numbered source to numbered targets are those of its capped piece over the third vertices of its
regions, and none otherwise. -/
theorem eventually_ncard_lowerTriangles_eq
    (hd : IsLowerMapData h θ eL t t' r r' e e' U₀ V₀ Kl Kr)
    {U V : Fin 2 → Set (GluedSurface L H)} (hP : IsLowerPlaces h U V Kl Kr)
    (p : {p : A × Y // chosenIdem L eL p.1 = t p.2}) {i : Fin 2} (hi : (r p.1.2).1 = i)
    {yL vL : Fin L.genus → GluedSurface L H}
    (hyL : SymmetricProductSpace.mk yL ∈
      torus (range ∘ leftSelect b' i) ∩ torus (range ∘ leftUpper L H))
    (hvL : SymmetricProductSpace.mk vL ∈
      torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftUpper L H))
    (hep : (e p).1 = pieceGlue (r p.1.2).2 (SymmetricProductSpace.mk yL))
    {S : Fin L.genus → Set (GluedSurface L H)}
    (hxS : ∀ l, leftSelect θ i l ∈ S l) (hyS : ∀ l, yL l ∈ S l) (hvS : ∀ l, vL l ∈ S l)
    (hSK : ∀ l, S l ⊆ Kl i) {m : ℕ} {w : Fin m → GluedSurface L H}
    (hbase : gluedBasepoint L H ∈ range w)
    (hwout : ∀ o, w o ∉ U i ∪ V i ∧
      w o ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)
    (hmeet : ∀ q ∉ Kl i ∪ Kr i, q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
      ∃ o, w o ∈ connectedComponentIn
        (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)ᶜ q)
    {Q₁ O : Set (GluedSurface L H)} (hU : Q₁ ∪ O ⊆ U i) (hS : ∀ l, Disjoint (S l) (Q₁ ∪ O))
    (hoff : Disjoint (Q₁ ∪ O) (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper))
    (htests : ∀ (v : SymmetricProductSpace (GluedSurface L H) L.genus)
      (χ : TriangleClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i))
        (torus (range ∘ leftUpper L H)) (SymmetricProductSpace.mk (leftSelect θ i))
        (SymmetricProductSpace.mk yL) v) (ν : ℤ),
      IsTriangleIndex (range ∘ leftSelect b i) (range ∘ leftSelect b' i)
        (range ∘ leftUpper L H) χ ν → ν ≤ 0 →
      (∀ q ∈ O, ∀ n, IsTriangleMultiplicity q χ n → 0 ≤ n) →
      (∀ q : GluedSurface L H, q ∉ Kl i ∪ Kr i →
        q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
        IsTriangleMultiplicity q χ 0) →
      ∀ q ∈ U i, (∀ l, q ∉ S l) →
        q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
        IsTriangleMultiplicity q χ 0)
    (hrigid : ∀ (k : Fin 3) (P P' : Fin L.genus → Circle → GluedSurface L H),
      (P, P') = (![(leftSelect b i, leftSelect b' i), (leftSelect b' i, leftUpper L H),
        (leftSelect b i, leftUpper L H)] k :
        (Fin L.genus → Circle → GluedSurface L H) × _) →
      ∀ g g', g ∈ torus (range ∘ P) ∩ torus (range ∘ P') →
        g' ∈ torus (range ∘ P) ∩ torus (range ∘ P') →
      ∀ φ : WhitneyClass (torus (range ∘ P)) (torus (range ∘ P')) g g',
        (∀ q : GluedSurface L H, q ∈ O ∨ q ∉ Kl i ∪ Kr i →
          q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P) (range ∘ P') q φ 0) →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ P)) (torus (range ∘ P')) g g' φ, ∀ z z', u z = u z')
    {σ : Equiv.Perm (Fin L.genus)} {Ψ : Fin L.genus → C(closedBall (0 : ℂ) 1, GluedSurface L H)}
    {kb : ℕ} {wb : Fin kb → GluedSurface L H} (hwb : range wb = range w ∪ (Q₁ ∪ O))
    {kR : ℕ} {wR : Fin kR → GluedSurface L H} (hwR : gluedBasepoint L H ∈ range wR)
    (hwRoff : ∀ o, wR o ∉ V i ∧ wR o ∉ circleSet (cappedSelect b i) ∪
      circleSet (cappedSelect b' i) ∪ circleSet (cappedBased L H i).upper)
    {KR : ℂ → ∀ x : SymmetricProductSpace (GluedSurface L H) H.genus,
      TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin H.genus → ℂ) x}
    {Jb : ℂ → ∀ x : SymmetricProductSpace (GluedSurface L H) (H.genus + L.genus),
      TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (H.genus + L.genus) → ℂ) x}
    (hblk : IsTriangleBlock (OpenPartialHomeomorph.ofSet (V i) (hP.isOpen_right i)) (U i)
      (cappedSelect b i) (cappedSelect b' i) (cappedBased L H i).upper wR
      (Fin.append (cappedSelect b i) (leftSelect b i))
      (Fin.append (cappedSelect b' i) (leftSelect b' i))
      (Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ)) wb
      (leftSelect b i) (leftSelect b' i) (leftUpper L H ∘ σ) (leftSelect θ i) yL vL Ψ KR Jb)
    (ΔR : MultiAnalyticData (h.piece i))
    {PR : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (h.piece i).d → ℂ)
      (SymmetricProductSpace (h.piece i).Surface (h.piece i).d)}
    (hPR : ∀ o, IsNearlySymmetricPathFor SymmetricProductSpace.mk ΔR.nearDiagonal ΔR.metric (PR o))
    {TR : ℝ} (hKR : IsTriangleFamily (range ∘ (h.piece i).curve 0) (range ∘ (h.piece i).curve 1)
      (range ∘ (h.piece i).curve 2) ΔR.marked ΔR.nearDiagonal ΔR.metric (PR 0) (PR 1) (PR 2) TR KR)
    (hregR : HasRegularTriangles (S := GluedSurface L H) (range ∘ cappedSelect b i)
      (range ∘ cappedSelect b' i) (range ∘ (cappedBased L H i).upper) 4 KR)
    (Δ : MultiAnalyticData h.glued)
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hP₀ : P 0 = complexStructurePath
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
    (hPΔ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P k))
    {T : ℝ} {F₀ : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hF₀ : IsTriangleFamily (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
      (range ∘ h.glued.curve 2) Δ.marked Δ.nearDiagonal Δ.metric (P 0) (P 1) (P 2) T F₀)
    (hF₀J : F₀ = fun z => castStructure (add_comm H.genus L.genus) (Jb z))
    (hdisc₁ : ∀ j, IsSplitDiscs j b' (U i) (V i) w (P 1))
    (hdisc₂ : ∀ j, IsSplitDiscs j b (U i) (V i) w (P 2))
    (htri : IsSplitTriangles h i (U i) (V i) w F₀)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hF : ∀ n, IsTriangleFamily (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
      (range ∘ h.glued.curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
    (hFlim : Tendsto F atTop (𝓝 F₀)) (hJlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (P k))) :
    ∀ᶠ n in atTop, ∀ (q : {p : A × Y' // chosenIdem L eL p.1 = t' p.2}) (j : Fin 2)
      (gR : SymmetricProductSpace (GluedSurface L H) H.genus)
      (gL : SymmetricProductSpace (GluedSurface L H) L.genus),
      gR ∈ torus (range ∘ cappedSelect b j) ∩ torus (range ∘ (cappedBased L H j).upper) →
      gL ∈ torus (range ∘ leftSelect b j) ∩ torus (range ∘ leftUpper L H) →
      (∀ a ∈ points gL, a ∈ interior (leftCore L H)) → (e' q).1 = pieceGlue gR gL →
      (j = i ∧ gL = SymmetricProductSpace.mk vL →
        (rigidTriangles (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
          (range ∘ h.glued.curve 2) h.glued.w (F n) (SymmetricProductSpace.mk θ) (e p).1
          (e' q).1).ncard =
        (rigidTriangles (S := GluedSurface L H) (range ∘ cappedSelect b i)
          (range ∘ cappedSelect b' i) (range ∘ (cappedBased L H i).upper) (cappedBased L H i).w KR
          (SymmetricProductSpace.mk (cappedSelect θ i)) (r p.1.2).2 gR).ncard) ∧
      (¬(j = i ∧ gL = SymmetricProductSpace.mk vL) →
        (rigidTriangles (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
          (range ∘ h.glued.curve 2) h.glued.w (F n) (SymmetricProductSpace.mk θ) (e p).1
          (e' q).1).ncard = 0) := by
  classical
  have hU' := hP.isOpen_left i
  have hV := hP.isOpen_right i
  have hUV := hP.disjoint i
  have hn : H.genus + L.genus = (gluedBased L H).d := add_comm H.genus L.genus
  have hupV : circleSet (cappedBased L H i).upper ⊆ V i :=
    (iUnion_subset fun k => (upper_subset_cores L H i).1 k).trans
      ((hP.rightCore_subset i).trans (hP.right_subset i))
  have hintU : interior (leftCore L H) ⊆ U i :=
    interior_subset.trans ((hP.leftCore_subset i).trans (hP.left_subset i))
  have hintV : interior (rightCore L H) ⊆ V i :=
    interior_subset.trans ((hP.rightCore_subset i).trans (hP.right_subset i))
  have hθR : SymmetricProductSpace.mk (cappedSelect θ i) ∈
      torus (range ∘ cappedSelect b i) ∩ torus (range ∘ cappedSelect b' i) :=
    ⟨⟨_, fun k => (hd.theta_mem _).1, rfl⟩, ⟨_, fun k => (hd.theta_mem _).2, rfl⟩⟩
  have hθL : SymmetricProductSpace.mk (leftSelect θ i) ∈
      torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftSelect b' i) :=
    ⟨⟨_, fun k => (hd.theta_mem _).1, rfl⟩, ⟨_, fun k => (hd.theta_mem _).2, rfl⟩⟩
  have hθV : ∀ a ∈ points (SymmetricProductSpace.mk (cappedSelect θ i)), a ∈ V i := fun a ha => by
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact hP.right_subset i (hP.capped_inter i ⟨mem_iUnion.2 ⟨k, (hd.theta_mem _).1⟩,
      mem_iUnion.2 ⟨k, (hd.theta_mem _).2⟩⟩)
  have hSU : ∀ {f : Fin L.genus → GluedSurface L H}, (∀ l, f l ∈ S l) → ∀ l, f l ∈ U i :=
    fun hf l => hP.left_subset i (hSK l (hf l))
  have hmkU : ∀ {f : Fin L.genus → GluedSurface L H}, (∀ l, f l ∈ S l) →
      ∀ a ∈ points (SymmetricProductSpace.mk f), a ∈ U i := fun hf a ha => by
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact hSU hf k
  have hyR : (r p.1.2).2 ∈
      torus (range ∘ cappedSelect b' i) ∩ torus (range ∘ (cappedBased L H i).upper) :=
    hi ▸ hd.source_mem p.1.2
  have hyRV : ∀ a ∈ points (r p.1.2).2, a ∈ V i :=
    fun a ha => hupV (mem_of_mem_torus subset_rfl hyR.2 a ha)
  -- the marks of the block
  have hmem : ∀ q ∈ range w ∪ (Q₁ ∪ O), ∃ o, wb o = q := fun q hq => by rwa [← hwb] at hq
  have hwsub : ∀ o, ∃ o', wb o' = w o := fun o => hmem _ (Or.inl (mem_range_self o))
  have hwoff : ∀ o, wb o ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper :=
    fun o => by
      rcases (hwb ▸ mem_range_self o : wb o ∈ range w ∪ (Q₁ ∪ O)) with ⟨o', ho⟩ | hq
      exacts [ho ▸ (hwout o').2, disjoint_left.1 hoff hq]
  have hside : ∀ o, wb o ∉ V i ∨ wb o ∈ range w := fun o => by
    rcases (hwb ▸ mem_range_self o : wb o ∈ range w ∪ (Q₁ ∪ O)) with hq | hq
    exacts [Or.inr hq, Or.inl fun hv => disjoint_left.1 hUV (hU hq) hv]
  have hdown : ∀ {a c : Fin 3} {g g' : h.glued.Generator a c} {φ : h.glued.DiscClass g g'},
      IsWFree (range ∘ h.glued.curve a) (range ∘ h.glued.curve c)
        (fun o => (id (wb o) : h.glued.Surface)) φ →
      IsWFree (range ∘ h.glued.curve a) (range ∘ h.glued.curve c)
        (fun o => (id (w o) : h.glued.Surface)) φ := fun hφ o n => by
    obtain ⟨o', ho'⟩ := hwsub o
    have h2 := hφ o' n
    simp only [ho'] at h2 ⊢
    exact h2
  -- discs that vanish at the block and at regions outside the places are constant on the left
  have hrz : ∀ (k : Fin 3) {X X' : Fin L.genus → Circle → GluedSurface L H},
      (X, X') = (![(leftSelect b i, leftSelect b' i), (leftSelect b' i, leftUpper L H),
        (leftSelect b i, leftUpper L H)] k : (Fin L.genus → Circle → GluedSurface L H) × _) →
      CurveFamily.IsCurveFamily X → CurveFamily.IsCurveFamily X' →
      circleSet X ⊆ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
      circleSet X' ⊆ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
      ∀ {g g' : SymmetricProductSpace (GluedSurface L H) L.genus}
        {φ : WhitneyClass (torus (range ∘ X)) (torus (range ∘ X')) g g'},
      g ∈ torus (range ∘ X) ∩ torus (range ∘ X') → g' ∈ torus (range ∘ X) ∩ torus (range ∘ X') →
      (∀ o, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ X) (range ∘ X') (wb o) φ 0) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ X)) (torus (range ∘ X')) g g' φ, g = g' := by
    intro k X X' hk hX hX' hXC hX'C g g' φ hg hg' h0 u hu
    refine eq_of_forall_eq hu (hrigid k X X' hk g g' hg hg' φ (fun q hq hqoff => ?_) u hu)
    rcases hq with hq | hq
    · obtain ⟨o, rfl⟩ := hmem q (Or.inr (Or.inr hq))
      exact h0 o
    · obtain ⟨o', ho'⟩ := hmeet q hq hqoff
      obtain ⟨o, hwo⟩ := hwsub o'
      exact multiplicity_zero_of_region hX hX' hXC hX'C ho' hqoff (hwo ▸ h0 o)
  -- the split of the glued tori
  have hperm : ∀ c : Fin (L.genus + H.genus) → Circle → GluedSurface L H,
      ∃ σ' : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
        ∀ o, range (c o) = range (Fin.append (cappedSelect c i) (leftSelect c i) (σ' o)) :=
    fun c => (exists_perm_select c i).imp fun σ' hσ' o => congrArg range (hσ' o)
  have hA := hperm b
  have hB := hperm b'
  have hC : ∃ σ' : Fin (gluedBased L H).d ≃ Fin (H.genus + L.genus),
      ∀ o, range ((gluedBased L H).upper o) =
        range (Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ) (σ' o)) := by
    refine ⟨(pieceUpper L H).symm.trans ((Equiv.sumComm _ _).trans
      (((Equiv.refl _).sumCongr σ.symm).trans finSumFinEquiv)), fun o => congrArg range ?_⟩
    obtain ⟨x, rfl⟩ := (pieceUpper L H).surjective o
    rw [upper_pieceUpper]
    erw [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases x <;> simp [leftUpper] <;> rfl
  let Start : h.glued.Generator 0 1 → h.glued.Generator 1 2 → Prop := fun x y =>
    (∃ xR, xR ∈ torus (range ∘ cappedSelect b i) ∩ torus (range ∘ cappedSelect b' i) ∧
      (∀ a ∈ points xR, a ∈ V i) ∧
      x.1 = pieceGlue xR (SymmetricProductSpace.mk (leftSelect θ i))) ∧
    ∃ yR, yR ∈ torus (range ∘ cappedSelect b' i) ∩ torus (range ∘ (cappedBased L H i).upper) ∧
      (∀ a ∈ points yR, a ∈ V i) ∧ y.1 = pieceGlue yR (SymmetricProductSpace.mk yL)
  let Top : h.glued.Generator 0 1 → Prop := fun x => x.1 = SymmetricProductSpace.mk θ
  -- the discs
  have hd₁ : ∀ (g g' : h.glued.Generator 0 1) (φ : h.glued.DiscClass g g'),
      IsWFree (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (fun o => (id (wb o) : h.glued.Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 0)
        (torus (range ∘ h.glued.curve 0)) (torus (range ∘ h.glued.curve 1)) g.1 g'.1 φ,
      (∃ z z', u z ≠ u z') →
      ∃ ν, 0 ≤ ν ∧ (Top g → 1 ≤ ν) ∧
        IsMaslovIndex (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1) φ ν := by
    intro g g' φ hφ u hu hne
    rw [hP₀] at hu
    obtain ⟨o, ho⟩ := hbase
    obtain ⟨o', ho'⟩ := hwsub o
    refine hd.glued_index g g' φ (isWFree_of_zero (S := (gluedBased L H).Surface)
      (fun m => ⟨h.fst.w_notMem m, h.snd.w_notMem m⟩) fun m => ?_) u hu hne
    show HasClassMultiplicity _ _ _ (gluedBasepoint L H) φ 0
    rw [← ho, ← ho']
    exact (hφ o' 0).2 rfl
  have hd₂ : ∀ (g g' : h.glued.Generator 1 2) (φ : h.glued.DiscClass g g'),
      IsWFree (range ∘ h.glued.curve 1) (range ∘ h.glued.curve 2)
        (fun o => (id (wb o) : h.glued.Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 1)
        (torus (range ∘ h.glued.curve 1)) (torus (range ∘ h.glued.curve 2)) g.1 g'.1 φ,
      (∃ z z', u z ≠ u z') →
      ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ h.glued.curve 1) (range ∘ h.glued.curve 2) φ ν := by
    intro g g' φ hφ u hu hne
    obtain ⟨j, gR, gL, hgR, hgL, hgRi, hgLi, hg⟩ := hd.split b' (by simp) g.1 g.2
    obtain ⟨-, -, -, -, μ, -, -, -, -, -, -, hμ, -, -, h1, -⟩ :=
      hdisc₁ j gR gL g.1 g'.1 φ hgR hgL (fun a ha => hintV (hgRi a ha))
        (fun a ha => hintU (hgLi a ha)) hg g.2 g'.2 (hdown hφ) u hu hne
    exact ⟨μ, h1, hμ⟩
  have hd₃ : ∀ (g g' : h.glued.Generator 0 2) (φ : h.glued.DiscClass g g'),
      IsWFree (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 2)
        (fun o => (id (wb o) : h.glued.Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 2)
        (torus (range ∘ h.glued.curve 0)) (torus (range ∘ h.glued.curve 2)) g.1 g'.1 φ,
      (∃ z z', u z ≠ u z') →
      ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 2) φ ν := by
    intro g g' φ hφ u hu hne
    obtain ⟨j, gR, gL, hgR, hgL, hgRi, hgLi, hg⟩ := hd.split b (by simp) g.1 g.2
    obtain ⟨-, -, -, -, μ, -, -, -, -, -, -, hμ, -, -, h1, -⟩ :=
      hdisc₂ j gR gL g.1 g'.1 φ hgR hgL (fun a ha => hintV (hgRi a ha))
        (fun a ha => hintU (hgLi a ha)) hg g.2 g'.2 (hdown hφ) u hu hne
    exact ⟨μ, h1, hμ⟩
  have hs₁ : ∀ (g g' : h.glued.Generator 0 1) (h0 : h.glued.Generator 1 2)
      (φ : h.glued.DiscClass g g'),
      IsWFree (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (fun o => (id (wb o) : h.glued.Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 0)
        (torus (range ∘ h.glued.curve 0)) (torus (range ∘ h.glued.curve 1)) g.1 g'.1 φ,
      (∃ z z', u z ≠ u z') → Start g h0 → Start g' h0 := by
    intro g g' h0 φ hφ u hu hne ⟨⟨gR, hgR, hgRV, hg⟩, hy⟩
    rw [hP₀] at hu
    obtain ⟨g'R, g'L, φL, hg'RV, hg'LU, hg', ⟨uL, huL⟩, -, hm⟩ :=
      exists_split_cornerDisc i hU' hV hUV h hbase hwout
        (fun p hp => eventually_mem_region hP hmeet hp) hn
        ((hP.inter_subset i).trans (union_subset_union (hP.left_subset i) (hP.right_subset i)))
        (hd.piece_index i) ⟨gR, hgR⟩ ⟨_, hθL⟩ g g' φ hgRV (hmkU hxS)
        (hg.trans (pieceGlue_eq hV _ _)) (hdown hφ) u hu hne
    have he' : SymmetricProductSpace.mk (leftSelect θ i) = g'L.1 :=
      hrz 0 rfl ((h.left i).isCurveFamily_curve 0) ((h.left i).isCurveFamily_curve 1)
        ((select_subset b i).2.1.trans (subset_union_left.trans subset_union_left))
        ((select_subset b' i).2.1.trans (subset_union_right.trans subset_union_left))
        hθL g'L.2 (fun o => hm (wb o) (hside o) (hwoff o) 0 ((hφ o 0).2 rfl)) uL huL
    exact ⟨⟨g'R.1, g'R.2, hg'RV, he' ▸ hg'.trans (pieceGlue_eq hV _ _).symm⟩, hy⟩
  have hs₂ : ∀ (g : h.glued.Generator 0 1) (h0 h1 : h.glued.Generator 1 2)
      (φ : h.glued.DiscClass h0 h1),
      IsWFree (range ∘ h.glued.curve 1) (range ∘ h.glued.curve 2)
        (fun o => (id (wb o) : h.glued.Surface)) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (P 1)
        (torus (range ∘ h.glued.curve 1)) (torus (range ∘ h.glued.curve 2)) h0.1 h1.1 φ,
      (∃ z z', u z ≠ u z') → Start g h0 → Start g h1 := by
    intro g h0 h1 φ hφ u hu hne ⟨hx0, gR, hgR, hgRV, hg⟩
    obtain ⟨g'R, g'L, φL, ν, μ, hg'R, hg'L, hg'RV, -, hg', ⟨uL, huL⟩, -, -, -, -, hm⟩ :=
      hdisc₁ i gR _ h0.1 h1.1 φ hgR hyL hgRV (hmkU hyS) hg h0.2 h1.2 (hdown hφ) u hu hne
    have he' : SymmetricProductSpace.mk yL = g'L :=
      hrz 1 rfl ((h.left i).isCurveFamily_curve 1) ((h.left i).isCurveFamily_curve 2)
        ((select_subset b' i).2.1.trans (subset_union_right.trans subset_union_left))
        ((select_subset b i).2.2.1.trans subset_union_right)
        hyL hg'L (fun o => hm (wb o) (hside o)
          (fun hh => hwoff o (hh.imp (fun hh => Or.inr hh) id)) 0 ((hφ o 0).2 rfl)) uL huL
    exact ⟨hx0, g'R, hg'R, hg'RV, he' ▸ hg'⟩
  have hreg : ∀ (x : h.glued.Generator 0 1) (y : h.glued.Generator 1 2)
      (v : h.glued.Generator 0 2) (c : h.glued.TriClass x y v) (μ : ℤ), Start x y → μ ≤ 0 →
      IsWFreeTriangle (fun o => (id (wb o) : h.glued.Surface)) c →
      IsTriangleIndex (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (range ∘ h.glued.curve 2) c μ →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) F₀ c,
        IsRegularTriangle 4 F₀ (torus (range ∘ h.glued.curve 0))
          (torus (range ∘ h.glued.curve 1)) (torus (range ∘ h.glued.curve 2)) x.1 y.1 v.1 u := by
    rintro x y v c μ ⟨⟨xR, hxR, hxRV, hx⟩, yR, hyR', hyRV', hy⟩ hμ0 hc hμ u hu
    exact IsTriangleBlock.isRegularTriangle_of_start (DR := h.piece i) (D := h.glued) ΔR
      (by decide) (by decide) (by decide) hPR hKR Δ (by decide) (by decide) (by decide) hPΔ hF₀
      (iR := 0) (jR := 1) (lR := 2) (i := 0) (j := 1) (l := 2)
      hblk (p := 4) (by norm_num) (by norm_num) hn hA hB hC hF₀J
      (fun x y v c μ _ _ _ u hu => hregR _ _ _ c u hu)
      (xR := ⟨xR, hxR⟩) (yR := ⟨yR, hyR'⟩) hxRV hyRV' (hx.trans (pieceGlue_eq hV _ _))
      (hy.trans (pieceGlue_eq hV _ _)) hc hμ0 hμ hu
  -- the triangles avoid the marks
  let End : h.glued.Generator 0 1 → h.glued.Generator 1 2 → h.glued.Generator 0 2 → Prop :=
    fun _ y v => y.1 = (e p).1 ∧ ∃ q, v.1 = (e' q).1
  have hfree : ∀ᶠ n in atTop, ∀ (x : h.glued.Generator 0 1) (y : h.glued.Generator 1 2)
      (v : h.glued.Generator 0 2) (c : h.glued.TriClass x y v), Start x y → Top x → End x y v →
      IsWFreeTriangle h.glued.w c →
      IsTriangleIndex (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (range ∘ h.glued.curve 2) c 0 →
      (triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) (F n) c).Nonempty →
      IsWFreeTriangle (fun o => (id (wb o) : h.glued.Surface)) c := by
    filter_upwards [eventually_forall_multiplicity_eq_zero_lower hd hP hyR hyL (hSU hxS)
      (hSU hyS) hbase hwout hmeet hwb hU hoff
      (fun vL χ ν hν hν0 hpos hzero q hq => htests vL χ ν hν hν0
        (fun a ha => hpos a (Or.inr ha)) hzero q (hU hq)
        (fun l hl => disjoint_left.1 (hS l) hl hq) (disjoint_left.1 hoff hq))
      Δ hP₀ hPΔ hF₀ (hdisc₁ i) (hdisc₂ i) htri hJ hF hFlim]
      with n hn' x y v c _ hx ⟨hy, q, hv⟩ hc hμ hne
    obtain ⟨u, hu⟩ := id hne
    obtain ⟨f, hf, hfw, hnn, hfm⟩ :=
      FarFloer.Based.HS.exists_nonneg_domain_of_mem_moduli Δ (hF n) hc hu
    rw [show x.1 = SymmetricProductSpace.mk θ from hx, hv] at hf
    obtain ⟨-, hout⟩ := hd.threshold ⟨y.1, y.2⟩ q f hf
      (fun a ha => hnn a ⟨⟨trivial, fun h => ha (Or.inl h)⟩, fun h => ha (Or.inr h)⟩)
      (hfw _ ⟨⟨0, Nat.one_pos⟩, rfl⟩)
    have hout' := hout p (Subtype.ext hy)
    rw [hi] at hout'
    have hcw : IsWFreeTriangle (fun o => (id (w o) : h.glued.Surface)) c := fun o k => by
      have hf0 := hout' (w o) (fun hh => (hwout o).1
        (hh.imp (fun h => hP.left_subset i h) fun h => hP.right_subset i h)) (hwout o).2
      refine (hfm (w o) (fun h => (hwout o).2 (Or.inl (Or.inl h)))
        (fun h => (hwout o).2 (Or.inl (Or.inr h))) (fun h => (hwout o).2 (Or.inr h)) k).trans ?_
      rw [hf0]
    have hall : ∀ o, IsTriangleMultiplicity (id (wb o) : h.glued.Surface) c 0 := fun o => by
      rcases (hwb ▸ mem_range_self o : wb o ∈ range w ∪ (Q₁ ∪ O)) with ⟨o', ho⟩ | hq
      · exact ho ▸ (hcw o' 0).2 rfl
      · exact hn' x y v c hx (hy.trans hep) hcw hμ hne _ hq
    exact fun o k => ⟨fun hk => (existsUnique_isTriangleMultiplicity
      (h.glued.notMem_circle (notMem_familySet (h := h) (hwoff o) i).1 0)
      (h.glued.notMem_circle (notMem_familySet (h := h) (hwoff o) i).1 1)
      (h.glued.notMem_circle (notMem_familySet (h := h) (hwoff o) i).1 2) c).unique hk (hall o),
      fun hk => hk ▸ hall o⟩
  filter_upwards [eventually_ncard_rigidTriangles_eq_of_ends (p := 4) Δ (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) hd.admissible
    (fun o => (notMem_familySet (h := h) (hwoff o) i).1)
    (by
      rintro _ ⟨o, rfl⟩
      obtain ⟨o', ho'⟩ := hbase
      obtain ⟨o'', ho''⟩ := hwsub o'
      exact ⟨o'', ho''.trans ho'⟩)
    hPΔ hF₀ hd₂ hd₃ hs₁ hs₂ hreg hJ hF hFlim (hJlim 1) hd₁ hfree]
    with n hn' q j gR gL hgR hgL hgLi hq
  have hθ : SymmetricProductSpace.mk θ ∈ torus (range ∘ b) ∩ torus (range ∘ b') :=
    ⟨⟨θ, fun k => (hd.theta_mem k).1, rfl⟩, ⟨θ, fun k => (hd.theta_mem k).2, rfl⟩⟩
  have hcount := hn' ⟨_, hθ⟩ ⟨(e p).1, (e p).2⟩ ⟨(e' q).1, (e' q).2⟩
    ⟨⟨_, hθR, hθV, (pieceGlue_select θ i).symm⟩, _, hyR, hyRV, hep⟩ rfl ⟨rfl, q, rfl⟩
  dsimp only at hcount
  erw [hcount]
  rw [hep, ← pieceGlue_select θ i, hF₀J, pieceGlue_eq hV, pieceGlue_eq hV]
  have hgRV : ∀ a ∈ points gR, a ∈ V i := fun a ha =>
    hP.right_subset i (hP.rightCore_subset i ((iUnion_subset fun k =>
      (upper_subset_cores L H j).1 k) (mem_of_mem_torus subset_rfl hgR.2 a ha)))
  refine ⟨fun ⟨hji, hgL'⟩ => ?_, fun hnot => ?_⟩
  · subst hji hgL'
    rw [hq, pieceGlue_eq hV]
    refine (hblk.ncard_rigidTriangles_castTuple hn hA hB hC hθV hyRV hgRV).trans
      (congrArg Set.ncard (FloerTheory.BorderedUniqueness.rigidTriangles_eq_of_free
        (D := h.piece j) (i := 0) (j := 1) (l := 2) (w := wR)
        (x := ⟨_, hθR⟩) (y := ⟨_, hyR⟩) (v := ⟨gR, hgR⟩)
        (by rintro _ ⟨o, rfl⟩; exact hwR) fun c hc _ ⟨u, hu⟩ o k => ?_).symm)
    obtain ⟨f, hf, hfw, hnn, hfm⟩ :=
      FarFloer.Based.HS.exists_nonneg_domain_of_mem_moduli ΔR hKR hc hu
    have hf0 := hd.piece_free j _ _ f hyR.2 hgR.2 hf (hfw _ ⟨⟨0, Nat.one_pos⟩, rfl⟩)
      (fun a ha => hnn a ⟨⟨trivial, fun h => ha (Or.inl h)⟩, fun h => ha (Or.inr h)⟩)
      (wR o) (fun hh => (hwRoff o).1 (hP.right_subset j hh)) (hwRoff o).2
    refine (hfm (wR o) (fun h => (hwRoff o).2 (Or.inl (Or.inl h)))
      (fun h => (hwRoff o).2 (Or.inl (Or.inr h))) (fun h => (hwRoff o).2 (Or.inr h)) k).trans ?_
    rw [hf0]
  · refine (congrArg Set.ncard (Set.not_nonempty_iff_eq_empty.1 fun hne => hnot ?_)).trans
      (Set.ncard_empty _)
    obtain ⟨vR, hvR, hvRV, hv⟩ := hblk.exists_eq_of_rigid hn hA hB hC hθV hyRV hne
    rw [hq] at hv
    replace hv := hv.trans (pieceGlue_eq hV _ _).symm
    obtain ⟨hR', hL'⟩ := eq_of_pieceGlue_eq hV hUV.symm hgRV (fun a ha => hintU (hgLi a ha))
      hvRV (hmkU hvS) hv
    exact ⟨eq_of_mem_cappedSelect h.fst.disjoint hvR.1 (hR' ▸ hgR.1), hL'⟩

end FloerTheory.BorderedUniqueness.Lower

end
