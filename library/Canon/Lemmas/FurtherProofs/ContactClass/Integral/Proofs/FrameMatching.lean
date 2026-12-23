/-
Lemmas only: matchings by thin triples keep the tuples that domains keep.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.FrameTuples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.MatchingMap
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TriangleMatching
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.DiscEntries
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.CyclicCounts

/-!
# Thin triples and kept tuples

Let domains beside the first family of a thin triple keep a set of tuples off a closed set that the
two other families avoid.  Triangles and discs off the basepoint lead from tuples of the set to such
tuples, and so do the triangles and the discs in the cyclic order.  If the domains of the triple
vanish at the corners of the set, then a partner lies in it just if the generator does, and the
members of a pair both lie in it or none does.  An example are the tuples without a point in each
window of a frame that the first family follows crosswise.

## Main definitions

* `FurtherProofs.ContactClass.IsFramedTriple D m Q Z Ψ`: frames that are followed crosswise.

## Main results

* `FurtherProofs.ContactClass.keepsMatching_of_keepsTuples`: the matching keeps the tuples.
* `FurtherProofs.ContactClass.keepsMatching_turned_of_keepsTuples`: so does the transposed one.
* `FurtherProofs.ContactClass.IsFramedTriple.keepsMatching_turned`: the tuples of a frame.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.Orientation FloerTheory
open FloerAnalysis.HS (IsTriangleMultiplicities HasEdgeJumps exists_isTriangleDomain
  exists_nonneg_domain_of_mem_triangleModuli)
open Complex (I)
open FarFloer.ContactIndependence (TriangleOrientation)
open FloerTheory.TriangleLevels (signedDiscs signedTriangles)
open Manifold3 (circleSet)
open RefinedNotions (KeepsTuples keepsTuples_compl_of_follows)
open FurtherProofs.FloerNaturality (swapGenerator)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {D : MultiDiagram 3} {κ : Type*} {Z Q K C : Set D.Surface}
  {Ψ : κ → OpenPartialHomeomorph D.Surface ℂ} {m : Fin D.k}
  {R : Set (SymmetricProductSpace D.Surface D.d)}

/-- The circles of a family make a closed set. -/
private theorem isClosed_circleSet (i : Fin 3) : IsClosed (circleSet (D.curve i)) :=
  isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed

/-- The points of a tuple in a torus lie on its circles. -/
private theorem mem_circleSet_of_mem_torus {i : Fin 3} {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve i)) {p : D.Surface} (hp : p ∈ SymmetricProductSpace.points x) :
    p ∈ circleSet (D.curve i) := by
  obtain ⟨P, hP, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
  exact mem_iUnion.2 ⟨k, hP k⟩

/-- The domain of a class of discs between two of the families, and its edges on either family. -/
private theorem isDomain_spec {a b : Fin 3} {f : D.Surface → ℤ}
    {x x' : SymmetricProductSpace D.Surface D.d} {φ : WhitneyClass (torus (range ∘ D.curve a))
    (torus (range ∘ D.curve b)) x x'} (hf : IsDomain (range ∘ D.curve a) (range ∘ D.curve b) φ f) :
    (∀ u ∈ (circleSet (D.curve a) ∪ circleSet (D.curve b))ᶜ,
      ∀ v ∈ connectedComponentIn (circleSet (D.curve a) ∪ circleSet (D.curve b))ᶜ u, f v = f u) ∧
    HasEdgeJumps f (D.curve a) (circleSet (D.curve b)) x x' ∧
    HasEdgeJumps f (D.curve b) (circleSet (D.curve a)) x' x := by
  have hcl : ∀ a k, IsClosed (range (D.curve a k)) := fun a k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hj, hj'⟩ :=
    exists_boundary_jumps (D.isCurveFamily_curve a) (D.isCurveFamily_curve b) hf
  exact ⟨fun u hu v hv => hf.eq_of_mem_connectedComponentIn (hcl a) (hcl b) hu hv,
    ⟨s, t, hs, ht, fun k θ hk => hj k θ fun j hj => hk (mem_iUnion.2 ⟨j, hj⟩)⟩,
    s', t', hs', ht', fun k θ hk => hj' k θ fun j hj => hk (mem_iUnion.2 ⟨j, hj⟩)⟩

private theorem regions_eq (a b c : Set D.Surface) : (univ \ (a ∪ b)) \ c = (a ∪ (b ∪ c))ᶜ := by
  rw [sdiff_sdiff, ← compl_eq_univ_sdiff, union_assoc]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {θ : D.Generator 1 2}
  {S : Set (D.Generator 0 1)} {S' : Set (D.Generator 0 2)} {E : Type*} {e : S ⊕ (E ⊕ E) ≃ S'}

/-- The points where the domains of a thin triple vanish lie off the curves. -/
private theorem notMem_circleSet (h : IsThinTriple Δ m θ e Q) {p : D.Surface} (hp : p ∈ Q)
    (a : Fin 3) : p ∉ circleSet (D.curve a) := fun hpa =>
  have ⟨k, hk⟩ := mem_iUnion.1 hpa
  h.notMem p hp a k hk

section Keep

variable (hR : KeepsTuples (D.curve 0) (D.w m) K C R)
  (hK : Disjoint K (circleSet (D.curve 1) ∪ circleSet (D.curve 2)))
include hR hK

/-- Partners lie both in the set or none does. -/
private theorem partner_iff (hC : C ⊆ Q) (h : IsThinTriple Δ m θ e Q) (x : S) :
    (e (.inl x)).1.1 ∈ R ↔ x.1.1 ∈ R := by
  obtain ⟨ψ, g, -, hg, hgQ⟩ := h.small_class x
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨g', hg', hdom⟩ := exists_isTriangleDomain (D.isCurveFamily_curve 0)
    (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2) hu
  have hconst := hdom.const
  rw [regions_eq] at hconst
  have hoff := fun p hp => notMem_circleSet h (p := p) hp
  refine hR.mem_iff ((isClosed_circleSet 1).union (isClosed_circleSet 2)) hK hconst
    (fun p hp => ?_) hdom.lower (fun p hp => .inl (mem_circleSet_of_mem_torus x.1.2.2 hp))
    fun p hp => .inr (mem_circleSet_of_mem_torus (e (.inl x)).1.2.2 hp)
  replace hp := hC hp
  exact ((hg' p (hoff p hp 0) (hoff p hp 1) (hoff p hp 2)).unique
    (hg.hasWindingAt p (h.notMem p hp 0) (h.notMem p hp 1) (h.notMem p hp 2))).trans (hgQ p hp)

/-- The members of a pair lie both in the set or none does. -/
private theorem pair_iff (hC : C ⊆ Q) (h : IsThinTriple Δ m θ e Q) (q : E) :
    (e (.inr (.inr q))).1.1 ∈ R ↔ (e (.inr (.inl q))).1.1 ∈ R := by
  obtain ⟨β, g, -, hg, hgQ⟩ := h.lens q
  obtain ⟨h1, h2, -⟩ := isDomain_spec hg
  exact hR.mem_iff (isClosed_circleSet 2) (hK.mono_right subset_union_right) h1
    (fun p hp => hgQ p (hC hp)) h2
    (fun p hp => mem_circleSet_of_mem_torus (e (.inr (.inl q))).1.2.2 hp)
    fun p hp => mem_circleSet_of_mem_torus (e (.inr (.inr q))).1.2.2 hp

/-- **The matching keeps the tuples** of the set. -/
theorem keepsMatching_of_keepsTuples (hC : C ⊆ Q) (h : IsThinTriple Δ m θ e Q)
    {L : Fin 3 → Fin 3 → D.PathOn} (hL : (Δ.pairData 0 2 (by decide)).IsPath (L 0 2))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 L 0 1 2 K)
    {𝒥ab 𝒥bc 𝒥ac : Set D.PathOn}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 2))}
    {𝒦 : Set D.FamilyOn} {G : Set (D.Generator 0 1)}
    (τ : TriangleOrientation oab obc oac (L 0 1) (L 1 2) (L 0 2) 𝒦 G) :
    KeepsMatching e (fun x y => signedDiscs oac (L 0 2) (D.w m) x.1 y.1)
      (fun x v => signedTriangles τ K (D.w m) x.1 θ v.1) {x | x.1.1 ∈ R} {y | y.1.1 ∈ R} := by
  have hw := fun a => notMem_circleSet h h.basepoint_mem a
  obtain ⟨-, T, -, hfam⟩ := hK
  refine ⟨fun x hx y hy => by_contra fun hne => hy ?_, fun x hx y hy => by_contra fun hne => hy ?_,
    fun x => (partner_iff hR ‹_› hC h x).1, fun q => (pair_iff hR ‹_› hC h q).1⟩
  · obtain ⟨t⟩ := TriangleLevels.nonempty_of_triangleWeightCount_ne_zero hne
    obtain ⟨g, hg, hg0, hgm⟩ := exists_nonneg_domain_of_mem_triangleModuli Δ hfam t.1.2.2
    have hconst := hg.const
    rw [regions_eq] at hg0 hconst
    exact hR.mem_of_nonneg ((isClosed_circleSet 1).union (isClosed_circleSet 2)) ‹_› hconst
      (fun u hu => hg0 u hu) ((hgm _ (hw 0) (hw 1) (hw 2) _).1 t.2).symm hg.lower
      (fun p hp => .inl (mem_circleSet_of_mem_torus x.1.2.2 hp))
      (fun p hp => .inr (mem_circleSet_of_mem_torus y.1.2.2 hp)) hx
  · obtain ⟨t⟩ := DiscLevels.nonempty_of_weightCount_ne_zero hne
    obtain ⟨g, hg, hg0⟩ := Surgery.exists_nonneg_isDomain_of_moduli Δ (by decide) hL ⟨_, t.1.2.2⟩
    obtain ⟨h1, h2, -⟩ := isDomain_spec hg
    exact hR.mem_of_nonneg (isClosed_circleSet 2) (Disjoint.mono_right subset_union_right ‹_›) h1
      hg0 ((hg _ (fun h => h.elim (hw 0) (hw 2)) _).1 t.2).symm h2
      (fun p hp => mem_circleSet_of_mem_torus x.1.2.2 hp)
      (fun p hp => mem_circleSet_of_mem_torus y.1.2.2 hp) hx

/-- **The transposed matching keeps the tuples** of the set. -/
theorem keepsMatching_turned_of_keepsTuples (hC : C ⊆ Q) (h : IsThinTriple Δ m θ e Q)
    {L : Fin 3 → Fin 3 → D.PathOn} (hL : (Δ.pairData 2 0 (by decide)).IsPath (L 2 0))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily 3 L 1 2 0 K) {𝒥ab 𝒥bc 𝒥ac : Set D.PathOn}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve 2)) (torus (range ∘ D.curve 0))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 0))}
    {𝒦 : Set D.FamilyOn} {G : Set (D.Generator 1 2)}
    (τ : TriangleOrientation oab obc oac (L 1 2) (L 2 0) (L 1 0) 𝒦 G) :
    KeepsMatching e
      (fun x y => signedDiscs obc (L 2 0) (D.w m) (swapGenerator y.1) (swapGenerator x.1))
      (fun x v => signedTriangles τ K (D.w m) θ (swapGenerator v.1) (swapGenerator x.1))
      {x | x.1.1 ∈ R} {y | y.1.1 ∈ R} := by
  have hw := fun a => notMem_circleSet h h.basepoint_mem a
  obtain ⟨-, T, -, hfam⟩ := hK
  refine ⟨fun x hx y hy => by_contra fun hne => hy ?_, fun x hx y hy => by_contra fun hne => hy ?_,
    fun x => (partner_iff hR ‹_› hC h x).1, fun q => (pair_iff hR ‹_› hC h q).1⟩
  · obtain ⟨t⟩ := TriangleLevels.nonempty_of_triangleWeightCount_ne_zero hne
    obtain ⟨g, hg, hg0, hgm⟩ := exists_nonneg_domain_of_mem_triangleModuli Δ hfam t.1.2.2
    have hconst := hg.const
    rw [regions_eq, union_comm (circleSet (D.curve 2)), union_left_comm] at hg0 hconst
    exact hR.mem_of_nonneg ((isClosed_circleSet 1).union (isClosed_circleSet 2)) ‹_› hconst
      (fun u hu => hg0 u hu) ((hgm _ (hw 1) (hw 2) (hw 0) _).1 t.2).symm hg.third
      (fun p hp => .inl (mem_circleSet_of_mem_torus x.1.2.2 hp))
      (fun p hp => .inr (mem_circleSet_of_mem_torus y.1.2.2 hp)) hx
  · obtain ⟨t⟩ := DiscLevels.nonempty_of_weightCount_ne_zero hne
    obtain ⟨g, hg, hg0⟩ := Surgery.exists_nonneg_isDomain_of_moduli Δ (by decide) hL ⟨_, t.1.2.2⟩
    obtain ⟨h1, -, h2⟩ := isDomain_spec hg
    rw [union_comm] at h1
    exact hR.mem_of_nonneg (isClosed_circleSet 2) (Disjoint.mono_right subset_union_right ‹_›) h1
      (fun u hu => hg0 u (union_comm _ _ ▸ hu))
      ((hg _ (fun h => h.elim (hw 2) (hw 0)) _).1 t.2).symm h2
      (fun p hp => mem_circleSet_of_mem_torus x.1.2.2 hp)
      (fun p hp => mem_circleSet_of_mem_torus y.1.2.2 hp) hx

end Keep

/-- **Framed triples.**  The first family follows the frame crosswise, the connected set of the
frame holds the basepoint, the two others avoid its tether, and the corners of the windows lie in
`Q`. -/
structure IsFramedTriple (D : MultiDiagram 3) (m : Fin D.k) (Q Z : Set D.Surface)
    (Ψ : κ → OpenPartialHomeomorph D.Surface ℂ) : Prop where
  isFrame : IsFrame Z Ψ
  basepoint_mem : D.w m ∈ Z
  follows : Follows Z Ψ I (circleSet (D.curve 0))
  disjoint : Disjoint (tether Z Ψ I) (circleSet (D.curve 1) ∪ circleSet (D.curve 2))
  corner_mem : ∀ j, ∀ ε : ℂ, ε ^ 4 = 1 → corner (Ψ j) ε ∈ Q

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A part of the windows makes a framed triple too. -/
theorem IsFramedTriple.comp (h : IsFramedTriple D m Q Z Ψ) {κ' : Type*} (i : κ' → κ) :
    IsFramedTriple D m Q Z (Ψ ∘ i) where
  isFrame := ⟨h.isFrame.isClosed, h.isFrame.isPathConnected, fun j => h.isFrame.isWindow (i j),
    fun j => h.isFrame.corner_mem (i j)⟩
  basepoint_mem := h.basepoint_mem
  follows := ⟨h.follows.disjoint, fun j => h.follows.exists_isGraphOn (i j)⟩
  disjoint := h.disjoint.mono_left fun _ hp => hp.imp_right fun ⟨j, hj⟩ => ⟨i j, hj⟩
  corner_mem j := h.corner_mem (i j)

/-- **The transposed matching keeps the generators** outside the set of those with a point in each
window. -/
theorem IsFramedTriple.keepsMatching_turned (hF : IsFramedTriple D m Q Z Ψ)
    (h : IsThinTriple Δ m θ e Q) {L : Fin 3 → Fin 3 → D.PathOn}
    (hL : (Δ.pairData 2 0 (by decide)).IsPath (L 2 0)) {K : D.FamilyOn}
    (hK : Δ.IsRegularFamily 3 L 1 2 0 K) {𝒥ab 𝒥bc 𝒥ac : Set D.PathOn}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 2))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve 2)) (torus (range ∘ D.curve 0))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve 1)) (torus (range ∘ D.curve 0))}
    {𝒦 : Set D.FamilyOn} {G : Set (D.Generator 1 2)}
    (τ : TriangleOrientation oab obc oac (L 1 2) (L 2 0) (L 1 0) 𝒦 G) :
    KeepsMatching e
      (fun x y => signedDiscs obc (L 2 0) (D.w m) (swapGenerator y.1) (swapGenerator x.1))
      (fun x v => signedTriangles τ K (D.w m) θ (swapGenerator v.1) (swapGenerator x.1))
      {x | MeetsSquares Ψ x.1.1}ᶜ {y | MeetsSquares Ψ y.1.1}ᶜ :=
  keepsMatching_turned_of_keepsTuples (keepsTuples_compl_of_follows hF.isFrame
    (D.isCurveFamily_curve 0) hF.follows hF.basepoint_mem) hF.disjoint
    (by rintro _ ⟨j, ε, hε, rfl⟩; exact hF.corner_mem j ε hε) h hL hK τ

end FurtherProofs.ContactClass

end
