import Canon.Lemmas.FloerAnalysis.HAT.CodeDomains
import Canon.Lemmas.FloerAnalysis.LINK.FreeClasses
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CountAtProduct

/-!
# Polygons as domains of classes of disks

The official polygons are domains of classes of Whitney disks. On most diagrams a function on the
regions that has the corners of two generators is such a domain; on a torus with one circle in each
family this takes an argument, in which the shape of the polygon is used.

## Main results

* `Published2.Links.HeegaardDiagram.exists_isDomain_of_polygon`: an embedded polygon between two
  generators is the domain of a class of disks.
-/

open Set Filter Metric Topology Function HeegaardFloer FloerAnalysis SymmetricProductSpace
open FloerAnalysis.Cells (cellPair)
open scoped Real

noncomputable section

namespace Published2.Links.HeegaardDiagram

variable {D : PointedDiagram} {x y : D.Generator} {f : D.Surface → ℤ}

/-- A function that is constant on the regions is constant near every point off the curves. -/
private theorem eventually_eq (hf : (cellPair D).IsRegionConstant f) {q : D.Surface}
    (hq : q ∉ BP.PairData.old (D := D)) : ∀ᶠ r in 𝓝 q, f r = f q := by
  have hoff : q ∈ (cellPair D).off := hq
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hopen : IsOpen (cellPair D).off := (cellPair D).isOpen_off
  filter_upwards [(hopen.connectedComponentIn).mem_nhds (mem_connectedComponentIn hoff)] with r hr
  exact hf q hoff r hr

/-- The corners of a function that is constant on the regions, read in the frames of the
crossings. -/
private theorem hasDefect (hf : (cellPair D).IsRegionConstant f)
    (hK : DomainBoundary.HasCorners (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper) f
      x.1 y.1) : (cellPair D).HasDefect x.1 y.1 f := fun p => by
  obtain ⟨Ψ, hΨ, hax, hsum⟩ := hK p p.2
  rw [CodeCells.alternatingSum_eq_dartValue hf p hΨ hax] at hsum
  linarith

/-- With one circle in each family a polygon has at most two corners. -/
private theorem ncard_isCorner_le (hd : D.d = 1) {e : ℂ → D.Surface}
    (he : (cellPair D).IsPolygonDisc f e) (hdef : (cellPair D).HasDefect x.1 y.1 f) :
    {p : (cellPair D).Crossing | (cellPair D).IsCorner f p}.ncard ≤ 2 := by
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 ((card_points x.1).trans hd)
  obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 ((card_points y.1).trans hd)
  rw [← ncard_image_of_injective _ Subtype.val_injective]
  refine (ncard_le_ncard (t := {a, b}) ?_ (toFinite _)).trans
    ((ncard_insert_le a {b}).trans (by rw [ncard_singleton]))
  rintro _ ⟨p, hp, rfl⟩
  have h := he.mem_iff_of_isCorner x.2.1 y.2.1 hdef hp
  rw [ha, hb, Multiset.mem_singleton, Multiset.mem_singleton] at h
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- On a torus with one circle in each family and one basepoint no disc is bounded by a circle of
the families. -/
private theorem exists_isCorner (hd : D.d = 1) (hg : D.genus ≠ 0) {e : ℂ → D.Surface}
    (he : (cellPair D).IsPolygonDisc f e) (hw : ∀ i, f (D.w i) = 0) :
    ∃ p, (cellPair D).IsCorner f p := by
  by_contra hno
  push Not at hno
  set P := cellPair D
  have hk : D.k = 1 := by have := D.d_add_one; have := D.genus_le_one hd; omega
  -- the boundary lies on one family
  obtain ⟨c, i, hside⟩ := he.exists_side (A := 0) (B := 2 * π) (by positivity)
    fun t _ ⟨p, hp, _⟩ => hno p hp
  have hfr : frontier (P.polygonSet f) ⊆ P.union c := by
    rw [← he.image_sphere]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, rfl⟩ := NICE.exists_circlePoint_eq 0 (mem_sphere_zero_iff_norm.1 hz)
    exact mem_iUnion.2 ⟨i, hside _ ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩⟩
  -- the complement of this family is connected
  have hcomp : ∀ q ∉ P.union c, ∃! m, D.w m ∈ connectedComponentIn (P.union c)ᶜ q := by
    cases c
    exacts [D.lower_component, D.upper_component]
  let m₀ : Fin D.k := ⟨0, by omega⟩
  have hm₀ : ∀ m : Fin D.k, m = m₀ := fun m => Fin.ext (by have := m.2; simp only [m₀]; omega)
  have hoff : ∀ m, D.w m ∈ P.off := fun m => D.w_notMem m
  have hU : IsPreconnected (P.union c)ᶜ :=
    isPreconnected_of_forall (D.w m₀) fun q hq => by
      obtain ⟨m, hm, -⟩ := hcomp q hq
      exact ⟨_, connectedComponentIn_subset _ _, hm₀ m ▸ hm, mem_connectedComponentIn hq,
        isPreconnected_connectedComponentIn⟩
  obtain ⟨q, hq, hq1⟩ : {q | q ∈ P.off ∧ f q = 1}.Nonempty := by
    rw [← closure_nonempty_iff]
    exact ⟨e 0, he.image_closedBall.subset (mem_image_of_mem e (mem_closedBall_self zero_le_one))⟩
  obtain ⟨r, -, hr, hr'⟩ := hU (interior (P.polygonSet f)) (P.polygonSet f)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl (fun r hr => by
      by_cases hrK : r ∈ P.polygonSet f
      · exact Or.inl (by_contra fun hi => hr (hfr ⟨subset_closure hrK, hi⟩))
      · exact Or.inr hrK)
    ⟨q, P.mem_off_iff.1 hq c, P.mem_interior_polygonSet he.const hq hq1⟩
    ⟨D.w m₀, P.mem_off_iff.1 (hoff m₀) c,
      P.notMem_polygonSet he.const (hoff m₀) (by rw [hw]; exact zero_ne_one)⟩
  exact hr' (interior_subset hr)

/-- **Polygons are domains of classes.** A function on the regions that has the corners of two
generators, vanishes at the base points and is an embedded polygon without points of the generators
inside is the domain of a class of disks between the generators. -/
theorem exists_isDomain_of_polygon {n : ℕ} (hf : (cellPair D).IsRegionConstant f)
    (hK : DomainBoundary.HasCorners (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper) f
      x.1 y.1) (hw : ∀ i, f (D.w i) = 0)
    (h01 : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0 ∨ f q = 1)
    (hΦ : Nonempty (↥(closure {q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) | f q = 1}) ≃ₜ
      closedBall (0 : ℂ) 1))
    (hcard : {q | IsCrossing (range ∘ D.lower) (range ∘ D.upper) q ∧
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f q = 1 / 4}.encard = (2 * n : ℕ))
    (h3 : ∀ q, IsCrossing (range ∘ D.lower) (range ∘ D.upper) q →
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f q ≠ 3 / 4)
    (hne : ∀ q, q ∈ points x.1 ∨ q ∈ points y.1 →
      q ∉ interior (closure {q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) | f q = 1})) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f := by
  set P := cellPair D
  by_cases hd : 2 ≤ D.d ∨ D.genus = 0
  · obtain ⟨φ, c, hφ, hc⟩ := Link.exists_class_of_hasCorners x y
      (fun q hq => eventually_eq hf hq) hK
    exact ⟨φ, hφ.congr fun q _ => by rw [hc hd]; exact sub_zero _⟩
  push Not at hd
  have hd1 : D.d = 1 := by have := D.d_pos; omega
  obtain ⟨C, e, he, hp, hn⟩ := P.exists_polygonDisc hf h01 hΦ hcard h3
  have hdef := hasDefect hf hK
  have h2 : {p : P.Crossing | P.IsCorner f p}.ncard ≤ 2 := ncard_isCorner_le hd1 he hdef
  have h0 : {p : P.Crossing | P.IsCorner f p}.ncard ≠ 0 := by
    obtain ⟨p, hp⟩ := exists_isCorner hd1 hd.2 he hw
    exact (ncard_pos (toFinite _)).2 ⟨p, hp⟩ |>.ne'
  have hn2 : {p : P.Crossing | P.IsCorner f p}.ncard = 2 := by omega
  obtain ⟨M, rfl⟩ := he.exists_bigonModel hp x.2 y.2 hdef hne hn2
  obtain ⟨u, hW, -, hdom, -⟩ := NICE.exists_singleton_bigon M
    (fun k => (isCompact_range (D.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    (fun k => (isCompact_range (D.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    D.lower_disjoint D.upper_disjoint P.dense_off
    (fun q hq hqe => he.eq_one_of_mem_image_ball hq (hp.image_ball ▸ hqe))
    (fun q hq hqe => he.eq_zero_of_notMem_image hq (hp.image_closedBall ▸ hqe))
  exact ⟨_, hdom⟩

end Published2.Links.HeegaardDiagram
