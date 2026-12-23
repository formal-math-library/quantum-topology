import Canon.Lemmas.FareySet.Unicorn.Paths
import Canon.Lemmas.Links2.Proofs.FareySet.ArcClass

/-!
# The arc graph of a Farey set

The proofs describe the arcs of a punctured surface up to isotopy by their ends in the universal
cover: orbits of pairs of cusps.  This is a bijection, and an isomorphism of the arc graphs.

* `Published2.Links.FareySet.arcEquiv`: the bijection.
* `Published2.Links.FareySet.isLift_orbit`, `exists_isLine_of_isLift`: the lifts of an arc join the
  pairs of its orbit.
* `Published2.Links.FareySet.arcGraphIso`: the isomorphism of the arc graphs.
-/

namespace Published2.Links.FareySet

open Filter Topology Set _root_.FareySet Published2.ArcGraph Teichmuller

variable {S Sbar E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace E]
  {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {j : S → Sbar} {g₀ k : ℕ}
  {α β : ℝ → E} {s t : C × C}

/-- An ideal arc is a closed subset of the surface. -/
theorem isClosed_of_isIdealArc (hS : Surface.IsPuncturedSurface j g₀ k) {A : Set S}
    (hA : IsIdealArc j A) : IsClosed A := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  have hj := hS.2.1
  obtain ⟨P, Q, γ, hP, hQ, -, him, -⟩ := (Checks.isIdealArc_iff_exists_path hj.isEmbedding A).1 hA
  have e : A = j ⁻¹' range γ := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, -, hr⟩ := him.ge ⟨x, hx, rfl⟩
      exact ⟨r, hr⟩
    · rintro ⟨r, hr⟩
      have h0 : r ≠ 0 := fun h => hP ⟨x, by rw [← hr, h, γ.source]⟩
      have h1 : r ≠ 1 := fun h => hQ ⟨x, by rw [← hr, h, γ.target]⟩
      obtain ⟨y, hy, hxy⟩ := him.le ⟨r, ⟨unitInterval.pos_iff_ne_zero.2 h0,
        unitInterval.lt_one_iff_ne_one.2 h1⟩, rfl⟩
      rwa [← hj.injective (hxy.trans hr)]
  rw [e]
  exact (isCompact_range γ.continuous).isClosed.preimage hj.continuous

/-- The members of a class of ideal arcs are images of closed embeddings of the line. -/
theorem exists_isClosedEmbedding (hS : Surface.IsPuncturedSurface j g₀ k) (c : ArcClass j)
    {A : Set S} (hA : IsotopyClass.mk A = c.1) :
    ∃ a : ℝ → S, IsClosedEmbedding a ∧ range a = A := by
  obtain ⟨A₀, hA₀, hc⟩ := c.2
  obtain ⟨h, -, rfl⟩ := IsotopyClass.isotopicArcs_of_mk_eq (hc.trans hA.symm)
  have hcl := isClosed_of_isIdealArc hS hA₀
  obtain ⟨a, ha, rfl, -⟩ := hA₀
  exact ⟨h ∘ a, h.isClosedEmbedding.comp ⟨ha, hcl⟩, range_comp h a⟩

/-- The lifts of the members of a class of ideal arcs join different cusps. -/
theorem ne_of_mk_eq (hS : Surface.IsPuncturedSurface j g₀ k) (T : IdealTriangulation G p cusp ι)
    (c : ArcClass j) (hα : IsLine cusp α s) (ha : Function.Injective fun r => p (α r))
    (hc : IsotopyClass.mk (range fun r => p (α r)) = c.1) : s.1 ≠ s.2 := by
  obtain ⟨A, hA, hAc⟩ := c.2
  obtain ⟨a, hcl, rfl⟩ := exists_isClosedEmbedding hS c hAc
  obtain ⟨β, t, hβa, hβ⟩ := exists_isLine T hcl
  obtain rfl : (fun r => p (β r)) = a := funext hβa
  obtain ⟨g, hg⟩ := hβ.exists_samePair hS T hα hcl.injective ha
    (IsotopyClass.isotopicArcs_of_mk_eq (hAc.trans hc.symm))
  intro hs
  have ht := hβ.ne_of_isIdealArc hS T hcl.injective hA
  rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ht (h1.trans ((congrArg (g • ·) hs).trans h2.symm))
  · exact ht (h1.trans ((congrArg (g • ·) hs.symm).trans h2.symm))

/-- Every class of ideal arcs has an orbit of pairs of cusps. -/
theorem exists_orbit (hS : Surface.IsPuncturedSurface j g₀ k) (T : IdealTriangulation G p cusp ι)
    (c : ArcClass j) : ∃ (q : ArcOrbit C G) (α : ℝ → E) (s : C × C), IsLine cusp α s ∧
      (Function.Injective fun r => p (α r)) ∧
        IsotopyClass.mk (range fun r => p (α r)) = c.1 ∧ IsLift s q := by
  obtain ⟨A, hA, hAc⟩ := c.2
  obtain ⟨a, hcl, rfl⟩ := exists_isClosedEmbedding hS c hAc
  obtain ⟨α, s, hαa, hα⟩ := exists_isLine T hcl
  obtain rfl : (fun r => p (α r)) = a := funext hαa
  have hne := ne_of_mk_eq hS T c hα hcl.injective hAc
  exact ⟨ArcOrbit.mk _ (isInnerPair hS T hne) (hα.isSimplePair T hcl.injective hne), α, s, hα,
    hcl.injective, hAc, rfl⟩

/-- The orbit of the pairs of cusps that the lifts of an arc join. -/
noncomputable def orbit (hS : Surface.IsPuncturedSurface j g₀ k) (T : IdealTriangulation G p cusp ι)
    (c : ArcClass j) : ArcOrbit C G :=
  (exists_orbit hS T c).choose

/-- The cusps that a lift of a member of a class of ideal arcs joins belong to the orbit of the
class. -/
theorem isLift_orbit (hS : Surface.IsPuncturedSurface j g₀ k) (T : IdealTriangulation G p cusp ι)
    (c : ArcClass j) (hα : IsLine cusp α s) (ha : Function.Injective fun r => p (α r))
    (hc : IsotopyClass.mk (range fun r => p (α r)) = c.1) : IsLift s (orbit hS T c) := by
  obtain ⟨β, t, hβ, hb, hd, ht⟩ := (exists_orbit hS T c).choose_spec
  obtain ⟨g, hg⟩ := hα.exists_samePair hS T hβ ha hb
    (IsotopyClass.isotopicArcs_of_mk_eq (hc.trans hd.symm))
  exact (ht.smul g).congr hg

/-- Every member of a class of ideal arcs has a lift that joins the cusps of any given pair in the
orbit of the class, in the given order. -/
theorem exists_isLine_of_isLift (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (c : ArcClass j) {A : Set S}
    (hA : IsotopyClass.mk A = c.1) (hs : IsLift s (orbit hS T c)) :
    ∃ α : ℝ → E, IsLine cusp α s ∧ (Function.Injective fun r => p (α r)) ∧
      (range fun r => p (α r)) = A := by
  have hp := T.isQuotientCoveringMap
  obtain ⟨a, hcl, rfl⟩ := exists_isClosedEmbedding hS c hA
  obtain ⟨α, t, hαa, hα⟩ := exists_isLine T hcl
  obtain rfl : (fun r => p (α r)) = a := funext hαa
  obtain ⟨g, -, h⟩ := (isLift_orbit hS T c hα hcl.injective hA).exists_smul hs
  have hline := hα.smul T g
  have e : (fun r => p (g • α r)) = fun r => p (α r) := funext fun r => hp.map_smul g
  have hinj : Function.Injective fun r => p (g • α r) := e ▸ hcl.injective
  rcases h with rfl | rfl
  · exact ⟨_, hline, hinj, congrArg range e⟩
  · exact ⟨_, hline.reversed, hinj.comp neg_injective,
      ((Equiv.neg ℝ).surjective.range_comp fun r => p (g • α r)).trans (congrArg range e)⟩

/-- The orbits of pairs of cusps correspond to the classes of ideal arcs. -/
theorem bijective_orbit (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) : Function.Bijective (orbit hS T) := by
  have := T.isFareyAction
  constructor
  · intro c d hcd
    obtain ⟨s, hs⟩ := exists_isLift (orbit hS T c)
    obtain ⟨A, -, hA⟩ := c.2
    obtain ⟨B, -, hB⟩ := d.2
    obtain ⟨α, hα, ha, rfl⟩ := exists_isLine_of_isLift hS T c hA hs
    obtain ⟨β, hβ, hb, rfl⟩ := exists_isLine_of_isLift hS T d hB (hcd ▸ hs)
    refine Subtype.ext (hA.symm.trans (Eq.trans (Quot.sound ?_) hB))
    exact hα.isotopicArcs hS T (ne_of_mk_eq hS T c hα ha hA) hβ ha hb
  · intro q
    obtain ⟨s, hs⟩ := exists_isLift q
    obtain ⟨α, -, hα, -, ha, -, -, hI⟩ := exists_disjoint_lines hS T hs.isSimplePair
    exact ⟨⟨_, _, hI, rfl⟩, (isLift_orbit hS T _ hα ha rfl).eq hs⟩

/-- **Arcs as orbits.** The isotopy classes of the ideal arcs of a punctured surface correspond to
the orbits of simple pairs of cusps: to a class belong the pairs that are joined by lifts of its
members. -/
noncomputable def arcEquiv (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) : ArcClass j ≃ ArcOrbit C G :=
  Equiv.ofBijective (orbit hS T) (bijective_orbit hS T)

/-- Lines between a pair of cusps in the orbit of a class project to members of the class. -/
theorem mk_range_eq (hS : Surface.IsPuncturedSurface j g₀ k) (T : IdealTriangulation G p cusp ι)
    (c : ArcClass j) (hs : IsLift s (orbit hS T c)) (hα : IsLine cusp α s)
    (ha : Function.Injective fun r => p (α r)) :
    IsotopyClass.mk (range fun r => p (α r)) = c.1 := by
  obtain ⟨A, -, hA⟩ := c.2
  obtain ⟨β, hβ, hb, rfl⟩ := exists_isLine_of_isLift hS T c hA hs
  exact (Quot.sound (hα.isotopicArcs hS T (ne_of_mk_eq hS T c hβ hb hA) hβ ha hb)).trans hA

/-- Arcs of two classes have disjoint members exactly when their pairs of cusps miss each other. -/
theorem exists_disjoint_iff (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (c d : ArcClass j) (hs : IsLift s (orbit hS T c))
    (ht : IsLift t (orbit hS T d)) :
    (∃ A B : Set S, IsotopyClass.mk A = c.1 ∧ IsotopyClass.mk B = d.1 ∧ Disjoint A B) ↔
      Miss G s t := by
  have hp := T.isQuotientCoveringMap
  have := T.isFareyAction
  constructor
  · rintro ⟨A, B, hA, hB, hAB⟩ g hg
    obtain ⟨α, hα, -, rfl⟩ := exists_isLine_of_isLift hS T c hA hs
    obtain ⟨β, hβ, -, rfl⟩ := exists_isLine_of_isLift hS T d hB ht
    obtain ⟨x, y, hxy⟩ := hα.exists_eq_of_cr T (hβ.smul T g) hg
    exact disjoint_left.1 hAB ⟨x, rfl⟩ ⟨y, ((congrArg p hxy).trans (hp.map_smul g)).symm⟩
  · intro hm
    obtain ⟨α, β, h⟩ := exists_isTaut hS T hs.isSimplePair ht.isSimplePair
    refine ⟨_, _, mk_range_eq hS T c hs h.left h.injective_left,
      mk_range_eq hS T d ht h.right h.injective_right, disjoint_left.2 ?_⟩
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hy.symm
    exact hm g (h.cr g x y hg.symm)

/-- **The arc graph.** The correspondence between classes of ideal arcs and orbits of pairs of cusps
is an isomorphism from the arc graph of the surface to the arc graph of the Farey set. -/
noncomputable def arcGraphIso (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) :
    Published2.ArcGraph.arcGraph j ≃g _root_.FareySet.arcGraph G C where
  toEquiv := arcEquiv hS T
  map_rel_iff' {c d} := by
    have := T.isFareyAction
    obtain ⟨s, hs⟩ := exists_isLift (orbit hS T c)
    obtain ⟨t, ht⟩ := exists_isLift (orbit hS T d)
    refine and_congr (arcEquiv hS T).injective.ne_iff ?_
    rw [or_iff_left_of_imp ArcOrbit.Compatible.symm]
    exact (compatible_iff_miss hs ht).trans (exists_disjoint_iff hS T c d hs ht).symm

end Published2.Links.FareySet
