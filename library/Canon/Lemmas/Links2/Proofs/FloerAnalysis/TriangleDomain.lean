/-
The functions that jump by the edges of a triangle are the domains of the classes of triangles.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns
import Canon.Published2.TriangleDomain

/-!
# Domains of Whitney triangles

The proofs describe the domain of a Whitney triangle with the vertices `x`, `y`, `v` by what it
looks like: a function on the surface that is constant on the regions of the three families of
curves and jumps across each family by the passages of an edge between its two vertices.  The domain
of a class of triangles is the function of its multiplicities at the points off the curves.  The
domain of every class has the shape that the proofs describe, and on a closed connected surface with
two or more curves in each family every function of this shape is the domain of a class.

## Main results

* `Published2.Links.TriangleDomain.isTriangleDomain`: domains of classes have the jumps of edges.
* `Published2.Links.TriangleDomain.isTriangleDomain_iff`: on closed connected surfaces there are
  no other functions with these jumps.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3

namespace Published2.Links.TriangleDomain

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {f g : S → ℤ}

omit [Nonempty S] in
/-- The jumps of an edge only see the values off the three families. -/
theorem hasEdgeJumps_congr (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hfg : ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → f p = g p)
    (h : HS.HasEdgeJumps f a (circleSet b ∪ circleSet c) x y) :
    HS.HasEdgeJumps g a (circleSet b ∪ circleSet c) x y := by
  obtain ⟨s, t, hs, ht, hj⟩ := h
  refine ⟨s, t, hs, ht, fun k θ hθ => ?_⟩
  have h1 := Stab.eventually_sidePoint_mem_offCurves ha hb (k := k) (θ := θ)
    fun j hj => hθ (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
  have h2 := Stab.eventually_sidePoint_mem_offCurves ha hc (k := k) (θ := θ)
    fun j hj => hθ (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
  filter_upwards [hj k θ hθ, h1, h2] with ε h h1 h2
  have hoff : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), p ∈ offCurves (range ∘ a) (range ∘ c) →
      f p = g p := fun p hp hp' => hfg p (fun h => hp (Or.inl h)) (fun h => hp (Or.inr h))
    fun h => hp' (Or.inr h)
  rwa [← hoff _ h1.1 h2.1, ← hoff _ h1.2 h2.2]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The points off the curves of three families. -/
theorem notMem_iUnion_iff {p : S} :
    (p ∉ ⋃ k, (range ∘ a) k ∪ (range ∘ b) k ∪ (range ∘ c) k) ↔
      p ∉ circleSet a ∧ p ∉ circleSet b ∧ p ∉ circleSet c := by
  simp only [circleSet, mem_iUnion, mem_union, Function.comp_apply, not_exists, not_or,
    forall_and, and_assoc]

/-- The domain of the class of a triangle is the function of its windings. -/
theorem isTriangleDomain_mk_iff
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u) :
    Published2.TriangleDomain.IsTriangleDomain (range ∘ a) (range ∘ b) (range ∘ c)
        (Quot.mk _ ⟨u, hu⟩) f ↔
      ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → HasWindingAt p u (f p) := by
  have key : ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → ∀ n,
      IsTriangleMultiplicity p (Quot.mk _ ⟨u, hu⟩ :
        TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) n ↔
        HasWindingAt p u n := fun p h₁ h₂ h₃ n =>
    isTriangleMultiplicity_mk_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      (fun k h => h₁ (mem_iUnion.2 ⟨k, h⟩)) (fun k h => h₂ (mem_iUnion.2 ⟨k, h⟩))
      (fun k h => h₃ (mem_iUnion.2 ⟨k, h⟩)) hu
  refine ⟨fun h p h₁ h₂ h₃ => (key p h₁ h₂ h₃ _).1
    ((h p (notMem_iUnion_iff.2 ⟨h₁, h₂, h₃⟩) _).2 rfl), fun h p hp n => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := notMem_iUnion_iff.1 hp
  rw [key p h₁ h₂ h₃]
  exact ⟨fun hn => hn.unique (h p h₁ h₂ h₃), fun hn => hn ▸ h p h₁ h₂ h₃⟩

/-- **The domain of a class of Whitney triangles** with the vertices `x`, `y`, `v` is constant on
the regions and jumps across the three families by the passages of the edges. -/
theorem isTriangleDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (hf : Published2.TriangleDomain.IsTriangleDomain (range ∘ a) (range ∘ b) (range ∘ c) ψ f) :
    HS.IsTriangleDomain a b c x y v f := by
  induction ψ using Quot.ind with | mk u => ?_
  obtain ⟨g, hg, hconst, h₁, h₂, h₃⟩ := HS.exists_isTriangleDomain ha hb hc u.2
  rw [isTriangleDomain_mk_iff u.2] at hf
  have hgf : ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → g p = f p :=
    fun p ha hb hc => (hg p ha hb hc).unique (hf p ha hb hc)
  refine ⟨fun p hp q hq => ?_, hasEdgeJumps_congr ha hb hc hgf h₁,
    hasEdgeJumps_congr hb ha hc (fun p hb ha hc => hgf p ha hb hc) h₂,
    hasEdgeJumps_congr hc ha hb (fun p hc ha hb => hgf p ha hb hc) h₃⟩
  have hoff : ∀ r ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, g r = f r :=
    fun r hr => hgf r (fun h => hr.1.2 (Or.inl h)) (fun h => hr.1.2 (Or.inr h)) hr.2
  rw [← hoff p hp, ← hoff q (connectedComponentIn_subset _ _ hq)]
  exact hconst p hp q hq

omit [Nonempty S] in
/-- On a closed connected surface, for three families of two or more curves that cross pairwise,
a function that is constant on the regions and jumps by the edges of a triangle belongs to a
Whitney triangle with the same vertices. -/
theorem exists_isWhitneyTriangle [CompactSpace S] [ConnectedSpace S] (hd : 2 ≤ d)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hbc : Crosses b c) (hac : Crosses a c) (hf : HS.IsTriangleDomain a b c x y v f) :
    ∃ u, IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u := by
  obtain ⟨hfc, ⟨sa, ta, hsa, hta, hja⟩, ⟨sb, tb, hsb, htb, hjb⟩, ⟨sc, tc, hsc, htc, hjc⟩⟩ := hf
  set C : Fin 3 → Fin d → Circle → S := ![a, b, c] with hCdef
  have hC : ∀ l, IsCurveFamily (C l) := fun l => by fin_cases l <;> assumption
  have hUeq : (⋃ l, circleSet (C l)) = circleSet a ∪ circleSet b ∪ circleSet c := by
    ext p
    simp only [hCdef, mem_iUnion, mem_union, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    simp [or_assoc]
  have hfin : ∀ l m, l ≠ m → (circleSet (C l) ∩ circleSet (C m)).Finite := by
    have e : ∀ {g g' : Fin d → Circle → S}, IsCurveFamily g → IsCurveFamily g' → Crosses g g' →
        (circleSet g ∩ circleSet g').Finite ∧ (circleSet g' ∩ circleSet g).Finite :=
      fun hg hg' h => ⟨finite_curves_inter hg hg' h, inter_comm _ _ ▸ finite_curves_inter hg hg' h⟩
    intro l m h
    fin_cases l <;> fin_cases m <;>
      first
        | exact absurd rfl h
        | exact (e ha hb hab).1
        | exact (e ha hb hab).2
        | exact (e hb hc hbc).1
        | exact (e hb hc hbc).2
        | exact (e ha hc hac).1
        | exact (e ha hc hac).2
  have hUset : (⋃ l, circleSet (C l))ᶜ = (univ \ (circleSet a ∪ circleSet b)) \ circleSet c := by
    rw [hUeq, sdiff_sdiff, ← compl_eq_univ_sdiff]
  have hjump : ∀ l k θ, (∀ m, m ≠ l → C l k (Circle.exp θ) ∉ circleSet (C m)) →
      HasJump f (C l k) θ
        (crossCount θ ((![sa, sb, sc] : Fin 3 → Fin d → ℝ) l k) (![ta, tb, tc] l k)) := by
    intro l k θ h
    fin_cases l
    · exact hja k θ fun h' => h'.elim (h 1 (by decide)) (h 2 (by decide))
    · exact hjb k θ fun h' => h'.elim (h 0 (by decide)) (h 2 (by decide))
    · exact hjc k θ fun h' => h'.elim (h 0 (by decide)) (h 1 (by decide))
  obtain ⟨o, ho⟩ : ∃ o : S, o ∉ ⋃ l, circleSet (C l) := by
    obtain ⟨θ, hθa, hθc⟩ := HS.exists_angle_notMem_two ha hb hc (Duality.crosses_symm hab) hbc
      ⟨0, by omega⟩
    obtain ⟨ε, h₁, h₂⟩ := ((Stab.eventually_sidePoint_mem_offCurves hb ha hθa).and
      (Stab.eventually_sidePoint_mem_offCurves hb hc hθc)).exists
    refine ⟨sidePoint (b ⟨0, by omega⟩) θ ε, fun h => ?_⟩
    rw [hUeq] at h
    exact h.elim (fun h => h.elim (fun h => h₁.1 (Or.inr h)) fun h => h₁.1 (Or.inl h))
      fun h => h₂.1 (Or.inr h)
  have hne : ∀ l k z, C l k z ≠ o := fun l k z e =>
    ho (mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨k, z, e⟩⟩)
  obtain ⟨u, hu, -⟩ := Translates.exists_isWhitneyTriangle_of_sum_eq_zero hd ha hb hc (hne 0)
    (hne 1) (hne 2) hsa hta hsb htb hsc htc fun G _ Θ hΘ => by
      have := Translates.sum_curvePath_eq_zero_of_families hC hfin hne (f := f)
        (fun p hp w hw => hfc p (hUset ▸ hp) w (hUset ▸ hw)) hjump hΘ
      rw [Fin.sum_univ_three] at this
      exact this
  exact ⟨u, hu⟩

/-- On a closed connected surface, for three families of two or more curves that cross pairwise, the
functions that are constant on the regions and jump by the edges of a triangle with the vertices
`x`, `y`, `v` are the domains of the classes of Whitney triangles with these vertices. -/
theorem isTriangleDomain_iff [CompactSpace S] [ConnectedSpace S] (hd : 2 ≤ d)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hbc : Crosses b c) (hac : Crosses a c) :
    HS.IsTriangleDomain a b c x y v f ↔
      ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v,
        Published2.TriangleDomain.IsTriangleDomain (range ∘ a) (range ∘ b) (range ∘ c) ψ f := by
  refine ⟨fun hf => ?_, fun ⟨ψ, hψ⟩ => isTriangleDomain ha hb hc hψ⟩
  obtain ⟨u, hu⟩ := exists_isWhitneyTriangle hd ha hb hc hab hbc hac hf
  obtain ⟨g, hg, hgc, g₁, g₂, g₃⟩ := HS.exists_isTriangleDomain ha hb hc hu
  obtain ⟨hfc, h₁, h₂, h₃⟩ := hf
  -- the two functions differ by a triply periodic domain and a constant
  obtain ⟨z⟩ := ‹Nonempty S›
  obtain ⟨ja, hja⟩ := FloerTheory.NegativeDefinite.exists_hasCircleJump_sub ha g₁ h₁ (f z - g z)
  obtain ⟨jb, hjb⟩ := FloerTheory.NegativeDefinite.exists_hasCircleJump_sub hb g₂ h₂ (f z - g z)
  obtain ⟨jc, hjc⟩ := FloerTheory.NegativeDefinite.exists_hasCircleJump_sub hc g₃ h₃ (f z - g z)
  have hoff : offTriple a b c = (univ \ (circleSet a ∪ circleSet b)) \ circleSet c := by
    rw [sdiff_sdiff, ← compl_eq_univ_sdiff]; rfl
  have hP : IsTriplyPeriodicDomain a b c z fun p => f p - g p - (f z - g z) :=
    ⟨ja, jb, jc, fun p hp q hq => by
      simp only [hfc p (hoff ▸ hp) q (hoff ▸ hq), hgc p (hoff ▸ hp) q (hoff ▸ hq)], sub_self _,
      hja, hjb, hjc⟩
  obtain ⟨ψ, K, hK⟩ := exists_isTranslatedBy hd ha hb hc hab hbc hac (Quot.mk _ ⟨u, hu⟩) hP
  -- a class of disks with a constant domain removes the constant
  obtain ⟨o, ho⟩ := nonempty_offCurves ha hb hab
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((chartAt ℂ o).open_target.mem_nhds (mem_chart_target ℂ o))
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) := by
    rw [← hu.1 ⟨-Complex.I, by simp⟩ rfl]
    exact ⟨hu.2.2.2.1 _ (by simp) (by simp), hu.2.2.2.2.1 _ (by simp) (by simp) (by simp)⟩
  obtain ⟨φ, hφ⟩ := exists_isDomain_const ha hb hab hd ho hε hball
    (fun G _ Θ hΘ => smallLoop_eq_zero hε hball hΘ) hx.1 hx.2 (f z - g z - K)
  refine ⟨spliceFirst φ ψ, fun p hp => ?_⟩
  obtain ⟨hpa, hpb, hpc⟩ := notMem_iUnion_iff.1 hp
  have hpa' : ∀ k, p ∉ (range ∘ a) k := fun k h => hpa (mem_iUnion.2 ⟨k, h⟩)
  have hpb' : ∀ k, p ∉ (range ∘ b) k := fun k h => hpb (mem_iUnion.2 ⟨k, h⟩)
  have hpc' : ∀ k, p ∉ (range ∘ c) k := fun k h => hpc (mem_iUnion.2 ⟨k, h⟩)
  obtain ⟨n, hn, hn'⟩ := hK p fun h => h.elim (fun h => h.elim hpa hpb) hpc
  have hw : HasWindingAt p u n := (isTriangleMultiplicity_mk_iff hpa' hpb' hpc' hu).1 hn
  have hgn : n = g p := hw.unique (hg p hpa hpb hpc)
  have h := isTriangleMultiplicity_spliceFirst hpa' hpb' hpc'
    ((hφ p (fun h => h.elim hpa hpb) _).2 rfl) hn'
  rw [hgn, show f z - g z - K + (g p + (f p - g p - (f z - g z)) + K) = f p by ring] at h
  exact fun m => ⟨fun hm => (existsUnique_isTriangleMultiplicity hpa' hpb' hpc' _).unique hm h,
    fun hm => hm ▸ h⟩

end Published2.Links.TriangleDomain
