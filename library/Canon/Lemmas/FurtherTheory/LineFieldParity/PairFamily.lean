/-
Continuous families of unordered pairs of distinct points.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Sym.Sym2
import Mathlib.Topology.Homotopy.Lifting

/-!
# Families of pairs

A family of unordered pairs that are locally two distinct continuous points is a double cover: a
continuous choice of a point of each pair exists over convex sets for each start, and on connected
sets two choices agree everywhere or nowhere.

## Main definitions and results

* `LineFieldParity.IsPairFamilyOn`: the families.
* `LineFieldParity.IsPointOf`: continuous points of the pairs.
* `LineFieldParity.IsPairFamilyOn.exists_isPointOf`: points over convex sets.
* `LineFieldParity.IsPairFamilyOn.eqOn`: uniqueness on preconnected sets.
-/

open Set Topology

namespace LineFieldParity

variable {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]

/-- Over the set `s` the pairs `Q` are near each point two distinct continuous points. -/
def IsPairFamilyOn (Q : Y → Sym2 E) (s : Set Y) : Prop :=
  ∀ y ∈ s, ∃ N ∈ 𝓝[s] y, ∃ a b : Y → E, ContinuousOn a N ∧ ContinuousOn b N ∧
    ∀ z ∈ N, Q z = s(a z, b z) ∧ a z ≠ b z

/-- The map `a` is a continuous point of the pairs `Q` over the set `s`. -/
def IsPointOf (Q : Y → Sym2 E) (s : Set Y) (a : Y → E) : Prop :=
  ContinuousOn a s ∧ ∀ y ∈ s, a y ∈ Q y

variable {Q : Y → Sym2 E} {s t : Set Y}

theorem IsPointOf.mono {a : Y → E} (h : IsPointOf Q t a) (hst : s ⊆ t) : IsPointOf Q s a :=
  ⟨h.1.mono hst, fun y hy => h.2 y (hst hy)⟩

/-- Pull-backs along continuous maps. -/
theorem IsPairFamilyOn.comp {X : Type*} [TopologicalSpace X] (hQ : IsPairFamilyOn Q s)
    {φ : X → Y} {t : Set X} (hφ : ContinuousOn φ t) (hts : MapsTo φ t s) :
    IsPairFamilyOn (fun x => Q (φ x)) t := by
  intro x hx
  obtain ⟨N, hN, a, b, ha, hb, hab⟩ := hQ (φ x) (hts hx)
  have hpre : φ ⁻¹' N ∈ 𝓝[t] x := (hφ x hx).tendsto_nhdsWithin hts hN
  exact ⟨φ ⁻¹' N ∩ t, Filter.inter_mem hpre self_mem_nhdsWithin, fun x => a (φ x),
    fun x => b (φ x), ha.comp (hφ.mono inter_subset_right) fun _ h => h.1,
    hb.comp (hφ.mono inter_subset_right) fun _ h => h.1, fun z hz => hab _ hz.1⟩

theorem IsPairFamilyOn.subtype (hQ : IsPairFamilyOn Q s) :
    IsPairFamilyOn (fun y : s => Q y) univ :=
  hQ.comp continuous_subtype_val.continuousOn fun y _ => y.2

theorem IsPointOf.continuous_lift {a : Y → E} (ha : IsPointOf Q s a) :
    Continuous fun y : s => (⟨(y, a y), ha.2 y y.2⟩ : {p : s × E // p.2 ∈ Q p.1}) :=
  (continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.1 ha.1)).subtype_mk _

theorem IsPairFamilyOn.mono (hQ : IsPairFamilyOn Q t) (hst : s ⊆ t) : IsPairFamilyOn Q s :=
  hQ.comp continuousOn_id hst

/-- A pair of the family has a second point. -/
theorem IsPairFamilyOn.exists_ne (hQ : IsPairFamilyOn Q s) {y : Y} (hy : y ∈ s) {e : E}
    (he : e ∈ Q y) : ∃ e' ∈ Q y, e' ≠ e := by
  obtain ⟨N, hN, a, b, -, -, hab⟩ := hQ y hy
  obtain ⟨h, hne⟩ := hab y (mem_of_mem_nhdsWithin hy hN)
  rw [h, Sym2.mem_iff] at he
  rcases he with rfl | rfl
  exacts [⟨b y, by simp [h], hne.symm⟩, ⟨a y, by simp [h], hne⟩]

omit [TopologicalSpace E] in
/-- Two points of a pair that both differ from a third are equal. -/
theorem eq_of_ne_of_ne {p : Sym2 E} {x y z : E} (hx : x ∈ p) (hy : y ∈ p) (hz : z ∈ p)
    (hxz : x ≠ z) (hyz : y ≠ z) : x = y := by
  induction p with | _ a b
  simp only [Sym2.mem_iff] at hx hy hz
  grind

variable [T2Space E]

/-- The points of the pairs form a double cover. -/
theorem isCoveringMap_of_isPairFamilyOn (hQ : IsPairFamilyOn Q univ) :
    IsCoveringMap fun p : {p : Y × E // p.2 ∈ Q p.1} => p.1.1 := by
  classical
  intro y
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool) ⟨inferInstance, ?_⟩
  obtain ⟨N, hN, a, b, ha, hb, hab⟩ := hQ y (mem_univ y)
  rw [nhdsWithin_univ] at hN
  obtain ⟨U, hUN, hU, hyU⟩ := mem_nhds_iff.1 hN
  have hfst : Continuous fun p : {p : Y × E // p.2 ∈ Q p.1} => p.1.1 := by fun_prop
  have hor : ∀ p : {p : Y × E // p.2 ∈ Q p.1}, p.1.1 ∈ U → p.1.2 = a p.1.1 ∨ p.1.2 = b p.1.1 :=
    fun p hp => by
      have h := p.2
      rwa [(hab _ (hUN hp)).1, Sym2.mem_iff] at h
  refine ⟨U, hyU, hU, hU.preimage hfst, ?_⟩
  let V := (fun p : {p : Y × E // p.2 ∈ Q p.1} => p.1.1) ⁻¹' U
  have hcl : ∀ c : Y → E, ContinuousOn c N → IsClosed {p : V | p.1.1.2 = c p.1.1.1} :=
    fun c hc => isClosed_eq (by fun_prop)
      (hc.comp_continuous (by fun_prop) fun p => hUN p.2)
  have hdec : Continuous fun p : V => decide (p.1.1.2 = a p.1.1.1) := by
    rw [continuous_bool_rng true]
    have e : (fun p : V => decide (p.1.1.2 = a p.1.1.1)) ⁻¹' {true} =
        {p : V | p.1.1.2 = a p.1.1.1} := by
      ext p; simp
    rw [e]
    refine ⟨hcl a ha, ?_⟩
    have e' : {p : V | p.1.1.2 = a p.1.1.1}ᶜ = {p : V | p.1.1.2 = b p.1.1.1} := by
      ext p
      have hne := (hab _ (hUN p.2)).2
      constructor
      · exact fun h => (hor p.1 p.2).resolve_left h
      · exact fun h h' => hne (h'.symm.trans h)
    exact isClosed_compl_iff.1 (e' ▸ hcl b hb)
  refine ⟨⟨⟨fun p => (⟨p.1.1.1, p.2⟩, decide (p.1.1.2 = a p.1.1.1)),
    fun q => ⟨⟨(q.1.1, if q.2 then a q.1.1 else b q.1.1), ?_⟩, q.1.2⟩, fun p => ?_,
    fun q => ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
  · show _ ∈ Q q.1.1
    rw [(hab _ (hUN q.1.2)).1, Sym2.mem_iff]
    split_ifs <;> simp
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    by_cases h : p.1.1.2 = a p.1.1.1
    · simp [h]
    · simpa [h] using ((hor p.1 p.2).resolve_left h).symm
  · obtain ⟨u, i⟩ := q
    have hne := (hab _ (hUN u.2)).2
    cases i <;> simp [hne.symm]
  · exact (by fun_prop : Continuous fun p : V => (⟨p.1.1.1, p.2⟩ : U)).prodMk hdec
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (by fun_prop : Continuous fun q : U × Bool => (q.1 : Y)).prodMk ?_
    have hc : ∀ i : Bool, Continuous fun u : U => if i then a u else b u := fun i => by
      cases i
      exacts [hb.comp_continuous continuous_subtype_val fun u => hUN u.2,
        ha.comp_continuous continuous_subtype_val fun u => hUN u.2]
    exact continuous_prod_of_discrete_right.2 hc

/-- On a preconnected set two continuous points of the pairs that agree once are equal. -/
theorem IsPairFamilyOn.eqOn (hQ : IsPairFamilyOn Q s) (hs : IsPreconnected s) {a b : Y → E}
    (ha : IsPointOf Q s a) (hb : IsPointOf Q s b) {y : Y} (hy : y ∈ s) (h : a y = b y) :
    EqOn a b s := by
  have cov := isCoveringMap_of_isPairFamilyOn hQ.subtype
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  intro z hz
  exact congrArg (fun p : {p : s × E // p.2 ∈ Q p.1} => p.1.2) <| congrFun
    (cov.eq_of_comp_eq ha.continuous_lift hb.continuous_lift rfl ⟨y, hy⟩
      (Subtype.ext (Prod.ext rfl h))) ⟨z, hz⟩

/-- Over a convex set there is a continuous point of the pairs for each start. -/
theorem IsPairFamilyOn.exists_isPointOf {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Y → Sym2 E} {s : Set Y} (hQ : IsPairFamilyOn Q s) (hs : Convex ℝ s) {y : Y} (hy : y ∈ s)
    {e : E} (he : e ∈ Q y) : ∃ a, IsPointOf Q s a ∧ a y = e := by
  classical
  have cov := isCoveringMap_of_isPairFamilyOn hQ.subtype
  have := hs.contractibleSpace ⟨y, hy⟩
  have := hs.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id s) ⟨y, hy⟩
    ⟨(⟨y, hy⟩, e), he⟩ rfl
  have h1 : ∀ z : s, (F z).1.1 = z := congrFun hF
  refine ⟨fun z => if h : z ∈ s then (F ⟨z, h⟩).1.2 else e, ⟨?_, fun z hz => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (by fun_prop : Continuous fun z : s => (F z).1.2).congr fun z => ?_
    simp
  · have h := (F ⟨z, hz⟩).2
    rw [h1] at h
    simpa [hz] using h
  · simp [hy, hF0]

end LineFieldParity
