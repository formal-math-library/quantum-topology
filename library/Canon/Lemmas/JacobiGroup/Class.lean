/-
The class of a graph in the group of Jacobi diagrams, and the STU relation for it.
-/
import Canon.Lemmas.JacobiGroup.FreeArc
import Canon.Lemmas.JacobiGroup.Resolve

/-!
# Classes of graphs in the group of Jacobi diagrams

The class of a uni-trivalent graph in `A_k` is defined for every graph, as `0` for those that are no
generators. It does not depend on the names of the half-edges and satisfies the STU relation along
every arc that misses the other feet.

## Main definitions

* `UniTrivalentGraph.jacobiClass`: the class.

## Main results

* `UniTrivalentGraph.jacobiClass_eq_of_equiv`: graphs with the same edges, cyclic orders and feet
  have the same class.
* `UniTrivalentGraph.jacobiClass_eq_sub`: the STU relation.
-/

open Set unitInterval

namespace UniTrivalentGraph

section Strict

variable {α : Type*} {D D' : UniTrivalentGraph α}

/-- A map of half-edges that keeps the feet and along which neighbours stay connected carries
strictness over, if every half-edge is connected to one in its image. -/
theorem IsStrict.of_map (hD : D.IsStrict) (hrot : ∀ h, D'.rot h = h → D'.foot h ≠ none)
    (e : D.HalfEdge → D'.HalfEdge) (hfoot : ∀ h, D.foot h ≠ none → D'.foot (e h) ≠ none)
    (hstep : ∀ h, Relation.ReflTransGen (fun a b => b = D'.pair a ∨ b = D'.rot a) (e h)
        (e (D.pair h)) ∧
      Relation.ReflTransGen (fun a b => b = D'.pair a ∨ b = D'.rot a) (e h) (e (D.rot h)))
    (he : Function.Surjective e) : D'.IsStrict := by
  refine ⟨hrot, fun h => ?_⟩
  obtain ⟨h, rfl⟩ := he h
  obtain ⟨y, hy, hp⟩ := hD.2 h
  refine ⟨e y, hfoot y hy, ?_⟩
  clear hy
  induction hp with
  | refl => exact .refl
  | tail _ hbc ih =>
    rcases hbc with rfl | rfl
    · exact ih.trans (hstep _).1
    · exact ih.trans (hstep _).2

end Strict

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : LinkPattern 𝓜 M} {k : ℕ} {D D' : UniTrivalentGraph P.Source}

open Classical in
/-- The class of a graph in `A_k`; it is `0` for a graph that is no generator. -/
noncomputable def jacobiClass (k : ℕ) (D : UniTrivalentGraph P.Source) : JacobiGroup P k :=
  if h : IsGenerator P k D then QuotientAddGroup.mk (.of (Quot.mk _ ⟨D, h⟩)) else 0

theorem jacobiClass_of_isGenerator (h : IsGenerator P k D) :
    jacobiClass k D = QuotientAddGroup.mk (.of (Quot.mk _ ⟨D, h⟩)) :=
  dif_pos h

theorem jacobiClass_of_not_isGenerator (h : ¬ IsGenerator P k D) : jacobiClass k D = 0 :=
  dif_neg h

/-- A graph with the edges, cyclic orders and feet of a generator is a generator. -/
theorem IsGenerator.of_equiv (h : IsGenerator P k D) (e : D.HalfEdge ≃ D'.HalfEdge)
    (he : ∀ h, D'.pair (e h) = e (D.pair h) ∧ D'.rot (e h) = e (D.rot h) ∧
      D'.foot (e h) = D.foot h) : IsGenerator P k D' := by
  have hfix (x : D.HalfEdge) : D'.rot (e x) = e x ↔ D.rot x = x := by
    rw [(he x).2.1, e.apply_eq_iff_eq]
  refine ⟨h.1.of_map (fun x hx => ?_) e (fun x hx => (he x).2.2 ▸ hx)
    (fun x => ⟨.single (.inl (he x).1.symm), .single (.inr (he x).2.1.symm)⟩) e.surjective, ?_,
    fun x a hx => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    rw [(he x).2.2]
    exact h.1.1 x ((hfix x).1 hx)
  · rw [← h.2.1, degree, degree,
      ← Finset.card_equiv (s := Finset.univ.filter fun x => D.rot x = x) e fun x => by simp [hfix],
      ← Finset.card_equiv (s := Finset.univ.filter fun x => D.rot x ≠ x) e fun x => by simp [hfix]]
  · obtain ⟨x, rfl⟩ := e.surjective x
    exact h.2.2 x a ((he x).2.2 ▸ hx)

/-- Graphs that differ by the names of the half-edges have the same class. -/
theorem jacobiClass_eq_of_equiv (e : D.HalfEdge ≃ D'.HalfEdge)
    (he : ∀ h, D'.pair (e h) = e (D.pair h) ∧ D'.rot (e h) = e (D.rot h) ∧
      D'.foot (e h) = D.foot h) : jacobiClass k D = jacobiClass k D' := by
  by_cases h : IsGenerator P k D
  · rw [jacobiClass_of_isGenerator h, jacobiClass_of_isGenerator (h.of_equiv e he)]
    refine congrArg (fun c => (QuotientAddGroup.mk (FreeAbelianGroup.of c) : JacobiGroup P k))
      (Quot.sound ⟨e, ContinuousMap.id _, .refl _ ⟨⟨Homeomorph.refl _, rfl⟩, fun _ _ => rfl⟩,
        fun x => ⟨(he x).1, (he x).2.1, ?_⟩⟩)
    rw [(he x).2.2]
    exact Option.map_id'.symm
  · have h' : ¬ IsGenerator P k D' := fun h' => h (h'.of_equiv e.symm fun x => ?_)
    · rw [jacobiClass_of_not_isGenerator h, jacobiClass_of_not_isGenerator h']
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [(he x).1, (he x).2.1, (he x).2.2, Equiv.symm_apply_apply, and_self]

/-- The oriented arc `f` starts at the foot of the half-edge `h₀` and misses the other feet and the
boundary. -/
structure IsFreeArc {H : Type*} (foot : H → Option P.Source) (h₀ : H) (f : I → P.Source) :
    Prop where
  continuous : Continuous f
  isOrientedArc : LinkPattern.Link.IsOrientedArc f
  foot_eq : foot h₀ = some (f 0)
  eq_of_foot : ∀ x a, foot x = some a → a ∈ range f → x = h₀
  notMem_boundary : ∀ t, f t ∉ P.sourceBoundary

/-- A piece of the arc that starts at the foot has the same properties. -/
theorem IsFreeArc.comp {H : Type*} {foot : H → Option P.Source} {h₀ : H} {f : I → P.Source}
    (hf : IsFreeArc foot h₀ f) {g : I → I} (hg : Continuous g) (hg' : StrictMono g) (h0 : g 0 = 0) :
    IsFreeArc foot h₀ (f ∘ g) where
  continuous := hf.continuous.comp hg
  isOrientedArc := hf.isOrientedArc.comp hg hg'
  foot_eq := hf.foot_eq.trans (by rw [Function.comp_apply, h0])
  eq_of_foot x a hx ha := hf.eq_of_foot x a hx (range_comp_subset_range _ _ ha)
  notMem_boundary t := hf.notMem_boundary _

/-- Such an arc starts at each foot of a generator. -/
theorem IsGenerator.exists_isFreeArc (hD : IsGenerator P k D) {h₀ : D.HalfEdge} {a : P.Source}
    (ha : D.foot h₀ = some a) : ∃ f, IsFreeArc D.foot h₀ f := by
  have ha' := hD.2.2 _ _ ha
  have hfin : {b | ∃ x, x ≠ h₀ ∧ D.foot x = some b}.Finite := by
    refine (finite_range fun x => (D.foot x).getD a).subset ?_
    rintro b ⟨x, -, hx⟩
    exact ⟨x, by simp [hx]⟩
  obtain ⟨f, hf, hfa, rfl, hfs⟩ := LinkPattern.Link.exists_isOrientedArc ha'
    (hfin.isClosed.union (finite_range _).isClosed)
    (s := {b | ∃ x, x ≠ h₀ ∧ D.foot x = some b} ∪ P.sourceBoundary) (by
      rintro (⟨x, hx, hxa⟩ | hb)
      exacts [hx (D.foot_injective _ _ _ hxa ha), ha' hb])
  refine ⟨f, hf, hfa, ha, ?_, fun t ht => hfs t (.inr ht)⟩
  rintro x _ hx ⟨t, rfl⟩
  by_contra hx0
  exact hfs t (.inl ⟨x, hx0, hx⟩)

variable {S T U : UniTrivalentGraph P.Source} {h₀ : S.HalfEdge}

/-- A resolution of a generator at points off the boundary is a generator. -/
theorem IsGenerator.of_isSTUResolution (hS : IsGenerator P k S) (h : S.IsLeg h₀) {a b : P.Source}
    (hT : S.IsSTUResolution T h₀ a b) (ha : a ∉ P.sourceBoundary) (hb : b ∉ P.sourceBoundary) :
    IsGenerator P k T := by
  refine ⟨hT.isStrict hS.1, (hT.degree_eq h).trans hS.2.1, fun t c ht => ?_⟩
  obtain ⟨e, -, -, hc⟩ := hT
  have h1 := (hc t).2
  rw [ht] at h1
  split_ifs at h1
  · exact Option.some_injective _ h1.2 ▸ hb
  · exact Option.some_injective _ h1.2 ▸ ha
  · exact hS.2.2 _ _ h1.2.symm

/-- The STU relation along an arc that starts at a leg and misses the other feet. -/
theorem jacobiClass_eq_sub (hS : IsGenerator P k S) (h : S.IsLeg h₀) {f : I → P.Source}
    (hf : IsFreeArc S.foot h₀ f) {a b : P.Source} (ha : f 0 = a) (hb : f 1 = b)
    (hT : S.IsSTUResolution T h₀ a b) (hU : S.IsSTUResolution U h₀ b a) :
    jacobiClass k S = jacobiClass k T - jacobiClass k U := by
  subst ha hb
  have hT' := hS.of_isSTUResolution h hT (hf.notMem_boundary 0) (hf.notMem_boundary 1)
  have hU' := hS.of_isSTUResolution h hU (hf.notMem_boundary 1) (hf.notMem_boundary 0)
  rw [jacobiClass_of_isGenerator hS, jacobiClass_of_isGenerator hT', jacobiClass_of_isGenerator hU']
  have key (x y z : JacobiGroup P k) (hx : x - y + z = 0) : x = y - z :=
    sub_eq_zero.1 ((sub_add x y z).symm.trans hx)
  exact key _ _ _ ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.inr
    ⟨⟨S, hS⟩, ⟨T, hT'⟩, ⟨U, hU'⟩, ⟨h₀, f, hf.continuous, hf.isOrientedArc, hf.foot_eq,
      h.rot_pair_ne, hf.eq_of_foot, hT, hU⟩, rfl⟩)))

/-- A generator with a trivalent vertex has a leg, and this leg can be resolved along an arc. The
two resolutions are generators with fewer half-edges. -/
theorem IsGenerator.exists_isSTUResolution (hS : IsGenerator P k S) {w : S.HalfEdge}
    (hw : S.rot w ≠ w) : ∃ (h₀ : S.HalfEdge) (f : I → P.Source) (T U : UniTrivalentGraph P.Source),
      S.IsLeg h₀ ∧ IsFreeArc S.foot h₀ f ∧ S.IsSTUResolution T h₀ (f 0) (f 1) ∧
      S.IsSTUResolution U h₀ (f 1) (f 0) ∧ IsGenerator P k T ∧ IsGenerator P k U ∧
      Fintype.card T.HalfEdge < Fintype.card S.HalfEdge ∧
      Fintype.card U.HalfEdge < Fintype.card S.HalfEdge := by
  obtain ⟨h₀, h⟩ := hS.1.exists_isLeg hw
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hS.1.1 h₀ h.rot_self)
  obtain ⟨f, hf⟩ := hS.exists_isFreeArc ha
  have hne : f 0 ≠ f 1 := hf.isOrientedArc.injective.ne zero_ne_one
  have hfoot (x : S.HalfEdge) (c : P.Source) (hx : S.foot x = some c) (hx0 : x ≠ h₀) :
      c ≠ f 0 ∧ c ≠ f 1 :=
    ⟨fun e => hx0 (hf.eq_of_foot x c hx ⟨0, e.symm⟩),
      fun e => hx0 (hf.eq_of_foot x c hx ⟨1, e.symm⟩)⟩
  obtain ⟨T, hT⟩ := UniTrivalentGraph.exists_isSTUResolution h hne hfoot
  obtain ⟨U, hU⟩ := UniTrivalentGraph.exists_isSTUResolution h hne.symm
    fun x c hx hx0 => (hfoot x c hx hx0).symm
  have h1 := hT.card_halfEdge
  have h2 := hU.card_halfEdge
  exact ⟨h₀, f, T, U, h, hf, hT, hU,
    hS.of_isSTUResolution h hT (hf.notMem_boundary 0) (hf.notMem_boundary 1),
    hS.of_isSTUResolution h hU (hf.notMem_boundary 1) (hf.notMem_boundary 0), by omega, by omega⟩

end UniTrivalentGraph
