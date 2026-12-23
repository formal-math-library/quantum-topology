import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Basic
import Canon.Lemmas.Links3.BassSerre.FundamentalGroup
import Canon.Lemmas.Links3.BassSerre.MaximalTree
import Canon.Published3.BassSerre.NormalWord

/-!
# Graphs of groups with vertex groups in one group

The proofs give a graph of groups by its darts, the edges with a direction, with all vertex groups
in one ambient group and with a rooted spanning tree.  A choice of one dart of every edge makes it
an official graph of groups, with a maximal tree.  The group of the proofs is its fundamental group,
and the normal words of the proofs are its normal words, for the coset representatives of the
proofs.

## Main definitions and results

* `Published3.Links.GraphGroups.graph`: the graph of groups.
* `Published3.Links.GraphGroups.isMaximalTree_tree`: the tree is a maximal tree.
* `Published3.Links.GraphGroups.groupEquiv`: the fundamental groups.
* `Published3.Links.GraphGroups.mem_normalClosure_relations_iff`: the relations.
* `Published3.Links.GraphGroups.isReducedPath_iff`, `Published3.Links.GraphGroups.normalWordEquiv`:
  reduced paths and normal words.
-/

noncomputable section

namespace Published3.Links.GraphGroups

open LowDimensionalTopology Published3.BassSerre

variable {K : Type} [Group K] {V D : Type} (Γ : GraphGroup K V D) {O : Set D}

/-! ### The graph and its maximal tree -/

/-- A set of darts with one of the two darts of every edge. -/
def IsOrientation (O : Set D) : Prop :=
  ∀ d, Γ.rev d ∈ O ↔ d ∉ O

/-- There is such a set for every graph of groups of the proofs. -/
theorem exists_isOrientation : ∃ O, IsOrientation Γ O := by
  refine ⟨{d | WellOrderingRel d (Γ.rev d)}, fun d => ?_⟩
  change WellOrderingRel (Γ.rev d) (Γ.rev (Γ.rev d)) ↔ ¬ WellOrderingRel d (Γ.rev d)
  rw [Γ.rev_rev]
  refine ⟨fun h => asymm h, fun h => ?_⟩
  rcases trichotomous_of WellOrderingRel d (Γ.rev d) with h' | h' | h'
  · exact absurd h' h
  · exact absurd h'.symm (Γ.rev_ne d)
  · exact h'

/-- The edges of the spanning tree. -/
def tree (O : Set D) : Set O :=
  {e | ∃ v h, Γ.parent v h = e ∨ Γ.parent v h = Γ.rev e}

variable {Γ}

/-- The ends of an edge of the tree. -/
theorem ends_of_parent {v : V} {h : v ≠ Γ.root} {d : D}
    (hd : Γ.parent v h = d ∨ Γ.parent v h = Γ.rev d) :
    (Γ.src d = Γ.src (Γ.parent v h) ∧ Γ.tgt d = v) ∨
      (Γ.src d = v ∧ Γ.tgt d = Γ.src (Γ.parent v h)) := by
  have hv := Γ.src_rev_parent v h
  rcases hd with hd | hd <;> rw [hd] at hv ⊢
  · exact Or.inl ⟨rfl, hv⟩
  · exact Or.inr ⟨by rwa [Γ.rev_rev] at hv, rfl⟩

variable (hO : IsOrientation Γ O)

include hO in
/-- The tree joins the root to every vertex. -/
theorem joined_root (v : V) :
    Joined (fun e : O => Γ.src e) (fun e : O => Γ.tgt e) (tree Γ O) Γ.root v := by
  induction hn : Γ.rank v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases h : v = Γ.root
    · exact h ▸ .refl
    · refine (ih _ (hn ▸ Γ.rank_parent v h) _ rfl).tail ?_
      by_cases hd : Γ.parent v h ∈ O
      · exact ⟨⟨_, hd⟩, ⟨v, h, Or.inl rfl⟩, Or.inl ⟨rfl, Γ.src_rev_parent v h⟩⟩
      · exact ⟨⟨_, (hO _).2 hd⟩, ⟨v, h, Or.inr (Γ.rev_rev _).symm⟩,
          Or.inr ⟨Γ.src_rev_parent v h, Γ.tgt_rev _⟩⟩

include hO in
/-- The edges of the spanning tree form a maximal tree. -/
theorem isMaximalTree_tree :
    IsMaximalTree (fun e : O => Γ.src e) (fun e : O => Γ.tgt e) (tree Γ O) := by
  refine isMaximalTree_iff.2 ⟨⟨Γ.root⟩, fun x y =>
    (joined_root hO x).symm.trans (joined_root hO y), ?_⟩
  rintro e ⟨v, h, he⟩ hj
  let up : V → V → Prop := fun a b => ∃ ha, Γ.src (Γ.parent a ha) = b
  have hrank : ∀ {w}, Relation.ReflTransGen up w v → Γ.rank v ≤ Γ.rank w := fun hw => by
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl => exact le_rfl
    | head hab _ ih =>
      obtain ⟨ha, rfl⟩ := hab
      exact ih.trans (Γ.rank_parent _ ha).le
  have key : ∀ x y, Joined (fun e : O => Γ.src e) (fun e : O => Γ.tgt e) (tree Γ O \ {e}) x y →
      (Relation.ReflTransGen up x v ↔ Relation.ReflTransGen up y v) := fun x y hxy => by
    induction hxy with
    | refl => rfl
    | tail _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨e', ⟨⟨w, hw, he'⟩, hne⟩, hends⟩ := hbc
      have hwv : w ≠ v := by
        rintro rfl
        refine hne (Subtype.ext ?_)
        rcases he with he | he <;> rcases he' with he' | he'
        · exact he'.symm.trans he
        · exact absurd e'.2 ((hO _).1 (he'.symm.trans he ▸ e.2))
        · exact absurd e.2 ((hO _).1 (he.symm.trans he' ▸ e'.2))
        · rw [← Γ.rev_rev e', ← he', he, Γ.rev_rev]
      have hstep : Relation.ReflTransGen up w v ↔
          Relation.ReflTransGen up (Γ.src (Γ.parent w hw)) v := by
        refine ⟨fun hd => ?_, fun hd => .head ⟨hw, rfl⟩ hd⟩
        rcases hd.cases_head with rfl | ⟨c, ⟨_, rfl⟩, hc⟩
        · exact absurd rfl hwv
        · exact hc
      rcases ends_of_parent he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [h1, h2, hstep]
  have hv := key _ _ hj
  have hp : ¬ Relation.ReflTransGen up (Γ.src (Γ.parent v h)) v := fun hd =>
    (Γ.rank_parent v h).not_ge (hrank hd)
  rcases ends_of_parent he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hp (by simpa only [h1, h2] using hv.2 (by rw [h2]))
  · exact hp (by simpa only [h1, h2] using hv.1 (by rw [h1]))

/-- The graph of groups, with the edges directed as the darts in `O`. -/
abbrev graph : _root_.BassSerre.GraphOfGroups.{0} where
  V := V
  E := O
  tail e := Γ.src e
  head e := Γ.tgt e
  nonempty := ⟨Γ.root⟩
  connected x y := Relation.ReflTransGen.mono (fun _ _ ⟨e, _, h⟩ => ⟨e, h⟩) _ _
    ((joined_root hO x).symm.trans (joined_root hO y))
  vertexGroup v := Γ.grp v
  edgeGroup e := Γ.edge e
  α e := Subgroup.inclusion (Γ.edge_le e)
  ω e :=
    { toFun := fun c => ⟨Γ.tr e c, Γ.tr_mem_grp c.2⟩
      map_one' := Subtype.ext (Γ.tr_one e)
      map_mul' := fun a b => Subtype.ext (Γ.tr_mul e a a.2 b b.2) }
  α_injective e := Subgroup.inclusion_injective (Γ.edge_le e)
  ω_injective e a b h := Subtype.ext (by
    rw [← Γ.tr_rev e a a.2, ← Γ.tr_rev e b b.2]
    exact congrArg (Γ.tr (Γ.rev e)) (congrArg Subtype.val h))

/-! ### Darts -/

variable (Γ) in
/-- The dart of an edge with a direction. -/
def dart : O × Bool → D
  | (e, true) => e
  | (e, false) => Γ.rev e

open Classical in
/-- The darts are the edges with a direction. -/
def dartEquiv : O × Bool ≃ D where
  toFun := dart Γ
  invFun d := if h : d ∈ O then (⟨d, h⟩, true) else (⟨Γ.rev d, (hO d).2 h⟩, false)
  left_inv := by
    rintro ⟨e, _ | _⟩
    · have h : Γ.rev e ∉ O := fun h => (hO e).1 h e.2
      simp [dart, h, Γ.rev_rev]
    · simp [dart]
  right_inv d := by
    by_cases h : d ∈ O
    · simp [dart, h]
    · simp [dart, h, Γ.rev_rev]

/-- The opposite dart belongs to the edge run backwards. -/
theorem dartEquiv_symm_rev (d : D) :
    (dartEquiv hO).symm (Γ.rev d) =
      (((dartEquiv hO).symm d).1, !((dartEquiv hO).symm d).2) := by
  obtain ⟨⟨e, _ | _⟩, rfl⟩ := (dartEquiv hO).surjective d
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
    exact Γ.rev_rev e
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
    rfl

/-! ### The fundamental group -/

/-- The letter of a dart in the official fundamental group. -/
def letter (d : D) : FundamentalGroup (graph hO) (tree Γ O) :=
  stableLetter (Γ := graph hO) (tree Γ O) ((dartEquiv hO).symm d)

/-- The letter of the opposite dart is the inverse. -/
theorem letter_rev (d : D) : letter hO (Γ.rev d) = (letter hO d)⁻¹ := by
  rw [letter, letter, dartEquiv_symm_rev]
  obtain ⟨e, b⟩ := (dartEquiv hO).symm d
  cases b
  · exact (inv_inv _).symm
  · rfl

/-- The letters of the darts in `O`. -/
theorem letter_coe (e : O) :
    letter hO e = stableLetter (Γ := graph hO) (tree Γ O) (e, true) :=
  congrArg _ ((dartEquiv hO).symm_apply_apply (e, true))

/-- The relation of a dart. -/
theorem ofVertex_mul_letter {d : D} {a : K} (ha : a ∈ Γ.edge d) :
    ofVertex (Γ := graph hO) (tree Γ O) (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * letter hO d =
      letter hO d * ofVertex (Γ := graph hO) (tree Γ O) (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩ := by
  have key : ∀ {d : D} {a : K} (ha : a ∈ Γ.edge d), d ∈ O →
      letter hO d * ofVertex (Γ := graph hO) (tree Γ O) (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩ =
        ofVertex (Γ := graph hO) (tree Γ O) (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * letter hO d :=
    fun {d a} ha hd => by
      have h := stableLetter_mul (Γ := graph hO) (tree Γ O) ⟨d, hd⟩ ⟨a, ha⟩
      rwa [← letter_coe, mul_inv_eq_iff_eq_mul] at h
  by_cases hd : d ∈ O
  · exact (key ha hd).symm
  · have h := key (Γ.tr_mem d a ha) ((hO d).2 hd)
    have e : ∀ {v v' : V} (_ : v = v') {x x' : K} (_ : x = x') (hx : x ∈ Γ.grp v)
        (hx' : x' ∈ Γ.grp v'), ofVertex (Γ := graph hO) (tree Γ O) v ⟨x, hx⟩ =
          ofVertex (Γ := graph hO) (tree Γ O) v' ⟨x', hx'⟩ := by
      rintro v _ rfl x _ rfl _ _
      rfl
    rw [letter_rev, e (Γ.tgt_rev d) (Γ.tr_rev d a ha) _ (Γ.edge_le d ha), inv_mul_eq_iff_eq_mul,
      ← mul_assoc, eq_mul_inv_iff_mul_eq] at h
    exact h

/-- The letters of the darts of the tree are trivial. -/
theorem letter_parent (v : V) (h : v ≠ Γ.root) :
    letter hO (Γ.parent v h) = 1 := by
  by_cases hd : Γ.parent v h ∈ O
  · rw [letter_coe hO ⟨_, hd⟩]
    exact stableLetter_of_mem (Γ := graph hO) (tree Γ O) ⟨v, h, Or.inl rfl⟩ true
  · rw [← inv_eq_one, ← letter_rev, letter_coe hO ⟨_, (hO _).2 hd⟩]
    exact stableLetter_of_mem (Γ := graph hO) (tree Γ O) ⟨v, h, Or.inr (Γ.rev_rev _).symm⟩ true

/-- The homomorphism to the official fundamental group. -/
def toFundamentalGroup :
    Γ.Group →* FundamentalGroup (graph hO) (tree Γ O) :=
  PresentedGroup.toGroup (f := Sum.elim
      (fun p => ofVertex (Γ := graph hO) (tree Γ O) p.1 p.2) (letter hO)) (by
    rintro r (((⟨v, a, b, rfl⟩ | ⟨d, rfl⟩) | ⟨d, a, ha, rfl⟩) | ⟨v, h, rfl⟩)
    · simp
    · simp [letter_rev]
    · simp [ofVertex_mul_letter hO ha]
    · simp [letter_parent])

/-- The opposite dart gives the inverse generator. -/
theorem of_rev (d : D) : (PresentedGroup.of (.inr (Γ.rev d)) : Γ.Group) =
    (PresentedGroup.of (.inr d))⁻¹ :=
  eq_inv_of_mul_eq_one_right (PresentedGroup.one_of_mem (rels := Γ.relations)
    (Or.inl (Or.inl (Or.inr ⟨d, rfl⟩))))

/-- The homomorphism from the official fundamental group. -/
def ofFundamentalGroup :
    FundamentalGroup (graph hO) (tree Γ O) →* Γ.Group :=
  lift (Γ := graph hO) (fun v => MonoidHom.mk' (fun g => PresentedGroup.of (.inl ⟨v, g⟩)) fun a b =>
      (mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl ⟨v, a, b, rfl⟩))))).symm)
    (fun e => PresentedGroup.of (.inr (e : D)))
    (fun e c => by
      have h := PresentedGroup.one_of_mem (rels := Γ.relations)
        (Or.inl (Or.inr ⟨e, c, c.2, rfl⟩))
      exact mul_inv_eq_iff_eq_mul.2 (mul_inv_eq_one.1 h).symm)
    (by
      rintro e ⟨v, h, he⟩
      have h1 : (PresentedGroup.of (.inr (Γ.parent v h)) : Γ.Group) = 1 :=
        PresentedGroup.one_of_mem (rels := Γ.relations) (Or.inr ⟨v, h, rfl⟩)
      rcases he with he | he <;> rw [he] at h1
      · exact h1
      · rwa [of_rev, inv_eq_one] at h1)

/-- The value at an element of a vertex group. -/
theorem toFundamentalGroup_inl (v : V) (g : Γ.grp v) :
    toFundamentalGroup hO (PresentedGroup.of (.inl ⟨v, g⟩)) =
      ofVertex (Γ := graph hO) (tree Γ O) v g :=
  PresentedGroup.toGroup.of _

/-- The value at a dart. -/
theorem toFundamentalGroup_inr (d : D) :
    toFundamentalGroup hO (PresentedGroup.of (.inr d)) = letter hO d :=
  PresentedGroup.toGroup.of _

/-- The value at an element of a vertex group. -/
theorem ofFundamentalGroup_ofVertex (v : V) (g : Γ.grp v) :
    ofFundamentalGroup hO (ofVertex (Γ := graph hO) (tree Γ O) v g) =
      PresentedGroup.of (.inl ⟨v, g⟩) :=
  lift_ofVertex (Γ := graph hO) _ _ _ _ v g

/-- The value at the letter of a dart. -/
theorem ofFundamentalGroup_letter (d : D) :
    ofFundamentalGroup hO (letter hO d) = PresentedGroup.of (.inr d) := by
  have key : ∀ e : O, ofFundamentalGroup hO (letter hO e) = PresentedGroup.of (.inr (e : D)) :=
    fun e => by
      rw [letter_coe]
      exact lift_stableLetter (Γ := graph hO) _ _ _ _ e
  by_cases hd : d ∈ O
  · exact key ⟨d, hd⟩
  · have h := key ⟨_, (hO d).2 hd⟩
    rwa [letter_rev, map_inv, of_rev, inv_inj] at h

/-- **The fundamental group.**  The group of the proofs is the official fundamental group relative
to the spanning tree; generators go to generators. -/
def groupEquiv : Γ.Group ≃* FundamentalGroup (graph hO) (tree Γ O) :=
  (toFundamentalGroup hO).toMulEquiv (ofFundamentalGroup hO)
    (PresentedGroup.ext fun x => by
      rcases x with ⟨v, g⟩ | d
      · rw [MonoidHom.comp_apply, toFundamentalGroup_inl, ofFundamentalGroup_ofVertex]
        rfl
      · rw [MonoidHom.comp_apply, toFundamentalGroup_inr, ofFundamentalGroup_letter]
        rfl)
    (hom_ext (Γ := graph hO) (fun v g => by
        rw [MonoidHom.comp_apply, ofFundamentalGroup_ofVertex, toFundamentalGroup_inl]
        rfl)
      fun e => by
        rw [← letter_coe, MonoidHom.comp_apply, ofFundamentalGroup_letter, toFundamentalGroup_inr]
        rfl)

/-- The words in the generators of the proofs as words in the official generators. -/
def word :
    FreeGroup ((Σ v, Γ.grp v) ⊕ D) →* FreeGroup ((Σ v, Γ.grp v) ⊕ O) :=
  FreeGroup.lift (Sum.elim (fun p => FreeGroup.of (.inl p)) fun d =>
    cond ((dartEquiv hO).symm d).2 (FreeGroup.of (.inr ((dartEquiv hO).symm d).1))
      (FreeGroup.of (.inr ((dartEquiv hO).symm d).1))⁻¹)

/-- **The relations.**  The relations of the proofs and the official ones have the same
consequences. -/
theorem mem_normalClosure_relations_iff
    {r : FreeGroup ((Σ v, Γ.grp v) ⊕ D)} :
    r ∈ Subgroup.normalClosure Γ.relations ↔
      word hO r ∈ Subgroup.normalClosure (relations (graph hO) (tree Γ O)) := by
  have h : ((groupEquiv hO).toMonoidHom.comp (PresentedGroup.mk Γ.relations)) =
      (PresentedGroup.mk (relations (graph hO) (tree Γ O))).comp (word hO) := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rcases x with p | d
    · exact toFundamentalGroup_inl hO p.1 p.2
    · refine (toFundamentalGroup_inr hO d).trans ?_
      refine Eq.trans ?_ (congrArg (PresentedGroup.mk (relations (graph hO) (tree Γ O)))
        (FreeGroup.lift_apply_of (x := Sum.inr d))).symm
      rw [letter, Sum.elim_inr]
      obtain ⟨e, _ | _⟩ := (dartEquiv hO).symm d <;> rfl
  rw [← PresentedGroup.mk_eq_one_iff, ← PresentedGroup.mk_eq_one_iff,
    ← (groupEquiv hO).map_eq_one_iff]
  exact Eq.congr_left (DFunLike.congr_fun h r)

/-! ### Normal words -/

/-- The dart of an edge with a direction begins where the edge begins. -/
theorem src_dart (x : O × Bool) :
    Γ.src (dart Γ x) = source (Γ := graph hO) x := by
  rcases x with ⟨e, _ | _⟩ <;> rfl

/-- The vertex groups at the beginning. -/
theorem mem_grp_source (x : O × Bool) {k : K} :
    k ∈ Γ.grp (source (Γ := graph hO) x) ↔ k ∈ Γ.grp (Γ.src (dart Γ x)) := by
  rw [src_dart hO]

/-- The dart of an edge with a direction ends where the edge ends. -/
theorem tgt_dart (x : O × Bool) :
    Γ.tgt (dart Γ x) = target (Γ := graph hO) x := by
  rcases x with ⟨e, _ | _⟩
  · exact Γ.tgt_rev e
  · rfl

include hO in
/-- A dart is the opposite of another if the edge is the same, run backwards. -/
theorem dart_eq_rev_iff {x y : O × Bool} :
    dart Γ y = Γ.rev (dart Γ x) ↔ y = (x.1, !x.2) := by
  have h : Γ.rev (dart Γ x) = dart Γ (x.1, !x.2) := by
    rcases x with ⟨e, _ | _⟩
    · exact Γ.rev_rev e
    · rfl
  rw [h]
  exact (dartEquiv hO).injective.eq_iff

/-- The image of the edge group is the subgroup of the dart. -/
theorem mem_range_edgeHom (x : O × Bool)
    (g : Γ.grp (source (Γ := graph hO) x)) :
    g ∈ (edgeHom (Γ := graph hO) x).range ↔ (g : K) ∈ Γ.edge (dart Γ x) := by
  rcases x with ⟨e, _ | _⟩
  · refine ⟨?_, fun h => ⟨⟨Γ.tr (Γ.rev e) g, ?_⟩, Subtype.ext ?_⟩⟩
    · rintro ⟨c, rfl⟩
      exact Γ.tr_mem e c c.2
    · have h' := Γ.tr_mem _ _ h
      rwa [dart, Γ.rev_rev] at h'
    · have h' := Γ.tr_rev _ _ h
      rwa [dart, Γ.rev_rev] at h'
  · refine ⟨?_, fun h => ⟨⟨g, h⟩, rfl⟩⟩
    rintro ⟨c, rfl⟩
    exact c.2

/-- The coset representatives of the proofs. -/
def transversal : Transversal (graph hO) where
  rep x := {g | Γ.rep (dart Γ x) (g : Γ.grp (source (Γ := graph hO) x)) =
    (g : Γ.grp (source (Γ := graph hO) x))}
  isComplement x := by
    refine Subgroup.isComplement_iff_existsUnique_inv_mul_mem.2
      fun (g : Γ.grp (source (Γ := graph hO) x)) => ?_
    have hg := (mem_grp_source hO x).1 g.2
    refine ⟨⟨⟨Γ.rep (dart Γ x) g, (mem_grp_source hO x).2 (Γ.rep_mem hg)⟩, Γ.rep_rep _ _⟩,
      (mem_range_edgeHom hO x _).2 (Γ.rep_inv_mul _ _), fun s hs => Subtype.ext (Subtype.ext ?_)⟩
    obtain ⟨⟨s, hs'⟩, hs''⟩ := s
    have h := Γ.rep_mul (dart Γ x) s ((mem_range_edgeHom hO x _).1 hs)
    exact hs''.symm.trans (h.symm.trans (congrArg _ (mul_inv_cancel_left s _)))
  one_mem x := Γ.rep_of_mem (one_mem _)

/-- The step of the proofs that belongs to an edge with a direction and an element. -/
def step
    (x : Σ d : O × Bool, Γ.grp (source (Γ := graph hO) d)) : K × D :=
  (x.2, dart Γ x.1)

/-- The step determines the edge and the element. -/
theorem step_injective : Function.Injective (step hO) := by
  rintro ⟨x, g⟩ ⟨y, h⟩ hxy
  obtain rfl : x = y := (dartEquiv hO).injective (congrArg Prod.snd hxy)
  exact congrArg (Sigma.mk x) (Subtype.ext (congrArg Prod.fst hxy))

/-- **Reduced paths.**  The reduced paths of the proofs are the official ones. -/
theorem isReducedPath_iff {v : V}
    {l : List (Σ d : O × Bool, Γ.grp (source (Γ := graph hO) d))} :
    IsReducedPath (transversal hO) v l ↔ Γ.IsReducedPath v (l.map (step hO)) := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, IsReducedPath, GraphGroup.IsReducedPath, ih]
    have hback : (∀ y ∈ l.head?, y.1 = (x.1.1, !x.1.2) → y.2 ≠ 1) ↔
        ∀ q ∈ (l.map (step hO)).head?, q.2 = Γ.rev (step hO x).2 → q.1 ≠ 1 := by
      cases l with
      | nil => simp
      | cons y l => simp [step, dart_eq_rev_iff hO]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨(src_dart hO _).trans h1, h1 ▸ x.2.2, h2, ?_, hback.1 h3⟩,
      fun ⟨h1, _, h2, h4, h3⟩ => ⟨(src_dart hO _).symm.trans h1, h2, hback.2 h3, ?_⟩⟩
    · exact (tgt_dart hO x.1).symm ▸ h4
    · exact (tgt_dart hO x.1) ▸ h4

/-- Every reduced path of the proofs comes from an official one. -/
theorem exists_map_step {v : V} {l : List (K × D)}
    (hl : Γ.IsReducedPath v l) : ∃ l', List.map (step hO) l' = l := by
  induction l generalizing v with
  | nil => exact ⟨[], rfl⟩
  | cons p l ih =>
    obtain ⟨hsrc, hp, -, hl, -⟩ := hl
    obtain ⟨l', rfl⟩ := ih hl
    obtain ⟨k, d⟩ := p
    obtain ⟨x, rfl⟩ := (dartEquiv hO).surjective d
    exact ⟨⟨x, k, (mem_grp_source hO x).2 (hsrc ▸ hp)⟩ :: l', rfl⟩

/-- The last vertex of a path. -/
theorem endPoint_map_step (v : V)
    (l : List (Σ d : O × Bool, Γ.grp (source (Γ := graph hO) d))) :
    Γ.endPoint v (l.map (step hO)) = endpoint (Γ := graph hO) v l := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, GraphGroup.endPoint, ih, endpoint, endpoint, List.getLast?_cons]
    cases l.getLast? with
    | none => exact tgt_dart hO x.1
    | some y => rfl

/-- **Normal words.**  The normal words of the proofs are the official ones. -/
def normalWordEquiv (v : V) : NormalWord (transversal hO) v ≃ {w // Γ.IsNormal v w} :=
  .ofBijective (fun w => ⟨(w.path.map (step hO),
      (w.last : Γ.grp (endpoint (Γ := graph hO) v w.path))),
      (isReducedPath_iff hO).1 w.isReducedPath, by
        rw [endPoint_map_step]
        exact (w.last : Γ.grp (endpoint (Γ := graph hO) v w.path)).2⟩) (by
    refine ⟨fun w w' h => ?_, fun ⟨⟨l, k⟩, hl, hk⟩ => ?_⟩
    · obtain ⟨p, hp, k⟩ := w
      obtain ⟨p', hp', k'⟩ := w'
      have h := congrArg Subtype.val h
      obtain rfl : p = p' :=
        List.map_injective_iff.2 (step_injective hO) (congrArg Prod.fst h)
      obtain rfl : k = k' := Subtype.ext (congrArg Prod.snd h)
      rfl
    · obtain ⟨l, rfl⟩ := exists_map_step hO hl
      exact ⟨⟨l, (isReducedPath_iff hO).2 hl, ⟨k, by rw [endPoint_map_step] at hk; exact hk⟩⟩, rfl⟩)

end Published3.Links.GraphGroups
