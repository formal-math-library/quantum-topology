/-
Sets of edges on which every flat connection is a coboundary.
-/
import Canon.CombinatorialMap.Disc
import Canon.Lemmas.CombinatorialMap.EdgeWord

/-!
# Sets of edges that carry no holonomy

A set `K` of darts of a combinatorial map *kills* when every closed edge path in `K` is
null-homotopic in the surface. Then every flat connection, with values in any group, is on `K`
the coboundary of a potential on the vertices. The edges of the faces of a set that lies in a
disc kill, and a killing set of edges stays killing when an edge is added whose two ends were not
joined in it; so it extends to a killing set in which the ends of every edge of the map are
joined.

## Main results

* `LatticeConjectures.Surface.Kills.exists_potential`: potentials on a killing set.
* `LatticeConjectures.Surface.exists_kills_spanning`: the killing spanning extension of the edges
  of the faces of a set that lies in a disc.
-/

namespace LatticeConjectures.Surface

open CombinatorialMapB

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- A set `K` of darts kills when every closed edge path in `K` is null-homotopic. -/
def Kills (K : Set D) : Prop :=
  ∀ (γ : List D) (v : V), M.IsPath γ v v → (∀ d ∈ γ, d ∈ K) → M.IsNullHomotopic γ

/-- Two vertices are joined in a set `K` of darts when a chain of darts of `K` leads from the one
to the other. -/
def Joined (K : Set D) : V → V → Prop :=
  Relation.ReflTransGen fun u w => ∃ d ∈ K, M.vert d = u ∧ M.vert (M.flip d) = w

variable {M}

/-- Edge paths are concatenated. -/
theorem isPath_append : ∀ {γ γ' : List D} {u v w : V},
    M.IsPath γ u v → M.IsPath γ' v w → M.IsPath (γ ++ γ') u w
  | [], _, u, v, _, h, h' => by
    have huv : u = v := h
    rw [List.nil_append, huv]
    exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, isPath_append h.2 h'⟩

/-- Being joined in a set of darts closed under the flip is symmetric. -/
theorem Joined.symm {K : Set D} (hK : ∀ d ∈ K, M.flip d ∈ K) {u w : V} (h : Joined M K u w) :
    Joined M K w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := h
    exact Relation.ReflTransGen.head ⟨M.flip d, hK d hd, rfl, by rw [M.flip_flip]⟩ ih

/-- Joined vertices are joined in every larger set of darts. -/
theorem Joined.mono {K K' : Set D} (hKK' : K ⊆ K') {u w : V} (h : Joined M K u w) :
    Joined M K' u w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨d, hd, h₁, h₂⟩ := h
    exact ih.tail ⟨d, hKK' hd, h₁, h₂⟩

/-- The two ends of an edge of `K` are joined in `K`. -/
theorem joined_of_mem {K : Set D} {d : D} (hd : d ∈ K) :
    Joined M K (M.vert d) (M.vert (M.flip d)) :=
  Relation.ReflTransGen.single ⟨d, hd, rfl, rfl⟩

/-- Joined vertices are the ends of an edge path in `K`. -/
theorem Joined.exists_isPath {K : Set D} {u w : V} (h : Joined M K u w) :
    ∃ γ : List D, M.IsPath γ u w ∧ ∀ d ∈ γ, d ∈ K := by
  induction h with
  | refl => exact ⟨[], show u = u from rfl, by simp⟩
  | tail _ h ih =>
    obtain ⟨d, hd, rfl, rfl⟩ := h
    obtain ⟨γ, hγ, hγK⟩ := ih
    refine ⟨γ ++ [d], isPath_append hγ ⟨rfl, show M.vert (M.flip d) = _ from rfl⟩, ?_⟩
    simp only [List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    exacts [hγK x hx, hd]

/-- The ends of an edge path in `K` are joined in `K`. -/
theorem joined_of_isPath {K : Set D} : ∀ {γ : List D} {u w : V},
    M.IsPath γ u w → (∀ d ∈ γ, d ∈ K) → Joined M K u w
  | [], u, w, h, _ => (show u = w from h) ▸ Relation.ReflTransGen.refl
  | x :: _, _, _, h, hK => Relation.ReflTransGen.head ⟨x, hK x (by simp), h.1, rfl⟩
      (joined_of_isPath h.2 fun d hd => hK d (by simp [hd]))

/-- A flat connection has trivial product along a null-homotopic list of darts. -/
theorem prod_eq_one_of_isNullHomotopic {G : Type*} [Group G] {c : D → G} (hc : M.IsFlat c)
    {γ : List D} (hγ : M.IsNullHomotopic γ) : (γ.map c).prod = 1 := by
  refine prod_map_eq_one_of_mem_normalClosure (fun w hw => ?_) hγ
  rcases hw with ⟨d, rfl⟩ | ⟨d, n, hn, rfl⟩
  · exact hc.lift_of_mul_of_flip d
  · exact hc.lift_faceWord d n hn

/-- A list of darts along which every flat connection has trivial product is null-homotopic. -/
theorem isNullHomotopic_of_forall_flat {γ : List D}
    (h : ∀ c : D → FreeGroup D ⧸ Subgroup.normalClosure M.edgePathRelators,
      M.IsFlat c → (γ.map c).prod = 1) : M.IsNullHomotopic γ :=
  mem_normalClosure_of_forall_flat M _
    (fun d => Subgroup.subset_normalClosure (Or.inl ⟨d, rfl⟩))
    (fun d n hn => Subgroup.subset_normalClosure (Or.inr ⟨d, n, hn, rfl⟩)) γ h

/-- On a killing set of darts closed under the flip, every flat connection with values in any
group is the coboundary of a potential on the vertices. -/
theorem Kills.exists_potential {K : Set D} (hKills : Kills M K) (hK : ∀ d ∈ K, M.flip d ∈ K)
    {G : Type*} [Group G] {c : D → G} (hc : M.IsFlat c) :
    ∃ pot : V → G, ∀ d ∈ K, c d = (pot (M.vert d))⁻¹ * pot (M.vert (M.flip d)) := by
  let r : Setoid V := ⟨Joined M K, fun _ => Relation.ReflTransGen.refl, Joined.symm hK,
    fun h h' => Relation.ReflTransGen.trans h h'⟩
  let base : V → V := fun v => (Quotient.mk r v).out
  have hbase : ∀ v, Joined M K (base v) v := fun v => Quotient.mk_out (s := r) v
  choose path hpath hpathK using fun v => (hbase v).exists_isPath
  have hbaseEq : ∀ {u w : V}, Joined M K u w → base u = base w := fun h =>
    congrArg Quotient.out (Quotient.sound h)
  refine ⟨fun v => ((path v).map c).prod, fun d hd => ?_⟩
  obtain ⟨back, hback, hbackK⟩ := ((hbase (M.vert (M.flip d))).symm hK).exists_isPath
  rw [← hbaseEq (joined_of_mem hd)] at hback
  have key : ∀ γ, M.IsPath γ (base (M.vert d)) (M.vert (M.flip d)) → (∀ x ∈ γ, x ∈ K) →
      (γ.map c).prod = ((back.map c).prod)⁻¹ := fun γ hγ hγK => by
    have h1 := prod_eq_one_of_isNullHomotopic hc (hKills _ _ (isPath_append hγ hback)
      fun x hx => (List.mem_append.1 hx).elim (hγK x) (hbackK x))
    rw [List.map_append, List.prod_append] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have h2 := hpath (M.vert (M.flip d))
  rw [← hbaseEq (joined_of_mem hd)] at h2
  have e2 := key _ h2 (hpathK _)
  have e1 := key (path (M.vert d) ++ [d])
    (isPath_append (hpath _) ⟨rfl, show M.vert (M.flip d) = _ from rfl⟩)
    (fun x hx => (List.mem_append.1 hx).elim (hpathK _ x) fun hx => List.mem_singleton.1 hx ▸ hd)
  rw [← e2, List.map_append, List.prod_append] at e1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at e1
  simp only
  rw [← e1, inv_mul_cancel_left]

/-- The darts of the edges of a set of faces that lies in a disc kill. -/
theorem kills_of_liesInDisc {S : Set F} (hS : M.LiesInDisc S) :
    Kills M {d | M.face d ∈ S ∨ M.face (M.flip d) ∈ S} :=
  fun γ v hγ hγS => hS.2 γ v hγ hγS

/-- A killing set stays killing when an edge is added whose two ends it does not join. -/
theorem Kills.insert_edge {K : Set D} (hKills : Kills M K) (hK : ∀ d ∈ K, M.flip d ∈ K) {e : D}
    (he : ¬ Joined M K (M.vert e) (M.vert (M.flip e))) :
    Kills M (K ∪ {e, M.flip e}) := by
  classical
  intro γ v hγ hγK
  refine isNullHomotopic_of_forall_flat fun c hc => ?_
  obtain ⟨pot, hpot⟩ := hKills.exists_potential hK hc
  let a := pot (M.vert (M.flip e)) * (c e)⁻¹ * (pot (M.vert e))⁻¹
  let pot' : V → FreeGroup D ⧸ Subgroup.normalClosure M.edgePathRelators :=
    fun w => if Joined M K (M.vert e) w then a * pot w else pot w
  have hstep : ∀ d ∈ K ∪ {e, M.flip e},
      c d = (pot' (M.vert d))⁻¹ * pot' (M.vert (M.flip d)) := by
    have hnew : c e = (pot' (M.vert e))⁻¹ * pot' (M.vert (M.flip e)) := by
      have h1 : Joined M K (M.vert e) (M.vert e) := Relation.ReflTransGen.refl
      simp only [pot', if_pos h1, if_neg he]
      simp [a, mul_assoc]
    rintro d (hd | rfl | rfl)
    · by_cases hj : Joined M K (M.vert e) (M.vert d)
      · have hj' : Joined M K (M.vert e) (M.vert (M.flip d)) := hj.trans (joined_of_mem hd)
        simp only [pot', if_pos hj, if_pos hj']
        rw [hpot d hd, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      · have hj' : ¬ Joined M K (M.vert e) (M.vert (M.flip d)) :=
          fun h => hj (h.trans ((joined_of_mem hd).symm hK))
        simp only [pot', if_neg hj, if_neg hj']
        exact hpot d hd
    · exact hnew
    · rw [hc.1 e, hnew, M.flip_flip, mul_inv_rev, inv_inv]
  rw [hγ.prod_map_eq_of_potential fun d hd => hstep d (hγK d hd), inv_mul_cancel]

/-- Vertices of one component of the map are joined in a set of darts that joins the two ends of
every edge. -/
theorem joined_of_mem_closure {K : Set D} (hK : ∀ d ∈ K, M.flip d ∈ K)
    (hspan : ∀ d, Joined M K (M.vert d) (M.vert (M.flip d))) {s : Equiv.Perm D}
    (hs : s ∈ Subgroup.closure {M.rot, M.flip}) (d : D) :
    Joined M K (M.vert d) (M.vert (s d)) := by
  induction hs using Subgroup.closure_induction generalizing d with
  | mem x hx =>
    rcases hx with rfl | hx
    · rw [vert_rot_eq]
      exact Relation.ReflTransGen.refl
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hspan d
  | one => exact Relation.ReflTransGen.refl
  | mul x y _ _ hx hy => exact (hy d).trans (hx (y d))
  | inv x _ hx =>
    have h := hx (x⁻¹ d)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    exact h.symm hK

/-- The edges of the faces of a set `S` that lies in a disc extend to a killing set `K` of edges
that joins any two vertices of one component of the surface. -/
theorem exists_kills_spanning {S : Set F} (hS : M.LiesInDisc S) :
    ∃ K : Set D, (∀ d ∈ K, M.flip d ∈ K) ∧
      (∀ d, M.face d ∈ S ∨ M.face (M.flip d) ∈ S → d ∈ K) ∧ Kills M K ∧
      ∀ s ∈ Subgroup.closure {M.rot, M.flip}, ∀ d,
        Joined M K (M.vert d) (M.vert (s d)) := by
  let P : Set D → Prop := fun K => (∀ d ∈ K, M.flip d ∈ K) ∧
    (∀ d, M.face d ∈ S ∨ M.face (M.flip d) ∈ S → d ∈ K) ∧ Kills M K
  have hne : {K | P K}.Nonempty :=
    ⟨{d | M.face d ∈ S ∨ M.face (M.flip d) ∈ S},
      fun d hd => by
        rcases hd with h | h
        · exact Or.inr (by rwa [M.flip_flip])
        · exact Or.inl h,
      fun _ hd => hd, kills_of_liesInDisc hS⟩
  obtain ⟨K, ⟨hK, hSK, hKills⟩, hmax⟩ := (Set.toFinite {K | P K}).exists_maximal hne
  refine ⟨K, hK, hSK, hKills, fun s hs d => joined_of_mem_closure hK (fun e => ?_) hs d⟩
  by_contra he
  have hsub := hmax (y := K ∪ {e, M.flip e}) ⟨fun x hx => ?_, fun x hx => Or.inl (hSK x hx),
    hKills.insert_edge hK he⟩ Set.subset_union_left
  · exact he (joined_of_mem (hsub (Or.inr (Set.mem_insert _ _))))
  · rcases hx with hx | rfl | rfl
    · exact Or.inl (hK x hx)
    · exact Or.inr (Set.mem_insert_of_mem _ rfl)
    · exact Or.inr (by rw [M.flip_flip]; exact Set.mem_insert _ _)

end LatticeConjectures.Surface
