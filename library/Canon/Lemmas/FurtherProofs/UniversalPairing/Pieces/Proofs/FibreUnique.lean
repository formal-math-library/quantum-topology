/-
Fibre classes with a large common stabiliser are equal.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreTree

/-!
# A fibre class is known by a large subgroup of its stabiliser

A group acts on a tree so that elements fixing one edge commute, elements of infinite order fix only
vertices at a bounded distance, and the stabiliser of every vertex has at most one fibre class.  The
group of a closed three-manifold acts so on the tree of a least family of tori.  Then every fibre
class has its vertex, fixed by the stabiliser of the class, and two fibre classes whose stabilisers
have a large intersection are equal.  So two elements of infinite order that commute with one large
subgroup have a common power.

## Main definitions

* `UniversalPairing.IsFibreTree`: these actions.

## Main results

* `UniversalPairing.IsFibreTree.exists_stabilizer_le`: the vertex of a fibre class.
* `UniversalPairing.IsFibreTree.eq_of_isLarge`: uniqueness.
* `UniversalPairing.IsFibreTree.finite_orbits`: finitely many fibre classes up to conjugation.
* `UniversalPairing.IsFibreTree.mk_eq_mk`: elements that commute with one large subgroup.
-/

open SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

variable (G T) in
/-- An action on a tree without inversions such that elements fixing one edge commute, elements of
infinite order fix only vertices at a bounded distance, and every vertex has at most one fibre
class. -/
structure IsFibreTree : Prop extends IsCommutativeTree G T where
  /-- No element exchanges two neighbours. -/
  noInversion : NoInversion G T
  /-- The vertices that are fixed by an element of infinite order are at a bounded distance. -/
  exists_dist_le : ∃ B, ∀ g : G, ¬ IsOfFinOrder g → ∀ v w : V, g • v = v → g • w = w →
    T.dist v w ≤ B
  /-- The stabiliser of a vertex has at most one fibre class. -/
  subsingleton (v : V) : Subsingleton (FibreClass (stabilizer G v))

namespace IsFibreTree

/-- **The vertex of a fibre class**: it is fixed by the stabiliser of the class. -/
theorem exists_stabilizer_le (hT : IsFibreTree G T) {c : PowerClass G} (hc : IsFibreClass c) :
    ∃ v : V, stabilizer G c ≤ stabilizer G v := by
  obtain ⟨B, hB⟩ := hT.exists_dist_le
  have hbdd : ∀ x ∈ {v | c.Meets (stabilizer G v)}, ∀ y ∈ {v | c.Meets (stabilizer G v)},
      T.dist x y ≤ B := fun x hx y hy => by
    obtain ⟨h, ⟨h1, h2⟩, e⟩ := PowerClass.Meets.exists_mem_inf hx hy
    refine hB h (fun hh => hc.ne_one ?_) x y h1 h2
    obtain ⟨n, hn, hh⟩ := isOfFinOrder_iff_pow_eq_one.1 hh
    rw [← e]
    exact PowerClass.mk_eq_mk_one.2 ⟨n, by exact_mod_cast hn.ne', by rw [zpow_natCast, hh]⟩
  have hinv : NoInversion (stabilizer G c) T := fun g _ _ h => hT.noInversion (g : G) h
  obtain ⟨v, hv⟩ := exists_fixed_of_bounded (G := stabilizer G c) hT.isTree
    (fun g _ _ h => hT.adj_smul (g : G) h) hinv (hc.exists_meets hT.toIsCommutativeTree) hbdd
    fun g x hx => by
      have := (PowerClass.meets_stabilizer_smul (c := c) (v := x) (g : G)).2 hx
      rwa [mem_stabilizer_iff.1 g.2] at this
  exact ⟨v, fun g hg => hv ⟨g, hg⟩⟩

/-- There is one fibre class at a vertex. -/
theorem eq_of_stabilizer_le (hT : IsFibreTree G T) {c d : PowerClass G} (hc : IsFibreClass c)
    (hd : IsFibreClass d) {v : V} (hcv : stabilizer G c ≤ stabilizer G v)
    (hdv : stabilizer G d ≤ stabilizer G v) : c = d := by
  -- the classes of the vertex group
  have key : ∀ {c : PowerClass G}, IsFibreClass c → stabilizer G c ≤ stabilizer G v →
      ∃ c' : FibreClass (stabilizer G v), c'.1.map (stabilizer G v).subtype = c := by
    intro c hc hv
    obtain ⟨h, rfl⟩ := PowerClass.mk_surjective c
    have hinj := (stabilizer G v).subtype_injective
    refine ⟨⟨.mk ⟨h, hv (PowerClass.mem_stabilizer_self h)⟩, fun e => hc.ne_one ?_, ?_⟩, rfl⟩
    · exact congrArg (PowerClass.map (stabilizer G v).subtype) e
    · rw [← isLarge_map_iff hinj]
      refine hc.isLarge.mono fun g hg => ⟨⟨g, hv hg⟩, ?_, rfl⟩
      exact PowerClass.map_injective hinj ((PowerClass.map_smul _ _ _).trans hg)
  obtain ⟨c', rfl⟩ := key hc hcv
  obtain ⟨d', rfl⟩ := key hd hdv
  have := hT.subsingleton v
  rw [Subsingleton.elim c' d']

/-- **Fibre classes whose stabilisers have a large intersection are equal.** -/
theorem eq_of_isLarge (hT : IsFibreTree G T) {c d : PowerClass G} (hc : IsFibreClass c)
    (hd : IsFibreClass d) (hcd : IsLarge (stabilizer G c ⊓ stabilizer G d)) : c = d := by
  obtain ⟨v, hv⟩ := hT.exists_stabilizer_le hc
  obtain ⟨w, hw⟩ := hT.exists_stabilizer_le hd
  obtain rfl : v = w := by
    by_contra hvw
    obtain ⟨a, ha, b, hb, hab⟩ := hcd.exists_not_commute
    exact hab (commute_of_fix_two hT.isTree hT.adj_smul hT.commute hvw
      (hv (mul_mem ha.1 ha.1)) (hw (mul_mem ha.2 ha.2)) (hv (mul_mem hb.1 hb.1))
      (hw (mul_mem hb.2 hb.2)))
  exact hT.eq_of_stabilizer_le hc hd hv hw

/-- **Finitely many fibre classes up to conjugation**, when there are finitely many vertices. -/
theorem finite_orbits (hT : IsFibreTree G T) {s : Set V} (hs : s.Finite)
    (hall : ∀ v, ∃ g : G, g • v ∈ s) : Finite (orbitRel.Quotient G (FibreClass G)) := by
  have := hs.to_subtype
  have key : ∀ c : FibreClass G, ∃ (g : G) (v : s), stabilizer G (g • c.1) ≤ stabilizer G v.1 :=
    fun c => by
      obtain ⟨v, hv⟩ := hT.exists_stabilizer_le c.2
      obtain ⟨g, hg⟩ := hall v
      refine ⟨g, ⟨_, hg⟩, ?_⟩
      rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj]
      exact Subgroup.map_mono hv
  choose g v hv using key
  refine Finite.of_injective (fun q : orbitRel.Quotient G (FibreClass G) => v q.out)
    fun q q' h => ?_
  have h : g q.out • q.out = g q'.out • q'.out := Subtype.ext
    (hT.eq_of_stabilizer_le (q.out.2.smul _) (q'.out.2.smul _) (hv _)
      ((hv _).trans (congrArg (fun w : s => stabilizer G w.1) h).ge))
  rw [← q.out_eq, ← q'.out_eq]
  exact Quotient.sound ⟨(g q.out)⁻¹ * g q'.out, by simp [mul_smul, ← h]⟩

/-- **Elements of infinite order that commute with one large subgroup have a common power.** -/
theorem mk_eq_mk (hT : IsFibreTree G T) {K : Subgroup G} (hK : IsLarge K) {h k : G}
    (hh : ¬ IsOfFinOrder h) (hk : ¬ IsOfFinOrder k) (hKh : ∀ x ∈ K, Commute x h)
    (hKk : ∀ x ∈ K, Commute x k) : PowerClass.mk h = .mk k := by
  have hle : ∀ {h : G}, (∀ x ∈ K, Commute x h) → K ≤ stabilizer G (PowerClass.mk h) :=
    fun {h} hh x hx => PowerClass.mem_stabilizer_mk.2
      ⟨1, 1, one_ne_zero, one_ne_zero, by rw [zpow_one, (hh x hx).eq, mul_inv_cancel_right]⟩
  have hcl : ∀ {h : G}, ¬ IsOfFinOrder h → (∀ x ∈ K, Commute x h) →
      IsFibreClass (PowerClass.mk h) := fun {h} h1 h2 => ⟨fun e => h1 ?_, hK.mono (hle h2)⟩
  · exact hT.eq_of_isLarge (hcl hh hKh) (hcl hk hKk) (hK.mono (le_inf (hle hKh) (hle hKk)))
  · obtain ⟨m, hm, e⟩ := PowerClass.mk_eq_mk_one.1 e
    exact isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, e⟩

end IsFibreTree

end UniversalPairing
