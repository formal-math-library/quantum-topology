import Canon.Lemmas.LatticeConjectures.LevinWen.General.Net
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig

/-!
# What a non-zero vertex factor forces

A non-zero entry of the vertex factor of strings reads the labels of the old and of the new state
at each dart of the vertex from the bond at that dart, and the strings of the bond are those of
the two corners beside the edge.

## Main definitions

* `LatticeConjectures.LevinWenNet.leftCorner`, `rightCorner`: the corners beside a dart.
* `LatticeConjectures.LevinWenNet.BondFits`: the conditions at one dart.

## Main results

* `LatticeConjectures.LevinWenNet.bondFits_of_rootMatrix_ne_zero`
* `LatticeConjectures.LevinWenNet.bondFits_of_term_ne_zero`
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A non-zero entry of the corner between the first leg and the root. -/
theorem cornerL_ne_zero {s : M} {j k x' x : State T} (h : cornerL T s j k x' x ≠ 0) :
    j.1 = s ∧ k.1 = s ∧ x.1 = j.2.1 ∧ x'.1 = j.2.2.1 ∧ x.2.2.1 = k.2.1 ∧
      x'.2.2.1 = k.2.2.1 ∧ x'.2.1 = x.2.1 := by
  simp only [cornerL, Matrix.sum_apply] at h
  obtain ⟨⟨a, a', φ⟩, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨c, c', ψ⟩, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with hjk
  · simp only [FusionTheory.moveL, Matrix.sum_apply] at h
    obtain ⟨b, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.single_apply] at h
    split_ifs at h with hx
    · obtain ⟨rfl, rfl⟩ := hx
      rw [hjk.1, hjk.2]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- A non-zero entry of the corner between the two legs. -/
theorem cornerMid_ne_zero {s : M} {j k x' x : State T} (h : cornerMid T s j k x' x ≠ 0) :
    j.2.1 = T.dual s ∧ k.1 = s ∧ x.1 = j.1 ∧ x'.1 = j.2.2.1 ∧ x.2.1 = k.2.1 ∧
      x'.2.1 = k.2.2.1 ∧ x'.2.2.1 = x.2.2.1 := by
  simp only [cornerMid, Matrix.sum_apply] at h
  obtain ⟨⟨a, a', φ⟩, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨b, b', ψ⟩, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with hjk
  · simp only [FusionTheory.moveMid, Matrix.sum_apply] at h
    obtain ⟨c, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.single_apply] at h
    split_ifs at h with hx
    · obtain ⟨rfl, rfl⟩ := hx
      rw [hjk.1, hjk.2]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- A non-zero entry of the corner between the second leg and the root. -/
theorem cornerR_ne_zero {s : M} {j k x' x : State T} (h : cornerR T s j k x' x ≠ 0) :
    j.2.1 = T.dual s ∧ k.2.1 = T.dual s ∧ x.2.1 = j.1 ∧ x'.2.1 = j.2.2.1 ∧ x.2.2.1 = k.1 ∧
      x'.2.2.1 = k.2.2.1 ∧ x'.1 = x.1 := by
  simp only [cornerR, Matrix.sum_apply] at h
  obtain ⟨⟨b, b', φ⟩, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨c, c', ψ⟩, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with hjk
  · simp only [FusionTheory.moveR, Matrix.sum_apply] at h
    obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.single_apply] at h
    split_ifs at h with hx
    · obtain ⟨rfl, rfl⟩ := hx
      rw [hjk.1, hjk.2]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- The conditions that a non-zero vertex factor puts on the bond `m` at an edge with strings `p`
on the left and `q` on the right, whose label goes from `x` to `x'`. -/
def EdgeFits (T : FusionTheory M) (p q x x' : M) (m : Bond T) : Prop :=
  m.1.1 = p ∧ m.2.2.1 = T.dual q ∧ m.1.2.1 = x ∧ m.1.2.2.1 = m.2.1 ∧ m.2.2.2.1 = x'

/-- A non-zero entry of the three corners of a vertex fits the bonds at its three edges. -/
theorem vertexCore_ne_zero {s : M × M × M} {ga gb gc : Bond T} {x' x : State T}
    (h : vertexCore T s ga gb gc x' x ≠ 0) :
    EdgeFits T s.1 s.2.1 x.1 x'.1 ga ∧ EdgeFits T s.2.1 s.2.2 x.2.1 x'.2.1 gb ∧
      EdgeFits T s.1 s.2.2 x.2.2.1 x'.2.2.1 gc := by
  rw [vertexCore, Matrix.mul_apply] at h
  obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, hL⟩ := mul_ne_zero_iff.1 h
  rw [Matrix.mul_apply] at h1
  obtain ⟨z, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨hR, hM⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := cornerL_ne_zero hL
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := cornerMid_ne_zero hM
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := cornerR_ne_zero hR
  exact ⟨⟨l1, m1, l3.symm, l4.symm.trans m3, m4.symm.trans r7.symm⟩,
    ⟨m2, r1, m5.symm.trans l7, m6.symm.trans r3, r4.symm⟩,
    ⟨l2, r2, l5.symm, l6.symm.trans (m7.symm.trans r5), r6.symm⟩⟩

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {dir : E → D}

/-- The corner on the left of the edge of a dart, at the vertex of the dart. -/
def leftCorner (Γ : CombinatorialMapB D V E F) (dir : E → D) (d : D) : D :=
  if dir (Γ.edge d) = d then d else Γ.rot.symm d

/-- The corner on the right of the edge of a dart, at the vertex of the dart. -/
def rightCorner (Γ : CombinatorialMapB D V E F) (dir : E → D) (d : D) : D :=
  if dir (Γ.edge d) = d then Γ.rot.symm d else d

/-- The bond `g` fits the corner labels `σ` and the states `x'`, `x` at the dart `d`. -/
def BondFits (Γ : CombinatorialMapB D V E F) (dir : E → D) (σ : D → M) (g : Bond T)
    (x' x : State T) (d : D) : Prop :=
  EdgeFits T (σ (leftCorner Γ dir d)) (σ (rightCorner Γ dir d)) (stateLabel Γ dir x d)
    (stateLabel Γ dir x' d) g

/-- A non-zero entry of the vertex factor at a root fits the bond at every dart of its vertex. -/
theorem bondFits_of_rootMatrix_ne_zero (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent) {r : D}
    (hr : Γ.IsRoot dir r) {σ : D → M} {g : D → Bond T} {x' x : State T}
    (h : rootMatrix T Γ dir σ g r x' x ≠ 0) {d : D} (hd : Γ.vert d = Γ.vert r) :
    BondFits Γ dir σ (g d) x' x d := by
  obtain ⟨e0, e1, e2⟩ := stateLabel_root hb hΓ hr x
  obtain ⟨f0, f1, f2⟩ := stateLabel_root hb hΓ hr x'
  have hs : ∀ a, Γ.rot.symm a = Γ.rot (Γ.rot a) := fun a => by
    rw [Equiv.symm_apply_eq, hΓ.rot_rot_rot]
  have hr' := hr
  obtain ⟨hA, hB⟩ := hr'
  have h3 := hΓ.rot_rot_rot r
  have hcore : vertexCore T (cornerLabels Γ dir σ r) (g (Γ.firstLeg dir r))
      (g (Γ.secondLeg dir r)) (g r) x' x ≠ 0 := by
    intro h0
    apply h
    unfold rootMatrix
    split_ifs with ho
    · rw [Matrix.map_apply, h0, star_zero]
    · exact h0
  obtain ⟨ha, hb', hc⟩ := vertexCore_ne_zero hcore
  have key : BondFits Γ dir σ (g r) x' x r ∧
      BondFits Γ dir σ (g (Γ.firstLeg dir r)) x' x (Γ.firstLeg dir r) ∧
      BondFits Γ dir σ (g (Γ.secondLeg dir r)) x' x (Γ.secondLeg dir r) := by
    simp only [BondFits, e0, e1, e2, f0, f1, f2]
    by_cases ho : dir (Γ.edge r) = r
    · have hA' := hA.1 ho
      have hB' := hB.1 ho
      simp only [cornerLabels, leftCorner, rightCorner, firstLeg, secondLeg, ho, if_true, hA',
        hB', if_false, hs, h3] at ha hb' hc ⊢
      exact ⟨hc, ha, hb'⟩
    · have hA' : dir (Γ.edge (Γ.rot r)) = Γ.rot r := by_contra fun h => ho (hA.2 h)
      have hB' : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) :=
        by_contra fun h => ho (hB.2 h)
      simp only [cornerLabels, leftCorner, rightCorner, firstLeg, secondLeg, ho, if_false, hA',
        hB', if_true, hs, h3] at ha hb' hc ⊢
      exact ⟨hc, ha, hb'⟩
  obtain ⟨k0, k1, k2⟩ := key
  unfold firstLeg at k1
  unfold secondLeg at k2
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl
  · exact k0
  · split_ifs at k1 k2 <;> assumption
  · split_ifs at k1 k2 <;> assumption

variable [DecidableEq V]

/-- In a non-zero term of a string operator every dart at a vertex of the region fits. -/
theorem bondFits_of_term_ne_zero (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent) {W : Finset V}
    {σ : D → M} {g : D → Bond T} {y' y : V → State T}
    (h : ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
      rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r)) ≠ 0)
    {d : D} (hd : Γ.vert d ∈ W) :
    BondFits Γ dir σ (g d) (y' (Γ.vert d)) (y (Γ.vert d)) d := by
  obtain ⟨r, ⟨hv, hr⟩, -⟩ := hb.existsUnique_isRoot hΓ (Γ.vert d)
  have hne := Finset.prod_ne_zero_iff.1 h r
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hv ▸ hd⟩)
  rw [hv] at hne
  exact bondFits_of_rootMatrix_ne_zero hb hΓ hr hne hv.symm

end LatticeConjectures.LevinWenNet
