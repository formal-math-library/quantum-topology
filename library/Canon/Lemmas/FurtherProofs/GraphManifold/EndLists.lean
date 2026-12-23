/-
The ends and exceptional fibres of the blocks of a tree of pieces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.ClosedBlock
import Canon.Lemmas.FurtherProofs.GraphManifold.TautNode

/-!
# The ends of a block behind a torus

A tree of pieces is glued to a pair of pants times the circle.  The pieces of the tree whose fibre
is that of the pair of pants form a part of a block.  The curves round the ends and the exceptional
fibres of this part are put together from those of the subtrees.

## Main definitions

* `GraphManifold.IsEndList`: the list of these curves, and what they say about the slopes.

## Main results

* `GraphManifold.isEndList_singleton`: a torus that is an end of the block.
* `GraphManifold.isEndList_node`: the list at a node.
-/

open Function Set FurtherProofs.GraphManifold.LeafOrder
open scoped OnePoint Pointwise

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {L : Type u} [PartialOrder L] {G : Type u} [Group G] {ρ : G →* (L ≃o L)}
  {g : Lattice →* G} {A B C : Gluing} {D : Set (OnePoint ℝ)} {z : G} {l l' : List G}

/-- The inverse gluing in coordinates. -/
theorem Gluing.toAdd_symm_hom (C : Gluing) (v : Lattice) : (C.symm.hom v).toAdd =
    ![-C.1 1 1 * v.toAdd 0 + C.1 0 1 * v.toAdd 1, C.1 1 0 * v.toAdd 0 - C.1 0 0 * v.toAdd 1] := by
  rw [Gluing.toAdd_hom]
  simp [Gluing.symm, Matrix.adjugate_fin_two, sub_eq_add_neg]

open Classical in
variable (ρ g C D z l l') in
/-- A tree with the map `g` of its boundary torus is glued by `C` to a pair of pants times the
circle with the fibre `z`, and `D` are the slopes of the tree.  The elements of `l` are the curves
round the ends and the exceptional fibres of those pieces of the tree that have the same fibre, and
those of `l'` generate the groups of these places. -/
structure IsEndList : Prop where
  apply_fibre : g (C.symm.hom (.ofAdd ![0, 1])) = z
  commute : ∀ x ∈ l, Commute x z
  exists_prod : ∃ k : ℤ, l.prod = g (C.symm.hom (.ofAdd ![1, k]))
  isPlace : List.Forall₂ (IsPlace ρ z) l l'
  exists_isLeafSlope : ∀ J : Set L, IsLine J → (∀ x ∈ z :: l, ∀ j, ρ x j ∈ J ↔ j ∈ J) →
    ∃ r ∈ D, Injective g → IsLeafSlope (ρ.comp g) r
  infty_mem : 1 ≤ l.countP (fun x => IsVertical (ρ z) (ρ x)) → C.toGL • ∞ ∈ D
  eq_univ : 2 ≤ l.countP (fun x => IsVertical (ρ z) (ρ x)) → D = univ

/-- If two independent elements of the group of a torus do not alternate, then no element does. -/
theorem not_alternates_of_ne [IsLeafOrder L] {ψ : Lattice →* (L ≃o L)} {v w : Lattice}
    (hv : ¬ Alternates (ψ v)) (hw : ¬ Alternates (ψ w))
    (h : v.toAdd 0 * w.toAdd 1 - v.toAdd 1 * w.toAdd 0 ≠ 0) (u : Lattice) :
    ¬ Alternates (ψ u) := by
  intro hu
  obtain ⟨x, -⟩ := not_forall.1 hv
  obtain ⟨φ, h1, h2, -⟩ := exists_hom_of_alternates ψ (fun _ => Commute.all _ _) hu x
  have h3 (w) : (φ w).toAdd = w.toAdd 0 * (φ (.ofAdd ![1, 0])).toAdd +
      w.toAdd 1 * (φ (.ofAdd ![0, 1])).toAdd := by
    conv_lhs => rw [map_eq_zpow_mul_zpow φ]
    simp
  have h4 := h3 v
  have h5 := h3 w
  rw [not_not.1 fun h => hv (h2 v h), toAdd_one] at h4
  rw [not_not.1 fun h => hw (h2 w h), toAdd_one] at h5
  refine h1 (Multiplicative.toAdd.injective ?_)
  rw [h3, toAdd_one]
  generalize (φ (.ofAdd ![1, 0])).toAdd = a at *
  generalize (φ (.ofAdd ![0, 1])).toAdd = b at *
  have h6 : a = 0 := (mul_eq_zero.1 (show (v.toAdd 0 * w.toAdd 1 - v.toAdd 1 * w.toAdd 0) * a = 0 by
    linear_combination v.toAdd 1 * h5 - w.toAdd 1 * h4)).resolve_left h
  have h7 : b = 0 := (mul_eq_zero.1 (show (v.toAdd 0 * w.toAdd 1 - v.toAdd 1 * w.toAdd 0) * b = 0 by
    linear_combination w.toAdd 0 * h4 - v.toAdd 0 * h5)).resolve_left h
  rw [h6, h7]
  ring

variable [IsLeafOrder L]

omit [IsLeafOrder L] in
/-- The inverse of a place. -/
theorem IsPlace.inv {s n : G} (h : IsPlace ρ z s n) : IsPlace ρ z⁻¹ s⁻¹ n⁻¹ := by
  have h1 : Alternates (ρ s⁻¹) ↔ Alternates (ρ s) := by rw [map_inv, alternates_inv]
  refine h.imp (fun h => ⟨h1.not.2 h.1, congrArg _ h.2⟩) fun ⟨h2, h3, b, hb⟩ => ⟨h1.2 h2, ?_, b, ?_⟩
  · rw [inv_inv, inv_inv, ← h3]
    group
  · have h4 : SemiconjBy n z z⁻¹ := mul_inv_eq_iff_eq_mul.1 h3
    have h5 : Commute (n ^ 2) z := pow_two n ▸ (inv_inv z ▸ h4.inv_right).mul_left h4
    rw [hb, mul_inv_rev, inv_pow, inv_zpow, (h5.zpow_right b).inv_inv.eq]

omit [IsLeafOrder L] in
open Classical in
/-- The places with the opposite orientation. -/
theorem IsEndList.inv (h : IsEndList ρ g C D z l l') (hA : A.1 = -C.1) :
    IsEndList ρ g A D z⁻¹ (l.map (·⁻¹)).reverse (l'.map (·⁻¹)).reverse := by
  have h1 (v) : A.symm.hom v = (C.symm.hom v)⁻¹ := by
    refine Multiplicative.toAdd.injective ?_
    ext i
    fin_cases i <;> simp [Gluing.toAdd_symm_hom, hA] <;> ring
  have h2 : A.toGL • (∞ : OnePoint ℝ) = C.toGL • ∞ := by
    have h3 (A : Gluing) : A.toGL • (∞ : OnePoint ℝ) = if (A.1 0 1 : ℝ) = 0 then ∞ else
      ((A.1 0 0 / A.1 0 1 : ℝ) : OnePoint ℝ) := OnePoint.smul_infty_eq_ite _
    simp [h3, hA]
  have h3 : (l.map (·⁻¹)).reverse.countP (fun x => IsVertical (ρ z⁻¹) (ρ x)) ≤
      l.countP fun x => IsVertical (ρ z) (ρ x) := by
    rw [List.countP_reverse, List.countP_map]
    refine List.countP_mono_left fun x _ hx => ?_
    simp only [comp_apply, map_inv, decide_eq_true_eq] at hx ⊢
    exact hx.of_inv.imp_left fun ⟨j, hj, hj'⟩ => ⟨j, ((ρ z).symm_apply_eq.1 hj).symm, hj'⟩
  obtain ⟨k, hk⟩ := h.exists_prod
  refine ⟨?_, ?_, ⟨k, ?_⟩, ?_, fun J hJ hJ' => h.exists_isLeafSlope J hJ ?_, fun h4 => ?_,
    fun h4 => ?_⟩
  · rw [h1, map_inv, h.apply_fibre]
  · simp only [List.mem_reverse, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact (h.commute x hx).inv_inv
  · rw [← List.prod_inv_reverse, hk, h1, map_inv]
  · rw [List.forall₂_reverse_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.isPlace.imp fun _ _ h => h.inv
  · have h5 {x : G} (hx : ∀ j, ρ x⁻¹ j ∈ J ↔ j ∈ J) (j) : ρ x j ∈ J ↔ j ∈ J := by
      rw [← hx, ← RelIso.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    refine List.forall_mem_cons.2 ⟨h5 (hJ' _ List.mem_cons_self), fun x hx => h5 (hJ' _ ?_)⟩
    simpa using .inr hx
  · exact h2 ▸ h.infty_mem (h4.trans h3)
  · exact h.eq_univ (h4.trans h3)

/-- If the outer fibre is vertical, it is the slope of the torus. -/
theorem isLeafSlope_of_isVertical (hz : ¬ Alternates (ρ (g (C.symm.hom (.ofAdd ![0, 1])))))
    (h : IsVertical (ρ (g (C.symm.hom (.ofAdd ![0, 1])))) (ρ (g (C.symm.hom (.ofAdd ![1, 0]))))) :
    IsLeafSlope (ρ.comp g) (C.toGL • ∞) := by
  rw [← isLeafSlope_comp_gluing C.symm, C.symm_smul_smul]
  exact (isLeafSlope_infty_iff hz).2 h

/-- The curve round an exceptional fibre is not vertical. -/
theorem IsCone.not_isVertical {c : G} (h : IsCone z c) (hc : Commute c z)
    (hz : ¬ Alternates (ρ z)) : ¬ IsVertical (ρ z) (ρ c) := by
  obtain ⟨a, ha, h⟩ := h
  rintro (⟨x, hx, hx'⟩ | h')
  · have h1 : (ρ c ^ a) x = x := by
      obtain ⟨i, hi⟩ := h
      rw [← map_pow, ← hi, map_zpow]
      exact (MulAction.stabilizer (L ≃o L) x).zpow_mem hx i
    have key {e : L ≃o L} (h1 : (e ^ a) x = x) (h2 : x < e x) : False := by
      have h3 := LeafOrder.pow_le_pow h2.le (Nat.one_le_iff_ne_zero.2 ha)
      rw [pow_one, h1] at h3
      exact h3.not_gt h2
    rcases hx' with hx' | hx'
    · exact key h1 hx'
    · refine key (e := (ρ c)⁻¹) ?_ ((ρ c).lt_symm_apply.2 hx')
      rw [inv_pow]
      exact (ρ c ^ a).symm_apply_eq.2 h1.symm
  · exact ha (eq_zero_of_pow_mem h' hc hz h)

/-- An exceptional fibre. -/
theorem isEndList_solid {e : Multiplicative ℤ →* G} (hg : ∀ v, g v = e (.ofAdd (v.toAdd 1)))
    (hC : C.1 0 0 ≠ 0) (hz : ¬ Alternates (ρ (g (C.symm.hom (.ofAdd ![0, 1]))))) :
    IsEndList ρ g C (Code.solid.slopes False) (g (C.symm.hom (.ofAdd ![0, 1])))
        [g (C.symm.hom (.ofAdd ![1, 0]))] [g (C.symm.hom (.ofAdd ![1, 0]))] ∧
      IsCone (g (C.symm.hom (.ofAdd ![0, 1]))) (g (C.symm.hom (.ofAdd ![1, 0]))) := by
  have hc : Commute (g (C.symm.hom (.ofAdd ![1, 0]))) (g (C.symm.hom (.ofAdd ![0, 1]))) :=
    (Commute.all _ _).map g
  have h1 : IsCone (g (C.symm.hom (.ofAdd ![0, 1]))) (g (C.symm.hom (.ofAdd ![1, 0]))) := by
    refine ⟨(C.1 0 0).natAbs, Int.natAbs_ne_zero.2 hC, ?_⟩
    have h2 : g (C.symm.hom (.ofAdd ![1, 0])) ^ C.1 0 0 ∈
        Subgroup.zpowers (g (C.symm.hom (.ofAdd ![0, 1]))) := ⟨-C.1 1 0, by
      simp only [hg, ← map_zpow, ← ofAdd_zsmul]
      congr 2
      simp [Gluing.toAdd_symm_hom, mul_comm]⟩
    rcases Int.natAbs_eq (C.1 0 0) with h3 | h3
    · rwa [h3, zpow_natCast] at h2
    · rwa [h3, zpow_neg, zpow_natCast, inv_mem_iff] at h2
  have h2 := h1.not_isVertical hc hz
  refine ⟨⟨rfl, by simpa using hc, ⟨0, by simp⟩, ?_, fun _ _ _ => ⟨_, rfl, fun h => ?_⟩, ?_, ?_⟩,
    h1⟩
  · simpa using .inl ⟨fun h => h2 (.inr h), rfl⟩
  · have h3 := @h (.ofAdd ![1, 0]) 1 (by simp [hg])
    simpa using congrFun (congrArg Multiplicative.toAdd h3) 0
  · simp [h2]
  · simp [h2]

variable [Nonempty L]

/-- **An end of a block**: a torus, or a crosscap. -/
theorem isEndList_singleton (hρ : IsTautAction ρ) (hg : Injective g)
    (hz : ¬ Alternates (ρ (g (C.symm.hom (.ofAdd ![0, 1]))))) {n : G}
    (hn : IsPlace ρ (g (C.symm.hom (.ofAdd ![0, 1]))) (g (C.symm.hom (.ofAdd ![1, 0]))) n)
    (hD : ∀ r, IsLeafSlope (ρ.comp g) r → r ∈ D) :
    IsEndList ρ g C D (g (C.symm.hom (.ofAdd ![0, 1]))) [g (C.symm.hom (.ofAdd ![1, 0]))] [n] := by
  refine ⟨rfl, fun x hx => ?_, ⟨0, by simp⟩, by simpa using hn, fun _ _ _ => ?_, fun h => ?_,
    fun h => absurd (h.trans List.countP_le_length) (by simp)⟩
  · rw [List.mem_singleton.1 hx]
    exact (Commute.all _ _).map g
  · obtain ⟨r, hr⟩ := exists_isLeafSlope (hρ.exists_comp_ne hg)
    exact ⟨r, hD r hr, fun _ => hr⟩
  · refine hD _ (isLeafSlope_of_isVertical hz ?_)
    obtain ⟨x, hx, h1⟩ := List.countP_pos_iff.1 h
    rw [List.mem_singleton.1 hx] at h1
    simpa using h1

/-! ### Nodes -/

section Node

variable {R r s : Code} {p : PantsGroup →* G}

/-- A family of slopes at the root of a tree whose outer torus is not filled. -/
theorem Code.mem_slopes_of_isCoherent {σ : Fin 3 → OnePoint ℝ} (hR : R ≠ .solid)
    (h : IsCoherent (solidSlots fun i => some ((![R, r, s] : Fin 3 → Code) i)) σ)
    (h1 : A.toGL • σ 1 ∈ r.slopes False) (h2 : B.toGL • σ 2 ∈ s.slopes False) :
    σ 0 ∈ (Code.node A r B s).slopes False := by
  refine ⟨σ 1, σ 2, h1, h2, ?_⟩
  convert h using 1
  · ext j
    fin_cases j <;> simp [solidSlots, hR]
  · ext j
    fin_cases j <;> rfl

/-- **The slope of the outer torus belongs to the tree**, if the group of the root keeps a line or
its fibre alternates. -/
theorem IsNodeGroup.mem_slopes
    (h : IsNodeGroup ![C, A, B] (fun i => some ((![R, r, s] : Fin 3 → Code) i)) G p)
    (hA : IsReducedAt ![C, A, B] fun i => some ((![R, r, s] : Fin 3 → Code) i))
    (hρ : IsTautAction ρ) (hR : R ≠ .solid)
    (hJ : Alternates (ρ (p (1, .ofAdd 1))) ∨ ∃ J : Set L, IsLine J ∧ ∀ g x, ρ (p g) x ∈ J ↔ x ∈ J)
    {a b c : OnePoint ℝ} (ha : IsLeafSlope (ρ.comp (p.comp (peripheral 0))) a)
    (hb : b ∈ r.slopes False)
    (hb' : r ≠ .solid → IsLeafSlope (ρ.comp ((p.comp (peripheral 1)).comp A.hom)) b)
    (hc : c ∈ s.slopes False)
    (hc' : s ≠ .solid → IsLeafSlope (ρ.comp ((p.comp (peripheral 2)).comp B.hom)) c) :
    a ∈ (Code.node A r B s).slopes False := by
  rw [← smul_inv_smul A.toGL b] at hb hb'
  rw [← smul_inv_smul B.toGL c] at hc hc'
  refine Code.mem_slopes_of_isCoherent (σ := ![a, A.toGL⁻¹ • b, B.toGL⁻¹ • c]) hR
    (h.isCoherent hA hρ hJ (fun i hi => ?_) fun i hi => ?_) hb hc
  · fin_cases i
    exacts [absurd hi hR, isOnLine_meridian ((hA 1 _ rfl).2 hi) ((show r = .solid from hi) ▸ hb),
      isOnLine_meridian ((hA 2 _ rfl).2 hi) ((show s = .solid from hi) ▸ hc)]
  · fin_cases i
    exacts [ha, (isLeafSlope_comp_gluing A).1 (hb' hi), (isLeafSlope_comp_gluing B).1 (hc' hi)]

omit [IsLeafOrder L] [Nonempty L] in
/-- A line that is kept by the fibre and the places of a node is kept by its group. -/
theorem IsEndList.map_mem_iff {x x' y y' : List G} {E F : Set (OnePoint ℝ)}
    (hx : IsEndList ρ ((p.comp (peripheral 1)).comp A.hom) A E (p (1, .ofAdd 1)) x x')
    (hy : IsEndList ρ ((p.comp (peripheral 2)).comp B.hom) B F (p (1, .ofAdd 1)) y y') {J : Set L}
    (hJ : ∀ w ∈ p (1, .ofAdd 1) :: (x ++ y), ∀ j, ρ w j ∈ J ↔ j ∈ J) (w : PantsGroup) (j : L) :
    ρ (p w) j ∈ J ↔ j ∈ J := by
  let K := ((MulAction.stabilizer (L ≃o L) J).comap ρ).comap p
  have hK {w} : w ∈ K ↔ ∀ j, ρ (p w) j ∈ J ↔ j ∈ J := MulAction.mem_stabilizer_set
  have h1 {l : List G} (hl : ∀ w ∈ l, ∀ j, ρ w j ∈ J ↔ j ∈ J) :
      l.prod ∈ (MulAction.stabilizer (L ≃o L) J).comap ρ :=
    list_prod_mem fun w hw => MulAction.mem_stabilizer_set.2 (hl w hw)
  obtain ⟨k, hk⟩ := hx.exists_prod
  obtain ⟨m, hm⟩ := hy.exists_prod
  refine hK.1 (eq_top_of_mem (S := K) (hK.2 (hJ _ List.mem_cons_self)) (fun i hi => ?_) ▸
    Subgroup.mem_top w) j
  match i, hi with
  | 1, _ =>
    refine ⟨k, ?_⟩
    have h2 := h1 (l := x) fun w hw => hJ w (by simp [hw])
    rwa [hk, MonoidHom.comp_apply, A.hom_symm_hom] at h2
  | 2, _ =>
    refine ⟨m, ?_⟩
    have h2 := h1 (l := y) fun w hw => hJ w (by simp [hw])
    rwa [hm, MonoidHom.comp_apply, B.hom_symm_hom] at h2

omit [IsLeafOrder L] [Nonempty L] in
/-- The product of the places of a node. -/
theorem IsEndList.exists_prod_append {x x' y y' : List G} {E F : Set (OnePoint ℝ)}
    (hx : IsEndList ρ ((p.comp (peripheral 1)).comp A.hom) A E (p (1, .ofAdd 1)) x x')
    (hy : IsEndList ρ ((p.comp (peripheral 2)).comp B.hom) B F (p (1, .ofAdd 1)) y y') :
    ∃ k : ℤ, (x ++ y).prod = p (peripheral 0 (.ofAdd ![-1, k])) := by
  obtain ⟨k, hk⟩ := hx.exists_prod
  obtain ⟨m, hm⟩ := hy.exists_prod
  refine ⟨k + m, ?_⟩
  rw [List.prod_append, hk, hm]
  simp [Gluing.hom_symm_hom, ← map_mul, peripheral, boundaryWord, ← ofAdd_add]

variable {x x' y y' : List G} {a : OnePoint ℝ}

/-- The slope of the outer torus belongs to the tree if the fibre and the places of the root keep a
line. -/
theorem IsEndList.mem_slopes_of_isLine
    (h : IsNodeGroup ![C, A, B] (fun i => some ((![R, r, s] : Fin 3 → Code) i)) G p)
    (hA : IsReducedAt ![C, A, B] fun i => some ((![R, r, s] : Fin 3 → Code) i))
    (hρ : IsTautAction ρ) (hR : R ≠ .solid)
    (hx : IsEndList ρ ((p.comp (peripheral 1)).comp A.hom) A (r.slopes False) (p (1, .ofAdd 1)) x
      x')
    (hy : IsEndList ρ ((p.comp (peripheral 2)).comp B.hom) B (s.slopes False) (p (1, .ofAdd 1)) y
      y') {J : Set L} (hJ : IsLine J)
    (hJ' : ∀ w ∈ p (1, .ofAdd 1) :: (x ++ y), ∀ j, ρ w j ∈ J ↔ j ∈ J)
    (ha : IsLeafSlope (ρ.comp (p.comp (peripheral 0))) a) :
    a ∈ (Code.node A r B s).slopes False := by
  obtain ⟨b, hb, hb'⟩ := hx.exists_isLeafSlope J hJ fun w hw => hJ' w (by
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    exact hw.imp_right .inl)
  obtain ⟨c, hc, hc'⟩ := hy.exists_isLeafSlope J hJ fun w hw => hJ' w (by
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    exact hw.imp_right .inr)
  exact h.mem_slopes hA hρ hR (.inr ⟨J, hJ, hx.map_mem_iff hy hJ'⟩) ha hb
    (fun hr => hb' ((h.injective_of_ne_solid hA (i := 1) (by simpa using hr)).comp A.hom_injective))
    hc fun hs =>
      hc' ((h.injective_of_ne_solid hA (i := 2) (by simpa using hs)).comp B.hom_injective)

omit [IsLeafOrder L] [Nonempty L] in
open Classical in
/-- A slope belongs to the tree if there are two vertical places, of which one may be the outer
torus if the slope is the fibre. -/
theorem IsEndList.mem_slopes_of_isVertical (hR : R ≠ .solid)
    (hx : IsEndList ρ ((p.comp (peripheral 1)).comp A.hom) A (r.slopes False) (p (1, .ofAdd 1)) x
      x')
    (hy : IsEndList ρ ((p.comp (peripheral 2)).comp B.hom) B (s.slopes False) (p (1, .ofAdd 1)) y
      y') {n : ℕ} (hn : n ≤ 1) (hn' : 1 ≤ n → a = ∞)
    (h : 2 ≤ n + (x ++ y).countP fun w => IsVertical (ρ (p (1, .ofAdd 1))) (ρ w)) :
    a ∈ (Code.node A r B s).slopes False := by
  obtain ⟨b, hb⟩ := r.nonempty_slopes
  obtain ⟨c, hc⟩ := s.nonempty_slopes
  rw [← smul_inv_smul A.toGL b] at hb
  rw [← smul_inv_smul B.toGL c] at hc
  rw [List.countP_append, ← add_assoc] at h
  obtain ⟨σ, hσ, hσ'⟩ := exists_isCoherent_of_infty
    (solidSlots fun i => some ((![R, r, s] : Fin 3 → Code) i))
    (E := ![{a}, {x | A.toGL • x ∈ r.slopes False}, {x | B.toGL • x ∈ s.slopes False}])
    (n := ![n, x.countP fun w => IsVertical (ρ (p (1, .ofAdd 1))) (ρ w),
      y.countP fun w => IsVertical (ρ (p (1, .ofAdd 1))) (ρ w)])
    (fun | 0 => singleton_nonempty a | 1 => ⟨_, hb⟩ | 2 => ⟨_, hc⟩)
    (fun | 0 => fun h => (hn' h).symm | 1 => hx.infty_mem | 2 => hy.infty_mem)
    (fun | 0 => fun h => absurd (h.trans hn) (by simp)
         | 1 => fun h => eq_univ_of_forall fun _ => hx.eq_univ h ▸ mem_univ _
         | 2 => fun h => eq_univ_of_forall fun _ => hy.eq_univ h ▸ mem_univ _) h
  exact (show σ 0 = a from hσ 0) ▸ Code.mem_slopes_of_isCoherent hR hσ' (hσ 1) (hσ 2)

/-- **The slope of an end of a block belongs to the tree behind it**, if no element of the torus
alternates. -/
theorem IsEndList.mem_slopes
    (h : IsNodeGroup ![C, A, B] (fun i => some ((![R, r, s] : Fin 3 → Code) i)) G p)
    (hA : IsReducedAt ![C, A, B] fun i => some ((![R, r, s] : Fin 3 → Code) i))
    (hρ : IsTautAction ρ) (hR : R ≠ .solid)
    (hx : IsEndList ρ ((p.comp (peripheral 1)).comp A.hom) A (r.slopes False) (p (1, .ofAdd 1)) x
      x')
    (hy : IsEndList ρ ((p.comp (peripheral 2)).comp B.hom) B (s.slopes False) (p (1, .ofAdd 1)) y
      y') (hxy : IsFreeList (p (1, .ofAdd 1)) (x' ++ y'))
    (h0 : ∀ v, ¬ Alternates (ρ (p (peripheral 0 v))))
    (ha : IsLeafSlope (ρ.comp (p.comp (peripheral 0))) a) :
    a ∈ (Code.node A r B s).slopes False := by
  have hinj : Injective (p.comp (peripheral 0)) := h.injective_of_ne_solid hA (by simpa using hR)
  obtain ⟨k, hk⟩ := hx.exists_prod_append hy
  have hfib := comp_peripheral_fibre p 0
  have hh : ¬ Alternates (ρ (p (1, .ofAdd 1))) := hfib ▸ h0 _
  have key := hxy.exists_isLine_or_isVertical (List.rel_append hx.isPlace hy.isPlace)
    (List.forall_mem_append.2 ⟨hx.commute, hy.commute⟩) hρ.eq_one_of_pow
    (h.apply_fibre_ne_one hA hρ) (fun n ⟨m, hm⟩ => ?_) hρ.exists_ne hh (hk ▸ h0 _)
  · rcases key with ⟨J, hJ, hJ'⟩ | hV
    · exact hx.mem_slopes_of_isLine h hA hρ hR hy hJ hJ' ha
    · by_cases hv : IsVertical (ρ (p (1, .ofAdd 1))) (ρ (x ++ y).prod)
      · refine hx.mem_slopes_of_isVertical hR hy le_rfl (fun _ => ?_) ?_
        · refine ha.eq (hρ.exists_comp_ne hinj) ((isLeafSlope_infty_iff (h0 _)).2 ?_)
          refine .of_mul_zpow (b := -k) ((Commute.all _ _).map _) (h0 _) (.of_inv ?_)
          have h1 : (.ofAdd ![-1, k] : Lattice) =
              (.ofAdd ![1, 0] * .ofAdd ![0, 1] ^ (-k))⁻¹ := by
            simp [← ofAdd_zsmul, ← ofAdd_add, ← ofAdd_neg]
          rw [hk, h1, ← hfib] at hv
          simpa using hv
        · rwa [List.countP_cons_of_pos (by simpa using hv), add_comm] at hV
      · refine hx.mem_slopes_of_isVertical hR hy zero_le_one (fun h => absurd h (by simp)) ?_
        rwa [List.countP_cons_of_neg (by simpa using hv), ← zero_add (List.countP ..)] at hV
  · rw [hk, ← hfib, ← MonoidHom.comp_apply p, ← map_pow] at hm
    have h1 := hinj ((map_zpow (p.comp (peripheral 0)) _ m).trans hm)
    simpa using congrFun (congrArg Multiplicative.toAdd h1) 0

open Classical in
/-- **The list at a node** with the same fibre as the pair of pants outside. -/
theorem isEndList_node
    (h : IsNodeGroup ![C, A, B] (fun i => some ((![R, r, s] : Fin 3 → Code) i)) G p)
    (hA : IsReducedAt ![C, A, B] fun i => some ((![R, r, s] : Fin 3 → Code) i))
    (hρ : IsTautAction ρ) (hR : R ≠ .solid) {E : Gluing} (hE : E.1 0 1 = 0) (hE' : E.1 1 1 = 1)
    (hx : IsEndList ρ ((p.comp (peripheral 1)).comp A.hom) A (r.slopes False) (p (1, .ofAdd 1)) x
      x')
    (hy : IsEndList ρ ((p.comp (peripheral 2)).comp B.hom) B (s.slopes False) (p (1, .ofAdd 1)) y
      y') :
    IsEndList ρ (p.comp (peripheral 0)) E ((Code.node A r B s).slopes False) (p (1, .ofAdd 1))
      (x ++ y) (x' ++ y') := by
  have hE0 : E.1 0 0 = -1 := by
    have h1 := E.det_eq
    rw [hE, hE'] at h1
    linarith
  have hsymm (m k : ℤ) : E.symm.hom (.ofAdd ![m, k]) = .ofAdd ![-m, E.1 1 0 * m + k] := by
    refine Multiplicative.toAdd.injective ?_
    ext i
    fin_cases i <;> simp [Gluing.toAdd_symm_hom, hE, hE', hE0]
  have hinf : E.toGL • (∞ : OnePoint ℝ) = ∞ := by
    have h1 : E.toGL • (∞ : OnePoint ℝ) = if (E.1 0 1 : ℝ) = 0 then ∞ else
      ((E.1 0 0 / E.1 0 1 : ℝ) : OnePoint ℝ) := OnePoint.smul_infty_eq_ite _
    rw [h1, if_pos (by simp [hE])]
  obtain ⟨k, hk⟩ := hx.exists_prod_append hy
  refine ⟨?_, List.forall_mem_append.2 ⟨hx.commute, hy.commute⟩, ⟨k - E.1 1 0, ?_⟩,
    List.rel_append hx.isPlace hy.isPlace, fun J hJ hJ' => ?_, fun hV => ?_, fun hV =>
      eq_univ_of_forall fun a => hx.mem_slopes_of_isVertical hR hy zero_le_one
        (fun h => absurd h (by simp)) (hV.trans_eq (zero_add _).symm)⟩
  · rw [hsymm, ← comp_peripheral_fibre p 0]
    simp
  · rw [hk, hsymm]
    simp
  · obtain ⟨a, ha⟩ := exists_isLeafSlope (hρ.exists_comp_ne (h.injective_of_ne_solid hA (i := 0)
      (by simpa using hR)))
    exact ⟨a, hx.mem_slopes_of_isLine h hA hρ hR hy hJ hJ' ha, fun _ => ha⟩
  · rw [List.countP_append] at hV
    rw [hinf]
    refine Code.infty_mem_slopes_node ?_
    by_cases h1 : 1 ≤ x.countP fun w => IsVertical (ρ (p (1, .ofAdd 1))) (ρ w)
    exacts [.inl (hx.infty_mem h1), .inr (hy.infty_mem (by omega))]

end Node

end FurtherProofs.GraphManifold
