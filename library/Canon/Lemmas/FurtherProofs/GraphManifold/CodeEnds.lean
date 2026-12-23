/-
The ends of the blocks of a tree of pieces, by induction over the tree.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeCrosscap

/-!
# The ends of the blocks of a tree

The fundamental group of a closed tree of pieces acts on the leaves of a taut foliation.  For each
torus whose outer fibre does not alternate we find the ends and the exceptional fibres of the part
of the block behind it, by induction over the tree there.

## Main definitions

* `GraphManifold.IsInnerTree`: a tree with a node outside.
* `GraphManifold.HasEnd`: a torus without alternating elements.
* `GraphManifold.HasEndLists`: the ends of the blocks for all positions of a tree.

## Main results

* `GraphManifold.IsInnerTree.injective`: the group of a tree is a subgroup of the whole group.
* `GraphManifold.hasEndLists`: the ends of the block behind a torus.
-/

open Function Set FurtherProofs.GraphManifold.LeafOrder
open scoped OnePoint Pointwise

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {L : Type u} [PartialOrder L] {G T : Type u} [Group G] [Group T] {ρ : G →* (L ≃o L)}
  {R : Code} {C : Gluing} {s : Code} {g : Lattice →* T} {l : T →* G}

variable (R C s g l) in
/-- The reduced tree `s`, with the group `T` and the map `g` of its boundary torus, is a part of a
reduced closed tree with the group `G`.  Outside is the tree `R`, which has a node, and to which it
is glued by `C`. -/
structure IsInnerTree : Prop where
  isGroup : s.IsGroup T g
  isOutside : IsOutside R C g l
  ne_solid : R ≠ .solid
  isReduced_outside : R.IsReduced
  isReduced : s.IsReduced
  isReduced_gluing : C.IsReduced s

/-- The trees at the root of a tree, with what lies outside, are reduced. -/
theorem isReducedAt_vec {A B : Gluing} {r : Code} (hR : R.IsReduced) (hR' : C.IsReduced R)
    (h : (Code.node A r B s).IsReduced) :
    IsReducedAt ![C, A, B] fun i => some ((![R, r, s] : Fin 3 → Code) i) := fun i s' hi => by
  fin_cases i <;> cases hi
  exacts [⟨hR, hR'⟩, ⟨h.2.1, h.1⟩, ⟨h.2.2.2, h.2.2.1⟩]

/-- The trees at a node as a family. -/
theorem some_comp_vec (R r s : Code) :
    ![some R, some r, some s] = fun i => some ((![R, r, s] : Fin 3 → Code) i) := by
  ext1 i
  fin_cases i <;> rfl

/-- The outer fibre is not trivial. -/
theorem IsInnerTree.apply_fibre_ne_one [Nonempty L] (h : IsInnerTree R C s g l)
    (hρ : IsTautAction ρ) : l (g (C.symm.hom (.ofAdd ![0, 1]))) ≠ 1 := by
  obtain _ | ⟨A, r, B, q⟩ := R
  · exact absurd rfl h.ne_solid
  obtain ⟨S, _, f, k, hR, hG⟩ := h.isOutside
  obtain ⟨p, hp, hN⟩ := isSplit_node_iff.1 ⟨S, T, _, _, f, g, k, l, hR, h.isGroup, hG, rfl⟩
  rw [some_comp_vec] at hN
  have h1 := hN.apply_fibre_ne_one
    (isReducedAt_vec h.isReduced h.isReduced_gluing h.isReduced_outside) hρ
  have h2 := DFunLike.congr_fun hG.comp_eq (C.symm.hom (.ofAdd ![0, 1]))
  simp only [MonoidHom.comp_apply, C.hom_symm_hom] at h2
  rwa [h2, ← MonoidHom.comp_apply, ← hp, comp_peripheral_fibre]

/-- The group of a tree is a subgroup of the whole group. -/
theorem IsInnerTree.injective [Nonempty L] (h : IsInnerTree R C s g l) (hρ : IsTautAction ρ) :
    Injective l := by
  by_cases hs : s = .solid
  · subst hs
    obtain ⟨e, he⟩ := h.isGroup
    have h1 (n : ℤ) : l (e (.ofAdd n)) = l (e (.ofAdd 1)) ^ n := by
      rw [← map_zpow, ← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
    refine (injective_iff_map_eq_one l).2 fun x hx => by_contra fun hx' => ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    refine h.apply_fibre_ne_one hρ ?_
    rw [he, h1, hρ.eq_one_of_pow _ _ (Int.natAbs_ne_zero.2 fun h2 => hx' ?_)
      (pow_natAbs_eq_one.2 ((h1 x.toAdd).symm.trans hx)), one_zpow]
    rw [show x = 1 from Multiplicative.toAdd.injective h2, map_one]
  · obtain ⟨S, _, f, k, hR, hG⟩ := h.isOutside
    exact (hG.injective ((hR.injective h.isReduced_outside h.ne_solid).comp C.hom_injective)
      (h.isGroup.injective h.isReduced hs)).2

variable {A B : Gluing} {r q : Code}

/-- The node at the root of a tree, with what lies outside, is reduced. -/
theorem IsInnerTree.isReducedAt (h : IsInnerTree R C (.node A r B q) g l) :
    IsReducedAt ![C.symm, A, B] fun i => some ((![R, r, q] : Fin 3 → Code) i) :=
  isReducedAt_vec h.isReduced_outside (fun h' => absurd h' h.ne_solid) h.isReduced

variable (ρ) in
/-- There is a torus between two nodes of the closed tree, or of one that differs from it in the
position of the root only, with no alternating elements. -/
def HasEnd (c : ClosedCode) : Prop :=
  ∃ (R : Code) (C : Gluing) (s : Code) (T : Type u) (_ : Group T) (g : Lattice →* T) (l : T →* G),
    IsInnerTree R C s g l ∧ s ≠ .solid ∧ (∀ v, ¬ Alternates (ρ (l (g v)))) ∧
      ((⟨R, C, s⟩ : ClosedCode).HasSlopes → c.HasSlopes)

variable (ρ) in
/-- The ends of the block behind a torus whose outer fibre does not alternate, for all closed trees
with the part `s`.  If there is no torus without alternating elements, then the places of this block
are exceptional fibres and crosscaps, and they generate the group. -/
def HasEndLists (s : Code) : Prop :=
  ∀ (R : Code) (C : Gluing) (T : Type u) [Group T] (g : Lattice →* T) (l : T →* G),
    IsInnerTree R C s g l → ¬ Alternates (ρ (l (g (C.symm.hom (.ofAdd ![0, 1]))))) →
      ∃ t t' : List T, IsEndList ρ (l.comp g) C (s.slopes False)
          (l (g (C.symm.hom (.ofAdd ![0, 1])))) (t.map l) (t'.map l) ∧
        IsFreeList (g (C.symm.hom (.ofAdd ![0, 1]))) t' ∧
        (HasEnd ρ ⟨R, C, s⟩ ∨
          (∀ x ∈ t, IsCone (l (g (C.symm.hom (.ofAdd ![0, 1])))) (l x) ∨ Alternates (ρ (l x))) ∧
            Subgroup.closure (insert (g (C.symm.hom (.ofAdd ![0, 1]))) {x | x ∈ t'}) = ⊤)

/-- The places behind the two inner tori of a node. -/
theorem HasEndLists.exists_isEndList [Nonempty L] (hρ : IsTautAction ρ) (hr : HasEndLists ρ r)
    (hq : HasEndLists ρ q) (h : IsInnerTree R C (.node A r B q) g l)
    (hh : ¬ Alternates (ρ (l (g (.ofAdd ![0, 1]))))) :
    ∃ p : PantsGroup →* T, g = p.comp (peripheral 0) ∧
      IsNodeGroup ![C.symm, A, B] (fun i => some ((![R, r, q] : Fin 3 → Code) i)) G (l.comp p) ∧
      ∃ x x' y y' : List T,
        IsEndList ρ (((l.comp p).comp (peripheral 1)).comp A.hom) A (r.slopes False)
          (l.comp p (1, .ofAdd 1)) (x.map l) (x'.map l) ∧
        IsEndList ρ (((l.comp p).comp (peripheral 2)).comp B.hom) B (q.slopes False)
          (l.comp p (1, .ofAdd 1)) (y.map l) (y'.map l) ∧ IsFreeList (p (1, .ofAdd 1)) (x' ++ y') ∧
        (HasEnd ρ ⟨R, C, .node A r B q⟩ ∨
          (∀ w ∈ x ++ y, IsCone (l (p (1, .ofAdd 1))) (l w) ∨ Alternates (ρ (l w))) ∧
            Subgroup.closure (insert (p (1, .ofAdd 1)) {w | w ∈ x' ++ y'}) = ⊤) := by
  obtain ⟨S₁, S₂, _, _, f₁, f₂, k₁, k₂, p, rfl, h1, h2, h3, h4, hN, hu, htop⟩ :=
    h.isOutside.exists_node h.isGroup
  refine ⟨p, rfl, hN, ?_⟩
  have hz₁ : k₁ (f₁ (A.symm.hom (.ofAdd ![0, 1]))) = p (1, .ofAdd 1) := by
    have h5 := DFunLike.congr_fun h1.comp_eq (A.symm.hom (.ofAdd ![0, 1]))
    rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, A.hom_symm_hom, comp_peripheral_fibre] at h5
  have hz₂ : k₂ (f₂ (B.symm.hom (.ofAdd ![0, 1]))) = p (1, .ofAdd 1) := by
    have h5 := DFunLike.congr_fun h2.comp_eq (B.symm.hom (.ofAdd ![0, 1]))
    rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, B.hom_symm_hom, comp_peripheral_fibre] at h5
  have hR' : C.symm.IsReduced R := fun h5 => absurd h5 h.ne_solid
  have hi₁ : IsInnerTree (.node B q C.symm R) A r f₁ (l.comp k₁) := ⟨h1.isGroup, h3, nofun,
    ⟨h.isReduced.2.2.1, h.isReduced.2.2.2, hR', h.isReduced_outside⟩, h.isReduced.2.1,
    h.isReduced.1⟩
  have hi₂ : IsInnerTree (.node C.symm R A r) B q f₂ (l.comp k₂) := ⟨h2.isGroup, h4, nofun,
    ⟨hR', h.isReduced_outside, h.isReduced.1, h.isReduced.2.1⟩, h.isReduced.2.2.2,
    h.isReduced.2.2.1⟩
  rw [comp_peripheral_fibre] at hh
  obtain ⟨x, x', hx, hx', hx''⟩ := hr _ _ _ _ _ hi₁ (by rwa [MonoidHom.comp_apply, hz₁])
  obtain ⟨y, y', hy, hy', hy''⟩ := hq _ _ _ _ _ hi₂ (by rwa [MonoidHom.comp_apply, hz₂])
  have hzinj {S : Type u} [Group S] {k : S →* G} {z : S} (hz : k z ≠ 1) :
      Injective (zpowersHom S z) := by
    refine (injective_iff_map_eq_one _).2 fun n hn => Multiplicative.toAdd.injective <|
      Int.natAbs_eq_zero.1 <| by_contra fun h5 => hz (hρ.eq_one_of_pow _ _ h5 ?_)
    rw [← map_pow, pow_natAbs_eq_one.2 (show z ^ n.toAdd = 1 from hn), map_one]
  have h5 := hN.apply_fibre_ne_one h.isReducedAt hρ
  rw [MonoidHom.comp_assoc, h1.comp_eq, MonoidHom.comp_apply, hz₁] at hx
  rw [MonoidHom.comp_assoc, h2.comp_eq, MonoidHom.comp_apply, hz₂] at hy
  refine ⟨x.map k₁, x'.map k₁, y.map k₂, y'.map k₂, by rw [List.map_map, List.map_map]; exact hx,
    by rw [List.map_map, List.map_map]; exact hy, ?_, ?_⟩
  · rw [← hz₁]
    exact hx'.append hy' (hzinj (k := l.comp k₁) (by rwa [MonoidHom.comp_apply, hz₁]))
      (hzinj (k := l.comp k₂) (by rwa [MonoidHom.comp_apply, hz₂])) (hz₁.trans hz₂.symm) hu
  rcases hx'' with ⟨R', C', s', U, _, g', l', h6, h7, h8, h9⟩ | ⟨hx₁, hx₂⟩
  · refine .inl ⟨R', C', s', U, _, g', l', h6, h7, h8, fun h => ?_⟩
    simpa only [C.symm_symm] using (h9 h).rotate.rotate.symm
  rcases hy'' with ⟨R', C', s', U, _, g', l', h6, h7, h8, h9⟩ | ⟨hy₁, hy₂⟩
  · refine .inl ⟨R', C', s', U, _, g', l', h6, h7, h8, fun h => ?_⟩
    simpa only [C.symm_symm] using (h9 h).rotate.symm
  rw [MonoidHom.comp_apply, hz₁] at hx₁
  rw [MonoidHom.comp_apply, hz₂] at hy₁
  refine .inr ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 hx₁, List.forall_mem_map.2 hy₁⟩,
    htop _ ?_ ?_⟩
  · rw [MonoidHom.range_eq_map, ← hx₂, MonoidHom.map_closure, image_insert_eq, hz₁]
    refine Subgroup.closure_mono (insert_subset_insert ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact List.mem_append_left _ (List.mem_map_of_mem hw)
  · rw [MonoidHom.range_eq_map, ← hy₂, MonoidHom.map_closure, image_insert_eq, hz₂]
    refine Subgroup.closure_mono (insert_subset_insert ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact List.mem_append_right _ (List.mem_map_of_mem hw)

variable [IsLeafOrder L] [Nonempty L]

/-- The slope of a torus without alternating elements belongs to the tree behind it. -/
theorem HasEndLists.mem_slopes (hρ : IsTautAction ρ) (hr : HasEndLists ρ r) (hq : HasEndLists ρ q)
    (h : IsInnerTree R C (.node A r B q) g l) (h0 : ∀ v, ¬ Alternates (ρ (l (g v))))
    {a : OnePoint ℝ} (ha : IsLeafSlope (ρ.comp (l.comp g)) a) :
    a ∈ (Code.node A r B q).slopes False := by
  obtain ⟨p, rfl, hN, x, x', y, y', hx, hy, hxy, -⟩ := hr.exists_isEndList hρ hq h (h0 _)
  refine hx.mem_slopes hN h.isReducedAt hρ h.ne_solid hy ?_ h0 ha
  rw [← List.map_append]
  exact hxy.map (h.injective hρ)

omit [IsLeafOrder L] [Nonempty L] in
/-- A curve on a torus generates a cyclic group modulo another one. -/
theorem isFreeList_of_commute {x z : T} (h : Commute x z) : IsFreeList z [x] :=
  isFreeList_singleton ⟨1, by simp [h.eq]⟩ ⟨1, by simp [mul_assoc, ← h.eq]⟩

omit [IsLeafOrder L] [Nonempty L] in
/-- An element that inverts `z` generates a cyclic group modulo `z`. -/
theorem isFreeList_of_conj_eq_inv {x z : T} (h : x * z * x⁻¹ = z⁻¹) : IsFreeList z [x] := by
  refine isFreeList_singleton ⟨-1, by simp [h]⟩ ⟨-1, ?_⟩
  have h1 : x⁻¹ * z⁻¹ * x = z := by
    rw [← h]
    group
  simpa [mul_assoc] using (congrArg (·⁻¹) h1).symm

omit [IsLeafOrder L] [Nonempty L] in
/-- A solid torus at a node: its meridian is trivial, and its group is generated by a curve on its
boundary. -/
theorem IsBranch.apply_meridian {S : Type u} [Group S] {i : Fin 3} {f : Lattice →* S} {k : S →* T}
    {p : PantsGroup →* T} (h : IsBranch A .solid i f k p) :
    p (peripheral i A.meridian) = 1 ∧ k.range ≤ p.range := by
  obtain ⟨⟨e, he⟩, hk⟩ := h
  have h1 (v) : p (peripheral i (A.hom v)) = k (e (.ofAdd (v.toAdd 1))) := by
    rw [← he]
    exact (DFunLike.congr_fun hk v).symm
  refine ⟨(h1 _).trans (by simp), ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, rfl⟩ := e.surjective x
  exact ⟨_, h1 (.ofAdd ![0, n.toAdd])⟩

/-- **The ends of the block behind a torus.** -/
theorem hasEndLists (hρ : IsTautAction ρ) (s : Code) : HasEndLists ρ s := by
  induction s with
  | solid =>
    intro R C T _ g l h hz
    obtain ⟨e, he⟩ := h.isGroup
    have hC := h.isReduced_gluing rfl
    have key := isEndList_solid (ρ := ρ) (g := l.comp g) (e := l.comp e.toMonoidHom)
      (fun v => congrArg l (he v)) (fun h0 => by simp [h0] at hC) hz
    refine ⟨[g (C.symm.hom (.ofAdd ![1, 0]))], [g (C.symm.hom (.ofAdd ![1, 0]))], key.1,
      isFreeList_of_commute ((Commute.all _ _).map g), .inr ⟨by simpa using .inl key.2,
        eq_top_iff.2 fun x _ => ?_⟩⟩
    obtain ⟨n, rfl⟩ := e.surjective x
    have h1 : e n = (g.comp C.symm.hom) (C.hom (.ofAdd ![0, n.toAdd])) := by
      rw [MonoidHom.comp_apply, C.hom_injective (C.hom_symm_hom _), he]
      simp
    rw [h1, map_eq_zpow_mul_zpow (g.comp C.symm.hom)]
    refine mul_mem (zpow_mem ?_ _) (zpow_mem ?_ _)
    exacts [Subgroup.subset_closure (.inr (by simp)), Subgroup.subset_closure (.inl rfl)]
  | node A r B q hr hq =>
    intro R C T _ g l h hz
    have hinj : Injective (l.comp g) :=
      (h.injective hρ).comp (h.isGroup.injective h.isReduced nofun)
    by_cases h0 : ∀ v, ¬ Alternates (ρ (l (g v)))
    · exact ⟨[g (C.symm.hom (.ofAdd ![1, 0]))], [g (C.symm.hom (.ofAdd ![1, 0]))],
        isEndList_singleton hρ hinj hz (.inl ⟨h0 _, rfl⟩) fun a ha => hr.mem_slopes hρ hq h h0 ha,
        isFreeList_of_commute ((Commute.all _ _).map g),
        .inl ⟨R, C, _, T, _, g, l, h, nofun, h0, id⟩⟩
    by_cases hh : Alternates (ρ (l (g (.ofAdd ![0, 1]))))
    · have hA := h.isReducedAt
      obtain ⟨S₁, S₂, _, _, f₁, f₂, k₁, k₂, p, rfl, h1, h2, -, -, hN, -, htop⟩ :=
        h.isOutside.exists_node h.isGroup
      rw [comp_peripheral_fibre] at hh
      have h3 := hρ.eq_solid _ _ _ hN hA hh 0 h.ne_solid
      obtain ⟨rfl, hA2⟩ : r = .solid ∧ |A.1 0 0| = 2 := h3 1 (by decide)
      obtain ⟨rfl, hB2⟩ : q = .solid ∧ |B.1 0 0| = 2 := h3 2 (by decide)
      obtain ⟨n, b, h4, h5, h6⟩ := exists_crosscap (ρ := ρ.comp l) (p := p) (C := C) hh (fun
        | 1, _ => ⟨A, hA2, h1.apply_meridian.1⟩
        | 2, _ => ⟨B, hB2, h2.apply_meridian.1⟩) hz
      have hc : Alternates (ρ (l (p (peripheral 0 (C.symm.hom (.ofAdd ![1, 0])))))) :=
        not_not.1 fun hc => not_alternates_of_ne (ψ := ρ.comp (l.comp (p.comp (peripheral 0))))
          hc hz (fun h7 => by
            simp only [C.toAdd_symm_hom, toAdd_ofAdd, Matrix.cons_val_zero,
              Matrix.cons_val_one] at h7
            linarith [C.det_eq]) (.ofAdd ![0, 1]) (by
              simpa only [MonoidHom.comp_apply, ← comp_peripheral_fibre p 0] using hh)
      refine ⟨[p (peripheral 0 (C.symm.hom (.ofAdd ![1, 0])))], [n], isEndList_singleton hρ hinj hz
        (.inr ⟨hc, by simpa using congrArg l h4, b, by simpa using congrArg l h5⟩) fun a ha =>
          hN.mem_slopes hA hρ h.ne_solid (.inl hh) ha rfl (absurd rfl) rfl (absurd rfl),
        isFreeList_of_conj_eq_inv h4, .inr ⟨by simpa using .inr hc, ?_⟩⟩
      simpa using (htop p.range h1.apply_meridian.2 h2.apply_meridian.2).ge.trans h6
    · have hC : C.1 0 1 = 0 := by_contra fun hC => h0 <| not_alternates_of_ne
        (ψ := ρ.comp (l.comp g)) hh hz (by simpa [C.toAdd_symm_hom] using hC)
      have hA := h.isReducedAt
      obtain ⟨p, rfl, hN, x, x', y, y', hx, hy, hxy, hlast⟩ := hr.exists_isEndList hρ hq h hh
      have h1 : C.1 0 0 * C.1 1 1 = -1 := by simpa [hC] using C.det_eq
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h1 with ⟨-, h2⟩ | ⟨-, h2⟩
      · let E : Gluing := ⟨-C.1, by simp [Matrix.det_neg, C.2]⟩
        have key := (isEndList_node hN hA hρ h.ne_solid (E := E) (by simp [E, hC]) (by simp [E, h2])
          hx hy).inv (A := C) (by simp [E])
        have hz' : p.comp (peripheral 0) (C.symm.hom (.ofAdd ![0, 1])) = (p (1, .ofAdd 1))⁻¹ :=
          h.injective hρ (by simpa using key.apply_fibre)
        rw [hz']
        refine ⟨((x ++ y).map (·⁻¹)).reverse, ((x' ++ y').map (·⁻¹)).reverse, ?_, hxy.inv_reverse,
          hlast.imp_right fun ⟨h3, h4⟩ => ⟨fun w hw => ?_, ?_⟩⟩
        · simpa [Function.comp_def, MonoidHom.comp_assoc] using key
        · have h5 := h3 w⁻¹ (by simpa [or_comm] using hw)
          refine h5.imp (fun ⟨a, ha, h6⟩ => ⟨a, ha, by simpa using h6⟩) fun h6 => ?_
          rwa [map_inv, map_inv, alternates_inv] at h6
        · refine top_unique (h4.ge.trans ((Subgroup.closure_le _).2 ?_))
          rintro w (rfl | hw)
          · exact inv_mem_iff.1 (Subgroup.subset_closure (.inl rfl))
          · exact inv_mem_iff.1 (Subgroup.subset_closure (.inr (by simpa [or_comm] using hw)))
      · have key := isEndList_node hN hA hρ h.ne_solid hC h2 hx hy
        have hz' : p.comp (peripheral 0) (C.symm.hom (.ofAdd ![0, 1])) = p (1, .ofAdd 1) :=
          h.injective hρ key.apply_fibre
        rw [← List.map_append, ← List.map_append] at key
        rw [hz']
        exact ⟨x ++ y, x' ++ y', key, hxy, hlast⟩

end FurtherProofs.GraphManifold
