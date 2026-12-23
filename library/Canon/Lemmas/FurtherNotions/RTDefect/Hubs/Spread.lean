/-
The states of a decorated sphere.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Joined
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.WallPaths

/-!
# The states of a decorated sphere

All vertices of a decorated sphere are joined to one hub.  Its states do not depend on the edges
that are used.  If some of the vertices are joined and the walls consist of pieces between these,
the other vertices can be added without a change of the states.

## Main definitions

* `FurtherNotions.RTDefect.IsStateSpace S I X`: `X` is the space of states of the sphere `S`.

## Main results

* `FurtherNotions.RTDefect.IsStateSpace.nonempty_linearEquiv`: it is unique up to isomorphism.
* `FurtherNotions.RTDefect.isStateSpace_of_joinSteps`: the states of a part of the vertices.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  (S : StratifiedComplex (HigherLabel P E) 1) (I : Finset ι)

/-- The edges `x` and `y` are the two ends of a piece of the wall `w` between the marks `M`. -/
def wallEnds (M : Set ℕ) (w : WallAmong P I) (x y : ℕ × ℕ) : Prop :=
  S.label {x.1, x.2} = some ⟨2, w.1⟩ ∧ AreEnds S M x y

variable [LeftRigidCategory (regionProduct E I).carrier]

/-- `X` is the space of states of the sphere `S`, which come from all its vertices. -/
def IsStateSpace (X : Type v) [AddCommGroup X] [Module k X] : Prop :=
  ∃ (F : ℕ → WallHub P E I) (H : WallHub P E I), (∀ v ∈ S.vertices, IsVertexHub S I v (F v)) ∧
    Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
      (S.vertexFinset.val.map fun v => Quotient.mk _ (F v)) {Quotient.mk _ H} ∧
    Nonempty (X ≃ₗ[k] H.states k (regionProduct E I).twist (endSign S)
      (wallEnds S I S.vertices))

variable {S I} in
/-- The space of states up to isomorphism. -/
theorem IsStateSpace.congr {X Y : Type v} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (h : IsStateSpace S I X) (e : Y ≃ₗ[k] X) : IsStateSpace S I Y :=
  let ⟨F, H, hF, hH, ⟨f⟩⟩ := h
  ⟨F, H, hF, hH, ⟨e.trans f⟩⟩

/-- The vertex `v` can be joined to the hub `H` of the vertices `U`, so that the walls still consist
of pieces and the states remain the same. -/
def IsJoinable (U : Finset ℕ) (H : WallHub P E I) (v : ℕ) : Prop :=
  (∀ u w, IsWallEdge S u w → ∃ l, IsPiece S (insert v U) l ∧ [u, w] <:+: l) ∧
    ∃ G H' : WallHub P E I, IsVertexHub S I v G ∧ Hub.JoinStep (regionProduct E I).twist
      (Quotient.mk _ G ::ₘ {Quotient.mk _ H}) {Quotient.mk _ H'} ∧
      Nonempty (H'.states k (regionProduct E I).twist (endSign S) (wallEnds S I (insert v U)) ≃ₗ[k]
        H.states k (regionProduct E I).twist (endSign S) (wallEnds S I U))

variable {S I}
  (hθ : IsRibbon (regionProduct E I).twist)

attribute [local instance] wallFrobenius regionPivotal in
include hθ in
omit [LeftRigidCategory (regionProduct E I).carrier] in
/-- The pairing of the algebra of a wall is symmetric. -/
theorem sideTurn_pairing_wall (w : WallAmong P I) (b : Bool) :
    sideTurn (regionProduct E I).twist b (w.mon E).X ▷ (w.mon E).X ≫
      strandCrossing b (w.mon E).X (w.mon E).X ≫ μ[(w.mon E).X] ≫ ComonObj.counit =
        μ[(w.mon E).X] ≫ ComonObj.counit := by
  have h := (w.algebra E hθ).isDeltaSeparableSymmetric
  exact sideTurn_pairing ((isDeltaSeparableSymmetric_iff_pairing hθ.1 _).1 h).2
    ((isDeltaSeparableSymmetric_iff hθ _).1 h).2 b

variable (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)

include hθ hS

/-- The states of a sphere do not depend on the edges at which its vertices are joined. -/
theorem IsStateSpace.nonempty_linearEquiv {X Y : Type v} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (hX : IsStateSpace S I X) (hY : IsStateSpace S I Y) :
    Nonempty (X ≃ₗ[k] Y) := by
  obtain ⟨F, H, hF, hH, ⟨e⟩⟩ := hX
  obtain ⟨F', H', hF', hH', ⟨e'⟩⟩ := hY
  have hV {v : ℕ} (hv : v ∈ S.vertexFinset.val) : v ∈ S.vertices := mem_vertexFinset.1 hv
  rw [← Multiset.map_congr rfl fun v hv =>
    Quotient.sound ((hF v (hV hv)).isTurned hS hθ (hF' v (hV hv)))] at hH'
  choose! star hs hs' using fun v hv => (hF v hv).exists_star
  have h := isSpherical_stars hS hs (V := S.vertexFinset) fun _ => mem_vertexFinset
  have hm (w : WallAmong P I) (x y : ℕ × ℕ) (h : wallEnds S I S.vertices w x y) :
      wallEnds S I S.vertices w y x ∧ y = x.swap ∧ endSign S y = -endSign S x := by
    obtain ⟨rfl, h'⟩ := h.2.eq_swap subset_rfl
    exact ⟨⟨by simpa [Finset.pair_comm x.2] using h.1, h.2.symm⟩, rfl, endSign_swap h'⟩
  obtain ⟨f⟩ := Hub.nonempty_linearEquiv_of_joinStep k hθ hm (by
      rw [Multiset.map_map]
      exact (congrArg IsSpherical (Multiset.map_congr rfl fun v hv => hs' v (hV hv))).mpr h) hH hH'
  exact ⟨e.trans (f.trans e'.symm)⟩

section Joined

variable {U : Finset ℕ} (hp : ∀ u w, IsWallEdge S u w → ∃ l, IsPiece S U l ∧ [u, w] <:+: l)
  {F : ℕ → WallHub P E I} (hF : ∀ v ∈ U, IsVertexHub S I v (F v)) {H : WallHub P E I}
  (hH : Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
    (U.val.map fun v => Quotient.mk _ (F v)) {Quotient.mk _ H}) {v a : ℕ} (hv : v ∉ U) (ha : a ∈ U)
include hp hF hH hv ha

attribute [local instance] wallFrobenius in
/-- A point of a wall is joined along the wall. -/
theorem isJoinable_of_isWallEdge
    (hI : ∀ s (w : WallLabel P), S.label s = some ⟨2, w⟩ → w.source ∈ I ∧ w.target ∈ I)
    (hl : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ U) (hva : IsWallEdge S v a) :
    IsJoinable S I U H v := by
  obtain ⟨w, hw⟩ := (label_of_isWallEdge hS.1 hva).resolve_right fun ⟨x, hx⟩ => hv (hl v x hx)
  obtain ⟨w, rfl⟩ : ∃ w' : WallAmong P I, w'.1 = w := ⟨⟨w, hI _ w hw⟩, rfl⟩
  -- the two edges of the wall at the new vertex
  have hw' {u : ℕ} (hu : IsWallEdge S v u) : S.label {v, u} = some ⟨2, w.1⟩ := by
    obtain ⟨_, _, -, -, h⟩ := exists_wallEdges hS.1 hw
    exact (h u hu).1
  obtain ⟨b, hab, h⟩ : ∃ b, a ≠ b ∧ ∀ u, IsWallEdge S v u ↔ u = a ∨ u = b := by
    obtain ⟨x, y, hxy, h, -⟩ := exists_wallEdges hS.1 hw
    rcases (h a).1 hva with rfl | rfl
    exacts [⟨y, hxy, h⟩, ⟨x, hxy.symm, fun u => (h u).trans or_comm⟩]
  refine ⟨exists_piece_insert hS.1 hl hp hv ha h, ?_⟩
  obtain ⟨l₀, act, hG, hb, h₁, h₂⟩ := exists_wallHub hS hw hab h
  obtain ⟨hn, hm⟩ := mem_ends_of_joinSteps hF hH
  obtain ⟨l, l', hH'⟩ := List.append_of_mem ((hm (a, v)).2 ⟨ha, hva.1.symm, hva.symm.mem_faces⟩)
  have hact := isActed_of_isVertexHub hF hH hS
  obtain ⟨M, ends, c⟩ := H
  dsimp only at hH' hn hm
  subst hH'
  let G : WallHub P E I := ⟨(w.mon E).X, l₀ ++ [(v, a)], act⟩
  obtain ⟨hGn, hGm⟩ := hG.mem_ends
  have hd : (l₀ ++ [(v, a)]).Disjoint (l ++ (a, v) :: l') := fun x hx hx' =>
    hv (((hGm x).1 hx).1 ▸ ((hm x).1 hx').1)
  refine ⟨G, Hub.beside l ((a, v) :: l') G ⟨M, l ++ (a, v) :: l', c⟩, hG,
    Hub.joinStep_beside (x := (v, a)) hθ.1 rfl rfl hn hd 0, ?_⟩
  -- the pieces of walls with the new vertex
  have hfv : S.label {a, v} = some ⟨2, w.1⟩ := Finset.pair_comm v a ▸ hw' hva
  have hj {j : WallAmong P I} :
      (some ⟨2, w.1⟩ : Option (Σ i, HigherLabel P E i)) = some ⟨2, j.1⟩ ↔ j = w :=
    ⟨fun h => Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2).symm,
      fun h => h ▸ rfl⟩
  have hne {z : ℕ × ℕ} (hz : z ∈ l ++ l') : z.1 ∈ U ∧ z ≠ (a, v) := by
    refine ⟨((hm z).1 (((List.sublist_cons_self _ _).append_left l).subset hz)).1, ?_⟩
    rintro rfl
    exact (List.nodup_cons.1 ((List.perm_middle.nodup_iff).1 hn)).1 hz
  obtain ⟨k₁, k₂, k₃⟩ := areEnds_insert hS.1 hl hp hv ha h
  have hs {M : Set ℕ} (hM : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ M) {j : WallAmong P I}
      {z z' : ℕ × ℕ} (h : wallEnds S I M j z z') : wallEnds S I M j z' z :=
    ⟨(label_eq_of_areEnds hS.1 hM h.2).symm.trans h.1, h.2.symm⟩
  have hM (v' : ℕ) (x) (h : S.label {v'} = some ⟨1, x⟩) : v' ∈ insert v (U : Set ℕ) :=
    .inr (hl v' x h)
  refine Hub.nonempty_linearEquiv_beside k (i := w) (sideTurn_pairing_wall hθ w) (x := (v, a))
    (x' := (v, b)) (y := (a, v)) rfl ?_ ((List.singleton_sublist.2 hb).append (.refl [(v, a)])) rfl
    (endSign_of_wall hS hw hab h) (endSign_swap (x := (v, a)) hva.1) (by simpa [G] using! h₁)
    (by simpa [G] using! h₂) (hact.1 _ (by simp) w hfv)
    (fun z hz j => (List.pairwise_append.1 hact.2).2.2 z hz _ List.mem_cons_self j w)
    (fun z hz j => (List.pairwise_cons.1 (List.pairwise_append.1 hact.2).2.1).1 z hz w j)
    (fun j z z' => ⟨⟨hs hl, hs hl⟩, hs hM, hs hM⟩)
    (fun j z hz z' hz' => and_congr_right fun _ =>
      k₁ z z' (hne hz).1 (hne hz').1 (hne hz).2 (hne hz').2)
    (fun j z hz => and_congr (by rw [hw' ((h b).2 (.inr rfl)), hfv]) (k₂ z (hne hz).1 (hne hz).2))
    (fun j z hz => hj.1 (hfv.symm.trans hz.1))
    (fun j z => ⟨and_congr (by rw [hw' hva, hj]) (k₃ z).1, and_congr (by rw [hfv, hj]) (k₃ z).2⟩)
    (fun j z hz h₁ h₂ z' h₃ => ?_)
  · refine (List.perm_append_comm.append_right ((a, v) :: l')).nodup_iff.2 ?_
    rw [List.append_assoc]
    exact List.nodup_append'.2 ⟨hGn, hn, hd⟩
  · obtain rfl := ((hGm z).1 hz).1
    rcases (h z.2).1 ⟨((hGm z).1 hz).2.1, _, h₃.1⟩ with h | h
    exacts [h₁ (Prod.ext rfl h), h₂ (Prod.ext rfl h)]

/-- A point of a region is joined to any of its neighbours. -/
theorem isJoinable_of_region {i : ι} (hi : S.label {v} = some ⟨3, i⟩) (hva : {a, v} ∈ S.faces) :
    IsJoinable S I U H v := by
  have hw {l : List ℕ} {x : ℕ × ℕ} (h : [x.1, x.2] <:+: l) (hl : l.IsChain (IsWallEdge S)) :
      v ∉ l := fun h' => by
    obtain ⟨u, hu⟩ := exists_isWallEdge hl h.length_le h'
    rcases label_of_isWallEdge hS.1 hu with ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd (Sigma.mk.inj_iff.1 (Option.some.inj (hi.symm.trans h))).1 (by decide)
  have hw' {M : Set ℕ} {x y : ℕ × ℕ} (h : AreEnds S M x y) : x.1 ≠ v := by
    obtain ⟨l, h, h', -⟩ := h
    rintro rfl
    exact hw h'.isInfix h.1 (h'.subset (by simp))
  refine ⟨fun u w huw => ?_, ?_⟩
  · obtain ⟨l, hl, h⟩ := hp u w huw
    exact ⟨l, (isPiece_insert_iff (hw (x := (u, w)) h hl.1)).2 hl, h⟩
  have hne : a ≠ v := ne_of_mem_of_not_mem ha hv
  obtain ⟨star, hs⟩ := exists_isStar hS (mem_vertices_of_mem hva (v := v) (by simp))
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ((hs.2.1 a).2 ⟨hne, Finset.pair_comm a v ▸ hva⟩)
  have hr : (s ++ a :: t).IsRotated (t ++ s ++ [a]) := by
    simpa using List.isRotated_append (l := s ++ [a]) (l' := t)
  obtain ⟨hn, hm⟩ := mem_ends_of_joinSteps hF hH
  obtain ⟨l, l', hH'⟩ := List.append_of_mem ((hm (a, v)).2 ⟨ha, hne, hva⟩)
  let G : WallHub P E I := plainHub I v (t ++ s ++ [a])
  have hG : IsVertexHub S I v G := .region hi hs (isTurned_plainHub hr.symm)
  obtain ⟨-, hGm⟩ := hG.mem_ends
  have hd : G.ends.Disjoint H.ends := fun x hx hx' => hv (((hGm x).1 hx).1 ▸ ((hm x).1 hx').1)
  exact ⟨G, Hub.beside l ((a, v) :: l') G H, hG,
    Hub.joinStep_beside (n := (t ++ s).map fun u => (v, u)) (x := (v, a)) hθ.1
      (by simp [G, plainHub]) hH' hn hd 0,
    Hub.nonempty_linearEquiv_beside_unit k hH' hd
      (fun w x y h => ⟨fun hx => hw' h.2 ((hGm x).1 hx).1.symm,
        fun hy => hw' h.2.symm ((hGm y).1 hy).1.symm⟩)
      fun w x _ y _ => and_congr_right fun _ => exists_congr fun l => and_congr_left fun h =>
        ⟨fun h' => (isPiece_insert_iff (hw h.1.isInfix h'.1)).1 h',
          fun h' => (isPiece_insert_iff (hw h.1.isInfix h'.1)).2 h'⟩⟩

end Joined

/-- If some vertices are joined and the walls consist of pieces between them, these have the states
of the sphere. -/
theorem isStateSpace_of_joinSteps
    (hI : ∀ s (w : WallLabel P), S.label s = some ⟨2, w⟩ → w.source ∈ I ∧ w.target ∈ I)
    {U : Finset ℕ} (hU : U ⊆ S.vertexFinset) (hU₀ : U.Nonempty)
    (hl : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ U)
    (hp : ∀ u w, IsWallEdge S u w → ∃ l, IsPiece S U l ∧ [u, w] <:+: l)
    {F : ℕ → WallHub P E I} (hF : ∀ v ∈ U, IsVertexHub S I v (F v)) {H : WallHub P E I}
    (hH : Relation.ReflTransGen (Hub.JoinStep (regionProduct E I).twist)
      (U.val.map fun v => Quotient.mk _ (F v)) {Quotient.mk _ H}) :
    IsStateSpace S I (H.states k (regionProduct E I).twist (endSign S) (wallEnds S I U)) := by
  induction h : (S.vertexFinset \ U).card generalizing U F H with
  | zero =>
    obtain rfl := hU.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h))
    refine ⟨F, H, fun v hv => hF v (mem_vertexFinset.2 hv), hH, ?_⟩
    rw [show (S.vertexFinset : Set ℕ) = S.vertices from S.finite_vertices.coe_toFinset]
    exact ⟨.refl _ _⟩
  | succ n ih =>
    obtain ⟨v, hvS, hv, hp', G, H', hG, hJ, ⟨e⟩⟩ :
        ∃ v ∈ S.vertexFinset, v ∉ U ∧ IsJoinable S I U H v := by
      by_cases hw : ∃ v ∉ U, ∃ a ∈ U, IsWallEdge S v a
      · obtain ⟨v, hv, a, ha, hva⟩ := hw
        exact ⟨v, subset_vertexFinset hva.mem_faces (by simp), hv,
          isJoinable_of_isWallEdge hθ hS hp hF hH hv ha hI hl hva⟩
      obtain ⟨v, hv, a, ha, hva⟩ : ∃ v ∉ U, ∃ a ∈ U, {a, v} ∈ S.faces := by
        by_contra! h'
        obtain ⟨u, hu⟩ := hU₀
        have h₂ : S.vertexFinset ⊆ U := fun v hv => mem_of_adjacent (preconnectedSpace hS)
          (mem_vertexFinset.1 (hU hu)) (O := U) hu (fun a b h ha => by
            by_contra hb
            exact h' b hb a ha h) (mem_vertexFinset.1 hv)
        rw [Finset.sdiff_eq_empty_iff_subset.2 h₂] at h
        exact absurd h (by simp)
      have hvS := mem_vertices_of_mem hva (v := v) (by simp)
      obtain ⟨i, hi⟩ : ∃ i, S.label {v} = some ⟨3, i⟩ := by
        obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hvS)
        match i, x, hx with
        | 0, x, _ => exact x.elim
        | 1, x, hx => exact absurd (hl v x hx) hv
        | 2, x, hx =>
          obtain ⟨b, _, -, h', -⟩ := exists_wallEdges hS.1 hx
          obtain ⟨l, hl, hvb⟩ := hp v b ((h' b).2 (.inl rfl))
          exact absurd (exists_isWallEdge_notMem hl (hvb.subset (by simp)) hv) hw
        | 3, x, hx => exact ⟨x, hx⟩
      exact ⟨v, mem_vertexFinset.2 hvS, hv, isJoinable_of_region hθ hS hp hF hH hv ha hi hva⟩
    have hu {u : ℕ} (hu : u ∈ U) : Function.update F v G u = F u :=
      Function.update_of_ne (ne_of_mem_of_not_mem hu hv) _ _
    obtain ⟨F', H'', h₁, h₂, ⟨e'⟩⟩ := ih (U := insert v U) (F := Function.update F v G) (H := H')
      (Finset.insert_subset hvS hU) (Finset.insert_nonempty v U)
      (fun v' x h => Finset.mem_insert_of_mem (hl v' x h)) (by simpa using hp')
      (Finset.forall_mem_insert .. |>.2 ⟨by rwa [Function.update_self], fun u h => hu h ▸ hF u h⟩)
      (by
        rw [Finset.insert_val_of_notMem hv, Multiset.map_cons, Function.update_self,
          Multiset.map_congr rfl fun u h => by rw [hu h]]
        exact .tail (hH.lift _ fun _ _ h => h.cons _) hJ)
      (by
        rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hvS, hv⟩), h]
        rfl)
    rw [Finset.coe_insert] at e'
    exact ⟨F', H'', h₁, h₂, ⟨e.symm.trans e'⟩⟩

end FurtherNotions.RTDefect

end
