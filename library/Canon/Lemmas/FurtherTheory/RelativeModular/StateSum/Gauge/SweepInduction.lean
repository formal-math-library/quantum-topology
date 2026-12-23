/-
Induction along a sweep of the star of a vertex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.StarSphere
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Step

/-!
# Induction along a sweep

When a sphere is the link of a vertex `v`, the sets of tetrahedra along which `v` splits can be
enlarged one tetrahedron after the other from one tetrahedron to all but one. Each step is a side
step, either of the set itself or, read backwards, of the rest of the star. A property of split
sets which the two kinds of steps keep is thus carried from one link edge at `v` to the other.

## Main results

* `SpineCalculus.TetComplex.IsStarSphere.sweep_induction`: the induction.
-/

open scoped Classical
open Finset

noncomputable section

namespace SpineCalculus

namespace TetComplex

variable {K : TetComplex} {v : K.Vertex}

/-- The face of a tetrahedron at `v` opposite to another place, as a face at `v`. -/
abbrev sideAt {t : K.Tet} {i a : Fin 4} (hi : K.vertex t i = v) (ha : a ≠ i) :
    {f : K.Face // K.IsFaceAt v f} :=
  ⟨K.faceOf t a, (isFaceAt_faceOf t a).2 ⟨i, ha.symm, hi⟩⟩

/-- Equal faces at `v` of one tetrahedron are in one place. -/
theorem eq_of_faceOf_eq {t : K.Tet} {a a' : Fin 4} (h : K.faceOf t a = K.faceOf t a') : a = a' := by
  rcases K.eq_or_eq_mate (x := (t, a')) (y := (t, a)) h with h' | h'
  · exact congrArg Prod.snd h'
  · exact absurd (congrArg Prod.fst h').symm (K.mate_fst_ne _)

namespace IsStarSphere

variable {L : LinkSphere {t : K.Tet // ∃ i, K.vertex t i = v} {f : K.Face // K.IsFaceAt v f}
  {e : K.Edge // v ∈ K.ends e}} (hL : K.IsStarSphere v L)
include hL

/-- The faces at `v` of a tetrahedron are its sides. -/
theorem sideAt_mem_sides (y : {t : K.Tet // ∃ i, K.vertex t i = v}) {i a : Fin 4}
    (hi : K.vertex y.1 i = v) (ha : a ≠ i) : sideAt hi ha ∈ L.sides y :=
  (hL.mem_sides _ _).2 ⟨a, fun h => ha (K.vertex_injective _ (h.trans hi.symm)), rfl⟩

/-- A side of a tetrahedron outside a set is in the boundary of the set when the tetrahedron
across it is in the set. -/
theorem sideAt_mem_cut_iff {X : Finset {t : K.Tet // ∃ i, K.vertex t i = v}}
    {y : {t : K.Tet // ∃ i, K.vertex t i = v}} (hy : y ∉ X) {i a : Fin 4}
    (hi : K.vertex y.1 i = v) (ha : a ≠ i) :
    sideAt hi ha ∈ L.cut X ↔ (K.mate (y.1, a)).1 ∈ starTets X := by
  have hm := ((K.vertex_gluing (y.1, a)) i ha.symm).1.trans hi
  let z : {t : K.Tet // ∃ i, K.vertex t i = v} := ⟨_, _, hm⟩
  have hz : K.vertex z.1 (K.mate (y.1, a)).2 ≠ v := fun h => ha <|
    ((K.gluing (y.1, a)).injective ((K.vertex_injective _ (hm.trans h.symm)).trans
      (K.gluing_apex (y.1, a)).symm)).symm
  have hall : univ.filter (fun t => sideAt hi ha ∈ L.sides t) = {y, z} := by
    refine (eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
    · rcases mem_insert.1 ht with rfl | ht
      · exact mem_filter.2 ⟨mem_univ _, hL.sideAt_mem_sides _ hi ha⟩
      · obtain rfl := mem_singleton.1 ht
        exact mem_filter.2 ⟨mem_univ _, (hL.mem_sides _ _).2 ⟨_, hz, K.faceOf_mate _⟩⟩
    · rw [L.two_triangles, card_pair fun h => K.mate_fst_ne (y.1, a)
        (congrArg Subtype.val h).symm]
  have hsub : X.filter (fun t => sideAt hi ha ∈ L.sides t) = X ∩ {y, z} := by
    rw [← hall]
    ext
    simp
  have hmap : (K.mate (y.1, a)).1 ∈ starTets X ↔ z ∈ X :=
    mem_map' (Function.Embedding.subtype fun t : K.Tet => ∃ i, K.vertex t i = v) (a := z)
  rw [LinkSphere.mem_cut, hsub, hmap, inter_insert_of_notMem hy]
  by_cases h : z ∈ X <;> simp [h]

/-- A vertex of the sphere on a side of a tetrahedron is an edge of the tetrahedron off the place
opposite to the side. -/
theorem exists_place_of_mem_ends {t : K.Tet} {i a : Fin 4} (hi : K.vertex t i = v) (ha : a ≠ i)
    {r : {e : K.Edge // v ∈ K.ends e}} (hr : r ∈ L.ends (sideAt hi ha)) :
    ∃ c, c ≠ a ∧ c ≠ i ∧ K.edge t i c = r.1 := by
  obtain ⟨u, a', b', c', hu, hb, hc, hbc, hbv, hbe⟩ := (hL.mem_ends _ _).1 hr
  rcases K.eq_or_eq_mate (x := (t, a)) (y := (u, a')) hu with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
    obtain rfl := K.vertex_injective _ (hbv.trans hi.symm)
    exact ⟨c', hc, hbc.symm, hbe⟩
  · obtain ⟨b, rfl⟩ := (K.gluing (t, a)).surjective b'
    obtain ⟨c, rfl⟩ := (K.gluing (t, a)).surjective c'
    obtain rfl : u = (K.mate (t, a)).1 := congrArg Prod.fst h
    have hne : ∀ b, K.gluing (t, a) b ≠ a' → b ≠ a := fun b hb h' => hb
      (h' ▸ (K.gluing_apex (t, a)).trans (congrArg Prod.snd h).symm)
    obtain rfl : b = i := K.vertex_injective _
      (((K.vertex_gluing (t, a)) b (hne b hb)).1.symm.trans (hbv.trans hi.symm))
    have hbc' : b ≠ c := fun h => hbc (h ▸ rfl)
    exact ⟨c, hne c hc, hbc'.symm,
      (((K.vertex_gluing (t, a)) c (hne c hc)).2 b (hne b hb) hbc').symm.trans hbe⟩

/-- The tetrahedra with an edge at `v` are the triangles at that vertex of the sphere. -/
theorem mem_star {u : {t : K.Tet // ∃ i, K.vertex t i = v}} {r : {e : K.Edge // v ∈ K.ends e}}
    {p q : Fin 4} (hpq : p ≠ q) (he : K.edge u.1 p q = r.1) : u ∈ L.star r := by
  wlog hp : K.vertex u.1 p = v generalizing p q
  · refine this hpq.symm ((K.edge_symm _ _ _).trans he) ?_
    have hr := r.2
    rw [← he, K.ends_edge _ _ _ hpq, Sym2.mem_iff] at hr
    exact (hr.resolve_left (Ne.symm hp)).symm
  obtain ⟨c, hcp, hcq⟩ := (by decide : ∀ p q : Fin 4, ∃ c, c ≠ p ∧ c ≠ q) p q
  exact L.mem_star.2 ⟨sideAt hp hcp, hL.sideAt_mem_sides u hp hcp,
    (hL.mem_ends _ _).2 ⟨u.1, c, p, q, rfl, hcp.symm, hcq.symm, hpq, hp, he⟩⟩

/-- A tetrahedron with one side at `v` in the boundary of a set, all tetrahedra at the edge
opposite to it outside, makes a side step of the set. -/
theorem exists_isSideStep_of_oneSide {X : Finset {t : K.Tet // ∃ i, K.vertex t i = v}}
    {y : {t : K.Tet // ∃ i, K.vertex t i = v}} (hy : y ∉ X) {f : {f : K.Face // K.IsFaceAt v f}}
    (hf : L.sides y ∩ L.cut X = {f})
    (hr : ∀ r, y ∈ L.star r → r ∉ L.ends f → Disjoint (L.star r) X) :
    ∃ P, K.IsSideStep v (starTets X) y.1 P := by
  obtain ⟨i, hi⟩ := y.2
  obtain ⟨hfy, hfc⟩ := mem_inter.1 (hf ▸ mem_singleton_self f : f ∈ L.sides y ∩ L.cut X)
  obtain ⟨j, hjv, hjf⟩ := (hL.mem_sides _ _).1 hfy
  have hji : j ≠ i := fun h => hjv (h ▸ hi)
  obtain rfl : sideAt hi hji = f := Subtype.ext hjf
  have hout : ∀ a, a ≠ i → a ≠ j → (K.mate (y.1, a)).1 ∉ starTets X := fun a hai haj h => by
    have h' := mem_inter.2
      ⟨hL.sideAt_mem_sides y hi hai, (hL.sideAt_mem_cut_iff hy hi hai).2 h⟩
    rw [hf, mem_singleton] at h'
    exact haj (eq_of_faceOf_eq (congrArg Subtype.val h'))
  have hedge : ∀ u ∈ starTets X, ∀ a b, a ≠ b → K.edge u a b ≠ K.edge y.1 i j := by
    intro u hu a b hab he
    obtain ⟨u, huX, rfl⟩ := mem_map.1 hu
    change K.edge u.1 a b = _ at he
    have hv : v ∈ K.ends (K.edge y.1 i j) := by
      rw [K.ends_edge _ _ _ hji.symm, hi]
      exact Sym2.mem_mk_left _ _
    refine disjoint_left.1 (hr ⟨_, hv⟩ (hL.mem_star hji.symm rfl) fun hmem => ?_)
      (hL.mem_star hab he) huX
    obtain ⟨c, hcj, hci, hce⟩ := hL.exists_place_of_mem_ends hi hji hmem
    have h := congrArg K.ends hce
    rw [K.ends_edge _ _ _ hci.symm, K.ends_edge _ _ _ hji.symm, Sym2.congr_right] at h
    exact hcj (K.vertex_injective _ h)
  obtain ⟨P, hP, -⟩ := exists_isSideStep hi hji.symm (fun h => hy ((mem_map' _).1 h))
    ((hL.sideAt_mem_cut_iff hy hi hji).1 hfc) hout hedge
  exact ⟨P, hP⟩

/-- A tetrahedron with two sides at `v` in the boundary of a set, all tetrahedra at their common
edge inside once it is added, makes a side step of the rest of the star. -/
theorem exists_isSideStep_of_twoSides {X : Finset {t : K.Tet // ∃ i, K.vertex t i = v}}
    {y : {t : K.Tet // ∃ i, K.vertex t i = v}} (hy : y ∉ X)
    {f f' : {f : K.Face // K.IsFaceAt v f}} {r : {e : K.Edge // v ∈ K.ends e}} (hff : f ≠ f')
    (hf : L.sides y ∩ L.cut X = {f, f'}) (hr : r ∈ L.ends f) (hr' : r ∈ L.ends f')
    (hsub : L.star r ⊆ insert y X) :
    ∃ P, K.IsSideStep v (starTets (insert y X)ᶜ) y.1 P := by
  obtain ⟨i, hi⟩ := y.2
  have hfm : ∀ g ∈ ({f, f'} : Finset _), ∃ a, ∃ hai : a ≠ i, sideAt hi hai = g ∧
      (K.mate (y.1, a)).1 ∈ starTets X := fun g hg => by
    rw [← hf] at hg
    obtain ⟨hgy, hgc⟩ := mem_inter.1 hg
    obtain ⟨a, hav, hag⟩ := (hL.mem_sides _ _).1 hgy
    have hai : a ≠ i := fun h => hav (h ▸ hi)
    obtain rfl : sideAt hi hai = g := Subtype.ext hag
    exact ⟨a, hai, rfl, (hL.sideAt_mem_cut_iff hy hi hai).1 hgc⟩
  obtain ⟨a, hai, rfl, haX⟩ := hfm f (by simp)
  obtain ⟨a', hai', rfl, haX'⟩ := hfm f' (by simp)
  have haa : a ≠ a' := fun h => hff (Subtype.ext (h ▸ rfl))
  obtain ⟨j, hji, hja, hja'⟩ :=
    (by decide : ∀ i a a' : Fin 4, ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ a') i a a'
  -- the four places are different
  have hfour : ∀ b, b ≠ i → b ≠ j → b = a ∨ b = a' :=
    (by decide : ∀ i j a a' : Fin 4, j ≠ i → a ≠ i → a' ≠ i → a ≠ a' → j ≠ a → j ≠ a' →
      ∀ b, b ≠ i → b ≠ j → b = a ∨ b = a') i j a a' hji hai hai' haa hja hja'
  have hjX : (K.mate (y.1, j)).1 ∉ starTets X := fun h => by
    have h' := mem_inter.2
      ⟨hL.sideAt_mem_sides y hi hji, (hL.sideAt_mem_cut_iff hy hi hji).2 h⟩
    rw [hf, mem_insert, mem_singleton] at h'
    rcases h' with h' | h'
    · exact hja (eq_of_faceOf_eq (congrArg Subtype.val h'))
    · exact hja' (eq_of_faceOf_eq (congrArg Subtype.val h'))
  have hmate : ∀ b, b ≠ i → ((K.mate (y.1, b)).1 ∈ starTets (insert y X)ᶜ ↔
      (K.mate (y.1, b)).1 ∉ starTets X) := fun b hb => by
    have hm := ((K.vertex_gluing (y.1, b)) i hb.symm).1.trans hi
    simp [show ∃ c, K.vertex (K.mate (y.1, b)).1 c = v from ⟨_, hm⟩,
      K.mate_fst_ne (y.1, b)]
  have hre : r.1 = K.edge y.1 i j := by
    obtain ⟨c, hca, hci, hce⟩ := hL.exists_place_of_mem_ends hi hai hr
    obtain ⟨c', hca', hci', hce'⟩ := hL.exists_place_of_mem_ends hi hai' hr'
    have h := congrArg K.ends (hce.trans hce'.symm)
    rw [K.ends_edge _ _ _ hci.symm, K.ends_edge _ _ _ hci'.symm, Sym2.congr_right] at h
    obtain rfl := K.vertex_injective _ h
    obtain rfl : c = j := by
      by_contra hcj
      exact (hfour c hci hcj).elim hca hca'
    exact hce.symm
  obtain ⟨P, hP, -⟩ := exists_isSideStep hi hji.symm
    (fun h => mem_compl.1 ((mem_map' _).1 h) (mem_insert_self y X))
    ((hmate j hji).2 hjX) (fun b hbi hbj h => (hmate b hbi).1 h
      ((hfour b hbi hbj).elim (fun e => e ▸ haX) fun e => e ▸ haX'))
    fun u hu p q hpq he => by
      obtain ⟨u, huY, rfl⟩ := mem_map.1 hu
      exact mem_compl.1 huY (hsub (hL.mem_star hpq (he.trans hre.symm)))
  exact ⟨P, hP⟩

/-- **Induction along a sweep.** A property of split sets of `v` which holds at one tetrahedron
with the edge `eS`, passes along the side steps that miss `eS` and, backwards, along the side
steps of the rest of the star that miss `eN`, holds at the rest of a tetrahedron with the edge
`eN`. -/
theorem sweep_induction {eS eN : K.Edge} (hS : v ∈ K.ends eS) (hN : v ∈ K.ends eN)
    {Q : ∀ X : Finset K.Tet, K.IsSplitSet v X → Prop}
    (start : ∀ t i s, K.vertex t i = v → s ≠ i → K.edge t i s = eS →
      ∀ hX : K.IsSplitSet v {t}, Q {t} hX)
    (step : ∀ X t P, K.IsSideStep v X t P → K.edge t (P 0) (P 2) ≠ eS →
      ∀ (hX : K.IsSplitSet v X) (hX' : K.IsSplitSet v (insert t X)),
        Q X hX → Q (insert t X) hX')
    (stepRest : ∀ X X' Y t P, K.IsSideStep v Y t P → K.edge t (P 0) (P 2) ≠ eN →
      (∀ u, (∃ i, K.vertex u i = v) → (u ∈ insert t Y ↔ u ∉ X)) →
      (∀ u, (∃ i, K.vertex u i = v) → (u ∈ Y ↔ u ∉ X')) →
      ∀ (hX : K.IsSplitSet v X) (hX' : K.IsSplitSet v X') (_ : K.IsSplitSet v Y)
        (_ : K.IsSplitSet v (insert t Y)), Q X hX → Q X' hX') :
    ∃ t i s, K.vertex t i = v ∧ s ≠ i ∧ K.edge t i s = eN ∧
      ∃ (X : Finset K.Tet) (hX : K.IsSplitSet v X),
        (∀ u, (∃ i, K.vertex u i = v) → (u ∈ ({t} : Finset K.Tet) ↔ u ∉ X)) ∧ Q X hX := by
  obtain ⟨T₀, -, -, ⟨a₀, b₀, hab₀, hv₀, he₀⟩, -⟩ := exists_two_tets hS
  obtain ⟨N₁, N₂, hne, hN₁, hN₂⟩ := exists_two_tets hN
  obtain ⟨T₁, hT, a₁, b₁, hab₁, hv₁, he₁⟩ : ∃ T₁, T₀ ≠ T₁ ∧
      ∃ a b, a ≠ b ∧ K.vertex T₁.1 a = v ∧ K.edge T₁.1 a b = eN := by
    by_cases h : T₀ = N₁
    · exact ⟨N₂, h ▸ hne, hN₂⟩
    · exact ⟨N₁, h, hN₁⟩
  have key : ∀ (W W' : Finset K.Tet) (hW : K.IsSplitSet v W) (hW' : K.IsSplitSet v W'),
      W = W' → Q W hW → Q W' hW' := by
    rintro W W' hW hW' rfl h
    exact h
  have hat : ∀ X : Finset {t : K.Tet // ∃ i, K.vertex t i = v}, ∀ u ∈ starTets X,
      ∃ i, K.vertex u i = v := fun X u hu => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 hu
    exact u.2
  obtain ⟨hX, hend⟩ : ∃ hX : K.IsSplitSet v (starTets (univ.erase T₁)), Q _ hX := by
    refine growth_induction (Q := fun X => ∃ hX : K.IsSplitSet v (starTets X), Q _ hX)
      L.isLinkedSet_erase hT ?_ fun X y h0 ht hy hyt hp hLX hLY hLX' hLY' hQ => ?_
    · have h : starTets {T₀} = ({T₀.1} : Finset K.Tet) := map_singleton _ _
      refine ⟨h.symm ▸ isSplitSet_singleton hv₀,
        key {T₀.1} _ (isSplitSet_singleton hv₀) _ h.symm ?_⟩
      exact start _ _ _ hv₀ hab₀.symm he₀ _
    obtain ⟨hX, hQ⟩ := hQ
    have hX' : K.IsSplitSet v (starTets (insert y X)) := hL.isSplitSet fun e => by
      rcases L.degree_cut hLX' hLY' e with h | h <;> omega
    refine ⟨hX', ?_⟩
    have hins : ∀ Z, starTets (insert y Z) = insert y.1 (starTets Z) := fun Z => map_insert _ _ _
    have ht' : T₁ ∈ (insert y X)ᶜ := by simp [ht, hyt.symm]
    rcases L.sweep_step hy ⟨T₁, ht'⟩ hp hLX hLY hLX' hLY' with
      ⟨f, hf, hr⟩ | ⟨f, f', r, hff, hf, hr, hr', hsub⟩
    · obtain ⟨P, hP⟩ := hL.exists_isSideStep_of_oneSide hy hf hr
      refine key _ _ (hins X ▸ hX') hX' (hins X).symm (step _ _ P hP ?_ hX _ hQ)
      exact he₀ ▸ (hP.edge_ne _ (mem_map_of_mem _ h0) a₀ b₀ hab₀).symm
    · obtain ⟨P, hP⟩ := hL.exists_isSideStep_of_twoSides hy hff hf hr hr' hsub
      have hrest : ∀ u, (∃ i, K.vertex u i = v) →
          (u ∈ starTets (insert y X)ᶜ ↔ u ∉ starTets (insert y X)) := fun u hu => by simp [hu]
      have hrest' : ∀ u, (∃ i, K.vertex u i = v) →
          (u ∈ insert y.1 (starTets (insert y X)ᶜ) ↔ u ∉ starTets X) := fun u hu => by
        rcases eq_or_ne u y.1 with rfl | h
        · simp [hy]
        · simp [hu, h]
      refine stepRest _ _ _ _ P hP (he₁ ▸ (hP.edge_ne _ (mem_map_of_mem _ ht') a₁ b₁ hab₁).symm)
        hrest' hrest hX hX' (hX'.compl hrest (hat _)) (hX.compl hrest' fun u hu => ?_) hQ
      rcases mem_insert.1 hu with rfl | hu
      · exact y.2
      · exact hat _ u hu
  exact ⟨T₁.1, a₁, b₁, hv₁, hab₁.symm, he₁, _, hX, fun u hu => by simp [hu], hend⟩

end IsStarSphere

end TetComplex

end SpineCalculus

end
