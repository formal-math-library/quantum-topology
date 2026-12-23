/-
Bubble moves of complexes of tetrahedra and of H-triangulations.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.BubbleStep

/-!
# Bubble moves

A bubble move of H-triangulations blows up a face inside the manifold.  On the complexes of
tetrahedra, which know the gluings and the link but not the maps into the manifold, it is a bubble
move of complexes.

## Main result

* `Published2.Links.SpineCalculus.exists_bubbleHMove_iff`: two H-triangulations differ by a bubble
  move exactly when their complexes do and the larger one crushes to the smaller one.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus SpineCalculus.TetComplex
open Equiv (Perm swap)
open scoped Manifold

namespace Published2.Links.SpineCalculus

/-- Two different sides of one face are glued, by the permutation that carries the apex to the apex
and matches the corners. -/
theorem glued_of_faceAt_eq {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsQuasiRegular) {x y : T.Tet × Fin 4} (hne : y ≠ x) (hf : faceAt T y = faceAt T x)
    {φ : Perm (Fin 4)} (hφ : φ x.2 = y.2)
    (hc : ∀ b, b ≠ x.2 → cornerPoint hT y.1 (φ b) = cornerPoint hT x.1 b) :
    T.neighbourSide x.1 x.2 = y ∧ T.gluingPerm x.1 x.2 = φ := by
  obtain rfl := (eq_or_eq_neighbourSide_of_faceAt_eq hf).resolve_left hne
  refine ⟨rfl, Equiv.ext fun b => ?_⟩
  rcases eq_or_ne b x.2 with rfl | hb
  · rw [hφ, gluingPerm_apply_self]
  · exact cornerPoint_injective hT _ ((cornerPoint_neighbourSide hT hb).trans (hc b hb).symm)

/-- Only the side of the first new tetrahedron opposite to the new vertex is the face blown up. -/
theorem eq_of_bubbleFace_eq {F : Type} {base : F} {j : Fin 2} {v : Fin 4}
    (h : bubbleFace base j (swap 0 1 v) = .inl (.inl base)) : j = 0 ∧ v = 3 := by
  revert h
  fin_cases j <;> fin_cases v
  all_goals first
    | exact fun _ => ⟨rfl, rfl⟩
    | exact fun h => absurd h Sum.inr_ne_inl
    | exact fun h => absurd (Sum.inl_injective h) Sum.inr_ne_inl

/-- The new tetrahedra have their sides at the new vertex in common. -/
theorem bubbleFace_one {F : Type} (base : F) {v : Fin 4} (h : v ≠ 3) :
    bubbleFace base 1 (swap 0 1 v) = bubbleFace base 0 (swap 0 1 v) := by
  revert h
  fin_cases v
  all_goals first
    | exact fun _ => rfl
    | exact fun h => absurd rfl h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L L' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)} {hπ : H.tri.IsPositiveNumbering o π}
  {hπ' : H'.tri.IsPositiveNumbering o π'} (N : (toTetComplex H' hπ').Bubble (toTetComplex H hπ))

/-- The vertices of a new tetrahedron by their official names: the new vertex is `3` and the edge of
the link joins `1` and `2`. -/
def named (j : Fin 2) : Perm (Fin 4) :=
  π' (N.tet (.inr j)) * N.order j * swap 0 1

/-- The point at a named vertex. -/
theorem cornerVertex_named (j : Fin 2) (v : Fin 4) :
    cornerVertex H' (N.tet (.inr j)) (named N j v) = N.point (swap 0 1 v) :=
  N.vertex_new j (swap 0 1 v)

/-- The face opposite to a named vertex. -/
theorem faceAt_named (j : Fin 2) (v : Fin 4) :
    faceAt H'.tri (N.tet (.inr j), named N j v) =
      N.face (bubbleFace N.base j (swap 0 1 v)) :=
  N.face_new j (swap 0 1 v)

/-- The edge between two named vertices. -/
theorem edgeOf_named (j : Fin 2) {v w : Fin 4} (h : swap 0 1 v < swap 0 1 w) :
    edgeOf H'.tri (N.tet (.inr j)) (named N j v) (named N j w) =
      N.edge (bubbleEdge N.rim (swap 0 1 v) (swap 0 1 w)) :=
  N.edge_new j _ _ h

variable (hκ : ∀ t, π' (N.tet (.inl t)) = π t)

include hκ

/-- The point at a vertex of a kept tetrahedron. -/
theorem cornerVertex_kept (t : H.tri.Tet) (a : Fin 4) :
    cornerVertex H' (N.tet (.inl t)) a = N.vertexMap (cornerVertex H t a) := by
  have h := N.vertex_kept t ((π t).symm a)
  change cornerVertex H' _ (π' (N.tet (.inl t)) _) = N.vertexMap (cornerVertex H t (π t _)) at h
  rwa [hκ, Equiv.apply_symm_apply] at h

/-- The edge between two vertices of a kept tetrahedron. -/
theorem edgeOf_kept (t : H.tri.Tet) {a b : Fin 4} (hab : a ≠ b) :
    edgeOf H'.tri (N.tet (.inl t)) a b = N.edge (.inl (edgeOf H.tri t a b)) := by
  have h := N.edge_kept t ((π t).symm a) ((π t).symm b) ((π t).symm.injective.ne hab)
  change edgeOf H'.tri _ (π' (N.tet (.inl t)) _) (π' (N.tet (.inl t)) _) =
    N.edge (.inl (edgeOf H.tri t (π t _) (π t _))) at h
  rwa [hκ, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

/-- The face opposite to a vertex of a kept tetrahedron. -/
theorem exists_faceAt_kept (t : H.tri.Tet) (a : Fin 4) :
    ∃ x, faceAt H'.tri (N.tet (.inl t), a) = N.face (.inl x) ∧
      faceAt H.tri (t, a) = Sum.elim id (fun _ => N.base) x := by
  have h := N.face_kept t ((π t).symm a)
  change ∃ x, faceAt H'.tri (_, π' (N.tet (.inl t)) _) = _ ∧ faceAt H.tri (t, π t _) = _ at h
  rwa [hκ, Equiv.apply_symm_apply] at h

/-- **From the complexes to the manifold.**  If the complexes of two H-triangulations differ by a
bubble move and the larger triangulation crushes to the smaller one along the kept tetrahedra, then
the triangulations differ by a bubble move with these kept tetrahedra. -/
theorem exists_bubbleHMove (hc : CrushesTo H'.tri H.tri fun t => N.tet (.inl t)) :
    ∃ m : BubbleHMove H H', ∀ t, (m.keep t).1 = N.tet (.inl t) := by
  have hQ := H.quasiRegular
  have hQ' := H'.quasiRegular
  let p : Fin 2 → H'.tri.Tet := fun j => N.tet (.inr j)
  let κ : H.tri.Tet → H'.tri.Tet := fun t => N.tet (.inl t)
  let l := named N
  have hp : Function.Injective p := N.tet.injective.comp Sum.inr_injective
  have hκi : Function.Injective κ := N.tet.injective.comp Sum.inl_injective
  have hκp : ∀ t j, κ t ≠ p j := fun t j h => Sum.inl_ne_inr (N.tet.injective h)
  have hcn (v : Fin 4) : cornerPoint hQ' (p 1) (l 1 v) = cornerPoint hQ' (p 0) (l 0 v) :=
    congrArg Subtype.val ((cornerVertex_named N 1 v).trans (cornerVertex_named N 0 v).symm)
  have hck {t u : H.tri.Tet} {a b : Fin 4} (h : cornerPoint hQ t a = cornerPoint hQ u b) :
      cornerPoint hQ' (κ t) a = cornerPoint hQ' (κ u) b :=
    congrArg Subtype.val ((cornerVertex_kept N hκ t a).trans
      ((congrArg N.vertexMap (Subtype.ext h)).trans (cornerVertex_kept N hκ u b).symm))
  -- the side of the first new tetrahedron at the face is glued to a kept one
  obtain ⟨t₀, a₀, hy⟩ : ∃ t a, H'.tri.neighbourSide (p 0) (l 0 3) = (κ t, a) := by
    obtain ⟨t | j, hx⟩ := N.tet.surjective (H'.tri.neighbourSide (p 0) (l 0 3)).1
    · exact ⟨t, _, Prod.ext hx.symm rfl⟩
    · exfalso
      obtain ⟨v, hv⟩ := (l j).surjective (H'.tri.neighbourSide (p 0) (l 0 3)).2
      have hside : H'.tri.neighbourSide (p 0) (l 0 3) = (p j, l j v) := Prod.ext hx.symm hv.symm
      have hf := faceAt_neighbourSide (T := H'.tri) (p 0, l 0 3)
      rw [hside, faceAt_named, faceAt_named] at hf
      obtain ⟨rfl, rfl⟩ := eq_of_bubbleFace_eq (N.face.injective hf)
      exact H'.tri.neighbourSide_ne _ _ hside
  let g := H'.tri.gluingPerm (p 0) (l 0 3)
  let outerMap : Perm (Fin 4) := g * l 0
  have hapex : outerMap 3 = a₀ := by
    rw [Perm.mul_apply, gluingPerm_apply_self, hy]
  have hface₀ : faceAt H'.tri (κ t₀, a₀) = N.face (.inl (.inl N.base)) := by
    rw [← hy, faceAt_neighbourSide (p 0, l 0 3), faceAt_named]
    rfl
  have hbase : faceAt H.tri (t₀, a₀) = N.base := by
    obtain ⟨x, hx, hx'⟩ := exists_faceAt_kept N hκ t₀ a₀
    obtain rfl := Sum.inl_injective (N.face.injective (hx.symm.trans hface₀))
    exact hx'
  -- the other side of the face, and the second new tetrahedron
  have hside₀ {t : H.tri.Tet} {a : Fin 4}
      (h : faceAt H'.tri (κ t, a) = N.face (.inl (.inl N.base))) : (t, a) = (t₀, a₀) := by
    rcases eq_or_eq_neighbourSide_of_faceAt_eq (h.trans (faceAt_named N 0 3).symm) with e | e
    · exact absurd (congrArg Prod.fst e) (hκp t 0)
    · have e' : (κ t, a) = (κ t₀, a₀) := e.trans hy
      exact Prod.ext (hκi (congrArg Prod.fst e')) (congrArg (fun x => x.2) e')
  obtain ⟨s, hs⟩ : ∃ s, H.tri.neighbourSide t₀ a₀ = s := ⟨_, rfl⟩
  have hsbase : faceAt H.tri s = N.base := by
    rw [← hs, faceAt_neighbourSide (t₀, a₀), hbase]
  have hsne : s ≠ (t₀, a₀) := hs ▸ H.tri.neighbourSide_ne t₀ a₀
  have hsface : faceAt H'.tri (κ s.1, s.2) = N.face (.inl (.inr ())) := by
    obtain ⟨f | ⟨⟩, hx, hx'⟩ := exists_faceAt_kept N hκ s.1 s.2
    · obtain rfl : f = N.base := hx'.symm.trans hsbase
      exact absurd (hside₀ hx) hsne
    · exact hx
  let keep : H.tri.Tet ≃ {t : H'.tri.Tet // t ∉ Set.range p} := Equiv.ofBijective
    (fun t => ⟨κ t, fun ⟨j, hj⟩ => hκp t j hj.symm⟩)
    ⟨fun _ _ h => hκi (congrArg Subtype.val h), fun ⟨t', ht'⟩ => by
      obtain ⟨t | j, rfl⟩ := N.tet.surjective t'
      exacts [⟨t, rfl⟩, absurd ⟨j, rfl⟩ ht']⟩
  -- the edge that is rerouted
  have hrim : H.tri.edge t₀ ⟨{outerMap 1, outerMap 2},
      Finset.card_pair (outerMap.injective.ne (by decide))⟩ = N.rim 0 2 := by
    have h12 : outerMap 1 ≠ outerMap 2 := outerMap.injective.ne (by decide)
    have h := H'.tri.joinEdge_neighbourSide (t := p 0) ((l 0).injective.ne (show (1 : Fin 4) ≠ 2
      by decide)) ((l 0).injective.ne (show (1 : Fin 4) ≠ 3 by decide))
      ((l 0).injective.ne (show (2 : Fin 4) ≠ 3 by decide))
    rw [hy] at h
    have h' : edgeOf H'.tri (κ t₀) (outerMap 1) (outerMap 2) = N.edge (.inl (N.rim 0 2)) := by
      refine (edgeOf_eq_joinEdge h12).trans (h.trans ?_)
      rw [← edgeOf_eq_joinEdge ((l 0).injective.ne (by decide))]
      exact edgeOf_named N 0 (v := 1) (w := 2) (by decide)
    rw [edgeOf_kept N hκ t₀ h12] at h'
    exact (edgeOf_eq h12).symm.trans (Sum.inl_injective (N.edge.injective h'))
  refine ⟨{
    pillow := p
    pillow_injective := hp
    keep := keep
    label := l
    outerSide := (t₀, a₀)
    outerMap := outerMap
    outerMap_apex := hapex
    glue_inner := fun v hv => ?_
    glue_first := ?_
    glue_second := ?_
    glue_keep := fun t a h₁ h₂ => ?_
    ideal_keep := fun t a => iff_of_false (hQ'.1 _ _) (hQ.1 _ _)
    ideal_centre := hQ'.1 _ _
    crushes := hc
    old_mem := ?_
    link_iff := fun t e => ?_
    rerouted := fun a ha => ?_ }, fun _ => rfl⟩
  · refine glued_of_faceAt_eq hQ' (x := (p 0, l 0 v)) (y := (p 1, l 1 v))
      (fun h => absurd (hp (congrArg Prod.fst h)) (by decide)) ?_ (by simp) fun b _ => ?_
    · rw [faceAt_named, faceAt_named, bubbleFace_one _ hv]
    · obtain ⟨w, rfl⟩ := (l 0).surjective b
      simpa using hcn w
  · have h := H'.tri.neighbourSide_neighbourSide (p 0) (l 0 3)
    have h' := H'.tri.gluingPerm_neighbourSide (p 0) (l 0 3)
    rw [hy] at h h'
    exact ⟨h, h'.trans (by simp [outerMap, g]; rfl)⟩
  · have hg : H.tri.gluingPerm t₀ a₀ a₀ = s.2 := hs ▸ gluingPerm_apply_self _ _ _
    change H'.tri.neighbourSide (κ (H.tri.neighbourSide t₀ a₀).1) (H.tri.neighbourSide t₀ a₀).2 =
        _ ∧ H'.tri.gluingPerm (κ (H.tri.neighbourSide t₀ a₀).1) (H.tri.neighbourSide t₀ a₀).2 = _
    rw [hs]
    refine glued_of_faceAt_eq hQ' (x := (κ s.1, s.2)) (y := (p 1, l 1 3))
      (fun h => hκp _ _ (congrArg Prod.fst h).symm)
      ((faceAt_named N 1 3).trans hsface.symm) (by simp [← hg, ← hapex]) fun b hb => ?_
    obtain ⟨c, rfl⟩ := (H.tri.gluingPerm t₀ a₀).surjective b
    obtain ⟨v, rfl⟩ := outerMap.surjective c
    have hc : outerMap v ≠ a₀ := fun h => hb (h ▸ hg)
    have hv : v ≠ 3 := fun h => hc (h ▸ hapex)
    have h₁ : cornerPoint hQ s.1 (H.tri.gluingPerm t₀ a₀ (outerMap v)) =
        cornerPoint hQ t₀ (outerMap v) := hs ▸ cornerPoint_neighbourSide hQ hc
    have h₂ := cornerPoint_neighbourSide hQ' (t := p 0) ((l 0).injective.ne hv)
    rw [hy] at h₂
    simpa using (hcn v).trans (h₂.symm.trans (hck h₁.symm))
  · have hf : faceAt H.tri (t, a) ≠ N.base := fun h => by
      rcases eq_or_eq_neighbourSide_of_faceAt_eq (h.trans hbase.symm) with e | e
      exacts [h₁ e, h₂ e]
    have key {x : H.tri.Tet × Fin 4} (h : faceAt H.tri x = faceAt H.tri (t, a)) :
        faceAt H'.tri (κ x.1, x.2) = N.face (.inl (.inl (faceAt H.tri (t, a)))) := by
      obtain ⟨f | ⟨⟩, hx, hx'⟩ := exists_faceAt_kept N hκ x.1 x.2
      · obtain rfl : f = faceAt H.tri (t, a) := hx'.symm.trans h
        exact hx
      · exact absurd (h.symm.trans hx') hf
    obtain ⟨z, hz⟩ : ∃ z, H.tri.neighbourSide t a = z := ⟨_, rfl⟩
    change H'.tri.neighbourSide (κ t) a =
      (κ (H.tri.neighbourSide t a).1, (H.tri.neighbourSide t a).2) ∧ _
    rw [hz]
    refine glued_of_faceAt_eq hQ' (x := (κ t, a)) (y := (κ z.1, z.2)) (fun h => ?_)
      ((key (hz ▸ faceAt_neighbourSide (t, a))).trans (key rfl).symm)
      (hz ▸ gluingPerm_apply_self _ _ _)
      fun b hb => hck (hz ▸ cornerPoint_neighbourSide hQ hb)
    exact H.tri.neighbourSide_ne t a (hz.trans (Prod.ext (hκi (congrArg Prod.fst h))
      (congrArg (fun x => x.2) h)))
  · exact hrim ▸ N.rim_mem
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 e.2
    obtain rfl : e = ⟨{a, b}, Finset.card_pair hab⟩ := Subtype.ext he
    rw [hrim, ← edgeOf_eq hab, ← edgeOf_eq hab]
    change edgeOf H'.tri (κ t) a b ∈ _ ↔ _
    rw [edgeOf_kept N hκ t hab]
    rcases eq_or_ne (edgeOf H.tri t a b) (N.rim 0 2) with h | h
    · exact iff_of_false (h ▸ N.rim_notMem) fun h' => h'.2 h
    · exact (N.link_kept _ h).trans (and_iff_left h).symm
  · have key : ∀ a : Fin 4, a ≠ 3 → swap 0 1 a < swap 0 1 3 ∧
        ((if swap 0 1 a = 0 then 0 else if swap 0 1 a = 1 then 1 else 2 : Fin 3) ≠ 1 ↔ a ≠ 0) := by
      decide
    rw [← edgeOf_eq ((l 0).injective.ne ha.symm), edgeOf_swap (p 0) (l 0 a),
      edgeOf_named N 0 (key a ha).1]
    exact (N.link_new _).trans (key a ha).2

omit hκ

/-- **Bubble moves.**  Let `H` and `H'` be H-triangulations of links in an oriented three-manifold
with positive numberings, and let `κ` send the tetrahedra of `H` to tetrahedra of `H'` with the same
numberings.  Then there is an official bubble move `SpineCalculus.BubbleHMove` from `H` to `H'`
which keeps the tetrahedra by `κ` exactly when `H'` crushes to `H` along `κ` and there is a bubble
move `SpineCalculus.TetComplex.Bubble` of their complexes which keeps the tetrahedra by `κ`. -/
theorem exists_bubbleHMove_iff (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H'.tri.IsPositiveNumbering o π') {κ : H.tri.Tet → H'.tri.Tet}
    (hκ : ∀ t, π' (κ t) = π t) :
    (∃ m : BubbleHMove H H', ∀ t, (m.keep t).1 = κ t) ↔ CrushesTo H'.tri H.tri κ ∧
      ∃ N : (toTetComplex H' hπ').Bubble (toTetComplex H hπ), ∀ t, N.tet (.inl t) = κ t := by
  constructor
  · rintro ⟨m, hm⟩
    obtain rfl : (fun t => (m.keep t).1) = κ := funext hm
    exact ⟨m.crushes, m.exists_bubble hπ hπ' hκ⟩
  · rintro ⟨hc, N, hN⟩
    obtain rfl : (fun t => N.tet (.inl t)) = κ := funext hN
    exact exists_bubbleHMove N hκ hc

end Published2.Links.SpineCalculus
