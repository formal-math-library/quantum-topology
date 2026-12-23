/-
Lemmas only: pushes of tongues are flips, so they keep exactness.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.BothSigns
import Canon.Lemmas.FloerLinks.Detection.Tongue.FlipExact
import Canon.Lemmas.FloerLinks.Detection.Tongue.Invariant

/-!
# Pushes keep exactness

A pushed square is free at its new vertex of even level, so its sector there is a fan.  Where the
squares run along the curve, the cube on its positive side meets, turning round the old edge, the
negative side of another square.  So the pushed square may be flipped, for the signs and for the
opposite ones (`FloerLinks.Detection.IsPush.isFlippable`), and a push keeps exactness on the
cubes (`FloerLinks.Detection.IsPush.isCubeExact`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace edgeEnd IsExposed SameSector IsAcuteAt)

variable {ι : Type*} {lo hi : Vertex} {sq : ι → Square} {a b : TongueState ι} {t : ι}
  {u p q : Vertex} {neg : Square → Bool} {ε : ℤˣ}

/-- The edges of a face at its vertex lie on the two axes in its plane. -/
theorem exists_axis_of_boundary_ne_zero {v w : Vertex} {o : Lattice.Octant} {p : Plane}
    (h : (octantFace v o p).boundary v w ≠ 0) : ∃ a, a ≠ p ∧ w = edgeEnd v o a := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨x', y', z'⟩ := w
  obtain ⟨i, j, k⟩ := o
  by_contra hn
  simp only [not_exists, not_and] at hn
  have n₁ := hn .xy
  have n₂ := hn .xz
  have n₃ := hn .yz
  apply h
  cases p <;> cases i <;> cases j <;> cases k <;>
    simp [octantFace, edgeEnd, Square.boundary, edgeChain, Square.top, Square.middle₁,
      Square.middle₂, Vertex.ext_iff, sub_eq_add_neg] at n₁ n₂ n₃ ⊢ <;> omega

/-- The ends of an edge of a square have levels of different parity. -/
theorem level_emod_two_of_boundary_ne_zero {s : Square} {v w : Vertex} (h : s.boundary v w ≠ 0) :
    v.level % 2 ≠ w.level % 2 := by
  obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq
    (mem_squareVertices.1 (mem_squareVertices_of_boundary_ne_zero h)) true
  rw [← hface] at h
  obtain ⟨A, -, rfl⟩ := exists_axis_of_boundary_ne_zero h
  exact (Lattice.level_edgeEnd v o A).symm

/-- **A square at an odd end of its old edge meets another negative side.**  If the squares on
the edge run along it with one sign, the next square of its positive sector shows that sector its
negative side. -/
theorem exists_joined_of_along
    (hneg : ∀ r, neg (sq r) = (sq r).negSide (ε * a.τ r)) {v w : Vertex} (hv : v.level % 2 = 1)
    (hbox : ∀ o, IsBoxCube lo hi (Lattice.octantCube v o)) (hac : IsAcuteAt (Set.range sq) v)
    (ht : (sq t).boundary v w ≠ 0)
    (halong : ∀ r, (sq r).boundary v w ≠ 0 → edgeSign sq a.τ r v w = edgeSign sq a.τ t v w) :
    IsFlipJoined lo hi (Set.range sq) neg (sq t) := by
  obtain ⟨o, hface, hside, hcube⟩ := exists_octantFace_eq
    (mem_squareVertices.1 (mem_squareVertices_of_boundary_ne_zero ht)) (!neg (sq t))
  rw [← hface] at ht
  obtain ⟨A, hA, rfl⟩ := exists_axis_of_boundary_ne_zero ht
  have hexp : IsExposed (Set.range sq) v o (sq t).plane :=
    show octantFace v o _ ∈ Set.range sq by rw [hface]; exact Set.mem_range_self t
  obtain ⟨o', q, hs, ⟨r, hr⟩, hne, hbd, hflip⟩ := exists_next_face hac hexp hA
  rw [hface] at hne hflip
  have h₁ : (o.side (sq t).plane == (sq t).negSide (a.τ t)) ≠
      (o'.side q == (sq r).negSide (a.τ r)) := hr ▸ hflip (a.τ t) (a.τ r) (by
    rw [← hr] at hbd ⊢
    exact (halong r hbd).symm)
  have hside' : o'.side q = neg (sq r) := by
    rw [hneg] at hside ⊢
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [one_mul] at hside ⊢
      revert h₁
      rw [hside]
      cases (sq t).negSide (a.τ t) <;> cases (sq r).negSide (a.τ r) <;> cases o'.side q <;> simp
    · rw [neg_one_mul, negSide_neg] at hside ⊢
      revert h₁
      rw [hside]
      cases (sq t).negSide (a.τ t) <;> cases (sq r).negSide (a.τ r) <;> cases o'.side q <;> simp
  refine ⟨v, sq r, hface ▸ isRowEnd_octantFace hv o _, Set.mem_range_self r, hr ▸ hne,
    hr ▸ isRowEnd_octantFace hv o' q, ?_⟩
  rw [← hside', hr, Lattice.cubeOn_octantFace, ← hcube]
  exact reflTransGen_joined_of_sameSector hv hbox hs

/-- The sector of a free square on its negative side is a fan at its vertex. -/
theorem exists_isFan_of_isFreeAt (hneg : ∀ r, neg (sq r) = (sq r).negSide (ε * a.τ r)) {v : Vertex}
    (hv : v.level % 2 = 0) (hbox : ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hfree : IsFreeAt sq a.τ t v) : ∃ Z, IsFan lo hi (Set.range sq) neg (sq t) v Z := by
  have hiff : ∀ (r : ι) (x : Bool), (x == neg (sq r)) =
      ((x == (sq r).negSide (a.τ r)) == decide (ε = 1)) := fun r x => by
    rw [hneg]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · rw [neg_one_mul, negSide_neg]
      cases x <;> cases (sq r).negSide (a.τ r) <;> decide
  obtain ⟨o, P, hface, hsector, ho⟩ : ∃ o P, sq t = octantFace v o P ∧ SeesOneSign sq a.τ v o ∧
      o.side P = neg (sq t) := by
    obtain ⟨o, P, hface, h₁, h₂⟩ := hfree
    rcases Bool.eq_or_eq_not (o.side P) (neg (sq t)) with h | h
    · exact ⟨o, P, hface, h₁, h⟩
    · exact ⟨o.flip P, P, by rw [hface, Lattice.octantFace_flip], h₂,
        by rw [Lattice.Octant.side_flip_self, h, Bool.not_not]⟩
  obtain ⟨c, hc⟩ := hsector
  have key : ∀ o' R r, SameSector (Set.range sq) v o o' → sq r = octantFace v o' R →
      o'.side R = neg (sq r) := by
    intro o' R r hs hr
    have h₁ := hc o P t .refl hface
    have h₂ := hc o' R r hs hr
    have e₁ := hiff t (o.side P)
    have e₂ := hiff r (o'.side R)
    rw [h₁, ho, beq_self_eq_true] at e₁
    rw [h₂, ← e₁] at e₂
    exact eq_of_beq e₂
  refine ⟨Lattice.octantCube v '' {o' | SameSector (Set.range sq) v o o'}, hv, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rintro _ ⟨o', -, rfl⟩
    exact Lattice.hasCorner_octantCube v o'
  · rintro _ ⟨o', -, rfl⟩
    exact hbox o'
  · intro up
    rcases Bool.eq_or_eq_not up (o.side P) with rfl | rfl
    · rw [hface, Lattice.cubeOn_octantFace]
      exact Lattice.hasCorner_octantCube v o
    · rw [hface, ← Lattice.octantFace_flip, ← Lattice.Octant.side_flip_self,
        Lattice.cubeOn_octantFace]
      exact Lattice.hasCorner_octantCube v _
  · exact ⟨o, .refl, by rw [← ho, hface, Lattice.cubeOn_octantFace]⟩
  · rintro ⟨o', hs, he⟩
    rw [← ho, hface, ← Lattice.octantFace_flip, ← Lattice.Octant.side_flip_self,
      Lattice.cubeOn_octantFace] at he
    obtain rfl := Lattice.octantCube_injective v he
    have := key _ P t hs (by rw [hface, Lattice.octantFace_flip])
    simp [ho] at this
  · rintro s hns up ⟨o', hs, he⟩ hcor
    have hvert := s.vertex_of_hasCorner
      (show HasCorner (s.cubeOn true) v by
        cases up
        exacts [hcor, he ▸ Lattice.hasCorner_octantCube v o'])
      (show HasCorner (s.cubeOn false) v by
        cases up
        exacts [he ▸ Lattice.hasCorner_octantCube v o', hcor])
    obtain ⟨o₁, hface₁, hside₁, hcube₁⟩ := exists_octantFace_eq hvert up
    obtain rfl := Lattice.octantCube_injective v (he.trans hcube₁.symm)
    refine ⟨o'.flip s.plane, hs.trans (SameSector.flip fun h => hns (hface₁ ▸ h)), ?_⟩
    have hflip := Lattice.cubeOn_octantFace v (o'.flip s.plane) s.plane
    rw [Lattice.octantFace_flip, hface₁, Lattice.Octant.side_flip_self, hside₁] at hflip
    exact hflip.symm
  · rintro _ ⟨r, rfl⟩ - hcor ⟨o', hs, he⟩
    have hr : ∀ i, HasCorner ((sq r).cubeOn i) v := fun i => by
      rcases Bool.eq_or_eq_not i (neg (sq r)) with rfl | rfl
      exacts [hcor, he ▸ Lattice.hasCorner_octantCube v o']
    have hvert := (sq r).vertex_of_hasCorner (hr true) (hr false)
    obtain ⟨o₁, hface₁, hside₁, hcube₁⟩ := exists_octantFace_eq hvert (!neg (sq r))
    obtain rfl := Lattice.octantCube_injective v (he.trans hcube₁.symm)
    have := key o' _ r hs hface₁.symm
    simp [hside₁] at this

/-- **A pushed square may be flipped**, for the signs and for the opposite ones. -/
theorem IsPush.isFlippable (h : IsPush sq a t u p q b)
    (hmargin : ∀ r, ∀ v ∈ squareVertices (sq r), ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hacute : ∀ v, IsAcuteAt (Set.range sq) v) (hcv : IsCurve a.S a.next) (hrun : RunsAlong sq a)
    (hneg : ∀ r, neg (sq r) = (sq r).negSide (ε * a.τ r)) :
    IsFlippable lo hi (Set.range sq) neg (sq t) := by
  obtain ⟨hold, -, hnew, hend⟩ := h.edgeSign_sides hcv
  have hbd : ∀ {x y}, edgeSign sq a.τ t x y = 1 → (sq t).boundary x y ≠ 0 := fun {x y} e =>
    (edgeSign_ne_zero_iff a.τ t x y).1 (by rw [e]; norm_num)
  have hchain : curveChain a.S a.next u (a.next u) ≠ 0 := by
    rw [(h.old_edge hcv).1]; norm_num
  have halong : ∀ r, (sq r).boundary u (a.next u) ≠ 0 →
      edgeSign sq a.τ r u (a.next u) = edgeSign sq a.τ t u (a.next u) := fun r hr => by
    rw [hrun r u _ hchain ((edgeSign_ne_zero_iff a.τ r _ _).2 hr),
      hrun t u _ hchain (by rw [hold]; norm_num)]
  have hjoin : IsFlipJoined lo hi (Set.range sq) neg (sq t) := by
    have ht := hbd hold
    by_cases hl : u.level % 2 = 1
    · exact exists_joined_of_along hneg hl
        (hmargin t u (mem_squareVertices_of_boundary_ne_zero ht)) (hacute u) ht halong
    · have hl' : (a.next u).level % 2 = 1 := by
        have := level_emod_two_of_boundary_ne_zero ht
        omega
      have ht' : (sq t).boundary (a.next u) u ≠ 0 := by
        rw [boundary_swap]; exact neg_ne_zero.2 ht
      refine exists_joined_of_along hneg hl'
        (hmargin t _ (mem_squareVertices_of_boundary_ne_zero ht')) (hacute _) ht' fun r hr => ?_
      rw [edgeSign_swap r u (a.next u), edgeSign_swap t u (a.next u),
        halong r (by rw [boundary_swap]; exact neg_ne_zero.2 hr)]
  have hpq := level_emod_two_of_boundary_ne_zero (hbd hnew)
  obtain ⟨w, hw, hwl, hwm⟩ : ∃ w, (w = p ∨ w = q) ∧ w.level % 2 = 0 ∧
      w ∈ squareVertices (sq t) := by
    by_cases hl : p.level % 2 = 0
    exacts [⟨p, .inl rfl, hl, mem_squareVertices_of_boundary_ne_zero (hbd hend)⟩,
      ⟨q, .inr rfl, by omega, mem_squareVertices_of_boundary_ne_zero (hbd hnew)⟩]
  obtain ⟨Z, hZ⟩ := exists_isFan_of_isFreeAt hneg hwl (hmargin t w hwm) (h.free w hw hwl)
  exact ⟨Set.mem_range_self t, hjoin, w, Z, hZ⟩

/-- **A push keeps exactness on the cubes.** -/
theorem IsPush.isCubeExact (h : IsPush sq a t u p q b) (hsq : Function.Injective sq)
    (hinner : ∀ r, (sq r).IsInner lo hi)
    (hmargin : ∀ r, ∀ v ∈ squareVertices (sq r), ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hacute : ∀ v, IsAcuteAt (Set.range sq) v) (hcv : IsCurve a.S a.next) (hrun : RunsAlong sq a)
    (hexact : ∀ (ε : ℤˣ) (neg : Square → Bool), (∀ r, neg (sq r) = (sq r).negSide (ε * a.τ r)) →
      IsCubeExact lo hi (Set.range sq) neg)
    (ε : ℤˣ) (neg' : Square → Bool) (hneg' : ∀ r, neg' (sq r) = (sq r).negSide (ε * b.τ r)) :
    IsCubeExact lo hi (Set.range sq) neg' := by
  set neg : Square → Bool := Function.extend sq (fun r => (sq r).negSide (ε * a.τ r)) fun _ => false
  have hneg : ∀ r, neg (sq r) = (sq r).negSide (ε * a.τ r) := fun r => hsq.extend_apply _ _ r
  refine fun A hA => exists_isCubeCoboundary_update (Set.forall_mem_range.2 hinner)
    (h.isFlippable hmargin hacute hcv hrun hneg) (hexact ε neg hneg) ?_ ?_ hA
  · rw [hneg', hneg, h.sign_eq.1, mul_neg, negSide_neg]
  · rintro _ ⟨r, rfl⟩ hr
    rw [hneg', hneg, h.sign_eq.2 r fun e => hr (e ▸ rfl)]

/-- **Tongues keep exactness on both sides.**  From the exactness of a sampled chain this gives
the exactness hypothesis of `FloerLinks.Detection.exists_isLayeredChain_of_covered`. -/
theorem IsTonguePath.exact [Fintype ι] {l : List ι} (hpath : IsTonguePath sq a l b)
    (hsq : Function.Injective sq) (hinner : ∀ r, (sq r).IsInner lo hi)
    (hmargin : ∀ r, ∀ v ∈ squareVertices (sq r), ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hacute : ∀ v, IsAcuteAt (Set.range sq) v) (ha : a.IsReady sq)
    (hexact : ∀ (ε : ℤˣ) (neg : Square → Bool), (∀ r, neg (sq r) = (sq r).negSide (ε * a.τ r)) →
      IsCubeExact lo hi (Set.range sq) neg) :
    ∀ (ε : ℤˣ) (neg : Square → Bool), (∀ r, neg (sq r) = (sq r).negSide (ε * b.τ r)) →
      IsCubeExact lo hi (Set.range sq) neg := by
  induction hpath with
  | nil a => exact hexact
  | @cons a b c t u p q l hpush _ ih =>
    exact ih (hpush.isReady ha.curve ha)
      (hpush.isCubeExact hsq hinner hmargin hacute ha.curve ha.runsAlong hexact)

end FloerLinks.Detection
