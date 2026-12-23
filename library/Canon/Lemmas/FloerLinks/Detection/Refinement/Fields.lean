/-
Lemmas only: refinement keeps the clauses of sampled chains.
-/
import Canon.Lemmas.FloerLinks.Detection.Refinement.Curve
import Canon.Lemmas.FloerLinks.Detection.Refinement.EdgeFaces
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineVertex
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sector

/-!
# The clauses of sampled chains after refinement

Each clause of a sampled chain except exactness passes to the refined family with the refined
curve, whatever the factor.  A vertex inside a coarse edge has the sectors of that edge, one
inside a coarse square the two sides of the square, and a coarse vertex keeps its sectors.

## Main results

* `FloerLinks.Detection.boundary_refined`, `knot_refined`, `edges_refined`, `reach_refined`:
  the clauses at edges.
* `FloerLinks.Detection.free_refined`, `onCurve_refined`: the clauses at vertices.
* `FloerLinks.Detection.inner_refined`, `margin_refined`: the clauses on the box.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace octantCube IsExposed SameSector IsAcuteAt OnCoarse
  coarseCube coarseOctant)

variable {ι : Type*} {k : ℕ} {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {v : Vertex}

/-- A cube lies in a scaled box exactly when its coarse cube lies in the box. -/
theorem isBoxCube_scaled_iff (hk : 0 < k) {lo hi c : Vertex} :
    IsBoxCube (scaled k lo) (scaled k hi) c ↔ IsBoxCube lo hi (coarseCube k c) := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  simp only [IsBoxCube, scaled, coarseCube, Int.le_ediv_iff_mul_le hk',
    Int.ediv_lt_iff_lt_mul hk', mul_comm (k : ℤ)]

/-- The refined squares are inside the scaled box. -/
theorem inner_refined {lo hi : Vertex} (h : ∀ t, (sq t).IsInner lo hi) (x : ι × Fin k × Fin k) :
    (refinedSquare k sq x).IsInner (scaled k lo) (scaled k hi) := fun up =>
  (isBoxCube_scaled_iff x.2.1.pos).2
    ((isSubsquare_refinedSquare sq x).coarseCube_cubeOn x.2.1.pos up ▸ h x.1 up)

/-- A refined square is a face at a fine vertex exactly over the coarse face there. -/
theorem refinedSquare_eq_octantFace {x : ι × Fin k × Fin k} {o : Lattice.Octant} {p : Plane}
    (h : refinedSquare k sq x = octantFace v o p) :
    OnCoarse k v p ∧ sq x.1 = octantFace (coarseCube k v) (coarseOctant k v o) p :=
  (Lattice.isSubsquare_octantFace_iff x.2.1.pos _).1 (h ▸ isSubsquare_refinedSquare sq x)

/-- Over a coarse face there is a refined square. -/
theorem exists_refinedSquare_octantFace (hk : 0 < k) {t : ι} {o : Lattice.Octant} {p : Plane}
    (hp : OnCoarse k v p) (h : sq t = octantFace (coarseCube k v) (coarseOctant k v o) p) :
    ∃ x, x.1 = t ∧ refinedSquare k sq x = octantFace v o p := by
  obtain ⟨i, j, e⟩ :=
    exists_refinedSquare_eq hk ((Lattice.isSubsquare_octantFace_iff hk (sq t)).2 ⟨hp, h⟩)
  exact ⟨(t, i, j), rfl, e⟩

/-- The box goes on beyond the refined squares. -/
theorem margin_refined {lo hi : Vertex}
    (h : ∀ t, ∀ v ∈ squareVertices (sq t), ∀ o, IsBoxCube lo hi (octantCube v o))
    (x : ι × Fin k × Fin k) (v : Vertex) (hv : v ∈ squareVertices (refinedSquare k sq x))
    (o : Lattice.Octant) : IsBoxCube (scaled k lo) (scaled k hi) (octantCube v o) := by
  obtain ⟨o₀, hf, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) true
  rw [isBoxCube_scaled_iff x.2.1.pos, Lattice.coarseCube_octantCube x.2.1.pos]
  refine h x.1 _ (mem_squareVertices.2 ?_) _
  rw [(refinedSquare_eq_octantFace hf.symm).2]
  exact Lattice.vertex_octantFace _ _ _

/-- The refined squares are acute. -/
theorem acute_refined (hk : 0 < k) (h : ∀ v, IsAcuteAt (Set.range sq) v) (v : Vertex) :
    IsAcuteAt (Set.range (refinedSquare k sq)) v := by
  rw [range_refinedSquare hk]
  exact (h _).refine hk fun _ => Iff.rfl

/-- **A sector at a fine vertex sees one sign** when the faces over it of its coarse sector do. -/
theorem seesOneSign_refined_iff (hk : 0 < k) {o : Lattice.Octant} :
    SeesOneSign (refinedSquare k sq) (fun x => τ x.1) v o ↔
      ∃ b : Bool, ∀ o' p t, SameSector (Lattice.subsheets k (Set.range sq)) v o o' →
        OnCoarse k v p → sq t = octantFace (coarseCube k v) (coarseOctant k v o') p →
          (o'.side p == (sq t).negSide (τ t)) = b := by
  simp only [SeesOneSign, range_refinedSquare hk]
  refine exists_congr fun b => ⟨fun h o' p t hs hp ht => ?_, fun h o' p x hs hx => ?_⟩
  · obtain ⟨x, rfl, hx⟩ := exists_refinedSquare_octantFace hk hp ht
    exact h o' p x hs hx
  · obtain ⟨hp, ht⟩ := refinedSquare_eq_octantFace hx
    exact h o' p x.1 hs hp ht

/-- At a coarse vertex the sectors see what they saw. -/
theorem seesOneSign_refined_corner (hk : 0 < k) (hall : ∀ p, OnCoarse k v p)
    (hac : IsAcuteAt (Set.range sq) (coarseCube k v)) {o : Lattice.Octant} :
    SeesOneSign (refinedSquare k sq) (fun x => τ x.1) v o ↔
      SeesOneSign sq τ (coarseCube k v) o := by
  rw [seesOneSign_refined_iff hk]
  simp only [SeesOneSign, Lattice.coarseOctant_eq_self hall, hall, forall_const,
    Lattice.sameSector_subsheets_iff hk hac]

/-- Inside an edge an octant ahead lies over the same coarse octant. -/
theorem coarseOctant_eq_self_of_side (P : Plane) (a : Lattice.Octant) (hP : ¬OnCoarse k v P)
    (hon : ∀ q, OnCoarse k v (sidePlane P q)) (ha : a.side P = true) :
    coarseOctant k v a = a := by
  refine octant_ext_sidePlane ?_ true (Lattice.side_coarseOctant_of_on (hon _))
    (Lattice.side_coarseOctant_of_on (hon _))
  rw [Lattice.side_coarseOctant_of_not_on hP, ha]

/-- Beside an axis off the coarse planes a coarse plane is a side plane. -/
theorem exists_sidePlane {P p : Plane} (hP : ¬OnCoarse k v P) (hp : OnCoarse k v p) :
    ∃ q, sidePlane P q = p :=
  exists_sidePlane_eq fun e => hP (e ▸ hp)

/-- **Inside a coarse edge** a sector sees one sign exactly when its faces at the edge do. -/
theorem seesOneSign_refined_edge (hk : 0 < k) {P : Plane} (hP : ¬OnCoarse k v P)
    (hon : ∀ q, OnCoarse k v (sidePlane P q)) (hac : IsAcuteAt (Set.range sq) (coarseCube k v))
    {o : Lattice.Octant} :
    SeesOneSign (refinedSquare k sq) (fun x => τ x.1) v o ↔
      ∃ b : Bool, ∀ a q t, a.side P = true →
        SameSector (Set.range sq) (coarseCube k v) (coarseOctant k v o) a →
          sq t = octantFace (coarseCube k v) a (sidePlane P q) →
            (a.side (sidePlane P q) == (sq t).negSide (τ t)) = b := by
  rw [seesOneSign_refined_iff hk]
  refine exists_congr fun b => ⟨fun h a q t ha hs ht => ?_, fun h o' p t hs hp ht => ?_⟩
  · have e := coarseOctant_eq_self_of_side P a hP hon ha
    exact h a _ t ((Lattice.sameSector_subsheets_iff hk hac).2 (e.symm ▸ hs)) (hon q)
      (e.symm ▸ ht)
  · obtain ⟨q, rfl⟩ := exists_sidePlane hP hp
    have := h _ q t (Lattice.side_coarseOctant_of_not_on hP)
      ((Lattice.sameSector_subsheets_iff hk hac).1 hs) ht
    rwa [Lattice.side_coarseOctant_of_on hp] at this

/-- Off the refined curve a coarse edge is off the curve. -/
theorem curveChain_eq_zero_of_notMem_refined (hk : 0 < k) (hS : IsCurve S next) {P : Plane}
    (hon : ∀ q, OnCoarse k v (sidePlane P q))
    (hv : v ∉ refinedCurve k S next) :
    curveChain S next (coarseCube k v) (P.normal.translate (coarseCube k v)) = 0 := by
  by_contra hne
  rw [← curveChain_refined_of_piece hS (isPiece_of_onCoarse hk hon)] at hne
  refine hne ?_
  have h₂ : ¬(P.normal.translate v ∈ refinedCurve k S next ∧
      refinedNext k hS (P.normal.translate v) = v) := fun ⟨h, e⟩ =>
    hv (e ▸ ((isCurve_refined hS).mem _).1 h)
  simp [curveChain, hv, h₂]

/-- **A vertex off the refined curve has a sole free square.** -/
theorem free_refined (hsq : Function.Injective sq) (hac : ∀ v, IsAcuteAt (Set.range sq) v)
    (hS : IsCurve S next)
    (hedges : ∀ u v t, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
      ∃ r r', lev r = lev r' ∧ edgeSign sq τ r u v ≠ 0 ∧
        edgeSign sq τ r' u v = -edgeSign sq τ r u v ∧
        ∀ e, edgeSign sq τ e u v ≠ 0 → e ≠ r → e ≠ r' →
          max (lev r) 1 < lev e ∧ ∀ e', edgeSign sq τ e' u v ≠ 0 → e' = r ∨ e' = r' ∨ e' = e)
    (hfree : ∀ t v, v ∈ squareVertices (sq t) → v ∉ S → ∃ r, IsSoleFreeAt sq τ r v)
    (x : ι × Fin k × Fin k) (v : Vertex) (hv : v ∈ squareVertices (refinedSquare k sq x))
    (hvS : v ∉ refinedCurve k S next) :
    ∃ r, IsSoleFreeAt (refinedSquare k sq) (fun x => τ x.1) r v := by
  have hk : 0 < k := x.2.1.pos
  obtain ⟨o₀, hf, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) true
  obtain ⟨hp₀, ht₀⟩ := refinedSquare_eq_octantFace hf.symm
  set t₀ := x.1
  set p₀ := (refinedSquare k sq x).plane
  have hac' := hac (coarseCube k v)
  -- a square, two sectors at it of one sign, no other
  suffices ∃ t a p, OnCoarse k v p ∧ coarseOctant k v a = a ∧
      sq t = octantFace (coarseCube k v) a p ∧
      SeesOneSign (refinedSquare k sq) (fun x => τ x.1) v a ∧
      SeesOneSign (refinedSquare k sq) (fun x => τ x.1) v (a.flip p) ∧
      ∀ o, SeesOneSign (refinedSquare k sq) (fun x => τ x.1) v o →
        SameSector (Set.range sq) (coarseCube k v) (coarseOctant k v o) a ∨
          SameSector (Set.range sq) (coarseCube k v) (coarseOctant k v o) (a.flip p) by
    obtain ⟨t, a, p, hp, ha, ht, h₁, h₂, h₃⟩ := this
    obtain ⟨y, -, hy⟩ := exists_refinedSquare_octantFace hk hp (sq := sq) (o := a) (ha.symm ▸ ht)
    refine ⟨y, a, p, hy, h₁, h₂, fun o ho => ?_⟩
    rw [range_refinedSquare hk, Lattice.sameSector_subsheets_iff hk hac',
      Lattice.sameSector_subsheets_iff hk hac', Lattice.coarseOctant_flip_of_on hp, ha]
    exact h₃ o ho
  by_cases hall : ∀ p, OnCoarse k v p
  · -- a coarse vertex
    have hid := Lattice.coarseOctant_eq_self hall
    have hmem : coarseCube k v ∈ squareVertices (sq t₀) :=
      mem_squareVertices.2 (ht₀ ▸ Lattice.vertex_octantFace _ _ _)
    have hnot : coarseCube k v ∉ S := fun h => hvS (by
      have := edgePoint_mem hS h hk (Nat.zero_le k)
      rwa [edgePoint_zero, show scaled k (coarseCube k v) = v from
        Vertex.ext (Int.mul_ediv_cancel' (hall .yz)) (Int.mul_ediv_cancel' (hall .xz))
          (Int.mul_ediv_cancel' (hall .xy))] at this)
    obtain ⟨r, a, p, hr, h₁, h₂, h₃⟩ := hfree t₀ _ hmem hnot
    exact ⟨r, a, p, hall p, hid a, hr, (seesOneSign_refined_corner hk hall hac').2 h₁,
      (seesOneSign_refined_corner hk hall hac').2 h₂, fun o ho => by
        rw [hid]; exact h₃ o ((seesOneSign_refined_corner hk hall hac').1 ho)⟩
  · push Not at hall
    obtain ⟨P, hP⟩ := hall
    obtain ⟨q₀, hq₀⟩ := exists_sidePlane hP hp₀
    have hside₀ : (coarseOctant k v o₀).side P = true := Lattice.side_coarseOctant_of_not_on hP
    by_cases hon : OnCoarse k v (sidePlane P !q₀)
    · -- inside a coarse edge
      have hon' : ∀ q, OnCoarse k v (sidePlane P q) := fun q => by
        rcases Bool.eq_or_eq_not q q₀ with rfl | rfl
        exacts [hq₀ ▸ hp₀, hon]
      have hzero := curveChain_eq_zero_of_notMem_refined hk hS hon' hvS
      have hne : edgeSign sq τ t₀ (coarseCube k v) (P.normal.translate (coarseCube k v)) ≠ 0 := by
        rw [edgeSign_eq_of_octantFace hside₀ (q := q₀) (hq₀ ▸ ht₀)]
        split_ifs <;> simp
      obtain ⟨r, r', -, hr, hr', hall⟩ := hedges _ _ t₀ hzero hne
      obtain ⟨t, ht, halone⟩ := exists_alone hr hr' hne fun e h₁ h₂ h₃ => (hall e h₁ h₂ h₃).2
      obtain ⟨a, q, ha, hta⟩ := exists_octant_of_edgeSign ht
      have hflip : (a.flip (sidePlane P q)).side P = true := by
        rw [Lattice.Octant.side_flip_of_ne a (sidePlane_ne P q).1.symm, ha]
      refine ⟨t, a, _, hon' q, coarseOctant_eq_self_of_side P a hP hon' ha, hta, ?_, ?_, fun o ho => ?_⟩
      · refine (seesOneSign_refined_edge hk hP hon' hac').2
          ⟨a.side (sidePlane P q) == (sq t).negSide (τ t), fun a' q' t' ha' hs ht' => ?_⟩
        rw [coarseOctant_eq_self_of_side P a hP hon' ha] at hs
        exact status_eq_of_alone hsq hac' halone ha ha' hta ht' hs
      · refine (seesOneSign_refined_edge hk hP hon' hac').2
          ⟨(a.flip (sidePlane P q)).side (sidePlane P q) == (sq t).negSide (τ t),
            fun a' q' t' ha' hs ht' => ?_⟩
        rw [coarseOctant_eq_self_of_side P _ hP hon' hflip] at hs
        exact status_eq_of_alone hsq hac' halone hflip ha'
          (by rw [Lattice.octantFace_flip]; exact hta) ht' hs
      · obtain ⟨b, hb⟩ := (seesOneSign_refined_edge hk hP hon' hac').1 ho
        exact sameSector_of_one_status ht halone ha (Lattice.side_coarseOctant_of_not_on hP) hta hb
    · -- inside a coarse square
      have honly : ∀ p, OnCoarse k v p → p = p₀ := fun p hp => by
        obtain ⟨q, rfl⟩ := exists_sidePlane hP hp
        rcases Bool.eq_or_eq_not q q₀ with rfl | rfl
        exacts [hq₀, absurd hp hon]
      set a := coarseOctant k v o₀ with ha
      have hoff : ∀ (o : Lattice.Octant) p, ¬OnCoarse k v p →
          (coarseOctant k v o).side p = true := fun o p => Lattice.side_coarseOctant_of_not_on
      have heq : ∀ o b : Lattice.Octant, (∀ p, ¬OnCoarse k v p → b.side p = true) →
          o.side p₀ = b.side p₀ → coarseOctant k v o = b := fun o b hb e =>
        Lattice.Octant.ext_side fun p => by
          by_cases hp : OnCoarse k v p
          · rw [honly p hp, Lattice.side_coarseOctant_of_on hp₀, e]
          · rw [hoff o p hp, hb p hp]
      have hflip : ∀ p, ¬OnCoarse k v p → (a.flip p₀).side p = true := fun p hp => by
        rw [Lattice.Octant.side_flip_of_ne a (fun e => hp (by rw [e]; exact hp₀))]
        exact hoff o₀ p hp
      have hid : ∀ b : Lattice.Octant, (∀ p, ¬OnCoarse k v p → b.side p = true) →
          coarseOctant k v b = b := fun b hb => heq b b hb rfl
      -- on either side only the square is seen
      have key : ∀ b : Lattice.Octant, (∀ p, ¬OnCoarse k v p → b.side p = true) →
          sq t₀ = octantFace (coarseCube k v) b p₀ →
          SeesOneSign (refinedSquare k sq) (fun x => τ x.1) v b := fun b hb hbt => by
        refine (seesOneSign_refined_iff hk).2
          ⟨b.side p₀ == (sq t₀).negSide (τ t₀), fun o' p t hs hp ht => ?_⟩
        obtain rfl : p = p₀ := honly p hp
        have hs' := (Lattice.sameSector_subsheets_iff hk hac').1 hs
        rw [hid b hb] at hs'
        have hside := hac' _ _ _ hs' ⟨t₀, hbt⟩ ⟨t, ht⟩
        rw [Lattice.side_coarseOctant_of_on hp₀] at hside
        have e := heq o' b hb hside.symm
        rw [e, ← hbt] at ht
        rw [hsq ht, hside]
      refine ⟨t₀, a, p₀, hp₀, hid a (hoff o₀), ht₀, key a (hoff o₀) ht₀,
        key _ hflip (by rw [Lattice.octantFace_flip]; exact ht₀), fun o _ => ?_⟩
      rcases Lattice.Octant.side_eq_or a o p₀ with h | h
      · exact .inl (heq o a (hoff o₀) h ▸ .refl)
      · refine .inr (heq o _ hflip ?_ ▸ .refl)
        rw [Lattice.Octant.side_flip_self] at h ⊢
        rw [← h, Bool.not_not]

/-- **Round a vertex of the refined curve every sector sees both signs.** -/
theorem onCurve_refined (hac : ∀ v, IsAcuteAt (Set.range sq) v) (hS : IsCurve S next)
    (hknot : ∀ u v, curveChain S next u v ≠ 0 → ∃ t₀ t₁, lev t₀ = 0 ∧ lev t₁ = 1 ∧
      edgeSign sq τ t₀ u v = curveChain S next u v ∧
      edgeSign sq τ t₁ u v = curveChain S next u v ∧
        ∀ t, edgeSign sq τ t u v ≠ 0 → t = t₀ ∨ t = t₁)
    (honCurve : ∀ v ∈ S, ∀ o p, IsExposed (Set.range sq) v o p → ¬SeesOneSign sq τ v o)
    (v : Vertex) (hv : v ∈ refinedCurve k S next) (o : Lattice.Octant) (p : Plane)
    (hexp : IsExposed (Set.range (refinedSquare k sq)) v o p) :
    ¬SeesOneSign (refinedSquare k sq) (fun x => τ x.1) v o := by
  obtain ⟨x, hx⟩ := hexp
  have hk : 0 < k := x.2.1.pos
  obtain ⟨hp, ht⟩ := refinedSquare_eq_octantFace hx
  obtain ⟨c, hc, m, hm, rfl⟩ := mem_refinedCurve.1 hv
  set v := edgePoint k c (next c) m with hvdef
  have hac' := hac (coarseCube k v)
  by_cases hall : ∀ p, OnCoarse k v p
  · -- a coarse vertex, so the beginning of the edge
    rw [seesOneSign_refined_corner hk hall hac']
    have hscaled : scaled k (coarseCube k v) = v :=
      Vertex.ext (Int.mul_ediv_cancel' (hall .yz)) (Int.mul_ediv_cancel' (hall .xz))
        (Int.mul_ediv_cancel' (hall .xy))
    have hc' : coarseCube k v = c := by
      rcases Nat.eq_zero_or_pos m with rfl | hm₀
      · have hk' : (k : ℤ) ≠ 0 := by omega
        simp [hvdef, scaled, coarseCube, Int.mul_ediv_cancel_left _ hk']
      · obtain ⟨w, hw⟩ : ∃ w, Adjacent (coarseCube k v) w :=
          ⟨⟨(coarseCube k v).x + 1, (coarseCube k v).y, (coarseCube k v).z⟩, by simp [Adjacent]⟩
        rcases eq_or_eq_of_edgePoint_eq (hS.adjacent c hc) hw hm₀ hm (Nat.zero_le k)
          (by rw [edgePoint_zero, hscaled]) with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> omega
    rw [Lattice.coarseOctant_eq_self hall] at ht
    exact hc'.symm ▸ honCurve c hc o p (hc' ▸ ⟨x.1, ht⟩)
  · -- inside an edge
    obtain ⟨P, hP⟩ := not_forall.1 hall
    have hpiece : IsPiece k c (next c) v (refinedNext k hS v) :=
      ⟨hS.adjacent c hc, m, hm, rfl, refinedNext_edgePoint hS hc hm⟩
    have hon : ∀ q, OnCoarse k v (sidePlane P q) := by
      obtain ⟨P', he | he⟩ := exists_axis_of_adjacent hpiece.adjacent
      · rw [he] at hpiece
        obtain rfl : P = P' := by
          by_contra hne
          obtain ⟨q, rfl⟩ := exists_sidePlane_eq hne
          exact hP (hpiece.ascending.1 q)
        exact hpiece.ascending.1
      · set w := refinedNext k hS v with hw
        have hv' : v = P'.normal.translate w := he
        rw [hv'] at hpiece
        have hw' := hpiece.swap.ascending.1
        have hsame : ∀ q, OnCoarse k v (sidePlane P' q) := fun q => by
          have := hw' q
          rw [hv']
          cases P' <;> cases q <;>
            simpa [OnCoarse, Lattice.coordinate, sidePlane, Plane.normal, Vertex.translate] using this
        obtain rfl : P = P' := by
          by_contra hne
          obtain ⟨q, rfl⟩ := exists_sidePlane_eq hne
          exact hP (hsame q)
        exact hsame
    have hne : curveChain S next (coarseCube k v) (P.normal.translate (coarseCube k v)) ≠ 0 := by
      obtain ⟨hadj, m', hm', e, -⟩ := isPiece_of_onCoarse hk hon (P := P)
      have hm₀ : 0 < m := by
        refine Nat.pos_of_ne_zero fun h0 => hP ?_
        rw [show v = scaled k c by rw [hvdef, h0, edgePoint_zero]]
        cases P <;> exact dvd_mul_right _ _
      have hcc : curveChain S next c (next c) ≠ 0 := by
        simp [curveChain, hc, hS.not_back c hc]
      rcases eq_or_eq_of_edgePoint_eq (hS.adjacent c hc) hadj hm₀ hm hm'.le e with
        ⟨e₁, e₂, -⟩ | ⟨e₁, e₂, -⟩
      · rw [← e₁, ← e₂] at *
        exact hcc
      · rw [← e₁, ← e₂, curveChain_swap, neg_ne_zero]
        exact hcc
    obtain ⟨t₀, t₁, -, -, e₀, e₁, hall⟩ := hknot _ _ hne
    rw [seesOneSign_refined_edge hk hP hon hac']
    rintro ⟨b, hb⟩
    obtain ⟨a, q, r, a', q', r', -, -, -, -, -, -, hr, hr'⟩ :=
      exists_opposite_of_one_status (by rw [e₀]; exact hne)
        (Lattice.side_coarseOctant_of_not_on hP) hb
    rcases hall r hr with rfl | rfl <;> rcases hall r' (by omega) with rfl | rfl <;> omega

variable [Fintype ι]

open Classical in
/-- **The refined curve bounds the refined first level.** -/
theorem boundary_refined (hsq : Function.Injective sq) (hS : IsCurve S next)
    (hboundary : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), edgeSign sq τ t u v =
      curveChain S next u v) (u v : Vertex) :
    ∑ x ∈ Finset.univ.filter (fun x : ι × Fin k × Fin k => lev x.1 = 0),
        edgeSign (refinedSquare k sq) (fun x => τ x.1) x u v =
      curveChain (refinedCurve k S next) (refinedNext k hS) u v := by
  by_cases hp : ∃ a b, IsPiece k a b u v
  · obtain ⟨a, b, hp⟩ := hp
    obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := τ) hp
    rw [curveChain_refined_of_piece hS hp, ← hboundary a b,
      ← Finset.sum_congr rfl fun t _ => hg₂ t]
    refine Eq.trans ?_ (Finset.sum_image (f := fun x => edgeSign (refinedSquare k sq) (fun x => τ x.1) x u v)
      (g := g) fun s _ t _ e => by rw [← hg₁ s, e, hg₁ t])
    refine (Finset.sum_subset (fun x hx => ?_) fun x hx hn => ?_).symm
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      simpa [hg₁] using ht
    · by_contra hne
      exact hn (Finset.mem_image.2 ⟨x.1, by simpa using hx, (hg₃ x hne).symm⟩)
  · push Not at hp
    rw [curveChain_refined_of_not_piece hS hp]
    by_contra hne
    obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨x', h₁, h₂, h₃, h₄⟩ := exists_opposite_of_not_piece hsq hp hx'
    refine hne ?_
    rw [← Finset.sum_subset (s₁ := {x, x'}) ?_ fun y _ hy => ?_]
    · rw [Finset.sum_pair h₁.symm, h₃, add_neg_cancel]
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hx hy ⊢
      rcases hy with rfl | rfl
      exacts [hx, h₂ ▸ hx]
    · by_contra hy'
      rcases h₄ y hy' with rfl | rfl <;> simp at hy

omit [Fintype ι] in
/-- An edge of the refined curve has one square of each of the two first levels. -/
theorem knot_refined (hS : IsCurve S next)
    (hknot : ∀ u v, curveChain S next u v ≠ 0 → ∃ t₀ t₁, lev t₀ = 0 ∧ lev t₁ = 1 ∧
      edgeSign sq τ t₀ u v = curveChain S next u v ∧
      edgeSign sq τ t₁ u v = curveChain S next u v ∧
        ∀ t, edgeSign sq τ t u v ≠ 0 → t = t₀ ∨ t = t₁)
    (u v : Vertex) (h : curveChain (refinedCurve k S next) (refinedNext k hS) u v ≠ 0) :
    ∃ x₀ x₁ : ι × Fin k × Fin k, lev x₀.1 = 0 ∧ lev x₁.1 = 1 ∧
      edgeSign (refinedSquare k sq) (fun x => τ x.1) x₀ u v =
        curveChain (refinedCurve k S next) (refinedNext k hS) u v ∧
      edgeSign (refinedSquare k sq) (fun x => τ x.1) x₁ u v =
        curveChain (refinedCurve k S next) (refinedNext k hS) u v ∧
      ∀ x, edgeSign (refinedSquare k sq) (fun x => τ x.1) x u v ≠ 0 → x = x₀ ∨ x = x₁ := by
  by_cases hp : ∃ a b, IsPiece k a b u v
  swap
  · push Not at hp
    exact absurd (curveChain_refined_of_not_piece hS hp) h
  obtain ⟨a, b, hp⟩ := hp
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := τ) hp
  rw [curveChain_refined_of_piece hS hp] at h ⊢
  obtain ⟨t₀, t₁, l₀, l₁, e₀, e₁, hall⟩ := hknot a b h
  refine ⟨g t₀, g t₁, by rw [hg₁, l₀], by rw [hg₁, l₁], by rw [hg₂, e₀], by rw [hg₂, e₁],
    fun x hx => ?_⟩
  have e := hg₃ x hx
  rw [e, hg₂] at hx
  rcases hall _ hx with e' | e' <;> rw [e, e']
  exacts [.inl rfl, .inr rfl]

omit [Fintype ι] in
/-- An edge off the refined curve has two squares of one level and at most one higher. -/
theorem edges_refined (hsq : Function.Injective sq) (hS : IsCurve S next)
    (hedges : ∀ u v t, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
      ∃ r r', lev r = lev r' ∧ edgeSign sq τ r u v ≠ 0 ∧
        edgeSign sq τ r' u v = -edgeSign sq τ r u v ∧
        ∀ e, edgeSign sq τ e u v ≠ 0 → e ≠ r → e ≠ r' →
          max (lev r) 1 < lev e ∧ ∀ e', edgeSign sq τ e' u v ≠ 0 → e' = r ∨ e' = r' ∨ e' = e)
    (u v : Vertex) (x : ι × Fin k × Fin k)
    (hc : curveChain (refinedCurve k S next) (refinedNext k hS) u v = 0)
    (hx : edgeSign (refinedSquare k sq) (fun x => τ x.1) x u v ≠ 0) :
    ∃ r r' : ι × Fin k × Fin k, lev r.1 = lev r'.1 ∧
      edgeSign (refinedSquare k sq) (fun x => τ x.1) r u v ≠ 0 ∧
      edgeSign (refinedSquare k sq) (fun x => τ x.1) r' u v =
        -edgeSign (refinedSquare k sq) (fun x => τ x.1) r u v ∧
      ∀ e, edgeSign (refinedSquare k sq) (fun x => τ x.1) e u v ≠ 0 → e ≠ r → e ≠ r' →
        max (lev r.1) 1 < lev e.1 ∧ ∀ e', edgeSign (refinedSquare k sq) (fun x => τ x.1) e' u v ≠ 0 →
          e' = r ∨ e' = r' ∨ e' = e := by
  by_cases hp : ∃ a b, IsPiece k a b u v
  · obtain ⟨a, b, hp⟩ := hp
    obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := τ) hp
    rw [curveChain_refined_of_piece hS hp] at hc
    have hx' := hx
    rw [hg₃ x hx, hg₂] at hx'
    obtain ⟨r, r', hl, hr, hr', hall⟩ := hedges a b x.1 hc hx'
    refine ⟨g r, g r', by rw [hg₁, hg₁, hl], by rwa [hg₂], by rw [hg₂, hg₂, hr'],
      fun e he her her' => ?_⟩
    have ee := hg₃ e he
    rw [ee, hg₂] at he
    obtain ⟨hlt, hall'⟩ := hall e.1 he (fun h => her (by rw [ee, h])) fun h => her' (by rw [ee, h])
    refine ⟨by rwa [hg₁], fun e' he' => ?_⟩
    have ee' := hg₃ e' he'
    rw [ee', hg₂] at he'
    rcases hall' _ he' with h | h | h <;> rw [ee', h]
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ee.symm)]
  · push Not at hp
    obtain ⟨x', -, h₂, h₃, h₄⟩ := exists_opposite_of_not_piece hsq hp hx
    exact ⟨x, x', by rw [h₂], hx, h₃, fun e he he₁ he₂ =>
      absurd (h₄ e he) (not_or.2 ⟨he₁, he₂⟩)⟩

omit [Fintype ι] in
/-- Neighbours in one coarse square. -/
theorem exists_inner_edge (sq : ι → Square) (t : ι) {i i' j j' : Fin k}
    (h : ((i' : ℕ) = i + 1 ∧ j' = j) ∨ (i' = i ∧ (j' : ℕ) = j + 1)) :
    ∃ u v, (∀ a b, ¬IsPiece k a b u v) ∧ (refinedSquare k sq (t, i, j)).boundary u v ≠ 0 ∧
      (refinedSquare k sq (t, i', j')).boundary u v ≠ 0 := by
  have hbd : ∀ s : Square, s.boundary s.middle₁ s.top ≠ 0 ∧ s.boundary s.base s.middle₂ ≠ 0 ∧
      s.boundary s.middle₂ s.top ≠ 0 ∧ s.boundary s.base s.middle₁ ≠ 0 := by
    rintro ⟨⟨a, b, c⟩, p⟩
    cases p <;>
      simp [Square.boundary, edgeChain, Square.middle₁, Square.middle₂, Square.top]
  have hmod : ∀ a : ℤ, ∀ n : ℕ, 0 < n → n < k → ¬(k : ℤ) ∣ (k * a + n) := fun a n h₁ h₂ hd => by
    have := Int.le_of_dvd (by omega) ((dvd_add_right (dvd_mul_right (k : ℤ) a)).1 hd)
    omega
  have hconst : ∀ {a b u v : Vertex}, IsPiece k a b u v →
      ∀ q, Lattice.coordinate u q = Lattice.coordinate v q → OnCoarse k u q := by
    intro a b u v h q e
    obtain ⟨h₁, h₂, h₃⟩ := h.sub_eq
    obtain ⟨-, m, -, rfl, rfl⟩ := h
    cases q <;> simp only [OnCoarse, Lattice.coordinate, edgePoint] at e h₁ h₂ h₃ ⊢ <;>
      push_cast at e <;> first
        | (rw [show b.z - a.z = 0 by linarith, mul_zero, add_zero]; exact dvd_mul_right _ _)
        | (rw [show b.y - a.y = 0 by linarith, mul_zero, add_zero]; exact dvd_mul_right _ _)
        | (rw [show b.x - a.x = 0 by linarith, mul_zero, add_zero]; exact dvd_mul_right _ _)
  simp only [refinedSquare]
  generalize sq t = s
  obtain ⟨⟨a, b, c⟩, pl⟩ := s
  set s₀ : Square := (⟨scaled k ⟨a, b, c⟩, pl⟩ : Square)
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := hbd (s₀.shift i j)
  obtain ⟨hb₁', hb₂', hb₃', hb₄'⟩ := hbd (s₀.shift i' j')
  obtain ⟨v₀, v₁, v₂, v₃⟩ := s₀.shift_vertices i j
  obtain ⟨w₀, w₁, w₂, w₃⟩ := s₀.shift_vertices i' j'
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · refine ⟨s₀.corner (i + 1) j, s₀.corner (i + 1) (j + 1), fun a' b' hp => ?_, ?_, ?_⟩
    · have hlt : (i : ℕ) + 1 < k := hi ▸ i'.2
      cases pl
      · exact hmod a _ (Nat.succ_pos _) hlt (hconst hp .yz rfl)
      · exact hmod a _ (Nat.succ_pos _) hlt (hconst hp .yz rfl)
      · exact hmod b _ (Nat.succ_pos _) hlt (hconst hp .xz rfl)
    · rwa [← v₁, ← v₃]
    · rw [hj, hi] at w₀ w₂
      rw [← w₀, ← w₂]
      rw [hj, hi] at hb₂'
      rwa [hj, hi]
  · refine ⟨s₀.corner i (j + 1), s₀.corner (i + 1) (j + 1), fun a' b' hp => ?_, ?_, ?_⟩
    · have hlt : (j : ℕ) + 1 < k := hj ▸ j'.2
      cases pl
      · exact hmod b _ (Nat.succ_pos _) hlt (hconst hp .xz rfl)
      · exact hmod c _ (Nat.succ_pos _) hlt (hconst hp .xy rfl)
      · exact hmod c _ (Nat.succ_pos _) hlt (hconst hp .xy rfl)
    · rwa [← v₂, ← v₃]
    · rw [hj, hi] at w₀ w₁
      rw [← w₀, ← w₁]
      rw [hj, hi] at hb₄'
      rwa [hj, hi]

omit [Fintype ι] in
/-- Tongues pass between all squares subdividing one square. -/
theorem reflTransGen_passes_same (hsq : Function.Injective sq) (hS : IsCurve S next)
    {x y : ι × Fin k × Fin k} (h : x.1 = y.1) :
    ReflTransGen (TonguePasses (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
      fun x => τ x.1) x y := by
  have step : ∀ {t : ι} {i i' j j' : Fin k},
      ((i' : ℕ) = i + 1 ∧ j' = j) ∨ (i' = i ∧ (j' : ℕ) = j + 1) →
      TonguePasses (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
          (fun x => τ x.1) (t, i, j) (t, i', j') ∧
        TonguePasses (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
          (fun x => τ x.1) (t, i', j') (t, i, j) := by
    intro t i i' j j' hn
    obtain ⟨u, v, hp, h₁, h₂⟩ := exists_inner_edge sq t hn
    have h₁' : edgeSign (refinedSquare k sq) (fun x => τ x.1) (t, i, j) u v ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) h₁
    obtain ⟨x', -, -, hopp, hall⟩ := exists_opposite_of_not_piece hsq hp h₁'
    have hne : ((t, i', j') : ι × Fin k × Fin k) ≠ (t, i, j) := fun e => by
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      omega
    obtain rfl := (hall (t, i', j') (mul_ne_zero (Units.ne_zero _) h₂)).resolve_left hne
    have hc := curveChain_refined_of_not_piece hS hp
    refine ⟨⟨u, v, hc, h₁', hopp, fun r hr => ?_⟩,
      ⟨u, v, hc, mul_ne_zero (Units.ne_zero _) h₂, by rw [hopp, neg_neg], fun r hr => ?_⟩⟩ <;>
      rcases hall r (by rw [hr]; first | exact h₁' | exact mul_ne_zero (Units.ne_zero _) h₂) with
        rfl | rfl <;> first | rfl | omega
  obtain ⟨t, i, j⟩ := x
  obtain ⟨t', i', j'⟩ := y
  obtain rfl : t = t' := h
  set R := TonguePasses (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
    fun x => τ x.1
  have hk : 0 < k := i.pos
  have horigin : ∀ (n : ℕ) (i j : Fin k), (i : ℕ) + j = n →
      ReflTransGen R (t, i, j) (t, ⟨0, hk⟩, ⟨0, hk⟩) ∧
        ReflTransGen R (t, ⟨0, hk⟩, ⟨0, hk⟩) (t, i, j) := by
    intro n
    induction n with
    | zero =>
      intro i j e
      obtain ⟨rfl, rfl⟩ : i = ⟨0, hk⟩ ∧ j = ⟨0, hk⟩ :=
        ⟨Fin.ext (show (i : ℕ) = 0 by omega), Fin.ext (show (j : ℕ) = 0 by omega)⟩
      exact ⟨.refl, .refl⟩
    | succ n ih =>
      intro i j e
      by_cases hi : (i : ℕ) = 0
      · obtain ⟨h₁, h₂⟩ := ih i ⟨j - 1, by omega⟩ (by simp only; omega)
        obtain ⟨s₁, s₂⟩ := step (t := t) (i := i) (i' := i) (j := ⟨j - 1, by omega⟩) (j' := j)
          (.inr ⟨rfl, by simp only; omega⟩)
        exact ⟨.head s₂ h₁, h₂.tail s₁⟩
      · obtain ⟨h₁, h₂⟩ := ih ⟨i - 1, by omega⟩ j (by simp only; omega)
        obtain ⟨s₁, s₂⟩ := step (t := t) (i := ⟨i - 1, by omega⟩) (i' := i) (j := j) (j' := j)
          (.inl ⟨by simp only; omega, rfl⟩)
        exact ⟨.head s₂ h₁, h₂.tail s₁⟩
  exact (horigin _ i j rfl).1.trans (horigin _ i' j' rfl).2

omit [Fintype ι] in
/-- Where a tongue passes between two squares it passes between their refinements. -/
theorem reflTransGen_passes_of_passes (hsq : Function.Injective sq) (hS : IsCurve S next)
    {t t' : ι} (h : TonguePasses S next sq τ t t') {x y : ι × Fin k × Fin k} (hx : x.1 = t)
    (hy : y.1 = t') :
    ReflTransGen (TonguePasses (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
      fun x => τ x.1) x y := by
  obtain ⟨a, b, hc, ht, ht', halone⟩ := h
  have hp : IsPiece k a b (scaled k a) (edgePoint k a b 1) :=
    ⟨adjacent_of_boundary_ne_zero (right_ne_zero_of_mul ht), 0, x.2.1.pos,
      (edgePoint_zero k a b).symm, rfl⟩
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_pieceSection (sq := sq) (τ := τ) hp
  refine ((reflTransGen_passes_same hsq hS (hx.trans (hg₁ t).symm)).tail
    ⟨_, _, (curveChain_refined_of_piece hS hp).trans hc, by rwa [hg₂], by rw [hg₂, hg₂, ht'],
      fun r hr => ?_⟩).trans (reflTransGen_passes_same hsq hS ((hg₁ t').trans hy.symm))
  have hne : edgeSign (refinedSquare k sq) (fun x => τ x.1) r (scaled k a) (edgePoint k a b 1) ≠ 0 :=
    by rw [hr, hg₂]; exact ht
  have e := hg₃ r hne
  rw [e, hg₂, hg₂] at hr
  rw [e, halone _ hr]

omit [Fintype ι] in
/-- Every refined square is within reach of the refined curve. -/
theorem reach_refined (hsq : Function.Injective sq) (hS : IsCurve S next)
    (hreach : ∀ t, ∃ r u v, curveChain S next u v ≠ 0 ∧ edgeSign sq τ r u v ≠ 0 ∧
      ReflTransGen (TonguePasses S next sq τ) r t) (x : ι × Fin k × Fin k) :
    ∃ r u v, curveChain (refinedCurve k S next) (refinedNext k hS) u v ≠ 0 ∧
      edgeSign (refinedSquare k sq) (fun x => τ x.1) r u v ≠ 0 ∧
      ReflTransGen (TonguePasses (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
        fun x => τ x.1) r x := by
  obtain ⟨r, a, b, hc, hr, hchain⟩ := hreach x.1
  have hp : IsPiece k a b (scaled k a) (edgePoint k a b 1) :=
    ⟨adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hr), 0, x.2.1.pos,
      (edgePoint_zero k a b).symm, rfl⟩
  obtain ⟨g, hg₁, hg₂, -⟩ := exists_pieceSection (sq := sq) (τ := τ) hp
  refine ⟨g r, _, _, by rwa [curveChain_refined_of_piece hS hp], by rwa [hg₂], ?_⟩
  have key : ∀ t, ReflTransGen (TonguePasses S next sq τ) r t → ∀ y : ι × Fin k × Fin k, y.1 = t →
      ReflTransGen (TonguePasses (refinedCurve k S next) (refinedNext k hS) (refinedSquare k sq)
        fun x => τ x.1) (g r) y := by
    intro t ht
    induction ht with
    | refl => exact fun y hy => reflTransGen_passes_same hsq hS ((hg₁ r).trans hy.symm)
    | @tail a' b' _ hab ih =>
      exact fun y hy => (ih (g a') (hg₁ a')).trans
        (reflTransGen_passes_of_passes hsq hS hab (hg₁ a') hy)
  exact key _ hchain x rfl

end FloerLinks.Detection
