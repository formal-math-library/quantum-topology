/-
Lemmas only: bumps on spots inside refined squares of a sampled chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.Bumps
import Canon.Lemmas.FloerLinks.Detection.Forest.RefinedPatch
import Canon.Lemmas.FloerLinks.Detection.Forest.Share
import Canon.Lemmas.FloerLinks.Detection.Refinement.Count
import Canon.Lemmas.FloerLinks.Detection.Refinement.Sampled
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinsetChain

/-!
# Spots inside refined squares

A spot two steps inside a square refined `k` times is flat in the refined chain, and two spots in
different squares, or apart in one, have no corner of their blocks in common, since such a corner
tells its square and its place (`FloerLinks.Detection.spotPoint_injective`).  So all spots
chosen in the squares of a sampled chain can be bumped at once
(`FloerLinks.Detection.IsSampledChain.exists_middleBumps`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace octantCube OnCoarse coordinate)

/-- The spot with lowest corner `b` in a subdivided square, bumped upwards. -/
def refinedSpot (k : ℕ) (s : Square) (b : ℕ × ℕ) : Square × Bool :=
  (⟨subdivisionPoint k s b, s.plane⟩, true)

/-- A point of a subdivided square or, raised, the one above it. -/
def spotPoint (k : ℕ) (s : Square) (p : ℕ × ℕ) (off : Bool) : Vertex :=
  if off then axisStep (subdivisionPoint k s p) s.plane true else subdivisionPoint k s p

variable {k : ℕ} {s s' : Square} {b p p' : ℕ × ℕ}

/-- The block of a spot consists of points and raised points of the square. -/
theorem bumpPoint_refinedSpot (k : ℕ) (s : Square) (b : ℕ × ℕ) (i j : ℕ) (off : Bool) :
    bumpPoint (refinedSpot k s b).1 (refinedSpot k s b).2 i j off =
      spotPoint k s (b.1 + i, b.2 + j) off := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  cases P <;> cases off <;>
    simp [bumpPoint, spotPoint, refinedSpot, subdivisionPoint, axisStep, Square.corner,
      Plane.normal, dirSign, add_assoc]

/-- The rest of a coordinate over its multiple of `k`. -/
theorem emod_ediv_scaled {z i : ℤ} (h₁ : 0 ≤ i) (h₂ : i < k) :
    ((k : ℤ) * z + i) % k = i ∧ ((k : ℤ) * z + i) / k = z := by
  rw [add_comm, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega),
    Int.emod_eq_of_lt h₁ h₂, Int.ediv_eq_zero_of_lt h₁ h₂, zero_add]
  exact ⟨rfl, rfl⟩

/-- The coordinates of a point two steps inside: the rests give its place and the quotients its
square. -/
theorem coordinate_spotPoint (h₁ : 2 ≤ p.1) (h₂ : p.1 + 2 ≤ k) (h₃ : 2 ≤ p.2) (h₄ : p.2 + 2 ≤ k)
    (off : Bool) (q : Plane) :
    coordinate (spotPoint k s p off) q % k =
        (if q = s.plane then (off.toNat : ℤ) else match s.plane, q with
          | .xy, .yz => (p.1 : ℤ)
          | .xz, .yz => (p.1 : ℤ)
          | .yz, .xz => (p.1 : ℤ)
          | _, _ => (p.2 : ℤ)) ∧
      coordinate (spotPoint k s p off) q / k = coordinate s.base q := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  have e₁ := fun z => emod_ediv_scaled (k := k) (z := z) (i := (p.1 : ℤ)) (by omega) (by omega)
  have e₂ := fun z => emod_ediv_scaled (k := k) (z := z) (i := (p.2 : ℤ)) (by omega) (by omega)
  have e₀ := fun z => emod_ediv_scaled (k := k) (z := z) (i := (1 : ℤ)) (by omega) (by omega)
  have hk : (k : ℤ) ≠ 0 := by omega
  cases P <;> cases q <;> cases off <;>
    simp [coordinate, spotPoint, subdivisionPoint, axisStep, Square.corner, Plane.normal, dirSign,
      scaled, (e₀ _).1, (e₀ _).2, (e₁ _).1, (e₁ _).2, (e₂ _).1, (e₂ _).2,
      Int.mul_ediv_cancel_left _ hk]

/-- A point two steps inside a subdivided square tells its square and its place. -/
theorem spotPoint_injective (h₁ : 2 ≤ p.1) (h₂ : p.1 + 2 ≤ k) (h₃ : 2 ≤ p.2) (h₄ : p.2 + 2 ≤ k)
    (h₁' : 2 ≤ p'.1) (h₂' : p'.1 + 2 ≤ k) (h₃' : 2 ≤ p'.2) (h₄' : p'.2 + 2 ≤ k) {off off' : Bool}
    (e : spotPoint k s p off = spotPoint k s' p' off') : s = s' ∧ p = p' ∧ off = off' := by
  have hc := fun q => coordinate_spotPoint (s := s) h₁ h₂ h₃ h₄ off q
  have hc' := fun q => coordinate_spotPoint (s := s') h₁' h₂' h₃' h₄' off' q
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  obtain ⟨⟨x', y', z'⟩, P'⟩ := s'
  rw [e] at hc
  have hx := (hc .yz).2.symm.trans (hc' .yz).2
  have hy := (hc .xz).2.symm.trans (hc' .xz).2
  have hz := (hc .xy).2.symm.trans (hc' .xy).2
  have r₁ := (hc .yz).1.symm.trans (hc' .yz).1
  have r₂ := (hc .xz).1.symm.trans (hc' .xz).1
  have r₃ := (hc .xy).1.symm.trans (hc' .xy).1
  simp only [coordinate] at hx hy hz
  obtain ⟨a, a'⟩ := p
  obtain ⟨c, c'⟩ := p'
  cases P <;> cases P' <;> cases off <;> cases off' <;>
    simp [Prod.ext_iff] at r₁ r₂ r₃ ⊢ <;>
    omega

/-- A point two steps inside lies only on the coarse plane of its square, a raised one on none. -/
theorem onCoarse_spotPoint (h₁ : 2 ≤ p.1) (h₂ : p.1 + 2 ≤ k) (h₃ : 2 ≤ p.2) (h₄ : p.2 + 2 ≤ k)
    {off : Bool} {q : Plane} (h : OnCoarse k (spotPoint k s p off) q) :
    q = s.plane ∧ off = false := by
  have e := (coordinate_spotPoint (s := s) h₁ h₂ h₃ h₄ off q).1
  rw [Int.emod_eq_zero_of_dvd h] at e
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  cases P <;> cases q <;> cases off <;> simp at e ⊢ <;> omega

/-- Such a point is off a refined curve. -/
theorem spotPoint_notMem_refinedCurve {S : Finset Vertex} {next : Equiv.Perm Vertex}
    (hS : IsCurve S next) (h₁ : 2 ≤ p.1) (h₂ : p.1 + 2 ≤ k) (h₃ : 2 ≤ p.2) (h₄ : p.2 + 2 ≤ k)
    (off : Bool) : spotPoint k s p off ∉ refinedCurve k S next := by
  intro hmem
  obtain ⟨c, hc, m, -, e⟩ := mem_refinedCurve.1 hmem
  have hadj := hS.adjacent c hc
  have hon : ∀ q, OnCoarse k (edgePoint k c (next c) m) q → q = s.plane := fun q hq =>
    (onCoarse_spotPoint h₁ h₂ h₃ h₄ (e ▸ hq)).1
  have g₁ : c.x = (next c).x → Plane.yz = s.plane := fun h => hon _ <| by
    simp [OnCoarse, coordinate, edgePoint, h]
  have g₂ : c.y = (next c).y → Plane.xz = s.plane := fun h => hon _ <| by
    simp [OnCoarse, coordinate, edgePoint, h]
  have g₃ : c.z = (next c).z → Plane.xy = s.plane := fun h => hon _ <| by
    simp [OnCoarse, coordinate, edgePoint, h]
  rcases (show (c.x = (next c).x ∧ c.y = (next c).y) ∨
      (c.x = (next c).x ∧ c.z = (next c).z) ∨ (c.y = (next c).y ∧ c.z = (next c).z) by
    unfold Adjacent at hadj; omega) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  exacts [Plane.noConfusion ((g₁ h).trans (g₂ h').symm),
    Plane.noConfusion ((g₁ h).trans (g₃ h').symm), Plane.noConfusion ((g₂ h).trans (g₃ h').symm)]

/-- The corners of the block of an inner spot lie two steps inside. -/
theorem exists_spotPoint_of_mem_blockCorners (hb : IsInnerSpot k b) {v : Vertex}
    (hv : v ∈ blockCorners (refinedSpot k s b)) :
    ∃ i j : ℕ, ∃ off : Bool, i ≤ 2 ∧ j ≤ 2 ∧ v = spotPoint k s (b.1 + i, b.2 + j) off ∧
      2 ≤ b.1 + i ∧ b.1 + i + 2 ≤ k ∧ 2 ≤ b.2 + j ∧ b.2 + j + 2 ≤ k := by
  obtain ⟨i, j, off, hi, hj, rfl⟩ := exists_bumpPoint (s₀ := (refinedSpot k s b).1)
    (up := (refinedSpot k s b).2) hv
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hb
  exact ⟨i, j, off, hi, hj, bumpPoint_refinedSpot k s b i j off, by omega, by omega, by omega,
    by omega⟩

/-- **Blocks in different squares or apart in one have no common corner.** -/
theorem disjoint_blockCorners_refinedSpot {b' : ℕ × ℕ} (hb : IsInnerSpot k b)
    (hb' : IsInnerSpot k b') (h : s = s' → AreApart b b') :
    Disjoint (blockCorners (refinedSpot k s b)) (blockCorners (refinedSpot k s' b')) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨i, j, off, hi, hj, rfl, g₁, g₂, g₃, g₄⟩ := exists_spotPoint_of_mem_blockCorners hb hv
  obtain ⟨i', j', off', hi', hj', e, g₁', g₂', g₃', g₄'⟩ :=
    exists_spotPoint_of_mem_blockCorners hb' hv'
  obtain ⟨es, ep, -⟩ := spotPoint_injective g₁ g₂ g₃ g₄ g₁' g₂' g₃' g₄' e
  have := h es
  simp only [Prod.mk.injEq] at ep
  unfold AreApart at this
  omega

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {sq : ι → Square} {a : TongueState ι}

open Classical in
/-- **Inner spots of the refined squares are flat.** -/
theorem isFlatSpot_refinedSpot (hsq : Function.Injective sq) (hS : IsCurve a.S a.next)
    (hk : 0 < k) {t : ι} (hb : IsInnerSpot k b) :
    IsFlatSpot (Finset.univ.image (refinedSquare k sq))
      (squareState (refinedSquare k sq) (refinedState k a hS)).τ
      (squareState (refinedSquare k sq) (refinedState k a hS)).lev
      (refinedSpot k (sq t) b).1 (refinedSpot k (sq t) b).2 ((sq t).negSide (a.τ t))
      (a.lev t) := by
  intro r hr
  obtain ⟨v, hv, hvr⟩ := hr
  obtain ⟨i, j, off, -, -, rfl, g₁, g₂, g₃, g₄⟩ := exists_spotPoint_of_mem_blockCorners hb hv
  have hinner : IsInnerPoint k (b.1 + i, b.2 + j) :=
    ⟨show 0 < b.1 + i by omega, show b.1 + i < k by omega, show 0 < b.2 + j by omega,
      show b.2 + j < k by omega⟩
  obtain ⟨o, ho, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hvr) true
  have hcoord : ∀ x, refinedSquare k sq x = r → x.1 = t ∧ r.plane = (sq t).plane ∧ off = false :=
    fun x hx => by
      obtain ⟨hq, -⟩ := refinedSquare_eq_octantFace (hx.trans ho.symm)
      obtain ⟨hplane, hoff⟩ := onCoarse_spotPoint g₁ g₂ g₃ g₄ hq
      subst hoff
      exact ⟨(fst_eq_of_octantFace hsq hinner (hx.trans ho.symm)).1, hplane, rfl⟩
  have hzero : r.plane = (sq t).plane → ((planeCoords (sq t).plane
      (relativeTo (refinedSpot k (sq t) b).1.base r.base)).1 = 0 ↔ off = false) := by
    intro hp
    rw [← ho, hp]
    obtain ⟨⟨x, y, z⟩, P⟩ := sq t
    obtain ⟨o₁, o₂, o₃⟩ := o
    cases P <;> cases off <;>
      simp [planeCoords, relativeTo, refinedSpot, spotPoint, subdivisionPoint, axisStep,
        octantFace, Square.corner, Plane.normal, dirSign]
  refine ⟨⟨fun hX => ?_, fun hX => ?_⟩, fun hX => ?_⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hX
    obtain ⟨-, hp, hoff⟩ := hcoord x hx
    exact ⟨hp, (hzero hp).2 hoff⟩
  · obtain ⟨hp, hz⟩ := hX
    have hp' : r.plane = (sq t).plane := hp
    obtain rfl := (hzero hp').1 hz
    have hon : OnCoarse k (spotPoint k (sq t) (b.1 + i, b.2 + j) false) r.plane :=
      hp' ▸ (onCoarse_subdivisionPoint_iff hinner _).2 rfl
    obtain ⟨x, -, hx⟩ := exists_refinedSquare_octantFace hk (o := o) hon (sq := sq) (t := t) (by
      rw [hp']
      exact (octantFace_subdivisionPoint hinner o).symm)
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ x, hx.trans ho⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hX
    obtain ⟨hxt, -, -⟩ := hcoord x hx
    subst hx
    simp only [squareState, (refinedSquare_injective hk hsq).extend_apply, refinedState,
      negSide_refinedSquare, hxt, and_self]

open Classical in
/-- A renamed family has the same count of the first level. -/
theorem firstLevelCount_comp_equiv {ι' : Type*} [Fintype ι'] (S : Finset Vertex) (e : ι' ≃ ι)
    (lev : ι → ℕ) : firstLevelCount S (sq ∘ e) (lev ∘ e) = firstLevelCount S sq lev := by
  have hf : (Finset.univ.filter fun t => lev t = 0) =
      (Finset.univ.filter fun t => (lev ∘ e) t = 0).map e.toEmbedding := by
    ext t
    simp
  simp only [firstLevelCount]
  rw [hf, Finset.card_map, Finset.map_eq_image, Finset.image_biUnion]
  rfl

open Classical in
/-- **Spots chosen in the squares of a sampled chain are bumped at once**, in its refinement. -/
theorem IsSampledChain.exists_middleBumps (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (hk : k % 2 = 1) (B : ι → List (ℕ × ℕ)) (hinner : ∀ r, ∀ b ∈ B r, IsInnerSpot k b)
    (hapart : ∀ r, (B r).Pairwise AreApart) :
    ∃ (L : List (Square × Bool)) (X' : Finset Square) (τ' : Square → ℤˣ) (lev' : Square → ℕ),
      (∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ B r, q = refinedSpot k (sq r) b) ∧
      IsSampledChain (scaled k lo) (scaled k hi) (refinedCurve k a.S a.next)
        (refinedNext k h.curve) (Subtype.val : X' → Square) (fun x => τ' x.1)
        (fun x => lev' x.1) ∧
      IsBumped (Finset.univ.image (refinedSquare k sq))
        (squareState (refinedSquare k sq) (refinedState k a h.curve)).τ
        (squareState (refinedSquare k sq) (refinedState k a h.curve)).lev L X' τ' lev' ∧
      firstLevelCount (refinedCurve k a.S a.next) (Subtype.val : X' → Square)
          (fun x => lev' x.1) = firstLevelCount a.S sq a.lev := by
  have hk0 : 0 < k := by omega
  set L := (Finset.univ : Finset ι).toList.flatMap fun r => (B r).map (refinedSpot k (sq r))
  have hL : ∀ q, q ∈ L ↔ ∃ r, ∃ b ∈ B r, q = refinedSpot k (sq r) b := fun q => by
    simp [L, eq_comm]
  have hchain := ((h.refined_of_odd hk).onImage (a := refinedState k a h.curve))
  obtain ⟨X', τ', lev', h', hb, hcount⟩ := hchain.exists_bumps (L := L)
    (fun q hq => by
      obtain ⟨r, b, hb, rfl⟩ := (hL q).1 hq
      exact ⟨_, _, isFlatSpot_refinedSpot h.injective h.curve hk0 (hinner r b hb)⟩)
    (by
      refine List.pairwise_flatMap.2 ⟨fun r _ => List.pairwise_map.2 ?_, ?_⟩
      · exact (hapart r).imp_of_mem fun hb hb' hab =>
          disjoint_blockCorners_refinedSpot (hinner r _ hb) (hinner r _ hb') fun _ => hab
      · refine (Finset.nodup_toList _).imp fun {r r'} hne q hq q' hq' => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
        obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hq'
        exact disjoint_blockCorners_refinedSpot (hinner r b hb) (hinner r' b' hb')
          fun e => absurd (h.injective e) hne)
    (fun q hq v hv => by
      obtain ⟨r, b, hb, rfl⟩ := (hL q).1 hq
      obtain ⟨i, j, off, -, -, rfl, g₁, g₂, g₃, g₄⟩ :=
        exists_spotPoint_of_mem_blockCorners (hinner r b hb) hv
      refine ⟨spotPoint_notMem_refinedCurve h.curve g₁ g₂ g₃ g₄ off, fun o => ?_⟩
      have hm := h.margin r (sq r).base (mem_squareVertices.2 (.inl rfl))
      have m₁ := hm (true, true, true)
      have m₂ := hm (false, false, false)
      generalize sq r = s at m₁ m₂ ⊢
      obtain ⟨⟨x, y, z⟩, P⟩ := s
      obtain ⟨o₁, o₂, o₃⟩ := o
      have hup : ∀ {l z : ℤ}, l ≤ z - 1 → (k : ℤ) * l + k ≤ k * z := fun {l z} hle => by
        nlinarith
      have hdown : ∀ {z u : ℤ}, z < u → (k : ℤ) * z + k ≤ k * u := fun {z u} hlt => by
        nlinarith
      simp only [IsBoxCube, octantCube, if_true, if_false, Bool.false_eq_true, sub_zero] at m₁ m₂
      have := hup m₂.1
      have := hup m₂.2.2.1
      have := hup m₂.2.2.2.2.1
      have := hdown m₁.2.1
      have := hdown m₁.2.2.2.1
      have := hdown m₁.2.2.2.2.2
      cases P <;> cases off <;> cases o₁ <;> cases o₂ <;> cases o₃ <;>
        simp [IsBoxCube, octantCube, spotPoint, subdivisionPoint, axisStep, Square.corner, scaled,
          Plane.normal, dirSign] <;>
        omega)
  refine ⟨L, X', τ', lev', hL, h', hb, hcount.trans ?_⟩
  obtain ⟨e₁, -, e₃⟩ := squareState_comp (refinedSquare_injective hk0 h.injective)
    (refinedState k a h.curve)
  rw [e₃, e₁, firstLevelCount_comp_equiv]
  exact firstLevelCount_refined h hk0

end FloerLinks.Detection
