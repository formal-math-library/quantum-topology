/-
Lemmas only: the squares subdividing one square of a refined family form a flat patch.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.FlatPatch
import Canon.Lemmas.FloerLinks.Detection.Refinement.Fields

/-!
# Refined squares as flat patches

When a state is refined `k` times, the `k` times `k` squares subdividing one square are a flat
patch: a point inside the square is on no coarse plane but the square's own, so it is off the
refined curve, only these squares meet it, and each side of the plane sees one sign there
(`FloerLinks.Detection.refinedPatch`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace OnCoarse coordinate coarseCube coarseOctant SameSector)

variable {ι : Type*} {k : ℕ}

/-- The state of the refined family over a state. -/
noncomputable def refinedState (k : ℕ) (a : TongueState ι) (hS : IsCurve a.S a.next) :
    TongueState (ι × Fin k × Fin k) :=
  ⟨refinedCurve k a.S a.next, refinedNext k hS, fun x => a.τ x.1, fun x => a.lev x.1⟩

/-- The lattice points of a subdivided square. -/
def subdivisionPoint (k : ℕ) (s : Square) (p : ℕ × ℕ) : Vertex :=
  (⟨scaled k s.base, s.plane⟩ : Square).corner p.1 p.2

/-- The lattice points of a subdivided square are different. -/
theorem subdivisionPoint_injective (k : ℕ) (s : Square) :
    Function.Injective (subdivisionPoint k s) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ e
  obtain ⟨b, P⟩ := s
  cases P <;> simp [subdivisionPoint, Square.corner] at e <;> simp [e]

variable {s : Square} {p : ℕ × ℕ}

/-- A point inside a subdivided square is on one coarse plane. -/
theorem onCoarse_subdivisionPoint_iff (hp : IsInnerPoint k p) (q : Plane) :
    OnCoarse k (subdivisionPoint k s p) q ↔ q = s.plane := by
  obtain ⟨⟨a, b, c⟩, P⟩ := s
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
  have hno : ∀ (z : ℤ) (i : ℕ), 0 < i → i < k → ¬(k : ℤ) ∣ k * z + i := fun z i h h' hd => by
    have := Int.le_of_dvd (by omega) ((dvd_add_right (dvd_mul_right (k : ℤ) z)).1 hd)
    omega
  cases P <;> cases q <;>
    simp [subdivisionPoint, OnCoarse, coordinate, Square.corner, scaled, hno _ _ h₁ h₂,
      hno _ _ h₃ h₄]

/-- A point inside a subdivided square lies over its lowest vertex. -/
theorem coarseCube_subdivisionPoint (hp : IsInnerPoint k p) :
    coarseCube k (subdivisionPoint k s p) = s.base := by
  obtain ⟨⟨a, b, c⟩, P⟩ := s
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
  have hk : (0 : ℤ) < k := by omega
  have e : ∀ (z : ℤ) (i : ℕ), i < k → ((k : ℤ) * z + i) / k = z := fun z i h => by
    rw [Int.ediv_eq_iff_of_pos hk]
    constructor <;> nlinarith [(by exact_mod_cast h : (i : ℤ) + 1 ≤ k)]
  cases P <;>
    simp [subdivisionPoint, coarseCube, Square.corner, scaled, e _ _ h₂, e _ _ h₄,
      Int.mul_ediv_cancel_left _ hk.ne']

/-- The face over a point inside a subdivided square is the square. -/
theorem octantFace_subdivisionPoint (hp : IsInnerPoint k p) (o : Lattice.Octant) :
    octantFace (coarseCube k (subdivisionPoint k s p))
      (coarseOctant k (subdivisionPoint k s p) o) s.plane = s := by
  have hside : ∀ q, q ≠ s.plane →
      (coarseOctant k (subdivisionPoint k s p) o).side q = true := fun q hq =>
    Lattice.side_coarseOctant_of_not_on (mt (onCoarse_subdivisionPoint_iff hp q).1 hq)
  rw [coarseCube_subdivisionPoint hp]
  obtain ⟨⟨a, b, c⟩, P⟩ := s
  cases P <;>
    simp [octantFace, Lattice.Octant.side] at hside ⊢ <;>
    simp [hside .xy, hside .xz, hside .yz]

variable {sq : ι → Square}

/-- Only the squares subdividing a square are faces at a point inside it. -/
theorem fst_eq_of_octantFace (hsq : Function.Injective sq) {t : ι} (hp : IsInnerPoint k p)
    {x : ι × Fin k × Fin k} {o : Lattice.Octant} {q : Plane}
    (h : refinedSquare k sq x = octantFace (subdivisionPoint k (sq t) p) o q) :
    x.1 = t ∧ q = (sq t).plane := by
  obtain ⟨hq, e⟩ := refinedSquare_eq_octantFace h
  obtain rfl := (onCoarse_subdivisionPoint_iff hp q).1 hq
  exact ⟨hsq (e.trans (octantFace_subdivisionPoint hp o)), rfl⟩

/-- Both sides of a square see one sign at a point inside it. -/
theorem seesOneSign_subdivisionPoint (hsq : Function.Injective sq) (τ : ι → ℤˣ) {t : ι}
    (hp : IsInnerPoint k p) (o : Lattice.Octant) :
    SeesOneSign (refinedSquare k sq) (fun x => τ x.1) (subdivisionPoint k (sq t) p) o := by
  refine ⟨o.side (sq t).plane == (sq t).negSide (τ t), fun o' q x hs hx => ?_⟩
  obtain ⟨hxt, rfl⟩ := fst_eq_of_octantFace hsq hp hx
  have key : ∀ o'', SameSector (Set.range (refinedSquare k sq))
      (subdivisionPoint k (sq t) p) o o'' → o''.side (sq t).plane = o.side (sq t).plane := by
    intro o'' hs
    induction hs with
    | refl => rfl
    | @tail o₁ o₂ _ hstep ih =>
      obtain ⟨q, hq, rfl⟩ := hstep
      rw [Lattice.Octant.side_flip_of_ne o₁ (fun e => hq ?_), ih]
      obtain ⟨y, -, hy⟩ := exists_refinedSquare_octantFace (v := subdivisionPoint k (sq t) p)
        (o := o₁) x.2.1.pos ((onCoarse_subdivisionPoint_iff hp _).2 rfl) (sq := sq) (t := t)
        (octantFace_subdivisionPoint hp o₁).symm
      exact ⟨y, e ▸ hy⟩
  simp only [negSide_refinedSquare, hxt, key o' hs]

variable (sq) in
/-- **The squares subdividing one square are a flat patch of the refined state.** -/
noncomputable def refinedPatch (hsq : Function.Injective sq) (hk : 0 < k) (a : TongueState ι)
    (hS : IsCurve a.S a.next) (t : ι) :
    FlatPatch (refinedSquare k sq) (refinedState k a hS) k where
  point := subdivisionPoint k (sq t)
  cell c := (t, ⟨c.1 % k, Nat.mod_lt _ hk⟩, ⟨c.2 % k, Nat.mod_lt _ hk⟩)
  orient := decide (a.τ t = 1)
  level := a.lev t
  point_inj p q _ _ _ _ e := subdivisionPoint_injective k _ e
  cell_inj c c' h₁ h₂ h₃ h₄ e := by
    simp only [Prod.mk.injEq, Fin.mk.injEq, Nat.mod_eq_of_lt, h₁, h₂, h₃, h₄, true_and] at e
    exact Prod.ext e.1 e.2
  circle c h₁ h₂ x y := by
    obtain ⟨e₀, e₁, e₂, e₃⟩ := Square.shift_vertices ⟨scaled k (sq t).base, (sq t).plane⟩ c.1 c.2
    simp only [edgeSign, refinedState, refinedSquare, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂,
      Square.boundary, subdivisionPoint, e₀, e₁, e₂, e₃]
    rcases Int.units_eq_one_or (a.τ t) with h | h <;> simp [h]
  lev_eq c _ _ := rfl
  notMem p hp hmem := by
    obtain ⟨c, hc, m, -, e⟩ := mem_refinedCurve.1 hmem
    have hadj := hS.adjacent c hc
    have hon := onCoarse_subdivisionPoint_iff (s := sq t) hp
    rw [e] at hon
    have h₁ : c.x = (a.next c).x → Plane.yz = (sq t).plane := fun h => (hon _).1 <| by
      simp [OnCoarse, coordinate, edgePoint, h]
    have h₂ : c.y = (a.next c).y → Plane.xz = (sq t).plane := fun h => (hon _).1 <| by
      simp [OnCoarse, coordinate, edgePoint, h]
    have h₃ : c.z = (a.next c).z → Plane.xy = (sq t).plane := fun h => (hon _).1 <| by
      simp [OnCoarse, coordinate, edgePoint, h]
    rcases (show (c.x = (a.next c).x ∧ c.y = (a.next c).y) ∨
        (c.x = (a.next c).x ∧ c.z = (a.next c).z) ∨ (c.y = (a.next c).y ∧ c.z = (a.next c).z) by
      unfold Adjacent at hadj; omega) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [Plane.noConfusion ((h₁ h).trans (h₂ h').symm),
      Plane.noConfusion ((h₁ h).trans (h₃ h').symm), Plane.noConfusion ((h₂ h).trans (h₃ h').symm)]
  squares r p hp hr := by
    obtain ⟨o, ho, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hr) true
    obtain ⟨h, -⟩ := fst_eq_of_octantFace hsq hp ho.symm
    obtain ⟨t', i, j⟩ := r
    obtain rfl : t' = t := h
    refine ⟨(i, j), i.2, j.2, by simp [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2], ?_⟩
    obtain ⟨e₀, e₁, e₂, e₃⟩ :=
      Square.shift_vertices ⟨scaled k (sq t').base, (sq t').plane⟩ i j
    simp only [refinedSquare, mem_squareVertices, e₀, e₁, e₂, e₃] at hr
    rcases hr with h | h | h | h <;>
      rw [subdivisionPoint_injective k (sq t') (a₁ := p) (a₂ := (_, _)) h] <;>
      simp [IsCellCorner]
  free c p hp hcorner := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
    set x : ι × Fin k × Fin k := (t, ⟨c.1 % k, Nat.mod_lt _ hk⟩, ⟨c.2 % k, Nat.mod_lt _ hk⟩)
      with hx
    have hc : c.1 < k ∧ c.2 < k := by
      simp only [IsCellCorner] at hcorner
      omega
    have hmem : subdivisionPoint k (sq t) p ∈ squareVertices (refinedSquare k sq x) := by
      obtain ⟨e₀, e₁, e₂, e₃⟩ :=
        Square.shift_vertices ⟨scaled k (sq t).base, (sq t).plane⟩ c.1 c.2
      simp only [hx, refinedSquare, mem_squareVertices, Nat.mod_eq_of_lt hc.1,
        Nat.mod_eq_of_lt hc.2, e₀, e₁, e₂, e₃, subdivisionPoint]
      rcases hcorner with ⟨e | e, e' | e'⟩ <;> simp [e, e']
    obtain ⟨o, ho, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hmem) true
    exact ⟨o, _, ho.symm, seesOneSign_subdivisionPoint hsq a.τ ⟨h₁, h₂, h₃, h₄⟩ o,
      seesOneSign_subdivisionPoint hsq a.τ ⟨h₁, h₂, h₃, h₄⟩ _⟩

end FloerLinks.Detection
