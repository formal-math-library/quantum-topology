/-
Lemmas only: windows at all zeros of a function that cuts an interface.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideValue
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveWindow
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Windows at all zeros on a signed interface

Round a zero on the interface the cubes are the octants at the nearest vertex, those outside are
one sector there and form a corner across an axis along which the function changes.  By compactness
all zeros have windows of one radius and one rate.

## Main results

* `FloerLinks.Lattice.isCompact_interfaceSet`: the interface is compact.
* `FloerLinks.Lattice.IsSignedInterface.exists_windows`: windows at all zeros.
-/

noncomputable section

open Set Grid.Cubical Filter Topology
open FloerLinks.Detection (outerFaces mem_outerFaces)
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {P : Finset Vertex} {g : Space → ℝ}

/-- Coordinates in the lattice are close for close points. -/
theorem abs_pointCoord_sub_le (q : Plane) (y z : Space) :
    |pointCoord q (latticeCoords N y) - pointCoord q (latticeCoords N z)| ≤ N * dist y z := by
  rw [pointCoord_latticeCoords, pointCoord_latticeCoords, ← sub_mul, abs_mul, mul_comm,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (p := 2) (y - z) (axisIndex q))
    (Nat.cast_nonneg (α := ℝ) N)

/-- Only finitely many cubes touch a cube. -/
theorem finite_touching (c : Vertex) :
    {c' | (closedCube c ∩ closedCube c').Nonempty}.Finite := by
  classical
  refine ((Finset.Icc (-1 : ℤ) 1 ×ˢ (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1)).image
    fun d => (⟨c.x + d.1, c.y + d.2.1, c.z + d.2.2⟩ : Vertex)).finite_toSet.subset ?_
  rintro c' ⟨p, hp, hp'⟩
  have key : ∀ q, normalCoord q c' - normalCoord q c ∈ Icc (-1 : ℤ) 1 := fun q => by
    obtain ⟨h₁, h₂⟩ := hp q
    obtain ⟨h₃, h₄⟩ := hp' q
    constructor
    · exact_mod_cast (show (-1 : ℝ) ≤ (normalCoord q c' : ℝ) - normalCoord q c by linarith)
    · exact_mod_cast (show (normalCoord q c' : ℝ) - normalCoord q c ≤ 1 by linarith)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  refine ⟨(c'.x - c.x, c'.y - c.y, c'.z - c.z), ⟨key .yz, key .xz, key .xy⟩, ?_⟩
  ext <;> simp

/-- The interface is compact. -/
theorem isCompact_interfaceSet (hN : 0 < N) : IsCompact (interfaceSet N P) := by
  have hU : IsCompact (⋃ c ∈ (↑P : Set Vertex),
      ⋃ c' ∈ {c' | (closedCube c ∩ closedCube c').Nonempty ∧ c' ∉ P},
        closedCube c ∩ closedCube c') :=
    P.finite_toSet.isCompact_biUnion fun c _ =>
      ((finite_touching c).subset fun _ h => h.1).isCompact_biUnion fun c' _ =>
        (isCompact_closedCube c).inter_right (isCompact_closedCube c').isClosed
  have e : interfaceSet N P = latticeSpace N '' (⋃ c ∈ (↑P : Set Vertex),
      ⋃ c' ∈ {c' | (closedCube c ∩ closedCube c').Nonempty ∧ c' ∉ P},
        closedCube c ∩ closedCube c') := by
    ext y
    simp only [interfaceSet, mem_ofPred_eq, mem_image, mem_iUnion, Finset.mem_coe, mem_inter_iff,
      exists_prop]
    constructor
    · rintro ⟨⟨c, hc, h⟩, c', hc', h'⟩
      refine ⟨latticeCoords N y, ⟨c, hc, c', ⟨⟨_, h, h'⟩, hc'⟩, h, h'⟩, ?_⟩
      ext i
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      fin_cases i <;> simp [latticeSpace, latticeCoords, hN']
    · rintro ⟨x, ⟨c, hc, c', ⟨-, hc'⟩, h, h'⟩, rfl⟩
      rw [latticeCoords_latticeSpace hN]
      exact ⟨⟨c, hc, h⟩, c', hc', h'⟩
  rw [e]
  exact hU.image contDiff_latticeSpace.continuous

/-- Octants on two sides have a boundary square between them. -/
theorem isExposed_of_not_iff {v : Vertex} {o : Octant} {p : Plane}
    (h : ¬(octantCube v o ∈ P ↔ octantCube v (o.flip p) ∈ P)) :
    IsExposed (↑(outerFaces P) : Set Square) v o p := by
  have e₁ := cubeOn_octantFace v o p
  have e₂ := cubeOn_octantFace v (o.flip p) p
  rw [octantFace_flip, Octant.side_flip_self] at e₂
  rw [IsExposed, Finset.mem_coe, mem_outerFaces]
  cases hs : o.side p <;> rw [hs] at e₁ e₂ <;> simp only [Bool.not_false, Bool.not_true] at e₂ <;>
    rw [e₁, e₂] <;> tauto

/-- The octant with given sides on three axes. -/
def octantWith (a b : Plane) (α β γ : Bool) : Octant :=
  let f := fun q => if q = a then α else if q = b then β else γ
  (f .yz, f .xz, f .xy)

/-- The sides of the octant. -/
theorem side_octantWith (a b : Plane) (α β γ : Bool) (q : Plane) :
    (octantWith a b α β γ).side q = if q = a then α else if q = b then β else γ := by
  cases q <;> rfl

/-- An octant from its sides. -/
theorem octantWith_side {a b r : Plane} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) (o : Octant) :
    octantWith a b (o.side a) (o.side b) (o.side r) = o := by
  refine Octant.ext_side fun q => ?_
  rw [side_octantWith]
  cases a <;> cases b <;> cases r <;> cases q <;> simp at hab har hbr ⊢

/-- A sum over the octants. -/
theorem sum_octant {a b r : Plane} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) (f : Octant → ℝ) :
    ∑ o, f o = ∑ α : Bool, ∑ β : Bool, ∑ γ : Bool, f (octantWith a b α β γ) := by
  cases a <;> cases b <;> cases r <;> simp at hab har hbr <;>
    simp [octantWith, Fintype.sum_prod_type] <;> ring

/-- The weight of an octant by axes. -/
theorem octantWeight_eq {a b r : Plane} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) (v : Vertex)
    (o : Octant) (p : ℝ × ℝ × ℝ) :
    octantWeight v o p = sideWeight (o.side a) (pointCoord a p - normalCoord a v) *
      sideWeight (o.side b) (pointCoord b p - normalCoord b v) *
      sideWeight (o.side r) (pointCoord r p - normalCoord r v) := by
  cases a <;> cases b <;> cases r <;> simp at hab har hbr <;>
    simp [octantWeight, planes] <;> ring

/-- A nonconstant pattern in the four quadrants without a diagonal is a corner. -/
theorem exists_shape : ∀ Q : Bool → Bool → Bool, ¬(∀ α β α' β', Q α β = Q α' β') →
    (∀ α β, Q α β = true → Q (!α) (!β) = true → Q α (!β) = true ∨ Q (!α) β = true) →
    ∃ (s : CornerShape) (sA sB : Bool), (∀ α β, Q α β = s.contains (α == sA) (β == sB)) ∨
      ∀ α β, Q α β = s.contains (β == sA) (α == sB) := by
  intro Q
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Bool,
      Q = fun i j => if i then (if j then a else b) else (if j then c else d) :=
    ⟨Q true true, Q true false, Q false true, Q false false, by
      funext i j
      cases i <;> cases j <;> rfl⟩
  intro h₁ h₂
  match a, b, c, d with
  | false, false, false, false => exact absurd (fun α β α' β' => by
      cases α <;> cases β <;> cases α' <;> cases β' <;> rfl) h₁
  | false, false, false, true => exact ⟨.convex, false, false,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | false, false, true, false => exact ⟨.convex, false, true,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | false, false, true, true => exact ⟨.straight, false, true,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | false, true, false, false => exact ⟨.convex, true, false,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | false, true, false, true => exact ⟨.straight, false, true,
      Or.inr fun α β => by cases α <;> cases β <;> rfl⟩
  | false, true, true, false => simpa using h₂ true false rfl rfl
  | false, true, true, true => exact ⟨.concave, false, false,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | true, false, false, false => exact ⟨.convex, true, true,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | true, false, false, true => simpa using h₂ true true rfl rfl
  | true, false, true, false => exact ⟨.straight, true, true,
      Or.inr fun α β => by cases α <;> cases β <;> rfl⟩
  | true, false, true, true => exact ⟨.concave, false, true,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | true, true, false, false => exact ⟨.straight, true, true,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | true, true, false, true => exact ⟨.concave, true, false,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | true, true, true, false => exact ⟨.concave, true, true,
      Or.inl fun α β => by cases α <;> cases β <;> rfl⟩
  | true, true, true, true => exact absurd (fun α β α' β' => by
      cases α <;> cases β <;> cases α' <;> cases β' <;> rfl) h₁

/-- The share of a corner from the weights of its quadrants. -/
theorem CornerShape.share_eq_sum (s : CornerShape) (sA sB : Bool) (x y : ℝ) :
    s.share (sideWeight sA x) (sideWeight sB y) = ∑ α : Bool, ∑ β : Bool,
      if s.contains (α == sA) (β == sB) then sideWeight α x * sideWeight β y else 0 := by
  cases s <;> cases sA <;> cases sB <;>
    simp [CornerShape.share, CornerShape.contains, sideWeight] <;> ring

/-- A point on the interface is on the edge of the corner. -/
theorem onEdge_of_mem {z y : Space} {ρ : ℝ} {v : Vertex} {a b : Plane} {sA sB : Bool}
    {s : CornerShape}
    (hout : ∀ y c, dist y z ≤ ρ → latticeCoords N y ∈ closedCube c →
      (c ∉ P ↔ s.contains (decide (normalCoord a v ≤ normalCoord a c) == sA)
        (decide (normalCoord b v ≤ normalCoord b c) == sB) = true))
    (hy : y ∈ interfaceSet N P) (hyz : dist y z ≤ ρ) :
    s.OnEdge (sideSgn sA * (pointCoord a (latticeCoords N y) - normalCoord a v))
      (sideSgn sB * (pointCoord b (latticeCoords N y) - normalCoord b v)) := by
  obtain ⟨⟨c, hc, hyc⟩, c', hc', hyc'⟩ := hy
  have h₁ := hout y c hyz hyc
  have h₂ := (hout y c' hyz hyc').1 hc'
  have key : ∀ (q : Plane) (c : Vertex) (t : Bool), latticeCoords N y ∈ closedCube c →
      ((decide (normalCoord q v ≤ normalCoord q c) == t) = true →
        0 ≤ sideSgn t * (pointCoord q (latticeCoords N y) - normalCoord q v)) ∧
      ((decide (normalCoord q v ≤ normalCoord q c) == t) = false →
        sideSgn t * (pointCoord q (latticeCoords N y) - normalCoord q v) ≤ 0) := fun q c t h => by
    obtain ⟨k₁, k₂⟩ := h q
    rcases le_or_gt (normalCoord q v) (normalCoord q c) with hle | hlt
    · have hle' : (normalCoord q v : ℝ) ≤ normalCoord q c := by exact_mod_cast hle
      cases t <;> simp [sideSgn, hle] <;> linarith
    · have hlt' : (normalCoord q c : ℝ) + 1 ≤ normalCoord q v := by exact_mod_cast hlt
      cases t <;> simp [sideSgn, not_le.2 hlt] <;> linarith
  obtain ⟨ka, ka'⟩ := key a c sA hyc
  obtain ⟨kb, kb'⟩ := key b c sB hyc
  obtain ⟨la, la'⟩ := key a c' sA hyc'
  obtain ⟨lb, lb'⟩ := key b c' sB hyc'
  have hn : ¬s.contains (decide (normalCoord a v ≤ normalCoord a c) == sA)
      (decide (normalCoord b v ≤ normalCoord b c) == sB) = true := fun e => (h₁.2 e) hc
  cases s
  · simp only [CornerShape.contains, Bool.not_eq_true] at h₂ hn
    exact le_antisymm (ka' hn) (la h₂)
  · simp only [CornerShape.contains, Bool.and_eq_true, not_and, Bool.not_eq_true] at h₂ hn
    rcases Bool.eq_false_or_eq_true (decide (normalCoord a v ≤ normalCoord a c) == sA) with hA | hA
    · exact Or.inr ⟨le_antisymm (kb' (hn hA)) (lb h₂.2), la h₂.1⟩
    · exact Or.inl ⟨le_antisymm (ka' hA) (la h₂.1), lb h₂.2⟩
  · simp only [CornerShape.contains, Bool.or_eq_true, not_or, Bool.not_eq_true] at h₂ hn
    rcases h₂ with hA | hB
    · exact Or.inl ⟨le_antisymm (ka' hn.1) (la hA), kb' hn.2⟩
    · exact Or.inr ⟨le_antisymm (kb' hn.2) (lb hB), ka' hn.1⟩

/-- The coordinate is that of the nearest vertex. -/
def IsIntegral (x : ℝ × ℝ × ℝ) (q : Plane) : Prop :=
  pointCoord q x = normalCoord q (nearestVertex x)

/-- The side of the nearest vertex on which the point lies. -/
def leanSide (x : ℝ × ℝ × ℝ) (q : Plane) : Bool :=
  decide ((normalCoord q (nearestVertex x) : ℝ) ≤ pointCoord q x)

/-- The octant at the nearest vertex is on the side of the point off the integral axes. -/
def Fits (x : ℝ × ℝ × ℝ) (o : Octant) : Prop :=
  ∀ q, ¬IsIntegral x q → o.side q = leanSide x q

/-- Off the integral axes a point has a margin. -/
theorem exists_margin (x : ℝ × ℝ × ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧
    ∀ q, ¬IsIntegral x q → 3 * δ ≤ |pointCoord q x - normalCoord q (nearestVertex x)| := by
  classical
  let f : Plane → ℝ := fun q => if IsIntegral x q then 1 / 8
    else min (1 / 8) (|pointCoord q x - normalCoord q (nearestVertex x)| / 3)
  have hf : ∀ q, 0 < f q ∧ f q ≤ 1 / 8 := fun q => by
    simp only [f]
    split_ifs with hq
    · norm_num
    · exact ⟨lt_min (by norm_num) (div_pos (abs_pos.2 (sub_ne_zero.2 hq)) (by norm_num)),
        min_le_left _ _⟩
  refine ⟨min (f .xy) (min (f .xz) (f .yz)), lt_min (hf _).1 (lt_min (hf _).1 (hf _).1),
    (min_le_left _ _).trans (hf _).2, fun q hq => ?_⟩
  have hle : min (f .xy) (min (f .xz) (f .yz)) ≤ f q := by
    cases q
    exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  have : f q ≤ |pointCoord q x - normalCoord q (nearestVertex x)| / 3 := by
    simp only [f, hq, ↓reduceIte]
    exact min_le_right _ _
  linarith

/-- A point of a cube of an octant that fits. -/
theorem mem_closedCube_of_fits {x : ℝ × ℝ × ℝ} {o : Octant} (h : Fits x o) :
    x ∈ closedCube (octantCube (nearestVertex x) o) := fun q => by
  rw [normalCoord_octantCube]
  obtain ⟨h₅, h₆⟩ := abs_le.1 (abs_sub_nearestVertex x q)
  by_cases hq : IsIntegral x q
  · have : pointCoord q x = normalCoord q (nearestVertex x) := hq
    cases o.side q <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;>
      constructor <;> linarith
  · rw [h q hq]
    by_cases hs : (normalCoord q (nearestVertex x) : ℝ) ≤ pointCoord q x
    · rw [show leanSide x q = true by simp [leanSide, hs]]
      simp only [↓reduceIte]
      push_cast
      constructor <;> linarith
    · rw [show leanSide x q = false by simp [leanSide, not_le.1 hs]]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      constructor <;> linarith [not_le.1 hs]

/-- **The cubes at a close point are octants that fit.** -/
theorem exists_fits_of_mem {x x' : ℝ × ℝ × ℝ} {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 8)
    (hmargin : ∀ q, ¬IsIntegral x q →
      3 * δ ≤ |pointCoord q x - normalCoord q (nearestVertex x)|)
    (hclose : ∀ q, |pointCoord q x' - pointCoord q x| ≤ δ) {c : Vertex} (hc : x' ∈ closedCube c) :
    ∃ o, c = octantCube (nearestVertex x) o ∧ Fits x o := by
  set v := nearestVertex x
  have key : ∀ q, (normalCoord q c = normalCoord q v ∨ normalCoord q c = normalCoord q v - 1) ∧
      (¬IsIntegral x q → decide (normalCoord q c = normalCoord q v) = leanSide x q) := by
    intro q
    obtain ⟨h₁, h₂⟩ := hc q
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hclose q)
    obtain ⟨h₅, h₆⟩ := abs_le.1 (abs_sub_nearestVertex x q)
    have e₁ : (normalCoord q c : ℝ) < normalCoord q v + 1 := by linarith
    have e₂ : (normalCoord q v : ℝ) < normalCoord q c + 2 := by linarith
    have e₁' : normalCoord q c < normalCoord q v + 1 := by exact_mod_cast e₁
    have e₂' : normalCoord q v < normalCoord q c + 2 := by exact_mod_cast e₂
    rcases (show normalCoord q c = normalCoord q v ∨ normalCoord q c = normalCoord q v - 1 by
      omega) with e | e
    · have e' : (normalCoord q c : ℝ) = normalCoord q v := by exact_mod_cast e
      refine ⟨Or.inl e, fun hq => ?_⟩
      have := hmargin q hq
      rcases le_or_gt (normalCoord q v : ℝ) (pointCoord q x) with hs | hs
      · simp [leanSide, v, e, hs]
      · rw [abs_of_neg (by linarith)] at this
        linarith
    · have e' : (normalCoord q c : ℝ) = normalCoord q v - 1 := by exact_mod_cast e
      refine ⟨Or.inr e, fun hq => ?_⟩
      have := hmargin q hq
      rcases le_or_gt (normalCoord q v : ℝ) (pointCoord q x) with hs | hs
      · rw [abs_of_nonneg (by linarith)] at this
        linarith
      · simp [leanSide, v, e, not_le.2 hs]
  obtain ⟨o, rfl⟩ := exists_eq_octantCube fun q => (key q).1
  refine ⟨o, rfl, fun q hq => ?_⟩
  rw [← (key q).2 hq, normalCoord_octantCube]
  cases o.side q <;> simp

/-- Between fitting octants on two sides some square across an integral axis is on the boundary. -/
theorem exists_exposed {x : ℝ × ℝ × ℝ} {o o' : Octant} (ho : Fits x o) (ho' : Fits x o')
    (hin : octantCube (nearestVertex x) o ∈ P) (hout : octantCube (nearestVertex x) o' ∉ P) :
    ∃ u p, Fits x u ∧ IsIntegral x p ∧
      IsExposed (↑(outerFaces P) : Set Square) (nearestVertex x) u p := by
  set v := nearestVertex x
  by_contra hn
  push Not at hn
  have hflip : ∀ (u : Octant) p, Fits x u → IsIntegral x p →
      (octantCube v u ∈ P ↔ octantCube v (u.flip p) ∈ P) := fun u p hu hp =>
    by_contra fun hne => hn u p hu hp (isExposed_of_not_iff hne)
  have step : ∀ (u : Octant) p, Fits x u → (octantCube v u ∈ P) → ∃ u' : Octant, Fits x u' ∧
      octantCube v u' ∈ P ∧ u'.side p = o'.side p ∧ ∀ q, q ≠ p → u'.side q = u.side q :=
    fun u p hu hin => by
      by_cases e : u.side p = o'.side p
      · exact ⟨u, hu, hin, e, fun _ _ => rfl⟩
      · have hp : IsIntegral x p := by_contra fun hp => e ((hu p hp).trans (ho' p hp).symm)
        refine ⟨u.flip p, fun q hq => ?_, (hflip u p hu hp).1 hin, ?_,
          fun q hq => u.side_flip_of_ne hq⟩
        · rw [Octant.side_flip_of_ne _ fun hqp : q = p => hq (by rw [hqp]; exact hp)]
          exact hu q hq
        · rw [Octant.side_flip_self]
          revert e
          cases u.side p <;> cases o'.side p <;> simp
  obtain ⟨u₁, h₁, i₁, s₁, -⟩ := step o .yz ho hin
  obtain ⟨u₂, h₂, i₂, s₂, r₂⟩ := step u₁ .xz h₁ i₁
  obtain ⟨u₃, h₃, i₃, s₃, r₃⟩ := step u₂ .xy h₂ i₂
  refine hout ((show u₃ = o' from Octant.ext_side fun q => ?_) ▸ i₃)
  cases q
  · exact s₃
  · rw [r₃ _ (by decide), s₂]
  · rw [r₃ _ (by decide), r₂ _ (by decide), s₁]

/-- The point is in the box of a fitting octant. -/
theorem mem_octantBox_of_fits {z : Space} {o : Octant} (h : Fits (latticeCoords N z) o) :
    z ∈ octantBox N (nearestVertex (latticeCoords N z)) o := fun q => by
  have := mem_closedCube_of_fits h q
  rw [normalCoord_octantCube, pointCoord_latticeCoords] at this
  cases hs : o.side q <;> rw [hs] at this <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] at this ⊢ <;> push_cast at this <;>
    constructor <;> linarith [this.1, this.2]

/-- Three different axes are all of them. -/
theorem eq_or_eq_or_eq_of_ne {p r s : Plane} (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (q : Plane) : q = p ∨ q = r ∨ q = s := by
  cases p <;> cases r <;> cases s <;> cases q <;> simp at hpr hps hrs ⊢

/-- Two axes leave a third. -/
theorem exists_third {p r : Plane} (hpr : p ≠ r) : ∃ s, s ≠ p ∧ s ≠ r := by
  cases p <;> cases r <;> simp at hpr <;>
    first
    | exact ⟨.xy, by decide, by decide⟩
    | exact ⟨.xz, by decide, by decide⟩
    | exact ⟨.yz, by decide, by decide⟩

/-- Off the integral axes the weights near the point are those of one side. -/
theorem sideWeight_saturated {x x' : ℝ × ℝ × ℝ} {δ κ : ℝ} (hκ : 0 < κ) (hκδ : κ ≤ δ)
    (hmargin : ∀ q, ¬IsIntegral x q →
      3 * δ ≤ |pointCoord q x - normalCoord q (nearestVertex x)|)
    (hclose : ∀ q, |pointCoord q x' - pointCoord q x| ≤ δ) {q : Plane} (hq : ¬IsIntegral x q)
    (t : Bool) :
    sideWeight t ((pointCoord q x' - normalCoord q (nearestVertex x)) / κ) =
      if t = leanSide x q then 1 else 0 := by
  obtain ⟨h₃, h₄⟩ := abs_le.1 (hclose q)
  have := hmargin q hq
  rcases le_or_gt (normalCoord q (nearestVertex x) : ℝ) (pointCoord q x) with hs | hs
  · rw [abs_of_nonneg (by linarith)] at this
    rw [show leanSide x q = true by simp [leanSide, hs]]
    have e : step ((pointCoord q x' - normalCoord q (nearestVertex x)) / κ) = 1 :=
      step_of_ge (by rw [le_div_iff₀ hκ]; linarith)
    cases t <;> simp [sideWeight, e]
  · rw [abs_of_neg (by linarith)] at this
    rw [show leanSide x q = false by simp [leanSide, hs]]
    have e : step ((pointCoord q x' - normalCoord q (nearestVertex x)) / κ) = 0 :=
      step_of_le (by rw [div_le_iff₀ hκ]; linarith)
    cases t <;> simp [sideWeight, e]

namespace IsSignedInterface

variable (h : IsSignedInterface N P g)
include h

/-- An axis along which the function changes, off the integral ones. -/
theorem exists_axis {z : Space} (hgz : g z = 0) {u : Octant} {p : Plane}
    (hu : Fits (latticeCoords N z) u) (hp : IsIntegral (latticeCoords N z) p)
    (hex : IsExposed (↑(outerFaces P) : Set Square) (nearestVertex (latticeCoords N z)) u p) :
    ∃ r, r ≠ p ∧ fderiv ℝ g z (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
      ¬IsIntegral (latticeCoords N z) r := by
  set v := nearestVertex (latticeCoords N z)
  have hint : ∀ q, IsIntegral (latticeCoords N z) q → z (axisIndex q) * N = normalCoord q v :=
    fun q hq => (pointCoord_latticeCoords q z).symm.trans hq
  have hzu : z ∈ faceBox N v u p := ⟨mem_octantBox_of_fits hu, hint p hp⟩
  obtain ⟨r, hrp, hr⟩ := h.face v u p hex z hzu hgz
  by_cases hri : IsIntegral (latticeCoords N z) r
  · obtain ⟨s, hsp, hsr⟩ := exists_third hrp.symm
    refine ⟨s, hsp, h.edge v u p s hex hsp z hzu (fun q hq => ?_) hgz, fun hsi => ?_⟩
    · rcases eq_or_eq_or_eq_of_ne hrp.symm hsp.symm hsr.symm q with rfl | rfl | rfl
      exacts [hint _ hp, hint _ hri, absurd rfl hq]
    · refine h.vertex v u p hex ?_
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
      convert hgz using 2
      ext i
      obtain ⟨q, rfl⟩ : ∃ q, axisIndex q = i := by
        fin_cases i
        exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
      have hq : z (axisIndex q) * N = normalCoord q v := by
        rcases eq_or_eq_or_eq_of_ne hrp.symm hsp.symm hsr.symm q with rfl | rfl | rfl
        exacts [hint _ hp, hint _ hri, hint _ hsi]
      rw [show vertexPoint N v (axisIndex q) = (N : ℝ)⁻¹ * normalCoord q v by
        cases q <;> simp [vertexPoint, Grid.Cubical.latticePoint, axisIndex, normalCoord], ← hq]
      field_simp
  · exact ⟨r, hrp, hr, hri⟩

/-- **The cubes outside at a point of the interface form a corner** across an axis off the
integral ones. -/
theorem exists_corner {x : ℝ × ℝ × ℝ} {o o' : Octant} (ho : Fits x o) (ho' : Fits x o')
    (hin : octantCube (nearestVertex x) o ∈ P) (hout : octantCube (nearestVertex x) o' ∉ P)
    {p r : Plane} (hrp : r ≠ p) (hrint : ¬IsIntegral x r) :
    ∃ (shape : CornerShape) (a b : Plane) (sA sB : Bool), a ≠ b ∧ a ≠ r ∧ b ≠ r ∧
      ∀ o, Fits x o → (octantCube (nearestVertex x) o ∉ P ↔
        shape.contains (o.side a == sA) (o.side b == sB) = true) := by
  classical
  set v := nearestVertex x
  obtain ⟨b, hbp, hbr⟩ := exists_third hrp.symm
  let fix' : Bool → Bool := fun β => if IsIntegral x b then β else leanSide x b
  let Q : Bool → Bool → Bool := fun α β =>
    decide (octantCube v (octantWith p b α (fix' β) (leanSide x r)) ∉ P)
  have hQval : ∀ o : Octant, Fits x o →
      (octantCube v o ∉ P ↔ Q (o.side p) (o.side b) = true) := fun o ho => by
    have e : octantWith p b (o.side p) (fix' (o.side b)) (leanSide x r) = o := by
      rw [← ho r hrint, show fix' (o.side b) = o.side b by
        simp only [fix']
        split_ifs with hb
        exacts [rfl, (ho b hb).symm], octantWith_side hbp.symm hrp.symm hbr]
    simp only [Q, e, decide_eq_true_eq]
  have hQnon : ¬∀ α β α' β', Q α β = Q α' β' := fun hc => by
    have h₁ := hQval o ho
    rw [hc _ _ (o'.side p) (o'.side b), ← hQval o' ho'] at h₁
    exact (h₁.2 hout) hin
  have hflip : ∀ α β, (octantWith p b α β (leanSide x r)).flip p =
      octantWith p b (!α) β (leanSide x r) := fun α β => Octant.ext_side fun q => by
    rcases eq_or_ne q p with rfl | hq
    · simp [side_octantWith]
    · rw [Octant.side_flip_of_ne _ hq]
      simp [side_octantWith, hq]
  have hQdiag : ∀ α β, Q α β = true → Q (!α) (!β) = true →
      Q α (!β) = true ∨ Q (!α) β = true := by
    intro α β h₁ h₂
    by_contra hn
    push Not at hn
    simp only [Q, decide_eq_true_eq, ne_eq, not_not] at h₁ h₂ hn
    by_cases hb : IsIntegral x b
    · simp only [fix', hb, ↓reduceIte] at h₁ h₂ hn
      have hex₁ : IsExposed (↑(outerFaces P) : Set Square) v
          (octantWith p b α β (leanSide x r)) p :=
        isExposed_of_not_iff (by rw [hflip]; exact fun e => h₁ (e.2 hn.2))
      have hex₂ : IsExposed (↑(outerFaces P) : Set Square) v
          (octantWith p b (!α) (!β) (leanSide x r)) p :=
        isExposed_of_not_iff (by
          rw [hflip, Bool.not_not]
          exact fun e => h₂ (e.2 hn.1))
      have := h.twoSided.acute v _ _ p ((h.twoSided.sameSector v _ _).2 (iff_of_false h₁ h₂))
        hex₁ hex₂
      simp [side_octantWith] at this
    · simp only [fix', hb, ↓reduceIte] at h₁ h₂ hn
      exact h₁ hn.1
  obtain ⟨shape, sA, sB, hs | hs⟩ := exists_shape Q hQnon hQdiag
  · exact ⟨shape, p, b, sA, sB, hbp.symm, hrp.symm, hbr, fun o ho => by rw [hQval o ho, hs]⟩
  · exact ⟨shape, b, p, sA, sB, hbp, hbr, hrp.symm, fun o ho => by rw [hQval o ho, hs]⟩

/-- **The rounded share of the outside at a corner.** -/
theorem overlapFun_eq_share {x x' : ℝ × ℝ × ℝ} {δ κ : ℝ} (hδ : δ ≤ 1 / 8) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hκδ : κ ≤ δ)
    (hmargin : ∀ q, ¬IsIntegral x q →
      3 * δ ≤ |pointCoord q x - normalCoord q (nearestVertex x)|)
    (hclose : ∀ q, |pointCoord q x' - pointCoord q x| ≤ δ) {shape : CornerShape} {a b r : Plane}
    {sA sB : Bool} (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) (hrint : ¬IsIntegral x r)
    (hcorner : ∀ o, Fits x o → (octantCube (nearestVertex x) o ∉ P ↔
      shape.contains (o.side a == sA) (o.side b == sB) = true)) :
    overlapFun κ ↑(outerFaces P) (↑P : Set Vertex)ᶜ x' =
      let s := shape.share
        (sideWeight sA ((pointCoord a x' - normalCoord a (nearestVertex x)) / κ))
        (sideWeight sB ((pointCoord b x' - normalCoord b (nearestVertex x)) / κ))
      s * cutoff s := by
  classical
  have hv : IsNear (nearestVertex x) x' := fun q => by
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hclose q)
    obtain ⟨h₅, h₆⟩ := abs_le.1 (abs_sub_nearestVertex x q)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hsat := fun {q} hq t => sideWeight_saturated (x := x) (x' := x') hκ hκδ hmargin hclose
    (q := q) hq t
  rw [overlapFun_eq_sum hκ hκ₁ h.twoSided.acute (isRegion_compl P) hv]
  set v := nearestVertex x
  set p' := magnifyAt κ v x'
  have hp' : ∀ q, pointCoord q p' - normalCoord q v =
      (pointCoord q x' - normalCoord q v) / κ := fun q => by
    simp [p', magnifyAt]
  set F := shape.share (sideWeight sA ((pointCoord a x' - normalCoord a v) / κ))
    (sideWeight sB ((pointCoord b x' - normalCoord b v) / κ)) with hF
  have hval : ∀ α β γ, octantWeight v (octantWith a b α β γ) p' =
      sideWeight α ((pointCoord a x' - normalCoord a v) / κ) *
        sideWeight β ((pointCoord b x' - normalCoord b v) / κ) *
        if γ = leanSide x r then 1 else 0 := fun α β γ => by
    rw [octantWeight_eq hab har hbr, hp', hp', hp', side_octantWith, side_octantWith,
      side_octantWith, if_pos rfl, if_neg hab.symm, if_pos rfl, if_neg har.symm,
      if_neg hbr.symm, hsat hrint]
  have hterm : ∀ α β, (if shape.contains (α == sA) (β == sB) = true then
        sideWeight α ((pointCoord a x' - normalCoord a v) / κ) *
          sideWeight β ((pointCoord b x' - normalCoord b v) / κ) else 0) =
      ∑ γ : Bool, if octantCube v (octantWith a b α β γ) ∈ (↑P : Set Vertex)ᶜ then
        octantWeight v (octantWith a b α β γ) p' else 0 := fun α β => by
    rw [Fintype.sum_eq_single (leanSide x r) fun γ hγ => by
      rw [hval, if_neg hγ, mul_zero, ite_self]]
    rw [hval, if_pos rfl, mul_one]
    by_cases hgood : (¬IsIntegral x a → α = leanSide x a) ∧ (¬IsIntegral x b → β = leanSide x b)
    · have hiff := hcorner (octantWith a b α β (leanSide x r)) fun q hq => by
        rw [side_octantWith]
        rcases eq_or_eq_or_eq_of_ne hab har hbr q with rfl | rfl | rfl
        · simpa using hgood.1 hq
        · simpa [hab.symm] using hgood.2 hq
        · simp [har.symm, hbr.symm]
      simp only [side_octantWith, ↓reduceIte, if_neg hab.symm] at hiff
      exact if_congr hiff.symm rfl rfl
    · have h0 : sideWeight α ((pointCoord a x' - normalCoord a v) / κ) *
          sideWeight β ((pointCoord b x' - normalCoord b v) / κ) = 0 := by
        rw [not_and_or, Classical.not_imp, Classical.not_imp] at hgood
        rcases hgood with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [hsat h₁, if_neg h₂, zero_mul]
        · rw [hsat h₁, if_neg h₂, mul_zero]
      rw [h0, ite_self, ite_self]
  have hsum : ∑ o ∈ Finset.univ.filter (fun o => octantCube v o ∈ (↑P : Set Vertex)ᶜ),
      octantWeight v o p' = F := by
    rw [Finset.sum_filter, sum_octant hab har hbr, hF, shape.share_eq_sum]
    simp only [hterm]
  calc _ = ∑ o ∈ Finset.univ.filter (fun o => octantCube v o ∈ (↑P : Set Vertex)ᶜ),
        octantWeight v o p' * cutoff F := by
        refine Finset.sum_congr (by ext; simp) fun o ho => ?_
        congr 2
        rw [← hsum, sectorFun]
        refine Finset.sum_congr (Finset.ext fun o₂ => ?_) fun _ _ => rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_compl_iff,
          Finset.mem_coe] at ho ⊢
        rw [mem_sector, h.twoSided.sameSector, iff_false_left ho]
    _ = _ := by rw [← Finset.sum_mul, hsum]

/-- **A window at one zero.** -/
theorem exists_window_at {z : Space} (hz : z ∈ interfaceSet N P) (hgz : g z = 0) :
    ∃ ρ m, 0 < ρ ∧ 0 < m ∧ Nonempty (CurveWindow N P g z ρ m) := by
  set x := latticeCoords N z with hx
  set v := nearestVertex x
  have hN : (0 : ℝ) < N := by exact_mod_cast h.pos
  obtain ⟨δ, hδ, hδ8, hmargin⟩ := exists_margin x
  have hclose : ∀ y, dist y z ≤ δ / N → ∀ q,
      |pointCoord q (latticeCoords N y) - pointCoord q x| ≤ δ := fun y hy q =>
    (abs_pointCoord_sub_le q y z).trans ((mul_le_mul_of_nonneg_left hy hN.le).trans_eq
      (mul_div_cancel₀ _ hN.ne'))
  have hzz : dist z z ≤ δ / N := by simpa using (div_pos hδ hN).le
  obtain ⟨⟨c, hcP, hzc⟩, c', hcP', hzc'⟩ := hz
  obtain ⟨o, rfl, ho⟩ := exists_fits_of_mem hδ hδ8 hmargin (hclose z hzz) hzc
  obtain ⟨o', rfl, ho'⟩ := exists_fits_of_mem hδ hδ8 hmargin (hclose z hzz) hzc'
  obtain ⟨u, p, hu, hp, hex⟩ := exists_exposed ho ho' hcP hcP'
  obtain ⟨r, hrp, hr, hrint⟩ := h.exists_axis hgz hu hp hex
  obtain ⟨shape, a, b, sA, sB, hab, har, hbr, hcorner⟩ :=
    h.exists_corner ho ho' hcP hcP' hrp hrint
  -- the slope
  set d := fderiv ℝ g z (EuclideanSpace.single (axisIndex r) 1)
  obtain ⟨rising, hrise⟩ : ∃ rising, sideSgn rising * d = |d| := by
    rcases le_or_gt 0 d with hd | hd
    · exact ⟨true, by simp [sideSgn, abs_of_nonneg hd]⟩
    · exact ⟨false, by simp [sideSgn, abs_of_neg hd]⟩
  have hd0 : 0 < |d| := abs_pos.2 hr
  obtain ⟨ρ₁, hρ₁, hslope⟩ : ∃ ρ₁, 0 < ρ₁ ∧ ∀ y, dist y z ≤ ρ₁ →
      |d| / 2 ≤ sideSgn rising * fderiv ℝ g y (EuclideanSpace.single (axisIndex r) 1) := by
    have hc : Continuous fun y => sideSgn rising *
        fderiv ℝ g y (EuclideanSpace.single (axisIndex r) 1) :=
      continuous_const.mul ((h.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hc.continuousAt.preimage_mem_nhds (Ici_mem_nhds
        (show |d| / 2 < sideSgn rising * d by rw [hrise]; linarith)))
    exact ⟨ρ₁, hρ₁, fun y hy => hball hy⟩
  have houtside : ∀ y c, dist y z ≤ δ / N → latticeCoords N y ∈ closedCube c →
      (c ∉ P ↔ shape.contains (decide (normalCoord a v ≤ normalCoord a c) == sA)
        (decide (normalCoord b v ≤ normalCoord b c) == sB) = true) := by
    intro y c hy hc
    obtain ⟨o, rfl, ho⟩ := exists_fits_of_mem hδ hδ8 hmargin (hclose y hy) hc
    have e : ∀ q, decide (normalCoord q v ≤ normalCoord q (octantCube v o)) = o.side q :=
      fun q => by
        rw [normalCoord_octantCube]
        cases o.side q <;> simp
    rw [hcorner o ho, e, e]
  refine ⟨min (δ / N) ρ₁, |d| / 2, lt_min (div_pos hδ hN) hρ₁, half_pos hd0,
    ⟨⟨v, a, b, r, hab, har, hbr, sA, sB, shape, rising,
      onEdge_of_mem houtside ⟨⟨_, hcP, hzc⟩, _, hcP', hzc'⟩ hzz,
      fun y hy => hslope y (hy.trans (min_le_right _ _)),
      fun y c hy hc => houtside y c (hy.trans (min_le_left _ _)) hc, ?_⟩⟩⟩
  intro κ hκ hκ₁ hκρ y hy
  exact h.overlapFun_eq_share hδ8 hκ hκ₁ (hκρ.trans ((mul_le_mul_of_nonneg_left
    (min_le_left _ _) hN.le).trans_eq (mul_div_cancel₀ _ hN.ne'))) hmargin
    (hclose y (hy.trans (min_le_left _ _))) hab har hbr hrint hcorner

/-- **Windows at all zeros on a signed interface.** -/
theorem exists_windows :
    ∃ ρ m, 0 < ρ ∧ 0 < m ∧
      ∀ z ∈ interfaceSet N P, g z = 0 → Nonempty (CurveWindow N P g z ρ m) := by
  set Z := interfaceSet N P ∩ g ⁻¹' {0}
  have hZ : IsCompact Z := (isCompact_interfaceSet h.pos).inter_right
    (isClosed_singleton.preimage h.contDiff.continuous)
  choose ρ m hρ hm hw using fun z : Z => h.exists_window_at z.2.1 z.2.2
  obtain ⟨t, ht⟩ := hZ.elim_finite_subcover (fun z : Z => Metric.ball (z : Space) (ρ z / 2))
    (fun _ => Metric.isOpen_ball) fun y hy => mem_iUnion.2
      ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hρ _))⟩
  obtain ⟨c, hc, hle⟩ : ∃ c, 0 < c ∧ ∀ z ∈ t, c ≤ ρ z / 2 ∧ c ≤ m z := by
    classical
    refine ⟨(insert 1 ((t.image fun z => ρ z / 2) ∪ t.image m)).min' (Finset.insert_nonempty _ _),
      ?_, fun z hz => ⟨Finset.min'_le _ _ ?_, Finset.min'_le _ _ ?_⟩⟩
    · rw [Finset.lt_min'_iff]
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hy
      rcases hy with rfl | ⟨z, -, rfl⟩ | ⟨z, -, rfl⟩
      exacts [one_pos, half_pos (hρ z), hm z]
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  refine ⟨c, c, hc, hc, fun z hz hgz => ?_⟩
  obtain ⟨z₀, hz₀t, hzball⟩ := mem_iUnion₂.1 (ht ⟨hz, hgz⟩)
  obtain ⟨w⟩ := hw z₀
  have hsub : ∀ y, dist y z ≤ c → dist y (z₀ : Space) ≤ ρ z₀ := fun y hy => by
    linarith [dist_triangle y z (z₀ : Space), (hle z₀ hz₀t).1, Metric.mem_ball.1 hzball]
  exact ⟨{ w with
    onEdge := onEdge_of_mem (fun y c hy => w.outside y c hy) hz
      (hsub z (by simpa using hc.le))
    slope := fun y hy => (hle z₀ hz₀t).2.trans (w.slope y (hsub y hy))
    outside := fun y c hy => w.outside y c (hsub y hy)
    overlap := fun κ hκ hκ₁ hκc y hy => w.overlap κ hκ hκ₁ (hκc.trans
      (mul_le_mul_of_nonneg_left (by linarith [(hle z₀ hz₀t).1, hρ z₀]) (Nat.cast_nonneg _)))
      y (hsub y hy) }⟩

end IsSignedInterface

end FloerLinks.Lattice

end
