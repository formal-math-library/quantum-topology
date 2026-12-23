/-
Rigid strips of the suspension over the corners, and the comparison of Floer complexes.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.OrbitChart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.BlockMatrix
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.DiscComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.RestingDiscs

/-!
# The blocks of the suspension

The common points of the two subsets of the suspension lie over the four corners of the planes.  The
rigid strips over one corner are those of the fibre, those over one bigon where nothing moves are
constant in the fibre, and none leads back.  So the Floer differential of the suspension has the
Floer differentials at the times zero and one and the identity among its blocks.  As its square is
zero, the Floer cohomology at the time zero embeds in that at the time one.

## Main definitions

* `SeidelSmith.suspendedDegree deg`: the degrees of the common points.
* `SeidelSmith.cornersEquiv`: the common points, by their corners.

## Main results

* `SeidelSmith.mem_rigidStrips_iff`: rigid strips are the strips that lower the degree by one.
* `SeidelSmith.ncard_rigidStrips_same`, `SeidelSmith.ncard_rigidStrips_side`,
  `SeidelSmith.rigidStrips_eq_empty`: the blocks.
* `SeidelSmith.exists_blocks_of_count`: the blocks, for strips counted in any ring.
* `SeidelSmith.exists_injective_of_countMap`: the injection on cohomology, for strips counted in any
  ring; `SeidelSmith.exists_injective_of_suspension` is the case of their numbers modulo two.
-/

open Set Metric HeegaardFloer EmbeddedKahler Function
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Rigid

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X} {deg : X → ℤ} {x y : X}
  {u v : C(closedBall (0 : ℂ) 1, X)}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A continuous map carries translates to translates. -/
theorem isTranslate_comp {Y : Type*} [TopologicalSpace Y] (g : C(X, Y)) (h : IsTranslate u v) :
    IsTranslate (g.comp u) (g.comp v) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun z z' hz => congrArg g (h z z' hz)⟩

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The orbit of a composite is the image of the orbit. -/
theorem setOf_isTranslate_comp {Y : Type*} [TopologicalSpace Y] (g : C(X, Y)) :
    {u | IsTranslate (g.comp v) u} = g.comp '' {v' | IsTranslate v v'} := by
  ext u
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := h.exists_eq_comp_diskTranslation
    exact ⟨_, isTranslate_comp_diskTranslation v hc, rfl⟩
  · rintro ⟨v', h, rfl⟩
    exact isTranslate_comp g h

/-- A holomorphic Whitney disc joins common points. -/
theorem isDiscBetween_of_isWhitneyDisk (hw : IsWhitneyDisk Tα Tβ x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) : IsDiscBetween Tα Tβ J x y u := by
  have hl := hw.1 ⟨-Complex.I, by simp⟩ rfl
  have hr := hw.2.1 ⟨Complex.I, by simp⟩ rfl
  refine ⟨?_, ?_, hw, hh⟩
  · rw [← hl]
    exact ⟨hw.2.2.1 _ (by simp) (by simp), hw.2.2.2 _ (by simp) (by simp)⟩
  · rw [← hr]
    exact ⟨hw.2.2.1 _ (by simp) (by simp), hw.2.2.2 _ (by simp) (by simp)⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Rigid strips by the degrees**: when the index of a disc is the difference of the degrees of
its ends, the rigid strips are the orbits of the discs that lower the degree by one. -/
theorem mem_rigidStrips_iff (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hi : HasIndices J Tα Tβ deg) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    {O : Set C(closedBall (0 : ℂ) 1, X)} :
    O ∈ rigidStrips J Tα Tβ x y ↔
      deg x - deg y = 1 ∧ ∃ u, IsDiscBetween Tα Tβ J x y u ∧ O = {v | IsTranslate u v} := by
  constructor
  · rintro ⟨φ, hO, u, hu, hcut⟩
    obtain ⟨hO', hmem⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate hO hu
    have h := (hi x hx y hy φ u hmem).2 1 hcut
    exact ⟨by simpa using h.symm, u, ((mem_moduliSpace_iff hJ hx hy).1 hmem).1, hO'⟩
  · rintro ⟨hdeg, u, hu, rfl⟩
    have hmem : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) :=
      (mem_moduliSpace_iff hJ hx hy).2 ⟨hu, rfl⟩
    obtain ⟨⟨n, hn⟩, hall⟩ := hi x hx y hy _ u hmem
    obtain rfl : n = 1 := by
      have := hall n hn
      omega
    exact ⟨_, ⟨u, hmem, rfl⟩, u, IsTranslate.refl u, hn⟩

end Rigid

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {F : ℝ → M → M} {L₀ L₁ : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)} {x y : M}
  {b b' : Bool × Bool} {deg : ℝ → M → ℤ}

/-- The degrees of the common points of the suspension. -/
def suspendedDegree (deg : ℝ → M → ℤ) (p : M × PlanePair) : ℤ :=
  open Classical in
  deg (bend p.2) p.1 + (if p.2.1 = leftCorner then 1 else 0) +
    (if p.2.2 = leftCorner then 1 else 0)

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The degrees over the corners. -/
theorem suspendedDegree_corners (deg : ℝ → M → ℤ) (x : M) (b : Bool × Bool) :
    suspendedDegree deg (x, corners b) = deg (bend (corners b)) x + (if b.1 then 0 else 1) +
      (if b.2 then 0 else 1) := by
  have key : ∀ c : Bool, corner c = leftCorner ↔ c = false := fun c =>
    corner_injective.eq_iff (a := c) (b := false)
  unfold suspendedDegree
  simp only [corners, key]
  obtain ⟨c, c'⟩ := b
  cases c <;> cases c' <;> simp

/-- No disc goes back over a plane. -/
theorem IsSuspension.le_of_isDiscBetween (hA : IsSuspension J O A)
    {u : C(closedBall (0 : ℂ) 1, M × PlanePair)}
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x, corners b) (y, corners b') u) :
    b ≤ b' := by
  obtain ⟨-, v₀, v₁, -, h₀, h₁⟩ := hA.exists_prodMk hu
  have key : ∀ {c c' : Bool} {v}, IsDiscBetween realLine unitCircle
      (complexStructurePath (d := 1) puncturedPlane) (corner c) (corner c') v → c ≤ c' := by
    intro c c' v h
    obtain ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩ := disc_corner h
    exacts [le_rfl, Bool.false_le _]
  exact ⟨key h₀, key h₁⟩

/-- No strip goes back over a plane. -/
theorem rigidStrips_eq_empty (hA : IsSuspension J O A) (hb : ¬ b ≤ b') :
    rigidStrips A (restingSet L₀) (movingSet F L₁) (x, corners b) (y, corners b') = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨φ, ⟨u, ⟨-, hw, -, hh⟩, -⟩, -⟩
  exact hb (hA.le_of_isDiscBetween (isDiscBetween_of_isWhitneyDisk hw hh))

/-- A disc of a plane from a corner to itself is constant. -/
theorem disc_corner_self {c : Bool} {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}
    (h : IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane)
      (corner c) (corner c) v) : v = ContinuousMap.const _ (corner c) := by
  obtain ⟨-, h⟩ | ⟨rfl, h, -⟩ := disc_corner h
  exacts [h, (Bool.false_ne_true h).elim]

/-- A disc of a plane between different corners is a translate of the bigon. -/
theorem disc_corner_ne {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}
    (h : IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane)
      (corner false) (corner true) v) : IsTranslate planeBigon v := by
  obtain ⟨h, -⟩ | ⟨-, -, h⟩ := disc_corner h
  exacts [(Bool.false_ne_true h).elim, h]

/-- The points of the fibres under an index of the four blocks. -/
def blockPoint {A B : Set M} : (↥A ⊕ ↥A) ⊕ (↥B ⊕ ↥A) → M :=
  Sum.elim (Sum.elim (↑) (↑)) (Sum.elim (↑) (↑))

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
variable (F L₀ L₁) in
/-- **The common points of the suspension** are those of the fibres over the four corners. -/
def cornersEquiv : (↥(L₀ ∩ F 0 '' L₁) ⊕ ↥(L₀ ∩ F 0 '' L₁)) ⊕ (↥(L₀ ∩ F 1 '' L₁) ⊕
    ↥(L₀ ∩ F 0 '' L₁)) ≃ ↥(restingSet L₀ ∩ movingSet F L₁) :=
  Equiv.ofBijective (fun i => ⟨(blockPoint i, corners (blockCorner i)), by
    rw [restingSet_inter_movingSet]
    refine ⟨blockCorner i, rfl, ?_⟩
    rcases i with ((x | x) | (x | x)) <;>
    · have := x.2
      simp_all [blockPoint, blockCorner, bend_corners]⟩) <| by
    constructor
    · intro i j h
      have h₁ : blockPoint i = blockPoint j := congrArg (fun p => p.1.1) h
      have h₂ : blockCorner i = blockCorner j := Prod.ext
        (corner_injective (congrArg (fun p => p.1.2.1) h))
        (corner_injective (congrArg (fun p => p.1.2.2) h))
      rcases i with ((x | x) | (x | x)) <;> rcases j with ((y | y) | (y | y)) <;>
        simp_all [blockPoint, blockCorner, Subtype.ext_iff]
    · rintro ⟨⟨m, ζ⟩, hp⟩
      obtain ⟨b, hb, hm⟩ := restingSet_inter_movingSet (M := M) ▸ hp
      obtain rfl : ζ = corners b := hb
      obtain ⟨_ | _, _ | _⟩ := b <;> rw [bend_corners] at hm
      · exact ⟨.inl (.inl ⟨m, by simpa using hm⟩), rfl⟩
      · exact ⟨.inl (.inr ⟨m, by simpa using hm⟩), rfl⟩
      · exact ⟨.inr (.inl ⟨m, by simpa using hm⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨m, by simpa using hm⟩), rfl⟩

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- Their degrees. -/
theorem suspendedDegree_cornersEquiv (deg : ℝ → M → ℤ) (i) :
    suspendedDegree deg (cornersEquiv F L₀ L₁ i).1 =
      blockDegree (fun x => deg 0 x.1) (fun x => deg 1 x.1) i := by
  revert i
  rintro ((x | x) | (x | x)) <;> refine (suspendedDegree_corners deg x.1 _).trans ?_ <;>
    simp [bend_corners, blockCorner, blockDegree]
  ring

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The common points at the times zero and one are finite in number if those of the suspension
are. -/
theorem finite_fibres (h : (restingSet L₀ ∩ movingSet F L₁).Finite) :
    Finite ↥(L₀ ∩ F 0 '' L₁) ∧ Finite ↥(L₀ ∩ F 1 '' L₁) := by
  have := h.to_subtype
  have := Finite.of_injective _ (cornersEquiv F L₀ L₁).injective
  have := Finite.sum_right (α := ↥(L₀ ∩ F 0 '' L₁) ⊕ ↥(L₀ ∩ F 0 '' L₁))
    (β := ↥(L₀ ∩ F 1 '' L₁) ⊕ ↥(L₀ ∩ F 0 '' L₁))
  exact ⟨.sum_right ↥(L₀ ∩ F 1 '' L₁), .sum_left ↥(L₀ ∩ F 0 '' L₁)⟩

variable (hA : IsSuspension J O A) (hO : ∀ p ∈ O, p.2 ∉ restRegion)
  (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg))

include hA hi

/-- Rigid strips lower the degree of the suspension by one. -/
theorem suspendedDegree_eq_add_one {p q : M × PlanePair} (hp : p ∈ restingSet L₀ ∩ movingSet F L₁)
    (hq : q ∈ restingSet L₀ ∩ movingSet F L₁)
    (h : (rigidStrips A (restingSet L₀) (movingSet F L₁) p q).ncard ≠ 0) :
    suspendedDegree deg p = suspendedDegree deg q + 1 := by
  obtain ⟨S, hS⟩ := nonempty_of_ncard_ne_zero h
  have := ((mem_rigidStrips_iff hA.isAlmostComplexPath hi hp hq).1 hS).1
  omega

include hO

/-- **Rigid strips over a corner** are those of the fibre. -/
theorem ncard_rigidStrips_same {r : ℝ} (hb : bend (corners b) = r)
    (hr : HasIndices (J r) L₀ (F r '' L₁) (deg r)) (hx : x ∈ L₀ ∩ F r '' L₁)
    (hy : y ∈ L₀ ∩ F r '' L₁) :
    (rigidStrips A (restingSet L₀) (movingSet F L₁) (x, corners b) (y, corners b)).ncard =
      (rigidStrips (J r) L₀ (F r '' L₁) x y).ncard := by
  subst hb
  set g : C(M, M × PlanePair) := (ContinuousMap.id M).prodMk (ContinuousMap.const _ (corners b))
  have hg : Injective fun w : C(closedBall (0 : ℂ) 1, M) => g.comp w := fun w w' h =>
    ContinuousMap.ext fun z => congrArg Prod.fst (ContinuousMap.ext_iff.1 h z)
  have hmem : ∀ {x}, x ∈ L₀ ∩ F (bend (corners b)) '' L₁ →
      (x, corners b) ∈ restingSet L₀ ∩ movingSet F L₁ := fun hx => by
    rw [restingSet_inter_movingSet]
    exact ⟨b, rfl, hx⟩
  have hv : ∀ z, (ContinuousMap.const (closedBall (0 : ℂ) 1) (corners b)) z ∈ restRegion ∧
      bend ((ContinuousMap.const (closedBall (0 : ℂ) 1) (corners b)) z) = bend (corners b) :=
    fun _ => ⟨corners_mem_restRegion b, rfl⟩
  have hdeg : suspendedDegree deg (x, corners b) - suspendedDegree deg (y, corners b) =
      deg (bend (corners b)) x - deg (bend (corners b)) y := by
    rw [suspendedDegree_corners, suspendedDegree_corners]
    ring
  have hJ := hA.isAlmostComplexPath_fibre (corners b)
  have hset : rigidStrips A (restingSet L₀) (movingSet F L₁) (x, corners b) (y, corners b) =
      (fun O => g.comp '' O) '' rigidStrips (J (bend (corners b))) L₀
        (F (bend (corners b)) '' L₁) x y := by
    ext O'
    rw [mem_rigidStrips_iff hA.isAlmostComplexPath hi (hmem hx) (hmem hy), hdeg, mem_image]
    constructor
    · rintro ⟨hxy, u, hu, rfl⟩
      obtain ⟨w, v₀, v₁, rfl, h₀, h₁⟩ := hA.exists_prodMk hu
      obtain rfl := disc_corner_self h₀
      obtain rfl := disc_corner_self h₁
      exact ⟨_, (mem_rigidStrips_iff hJ hr hx hy).2
        ⟨hxy, w, ((hA.isDiscBetween_iff hO hv).1 hu).1, rfl⟩, (setOf_isTranslate_comp g).symm⟩
    · rintro ⟨O, hO', rfl⟩
      obtain ⟨hxy, w, hw, rfl⟩ := (mem_rigidStrips_iff hJ hr hx hy).1 hO'
      exact ⟨hxy, g.comp w, (hA.isDiscBetween_iff hO hv).2 ⟨hw, isDiscBetween_prodMk_iff.2
        ⟨isDiscBetween_const b.1, isDiscBetween_const b.2⟩⟩, (setOf_isTranslate_comp g).symm⟩
  rw [hset, ncard_image_of_injective _ (image_injective.2 hg)]

variable (hlt : ∀ x y u, IsDiscBetween L₀ (F 0 '' L₁) (J 0) x y u → (∃ z z', u z ≠ u z') →
  deg 0 y < deg 0 x)

include hlt

/-- Rigid strips over the translates of one disc of the planes, where nothing moves, are constant
in the fibre. -/
theorem ncard_rigidStrips_over {v : C(closedBall (0 : ℂ) 1, PlanePair)}
    (hv : IsDiscBetween (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle)
      (complexStructurePath (d := 1 + 1) PlanePair) (corners b) (corners b') v)
    (hrest : ∀ z, v z ∈ restRegion ∧ bend (v z) = 0)
    (huniq : ∀ v', IsDiscBetween (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle)
      (complexStructurePath (d := 1 + 1) PlanePair) (corners b) (corners b') v' → IsTranslate v v')
    (hx : x ∈ L₀ ∩ F 0 '' L₁) (hy : y ∈ L₀ ∩ F 0 '' L₁)
    (hdeg : suspendedDegree deg (x, corners b) - suspendedDegree deg (y, corners b') =
      deg 0 x - deg 0 y + 1) [Decidable (x = y)] :
    (rigidStrips A (restingSet L₀) (movingSet F L₁) (x, corners b) (y, corners b')).ncard =
      if x = y then 1 else 0 := by
  have hb : bend (corners b) = 0 := hv.isWhitneyDisk.1 ⟨-Complex.I, by simp⟩ rfl ▸ (hrest _).2
  have hb' : bend (corners b') = 0 := hv.isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl ▸ (hrest _).2
  have hx' : (x, corners b) ∈ restingSet L₀ ∩ movingSet F L₁ := by
    rw [restingSet_inter_movingSet]
    exact ⟨b, rfl, by rwa [hb]⟩
  have hy' : (y, corners b') ∈ restingSet L₀ ∩ movingSet F L₁ := by
    rw [restingSet_inter_movingSet]
    exact ⟨b', rfl, by rwa [hb']⟩
  have hmem := fun O => mem_rigidStrips_iff hA.isAlmostComplexPath hi hx' hy' (O := O)
  have key : ∀ u, deg 0 x = deg 0 y → IsDiscBetween (restingSet L₀) (movingSet F L₁) A
      (x, corners b) (y, corners b') u → x = y ∧
        IsTranslate ((ContinuousMap.const _ x).prodMk v) u := by
    intro u he hu
    obtain ⟨w, v₀, v₁, rfl, h₀, h₁⟩ := hA.exists_prodMk hu
    have ht := huniq _ (isDiscBetween_prodMk_iff.2 ⟨h₀, h₁⟩)
    have hr' : ∀ z, (v₀.prodMk v₁) z ∈ restRegion ∧ bend ((v₀.prodMk v₁) z) = 0 := fun z => by
      obtain ⟨c, hc, h⟩ := ht.exists_eq_comp_diskTranslation
      rw [h]
      exact hrest _
    have hw := ((hA.isDiscBetween_iff hO hr').1 hu).1
    have hcon : ∀ z z', w z = w z' := fun z z' => by
      by_contra hne
      exact (hlt x y w hw ⟨z, z', hne⟩).ne he.symm
    obtain rfl : w = ContinuousMap.const _ x := ContinuousMap.ext fun z =>
      (hcon z ⟨-Complex.I, by simp⟩).trans (hw.isWhitneyDisk.1 _ rfl)
    exact ⟨hw.isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl,
      isTranslate_comp ((ContinuousMap.const _ x).prodMk (ContinuousMap.id _)) ht⟩
  split_ifs with hxy
  · subst hxy
    rw [ncard_eq_one]
    refine ⟨{u | IsTranslate ((ContinuousMap.const _ x).prodMk v) u}, ?_⟩
    ext O'
    rw [hmem, hdeg, mem_singleton_iff]
    constructor
    · rintro ⟨-, u, hu, rfl⟩
      exact (key u rfl hu).2.setOf_eq
    · rintro rfl
      refine ⟨by ring, _, (hA.isDiscBetween_iff hO hrest).2 ⟨?_, hv⟩, rfl⟩
      exact ⟨hx, hx, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩,
        PlaneModel.isHolomorphicDisk_constDisk _ _⟩
  · refine (congrArg ncard (eq_empty_of_forall_notMem fun O' hO' => ?_)).trans (ncard_empty _)
    obtain ⟨h, u, hu, -⟩ := (hmem O').1 hO'
    exact hxy (key u (by omega) hu).1

/-- **Rigid strips over one bigon**, where nothing moves, are constant in the fibre. -/
theorem ncard_rigidStrips_side
    (hb : b = (false, false) ∧ b' = (false, true) ∨ b = (false, true) ∧ b' = (true, true))
    (hx : x ∈ L₀ ∩ F 0 '' L₁) (hy : y ∈ L₀ ∩ F 0 '' L₁) [Decidable (x = y)] :
    (rigidStrips A (restingSet L₀) (movingSet F L₁) (x, corners b) (y, corners b')).ncard =
      if x = y then 1 else 0 := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hb
  · refine ncard_rigidStrips_over hA hO hi hlt (v := (ContinuousMap.const _ (corner false)).prodMk
      planeBigon) (isDiscBetween_prodMk_iff.2 ⟨isDiscBetween_const _, isDiscBetween_planeBigon⟩)
      (fun z => ?_) (fun v' hv' => ?_) hx hy ?_
    · have h : position (corner false) ≤ -1 / 4 := by rw [position_corner]; norm_num
      exact ⟨Or.inl h, bend_eq_zero (Or.inl h)⟩
    · obtain ⟨h₀, h₁⟩ := isDiscBetween_prodMk_iff (w := ContinuousMap.fst.comp v')
        (v := ContinuousMap.snd.comp v') |>.1 hv'
      have h := isTranslate_comp ((ContinuousMap.const _ (corner false)).prodMk
        (ContinuousMap.id _)) (disc_corner_ne h₁)
      have he : v' = (ContinuousMap.fst.comp v').prodMk (ContinuousMap.snd.comp v') := rfl
      rw [he, disc_corner_self h₀]
      exact h
    · rw [suspendedDegree_corners, suspendedDegree_corners, bend_corners, bend_corners]
      simp
      ring
  · refine ncard_rigidStrips_over hA hO hi hlt (v := planeBigon.prodMk
      (ContinuousMap.const _ (corner true))) (isDiscBetween_prodMk_iff.2
        ⟨isDiscBetween_planeBigon, isDiscBetween_const _⟩) (fun z => ?_) (fun v' hv' => ?_) hx hy ?_
    · have h : 1 / 4 ≤ position (corner true) := by rw [position_corner]; norm_num
      exact ⟨Or.inr (Or.inl h), bend_eq_zero (Or.inr h)⟩
    · obtain ⟨h₀, h₁⟩ := isDiscBetween_prodMk_iff (w := ContinuousMap.fst.comp v')
        (v := ContinuousMap.snd.comp v') |>.1 hv'
      have h := isTranslate_comp ((ContinuousMap.id _).prodMk
        (ContinuousMap.const _ (corner true))) (disc_corner_ne h₀)
      have he : v' = (ContinuousMap.fst.comp v').prodMk (ContinuousMap.snd.comp v') := rfl
      rw [he, disc_corner_self h₁]
      exact h
    · rw [suspendedDegree_corners, suspendedDegree_corners, bend_corners, bend_corners]
      simp
      ring

/-- **The blocks of the numbers `c`** of the strips of the suspension, which are zero where there
are none and units where there is one. -/
theorem exists_blocks_of_count {R : Type*} [CommRing R]
    {c : ↥(restingSet L₀ ∩ movingSet F L₁) → ↥(restingSet L₀ ∩ movingSet F L₁) → R}
    (hzero : ∀ p q, (rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard = 0 → c p q = 0)
    (hone : ∀ p q, (rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard = 1 →
      IsUnit (c p q)) [DecidableEq ↥(L₀ ∩ F 0 '' L₁)] :
    (∀ i j, ¬ blockCorner i ≤ blockCorner j →
      c (cornersEquiv F L₀ L₁ i) (cornersEquiv F L₀ L₁ j) = 0) ∧
    (∃ ε : ↥(L₀ ∩ F 0 '' L₁) → Rˣ, ∀ x y, c (cornersEquiv F L₀ L₁ (.inl (.inl x)))
      (cornersEquiv F L₀ L₁ (.inl (.inr y))) = if x = y then (ε x : R) else 0) ∧
    ∃ ε : ↥(L₀ ∩ F 0 '' L₁) → Rˣ, ∀ x y, c (cornersEquiv F L₀ L₁ (.inl (.inr x)))
      (cornersEquiv F L₀ L₁ (.inr (.inr y))) = if x = y then (ε x : R) else 0 := by
  have hside : ∀ {b b' : Bool × Bool}
      {f f' : ↥(L₀ ∩ F 0 '' L₁) → ↥(restingSet L₀ ∩ movingSet F L₁)}
      (_ : ∀ x, (f x).1 = (x.1, corners b)) (_ : ∀ x, (f' x).1 = (x.1, corners b'))
      (_ : b = (false, false) ∧ b' = (false, true) ∨ b = (false, true) ∧ b' = (true, true)),
      ∃ ε : ↥(L₀ ∩ F 0 '' L₁) → Rˣ, ∀ x y, c (f x) (f' y) = if x = y then (ε x : R) else 0 :=
    fun {b b' f f'} hf hf' hb => by
      classical
      have hn := fun x y : ↥(L₀ ∩ F 0 '' L₁) => ncard_rigidStrips_side hA hO hi hlt hb x.2 y.2
      simp only [← hf, ← hf'] at hn
      refine ⟨fun x => (hone (f x) (f' x) ((hn x x).trans (if_pos rfl))).unit, fun x y => ?_⟩
      split_ifs with hxy
      · subst hxy
        rfl
      · exact hzero _ _ ((hn x y).trans (if_neg fun h => hxy (Subtype.ext h)))
  refine ⟨fun i j hij => hzero _ _ ?_, hside (fun _ => rfl) (fun _ => rfl) (.inl ⟨rfl, rfl⟩),
    hside (fun _ => rfl) (fun _ => rfl) (.inr ⟨rfl, rfl⟩)⟩
  rw [show (rigidStrips A (restingSet L₀) (movingSet F L₁) (cornersEquiv F L₀ L₁ i).1
    (cornersEquiv F L₀ L₁ j).1) = ∅ from rigidStrips_eq_empty hA hij, ncard_empty]

/-- **The cohomology at the time zero embeds in that at the time one**, for all numbers `c` of the
strips of the suspension that are zero where there are none and units where there is one. -/
theorem exists_injective_of_countMap {R : Type*} [CommRing R]
    (hfin : (restingSet L₀ ∩ movingSet F L₁).Finite)
    {c : ↥(restingSet L₀ ∩ movingSet F L₁) → ↥(restingSet L₀ ∩ movingSet F L₁) → R}
    (hzero : ∀ p q, (rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard = 0 → c p q = 0)
    (hone : ∀ p q, (rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard = 1 →
      IsUnit (c p q)) (hc : countMap c ∘ₗ countMap c = 0)
    {c₀ : ↥(L₀ ∩ F 0 '' L₁) → ↥(L₀ ∩ F 0 '' L₁) → R}
    {c₁ : ↥(L₀ ∩ F 1 '' L₁) → ↥(L₀ ∩ F 1 '' L₁) → R}
    (h₀ : ∀ x y hx hy, c ⟨(x.1, corners (true, true)), hx⟩ ⟨(y.1, corners (true, true)), hy⟩ =
      c₀ x y)
    (h₁ : ∀ x y hx hy, c ⟨(x.1, corners (true, false)), hx⟩ ⟨(y.1, corners (true, false)), hy⟩ =
      c₁ x y) :
    countMap c₀ ∘ₗ countMap c₀ = 0 ∧ ∀ k,
      ∃ f : gradedCohomology (countMap c₀) (fun i => Finsupp.supported R R {x | deg 0 x.1 = i}) k
        →ₗ[R] gradedCohomology (countMap c₁) (fun i => Finsupp.supported R R {x | deg 1 x.1 = i}) k,
          Injective f := by
  classical
  have := hfin.fintype
  obtain ⟨_, _⟩ := finite_fibres hfin
  have := Fintype.ofFinite ↥(L₀ ∩ F 0 '' L₁)
  have := Fintype.ofFinite ↥(L₀ ∩ F 1 '' L₁)
  obtain ⟨hb, ⟨ε, hε⟩, ε', hε'⟩ := exists_blocks_of_count hA hO hi hlt hzero hone
  rw [countMap_eq_matrixMap, ← matrixMap_mul, LinearEquiv.map_eq_zero_iff] at hc
  have key := exists_injective_of_blocks (cornersEquiv F L₀ L₁) hc (deg := fun x => deg 0 x.1)
    (deg' := fun x => deg 1 x.1) (D := Matrix.of c₀) (D' := Matrix.of c₁) hb (fun i j hij => ?_) hε
    hε' (fun x y => h₀ x y _ _) fun x y => h₁ x y _ _
  · rwa [countMap_eq_matrixMap, countMap_eq_matrixMap, ← matrixMap_mul, LinearEquiv.map_eq_zero_iff]
  · rw [← suspendedDegree_cornersEquiv, ← suspendedDegree_cornersEquiv]
    exact suspendedDegree_eq_add_one hA hi (cornersEquiv F L₀ L₁ i).2 (cornersEquiv F L₀ L₁ j).2
      fun h => hij (hzero _ _ h)

/-- **The Floer cohomology at the time zero embeds in that at the time one**, as the square of the
Floer differential of the suspension is zero. -/
theorem exists_injective_of_suspension (h₀ : HasIndices (J 0) L₀ (F 0 '' L₁) (deg 0))
    (h₁ : HasIndices (J 1) L₀ (F 1 '' L₁) (deg 1)) (hfin : (restingSet L₀ ∩ movingSet F L₁).Finite)
    (hd : discDifferential A (restingSet L₀) (movingSet F L₁) ∘ₗ
      discDifferential A (restingSet L₀) (movingSet F L₁) = 0) (k : ℤ) :
    ∃ f : DiscCohomology (J 0) L₀ (F 0 '' L₁) (deg 0) k →ₗ[ZMod 2]
      DiscCohomology (J 1) L₀ (F 1 '' L₁) (deg 1) k, Injective f :=
  (exists_injective_of_countMap hA hO hi hlt hfin
    (c := fun p q => ((rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard : ZMod 2))
    (fun p q h => by rw [h, Nat.cast_zero]) (fun p q h => by rw [h, Nat.cast_one]; exact isUnit_one)
    hd (fun x y _ _ => congrArg Nat.cast
      (ncard_rigidStrips_same hA hO hi (by simp [bend_corners]) h₀ x.2 y.2))
    fun x y _ _ => congrArg Nat.cast
      (ncard_rigidStrips_same hA hO hi (by simp [bend_corners]) h₁ x.2 y.2)).2 k

end SeidelSmith
