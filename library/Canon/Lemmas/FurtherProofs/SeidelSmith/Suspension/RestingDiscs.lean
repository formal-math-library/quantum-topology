/-
Discs of the suspension over pairs of points near which nothing moves.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Bend
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedDiscs

/-!
# Discs where nothing moves

A disc of the suspension between common points of the two subsets has in each plane a constant or a
translate of the bigon.  When its part in the planes stays where nothing moves, the disc is a pair
of a disc of the fibre and this part.

## Main results

* `SeidelSmith.restingSet_inter_movingSet`: the common points lie over the corners.
* `SeidelSmith.disc_corner`: the discs of a plane between corners.
* `SeidelSmith.IsSheared.isAlmostComplexPath_fibre`: the structures of the fibres.
* `SeidelSmith.IsSheared.isHolomorphicDisk_iff`: discs where the structures are products.
* `SeidelSmith.IsSuspension.isDiscBetween_iff`: discs where nothing moves.
-/

open Set Metric HeegaardFloer Function
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The corners -/

/-- The time of the motion over the corners. -/
theorem bend_corners (b : Bool × Bool) : bend (corners b) = if b = (true, false) then 1 else 0 :=
  (eventually_bend_eq b).self_of_nhds

/-- Nothing moves near the corners. -/
theorem corners_mem_restRegion (b : Bool × Bool) : corners b ∈ restRegion := by
  obtain ⟨b, b'⟩ := b
  simp only [restRegion, corners, mem_ofPred_eq, position_corner]
  cases b <;> cases b' <;> norm_num

/-- The corners of a plane are the common points of the axis and the circle. -/
theorem corner_mem (b : Bool) : corner b ∈ realLine ∩ unitCircle := by
  rw [realLine_inter_unitCircle]
  cases b
  exacts [Or.inl rfl, Or.inr rfl]

/-- The two corners of a plane are different. -/
theorem corner_injective : Injective corner := fun b b' h => by
  have h' := congrArg position h
  rw [position_corner, position_corner] at h'
  cases b <;> cases b' <;> first | rfl | norm_num at h'

/-- The common points of the subsets of the suspension lie over the corners. -/
theorem restingSet_inter_movingSet {M : Type*} {F : ℝ → M → M} {L₀ L₁ : Set M} :
    restingSet L₀ ∩ movingSet F L₁ =
      {p | ∃ b, p.2 = corners b ∧ p.1 ∈ L₀ ∩ F (bend (corners b)) '' L₁} := by
  ext ⟨m, ζ⟩
  have key : ∀ ζ : puncturedPlane, ζ ∈ realLine → ζ ∈ unitCircle → ∃ b, ζ = corner b := by
    intro ζ h h'
    have h2 : ζ ∈ ({leftCorner, rightCorner} : Set _) := realLine_inter_unitCircle ▸ ⟨h, h'⟩
    obtain rfl | rfl := h2
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  constructor
  · rintro ⟨⟨hm, h1, h2⟩, h1', h2', hm'⟩
    obtain ⟨b, hb⟩ := key _ h1 h1'
    obtain ⟨b', hb'⟩ := key _ h2 h2'
    have hζ : ζ = corners (b, b') := Prod.ext hb hb'
    exact ⟨(b, b'), hζ, hm, by rwa [← hζ]⟩
  · rintro ⟨b, hζ, hm, hm'⟩
    obtain rfl : ζ = corners b := hζ
    exact ⟨⟨hm, (corner_mem b.1).1, (corner_mem b.2).1⟩, (corner_mem b.1).2, (corner_mem b.2).2,
      hm'⟩

/-! ### Discs of one plane -/

/-- Constants at the corners are discs of the plane. -/
theorem isDiscBetween_const (b : Bool) : IsDiscBetween realLine unitCircle
    (complexStructurePath (d := 1) puncturedPlane) (corner b) (corner b)
      (ContinuousMap.const _ (corner b)) :=
  ⟨corner_mem b, corner_mem b, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => (corner_mem b).1,
    fun _ _ _ => (corner_mem b).2⟩, PlaneModel.isHolomorphicDisk_constDisk _ _⟩

/-- The bigon is a disc of the plane. -/
theorem isDiscBetween_planeBigon : IsDiscBetween realLine unitCircle
    (complexStructurePath (d := 1) puncturedPlane) (corner false) (corner true) planeBigon :=
  ⟨corner_mem _, corner_mem _, isWhitneyDisk_planeBigon, isHolomorphicDisk_planeBigon⟩

/-- **The discs of one plane between corners** are constants and translates of the bigon. -/
theorem disc_corner {b b' : Bool} {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}
    (h : IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane)
      (corner b) (corner b') v) :
    (b = b' ∧ v = ContinuousMap.const _ (corner b)) ∨
      (b = false ∧ b' = true ∧ IsTranslate planeBigon v) := by
  obtain ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ :=
    strips_plane h.left_mem h.right_mem h.isWhitneyDisk h.isHolomorphicDisk
  · exact Or.inl ⟨corner_injective h1, ContinuousMap.ext h2⟩
  · exact Or.inr ⟨corner_injective h1, corner_injective h2, h3⟩

/-! ### Fibres of sheared structures -/

namespace IsSheared

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × B)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} (hA : IsSheared J O A)

include hA

/-- The fibres carry smooth paths of almost complex structures. -/
theorem isAlmostComplexPath_fibre (ζ : B) : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J ζ) := by
  have hflat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M) (a : Fin d → ℂ),
      (A s (p, ζ) (joinEquiv d n (a, 0)) : Fin (d + n) → ℂ) = joinEquiv d n (J ζ s p a, 0) :=
    fun s hs p a => by
      obtain ⟨b, hb⟩ := hA.exists_shear s hs (p, ζ)
      rw [hb]
      refine (shearedMap_joinEquiv _ _ _ _).trans ?_
      rw [map_zero, add_zero, smul_zero]
      rfl
  have hneg : ∀ a : Fin d → ℂ, -joinEquiv d n (a, 0) = joinEquiv d n (-a, 0) :=
    fun a => by rw [← map_neg, Prod.neg_mk, neg_zero]
  refine ⟨fun s hs p a => ?_, ?_⟩
  · exact congrArg Prod.fst ((joinEquiv d n).injective ((hflat s hs p _).symm.trans
      ((congrArg _ (hflat s hs p a).symm).trans ((hA.isAlmostComplexPath.1 s hs (p, ζ) _).trans
        (hneg a)))))
  · have hi : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) ∞ fun p : M => (p, ζ) :=
      contMDiff_toJoined.comp (contMDiff_id.prodMk contMDiff_const)
    have hp : ContMDiff 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (Prod.fst : M × B → M) :=
      contMDiff_fst.comp contMDiff_ofJoined
    have hid : ∀ (p : M) (a : Fin d → ℂ), (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ)
        (fun p : M => (p, ζ)) p a : Fin (d + n) → ℂ) = joinEquiv d n (a, 0) :=
      fun p a => by
        have h := (hasMFDerivAt_toJoined (d := d) (n := n) (p, ζ)).comp p
          ((hasMFDerivAt_id (I := 𝓘(ℝ, Fin d → ℂ)) p).prodMk
            (hasMFDerivAt_const (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin n → ℂ)) ζ p))
        exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] Fin (d + n) → ℂ => L a) h.mfderiv
    have hpd : ∀ (q : M × B) (a : Fin d → ℂ) (t : Fin n → ℂ),
        (mfderiv 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin d → ℂ) (Prod.fst : M × B → M) q
          (joinEquiv d n (a, t)) : Fin d → ℂ) = a := fun q a t =>
      (congrArg (fun L : (Fin (d + n) → ℂ) →L[ℝ] Fin d → ℂ =>
        L (joinEquiv d n (a, t))) (hasMFDerivAt_joinFst q).mfderiv).trans
          (congrArg Prod.fst ((joinEquiv d n).symm_apply_apply (a, t)))
    have hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + n) → ℂ).tangent) ∞ (Prod.map (id : ℝ → ℝ)
          (tangentMap 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) fun p : M => (p, ζ))) :=
      contMDiff_id.prodMap (hi.contMDiff_tangentMap le_rfl)
    refine ((hp.contMDiff_tangentMap le_rfl).comp_contMDiffOn
      (hA.isAlmostComplexPath.2.comp (s := Icc (0 : ℝ) 1 ×ˢ univ) hT.contMDiffOn
        fun a ha => ⟨ha.1, mem_univ _⟩)).congr fun a ha => ?_
    obtain ⟨s, p, a⟩ := a
    have h1 : (A s (p, ζ) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ)
        (fun p : M => (p, ζ)) p a) : Fin (d + n) → ℂ) = joinEquiv d n (J ζ s p a, 0) :=
      (congrArg (A s (p, ζ)) (hid p a)).trans (hflat s ha.1 p a)
    exact congrArg (fun b : Fin d → ℂ => (⟨p, b⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M))
      ((congrArg _ h1).trans (hpd (p, ζ) _ 0)).symm

/-- Where the structures are products with one structure of the fibres, a disc is holomorphic when
its parts in the fibre and in the base are. -/
theorem isHolomorphicDisk_iff {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {w : C(closedBall (0 : ℂ) 1, M)} {v : C(closedBall (0 : ℂ) 1, B)}
    (hv : ∀ z, (w z, v z) ∉ O ∧ J (v z) = K) :
    IsHolomorphicDisk 𝓘(ℝ, Fin (d + n) → ℂ) A (w.prodMk v) ↔
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) K w ∧
        IsHolomorphicDisk 𝓘(ℝ, Fin n → ℂ) (complexStructurePath B) v := by
  have hvz : ∀ z, (diskExtension w z, diskExtension v z) ∉ O ∧ J (diskExtension v z) = K :=
    fun z => by
      unfold diskExtension
      split_ifs
      exacts [hv _, hv _]
  have key : ∀ z ∈ ball (0 : ℂ) 1, ∀ (a : Fin d → ℂ) (t : Fin n → ℂ),
      A (stripCoordinate z) (diskExtension w z, diskExtension v z) (joinEquiv d n (a, t)) =
        joinEquiv d n (K (stripCoordinate z) (diskExtension w z) a, Complex.I • t) := by
    intro z hz a t
    rw [hA.eq_product _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ (hvz z).1]
    refine (shearedMap_joinEquiv _ _ _ _).trans ?_
    rw [zero_apply, add_zero, (hvz z).2]
    rfl
  rw [isHolomorphicDisk_joined_iff]
  constructor
  · rintro ⟨h1, h2, h⟩
    have h' := fun z hz => (joinEquiv d n).injective ((h z hz).trans (key z hz _ _))
    exact ⟨⟨h1, fun z hz => congrArg Prod.fst (h' z hz)⟩, h2,
      fun z hz => congrArg Prod.snd (h' z hz)⟩
  · rintro ⟨⟨h1, h⟩, h2, h'⟩
    exact ⟨h1, h2, fun z hz => (congrArg (joinEquiv d n)
      (Prod.ext (h z hz) (h' z hz))).trans (key z hz _ _).symm⟩

end IsSheared

/-! ### Discs of the suspension -/

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {F : ℝ → M → M} {L₀ L₁ : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)} {r : ℝ} {x y : M}
  {ζ ζ' : PlanePair} {w : C(closedBall (0 : ℂ) 1, M)} {v : C(closedBall (0 : ℂ) 1, PlanePair)}

namespace IsSuspension

variable (hA : IsSuspension J O A)

include hA

/-- **Where nothing moves**, a disc of the suspension is a pair of a disc of the fibre and a disc of
the planes. -/
theorem isDiscBetween_iff (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hv : ∀ z, v z ∈ restRegion ∧ bend (v z) = r) :
    IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x, ζ) (y, ζ') (w.prodMk v) ↔
      IsDiscBetween L₀ (F r '' L₁) (J r) x y w ∧
        IsDiscBetween (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle)
          (complexStructurePath (d := 1 + 1) PlanePair) ζ ζ' v := by
  have hh := hA.isHolomorphicDisk_iff (K := J r) (w := w) fun z =>
    ⟨fun h => hO _ h (hv z).1, congrArg J (hv z).2⟩
  constructor
  · rintro ⟨hx, hy, ⟨h1, h2, h3, h4⟩, hu⟩
    obtain ⟨hw, hv'⟩ := hh.1 hu
    have hl : v ⟨-Complex.I, by simp⟩ = ζ := congrArg Prod.snd (h1 _ rfl)
    have hr : v ⟨Complex.I, by simp⟩ = ζ' := congrArg Prod.snd (h2 _ rfl)
    have hζ : bend ζ = r := hl ▸ (hv _).2
    have hζ' : bend ζ' = r := hr ▸ (hv _).2
    exact ⟨⟨⟨hx.1.1, hζ ▸ hx.2.2.2⟩, ⟨hy.1.1, hζ' ▸ hy.2.2.2⟩,
        ⟨fun z hz => congrArg Prod.fst (h1 z hz), fun z hz => congrArg Prod.fst (h2 z hz),
          fun z hz hz' => (h3 z hz hz').1, fun z hz hz' => (hv z).2 ▸ (h4 z hz hz').2.2⟩, hw⟩,
      ⟨⟨hx.1.2, hx.2.1, hx.2.2.1⟩, ⟨hy.1.2, hy.2.1, hy.2.2.1⟩,
        ⟨fun z hz => congrArg Prod.snd (h1 z hz), fun z hz => congrArg Prod.snd (h2 z hz),
          fun z hz hz' => (h3 z hz hz').2,
          fun z hz hz' => ⟨(h4 z hz hz').1, (h4 z hz hz').2.1⟩⟩, hv'⟩⟩
  · rintro ⟨⟨hx, hy, ⟨h1, h2, h3, h4⟩, hw⟩, hx', hy', ⟨h1', h2', h3', h4'⟩, hv'⟩
    have hζ : bend ζ = r := h1' ⟨-Complex.I, by simp⟩ rfl ▸ (hv _).2
    have hζ' : bend ζ' = r := h2' ⟨Complex.I, by simp⟩ rfl ▸ (hv _).2
    exact ⟨⟨⟨hx.1, hx'.1⟩, hx'.2.1, hx'.2.2, hζ.symm ▸ hx.2⟩,
      ⟨⟨hy.1, hy'.1⟩, hy'.2.1, hy'.2.2, hζ'.symm ▸ hy.2⟩,
      ⟨fun z hz => Prod.ext (h1 z hz) (h1' z hz), fun z hz => Prod.ext (h2 z hz) (h2' z hz),
        fun z hz hz' => ⟨h3 z hz hz', h3' z hz hz'⟩,
        fun z hz hz' => ⟨(h4' z hz hz').1, (h4' z hz hz').2, (hv z).2.symm ▸ h4 z hz hz'⟩⟩,
      hh.2 ⟨hw, hv'⟩⟩

/-- The parts of a disc of the suspension in the fibre and in the two planes. -/
theorem exists_prodMk {u : C(closedBall (0 : ℂ) 1, M × PlanePair)}
    (h : IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x, ζ) (y, ζ') u) :
    ∃ (w : C(closedBall (0 : ℂ) 1, M)) (v₀ v₁ : C(closedBall (0 : ℂ) 1, puncturedPlane)),
      u = w.prodMk (v₀.prodMk v₁) ∧
      IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane)
        ζ.1 ζ'.1 v₀ ∧
      IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane)
        ζ.2 ζ'.2 v₁ := by
  obtain ⟨hx, hy, hw, hh⟩ := h
  obtain ⟨hw₀, hw₁⟩ := isWhitneyDisk_planes hw
  obtain ⟨hh₀, hh₁⟩ := hA.isHolomorphicDisk_planes hh
  exact ⟨fibrePart u, planeFst u, planeSnd u, rfl,
    ⟨⟨hx.1.2.1, hx.2.1⟩, ⟨hy.1.2.1, hy.2.1⟩, hw₀, hh₀⟩,
    ⟨⟨hx.1.2.2, hx.2.2.1⟩, ⟨hy.1.2.2, hy.2.2.1⟩, hw₁, hh₁⟩⟩

end IsSuspension

end SeidelSmith
