/-
The surfaces of a solution from tubes of curves on a Seifert surface.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.DiscSurface
import Canon.Lemmas.Knot.HalfSolvable.Slice.Pieces
import Canon.Lemmas.Knot.HalfSolvable.Slice.SpanPush
import Canon.Lemmas.Knot.SeifertDiscParam

/-!
# The surfaces in `B⁴ ∪ (H × S¹)`

Let `B⁴` and `H × S¹` be glued along a band `carrier g × [-1, 1]` on the sphere.  Tubes that are, in
the band, meridian bands times intervals, with parallels that do not link, bound surfaces pushed
into the ball.  With the meridian discs they give framed surfaces, which are duals of the tori over
the cores.  If the curves do not link one another, the surfaces may be taken disjoint.

## Main results

* `Knot.HalfSolvable.exists_surfaces_of_tubes`: the surfaces.
-/

open Set Metric Topology Surface.StandardSolid
open scoped Manifold

noncomputable section

namespace Knot.HalfSolvable

open CappedTube (Sphere₃)
open SliceBoundary (arcPoint)

/-- **The surfaces from tubes.**  The pushed Seifert surfaces of the curves, capped by the
meridian discs, are framed surfaces of every depth and duals of the tori over the cores; if the
tubes are disjoint and the curves do not link, they are disjoint. -/
theorem exists_surfaces_of_tubes {g : ℕ} {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L}
    (β : C(Surface.StandardCut.carrier g × ℝ, T.exterior)) {W : Type*} [TopologicalSpace W]
    [T2Space W] {j : (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) → W} (hj : IsClosedEmbedding j)
    {j₂ : Manifold3.smoothHandlebody g × Circle → W} (hj₂ : IsClosedEmbedding j₂)
    (hcov : range j ∪ range j₂ = univ)
    (hmeet : ∀ x y, j x = j₂ y →
      ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 ∧ (y.1 : EuclideanSpace ℝ (Fin 3)) ∈ Surface.standard g)
    (hglue : ∀ (a : Surface.StandardCut.carrier g) (s : ℝ), |s| ≤ 1 →
      j ⟨(β (a, s)).1, sphere_subset_closedBall (β (a, s)).1.2⟩ =
        j₂ (⟨a, Surface.StandardSolid.standard_subset_solid g a.2.1⟩, arcPoint s))
    (K : Fin g → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Tk : ∀ k, Tube (K k))
    (hpar : ∀ k, linkingIntegral (K k 0) (fun t => Tk k 0 (t, 1)) = 0)
    (w : ∀ _ : Fin g, ℝ → Ioo (-bandWidth g) (bandWidth g))
    (hw : ∀ k, IsOpenEmbedding (w k)) (hw₀ : ∀ k, (w k 0 : ℝ) = 0)
    (σ : Fin g → ℝ → Ioo (-1 : ℝ) 1) (hσ : ∀ k, IsOpenEmbedding (σ k))
    (hσ₀ : ∀ k, (σ k 0 : ℝ) = 0)
    (htube : ∀ k t (z : ℂ), stereoInv (Tk k 0 (t, z)) =
      (β (⟨meridianPoint k t (w k z.re), meridianPoint_mem k t (abs_lt.2 (w k z.re).2).le⟩,
        σ k z.im)).1) :
    ∃ S C : Fin g → Set W,
      (∀ k n, TopManifold.IsFramedDerivedSurface n (S k)) ∧
      (∀ k, TopManifold.IsFramedDerivedSurface 0 (C k)) ∧
      (∀ k, TopManifold.MeetOnceTransversely (S k) (C k)) ∧
      (∀ k l, k ≠ l → Disjoint (S k) (C l) ∧ Disjoint (C k) (C l)) ∧
      ((∀ k l, k ≠ l → Disjoint (Tk k).closedTube (Tk l).closedTube ∧
        linkingIntegral (K k 0) (K l 0) = 0) → ∀ k l, k ≠ l → Disjoint (S k) (S l)) := by
  -- the pushed surfaces
  obtain ⟨c, S, Γ, hc, hS, hΓo, hΓn, hΓb, hΓd⟩ : ∃ (c : Fin g → ℝ)
      (S : Fin g → Set (EuclideanSpace ℝ (Fin 3)))
      (Γ : ∀ k, C(↥(S k) × (ℝ × ℝ), closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ k, 0 < c k) ∧
      (∀ k, IsCompact (S k) ∧ IsSeifertSurface (K k) (S k) ∧ (K k).carrier ⊆ S k) ∧
      (∀ k, IsOpenEmbedding (Γ k)) ∧
      (∀ k q, ‖(Γ k q : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔
        (q.1 : EuclideanSpace ℝ (Fin 3)) ∈ (K k).carrier) ∧
      (∀ k q t, (q.1 : EuclideanSpace ℝ (Fin 3)) = K k 0 t →
        (Γ k q : EuclideanSpace ℝ (Fin 4)) = stereoInv (Tk k 0 (t,
          ((c k * (q.2.1 / (1 + |q.2.1|)) : ℝ) : ℂ) +
            ((c k * (q.2.2 / (1 + |q.2.2|)) : ℝ) : ℂ) * Complex.I))) ∧
      ((∀ k l, k ≠ l → Disjoint (Tk k).closedTube (Tk l).closedTube ∧
        linkingIntegral (K k 0) (K l 0) = 0) →
          ∀ k l, k ≠ l → Disjoint (range (Γ k)) (range (Γ l))) := by
    by_cases h : ∀ k l, k ≠ l → Disjoint (Tk k).closedTube (Tk l).closedTube ∧
        linkingIntegral (K k 0) (K l 0) = 0
    · obtain ⟨c, hc, -, -, S, hS, Γ, hΓo, hΓn, hΓb, hΓd⟩ := exists_disjoint_pushes_of_unlinked K Tk
        (fun k l hkl => (h k l hkl).1) hpar (fun k l hkl => (h k l hkl.ne).2) 1 one_pos
      exact ⟨fun _ => c, S, Γ, fun _ => hc, hS, hΓo, hΓn, hΓb, fun _ => hΓd⟩
    · choose c hc _ _ S hS Γ hΓo hΓn hΓb hΓd using fun k => exists_disjoint_pushes_of_unlinked
        (g := 1) (fun _ => K k) (fun _ => Tk k) (fun i i' hi => absurd (Subsingleton.elim i i') hi)
        (fun _ => hpar k) (fun i i' hi => absurd (Subsingleton.elim i i') hi.ne) 1 one_pos
      exact ⟨c, fun k => S k 0, fun k => Γ k 0, hc, fun k => hS k 0, fun k => hΓo k 0,
        fun k => hΓn k 0, fun k => hΓb k 0, fun h' => absurd h' h⟩
  choose h hType using fun k => (hS k).2.1.1
  have hcar : ∀ k x, x ∈ (K k).carrier ↔ ∃ t, K k 0 t = x := fun k x => by simp [Link.carrier]
  -- the boundary circle
  let a : ∀ k, Circle → ↥(S k) := fun k z =>
    ⟨Tk k 0 (Complex.arg (z : ℂ), 0), (hS k).2.2
      ((hcar k _).2 ⟨_, ((Tk k).core 0 (Complex.arg (z : ℂ))).symm⟩)⟩
  have hac : ∀ k, Continuous (a k) := fun k =>
    ((Tk k).isOpenEmbedding_apply_arg.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
  have hai : ∀ k, Function.Injective (a k) := fun k z z' e => by
    have := (Tk k).isOpenEmbedding_apply_arg.injective
      (a₁ := (z, (0 : ℂ))) (a₂ := (z', (0 : ℂ))) (congrArg Subtype.val e)
    exact congrArg Prod.fst this
  have harange : ∀ k (p : ↥(S k)), (p : EuclideanSpace ℝ (Fin 3)) ∈ (K k).carrier →
      p ∈ range (a k) := by
    intro k p hp
    rw [← (Tk k).image_apply_arg_core] at hp
    obtain ⟨⟨z, v⟩, hv, hzv⟩ := hp
    refine ⟨z, Subtype.ext ?_⟩
    rw [← hzv, show v = 0 from hv]
  have hacar : ∀ k z, (a k z : EuclideanSpace ℝ (Fin 3)) ∈ (K k).carrier := fun k z =>
    (hcar k _).2 ⟨_, ((Tk k).core 0 (Complex.arg (z : ℂ))).symm⟩
  have hab : ∀ k z, ¬ Surface.IsPlanarAt (a k z) := fun k z =>
    IsSurfaceWithEdgeAt.not_isPlanarAt ((hS k).2.1.2.2 _ (hacar k z)) (hacar k z)
  -- the coordinates of the plane
  let e2 : (EuclideanSpace ℝ (Fin 2)) ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  have he2 : e2 0 = (0, 0) := by simp [e2, EuclideanSpace.equiv]
  let q : Fin g → (EuclideanSpace ℝ (Fin 2)) → Ioo (-bandWidth g) (bandWidth g) × ℝ := fun k v =>
    (w k (BentPush.shrink (c k) (e2 v).1), (σ k (BentPush.shrink (c k) (e2 v).2) : ℝ))
  have hq : ∀ k, IsOpenEmbedding (q k) := fun k =>
    (((hw k).comp (BentPush.isOpenEmbedding_shrink (hc k))).prodMap
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        ((hσ k).comp (BentPush.isOpenEmbedding_shrink (hc k))))).comp e2.isOpenEmbedding
  have hshrink : ∀ k, BentPush.shrink (c k) 0 = 0 := fun k => by
    simp [BentPush.shrink, BentPush.coe_squash]
  let Γ' : ∀ k, ↥(S k) × EuclideanSpace ℝ (Fin 2) →
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun k p => Γ k (p.1, e2 p.2)
  have hΓ' : ∀ k, IsOpenEmbedding (Γ' k) := fun k =>
    (hΓo k).comp ((Homeomorph.refl _).prodCongr e2).isOpenEmbedding
  refine Exists.imp (fun L => Exists.imp fun C ⟨hL, hC, hLC, hd, hLL⟩ =>
      ⟨hL, hC, hLC, hd, fun h k l hkl => hLL k l hkl ?_⟩)
    (exists_framedSurfaces hj hj₂ hcov (fun x hx hx' => ?_) hType hac hai hab hΓ'
      (fun k p v hv => ?_) hq (fun k => ?_) (fun k => ?_) fun k z v => ?_)
  · obtain ⟨y, hy⟩ := hx
    have hstd := (hmeet y x hy).2
    have h0 : Surface.StandardModel.defect g (x.1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rwa [show Surface.standard g = {q | Surface.StandardModel.defect g q = 0} from
        Surface.StandardModel.carrier_eq_zeroSet g] at hstd
    change (x.1 : EuclideanSpace ℝ (Fin 3)) ∈ interior (Manifold3.smoothHandlebody g) at hx'
    rw [Manifold3.interior_smoothHandlebody] at hx'
    exact absurd h0 (ne_of_lt hx')
  · obtain ⟨y, hy⟩ := hv
    exact harange k p ((hΓn k (p, e2 v)).1 (hmeet _ _ hy.symm).1)
  · change (w k (BentPush.shrink (c k) (e2 0).1) : ℝ) = 0
    rw [he2, hshrink, hw₀]
  · change (σ k (BentPush.shrink (c k) (e2 0).2) : ℝ) = 0
    rw [he2, hshrink, hσ₀]
  · -- on the circle the pushed tube is the given tube
    set z' : ℂ := ((BentPush.shrink (c k) (e2 v).1 : ℝ) : ℂ) +
      ((BentPush.shrink (c k) (e2 v).2 : ℝ) : ℂ) * Complex.I with hz'
    have hre : z'.re = BentPush.shrink (c k) (e2 v).1 := by simp [hz']
    have him : z'.im = BentPush.shrink (c k) (e2 v).2 := by simp [hz']
    have hΓeq : (Γ' k (a k z, v) : EuclideanSpace ℝ (Fin 4)) =
        stereoInv (Tk k 0 (Complex.arg (z : ℂ), z')) := by
      rw [hz']
      simp only [BentPush.shrink, BentPush.coe_squash]
      exact hΓb k (a k z, e2 v) _ ((Tk k).core 0 (Complex.arg (z : ℂ)))
    have hmer := htube k (Complex.arg (z : ℂ)) z'
    set A : Surface.StandardCut.carrier g := ⟨meridianPoint k (Complex.arg (z : ℂ)) (w k z'.re),
      meridianPoint_mem k _ (abs_lt.2 (w k z'.re).2).le⟩ with hA
    have hs : |((σ k z'.im : ℝ))| ≤ 1 := (abs_lt.2 (σ k z'.im).2).le
    have hball : Γ' k (a k z, v) =
        (⟨(β (A, (σ k z'.im : ℝ))).1, sphere_subset_closedBall (β (A, _)).1.2⟩ :
          closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Subtype.ext (hΓeq.trans (congrArg Subtype.val hmer))
    rw [hball, hglue A _ hs]
    refine congrArg j₂ (Prod.ext (Subtype.ext ?_) ?_)
    · change meridianPoint k (Complex.arg (z : ℂ)) (w k z'.re) = _
      rw [meridianPoint, Circle.exp_arg, hre]
    · change arcPoint (σ k z'.im) = arcPoint (σ k (BentPush.shrink (c k) (e2 v).2))
      rw [him]
  · rw [Set.disjoint_left]
    rintro y ⟨p, rfl⟩ ⟨p', hp'⟩
    exact Set.disjoint_left.1 (hΓd h k l hkl) (mem_range_self (p.1, e2 p.2)) ⟨_, hp'⟩

end Knot.HalfSolvable
