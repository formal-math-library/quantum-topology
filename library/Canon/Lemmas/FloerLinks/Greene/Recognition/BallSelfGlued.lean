/-
A ball with two discs of its boundary glued to one another, inside an oriented three-manifold.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Pairs
import Canon.Lemmas.FloerLinks.Greene.Recognition.GluedCylinder
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoDiscsBand
import Canon.Lemmas.NormalSurfaces.BallCells.Extension

/-!
# A self-glued ball is a solid torus

The two discs are the ends of a cylinder: the sphere outside them is a band, and a homeomorphism
of boundary spheres extends over balls.

## Main results

* `FloerLinks.Greene.exists_solidTorus_of_ball_selfGlued`: the solid torus, and its boundary.
-/

open Set Metric Topology TopManifold BallCut
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed unit disc. -/
private abbrev D : Type := closedBall (0 : ℂ) 1

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- **A ball with two boundary discs glued is a solid torus** if it lies in an oriented
three-manifold; its boundary is the image of the sphere outside the two open discs. -/
theorem exists_solidTorus_of_ball_selfGlued (μ : ROrientation ℤ 3 X) {Φ : E3 → X}
    (hΦ : ContinuousOn Φ (closedBall 0 1)) {q : Bool → D → E3}
    (hq : ∀ b, IsEmbedding (q b)) (hqS : ∀ b z, q b z ∈ sphere (0 : E3) 1)
    (hqd : Disjoint (range (q true)) (range (q false)))
    (hglue : ∀ z, Φ (q true z) = Φ (q false z))
    (honly : ∀ x ∈ closedBall (0 : E3) 1, ∀ y ∈ closedBall (0 : E3) 1, Φ x = Φ y →
      x = y ∨ ∃ b z, x = q b z ∧ y = q (!b) z) :
    ∃ j : D × Circle → X, IsClosedEmbedding j ∧ range j = Φ '' closedBall 0 1 ∧
      j '' {p | ‖(p.1 : ℂ)‖ = 1} =
        Φ '' (sphere 0 1 \ ⋃ b, q b '' {z | ‖(z : ℂ)‖ < 1}) := by
  classical
  let Q : Bool → D → Port.Sphere2 := fun b z => ⟨q b z, hqS b z⟩
  have hQc : ∀ b, Continuous (Q b) := fun b => (hq b).continuous.subtype_mk _
  have hQi : ∀ b, Function.Injective (Q b) := fun b x y h =>
    (hq b).injective (congrArg Subtype.val h)
  obtain ⟨ψ, L, hLc, hLi, hL0, hL1, hLr⟩ := exists_band_between_discs (hQc true) (hQi true)
    (hQc false) (hQi false) (disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ => hqd.le_bot
      ⟨⟨x, congrArg Subtype.val hx⟩, ⟨y, congrArg Subtype.val hy⟩⟩)
  have hψ : ∀ z : D, ‖(ψ z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := fun z =>
    ⟨fun h => by
      rw [← ψ.symm_apply_apply z]
      exact Homeomorph.norm_apply_closedBall_eq_one ψ.symm _ h,
      Homeomorph.norm_apply_closedBall_eq_one ψ z⟩
  -- the band, as a set
  have hband : ∀ y : E3, (∃ p, (L p : E3) = y) ↔
      y ∈ sphere (0 : E3) 1 \ ⋃ b, q b '' {z | ‖(z : ℂ)‖ < 1} := fun y => by
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨(L p).2, fun h => ?_⟩
      obtain ⟨b, z, hz, hzy⟩ := mem_iUnion.1 h
      have h' : L p ∈ (Q true '' {z | ‖(z : ℂ)‖ < 1} ∪ Q false '' {z | ‖(z : ℂ)‖ < 1})ᶜ :=
        hLr.subset (mem_range_self p)
      cases b
      exacts [h' (Or.inr ⟨z, hz, Subtype.ext hzy⟩), h' (Or.inl ⟨z, hz, Subtype.ext hzy⟩)]
    · rintro ⟨hy, hy'⟩
      obtain ⟨p, hp⟩ := hLr.superset (show (⟨y, hy⟩ : Port.Sphere2) ∈
          (Q true '' {z | ‖(z : ℂ)‖ < 1} ∪ Q false '' {z | ‖(z : ℂ)‖ < 1})ᶜ from fun h => by
        rcases h with ⟨z, hz, h⟩ | ⟨z, hz, h⟩
        · exact hy' (mem_iUnion.2 ⟨true, z, hz, congrArg Subtype.val h⟩)
        · exact hy' (mem_iUnion.2 ⟨false, z, hz, congrArg Subtype.val h⟩))
      exact ⟨p, congrArg Subtype.val hp⟩
  -- the boundary of the cylinder onto the sphere
  set B : Set (D × I) := {a | a.2 = 0 ∨ a.2 = 1 ∨ ‖(a.1 : ℂ)‖ = 1} with hB
  let ang : D → Circle := fun x =>
    if h : ‖(x : ℂ)‖ = 1 then ⟨(x : ℂ), mem_sphere_zero_iff_norm.2 h⟩ else 1
  have hang : ∀ ζ, ang (rimPoint ζ) = ζ := fun ζ => dif_pos (Circle.norm_coe ζ)
  let f : D × I → E3 := fun a =>
    if a.2 = 0 then q true a.1 else if a.2 = 1 then q false (ψ a.1) else L (ang a.1, a.2)
  have hf0 : ∀ x, f (x, 0) = q true x := fun x => if_pos rfl
  have hf1 : ∀ x, f (x, 1) = q false (ψ x) := fun x => by simp [f]
  have hfL : ∀ ζ t, f (rimPoint ζ, t) = L (ζ, t) := fun ζ t => by
    by_cases h0 : t = 0
    · rw [h0, hf0, hL0]
    by_cases h1 : t = 1
    · rw [h1, hf1, hL1]
    simp [f, h0, h1, hang]
  have hBc : B = {a | a.2 = 0} ∪ {a | a.2 = 1} ∪ {a | ‖(a.1 : ℂ)‖ = 1} := by
    ext a
    simp [hB, or_assoc]
  have hfc : ContinuousOn f B := by
    have c0 : IsClosed {a : D × I | a.2 = 0} := isClosed_eq continuous_snd continuous_const
    have c1 : IsClosed {a : D × I | a.2 = 1} := isClosed_eq continuous_snd continuous_const
    have cr : IsClosed {a : D × I | ‖(a.1 : ℂ)‖ = 1} := isClosed_eq (by fun_prop) continuous_const
    rw [hBc]
    refine (ContinuousOn.union_of_isClosed ?_ ?_ c0 c1).union_of_isClosed ?_ (c0.union c1) cr
    · refine ((hq true).continuous.comp continuous_fst).continuousOn.congr ?_
      rintro ⟨x, t⟩ (rfl : t = 0)
      exact hf0 x
    · refine ((hq false).continuous.comp (ψ.continuous.comp continuous_fst)).continuousOn.congr ?_
      rintro ⟨x, t⟩ (rfl : t = 1)
      exact hf1 x
    · rw [continuousOn_iff_continuous_domRestrict]
      let r : {a : D × I | ‖(a.1 : ℂ)‖ = 1} → Circle × I := fun a =>
        (⟨(a.1.1 : ℂ), mem_sphere_zero_iff_norm.2 a.2⟩, a.1.2)
      have hr : Continuous r :=
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
          _).prodMk (continuous_snd.comp continuous_subtype_val)
      exact (continuous_subtype_val.comp (hLc.comp hr)).congr fun a =>
        (hfL (r a).1 (r a).2).symm
  have hfB : BijOn f B (sphere (0 : E3) 1) := by
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · rintro ⟨x, t⟩ (h | h | h)
      · obtain rfl : t = 0 := h
        rw [hf0]
        exact hqS _ _
      · obtain rfl : t = 1 := h
        rw [hf1]
        exact hqS _ _
      · obtain ⟨ζ, rfl⟩ := exists_rimPoint h
        rw [hfL]
        exact (L _).2
    · -- a point of an open disc is reached from one end only
      have hin : ∀ a ∈ B, ∀ b (z : D), ‖(z : ℂ)‖ < 1 → f a = q b z →
          a = if b then (z, 0) else (ψ.symm z, 1) := by
        rintro ⟨x, t⟩ hx b z hz h
        have hno : ∀ ζ t', (L (ζ, t') : E3) ≠ q b z := fun ζ t' e =>
          ((hband _).1 ⟨_, e⟩).2 (mem_iUnion.2 ⟨b, z, hz, rfl⟩)
        rcases hx with ht | ht | hx'
        · obtain rfl : t = 0 := ht
          rw [hf0] at h
          cases b
          · exact absurd h fun e => hqd.le_bot ⟨⟨x, e⟩, ⟨z, rfl⟩⟩
          · simp [(hq true).injective h]
        · obtain rfl : t = 1 := ht
          rw [hf1] at h
          cases b
          · simp [← (hq false).injective h]
          · exact absurd h fun e => hqd.le_bot ⟨⟨z, rfl⟩, ⟨ψ x, e⟩⟩
        · obtain ⟨ζ, rfl⟩ := exists_rimPoint hx'
          rw [hfL] at h
          exact absurd h (hno ζ t)
      have hout : ∀ a ∈ B, (∀ b (z : D), ‖(z : ℂ)‖ < 1 → f a ≠ q b z) →
          ∃ ζ, a.1 = rimPoint ζ := by
        rintro ⟨x, t⟩ hx hn
        rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hlt | heq
        · rcases hx with ht | ht | hx'
          · exact absurd ((show t = 0 from ht) ▸ hf0 x) (hn true x hlt)
          · refine absurd ((show t = 1 from ht) ▸ hf1 x) (hn false (ψ x) ?_)
            exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (ψ x).2)
              fun e => hlt.ne ((hψ x).1 e)
          · exact absurd hx' hlt.ne
        · obtain ⟨ζ, hζ⟩ := exists_rimPoint heq
          exact ⟨ζ, hζ.symm⟩
      intro a ha c hc h
      by_cases hA : ∃ b, ∃ z : D, ‖(z : ℂ)‖ < 1 ∧ f a = q b z
      · obtain ⟨b, z, hz, hza⟩ := hA
        rw [hin a ha b z hz hza, hin c hc b z hz (h ▸ hza)]
      · push Not at hA
        obtain ⟨ζ, hζ⟩ := hout a ha hA
        obtain ⟨η, hη⟩ := hout c hc (h ▸ hA)
        obtain ⟨x, t⟩ := a
        obtain ⟨y, s⟩ := c
        simp only at hζ hη
        subst hζ hη
        rw [hfL, hfL] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hLi (Subtype.ext h)
        rfl
    · by_cases h : ∃ p, (L p : E3) = y
      · obtain ⟨⟨ζ, t⟩, rfl⟩ := h
        exact ⟨(rimPoint ζ, t), Or.inr (Or.inr (Circle.norm_coe ζ)), hfL ζ t⟩
      · have : y ∈ ⋃ b, q b '' {z | ‖(z : ℂ)‖ < 1} := by
          by_contra hn
          exact h ((hband y).2 ⟨hy, hn⟩)
        obtain ⟨b, z, -, rfl⟩ := mem_iUnion.1 this
        cases b
        · exact ⟨(ψ.symm z, 1), Or.inr (Or.inl rfl), by rw [hf1, ψ.apply_symm_apply]⟩
        · exact ⟨(z, 0), Or.inl rfl, hf0 z⟩
  -- the cylinder onto the ball
  have hpair : IsBallPair E3 (univ : Set (D × I)) B := by
    have := BordismPresentation.Model.Fill.isBallPair_pinched (E := E3) (F := ℂ)
      (by simp [Complex.finrank_real_complex]) (K := (∅ : Set ℂ)) isClosed_empty (empty_subset _)
      (ContinuousMap.id (D × I)) (fun a b => by simp)
    simpa [hB] using this
  obtain ⟨k, hkc, hkb, hkf⟩ := NormalSurfaces.exists_extend_ball hpair
    (show IsBallPair E3 (closedBall (0 : E3) 1) (sphere (0 : E3) 1) from
      ⟨Homeomorph.refl _, fun x => mem_sphere_zero_iff_norm⟩)
    (hfc.mono inter_subset_right) (by
      rw [univ_inter, inter_eq_right.2 sphere_subset_closedBall]
      exact hfB)
  let Ψ : D × I → X := fun a => Φ (k a)
  have hΨ : Continuous Ψ := hΦ.comp_continuous (continuousOn_univ.1 hkc)
    fun a => hkb.mapsTo (mem_univ a)
  have hk0 : ∀ x, k (x, 0) = q true x := fun x =>
    (hkf ⟨mem_univ _, Or.inl rfl⟩).trans (hf0 x)
  have hk1 : ∀ x, k (x, 1) = q false (ψ x) := fun x =>
    (hkf ⟨mem_univ _, Or.inr (Or.inl rfl)⟩).trans (hf1 x)
  have hki : Function.Injective k := fun a b h => hkb.injOn (mem_univ a) (mem_univ b) h
  have hg : IsGluedBy Ψ ψ.symm := fun a b => by
    refine ⟨fun h => ?_, ?_⟩
    · rcases honly _ (hkb.mapsTo (mem_univ a)) _ (hkb.mapsTo (mem_univ b)) h with
        e | ⟨c, z, hza, hzb⟩
      · exact Or.inl (hki e)
      · cases c
        · obtain rfl : a = (ψ.symm z, 1) := hki (by rw [hk1, ψ.apply_symm_apply, hza])
          obtain rfl : b = (z, 0) := hki (by rw [hk0, hzb]; rfl)
          exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        · obtain rfl : a = (z, 0) := hki (by rw [hk0, hza])
          obtain rfl : b = (ψ.symm z, 1) :=
            hki (by rw [hk1, ψ.apply_symm_apply, hzb]; rfl)
          exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · have hval : ∀ x, Ψ (x, 0) = Ψ (ψ.symm x, 1) := fun x => by
        simp only [Ψ, hk0, hk1, ψ.apply_symm_apply, hglue]
      obtain ⟨x, s⟩ := a
      obtain ⟨y, t⟩ := b
      rintro (h | ⟨hs, ht, h⟩ | ⟨hs, ht, h⟩)
      · rw [h]
      · obtain rfl : s = 0 := Subtype.ext hs
        obtain rfl : t = 1 := Subtype.ext ht
        rw [show y = ψ.symm x from h]
        exact hval x
      · obtain rfl : s = 1 := Subtype.ext hs
        obtain rfl : t = 0 := Subtype.ext ht
        rw [show x = ψ.symm y from h]
        exact (hval y).symm
  obtain ⟨j, hj, hjr, hjs⟩ := exists_solidTorus_of_glued_cylinder μ hΨ hg
  refine ⟨j, hj, hjr.trans ?_, hjs.trans ?_⟩
  · rw [← hkb.image_eq, image_univ, ← range_comp]
    rfl
  · ext p
    constructor
    · rintro ⟨⟨x, t⟩, hx, rfl⟩
      obtain ⟨ζ, rfl⟩ := exists_rimPoint hx
      refine ⟨L (ζ, t), (hband _).1 ⟨_, rfl⟩, ?_⟩
      show Φ _ = Φ (k _)
      rw [hkf ⟨mem_univ _, Or.inr (Or.inr hx)⟩, hfL]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨ζ, t⟩, rfl⟩ := (hband y).2 hy
      refine ⟨(rimPoint ζ, t), Circle.norm_coe ζ, ?_⟩
      show Φ (k _) = Φ _
      rw [hkf ⟨mem_univ _, Or.inr (Or.inr (Circle.norm_coe ζ))⟩, hfL]

end FloerLinks.Greene

end
