/-
A thickened surface with an annulus on its side.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.CollaredProduct
import Canon.Lemmas.Manifold3.SeifertProduct

/-!
# A book with one page

Let `P` consist of the two ends of a thickened surface and of an annulus on one of its sides.  A
collar of that side is a solid torus, Seifert fibred by circles parallel to the side, and what lies
beside a larger collar is an interval bundle.  The two pieces are disjoint, and a product region
lies between them.

## Main results

* `FurtherTheory.isSeifertPiece_collar`.
* `FurtherTheory.isFibredSubmanifold_sideCollar`.
* `FurtherTheory.exists_book`.
-/

open Set Metric Topology TopManifold Manifold3 Manifold3.CharacteristicPairExamples
open scoped unitInterval

namespace FurtherTheory

variable {F : Type} [TopologicalSpace F] {κ : Circle × I → F}

/-- Of a collar, the outer side alone lies in the boundary of the surface. -/
theorem mem_boundary_collar_iff (hκ : Continuous κ) (hinj : Function.Injective κ) [T2Space F]
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) {q : Circle × I} (hq : q.2 ≠ 1) :
    κ q ∈ boundary 2 F ↔ q.2 = 0 := by
  have hV : IsOpen {q : Circle × I | q.2 ≠ 1} := isOpen_ne_fun continuous_snd continuous_const
  have hf : IsOpenEmbedding fun q : {q : Circle × I | q.2 ≠ 1} => κ q :=
    ⟨(hκ.isClosedEmbedding hinj).isEmbedding.comp .subtypeVal, by
      rwa [show (fun q : {q : Circle × I | q.2 ≠ 1} => κ q) = κ ∘ Subtype.val from rfl, range_comp,
        Subtype.range_val]⟩
  refine (mem_boundary_iff_of_isOpenEmbedding (x := (⟨q, hq⟩ : {q : Circle × I | q.2 ≠ 1}))
    hf).trans ?_
  rw [boundary_subtype_of_isOpen hV, mem_preimage, boundary_circle_prod_unitInterval]
  exact or_iff_left hq

/-- The closed outer half of a collar has its inner side for frontier. -/
theorem interior_collar [T2Space F] (hκ : Continuous κ) (hinj : Function.Injective κ)
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) :
    interior (κ '' {q | (q.2 : ℝ) ≤ 1 / 2}) = κ '' {q | (q.2 : ℝ) < 1 / 2} := by
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal
    (image_mono fun q (hq : (q.2 : ℝ) < 1 / 2) => hq.le) (isOpen_collar hκ hinj hopen))
  obtain ⟨q, hq, rfl⟩ := interior_subset hx
  refine ⟨q, ?_, rfl⟩
  have h := preimage_interior_subset_interior_preimage hκ hx
  rwa [hinj.preimage_image, interior_half] at h

/-- The product of the outer half of a collar and an interval is a solid torus. -/
theorem exists_solidTorus_collar [T2Space F] (hκ : Continuous κ) (hinj : Function.Injective κ) :
    ∃ (a b : closedBall (0 : ℂ) 1 → I)
      (h : closedBall (0 : ℂ) 1 × Circle ≃ₜ ↥((κ '' {q | (q.2 : ℝ) ≤ 1 / 2}) ×ˢ (univ : Set I))),
      (∀ x, (a x : ℝ) ≤ 1 / 2) ∧ ∀ x z, (h (x, z) : F × I) = (κ (z, a x), b x) := by
  obtain ⟨e, -, hle, -⟩ := exists_square_homeomorph_disc
  have hb : ∀ x : closedBall (0 : ℂ) 1, |(e.symm x).re| ≤ 1 ∧ |(e.symm x).im| ≤ 1 := fun x => by
    rw [← hle, e.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 x.2
  have h1 : ∀ x : closedBall (0 : ℂ) 1, (1 + (e.symm x).re) / 4 ∈ Icc (0 : ℝ) 1 := fun x => by
    have h := abs_le.1 (hb x).1
    constructor <;> linarith
  have h2 : ∀ x : closedBall (0 : ℂ) 1, (1 + (e.symm x).im) / 2 ∈ Icc (0 : ℝ) 1 := fun x => by
    have h := abs_le.1 (hb x).2
    constructor <;> linarith
  let j : closedBall (0 : ℂ) 1 × Circle → F × I := fun p => (κ (p.2, ⟨_, h1 p.1⟩), ⟨_, h2 p.1⟩)
  have hj : Continuous j := by fun_prop
  have hji : Function.Injective j := fun p q h => by
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    obtain ⟨h3, h5⟩ := Prod.mk.inj (hinj h3)
    have h6 := congrArg Subtype.val h5
    have h7 := congrArg Subtype.val h4
    simp only at h6 h7
    exact Prod.ext (Subtype.ext (e.symm.injective (Complex.ext (by linarith) (by linarith)))) h3
  have hr : range j = (κ '' {q | (q.2 : ℝ) ≤ 1 / 2}) ×ˢ univ := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨_, ?_, rfl⟩, trivial⟩
      have h := abs_le.1 (hb q.1).1
      show (1 + (e.symm q.1).re) / 4 ≤ 1 / 2
      linarith
    · rintro ⟨⟨⟨z, r⟩, hr, hp⟩, -⟩
      have hr : (r : ℝ) ≤ 1 / 2 := hr
      let w : ℂ := ⟨4 * r - 1, 2 * p.2 - 1⟩
      have hw : ‖e w‖ ≤ 1 := (hle w).2 ⟨abs_le.2 ⟨by linarith [r.2.1], by linarith⟩,
        abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩
      let x : closedBall (0 : ℂ) 1 := ⟨e w, mem_closedBall_zero_iff.2 hw⟩
      have hx : e.symm x = w := e.symm_apply_apply w
      have h3 : (⟨_, h1 x⟩ : I) = r := Subtype.ext (by
        show (1 + (e.symm x).re) / 4 = r
        rw [hx]
        show (1 + (4 * (r : ℝ) - 1)) / 4 = r
        ring)
      refine ⟨(x, z), Prod.ext ((congrArg (fun r => κ (z, r)) h3).trans hp) (Subtype.ext ?_)⟩
      show (1 + (e.symm x).im) / 2 = p.2
      rw [hx]
      show (1 + (2 * (p.2 : ℝ) - 1)) / 2 = p.2
      ring
  refine ⟨fun x => ⟨_, h1 x⟩, fun x => ⟨_, h2 x⟩,
    (hj.isClosedEmbedding hji).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr),
    fun x => ?_, fun _ _ => rfl⟩
  have h := abs_le.1 (hb x).1
  show (1 + (e.symm x).re) / 4 ≤ 1 / 2
  linarith

/-- **A collar of the side is a Seifert fibred piece** if the surface `P` is a union of circles
parallel to the side near it. -/
theorem isSeifertPiece_collar (hF : IsTopologicalManifold 2 F) (hκ : Continuous κ)
    (hinj : Function.Injective κ) (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) {P : Set (F × I)}
    (hP : ∀ z z' r t, (κ (z, r), t) ∈ P → (κ (z', r), t) ∈ P) :
    IsSeifertPiece P ((κ '' {q | (q.2 : ℝ) ≤ 1 / 2}) ×ˢ univ) := by
  have := hF.t2Space
  obtain ⟨a, b, h, ha, hh⟩ := exists_solidTorus_collar hκ hinj
  refine ⟨(SeifertFibration.prodCircle hasDiscNhds_closedBall
    isOrientableManifold_discCircle).map h, fun x y hxy => ?_⟩
  obtain ⟨⟨p, z⟩, rfl⟩ := h.surjective x
  obtain ⟨⟨q, w⟩, rfl⟩ := h.surjective y
  have hpq : (h.symm (h (p, z))).1 = (h.symm (h (q, w))).1 := hxy
  rw [h.symm_apply_apply, h.symm_apply_apply] at hpq
  obtain rfl : p = q := hpq
  have hne : a p ≠ 1 := fun h1 => by
    have h2 := ha p
    rw [h1] at h2
    norm_num at h2
  rw [hh, hh, frontier_prod_univ_eq, (hκ.isClosedEmbedding hinj).isClosedMap _
    (isClosed_le (by fun_prop) continuous_const) |>.frontier_eq, interior_collar hκ hinj hopen,
    ← image_sdiff hinj]
  refine ⟨hP _ _ _ _, ?_, ?_⟩
  · rintro ⟨⟨c, hc, hcp⟩, -⟩
    exact ⟨⟨(w, a p), (Prod.mk.inj (hinj hcp)).2 ▸ hc, rfl⟩, trivial⟩
  · have h3 := hF.boundary_prod_unitInterval
    change boundary 3 (F × I) = _ at h3
    rw [h3]
    exact Or.imp_left fun h4 => (mem_boundary_collar_iff (q := (w, a p)) hκ hinj hopen hne).2
      ((mem_boundary_collar_iff (q := (z, a p)) hκ hinj hopen hne).1 h4)

variable {D : Set (F × I)}

/-- The collar of the side is a fibred submanifold, with one annulus for frontier. -/
theorem isFibredSubmanifold_sideCollar (hF : IsTopologicalManifold 2 F) (hκ : Continuous κ)
    (hinj : Function.Injective κ) (hopen : IsOpen (κ '' {q | q.2 ≠ 1}))
    (hdisc : ∀ (d : closedBall (0 : ℂ) 1 → F) (ζ : Circle → Circle), Continuous d → Continuous ζ →
      (∀ z, d (Circle.toClosedBall z) = κ (ζ z, ⟨1 / 2, by norm_num⟩)) →
      ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z)
    (hD : IsClosed D) (hde : Disjoint (ends F) D)
    (hDz : ∀ z z' r t, (κ (z, r), t) ∈ D → (κ (z', r), t) ∈ D) :
    IsFibredSubmanifold (ends F ∪ D) ((κ '' {q | (q.2 : ℝ) ≤ 1 / 2}) ×ˢ univ) := by
  have := hF.t2Space
  have hcl : IsClosed (κ '' {q | (q.2 : ℝ) ≤ 1 / 2}) :=
    (hκ.isClosedEmbedding hinj).isClosedMap _ (isClosed_le (by fun_prop) continuous_const)
  have hpre : IsPreconnected ((κ '' {q | (q.2 : ℝ) ≤ 1 / 2}) ×ˢ (univ : Set I)) := by
    obtain ⟨-, -, h, -⟩ := exists_solidTorus_collar hκ hinj
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    have h1 := isPreconnected_range (continuous_subtype_val.comp h.continuous)
    rwa [h.surjective.range_comp, Subtype.range_val] at h1
  refine ⟨hcl.prod isClosed_univ, ?_, fun x hx => Or.inr ?_, {frontier (_ ×ˢ univ)},
    fun A hA => Finset.mem_singleton.1 hA ▸ ?_, by
      rw [Finset.coe_singleton]
      exact pairwiseDisjoint_singleton _ _, (Finset.set_biUnion_singleton _ fun A => A).symm⟩
  · rw [interior_prod_eq, closure_prod_eq, interior_univ, closure_univ,
      interior_collar hκ hinj hopen, closure_collar hκ hinj]
  · rw [Subset.antisymm (connectedComponentIn_subset _ _)
      (hpre.subset_connectedComponentIn hx subset_rfl)]
    exact isSeifertPiece_collar hF hκ hinj hopen fun z z' r t => Or.imp id (hDz z z' r t)
  · rw [frontier_prod_univ_eq, hcl.frontier_eq, interior_collar hκ hinj hopen, ← image_sdiff hinj]
    have e : {q : Circle × I | (q.2 : ℝ) ≤ 1 / 2} \ {q | (q.2 : ℝ) < 1 / 2} =
        {q | (q.2 : ℝ) = 1 / 2} := by
      ext q
      exact ⟨fun h => h.1.antisymm (not_lt.1 h.2), fun h => ⟨h.le, h.not_lt⟩⟩
    rw [e]
    exact isEssentialAnnulus_union (isClosed_ends F) hD hde
      (isEssentialAnnulus_collar hF hκ hinj hdisc)

/-- **A book with one page.**  With a part `D` of the side that is a union of circles parallel to
it, the thickened surface is made of an interval bundle, a solid torus and a product region between
them. -/
theorem exists_book [CompactSpace F] [ConnectedSpace F] (hF : IsTopologicalManifold 2 F)
    (hκ : Continuous κ) (hinj : Function.Injective κ) (hopen : IsOpen (κ '' {q | q.2 ≠ 1}))
    (hdisc : ∀ (r : I) (d : closedBall (0 : ℂ) 1 → F) (ζ : Circle → Circle), Continuous d →
      Continuous ζ → (∀ z, d (Circle.toClosedBall z) = κ (ζ z, r)) →
      ∃ Z : closedBall (0 : ℂ) 1 → Circle, Continuous Z ∧ ∀ z, Z (Circle.toClosedBall z) = ζ z)
    (hD : IsClosed D) (hde : Disjoint (ends F) D) (hDκ : ∀ p ∈ D, ∃ z, κ (z, 0) = p.1)
    (hDz : ∀ z z' r t, (κ (z, r), t) ∈ D → (κ (z', r), t) ∈ D) :
    ∃ B, IsFibredSubmanifold (ends F ∪ D) B ∧
      B ∪ ⋃₀ {R | IsProductRegion (ends F ∪ D) B R} = univ := by
  have := hF.t2Space
  have hhalf : ∀ r : I, (r : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
  -- the collar of half the size
  let κ₁ : Circle × I → F := fun q => κ (q.1, ⟨_, hhalf q.2⟩)
  have hκ₁ : Continuous κ₁ := by fun_prop
  have hinj₁ : Function.Injective κ₁ := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj h)
    have h3 : (p.2 : ℝ) / 2 = q.2 / 2 := congrArg Subtype.val h2
    exact Prod.ext h1 (Subtype.ext (by linarith))
  have himg : ∀ S : Set ℝ, κ₁ '' {q | (q.2 : ℝ) ∈ S} =
      κ '' {q | (q.2 : ℝ) ≤ 1 / 2 ∧ 2 * (q.2 : ℝ) ∈ S} := fun S => by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · show (q.2 : ℝ) / 2 ≤ 1 / 2
        linarith [q.2.2.2]
      · show 2 * ((q.2 : ℝ) / 2) ∈ S
        rwa [mul_div_cancel₀ _ two_ne_zero]
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      refine ⟨(q.1, ⟨2 * q.2, by linarith [q.2.2.1], by linarith⟩), h2,
        congrArg κ (Prod.ext rfl (Subtype.ext ?_))⟩
      show 2 * (q.2 : ℝ) / 2 = q.2
      ring
  have hopen₁ : IsOpen (κ₁ '' {q | q.2 ≠ 1}) := by
    have e : {q : Circle × I | q.2 ≠ 1} = {q | (q.2 : ℝ) ∈ ({1}ᶜ : Set ℝ)} := by
      ext q
      exact (not_congr Subtype.ext_iff).trans Iff.rfl
    rw [e, himg]
    refine (congrArg (fun U => IsOpen (κ '' U)) ?_).mpr (isOpen_collar hκ hinj hopen)
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_ne h1 fun h => h2 (show 2 * (q.2 : ℝ) = 1 by linarith)
    · intro h
      have h : (q.2 : ℝ) < 1 / 2 := h
      exact ⟨h.le, show 2 * (q.2 : ℝ) ≠ 1 by linarith⟩
  have hinner : κ₁ '' {q | (q.2 : ℝ) ≤ 1 / 2} = κ '' {q | (q.2 : ℝ) ≤ 1 / 4} := by
    refine (himg (Iic (1 / 2))).trans (congrArg (κ '' ·) ?_)
    ext q
    show (q.2 : ℝ) ≤ 1 / 2 ∧ 2 * (q.2 : ℝ) ≤ 1 / 2 ↔ (q.2 : ℝ) ≤ 1 / 4
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      constructor <;> linarith
  have h1 := (isFibredSubmanifold_beside hF hκ hinj hopen (hdisc _) hD hde hDκ).1
  have h2 := isFibredSubmanifold_sideCollar hF hκ₁ hinj₁ hopen₁ 
    (hdisc ⟨_, hhalf ⟨1 / 2, by norm_num⟩⟩) hD hde fun z z' r t => hDz z z' _ t
  rw [hinner] at h2
  have hquarter : ∀ s : I, (1 + (s : ℝ)) / 4 ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  refine ⟨_, isFibredSubmanifold_union h1 h2 (disjoint_left.2 ?_), eq_univ_of_forall fun p => ?_⟩
  · rintro p ⟨h3, -⟩ ⟨⟨q, hq, hqp⟩, -⟩
    exact h3 ⟨q, lt_of_le_of_lt (show (q.2 : ℝ) ≤ 1 / 4 from hq) (by norm_num), hqp⟩
  by_cases h3 : p.1 ∈ κ '' {q | (q.2 : ℝ) < 1 / 2}
  swap
  · exact Or.inl (Or.inl ⟨h3, trivial⟩)
  obtain ⟨⟨z, r⟩, hr, hp⟩ := h3
  have hr : (r : ℝ) < 1 / 2 := hr
  by_cases h4 : (r : ℝ) ≤ 1 / 4
  · exact Or.inl (Or.inr ⟨⟨(z, r), h4, hp⟩, trivial⟩)
  -- the product region between the two pieces
  let g : (Circle × I) × I → F × I := fun q => (κ (q.1.1, ⟨_, hquarter q.2⟩), q.1.2)
  have hg : Continuous g := by fun_prop
  have hgi : Function.Injective g := fun q q' h => by
    obtain ⟨h5, h6⟩ := Prod.mk.inj h
    obtain ⟨h5, h7⟩ := Prod.mk.inj (hinj h5)
    have h8 : (1 + (q.2 : ℝ)) / 4 = (1 + q'.2) / 4 := congrArg Subtype.val h7
    exact Prod.ext (Prod.ext h5 h6) (Subtype.ext (by linarith))
  refine Or.inr ⟨range g, ⟨g, (hg.isClosedEmbedding hgi).isEmbedding, rfl, fun q s => ?_,
    fun q s hq => Or.inl hq⟩, ?_⟩
  · have h5 : ∀ S : Set ℝ, κ (q.1, ⟨_, hquarter s⟩) ∈ κ '' {q | (q.2 : ℝ) ∈ S} ↔
        (1 + (s : ℝ)) / 4 ∈ S := fun S => hinj.mem_set_image
    constructor
    · rintro (⟨h6, -⟩ | ⟨h6, -⟩)
      · have h7 : 1 / 2 ≤ (1 + (s : ℝ)) / 4 := not_lt.1 fun h => h6 ((h5 (Iio (1 / 2))).2 h)
        exact Or.inr (Subtype.ext (le_antisymm s.2.2 (by rw [Icc.coe_one]; linarith)))
      · have h7 : (1 + (s : ℝ)) / 4 ≤ 1 / 4 := (h5 (Iic (1 / 4))).1 h6
        exact Or.inl (Subtype.ext (le_antisymm (by rw [Icc.coe_zero]; linarith) s.2.1))
    · rintro (rfl | rfl)
      · exact Or.inr ⟨(h5 (Iic (1 / 4))).2 (by norm_num), trivial⟩
      · exact Or.inl ⟨fun h6 => by
          have h7 : (1 + ((1 : I) : ℝ)) / 4 < 1 / 2 := (h5 (Iio (1 / 2))).1 h6
          norm_num at h7, trivial⟩
  · refine ⟨((z, p.2), ⟨4 * r - 1, by linarith, by linarith⟩), Prod.ext ?_ rfl⟩
    refine (congrArg (fun r => κ (z, r)) (Subtype.ext ?_)).trans hp
    show (1 + (4 * (r : ℝ) - 1)) / 4 = r
    ring

end FurtherTheory
