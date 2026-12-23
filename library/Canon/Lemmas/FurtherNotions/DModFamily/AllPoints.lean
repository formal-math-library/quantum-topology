import Canon.Lemmas.DerivedGeometry.ReducedPoints.PointExtension
import Canon.Lemmas.InfinityCat.CoCartesianSectionsHomotopy
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.FurtherNotions.DModFamily.SectionValues

/-!
# D-modules are the limit over all affine schemes over a prestack

A map out of the algebra of a point `y` of a prestack is a point, the image of `y`, with the
identity of its algebra, up to a homotopy over the end of the map: the point is pushed along the
first part of the map and the last part is kept.  So the dg points of the de Rham prestacks of all
affine schemes over `Y` are equivalent to those of `Y_dR`, and pullback to all points is an
equivalence from `D-mod(Y)` to the limit.

## Main results

* `FurtherNotions.DModFamily.exists_push`: the homotopy.
* `FurtherNotions.DModFamily.isEquivalence_dmodToLimit_id`: the equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  SSet DerivedGeometry

noncomputable section

namespace FurtherNotions.DModFamily

/-- The maximum `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
def maxOne : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  InfinityCat.mapOfPair ⟨fun x ↦ max x.1 x.2, fun _ _ h ↦ max_le_max h.1 h.2⟩

variable {k : Type u} [CommRing k]

section Push

variable {K : SSet.{u + 1}} (p : K ⟶ animatedAlgebras k)

/-- The arrows from a time on: `(s, x, t) ↦ x (max s t)`. -/
def restArrow : Δ[1] ⊗ ((arrowsFrom p : SSet.{u + 1}) ⊗ Δ[1]) ⟶ animatedAlgebras k :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ maxOne) (snd _ _ ≫ fst _ _) ≫
    uncurry (arrowsFrom.arrow p)

/-- The rest of an arrow from the time `t` starts at its value there. -/
theorem zero_restArrow :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ restArrow p =
      (β_ _ Δ[1]).hom ≫ uncurry (arrowsFrom.arrow p) := by
  rw [restArrow]
  ext ⟨⟨m⟩⟩ ⟨e, s⟩
  refine congrArg (fun t => (uncurry (arrowsFrom.arrow p)).app _ (t, e)) ?_
  exact SSet.stdSimplex.ext _ _ fun i => max_eq_right (Fin.zero_le _)

/-- The end of an arrow is its value at `1`. -/
theorem target_eq : arrowsFrom.target p =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ uncurry (arrowsFrom.arrow p) := by
  rw [← SSet.curry_comp_evalAt, curry_uncurry, ← InfinityCat.arrowTarget_eq, Category.assoc]

/-- The rest of an arrow ends at its end. -/
theorem one_restArrow :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ restArrow p =
      fst _ _ ≫ arrowsFrom.target p := by
  rw [restArrow, target_eq]
  ext ⟨⟨m⟩⟩ ⟨e, s⟩
  refine congrArg (fun t => (uncurry (arrowsFrom.arrow p)).app _ (t, e)) ?_
  exact SSet.stdSimplex.ext _ _ fun i => max_eq_left (Fin.le_last _)

variable {p} {ev : (arrowsFrom p : SSet.{u + 1}) ⟶ K}

/-- If the points of `K` can be pushed along arrows out of their algebras, then a pair of a point
and an arrow moves to the pushed point with its identity arrow, while the end of the arrow does not
move. -/
theorem exists_push (h₁ : ev ≫ p = arrowsFrom.target p) (h₂ : arrowsFrom.identity p ≫ ev = 𝟙 K) :
    ∃ H : (arrowsFrom p : SSet.{u + 1}) ⊗ Δ[1] ⟶ (arrowsFrom p : SSet.{u + 1}),
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = ev ≫ arrowsFrom.identity p ∧
        H ≫ arrowsFrom.target p = fst _ _ ≫ arrowsFrom.target p := by
  have hr : Subcomplex.range (lift (arrowsFrom.shrink p ≫ ev) (curry (restArrow p))) ≤
      arrowsFrom p := by
    rintro d _ ⟨x, rfl⟩
    have e : (arrowsFrom.shrink p ≫ ev) ≫ p = curry (restArrow p) ≫ InfinityCat.arrowSource _ := by
      rw [InfinityCat.arrowSource_eq, SSet.curry_comp_evalAt, zero_restArrow, Category.assoc, h₁,
        arrowsFrom.shrink_target]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e d) x
  have hc : ∀ g : (arrowsFrom p : SSet.{u + 1}) ⟶ (arrowsFrom p : SSet.{u + 1}) ⊗ Δ[1],
      uncurry (g ≫ curry (restArrow p)) =
        lift (lift (fst _ _) (snd _ _ ≫ g ≫ snd _ _) ≫ maxOne) (snd _ _ ≫ g ≫ fst _ _) ≫
          uncurry (arrowsFrom.arrow p) := fun g => by
    rw [uncurry_natural_left, uncurry_curry, restArrow, comp_lift_assoc, comp_lift_assoc,
      whiskerLeft_fst, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc]
  refine ⟨Subcomplex.lift _ hr, ?_, ?_, ?_⟩
  · rw [← cancel_mono (arrowsFrom p).ι, Category.assoc, Subcomplex.lift_ι, comp_lift,
      arrowsFrom.ι₀_shrink_assoc, h₂, Category.comp_id, Category.id_comp]
    refine (congrArg (lift _) (uncurry_injective ?_ : _ = arrowsFrom.arrow p)).trans
      (lift_comp_fst_snd _)
    rw [hc]
    ext ⟨⟨m⟩⟩ ⟨s, e⟩
    refine congrArg (fun t => (uncurry (arrowsFrom.arrow p)).app _ (t, e)) ?_
    exact SSet.stdSimplex.ext _ _ fun i => max_eq_left (Fin.zero_le _)
  · rw [← cancel_mono (arrowsFrom p).ι, Category.assoc, Subcomplex.lift_ι, comp_lift,
      arrowsFrom.ι₁_shrink_assoc, Category.assoc, arrowsFrom.identity, Subcomplex.lift_ι, comp_lift,
      Category.comp_id, ← Category.assoc ev p, h₁]
    refine congrArg (lift ev) (uncurry_injective ?_)
    rw [hc, arrowsFrom.uncurry_comp_constantArrows, target_eq]
    ext ⟨⟨m⟩⟩ ⟨s, e⟩
    refine congrArg (fun t => (uncurry (arrowsFrom.arrow p)).app _ (t, e)) ?_
    exact SSet.stdSimplex.ext _ _ fun i => max_eq_right (Fin.le_last _)
  · rw [arrowsFrom.target, Subcomplex.lift_ι_assoc, lift_snd_assoc, InfinityCat.arrowTarget_eq,
      SSet.curry_comp_evalAt, one_restArrow, arrowsFrom.target, InfinityCat.arrowTarget_eq]

end Push

variable [Algebra ℚ k] {Y : Prestack k}

omit [Algebra ℚ k] in
/-- The dg points of `Y_dR` are the pairs of a dg algebra `R` and a point of `Y` over the reduced
algebra of `R`. -/
theorem isPullback_dgPoints_deRham (Y : Prestack k) :
    IsPullback ((Prestack.dgPoints (Prestack.deRham Y)).ι ≫ fst _ _ ≫
        (fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _)
      (Prestack.dgPoints.algebra (Prestack.deRham Y)) Y.proj
      (toAnimated k ≫ animatedAlgebras.reducedPoints k) :=
  (Prestack.isPullback_dgPoints (Prestack.deRham Y)).paste_horiz
    (isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k))

/-- **`D-mod(Y)` is the limit of the `D-mod(S)` over all affine schemes `S` over `Y`**, by pullback
to all points. -/
theorem isEquivalence_dmodToLimit_id
    (ev : (arrowsFrom (𝟙 Y.points ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points)
    (h : Prestack.IsPointExtension (𝟙 Y.points) ev) :
    InfinityCat.IsEquivalence (Prestack.dmodToLimit (𝟙 Y.points) ev h) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := InfinityCat.quasicategory_tensor_NFin (DGAlgebra k)
  have := hq.1.1
  have : SSet.Quasicategory (moduleFamily k) :=
    SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  let q := moduleFamilyProj k
  let N := InfinityCat.NFin.{u + 1}
  let p : Y.points ⟶ animatedAlgebras k := 𝟙 Y.points ≫ Y.proj
  let D := deRhamPointsOfFamily (arrowsFrom.target p)
  let r := toAnimated k ≫ animatedAlgebras.reducedPoints k
  have sq := isPullback_fibreProduct (arrowsFrom.target p) r
  have sq' := isPullback_dgPoints_deRham Y
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_push (p := p) (ev := ev)
    ((congrArg (ev ≫ ·) (Category.id_comp Y.proj)).trans h.1) h.2
  let a := Prestack.deRhamPointsMap ev h.1
  let alg := Prestack.dgPoints.algebra (Prestack.deRham Y)
  let alg' : (D : SSet.{u + 1}) ⟶ DGAlgebra k := deRhamPointsOfFamily.algebra (arrowsFrom.target p)
  have ha : a ≫ alg = alg' := Prestack.deRhamPointsMap_algebra ev h.1
  let y := (Prestack.dgPoints (Prestack.deRham Y)).ι ≫ fst _ _ ≫
        (fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _
  have hy : a ≫ y = (D.ι ≫ fst _ _) ≫ ev := rfl
  have hid : arrowsFrom.identity p ≫ arrowsFrom.target p = p := by
    rw [arrowsFrom.identity, Subcomplex.lift_ι_assoc, lift_snd_assoc, Category.assoc,
      InfinityCat.constantArrows_arrowTarget, Category.comp_id]
  let b : (Prestack.dgPoints (Prestack.deRham Y) : SSet.{u + 1}) ⟶ (D : SSet.{u + 1}) :=
    sq.lift (y ≫ arrowsFrom.identity p) alg (by
      rw [Category.assoc, hid]
      exact (congrArg (y ≫ ·) (Category.id_comp Y.proj)).trans sq'.w)
  have hb : b ≫ a = 𝟙 _ := sq'.hom_ext (by
      change b ≫ a ≫ y = _
      rw [hy, ← Category.assoc, sq.lift_fst, Category.assoc, h.2, Category.comp_id,
        Category.id_comp]) (by
      change b ≫ a ≫ alg = _
      rw [ha, Category.id_comp]
      exact sq.lift_snd _ _ _)
  let Φ : (D : SSet.{u + 1}) ⊗ Δ[1] ⟶ (D : SSet.{u + 1}) :=
    sq.lift ((D.ι ≫ fst _ _) ▷ Δ[1] ≫ H) (fst _ _ ≫ alg') (by
      rw [Category.assoc, hH, whiskerRight_fst_assoc, sq.w]
      exact (Category.assoc _ _ _).symm)
  have hΦ₀ : ι₀ ≫ Φ = 𝟙 _ := sq.hom_ext (by
      rw [Category.assoc, sq.lift_fst, ι₀_comp_assoc, hH₀, Category.comp_id, Category.id_comp]) (by
      rw [Category.assoc, sq.lift_snd, ι₀_fst_assoc, Category.id_comp])
  have hΦ₁ : ι₁ ≫ Φ = a ≫ b := sq.hom_ext (by
      rw [Category.assoc, sq.lift_fst, ι₁_comp_assoc, hH₁, Category.assoc a, sq.lift_fst,
        ← Category.assoc a, hy, Category.assoc _ ev]) (by
      rw [Category.assoc, sq.lift_snd, ι₁_fst_assoc, Category.assoc, sq.lift_snd, ha])
  have hΦ : Φ ≫ alg' = fst _ _ ≫ alg' := sq.lift_snd _ _ _
  let S := InfinityCat.coCartesianSections q (alg ▷ N)
  let S' := InfinityCat.coCartesianSections q (alg' ▷ N)
  let F : (S : SSet.{u + 1}) ⟶ S' := Prestack.dmodToLimit (𝟙 Y.points) ev h
  have hF : F ≫ S'.ι = S.ι ≫ (pre a).app (moduleFamily k) ▷ N :=
    ((congrArg (· ≫ _) (Prestack.dmodToLimit_id _ _ h)).trans (Category.assoc _ _ _)).trans
      (Subcomplex.lift_ι _ _)
  have hbN : b ▷ N ≫ alg' ▷ N = alg ▷ N := by
    rw [← comp_whiskerRight]
    exact congrArg (· ▷ N) (sq.lift_snd _ _ _)
  let G : (S' : SSet.{u + 1}) ⟶ S :=
    InfinityCat.coCartesianSectionsRestrict q (alg' ▷ N) b ≫
      Subcomplex.homOfLE (le_of_eq (congrArg (InfinityCat.coCartesianSections q) hbN))
  have hG : G ≫ S.ι = S'.ι ≫ (pre b).app (moduleFamily k) ▷ N :=
    (Category.assoc _ _ _).trans (Subcomplex.lift_ι _ _)
  have hFG : F ≫ G = 𝟙 _ := by
    rw [← cancel_mono S.ι, Category.assoc, hG, reassoc_of% hF, ← comp_whiskerRight,
      ← NatTrans.comp_app, ← pre_map, hb, pre_id, NatTrans.id_app, id_whiskerRight,
      Category.comp_id, Category.id_comp]
  obtain ⟨W, hW₀, hW₁, -, hW⟩ := InfinityCat.exists_transformation_of_homotopy q (alg' ▷ N) Φ
    (by rw [← comp_whiskerRight, hΦ, comp_whiskerRight]) (𝟙 _) (G ≫ F)
    (by rw [hΦ₀, pre_id, NatTrans.id_app, id_whiskerRight, Category.id_comp, Category.comp_id])
    (by
      rw [Category.assoc, hF, reassoc_of% hG, hΦ₁, pre_map, NatTrans.comp_app]
      exact congrArg (S'.ι ≫ ·) (comp_whiskerRight _ _ _).symm)
  have hS := InfinityCat.quasicategory_coCartesianSections_of_innerFibration q (alg ▷ N)
  have hS' := InfinityCat.quasicategory_coCartesianSections_of_innerFibration q (alg' ▷ N)
  exact ⟨hS, hS', G, hFG ▸ InfinityCat.areNaturallyEquivalent_refl _,
    InfinityCat.AreNaturallyEquivalent.symm (X := S') ⟨W, hW₀, hW₁, hW⟩⟩

end FurtherNotions.DModFamily

end
