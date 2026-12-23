import Canon.Lemmas.InfinityCat.CartesianBaseChange
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineFinal

/-!
# Pointwise final extensions have Cartesian composites

Let the triples of a point `y` have a vertex `c` with left anodyne inclusion and let the value of
`d` at `c` be the target of a Cartesian edge over the image of the arrow of `c`.  Then every
strongly final object at `y` has a composite triangle with Cartesian long side: this is the
converse of the criterion of finality.  For an extension `u` of `d` that is pointwise final it
says that the transport of the value of `u` at `y` to the end of the arrow followed by the arrow
of `u` to `d` is Cartesian (Lurie, *Higher topos theory*, Proposition 5.2.1.4).

## Main results

* `InfinityCat.LocalComma.exists_isCartesianEdge_longEdge`: the converse of the criterion.
* `InfinityCat.LocalComma.exists_triangle_of_isPointwiseFinal`: for extensions of sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

open MarkedPair

namespace LocalComma

variable {X S K Z : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌} [Quasicategory S] [Quasicategory K]
  (hq : IsCoCartesianFibration q)

include hq

omit hq [Quasicategory S] [Quasicategory K] in
/-- The base of the composite triangles at a triple is its arrow followed by a degenerate one. -/
theorem lift_comp_compositeBase {y : (Δ[0] : SSet.{u}) ⟶ K} (c : Δ[0] ⟶ arrowTriples y z) :
    lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 Δ[2]) ≫ compositeBase v z y =
      stdSimplex.σ 1 ≫ arrowEdgeAt c v := by
  rw [compositeBase, lift_whiskerLeft_assoc, Category.id_comp]
  simp only [arrowEdgeAt, growEdge, Category.assoc, growTriples_end_assoc]
  rw [← Category.assoc (stdSimplex.σ 1), comp_lift, Category.comp_id,
    ← Category.assoc (stdSimplex.σ 1),
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.σ 1 ≫ stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _)]

/-- **A strongly final object at a point has a composite at an initial triple that is
Cartesian.** -/
theorem exists_isCartesianEdge_longEdge {y : (Δ[0] : SSet.{u}) ⟶ K}
    (c : Δ[0] ⟶ arrowTriples y z) (hc : leftAnodyne c) (g : X _⦋1⦌)
    (hgq : q.app _ g = SSet.yonedaEquiv (arrowEdgeAt c v))
    (hg₀ : X.δ 0 g = SSet.yonedaEquiv
      (lift (c ≫ tripleEnd y z) (SSet.const d) ≫ sectionFamily q _ _))
    (hg : SSet.IsCartesianEdge q g) {w : (comma q v z d y) _⦋0⦌} (hw : IsStronglyFinal w) :
    ∃ T : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ X,
      IsCompositeTriangle w c T ∧ SSet.IsCartesianEdge q (longEdge T) := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨w₀, T₀, hT₀, hcart₀, hw₀⟩ := exists_isStronglyFinal_of_isCartesianEdge hq c hc g hgq
    hg₀ hg
  obtain ⟨ε⟩ := hw₀.nonempty_edge w
  obtain ⟨ε', ε'', ⟨s'⟩, ⟨s''⟩⟩ := hw.isInvertibleEdge hw₀ ε
  let C := comma q v z d y
  let e := arrowEdgeAt c v
  -- the two sides at all objects
  let a : C ⊗ Δ[1] ⟶ X :=
    overObjects.base (localRestrict q v z y) (localValue q v z d y) ▷ Δ[1] ≫
      growTransformation c q v
  let b : C ⊗ Δ[1] ⟶ X := overObjects.homotopy (𝟙 C) ≫ restriction q c rfl ≫ pointValue q _
  have ha : ∀ w' : C _⦋0⦌, lift (SSet.const w') (𝟙 _) ≫ a =
      lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) ≫ growTriples y z ≫ sectionValue w' :=
    fun w' => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact growEdge_sectionValue c w'
  have hb : ∀ w' : C _⦋0⦌, lift (SSet.const w') (𝟙 _) ≫ b =
      lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) ≫ arrowValue w' := fun w' => by
    have h : overObjects.homotopy (SSet.const w' : Δ[0] ⟶ C) =
        (SSet.const w' : Δ[0] ⟶ C) ▷ Δ[1] ≫ overObjects.homotopy (𝟙 C) := by
      rw [← overObjects.homotopy_comp, Category.comp_id]
    rw [← curve_pointValue c w', arrowCurve, SSet.yonedaEquiv_symm_zero, h,
      lift_whiskerRight_assoc, const_comp]
    simp only [b, Category.assoc, const_app_vertex]
  have haq : a ≫ q = snd _ _ ≫ e := by
    have h := (isCoCartesianTransformation_growTransformation (v := v) hq c).1
    rw [Equiv.symm_apply_apply] at h
    rw [Category.assoc, h, whiskerRight_snd_assoc]
  have hbq : b ≫ q = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
    simp only [b, Category.assoc, pointValue_comp, ← triple_comp]
    simp only [comp_const]
    rfl
  have hab : ι₁ ≫ a = ι₀ ≫ b := by
    simp only [a, b, ι₁_comp_assoc, ι₁_growTransformation, ← Category.assoc ι₀,
      overObjects.ι₀_homotopy]
    simp only [Category.id_comp, Category.assoc]
  -- the edge between the final objects
  let p : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm ε.edge
  have hp₁ : p.app _ (stdSimplex.obj₀Equiv.symm 1) = w₀ :=
    (yonedaEquiv_symm_app_one _).trans ε.tgt_eq
  have hp₀ : p.app _ (stdSimplex.obj₀Equiv.symm 0) = w :=
    (yonedaEquiv_symm_app_zero _).trans ε.src_eq
  let A : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 1]
  have hA : A.ι = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    ext m ⟨t, ht⟩
    exact SSet.stdSimplex.ext _ _ fun l => (CoherentNerve.Chains.mem_horn_one_iff 1 t).1 ht l
  let σ₀ : (Δ[2] : SSet.{u}) ⟶ X := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ T₀
  have hδ : ∀ i : Fin 3, stdSimplex.δ i ≫ σ₀ =
      lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) ≫
        Δ[0] ◁ stdSimplex.δ i ≫ T₀ := fun i => by
    rw [lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc (stdSimplex.δ i), comp_lift,
      Category.comp_id]
    exact congrArg (fun t => lift t _ ≫ T₀) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨σ, hσA, hσ₂, hσ₀, hσq⟩ := exists_triangle_family (p := q) A (p ▷ Δ[1] ≫ a)
    (p ▷ Δ[1] ≫ b) (by rw [ι₁_comp_assoc, hab, ← ι₀_comp_assoc]) (triangleBase e Δ[1])
    (by rw [whiskerLeft_δ_two_triangleBase, Category.assoc, haq, whiskerRight_snd_assoc])
    (by rw [whiskerLeft_δ_zero_triangleBase, Category.assoc, hbq, comp_const])
    (snd _ _ ≫ σ₀)
    (by
      rw [Category.assoc, Category.assoc, hT₀.over, lift_whiskerRight_assoc,
        lift_comp_compositeBase, whiskerRight_snd_assoc])
    (by
      rw [whiskerLeft_snd_assoc, hδ, hT₀.first, lift_whiskerRight_assoc, ← ha w₀,
        ← comp_whiskerRight_assoc, hA, const_comp, hp₁, whiskerRight_const_eq_snd])
    (by
      rw [whiskerLeft_snd_assoc, hδ, hT₀.last, lift_whiskerRight_assoc, ← hb w₀,
        ← comp_whiskerRight_assoc, hA, const_comp, hp₁, whiskerRight_const_eq_snd])
  -- the triangle over the given object
  let σw : (Δ[2] : SSet.{u}) ⟶ X := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ σ
  have hside : ∀ (i : Fin 3) (f : C ⊗ Δ[1] ⟶ X), (Δ[1] : SSet.{u}) ◁ stdSimplex.δ i ≫ σ =
      p ▷ Δ[1] ≫ f → stdSimplex.δ i ≫ σw = lift (SSet.const w) (𝟙 _) ≫ f := fun i f hf => by
    rw [← reassoc_of% (lift_const_comp_whiskerLeft_δ (stdSimplex.obj₀Equiv.symm 0) i), hf,
      lift_whiskerRight_assoc, const_comp, hp₀]
  let T : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ X := snd _ _ ≫ σw
  have hs : ∀ W : SSet.{u}, (c ▷ W) = snd (Δ[0] : SSet.{u}) W ≫
      lift (stdSimplex.isTerminalObj₀.from _ ≫ c) (𝟙 _) := fun W => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    rw [whiskerRight_fst, Category.assoc, lift_fst, ← Category.assoc]
    exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hT : IsCompositeTriangle w c T := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hσq, hs Δ[2], Category.assoc, lift_comp_compositeBase,
        lift_snd_assoc, Category.id_comp]
    · rw [whiskerLeft_snd_assoc, hside 2 a hσ₂, ha, hs Δ[1], Category.assoc]
    · rw [whiskerLeft_snd_assoc, hside 0 b hσ₀, hb, hs Δ[1], Category.assoc]
  refine ⟨T, hT, ?_⟩
  -- the long sides are equivalent as arrows of the total space
  let h : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ stdSimplex.δ 1 ≫ σ
  have hend : ∀ j : Fin 2, (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ h :
      (Δ[1] : SSet.{u}) ⟶ X) = stdSimplex.δ 1 ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ σ := fun j => by
    rw [← reassoc_of% (lift_const_comp_whiskerLeft_δ (stdSimplex.obj₀Equiv.symm j) (1 : Fin 3)),
      ← Category.assoc, comp_lift, lift_snd, lift_fst]
  have hlong₀ : SSet.yonedaEquiv (ι₀ ≫ h) = longEdge T := by
    rw [show (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from rfl, hend, longEdge,
      whiskerLeft_snd_assoc, lift_snd_assoc, Category.id_comp]
  have hlong₁ : SSet.yonedaEquiv (ι₁ ≫ h) = longEdge T₀ := by
    have hσ₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[2]) ≫ σ = σ₀ := by
      have h' := congrArg (lift (SSet.const
        (⟨stdSimplex.obj₀Equiv.symm 1, (CoherentNerve.Chains.mem_horn_one_iff 1 _).2
          fun _ => rfl⟩ : (A : SSet.{u}) _⦋0⦌)) (𝟙 Δ[2]) ≫ ·) hσA
      simp only [lift_whiskerRight_assoc, lift_snd_assoc, Category.id_comp, hA, comp_const]
        at h'
      exact h'
    rw [show (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from rfl, hend, hσ₁, longEdge, hδ]
  have hinv : InfinityCat.IsInvertibleTransformation h := fun k => by
    refine (isInvertibleEdge_iff_edge _).2 ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    have hk : lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫ h =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
          (Δ[1] : SSet.{u}) ◁ stdSimplex.δ 1 ≫ σ := by
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
    change X.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ h))
    rw [hk]
    have hmap : ∀ f : C ⟶ X, X.IsInvertibleEdge (SSet.yonedaEquiv (p ≫ f)) := fun f => by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (isInvertibleEdge_iff_edge (ε.map f)).1
        ⟨ε'.map f, ε''.map f,
          ⟨(s'.map f).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ f))⟩,
          ⟨(s''.map f).ofEq rfl rfl (congrArg Edge.edge (Edge.map_id _ f))⟩⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    · rw [show lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = ι₀
        from rfl, reassoc_of% (ι₀_whiskerLeft_δ_one (Δ[1] : SSet.{u})), hσ₂, ι₀_comp_assoc]
      exact hmap _
    · rw [show lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = ι₁
        from rfl, reassoc_of% (ι₁_whiskerLeft_δ_one (Δ[1] : SSet.{u})), hσ₀, ι₁_comp_assoc]
      exact hmap _
  have heq₀ : AreNaturallyEquivalent (ι₀ ≫ h) (ι₁ ≫ h) := ⟨h, rfl, rfl, hinv⟩
  have heq : AreNaturallyEquivalent (ι₁ ≫ h) (ι₀ ≫ h) := heq₀.symm
  rw [← hlong₀]
  exact IsCartesianEdge.of_areNaturallyEquivalent hq.1 heq (hlong₁.symm ▸ hcart₀)

/-- **The counit of a pointwise final extension is Cartesian**: at the end of a strongly initial
triple of `y`, the transport of the value at `y` of an extension `u` of `d` followed by its arrow
to the value of `d` is a Cartesian edge. -/
theorem exists_triangle_of_isPointwiseFinal
    (hlift : ∀ (e : S _⦋1⦌) (x : X _⦋0⦌), q.app _ x = S.δ 0 e →
      ∃ g : X _⦋1⦌, q.app _ g = e ∧ X.δ 0 g = x ∧ SSet.IsCartesianEdge q g)
    {u : (restrictionComma q v z d) _⦋0⦌} (hu : IsPointwiseFinal ((toComma q v z d).app _ u))
    {y : K _⦋0⦌} {c : (arrowTriples (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K) z) _⦋0⦌}
    (hc : IsStronglyInitial c) :
    ∃ t : X _⦋2⦌,
      X.δ 2 t = SSet.yonedaEquiv (lift (growEdge (SSet.yonedaEquiv.symm c) ≫ tripleEnd _ (𝟙 K))
        (SSet.const ((overObjects.base (restriction q z rfl) d).app _ u)) ≫ sectionFamily q _ _) ∧
      X.δ 0 t = SSet.yonedaEquiv (lift (SSet.const ((tripleEnd (SSet.const y) z).app _ c))
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          overObjects.homotopy (SSet.yonedaEquiv.symm u)) ≫ sectionFamily q _ _) ∧
      SSet.IsCartesianEdge q (X.δ 1 t) := by
  let c' : (Δ[0] : SSet.{u}) ⟶ arrowTriples (SSet.const y : Δ[0] ⟶ K) z :=
    SSet.yonedaEquiv.symm c
  obtain ⟨g, hgq, hg₀, hg⟩ := hlift (SSet.yonedaEquiv (arrowEdgeAt c' v))
    (SSet.yonedaEquiv (lift (c' ≫ tripleEnd _ z) (SSet.const d) ≫
      sectionFamily q _ _)) (by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sectionFamily_comp, lift_fst_assoc, baseAt_fst,
      Category.assoc, ← triple_comp, SSet.yonedaEquiv_const,
      ← SSet.yonedaEquiv_symm_app_vertex_one, Equiv.symm_apply_apply])
  have hk : SSet.yonedaEquiv.symm y ≫ 𝟙 K = (SSet.const y : Δ[0] ⟶ K) := by
    rw [Category.comp_id, SSet.yonedaEquiv_symm_zero]
  obtain ⟨T, hT, hcart⟩ := exists_isCartesianEdge_longEdge hq c' hc.leftAnodyne g hgq hg₀ hg
    (hu y _ hk)
  let σ : (Δ[2] : SSet.{u}) ⟶ X := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ T
  have hδ : ∀ i : Fin 3, X.δ i (SSet.yonedaEquiv σ) = SSet.yonedaEquiv
      (lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) ≫
        Δ[0] ◁ stdSimplex.δ i ≫ T) := fun i => by
    refine (yonedaEquiv_δ_comp i _).symm.trans (congrArg _ ?_)
    rw [lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc (stdSimplex.δ i), comp_lift,
      Category.comp_id]
    exact congrArg (fun t => lift t _ ≫ T) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨SSet.yonedaEquiv σ, ?_, ?_, ?_⟩
  · have hb : (overObjects.base (localRestrict q v z (𝟙 K)) (localValue q v z d (𝟙 K))).app _
        ((toComma q v z d).app _ u) = (restriction q (tripleEnd (𝟙 K) (𝟙 K)) rfl).app _
          ((overObjects.base (restriction q z rfl) d).app _ u) := by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
      refine congrArg (fun φ : restrictionComma q v z d ⟶ _ => φ.app (op ⦋0⦌) u) ?_
      unfold toComma restrictionSquare
      exact (Category.id_comp _).symm.trans
        ((overObjects.comp_mapSquare_base (𝟙 _)).trans (Category.id_comp _))
    rw [hδ, hT.first, lift_whiskerRight_assoc, ← sectionValue_map, sectionValue, hb,
      lift_const_restriction]
    simp only [growEdge, Category.assoc, ← Category.assoc (arrowTriplesMap _ _ _),
      arrowTriplesMap_end]
    refine congrArg _ ?_
    simp only [← Category.assoc]
    rw [comp_lift, comp_const, Category.comp_id]
  · have hb : arrowCurve ((toComma q v z d).app _ u) =
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          overObjects.homotopy (SSet.yonedaEquiv.symm u)) ≫
            restriction q (tripleEnd (𝟙 K) z) rfl := by
      rw [arrowCurve, ← SSet.yonedaEquiv_symm_comp, toComma, restrictionSquare,
        overObjects.homotopy_comp_mapSquare, Category.assoc]
    rw [hδ, hT.last, lift_whiskerRight_assoc, ← arrowValue_map, arrowValue, hb,
      MonoidalCategory.whiskerLeft_comp_assoc, restriction_family]
    refine congrArg _ ?_
    simp only [← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerRight_fst]
      rw [whiskerLeft_fst_assoc, whiskerRight_fst_assoc, lift_fst_assoc]
      simp only [Category.assoc, arrowTriplesMap_end]
      refine (congrArg (_ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans
        (SSet.yonedaEquiv_symm_zero _))).trans ?_
      exact comp_const _ _
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd, whiskerRight_snd]
      simp
  · rw [hδ]
    exact hcart

end LocalComma

end InfinityCat
