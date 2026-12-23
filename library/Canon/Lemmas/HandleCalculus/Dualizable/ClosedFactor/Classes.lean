/-
Classes of bordisms between bordisms of dimension one, times a closed manifold.
-/
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Seam
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Two
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus

/-!
# Products with a closed manifold and the compositions

The product with a closed manifold carries gluings of bordisms of dimension one to gluings, and
bordisms between them that are equivalent to equivalent ones, so it is defined on classes.  It
carries vertical and horizontal composites to composites and the classes of mapping cylinders to
the classes of mapping cylinders.

## Main definitions

* `HandleCalculus.ClosedFactor.collarDiffeo p S`: the product of an isomorphism of bordisms with
  the identity of `S`.
* `HandleCalculus.ClosedFactor.classMap S a`: the class of the products.

## Main results

* `isGluing_bordism`, `classMap_vcomp`, `classMap_hcomp`, `classMap_id`, `classMap_ofDiffeo`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace HandleCalculus.ClosedFactor

open BordismB BordismB.TwoBordism

variable {k : ℕ} {M N P : ClosedOrientedManifold 0}

/-- The inclusion of a piece of a composite times the identity of `S`. -/
def bordismLift {M' N' : ClosedOrientedManifold 0} {f : BordismB M N} {g : BordismB M' N'}
    (S : ClosedOrientedManifold k) (j : f.carrier → g.carrier) :
    (bordism f S).carrier → (bordism g S).carrier :=
  lift (bordismDiffeo f S) (bordismDiffeo g S) j

/-- The product with the identity of `S` of a map of bordisms, read in the product. -/
theorem bordismDiffeo_bordismLift {M' N' : ClosedOrientedManifold 0} {f : BordismB M N}
    {g : BordismB M' N'} (S : ClosedOrientedManifold k) (j : f.carrier → g.carrier)
    (x : (bordism f S).carrier) :
    bordismDiffeo g S (bordismLift S j x) =
      (j (bordismDiffeo f S x).1, (bordismDiffeo f S x).2) :=
  lift_apply _ _ _ _

/-- A product with the identity of `S` carries one collar times `S` to another when the map
carries one collar to the other at the corresponding points. -/
theorem bordismLift_collar {M' N' L L' : ClosedOrientedManifold 0} {f : BordismB M N}
    {g : BordismB M' N'} (S : ClosedOrientedManifold k) (j : f.carrier → g.carrier)
    (c : EuclideanHalfSpace 1 × L.carrier → f.carrier)
    (c' : EuclideanHalfSpace 1 × L'.carrier → g.carrier)
    (p : EuclideanHalfSpace 1 × (obj L S).carrier)
    (p' : EuclideanHalfSpace 1 × (obj L' S).carrier)
    (h : j (c (p.1, (objDiffeo L S p.2).1)) =
      c' (p'.1, (objDiffeo L' S p'.2).1))
    (h' : (objDiffeo L S p.2).2 =
      (objDiffeo L' S p'.2).2) :
    bordismLift S j (bordismCollar f S c p) = bordismCollar g S c' p' :=
  lift_lift_eq _ _ _ _ h h'

/-- **The product of a gluing with a closed manifold is a gluing.** -/
theorem isGluing_bordism {f : BordismB M N} {g : BordismB N P} {X : BordismB M P}
    {j₁ : f.carrier → X.carrier} {j₂ : g.carrier → X.carrier} (h : IsGluing f g X j₁ j₂)
    (S : ClosedOrientedManifold k) :
    IsGluing (bordism f S) (bordism g S) (bordism X S) (bordismLift S j₁)
      (bordismLift S j₂) := by
  obtain ⟨ε, hε, hi⟩ := h.exists_inCollar
  obtain ⟨δ, hδ, ho⟩ := h.exists_outCollar
  refine IsGluing.mk (continuous_lift _ _ h.continuous_left)
    (continuous_lift _ _ h.continuous_right)
    (injective_lift _ _ h.injective_left)
    (injective_lift _ _ h.injective_right)
    (range_lift_union (bordismDiffeo f S) (bordismDiffeo g S) (bordismDiffeo X S)
      h.range_union)
    (lift_eq_lift_iff (objDiffeo N S)
      (bordismDiffeo f S) (bordismDiffeo g S) (bordismDiffeo X S) h.eq_iff)
    (fun w hw => isLocalDiffeomorphAt_lift _ _ (h.isLocalDiffeomorphAt_left _
      fun hm => hw ((mem_image_bordismCollar_iff f S).2 hm)))
    (fun w hw => ?_)
    (fun w hw => isLocalDiffeomorphAt_lift _ _ (h.isLocalDiffeomorphAt_right _
      fun hm => hw ((mem_image_bordismCollar_iff g S).2 hm)))
    (fun w hw => ?_)
    (isLocalDiffeomorphAt_seamBicollar_lift (objDiffeo N S)
      (bordismDiffeo f S) (bordismDiffeo g S) (bordismDiffeo X S)
      h.isLocalDiffeomorphAt_bicollar)
    ⟨ε, hε, fun p hp => bordismLift_collar S j₁ f.inCollar X.inCollar p p
      (hi (p.1, _) hp) rfl⟩
    ⟨δ, hδ, fun p hp => bordismLift_collar S j₂ g.outCollar X.outCollar p p
      (ho (p.1, _) hp) rfl⟩
  · have hm : (bordismDiffeo f S w).1 ∉ f.outCollar '' {p | p.1.1 0 = 0} := fun hm =>
      hw ((mem_image_bordismCollar_iff f S).2 hm)
    exact preservesAt_lift _ _ (preserves_bordismDiffeo f S)
      (preserves_bordismDiffeo X S) (h.preservesAt_left _ hm)
      ((h.isLocalDiffeomorphAt_left _ hm).mdifferentiableAt (by simp))
  · have hm : (bordismDiffeo g S w).1 ∉ g.inCollar '' {p | p.1.1 0 = 0} := fun hm =>
      hw ((mem_image_bordismCollar_iff g S).2 hm)
    exact preservesAt_lift _ _ (preserves_bordismDiffeo g S)
      (preserves_bordismDiffeo X S) (h.preservesAt_right _ hm)
      ((h.isLocalDiffeomorphAt_right _ hm).mdifferentiableAt (by simp))

/-- The product of an isomorphism of bordisms with the identity of `S`. -/
def collarDiffeo {f g : BordismB M N} (p : CollarDiffeo f g)
    (S : ClosedOrientedManifold k) : CollarDiffeo (bordism f S) (bordism g S) :=
  ⟨liftDiffeomorph (bordismDiffeo f S) (bordismDiffeo g S) p.toDiffeomorph,
    preserves_liftDiffeomorph (preserves_bordismDiffeo f S)
      (preserves_bordismDiffeo g S) p.preserves, by
      obtain ⟨ε, hε, h⟩ := p.inCollar
      exact ⟨ε, hε, fun q hq => bordismLift_collar S p f.inCollar g.inCollar q q
        (h (q.1, _) hq) rfl⟩, by
      obtain ⟨ε, hε, h⟩ := p.outCollar
      exact ⟨ε, hε, fun q hq => bordismLift_collar S p f.outCollar g.outCollar q q
        (h (q.1, _) hq) rfl⟩⟩

/-- The product of an isomorphism with the identity, on a point. -/
theorem collarDiffeo_apply {f g : BordismB M N} (p : CollarDiffeo f g)
    (S : ClosedOrientedManifold k) (x : (bordism f S).carrier) :
    collarDiffeo p S x = bordismLift S p x :=
  rfl

variable {f g h : BordismB M N}

/-- A point of a collar of `W × S`, read in the product. -/
theorem twoDiffeo_sourceCollar (W : TwoBordism f g) (S : ClosedOrientedManifold k)
    (p : EuclideanHalfSpace 1 × (bordism f S).carrier) :
    twoDiffeo W S ((two W S).sourceCollar p) =
      (W.sourceCollar (p.1, (bordismDiffeo f S p.2).1),
        (bordismDiffeo f S p.2).2) :=
  twoCollar_apply W S _ _ _

/-- A point of the collar of the target of `W × S`, read in the product. -/
theorem twoDiffeo_targetCollar (W : TwoBordism f g) (S : ClosedOrientedManifold k)
    (p : EuclideanHalfSpace 1 × (bordism g S).carrier) :
    twoDiffeo W S ((two W S).targetCollar p) =
      (W.targetCollar (p.1, (bordismDiffeo g S p.2).1),
        (bordismDiffeo g S p.2).2) :=
  twoCollar_apply W S _ _ _

/-- A point of the collar of the side over `M × S` of `W × S`, read in the product. -/
theorem twoDiffeo_inCollar (W : TwoBordism f g) (S : ClosedOrientedManifold k)
    (p : EuclideanHalfSpace 1 × (BordismB.cylinder (obj M S)).carrier) :
    twoDiffeo W S ((two W S).inCollar p) =
      (W.inCollar (p.1, (cylinderObjDiffeo M S p.2).1),
        (cylinderObjDiffeo M S p.2).2) :=
  twoCollar_apply W S _ _ _

/-- A point of the collar of the side over `N × S` of `W × S`, read in the product. -/
theorem twoDiffeo_outCollar (W : TwoBordism f g) (S : ClosedOrientedManifold k)
    (p : EuclideanHalfSpace 1 × (BordismB.cylinder (obj N S)).carrier) :
    twoDiffeo W S ((two W S).outCollar p) =
      (W.outCollar (p.1, (cylinderObjDiffeo N S p.2).1),
        (cylinderObjDiffeo N S p.2).2) :=
  twoCollar_apply W S _ _ _

/-- The product of a map of bordisms between bordisms with the identity of `S`. -/
def twoLift {M' N' : ClosedOrientedManifold 0} {f' g' : BordismB M' N'}
    {W : TwoBordism f g} {W' : TwoBordism f' g'} (S : ClosedOrientedManifold k)
    (j : W.carrier → W'.carrier) : (two W S).carrier → (two W' S).carrier :=
  lift (twoDiffeo W S) (twoDiffeo W' S) j

/-- A product with the identity of `S` carries one collar of a face times `S` to another when
the map carries one collar to the other at the corresponding points. -/
theorem twoLift_collar {M' N' : ClosedOrientedManifold 0} {f' g' : BordismB M' N'}
    {W : TwoBordism f g} {W' : TwoBordism f' g'} (S : ClosedOrientedManifold k)
    (j : W.carrier → W'.carrier) {F F' G G' : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace (0 + 1)) F] [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace (k + 1)) F'] [TopologicalSpace G]
    [ChartedSpace (EuclideanHalfSpace (0 + 1)) G] [TopologicalSpace G']
    [ChartedSpace (EuclideanHalfSpace (k + 1)) G']
    (d : F' ≃ₘ^∞⟮𝓡∂ (k + 1), (𝓡∂ (0 + 1)).prod (𝓡 k)⟯ F × S.carrier)
    (d' : G' ≃ₘ^∞⟮𝓡∂ (k + 1), (𝓡∂ (0 + 1)).prod (𝓡 k)⟯ G × S.carrier)
    (c : EuclideanHalfSpace 1 × F → W.carrier) (c' : EuclideanHalfSpace 1 × G → W'.carrier)
    (p : EuclideanHalfSpace 1 × F') (p' : EuclideanHalfSpace 1 × G')
    (h : j (c (p.1, (d p.2).1)) = c' (p'.1, (d' p'.2).1)) (h' : (d p.2).2 = (d' p'.2).2) :
    twoLift S j (twoCollar W S d c p) = twoCollar W' S d' c' p' :=
  lift_lift_eq _ _ _ _ h h'

/-- Equivalent bordisms between bordisms have equivalent products with a closed manifold. -/
theorem equiv_two {W W' : TwoBordism f g} (e : W.Equiv W')
    (S : ClosedOrientedManifold k) : (two W S).Equiv (two W' S) := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := e
  exact ⟨liftDiffeomorph (twoDiffeo W S) (twoDiffeo W' S) ψ,
    preserves_liftDiffeomorph (preserves_twoDiffeo W S)
      (preserves_twoDiffeo W' S) hψ, ε, hε,
    fun p hp => twoLift_collar S ψ
      (bordismDiffeo f S) (bordismDiffeo f S)
      W.sourceCollar W'.sourceCollar p p (hs (p.1, _) hp) rfl,
    fun p hp => twoLift_collar S ψ
      (bordismDiffeo g S) (bordismDiffeo g S)
      W.targetCollar W'.targetCollar p p (ht (p.1, _) hp) rfl,
    fun p hp => twoLift_collar S ψ
      (cylinderObjDiffeo M S) (cylinderObjDiffeo M S)
      W.inCollar W'.inCollar p p (hi (p.1, _) hp) rfl,
    fun p hp => twoLift_collar S ψ
      (cylinderObjDiffeo N S) (cylinderObjDiffeo N S)
      W.outCollar W'.outCollar p p (ho (p.1, _) hp) rfl⟩

/-- The product of a vertical gluing with a closed manifold is a vertical gluing. -/
theorem isVerticalGluing_two {W₁ : TwoBordism f g} {W₂ : TwoBordism g h}
    {X : TwoBordism f h} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (e : IsVerticalGluing W₁ W₂ X j₁ j₂) (S : ClosedOrientedManifold k) :
    IsVerticalGluing (two W₁ S) (two W₂ S) (two X S)
      (twoLift S j₁) (twoLift S j₂) := by
  obtain ⟨hseam, ⟨ε, hε, hs⟩, ⟨δ, hδ, ht⟩, κ₁, κ₂, η, hη, hin, hout⟩ := e
  exact ⟨isSeamGluing_lift (bordismDiffeo g S) (twoDiffeo W₁ S)
      (twoDiffeo W₂ S) (twoDiffeo X S) hseam (preserves_twoDiffeo W₁ S)
      (preserves_twoDiffeo W₂ S) (preserves_twoDiffeo X S),
    ⟨ε, hε, fun p hp => twoLift_collar S j₁
      (bordismDiffeo f S) (bordismDiffeo f S)
      W₁.sourceCollar X.sourceCollar p p (hs (p.1, _) hp) rfl⟩,
    ⟨δ, hδ, fun p hp => twoLift_collar S j₂
      (bordismDiffeo h S) (bordismDiffeo h S)
      W₂.targetCollar X.targetCollar p p (ht (p.1, _) hp) rfl⟩, κ₁, κ₂, η, hη,
    fun t u x hu => ⟨twoLift_collar S j₁
      (cylinderObjDiffeo M S) (cylinderObjDiffeo M S)
      W₁.inCollar X.inCollar (t, (cylinderDiffeomorph (obj M S)).symm (u, x))
      (t, (cylinderDiffeomorph (obj M S)).symm (κ₁ u, x)) (hin t u _ hu).1 rfl,
      twoLift_collar S j₂ (cylinderObjDiffeo M S) (cylinderObjDiffeo M S)
      W₂.inCollar X.inCollar (t, (cylinderDiffeomorph (obj M S)).symm (u, x))
      (t, (cylinderDiffeomorph (obj M S)).symm (κ₂ u, x)) (hin t u _ hu).2 rfl⟩,
    fun t u y hu => ⟨twoLift_collar S j₁
      (cylinderObjDiffeo N S) (cylinderObjDiffeo N S)
      W₁.outCollar X.outCollar (t, (cylinderDiffeomorph (obj N S)).symm (u, y))
      (t, (cylinderDiffeomorph (obj N S)).symm (κ₁ u, y)) (hout t u _ hu).1 rfl,
      twoLift_collar S j₂ (cylinderObjDiffeo N S) (cylinderObjDiffeo N S)
      W₂.outCollar X.outCollar (t, (cylinderDiffeomorph (obj N S)).symm (u, y))
      (t, (cylinderDiffeomorph (obj N S)).symm (κ₂ u, y)) (hout t u _ hu).2 rfl⟩⟩

/-- The product of a horizontal gluing with a closed manifold is a horizontal gluing, over the
products of the gluings. -/
theorem isHorizontalGluing_two {f' g' : BordismB N P} {A B : BordismB M P}
    {W : TwoBordism f g} {W' : TwoBordism f' g'} {X : TwoBordism A B}
    {a₁ : f.carrier → A.carrier} {a₂ : f'.carrier → A.carrier} {b₁ : g.carrier → B.carrier}
    {b₂ : g'.carrier → B.carrier} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (e : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j') (S : ClosedOrientedManifold k) :
    IsHorizontalGluing (two W S) (two W' S) (two X S)
      (bordismLift S a₁) (bordismLift S a₂)
      (bordismLift S b₁) (bordismLift S b₂)
      (twoLift S j) (twoLift S j') := by
  obtain ⟨hA, hB, hseam, ⟨ε, hε, hi⟩, ⟨δ, hδ, ho⟩, ⟨η, hη, hsrc⟩, ⟨θ, hθ, htgt⟩⟩ := e
  refine ⟨isGluing_bordism hA S, isGluing_bordism hB S,
    isSeamGluing_lift (cylinderObjDiffeo N S) (twoDiffeo W S)
      (twoDiffeo W' S) (twoDiffeo X S) hseam (preserves_twoDiffeo W S)
      (preserves_twoDiffeo W' S) (preserves_twoDiffeo X S),
    ⟨ε, hε, fun p hp => twoLift_collar S j
      (cylinderObjDiffeo M S) (cylinderObjDiffeo M S)
      W.inCollar X.inCollar p p (hi (p.1, _) hp) rfl⟩,
    ⟨δ, hδ, fun p hp => twoLift_collar S j'
      (cylinderObjDiffeo P S) (cylinderObjDiffeo P S)
      W'.outCollar X.outCollar p p (ho (p.1, _) hp) rfl⟩,
    ⟨η, hη, fun t ht => ⟨fun p => ?_, fun p => ?_⟩⟩,
    ⟨θ, hθ, fun t ht => ⟨fun p => ?_, fun p => ?_⟩⟩⟩
  · refine twoLift_collar S j (bordismDiffeo f S)
      (bordismDiffeo A S) W.sourceCollar X.sourceCollar (t, p)
      (t, bordismLift S a₁ p) ?_ ?_
    all_goals simp only [bordismDiffeo_bordismLift]
    exact (hsrc t ht).1 _
  · refine twoLift_collar S j' (bordismDiffeo f' S)
      (bordismDiffeo A S) W'.sourceCollar X.sourceCollar (t, p)
      (t, bordismLift S a₂ p) ?_ ?_
    all_goals simp only [bordismDiffeo_bordismLift]
    exact (hsrc t ht).2 _
  · refine twoLift_collar S j (bordismDiffeo g S)
      (bordismDiffeo B S) W.targetCollar X.targetCollar (t, p)
      (t, bordismLift S b₁ p) ?_ ?_
    all_goals simp only [bordismDiffeo_bordismLift]
    exact (htgt t ht).1 _
  · refine twoLift_collar S j' (bordismDiffeo g' S)
      (bordismDiffeo B S) W'.targetCollar X.targetCollar (t, p)
      (t, bordismLift S b₂ p) ?_ ?_
    all_goals simp only [bordismDiffeo_bordismLift]
    exact (htgt t ht).2 _

/-- The product of the mapping cylinder of an isomorphism with `S` is the mapping cylinder of the
product. -/
theorem mappingCylinder_two_equiv (p : CollarDiffeo f g)
    (S : ClosedOrientedManifold k) :
    (two (mappingCylinder p.toDiffeomorph p.preserves p.inCollar p.outCollar) S).Equiv
      (mappingCylinder (collarDiffeo p S).toDiffeomorph (collarDiffeo p S).preserves
        (collarDiffeo p S).inCollar (collarDiffeo p S).outCollar) := by
  let d := twoDiffeo (mappingCylinder p.toDiffeomorph p.preserves p.inCollar p.outCollar) S
  let e := dom (𝓡∂ 1) (Icc (0 : ℝ) 1) (bordismDiffeo f S)
  refine ⟨d.trans e.symm, Manifold.Orientation.Preserves.diffeomorph_trans
      (preserves_twoDiffeo _ S)
      (preserves_dom (Manifold.Orientation.icc 0 1)
        (preserves_bordismDiffeo f S)).diffeomorph_symm,
    1, one_pos, fun q _ => e.injective ?_, fun q _ => e.injective ?_, fun q _ => e.injective ?_,
    fun q _ => e.injective ?_⟩
  all_goals refine (e.apply_symm_apply _).trans ?_
  · exact twoDiffeo_sourceCollar _ S q
  · refine (twoDiffeo_targetCollar _ S q).trans (Prod.ext (Prod.ext rfl ?_) ?_)
    · exact (congrArg Prod.fst (lift_apply (bordismDiffeo g S)
        (bordismDiffeo f S) p.symm q.2)).symm
    · exact (congrArg Prod.snd (lift_apply (bordismDiffeo g S)
        (bordismDiffeo f S) p.symm q.2)).symm
  · refine (twoDiffeo_inCollar _ S q).trans (Prod.ext (Prod.ext rfl ?_) ?_)
    · exact (congrArg Prod.fst (bordismDiffeo_inCollar f S
        (q.1, (cylinderDiffeomorph (obj M S) q.2).2))).symm
    · exact (congrArg Prod.snd (bordismDiffeo_inCollar f S
        (q.1, (cylinderDiffeomorph (obj M S) q.2).2))).symm
  · refine (twoDiffeo_outCollar _ S q).trans (Prod.ext (Prod.ext rfl ?_) ?_)
    · exact (congrArg Prod.fst (bordismDiffeo_outCollar f S
        (q.1, (cylinderDiffeomorph (obj N S) q.2).2))).symm
    · exact (congrArg Prod.snd (bordismDiffeo_outCollar f S
        (q.1, (cylinderDiffeomorph (obj N S) q.2).2))).symm

/-- The class of the products of the bordisms in a class with a closed manifold. -/
def classMap (S : ClosedOrientedManifold k) (a : Class f g) :
    Class (bordism f S) (bordism g S) :=
  Quotient.map (fun W => two W S) (fun _ _ e => equiv_two e S) a

/-- The product with a closed manifold carries vertical composites to vertical composites. -/
theorem classMap_vcomp (S : ClosedOrientedManifold k) (a : Class f g) (b : Class g h) :
    classMap S (Class.vcomp a b) = Class.vcomp (classMap S a) (classMap S b) := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, e⟩ := Class.isVComp_vcomp a b
  rw [← hX]
  exact Class.IsVComp.eq_vcomp ⟨two W₁ S, two W₂ S, two X S, _, _, rfl, rfl,
    rfl, isVerticalGluing_two e S⟩

/-- The product with a closed manifold carries horizontal composites to horizontal composites,
over the products of the gluings. -/
theorem classMap_hcomp {f' g' : BordismB N P} {A B : BordismB M P}
    {a₁ : f.carrier → A.carrier} {a₂ : f'.carrier → A.carrier} {b₁ : g.carrier → B.carrier}
    {b₂ : g'.carrier → B.carrier} (S : ClosedOrientedManifold k)
    (hA : IsGluing f f' A a₁ a₂) (hB : IsGluing g g' B b₁ b₂) (a : Class f g)
    (b : Class f' g') :
    classMap S (Class.hcomp hA hB a b) =
      Class.hcomp (isGluing_bordism hA S) (isGluing_bordism hB S) (classMap S a) (classMap S b)
        := by
  obtain ⟨W, W', X, j, j', rfl, rfl, hX, e⟩ := Class.isHComp_hcomp hA hB a b
  rw [← hX]
  exact Class.IsHComp.eq_hcomp ⟨two W S, two W' S, two X S, _, _, rfl, rfl,
    rfl, isHorizontalGluing_two e S⟩ _ _

/-- The product of the class of a mapping cylinder is the class of the mapping cylinder of the
product. -/
theorem classMap_ofDiffeo (S : ClosedOrientedManifold k) (p : CollarDiffeo f g) :
    classMap S (Class.ofDiffeo p) = Class.ofDiffeo (collarDiffeo p S) :=
  Class.mk_eq_mk_iff.2 (mappingCylinder_two_equiv p S)

/-- The product of the class of a cylinder is the class of the cylinder over the product. -/
theorem classMap_id (S : ClosedOrientedManifold k) (f : BordismB M N) :
    classMap S (Class.id f) = Class.id (bordism f S) := by
  rw [← Class.ofDiffeo_refl, classMap_ofDiffeo, ← Class.ofDiffeo_refl]
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => (bordismDiffeo f S).injective ?_)
  exact bordismDiffeo_bordismLift S _ x

end HandleCalculus.ClosedFactor
