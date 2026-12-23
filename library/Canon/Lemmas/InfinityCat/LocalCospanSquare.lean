import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.LeftSectionsUnion
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.ObjectSubcomplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# Left fibrations local along cones over cospans with contractible feet

Let `W` be a left fibration over `B`, local along a cone over a cospan `l → o ← r`, with weakly
contractible fibres over `l` and `r`. The fibre over the apex is then the space of loops of the
fibre over `o`. So a map of two such fibrations with connected fibres over `o` is a weak
equivalence there if it is one over the apex, and the fibre over the apex has weakly contractible
loops at all points if it has them at one.

## Main definitions and results

* `InfinityCat.mapOver.evalFibre`: the value of maps over the base at a vertex.
* `SSet.IsLocalAlong.isWeakEquivalence_fibre_foot`: the comparison at the end of a cospan.
* `SSet.IsLocalAlong.exists_isWeakEquivalence_toUnit_loops_foot`: loops there under a contractible
  apex.
* `SSet.IsLocalAlong.isWeakEquivalence_toUnit_loops_apex`: homogeneity at the apex.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.mapOver

variable {K B W W' : SSet.{u}} (p : K ⟶ B) (q : W ⟶ B)

/-- The value of maps over the base at a vertex, in the fibre over its image. -/
def evalFibre (v : K _⦋0⦌) : mapOver p q ⟶ pullback q (SSet.const (X := Δ[0]) (p.app _ v)) :=
  precomp (SSet.const v) (SSet.const_comp _ _) q ≫ (pointIso q (p.app _ v)).hom

/-- The value at a vertex is natural in the target. -/
theorem postcomp_evalFibre {q' : W' ⟶ B} (v : K _⦋0⦌) (f : W ⟶ W') (hf : f ≫ q' = q) :
    postcomp p f hf ≫ evalFibre p q' v =
      evalFibre p q v ≫ pullback.map q (SSet.const (X := Δ[0]) (p.app _ v)) q' (SSet.const _)
        f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  rw [evalFibre, evalFibre, ← Category.assoc, postcomp_precomp (SSet.const v) _ f hf,
    Category.assoc, pointIso_hom_naturality _ f hf, Category.assoc]

/-- At a left anodyne vertex the value is a weak equivalence. -/
theorem isWeakEquivalence_evalFibre (hq : SSet.leftFibrations q) (v : K _⦋0⦌)
    (hv : SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) :
    HigherCat.IsWeakEquivalence (evalFibre p q v) := by
  let i : Over.mk (SSet.const (X := Δ[0]) (p.app _ v)) ⟶ Over.mk p :=
    Over.homMk (SSet.const v) (SSet.const_comp _ _)
  have := hq.kanComplex_mapOver (SSet.const (X := Δ[0]) (p.app _ v))
  have := hq.kanComplex_mapOver p
  have hi : IsEquivalence (precomp (SSet.const v) (SSet.const_comp v p) q) :=
    (SSet.isLocalAlong_iff_isEquivalence_precomp _ _).1
      (SSet.isLocalAlong_of_leftAnodyne i hv (W := Over.mk q) hq)
  rw [SSet.isEquivalence_iff_isWeakEquivalence] at hi
  exact hi.comp (HigherCat.isWeakEquivalence_of_isIso _)

end InfinityCat.mapOver

namespace SSet

open InfinityCat InfinityCat.mapOver

/-- Where two full subsets of a nerve meet is the full subset of the common objects. -/
theorem objectSubcomplex_inf {I : Type} [SmallCategory I] (P Q : Set I) :
    objectSubcomplex.{u} P ⊓ objectSubcomplex Q = objectSubcomplex (P ∩ Q) := by
  ext d x
  change (x ∈ (objectSubcomplex P).obj d ∧ x ∈ (objectSubcomplex Q).obj d) ↔ _
  simp only [mem_objectSubcomplex_iff, Set.mem_inter_iff, forall_and]

/-- The vertex of an object that maps to all objects of a full subset is left anodyne. -/
theorem leftAnodyne_const_of_eq {I : Type} [SmallCategory I] [Quiver.IsThin I] {P : Set I}
    {S : (nerve (AsSmall.{u} I)).Subcomplex} (hS : S = objectSubcomplex P) {z : I} (hz : z ∈ P)
    (h : ∀ p ∈ P, Nonempty (z ⟶ p)) :
    ∃ v : (S : SSet.{u}) _⦋0⦌, v.1 = ComposableArrows.mk₀ (AsSmall.up.obj z) ∧
      leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (S : SSet.{u})) := by
  subst hS
  refine ⟨objectVertex hz, rfl, ?_⟩
  rw [← SSet.yonedaEquiv_symm_zero]
  exact leftAnodyne_objectSubcomplex hz h

variable {B : SSet.{u}}

/-- The objects of the left leg of a cospan. -/
abbrev leftLeg : (nerve (AsSmall.{u, 0, 0} WalkingCospan)).Subcomplex :=
  objectSubcomplex {c | c ≠ WalkingCospan.right}

/-- The objects of the right leg of a cospan. -/
abbrev rightLeg : (nerve (AsSmall.{u, 0, 0} WalkingCospan)).Subcomplex :=
  objectSubcomplex {c | c ≠ WalkingCospan.left}

/-- The legs cover the cospan. -/
theorem leftLeg_sup_rightLeg : leftLeg.{u} ⊔ rightLeg = ⊤ := by
  refine eq_top_iff.2 fun d x _ => ?_
  change x ∈ (leftLeg.{u}).obj d ∨ x ∈ (rightLeg.{u}).obj d
  simp only [mem_objectSubcomplex_iff, Set.mem_ofPred_eq]
  have g : ∀ i j, i ≤ j → Nonempty
      (AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj i) ⟶
        AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj j)) := fun i j h =>
    ⟨AsSmall.down.map ((x : ComposableArrows _ d.unop.len).map (homOfLE h))⟩
  by_contra hx
  push Not at hx
  obtain ⟨⟨i, hi⟩, j, hj⟩ := hx
  rcases le_total i j with h | h
  · obtain ⟨f⟩ := g i j h
    rw [hi, hj] at f
    nomatch f
  · obtain ⟨f⟩ := g j i h
    rw [hi, hj] at f
    nomatch f

/-- The vertices that generate the legs and their common end. -/
theorem exists_leg_vertices :
    (∃ v : (leftLeg.{u} : SSet.{u}) _⦋0⦌,
        v.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left) ∧
        leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (leftLeg : SSet.{u}))) ∧
      (∃ v : (rightLeg.{u} : SSet.{u}) _⦋0⦌,
        v.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right) ∧
        leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ (rightLeg : SSet.{u}))) ∧
      ∃ v : ((leftLeg.{u} ⊓ rightLeg : _) : SSet.{u}) _⦋0⦌,
        v.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one) ∧
        leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶
          ((leftLeg ⊓ rightLeg : _) : SSet.{u})) := by
  refine ⟨leftAnodyne_const_of_eq rfl (z := WalkingCospan.left) nofun ?_,
    leftAnodyne_const_of_eq rfl (z := WalkingCospan.right) nofun ?_,
    leftAnodyne_const_of_eq (objectSubcomplex_inf _ _) (z := WalkingCospan.one)
      ⟨nofun, nofun⟩ ?_⟩
  · rintro (_ | _ | _) hc
    exacts [⟨WalkingCospan.Hom.inl⟩, ⟨𝟙 _⟩, (hc rfl).elim]
  · rintro (_ | _ | _) hc
    exacts [⟨WalkingCospan.Hom.inr⟩, (hc rfl).elim, ⟨𝟙 _⟩]
  · rintro (_ | _ | _) hc
    exacts [⟨𝟙 _⟩, (hc.2 rfl).elim, (hc.1 rfl).elim]

variable {T' : Over B} {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ B} {W W' : Over B}

/-- The three parts of maps from a cospan with contractible feet: a fibre product of contractible
spaces along a fibration, with base the fibre over the common end. -/
theorem exists_cospanParts (hW : leftFibrations W.hom)
    (hl : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left)))))))
    (hr : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right))))))) :
    IsPullback (precomp leftLeg.ι (rfl : leftLeg.ι ≫ D = _) W.hom)
        (precomp rightLeg.ι (rfl : rightLeg.ι ≫ D = _) W.hom)
        (precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
          (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _) W.hom)
        (precomp (Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _))
          (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ rightLeg.ι ≫ D = _) W.hom) ∧
      HigherCat.IsWeakEquivalence (toUnit (mapOver (leftLeg.ι ≫ D) W.hom)) ∧
      HigherCat.IsWeakEquivalence (toUnit (mapOver (rightLeg.ι ≫ D) W.hom)) := by
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, -⟩ := exists_leg_vertices.{u}
  refine ⟨isPullback_precomp_union W.hom D leftLeg_sup_rightLeg _ _, ?_, ?_⟩
  · refine (HigherCat.isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_evalFibre (leftLeg.ι ≫ D) W.hom hW vl al)).2 ?_
    change HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (D.app _ vl.1))))
    rwa [hvl]
  · refine (HigherCat.isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_evalFibre (rightLeg.ι ≫ D) W.hom hW vr ar)).2 ?_
    change HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (D.app _ vr.1))))
    rwa [hvr]

variable {j : Over.mk D ⟶ T'} {t' : T'.left _⦋0⦌}

/-- **The end of a cospan with contractible feet.** A map of left fibrations local along a cone
over the cospan, with connected fibres over its end and a weak equivalence on the fibres over the
apex, is one on the fibres over the end. -/
theorem IsLocalAlong.isWeakEquivalence_fibre_foot (hW : leftFibrations W.hom)
    (hW' : leftFibrations W'.hom) (hj : IsLocalAlong j W) (hj' : IsLocalAlong j W')
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ T'.left)) (f : W ⟶ W')
    (hl : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left)))))))
    (hr : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right)))))))
    (hl' : HigherCat.IsWeakEquivalence (toUnit (pullback W'.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left)))))))
    (hr' : HigherCat.IsWeakEquivalence (toUnit (pullback W'.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right)))))))
    [Subsingleton (π₀ (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))))))]
    [Subsingleton (π₀ (pullback W'.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))))))]
    (h : HigherCat.IsWeakEquivalence (overFibreMap f (T'.hom.app _ t'))) :
    HigherCat.IsWeakEquivalence (overFibreMap f
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW'.kanComplex_mapOver g
  obtain ⟨-, -, vo, hvo, ao⟩ := exists_leg_vertices.{u}
  obtain ⟨sq, hE₁, hE₂⟩ := exists_cospanParts hW hl hr
  obtain ⟨sq', hE₁', hE₂'⟩ := exists_cospanParts hW' hl' hr'
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  have := hW'.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  -- maps from the cospan
  have hω : HigherCat.IsWeakEquivalence (postcomp D f.left (Over.w f)) := by
    rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hj hj'
    refine HigherCat.IsWeakEquivalence.of_comp_left hj ?_
    refine (congrArg HigherCat.IsWeakEquivalence
      (postcomp_precomp j.left (Over.w j) f.left (Over.w f))).mp ?_
    refine HigherCat.IsWeakEquivalence.comp ?_ hj'
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_evalFibre T'.hom W'.hom hW' t' ht') ?_
    rw [postcomp_evalFibre]
    exact (isWeakEquivalence_evalFibre T'.hom W.hom hW t' ht').comp h
  -- the common end
  let b := (leftLeg.{u} ⊓ rightLeg).ι ≫ D
  have hev := isWeakEquivalence_evalFibre b W.hom hW vo ao
  have hev' := isWeakEquivalence_evalFibre b W'.hom hW' vo ao
  have hb : b.app _ vo = D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)) :=
    congrArg (fun x => D.app (op ⦋0⦌) x) hvo
  rw [← hb]
  have hS : Subsingleton (π₀ (mapOver b W.hom)) := by
    have : Subsingleton (π₀ (pullback W.hom (SSet.const (X := Δ[0]) (b.app _ vo)))) := by
      rw [hb]; infer_instance
    exact hev.bijective_mapπ₀.1.subsingleton
  have hS' : Subsingleton (π₀ (mapOver b W'.hom)) := by
    have : Subsingleton (π₀ (pullback W'.hom (SSet.const (X := Δ[0]) (b.app _ vo)))) := by
      rw [hb]; infer_instance
    exact hev'.bijective_mapπ₀.1.subsingleton
  obtain ⟨t⟩ := HigherCat.nonempty_fibreProduct sq hE₁ hE₂
  have hloops := (HigherCat.isWeakEquivalence_fibreProduct_iff sq hE₁ hE₂ sq' hE₁' hE₂'
    (ω := postcomp D f.left (Over.w f)) (α := postcomp _ f.left (Over.w f))
    (β := postcomp _ f.left (Over.w f)) (γ := postcomp b f.left (Over.w f))
    (postcomp_precomp _ _ _ _) (postcomp_precomp _ _ _ _) (postcomp_precomp _ _ _ _).symm
    (postcomp_precomp _ _ _ _).symm t).1 hω
  refine HigherCat.IsWeakEquivalence.of_comp_left hev ?_
  rw [← postcomp_evalFibre b W.hom vo f.left (Over.w f)]
  exact (HigherCat.isWeakEquivalence_of_connected_of_loops _ hloops).comp hev'

/-- Under a contractible apex the fibre over the end of a cospan with contractible feet has
weakly contractible loops at some point. -/
theorem IsLocalAlong.exists_isWeakEquivalence_toUnit_loops_foot (hW : leftFibrations W.hom)
    (hj : IsLocalAlong j W)
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ T'.left))
    (hl : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left)))))))
    (hr : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right)))))))
    (h : HigherCat.IsWeakEquivalence
      (toUnit (pullback W.hom (SSet.const (X := Δ[0]) (T'.hom.app _ t'))))) :
    ∃ y : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0])
        (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))),
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y)) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  obtain ⟨-, -, vo, hvo, ao⟩ := exists_leg_vertices.{u}
  obtain ⟨sq, hE₁, hE₂⟩ := exists_cospanParts hW hl hr
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hj
  have hT : HigherCat.IsWeakEquivalence (toUnit (mapOver D W.hom)) :=
    (HigherCat.isWeakEquivalence_toUnit_iff hj).1 ((HigherCat.isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_evalFibre T'.hom W.hom hW t' ht')).2 h)
  obtain ⟨z, -⟩ := hT.bijective_mapπ₀.2
    (π₀.mk (SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{u}))))
  obtain ⟨t₀, rfl⟩ := π₀.mk_surjective z
  have hx := (HigherCat.isWeakEquivalence_toUnit_fibreProduct_iff sq hE₁ hE₂ (SSet.const t₀)).1 hT
  let b := (leftLeg.{u} ⊓ rightLeg).ι ≫ D
  have hb : b.app _ vo = D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)) :=
    congrArg (fun x => D.app (op ⦋0⦌) x) hvo
  rw [← hb]
  have := kanComplex_fibre_of_leftFibration hW (b.app _ vo)
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  refine ⟨_, (HigherCat.isWeakEquivalence_toUnit_iff
    (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0])
      (isWeakEquivalence_evalFibre b W.hom hW vo ao)
      (Category.id_comp _).symm (Category.id_comp _).symm)).1 hx⟩

/-- **Homogeneity at the apex.** Over a cone on a cospan with contractible feet, weakly
contractible loops at one point of the fibre over the apex are there at every point. -/
theorem IsLocalAlong.isWeakEquivalence_toUnit_loops_apex (hW : leftFibrations W.hom)
    (hj : IsLocalAlong j W)
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ T'.left))
    (hl : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left)))))))
    (hr : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right)))))))
    {y : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) (T'.hom.app _ t'))}
    (h : HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y)))
    (y' : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) (T'.hom.app _ t'))) :
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y' y')) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := kanComplex_fibre_of_leftFibration hW (T'.hom.app _ t')
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  obtain ⟨sq, hE₁, hE₂⟩ := exists_cospanParts hW hl hr
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hj
  have he := isWeakEquivalence_evalFibre T'.hom W.hom hW t' ht'
  -- a point of the maps out of the cone over the given point of the fibre
  obtain ⟨z, hz⟩ := he.bijective_mapπ₀.2 (π₀.mk (SSet.yonedaEquiv y))
  obtain ⟨m, rfl⟩ := π₀.mk_surjective z
  rw [mapπ₀_mk] at hz
  have hpt : HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback
      ((SSet.const m : (Δ[0] : SSet.{u}) ⟶ _) ≫ evalFibre T'.hom W.hom t')
      ((SSet.const m : (Δ[0] : SSet.{u}) ⟶ _) ≫ evalFibre T'.hom W.hom t'))) := by
    refine HigherCat.isWeakEquivalence_toUnit_loops_congr ?_ h
    rw [hz.symm, SSet.const_comp, SSet.yonedaEquiv_const]
  have transfer : ∀ {K L : SSet.{u}} [KanComplex K] [KanComplex L] {φ : K ⟶ L},
      HigherCat.IsWeakEquivalence φ → ∀ x : Δ[0] ⟶ K,
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback x x)) ↔
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback (x ≫ φ) (x ≫ φ))) := fun hφ x =>
    HigherCat.isWeakEquivalence_toUnit_iff
      (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
        (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0]) hφ
        (Category.id_comp _).symm (Category.id_comp _).symm)
  rw [← transfer he, transfer hj] at hpt
  exact HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' he
    (HigherCat.isWeakEquivalence_toUnit_loops_of_isWeakEquivalence hj
      (HigherCat.isWeakEquivalence_toUnit_loops_fibreProduct sq hE₁ hE₂ hpt)) y'

end SSet

end
