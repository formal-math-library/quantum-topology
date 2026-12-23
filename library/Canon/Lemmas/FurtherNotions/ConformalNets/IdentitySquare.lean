/-
The identity defect of a net is in general not isomorphic to its square.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.ColourChange
import Canon.Lemmas.FurtherNotions.FockNet.Net
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectAxioms
import Canon.Lemmas.VonNeumann.NormalHom.Factor
import Canon.Lemmas.ConformalNet.Dual.DefectIso

/-!
# The square of an identity defect

The fusion of the identity defect of a conformal net with itself holds the algebra of the gap
between the two defect points. An isomorphism of the fusion with the identity defect that is the
identity on white and on black intervals carries this algebra to elements that commute with both
colours, and so into the centre, for nothing sits at the colour change of an identity defect. For
the Fock net, whose algebras are factors and no scalars, there is no such isomorphism.

## Main results

* `FurtherNotions.ConformalNets.commute_gap`: the gap goes into the centre.
* `FurtherNotions.FockNet.isEmpty_iso_square`: for the Fock net there is no isomorphism.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BicolouredNet Set
open ConformalNet.BiInterval (standard)

noncomputable section

namespace FurtherNotions

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open FieldTheoryResults.ConformalNets FurtherNotions.ConformalNets

/-- **The gap between the two points goes into the centre** under an isomorphism of the square of
an identity defect with this defect. -/
theorem ConformalNets.commute_gap {A : Net} {F : BicolouredNet A A} (hA : A.IsConformal)
    (φ : Fusion (identity A) (identity A) F) (κ : DefectIso F (identity A)) {G : Interval}
    (f : Interval.Emb G standard.leftPart.oriented) (hf : ∀ t, 0 ≤ (f t : ℝ))
    (x : (A.alg G).Elements) (z : ((identity A).alg standard).Elements) :
    Commute (κ.hom standard (φ.left standard (A.map f x))) z := by
  have white : ∀ {K : Interval} (g : BiInterval.WhiteEmb K standard) (y : (A.alg K).Elements),
      (identity A).white g y * κ.hom standard (φ.left standard (A.map f x)) =
        κ.hom standard (φ.left standard (A.map f x)) * (identity A).white g y := fun g y => by
    rw [← κ.natural_white, FusionAxioms.white_eq φ g]
    refine FusionAxioms.map_comm (IsOrientedHom.of_hom (κ.hom standard))
      (FusionAxioms.map_comm (IsOrientedHom.of_hom (φ.left standard)) (hA.locality _ f ?_ y x))
    refine Set.disjoint_left.2 fun t ht ht' => ?_
    obtain ⟨u, hu⟩ := interior_subset ht
    obtain ⟨v, hv⟩ := interior_subset ht'
    have h : t = g.toFun u := hu.symm.trans (one_mul _)
    exact absurd (h ▸ hv ▸ hf v) (not_le.2 (g.neg u))
  have black : ∀ {K : Interval} (g : BiInterval.BlackEmb K standard) (y : (A.alg K).Elements),
      (identity A).black g y * κ.hom standard (φ.left standard (A.map f x)) =
        κ.hom standard (φ.left standard (A.map f x)) * (identity A).black g y := fun g y => by
    rw [← κ.natural_black, FusionAxioms.black_eq φ g]
    exact FusionAxioms.map_comm (IsOrientedHom.of_hom (κ.hom standard))
      (FusionAxioms.commute_left_right φ standard _ _).symm
  refine commute_of_isGeneratedBy (isGeneratedBy_colours hA standard) ?_ z
  rintro _ (h | h) <;> simp only [mem_iUnion] at h <;> obtain ⟨K, g, y, rfl⟩ := h
  · refine ⟨congrArg Subtype.val (white g y), ?_⟩
    have h := white g (star y)
    rw [((identity A).white_oriented g).map_star] at h
    exact congrArg Subtype.val h
  · refine ⟨congrArg Subtype.val (black g y), ?_⟩
    have h := black g (star y)
    rw [((identity A).black_oriented g).map_star] at h
    exact congrArg Subtype.val h

/-- The algebras of the Fock net are not commutative. -/
theorem FockNet.exists_mul_ne_mul (I : Interval) :
    ∃ x y : (net.alg I).Elements, x * y ≠ y * x := by
  by_contra h
  push Not at h
  let m := (I.lo + I.hi) / 2
  have hm : m < I.hi := by
    have := I.lt
    show (I.lo + I.hi) / 2 < I.hi
    linarith
  have hm' : I.lo < m := by
    have := I.lt
    show I.lo < (I.lo + I.hi) / 2
    linarith
  refine not_surjective_map
    (Interval.Emb.incl (I := I.initial hm') (J := I) (le_refl I.lo) hm.le) (fun e => ?_) fun x => ?_
  · have h' : I.hi ∈ Icc I.lo m :=
      Interval.Emb.range_incl (I := I.initial hm') (J := I) (le_refl I.lo) hm.le ▸ e.ge
        ⟨I.lt.le, le_refl I.hi⟩
    exact absurd h'.2 (not_le.2 hm)
  · obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 (isIrreducible I) x.1 x.2
      (mem_commutant_iff.2 fun y hy => congrArg Subtype.val (h ⟨y, hy⟩ x))
    exact ⟨c • 1, (map_smul _ _ _).trans ((congrArg (c • ·) (net.map_one _)).trans
      (Subtype.ext hc.symm))⟩

/-- **The identity defect of the Fock net is not isomorphic to its square** over the identities of
the net. -/
theorem FockNet.isEmpty_iso_square {F : BicolouredNet FockNet.net FockNet.net}
    (φ : Fusion (identity FockNet.net) (identity FockNet.net) F) :
    IsEmpty (DefectIso F (identity FockNet.net)) := ⟨fun κ => by
  let G : Interval := ⟨0, 1 / 3, by norm_num⟩
  let f : Interval.Emb G standard.leftPart.oriented :=
    Interval.Emb.incl (show (-1 : ℝ) ≤ 0 by norm_num) (le_refl (1 / 3 : ℝ))
  let κ' := (κ.hom standard).toStarAlgHom
  let l := (φ.left standard).toStarAlgHom
  have : Nontrivial (F.alg standard).space := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨x, y, hxy⟩ := exists_mul_ne_mul standard.oriented
    obtain ⟨x, rfl⟩ := (κ.bijective standard).2 x
    obtain ⟨y, rfl⟩ := (κ.bijective standard).2 y
    exact hxy (congrArg (fun w => κ' w * κ' y) (Subtype.ext (Subsingleton.elim x.1 y.1)) |>.trans
      (congrArg (fun w => κ' y * κ' w) (Subtype.ext (Subsingleton.elim y.1 x.1))))
  have hφ : Function.Injective l := fun a b h =>
    IsNormalMap.injective_of_isFactorB (φ.left standard).rep (φ.left standard).isNormalMap_rep
      (isFactor_iff_isFactorB.1 (isIrreducible _)) (congrArg Subtype.val h)
  obtain ⟨x, y, hxy⟩ := exists_mul_ne_mul G
  have h := (commute_gap isConformal φ κ f (fun t => t.2.1) x (κ' (l (net.map f y)))).eq
  have h₁ : l (net.map f x) * l (net.map f y) = l (net.map f y) * l (net.map f x) :=
    (κ.bijective standard).1 ((map_mul κ' _ _).trans (h.trans (map_mul κ' _ _).symm))
  have h₂ : net.map f x * net.map f y = net.map f y * net.map f x :=
    hφ ((map_mul l _ _).trans (h₁.trans (map_mul l _ _).symm))
  have hf : f.IsPreserving := fun _ _ h => h
  exact hxy (net.map_injective f ((net.map_mul f hf x y).trans
    (h₂.trans (net.map_mul f hf y x).symm)))⟩

end FurtherNotions
