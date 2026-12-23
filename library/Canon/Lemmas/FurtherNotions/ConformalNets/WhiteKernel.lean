/-
The maps of a defect on intervals of one colour: injective over irreducible nets, not in general.
-/
import Canon.Lemmas.ConformalNet.Dual.IdentityDefect
import Canon.Lemmas.ConformalNet.Summand
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SmallExamples
import Canon.Lemmas.VonNeumann.NormalHom.Factor

/-!
# The kernels of the maps of a defect on intervals of one colour

Isotony of a defect concerns the genuinely bicoloured intervals. Over irreducible nets the maps of
white and of black intervals are injective too, but a summand of a net gives a defect from the whole
net on which the other summands act as zero.

## Main results

* `FurtherNotions.ConformalNets.injective_white`, `FurtherNotions.ConformalNets.injective_black`: the maps
  over irreducible nets are injective.
* `FurtherNotions.ConformalNets.summandDefect`: the identity defect of a summand, from the whole net.
* `FurtherNotions.ConformalNets.exists_isDefect_not_injective_white`: a defect between conformal nets
  with no injective map of white intervals.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.SmallNets

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- An oriented homomorphism from a factor to an algebra on a nonzero space is injective, if it is
multiplicative. -/
theorem injective_of_isOrientedHom {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (h : IsOrientedHom p φ) (hp : p) (hM : M.alg.IsFactor)
    [Nontrivial N.space] : Function.Injective φ := by
  let f : M.alg.toStarSubalgebra →⋆ₐ[ℂ] (N.space →L[ℂ] N.space) :=
    { toFun := fun x => (φ x : N.Elements)
      map_one' := congrArg Subtype.val h.map_one
      map_mul' := fun x y => congrArg Subtype.val (h.map_mul hp x y)
      map_zero' := congrArg Subtype.val (map_zero φ)
      map_add' := fun x y => congrArg Subtype.val (map_add φ x y)
      commutes' := fun c => by
        show ((φ (algebraMap ℂ M.alg.toStarSubalgebra c) : N.Elements) : N.space →L[ℂ] N.space) = _
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact congrArg Subtype.val ((map_smul φ c 1).trans (congrArg (c • ·) h.map_one))
      map_star' := fun x => congrArg Subtype.val (h.map_star x) }
  exact fun x y hxy => IsNormalMap.injective_of_isFactorB f h.normal (isFactor_iff_isFactorB.1 hM)
    (congrArg Subtype.val hxy)

variable {A B : Net} (D : BicolouredNet A B) {K : Interval} {I : BiInterval}

/-- The algebra of the oppositely oriented interval acts on a nonzero space. -/
theorem nontrivial_reverse [Nontrivial (D.alg I).space] : Nontrivial (D.alg I.reverse).space := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h1 : (1 : (D.alg I).Elements) = 0 :=
    D.map_injective I.flip (Subtype.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _))
  exact one_ne_zero (α := (D.alg I).space →L[ℂ] (D.alg I).space) (congrArg Subtype.val h1)

/-- **Over an irreducible net the maps of white intervals in a defect are injective**, the zero
algebra being excluded. -/
theorem injective_white (hA : A.IsIrreducible) [Nontrivial (D.alg I).space]
    (g : BiInterval.WhiteEmb K I) : Function.Injective (D.white g) := by
  by_cases hg : g.IsPreserving
  · exact injective_of_isOrientedHom (D.white_oriented g) hg (hA K)
  have := nontrivial_reverse D (I := I)
  have hg' : (I.flip.compWhite g).IsPreserving := by
    unfold BiInterval.WhiteEmb.IsPreserving at hg ⊢
    show g.toEmb.IsPreserving ↔ (!I.positive) = true
    cases h : I.positive <;> simp_all
  exact fun x y hxy => injective_of_isOrientedHom (D.white_oriented _) hg' (hA K) (by
    rw [D.map_white, D.map_white, hxy])

/-- **Over an irreducible net the maps of black intervals in a defect are injective**, the zero
algebra being excluded. -/
theorem injective_black (hB : B.IsIrreducible) [Nontrivial (D.alg I).space]
    (g : BiInterval.BlackEmb K I) : Function.Injective (D.black g) := by
  by_cases hg : g.IsPreserving
  · exact injective_of_isOrientedHom (D.black_oriented g) hg (hB K)
  have := nontrivial_reverse D (I := I)
  have hg' : (I.flip.compBlack g).IsPreserving := by
    unfold BiInterval.BlackEmb.IsPreserving at hg ⊢
    show g.toEmb.IsPreserving ↔ (!I.positive) = true
    cases h : I.positive <;> simp_all
  exact fun x y hxy => injective_of_isOrientedHom (D.black_oriented _) hg' (hB K) (by
    rw [D.map_black, D.map_black, hxy])

/-- An oriented homomorphism after the projection of a net onto a summand. -/
theorem isOrientedHom_comp_projection (P : Net.CentralFamily A) {N : VonNeumannAlgCat.{0}}
    {p : Prop} {φ : (P.summand.alg K).Elements →ₗ[ℂ] N.Elements} (h : IsOrientedHom p φ) :
    IsOrientedHom p (φ ∘ₗ (P.projection K).toAlgHom.toLinearMap) where
  map_one := (congrArg φ (map_one (P.projection K))).trans h.map_one
  map_star x := (congrArg φ (map_star (P.projection K) x)).trans (h.map_star _)
  map_mul hp x y := (congrArg φ (map_mul (P.projection K) x y)).trans (h.map_mul hp _ _)
  map_mul_rev hp x y := (congrArg φ (map_mul (P.projection K) x y)).trans (h.map_mul_rev hp _ _)
  normal := h.normal.comp_map (isNormalMap_cornerMap (P.proj_mem_centreAlgebra K))

/-- **The identity defect of a summand, as a defect from the whole net**: the net acts through the
projection onto the summand, and the rest of it as zero. -/
def summandDefect (P : Net.CentralFamily A) : BicolouredNet A P.summand where
  alg := (BicolouredNet.identity P.summand).alg
  map := (BicolouredNet.identity P.summand).map
  white {K _} g := (BicolouredNet.identity P.summand).white g ∘ₗ
    (P.projection K).toAlgHom.toLinearMap
  black := (BicolouredNet.identity P.summand).black
  map_oriented := (BicolouredNet.identity P.summand).map_oriented
  white_oriented g :=
    isOrientedHom_comp_projection P ((BicolouredNet.identity P.summand).white_oriented g)
  black_oriented := (BicolouredNet.identity P.summand).black_oriented
  map_injective := (BicolouredNet.identity P.summand).map_injective
  map_id := (BicolouredNet.identity P.summand).map_id
  map_comp := (BicolouredNet.identity P.summand).map_comp
  white_comp g f x := ((BicolouredNet.identity P.summand).white_comp g f _).trans
    (congrArg _ (P.summand_map_projection f x))
  black_comp := (BicolouredNet.identity P.summand).black_comp
  map_white f g _ := (BicolouredNet.identity P.summand).map_white f g _
  map_black := (BicolouredNet.identity P.summand).map_black

/-- The projection onto a summand does not change the set of values of a map on it. -/
theorem range_comp_projection (P : Net.CentralFamily A) {X : Type*}
    (φ : (P.summand.alg K).Elements → X) :
    Set.range (fun x => φ (P.projection K x)) = Set.range φ :=
  (P.projection_surjective K).range_comp φ

/-- **It is a defect** when the net is conformal. -/
theorem isDefect_summandDefect (hA : A.IsConformal) (P : Net.CentralFamily A) :
    (summandDefect P).IsDefect := by
  have h := (P.isConformal_summand hA).isDefect_identity
  refine ⟨fun f g hd x _ => h.locality_white f g hd x _, h.locality_black,
    fun f g hd _ _ => h.locality_white_white f g hd _ _, h.locality_black_black,
    fun f g _ y => h.locality_white_black f g _ y, h.additivity, fun f g hc => ?_,
    h.additivity_black, fun I m hl hm hp => ?_, h.vacuumSectorHi⟩
  · rw [show (Set.range fun y => ((summandDefect P).white g y).1) = _ from
      range_comp_projection P fun y => ((BicolouredNet.identity P.summand).white g y).1]
    exact h.additivity_white f g hc
  · obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := h.vacuumSectorLo I hl hm hp
    refine ⟨S, Φ.comp (P.projection _), hΦ.comp_map
      (isNormalMap_cornerMap (P.proj_mem_centreAlgebra _)), fun x => ?_, fun x => ?_⟩
    · exact (congrArg Φ (P.summand_map_projection _ x)).symm.trans (hσ _)
    · exact (congrArg Φ (P.summand_map_projection _ x)).symm.trans (hτ _)

/-- The white maps of this defect vanish on the complement of the summand. -/
theorem summandDefect_white_one_sub (P : Net.CentralFamily A) (g : BiInterval.WhiteEmb K I) :
    (summandDefect P).white g (1 - P.proj K) = 0 := by
  have h : P.projection K (1 - P.proj K) = 0 := by
    rw [map_sub, map_one, P.projection_proj, sub_self]
  exact (congrArg ((BicolouredNet.identity P.summand).white g) h).trans
    (map_zero ((BicolouredNet.identity P.summand).white g))

/-- The first of the two points, as a summand of the net of diagonal operators. -/
def firstPoint : Net.CentralFamily twoPointNet where
  proj _ := ⟨Plane.first, Plane.first_mem_diag⟩
  commute _ _ := Plane.diag_mul_comm _ _
  isStarProjection _ := by
    refine ⟨Subtype.ext (Plane.mat_injective ?_), Subtype.ext (Plane.mat_injective ?_)⟩
    · show Plane.mat (Plane.first * Plane.first) = Plane.mat Plane.first
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Plane.mat_mul, Plane.first]
    · show Plane.mat (star Plane.first) = Plane.mat Plane.first
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Plane.mat_star, Plane.first]
  map_proj _ := rfl

/-- **A defect between conformal nets with no injective map of white intervals**, and with no zero
algebra: the identity defect of one of two points, from the net of both. -/
theorem exists_isDefect_not_injective_white :
    ∃ (A B : Net) (D : BicolouredNet A B), A.IsConformal ∧ B.IsConformal ∧ D.IsDefect ∧
      (∀ I, Nontrivial (D.alg I).space) ∧
        ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
          ¬ Function.Injective (D.white g) := by
  have hA := FieldTheoryResults.ConformalNets.SmallExamples.isConformal_twoPointNet
  refine ⟨twoPointNet, firstPoint.summand, summandDefect firstPoint, hA,
    firstPoint.isConformal_summand hA, isDefect_summandDefect hA firstPoint, fun I => ?_,
    fun {K I} g hg => ?_⟩
  · refine ⟨⟨⟨EuclideanSpace.single 0 1, (mem_fixedSpace Plane.first).2 ?_⟩, 0, fun h => ?_⟩⟩
    · ext i
      fin_cases i <;> simp [Plane.first]
    · have h0 : (EuclideanSpace.single 0 1 : Plane.Space) = 0 := congrArg Subtype.val h
      simpa using congrArg (fun v : Plane.Space => v 0) h0
  · have h : (1 : Plane.Space →L[ℂ] Plane.Space) = Plane.first := congrArg Subtype.val
      (sub_eq_zero.1 (hg ((summandDefect_white_one_sub firstPoint g).trans (map_zero _).symm)))
    simpa [Plane.first] using congrArg (fun x => Plane.mat x 1 1) h

end FurtherNotions.ConformalNets
