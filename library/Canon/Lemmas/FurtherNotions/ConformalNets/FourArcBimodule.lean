/-
The bimodule of four arcs of the vacuum circle of a conformal net.
-/
import Canon.Lemmas.ConformalNet.Dual.Boundary
import Canon.Lemmas.ConformalNet.Dual.CirclePairs
import Canon.Lemmas.ConformalNet.Dual.FourArcs

/-!
# The bimodule of four arcs

Cut the circle into four arcs `I₁`, `I₂`, `I₃`, `I₄`, in this order. On a representation of a
conformal net `A` on the circle the algebra `A(I₁) ⊗̄ A(I₃)` of two opposite arcs acts from the
left, and the opposite of the algebra `A(I₂) ⊗̄ A(I₄)` of the other two acts from the right. The
opposite algebras are those of the opposite net.

## Main definitions

* `FurtherNotions.ConformalNets.FourCuts`: four cuts of the circle.
* `FurtherNotions.ConformalNets.IsFourArcBimodule`: the bimodule of the four arcs.

## Main results

* `FurtherNotions.ConformalNets.exists_isFourArcBimodule`: it exists.
* `FurtherNotions.ConformalNets.IsFourArcBimodule.exists_unitary`: the algebras of its two actions.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.Net

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- Four points that cut the circle `ℝ / 4ℤ` into four consecutive arcs. -/
structure FourCuts where
  /-- The first cut. -/
  a : ℝ
  /-- The second cut. -/
  b : ℝ
  /-- The third cut. -/
  c : ℝ
  /-- The fourth cut. -/
  d : ℝ
  /-- The first arc is not a point. -/
  ab : a < b
  /-- The second arc is not a point. -/
  bc : b < c
  /-- The third arc is not a point. -/
  cd : c < d
  /-- The fourth arc is not a point. -/
  da : d < a + 4

namespace FourCuts

variable (q : FourCuts)

/-- The cuts of the circle into four quarters. -/
def quarters : FourCuts :=
  ⟨-1 / 2, 1 / 2, 3 / 2, 5 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The first arc. -/
def first : Interval := ⟨q.a, q.b, q.ab⟩

/-- The second arc. -/
def second : Interval := ⟨q.b, q.c, q.bc⟩

/-- The third arc. -/
def third : Interval := ⟨q.c, q.d, q.cd⟩

/-- The fourth arc. -/
def fourth : Interval := ⟨q.d, q.a + 4, q.da⟩

/-- The first and the third arc are separated by the other two. -/
theorem separated_first_third : q.first.Separated q.third :=
  ⟨q.bc, q.da⟩

/-- The second and the fourth arc are separated by the other two. -/
theorem separated_second_fourth : q.second.Separated q.fourth :=
  ⟨q.cd, by show q.a + 4 < q.b + 4; linarith [q.ab]⟩

end FourCuts

variable {A : Net}

/-- `X` is the bimodule of the four arcs cut by `q` on the representation `C` of the net `A` on the
circle: its space is that of `C`, the two factors of `A(I₁) ⊗̄ A(I₃)` act from the left as the arcs
`I₁` and `I₃` do, and the two factors of `A(I₂)ᵒᵖ ⊗̄ A(I₄)ᵒᵖ` act from the right as the arcs `I₂`
and `I₄` do. -/
def IsFourArcBimodule (C : CircleRep A) (q : FourCuts)
    (X : Bimodule (spatialTensor (A.alg q.first).alg (A.alg q.third).alg)
      (spatialTensor (A.reverse.alg q.second).alg (A.reverse.alg q.fourth).alg)) : Prop :=
  ∃ U : X.space ≃ₗᵢ[ℂ] C.space,
    (∀ x v, U (X.left (leftFactor _ x) v) =
      C.act q.first q.separated_first_third.left_length x (U v)) ∧
    (∀ x v, U (X.left (rightFactor _ x) v) =
      C.act q.third q.separated_first_third.right_length x (U v)) ∧
    (∀ y v, U ((X.right (leftFactor _ (A.map q.second.flip y))).unop v) =
      C.act q.second q.separated_second_fourth.left_length y (U v)) ∧
    ∀ y v, U ((X.right (rightFactor _ (A.map q.fourth.flip y))).unop v) =
      C.act q.fourth q.separated_second_fourth.right_length y (U v)

/-- The orientation reversing map back from the interval with the opposite orientation. -/
def unflip (I : Interval) : Interval.Emb I.reverse I :=
  Interval.Emb.reflect 0 (show I.lo ≤ 0 - -I.lo by linarith) (show 0 - -I.hi ≤ I.hi by linarith)

/-- The map back undoes the orientation reversing map. -/
theorem map_unflip_map_flip (I : Interval) (y : (A.alg I).Elements) :
    A.map (unflip I) (A.map I.flip y) = y := by
  rw [← A.map_comp, show (unflip I).comp I.flip = Interval.Emb.id I from
    Interval.Emb.ext (funext fun t => Subtype.ext (by
      show 0 - -(t : ℝ) = t
      ring)), A.map_id]

/-- The orientation reversing map undoes the map back. -/
theorem map_flip_map_unflip (I : Interval) (y : (A.alg I.reverse).Elements) :
    A.map I.flip (A.map (unflip I) y) = y := by
  rw [← A.map_comp, show I.flip.comp (unflip I) = Interval.Emb.id I.reverse from
    Interval.Emb.ext (funext fun t => Subtype.ext (by
      show -(0 - (t : ℝ)) = t
      ring)), A.map_id]

/-- The map back reverses the orientation, so it gives an antihomomorphism. -/
theorem isOrientedHom_unflip (A : Net) (I : Interval) :
    IsOrientedHom False (A.map (unflip I)) :=
  ⟨A.map_one _, A.map_star _, fun h => h.elim,
    fun _ => A.map_mul_rev _ (Interval.Emb.not_isPreserving_reflect _ _ _), A.map_normal _⟩

/-- **The bimodule of four arcs exists**, by the split property. -/
theorem exists_isFourArcBimodule (hA : A.IsConformal) (C : CircleRep A) (q : FourCuts) :
    ∃ X, IsFourArcBimodule C q X := by
  obtain ⟨Φ, hΦ, -, hl, hr⟩ := (isOrientedHom_unflip A q.second).exists_tensor
    (isOrientedHom_unflip A q.fourth) (A.map_injective _) (A.map_injective _)
  have h₁ := q.separated_first_third
  have h₂ := q.separated_second_fourth
  let l := C.pairRep hA h₁ (NormalStarAlgHom.id (A.alg q.first).alg)
    (NormalStarAlgHom.id (A.alg q.third).alg)
  let r := C.pairRep hA h₂ (NormalStarAlgHom.id (A.alg q.second).alg)
    (NormalStarAlgHom.id (A.alg q.fourth).alg)
  have apply : ∀ {S T : C.space →L[ℂ] C.space}, S = T → ∀ v, S v = T v :=
    fun h v => DFunLike.congr_fun h v
  refine ⟨{ space := C.space
            left := l
            right := opHom r Φ hΦ not_false
            left_normal := C.pairRep_normal hA _ _ _
            right_normal := isNormalMap_comp (φ := fun y => Φ y) (π := fun z => r z) hΦ.normal
              (C.pairRep_normal hA _ _ _)
            left_right_comm := fun x y => ?_ }, LinearIsometryEquiv.refl ℂ C.space,
    fun x => apply (C.pairRep_left hA h₁ _ _ x), fun x => apply (C.pairRep_right hA h₁ _ _ x),
    fun y => apply ?_, fun y => apply ?_⟩
  · have := q.ab
    have := q.bc
    have := q.cd
    have := q.da
    exact (C.commute_pairRep_pairRep hA h₂ _ _ h₁ _ _
      (Or.inl ⟨le_rfl, show q.c ≤ q.a + 4 by linarith⟩)
      (Or.inl ⟨show q.b ≤ q.d by linarith, le_rfl⟩)
      (Or.inr ⟨le_rfl, show q.d ≤ q.b + 4 by linarith⟩)
      (Or.inl ⟨le_rfl, show q.a + 4 ≤ q.c + 4 by linarith⟩) x (Φ y)).eq
  · exact (congrArg r ((hl _).trans (congrArg (leftFactor _) (map_unflip_map_flip _ y)))).trans
      (C.pairRep_left hA h₂ _ _ y)
  · exact (congrArg r ((hr _).trans (congrArg (rightFactor _) (map_unflip_map_flip _ y)))).trans
      (C.pairRep_right hA h₂ _ _ y)

/-- An operator that commutes with the right action of the two factors of a tensor product commutes
with the right action of the tensor product. -/
theorem mem_rightCommutant_of_factors {H K₁ K₂ : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [CompleteSpace K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {M : VonNeumannAlgebra H} {N₁ : VonNeumannAlgebra K₁} {N₂ : VonNeumannAlgebra K₂}
    (X : Bimodule M (spatialTensor N₁ N₂)) {T : X.space →L[ℂ] X.space}
    (h₁ : ∀ y, Commute T (X.right (leftFactor N₂ y)).unop)
    (h₂ : ∀ y, Commute T (X.right (rightFactor N₁ y)).unop) : T ∈ X.rightCommutant := by
  let P : VonNeumannAlgCat.{0} := ⟨_, spatialTensor N₁ N₂⟩
  let Q : VonNeumannAlgCat.{0} := ⟨X.space, allOperators X.space⟩
  let φ : P.Elements →ₗ[ℂ] Q.Elements :=
    { toFun := fun y => ⟨(X.right y).unop, mem_allOperators _⟩
      map_add' := fun a b => Subtype.ext (congrArg MulOpposite.unop (map_add X.right a b))
      map_smul' := fun c a => Subtype.ext (congrArg MulOpposite.unop (map_smul X.right c a)) }
  have hstar : ∀ y, (X.right (star y)).unop = star (X.right y).unop := fun y =>
    congrArg MulOpposite.unop (StarHomClass.map_star X.right y)
  have hφ : IsOrientedHom False φ :=
    { map_one := Subtype.ext (congrArg MulOpposite.unop (_root_.map_one X.right))
      map_star := fun a => Subtype.ext (hstar a)
      map_mul := fun h => h.elim
      map_mul_rev := fun _ a b =>
        Subtype.ext (congrArg MulOpposite.unop (_root_.map_mul X.right a b))
      normal := X.right_normal }
  have mem : ∀ y, Commute T (X.right y).unop → Commute T (X.right (star y)).unop →
      (X.right y).unop ∈ ofCommutant {T} := fun y h h' => mem_ofCommutant.2 fun g hg => by
    obtain rfl : g = T := hg
    refine ⟨h.eq, ?_⟩
    have h2 := congrArg star h'.eq
    rw [hstar, star_mul, star_mul, star_star] at h2
    exact h2.symm
  have hl : ∀ y, (X.right (leftFactor N₂ y)).unop ∈ ofCommutant {T} := fun y => mem _ (h₁ y) (by
    rw [show star (leftFactor N₂ y) = leftFactor N₂ (star y) from
      (StarHomClass.map_star (leftFactorHom N₁ N₂).toStarAlgHom y).symm]
    exact h₁ _)
  have hr : ∀ y, (X.right (rightFactor N₁ y)).unop ∈ ofCommutant {T} := fun y => mem _ (h₂ y) (by
    rw [show star (rightFactor N₁ y) = rightFactor N₁ (star y) from
      (StarHomClass.map_star (rightFactorHom N₁ N₂).toStarAlgHom y).symm]
    exact h₂ _)
  have key := hφ.apply_mem_of_generators (isGeneratedBy_generated (tensorGenerators N₁ N₂))
    (ofCommutant {T}) (by
      rintro ⟨_, hz⟩ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      exacts [hl ⟨y, hy⟩, hr ⟨y, hy⟩])
  exact Bimodule.mem_rightCommutant.2 fun y => (mem_ofCommutant.1 (key y) T rfl).1

variable {C : CircleRep A} {q : FourCuts}
  {X : Bimodule (spatialTensor (A.alg q.first).alg (A.alg q.third).alg)
      (spatialTensor (A.reverse.alg q.second).alg (A.reverse.alg q.fourth).alg)}

/-- **The algebras of the two actions.** The left action of the bimodule of four arcs has the
algebra of the first and the third arc as its image, and the commutant of the right action is that
of the algebra of the second and the fourth. -/
theorem IsFourArcBimodule.exists_unitary (hX : IsFourArcBimodule C q X) :
    ∃ U : X.space ≃ₗᵢ[ℂ] C.space,
      (∀ z, U.conjStarAlgEquiv z ∈ C.twoArcs q.first q.third q.separated_first_third.left_length
        q.separated_first_third.right_length ↔ z ∈ X.leftImage) ∧
      ∀ z, U.conjStarAlgEquiv z ∈ (C.twoArcs q.second q.fourth
        q.separated_second_fourth.left_length q.separated_second_fourth.right_length).commutant ↔
          z ∈ X.rightCommutant := by
  obtain ⟨U, h₁, h₃, h₂, h₄⟩ := hX
  have conj : ∀ {S : X.space →L[ℂ] X.space} {T : C.space →L[ℂ] C.space},
      (∀ v, U (S v) = T (U v)) → U.conjStarAlgEquiv S = T := fun {S T} h =>
    ContinuousLinearMap.ext fun v => by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h, U.apply_symm_apply]
  refine ⟨U, fun z => ?_, fun z => ?_⟩
  · let f := (U.conjStarAlgEquiv : (X.space →L[ℂ] X.space) →⋆ₐ[ℂ] (C.space →L[ℂ] C.space)).comp
      X.left
    have hf : IsNormalMap fun x => f x := by
      have h := X.left_normal.compress (U.symm.toContinuousLinearEquiv : C.space →L[ℂ] X.space)
        U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      rwa [U.symm.adjoint_eq_symm] at h
    have hf₁ : ∀ x, f (leftFactor _ x) = C.act q.first q.separated_first_third.left_length x :=
      fun x => conj (h₁ x)
    have hf₃ : ∀ x, f (rightFactor _ x) = C.act q.third q.separated_first_third.right_length x :=
      fun x => conj (h₃ x)
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have hle : C.twoArcs q.first q.third q.separated_first_third.left_length
          q.separated_first_third.right_length ≤ IsNormalMap.range f hf := by
        refine generated_le (union_subset (fun t ht => ?_) fun t ht => ?_)
        · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ht
          exact IsNormalMap.mem_range.2 ⟨_, hf₁ x⟩
        · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ht
          exact IsNormalMap.mem_range.2 ⟨_, hf₃ x⟩
      obtain ⟨w, hw⟩ := IsNormalMap.mem_range.1 (hle hz)
      exact IsNormalMap.mem_range.2 ⟨w, EquivLike.injective U.conjStarAlgEquiv hw⟩
    · obtain ⟨w, rfl⟩ := IsNormalMap.mem_range.1 hz
      have hg₁ : ∀ x, f (leftFactor _ x) ∈ C.twoArcs q.first q.third
          q.separated_first_third.left_length q.separated_first_third.right_length := fun x => by
        rw [hf₁]
        exact subset_generated _ (.inl (C.act_mem_algebra _ _ _))
      have hg₃ : ∀ x, f (rightFactor _ x) ∈ C.twoArcs q.first q.third
          q.separated_first_third.left_length q.separated_first_third.right_length := fun x => by
        rw [hf₃]
        exact subset_generated _ (.inr (C.act_mem_algebra _ _ _))
      refine IsNormalMap.apply_mem_of_generators
        (S := tensorGenerators (A.alg q.first).alg (A.alg q.third).alg) le_rfl f hf _ ?_ w
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      exacts [⟨_, rfl, hg₁ ⟨x, hx⟩⟩, ⟨_, rfl, hg₃ ⟨x, hx⟩⟩]
  · have comm : ∀ {S : X.space →L[ℂ] X.space} {T : C.space →L[ℂ] C.space},
        (∀ v, U (S v) = T (U v)) → (Commute (U.conjStarAlgEquiv z) T ↔ Commute z S) :=
      fun {S T} h => by
        rw [← conj h]
        exact ⟨fun h => EquivLike.injective U.conjStarAlgEquiv (by
          rw [_root_.map_mul, _root_.map_mul]
          exact h.eq), fun h => h.map U.conjStarAlgEquiv⟩
    refine ⟨fun hz => mem_rightCommutant_of_factors X (fun y => ?_) fun y => ?_, fun hz => ?_⟩
    · rw [← map_flip_map_unflip q.second y]
      refine (comm (h₂ _)).1 (mem_commutant_iff.1 hz _ ?_).symm
      exact subset_generated _ (.inl (C.act_mem_algebra _ _ _))
    · rw [← map_flip_map_unflip q.fourth y]
      refine (comm (h₄ _)).1 (mem_commutant_iff.1 hz _ ?_).symm
      exact subset_generated _ (.inr (C.act_mem_algebra _ _ _))
    · have hT : ∀ y, Commute z (X.right y).unop := fun y => Bimodule.mem_rightCommutant.1 hz y
      refine mem_commutant_generated_iff.2 ?_
      rintro g (hg | hg)
      · have hc : ∀ t ∈ C.algebra q.second q.separated_second_fourth.left_length,
            t * U.conjStarAlgEquiv z = U.conjStarAlgEquiv z * t := fun t ht => by
          obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 ht
          exact ((comm (h₂ y)).2 (hT _)).eq.symm
        exact ⟨hc g hg, hc _ (star_mem hg)⟩
      · have hc : ∀ t ∈ C.algebra q.fourth q.separated_second_fourth.right_length,
            t * U.conjStarAlgEquiv z = U.conjStarAlgEquiv z * t := fun t ht => by
          obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 ht
          exact ((comm (h₄ y)).2 (hT _)).eq.symm
        exact ⟨hc g hg, hc _ (star_mem hg)⟩

end FurtherNotions.ConformalNets
