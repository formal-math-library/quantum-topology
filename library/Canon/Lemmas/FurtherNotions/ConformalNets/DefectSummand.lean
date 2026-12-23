/-
The summand of a defect at a compatible family of central projections.
-/
import Canon.ConformalNet.Defect
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.VonNeumann.CentralCorner.StandardForm
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# The summand of a defect at a compatible family of central projections

Central projections `p I` of the algebras of a functor on bicoloured intervals that every embedding
carries into each other cut out such a functor between the same nets, of the corners at `p I`. It is
a defect when the given one is and the two nets are strongly additive. Orthogonal families of sum
one give a decomposition.

## Main results

* `FurtherNotions.ConformalNets.DefectProjections`: compatible families of central projections.
* `FurtherNotions.ConformalNets.DefectProjections.summand`: the functor of corners.
* `FurtherNotions.ConformalNets.DefectProjections.isDefect_summand`: it is a defect.
* `FurtherNotions.ConformalNets.DefectProjections.bijective_projection`: decompositions.
-/

open Filter Topology Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- A homomorphism or antihomomorphism followed by a normal homomorphism is one. -/
theorem isOrientedHom_comp {L M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : L.Elements →ₗ[ℂ] M.Elements} (h : IsOrientedHom p φ) (ψ : M.Elements →⋆ₐ[ℂ] N.Elements)
    (hψ : IsNormalMap fun x => ((ψ x : N.Elements) : N.space →L[ℂ] N.space)) :
    IsOrientedHom p (ψ.toAlgHom.toLinearMap ∘ₗ φ) where
  map_one := (congrArg ψ h.map_one).trans (map_one ψ)
  map_star x := (congrArg ψ (h.map_star x)).trans (map_star ψ _)
  map_mul hp x y := (congrArg ψ (h.map_mul hp x y)).trans (map_mul ψ _ _)
  map_mul_rev hp x y := (congrArg ψ (h.map_mul_rev hp x y)).trans (map_mul ψ _ _)
  normal := hψ.comp_map h.normal

/-- An interval and its mirror image across the left end cover the double. -/
theorem range_union_range_reflectLo (J : Interval) (h₁ : J.doubleLo.lo ≤ J.lo)
    (h₂ : J.hi ≤ J.doubleLo.hi) :
    (Interval.Emb.incl h₁ h₂).range ∪ J.reflectLo.range = J.doubleLo.carrier := by
  refine Subset.antisymm (union_subset ?_ ?_) fun t ht => ?_
  · rintro _ ⟨x, rfl⟩
    exact Subtype.prop _
  · rintro _ ⟨x, rfl⟩
    exact Subtype.prop _
  · obtain ⟨hl, hr⟩ : 2 * J.lo - J.hi ≤ t ∧ t ≤ J.hi := ht
    rcases le_total J.lo t with h | h
    · exact .inl ⟨⟨t, h, hr⟩, rfl⟩
    · exact .inr ⟨⟨2 * J.lo - t, by linarith, by linarith⟩, sub_sub_cancel _ _⟩

/-- An interval and its mirror image across the right end cover the double. -/
theorem range_union_range_reflectHi (J : Interval) (h₁ : J.doubleHi.lo ≤ J.lo)
    (h₂ : J.hi ≤ J.doubleHi.hi) :
    (Interval.Emb.incl h₁ h₂).range ∪ J.reflectHi.range = J.doubleHi.carrier := by
  refine Subset.antisymm (union_subset ?_ ?_) fun t ht => ?_
  · rintro _ ⟨x, rfl⟩
    exact Subtype.prop _
  · rintro _ ⟨x, rfl⟩
    exact Subtype.prop _
  · obtain ⟨hl, hr⟩ : J.lo ≤ t ∧ t ≤ 2 * J.hi - J.lo := ht
    rcases le_total t J.hi with h | h
    · exact .inl ⟨⟨t, hl, h⟩, rfl⟩
    · exact .inr ⟨⟨2 * J.hi - t, by linarith, by linarith⟩, sub_sub_cancel _ _⟩

/-- The actions of an interval on a standard form that extend to its double do so on the corner at
a central projection. -/
theorem extendsToDouble_corner {A : Net} (hA : A.SatisfiesAxioms) {J D : Interval}
    {M : VonNeumannAlgCat.{0}} {z : M.space →L[ℂ] M.space} (hz : z ∈ centreAlgebra M.alg)
    (hp : IsStarProjection z) {j : (A.alg J).Elements → M.Elements} {σ τ : Interval.Emb J D}
    (hc : σ.range ∪ τ.range = D.carrier) (h : A.ExtendsToDouble M j σ τ) :
    A.ExtendsToDouble ⟨fixedSpace z, centralCorner hz⟩ (fun x => cornerMap hz (j x)) σ τ := by
  obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := h
  let P := S.rep (centralElement hz)
  have hP : star P = P := (S.isStarProjection_rep_centralElement hz hp).isSelfAdjoint.star_eq
  have hcomm : ∀ x, Commute P (Φ x) := fun x => by
    refine (mem_ofCommutant.1 (IsNormalMap.apply_mem_of_generators
      ((hA.strongAdditivity σ τ hc).2 (subset_generated _)) Φ hΦ (ofCommutant {P}) ?_ x) P rfl).1
    have key : ∀ {T : S.space →L[ℂ] S.space}, Commute P T → T ∈ ofCommutant {P} := fun {T} hT =>
      mem_ofCommutant.2 (by
        rintro _ rfl
        rw [hP]
        exact ⟨hT.eq, hT.eq⟩)
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨_, rfl, key (hσ y ▸ ((commute_centralElement hz (j y)).symm.map S.rep))⟩
    · refine ⟨_, rfl, key (hτ y ▸ ?_)⟩
      have h := ((commute_centralElement hz (j y)).symm.map S.right).unop
      rwa [S.right_centralElement hz] at h
  let Θ : (A.alg D).Elements →⋆ₐ[ℂ] (fixedSpace P →L[ℂ] fixedSpace P) :=
    { toFun := fun x => fixedRestrict P (Φ x) (hcomm x)
      map_one' := ContinuousLinearMap.ext fun v => Subtype.ext (by simp)
      map_mul' := fun x y => ContinuousLinearMap.ext fun v => Subtype.ext (by simp)
      map_zero' := ContinuousLinearMap.ext fun v => Subtype.ext (by simp)
      map_add' := fun x y => ContinuousLinearMap.ext fun v => Subtype.ext (by simp)
      commutes' := fun c => ContinuousLinearMap.ext fun v => Subtype.ext (by
        simp [Algebra.algebraMap_eq_smul_one])
      map_star' := fun x => by
        rw [star_fixedRestrict (hcomm x) (by rw [← map_star Φ]; exact hcomm _)]
        exact ContinuousLinearMap.ext fun v => Subtype.ext (by simp [map_star]) }
  refine ⟨S.centralCorner hz hp, Θ, isNormalMap_compress_fixed _ hΦ _ fun _ _ => rfl,
    fun x => ContinuousLinearMap.ext fun v => Subtype.ext ?_,
    fun x => ContinuousLinearMap.ext fun v => Subtype.ext ?_⟩
  · exact (congrArg (fun T : S.space →L[ℂ] S.space => T v.1) (hσ x)).trans
      (S.rep_cornerExtend_cornerMap_apply hz hp (j x) v).symm
  · exact (congrArg (fun T : S.space →L[ℂ] S.space => T v.1) (hτ x)).trans
      (S.right_cornerExtend_cornerMap_apply hz hp (j x) v).symm

variable {A B : Net} {D : BicolouredNet A B} {I J : BiInterval} {K : Interval}

variable (D) in
/-- A family of central projections, one in each algebra of a functor on bicoloured intervals, that
the maps of all embeddings respect. -/
structure DefectProjections where
  /-- The projection in the algebra of an interval. -/
  proj : ∀ I, (D.alg I).Elements
  /-- It is central. -/
  commute : ∀ (I) x, Commute (proj I) x
  /-- It is a projection. -/
  isStarProjection : ∀ I, IsStarProjection (proj I)
  /-- The maps respect the family. -/
  map_proj : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), D.map f (proj I) = proj J

namespace DefectProjections

variable (P : DefectProjections D)

/-- The projection lies in the centre algebra. -/
theorem proj_mem_centreAlgebra (I : BiInterval) :
    (P.proj I : (D.alg I).space →L[ℂ] (D.alg I).space) ∈ centreAlgebra (D.alg I).alg :=
  (mem_centreAlgebra _).2 ⟨(P.proj I).2, mem_commutant_iff.2 fun g hg =>
    congrArg Subtype.val (P.commute I ⟨g, hg⟩).eq.symm⟩

/-- The projection is an orthogonal projection. -/
theorem isStarProjection_coe (I : BiInterval) :
    IsStarProjection (P.proj I : (D.alg I).space →L[ℂ] (D.alg I).space) :=
  ⟨congrArg Subtype.val (P.isStarProjection I).isIdempotentElem.eq,
    congrArg Subtype.val (P.isStarProjection I).isSelfAdjoint.star_eq⟩

/-- The algebra of the summand on an interval. -/
def summandAlg (I : BiInterval) : VonNeumannAlgCat.{0} where
  space := fixedSpace (P.proj I : (D.alg I).space →L[ℂ] (D.alg I).space)
  alg := centralCorner (P.proj_mem_centreAlgebra I)

/-- The projection onto the summand. -/
def projection (I : BiInterval) : (D.alg I).Elements →⋆ₐ[ℂ] (P.summandAlg I).Elements :=
  cornerMap (P.proj_mem_centreAlgebra I)

/-- The extension by zero from the summand. -/
def extend (I : BiInterval) : (P.summandAlg I).Elements →ₗ[ℂ] (D.alg I).Elements :=
  cornerExtend (P.proj_mem_centreAlgebra I) (P.isStarProjection_coe I)

/-- The projection undoes the extension. -/
@[simp]
theorem projection_extend (y : (P.summandAlg I).Elements) :
    P.projection I (P.extend I y) = y :=
  cornerMap_cornerExtend _ _ y

/-- The extension of a projected element is its product with the projection. -/
theorem extend_projection (x : (D.alg I).Elements) :
    P.extend I (P.projection I x) = x * P.proj I :=
  Subtype.ext (cornerExtend_cornerMap _ _ x)

/-- The projection is onto. -/
theorem projection_surjective (I : BiInterval) : Function.Surjective (P.projection I) :=
  fun y => ⟨_, P.projection_extend y⟩

/-- The projection sends the family to the identities. -/
@[simp]
theorem projection_proj (I : BiInterval) : P.projection I (P.proj I) = 1 :=
  cornerMap_centralElement (P.proj_mem_centreAlgebra I) (P.isStarProjection_coe I)

/-- The projection is normal. -/
theorem isNormalMap_projection (I : BiInterval) :
    IsNormalMap fun x => ((P.projection I x : (P.summandAlg I).Elements) :
      (P.summandAlg I).space →L[ℂ] (P.summandAlg I).space) :=
  isNormalMap_cornerMap (P.proj_mem_centreAlgebra I)

/-- The maps preserve multiplication by the family. -/
theorem map_mul_proj (f : BiInterval.Emb I J) (x : (D.alg I).Elements) :
    D.map f (x * P.proj I) = D.map f x * P.proj J := by
  by_cases hf : f.IsPreserving
  · rw [(D.map_oriented f).map_mul hf, P.map_proj]
  · rw [(D.map_oriented f).map_mul_rev hf, P.map_proj]
    exact (P.commute J _).eq

/-- The map of an embedding on the summand. -/
def summandMap (f : BiInterval.Emb I J) :
    (P.summandAlg I).Elements →ₗ[ℂ] (P.summandAlg J).Elements :=
  (P.projection J).toAlgHom.toLinearMap ∘ₗ D.map f ∘ₗ P.extend I

/-- The projections commute with the maps. -/
theorem summandMap_projection (f : BiInterval.Emb I J) (x : (D.alg I).Elements) :
    P.summandMap f (P.projection I x) = P.projection J (D.map f x) := by
  show P.projection J (D.map f (P.extend I (P.projection I x))) = _
  rw [extend_projection, map_mul_proj, _root_.map_mul, projection_proj, mul_one]

/-- The maps of the summand are homomorphisms or antihomomorphisms. -/
theorem isOrientedHom_summandMap (f : BiInterval.Emb I J) :
    IsOrientedHom f.IsPreserving (P.summandMap f) where
  map_one := by
    rw [← _root_.map_one (P.projection I), summandMap_projection, (D.map_oriented f).map_one,
      _root_.map_one]
  map_star x := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [← StarHomClass.map_star (P.projection I), summandMap_projection, summandMap_projection,
      (D.map_oriented f).map_star, StarHomClass.map_star (P.projection J)]
  map_mul hf x y := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    obtain ⟨y, rfl⟩ := P.projection_surjective I y
    simp only [← _root_.map_mul, summandMap_projection, (D.map_oriented f).map_mul hf]
  map_mul_rev hf x y := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    obtain ⟨y, rfl⟩ := P.projection_surjective I y
    simp only [← _root_.map_mul, summandMap_projection, (D.map_oriented f).map_mul_rev hf]
  normal := (P.isNormalMap_projection J).comp_map ((D.map_oriented f).normal.comp_map
    (isNormalMap_cornerExtend (P.proj_mem_centreAlgebra I) (P.isStarProjection_coe I)))

/-- The maps of the summand are injective. -/
theorem summandMap_injective (f : BiInterval.Emb I J) : Function.Injective (P.summandMap f) := by
  intro x y h
  obtain ⟨x, rfl⟩ := P.projection_surjective I x
  obtain ⟨y, rfl⟩ := P.projection_surjective I y
  rw [summandMap_projection, summandMap_projection] at h
  have h2 := congrArg (P.extend J) h
  rw [extend_projection, extend_projection, ← map_mul_proj, ← map_mul_proj] at h2
  have h3 := congrArg (P.projection I) (D.map_injective f h2)
  rwa [_root_.map_mul, _root_.map_mul, projection_proj, mul_one, mul_one] at h3

/-- **The summand of a functor on bicoloured intervals at a compatible family of central
projections.** -/
def summand : BicolouredNet A B where
  alg := P.summandAlg
  map := P.summandMap
  white {_ I} g := (P.projection I).toAlgHom.toLinearMap ∘ₗ D.white g
  black {_ I} g := (P.projection I).toAlgHom.toLinearMap ∘ₗ D.black g
  map_oriented := P.isOrientedHom_summandMap
  white_oriented {_ I} g := isOrientedHom_comp (D.white_oriented g) _ (P.isNormalMap_projection I)
  black_oriented {_ I} g := isOrientedHom_comp (D.black_oriented g) _ (P.isNormalMap_projection I)
  map_injective := P.summandMap_injective
  map_id I x := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [summandMap_projection, D.map_id]
  map_comp {I J K} g f x := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [summandMap_projection, summandMap_projection, summandMap_projection, D.map_comp]
  white_comp g f x := congrArg (P.projection _) (D.white_comp g f x)
  black_comp g f x := congrArg (P.projection _) (D.black_comp g f x)
  map_white f g x := (congrArg (P.projection _) (D.map_white f g x)).trans
    (P.summandMap_projection f _).symm
  map_black f g x := (congrArg (P.projection _) (D.map_black f g x)).trans
    (P.summandMap_projection f _).symm

/-- The projections are natural. -/
theorem projection_map (f : BiInterval.Emb I J) (x : (D.alg I).Elements) :
    P.projection J (D.map f x) = P.summand.map f (P.projection I x) :=
  (P.summandMap_projection f x).symm

/-- The projections are natural for white intervals. -/
theorem projection_white (g : BiInterval.WhiteEmb K I) (x : (A.alg K).Elements) :
    P.projection I (D.white g x) = P.summand.white g x :=
  rfl

/-- The projections are natural for black intervals. -/
theorem projection_black (g : BiInterval.BlackEmb K I) (x : (B.alg K).Elements) :
    P.projection I (D.black g x) = P.summand.black g x :=
  rfl

/-- Generators of an algebra go to generators of the summand. -/
theorem isGeneratedBy_summand {X Y : Type} {φ : X → (D.alg I).Elements} {ψ : Y → (D.alg I).Elements}
    (h : (D.alg I).alg.IsGeneratedBy
      (Set.range (fun x => (φ x).1) ∪ Set.range fun y => (ψ y).1)) :
    (P.summandAlg I).alg.IsGeneratedBy (Set.range (fun x => (P.projection I (φ x)).1) ∪
      Set.range fun y => (P.projection I (ψ y)).1) := by
  refine ⟨?_, fun Q hQ => (isGeneratedBy_centralCorner (P.proj_mem_centreAlgebra I)
    (P.isStarProjection_coe I) h).2 ?_⟩
  · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    exacts [(P.projection I (φ x)).2, (P.projection I (ψ y)).2]
  · rintro _ ⟨w, ⟨x, hx⟩ | ⟨y, hy⟩, rfl⟩
    · exact hQ (Or.inl ⟨x, congrArg (fun v => (P.projection I v).1) (Subtype.ext hx)⟩)
    · exact hQ (Or.inr ⟨y, congrArg (fun v => (P.projection I v).1) (Subtype.ext hy)⟩)

/-- The elements of the summand that come from a subinterval are the projected ones. -/
theorem range_summand_map (f : BiInterval.Emb I J) :
    (Set.range fun x => (P.summand.map f x).1) =
      Set.range fun x => (P.projection J (D.map f x)).1 :=
  ((P.projection_surjective I).range_comp fun x => (P.summand.map f x).1).symm.trans
    (congrArg Set.range (funext fun x => congrArg Subtype.val (P.projection_map f x).symm))

/-- **The summand of a defect is a defect.** -/
theorem isDefect_summand (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms) (hD : D.IsDefect) :
    P.summand.IsDefect where
  locality_white {I J K} f g h x y := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [← projection_map, ← projection_white]
    exact ((map_mul _ _ _).symm.trans (congrArg _ (hD.locality_white f g h x y))).trans
      (map_mul _ _ _)
  locality_black {I J K} f g h x y := by
    obtain ⟨x, rfl⟩ := P.projection_surjective I x
    rw [← projection_map, ← projection_black]
    exact ((map_mul _ _ _).symm.trans (congrArg _ (hD.locality_black f g h x y))).trans
      (map_mul _ _ _)
  locality_white_white f g h x y :=
    ((map_mul (P.projection _) _ _).symm.trans (congrArg _ (hD.locality_white_white f g h x y))).trans
      (map_mul _ _ _)
  locality_black_black f g h x y :=
    ((map_mul (P.projection _) _ _).symm.trans (congrArg _ (hD.locality_black_black f g h x y))).trans
      (map_mul _ _ _)
  locality_white_black f g x y :=
    ((map_mul (P.projection _) _ _).symm.trans (congrArg _ (hD.locality_white_black f g x y))).trans
      (map_mul _ _ _)
  additivity f g h := by
    rw [range_summand_map, range_summand_map]
    exact P.isGeneratedBy_summand (hD.additivity f g h)
  additivity_white f g h := by
    rw [range_summand_map]
    exact P.isGeneratedBy_summand (hD.additivity_white f g h)
  additivity_black f g h := by
    rw [range_summand_map]
    exact P.isGeneratedBy_summand (hD.additivity_black f g h)
  vacuumSectorLo I m h h' hI := extendsToDouble_corner hA (P.proj_mem_centreAlgebra I)
    (P.isStarProjection_coe I) (range_union_range_reflectLo _ _ _) (hD.vacuumSectorLo I h h' hI)
  vacuumSectorHi I m h h' hI := extendsToDouble_corner hB (P.proj_mem_centreAlgebra I)
    (P.isStarProjection_coe I) (range_union_range_reflectHi _ _ _) (hD.vacuumSectorHi I h h' hI)

/-- Orthogonal families of sum one decompose every algebra into those of the summands. -/
theorem bijective_projection {n : ℕ} (P : Fin n → DefectProjections D)
    (ho : ∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0)
    (hone : ∀ I, ∑ i, (P i).proj I = 1) (I : BiInterval) :
    Function.Bijective fun (x : (D.alg I).Elements) i => (P i).projection I x := by
  refine ⟨fun x y h => ?_, fun y => ⟨∑ i, (P i).extend I (y i), funext fun j => ?_⟩⟩
  · have he : ∀ i, x * (P i).proj I = y * (P i).proj I := fun i => by
      rw [← (P i).extend_projection, ← (P i).extend_projection]
      exact congrArg ((P i).extend I) (congrFun h i)
    calc x = ∑ i, x * (P i).proj I := by rw [← Finset.mul_sum, hone, mul_one]
      _ = ∑ i, y * (P i).proj I := Finset.sum_congr rfl fun i _ => he i
      _ = y := by rw [← Finset.mul_sum, hone, mul_one]
  · show (P j).projection I (∑ i, (P i).extend I (y i)) = y j
    rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ?_)
      (fun h => absurd (Finset.mem_univ j) h)]
    · exact (P j).projection_extend (y j)
    have h0 : (P j).projection I ((P i).proj I) = 0 := by
      rw [← mul_one ((P j).projection I ((P i).proj I)), ← (P j).projection_proj,
        ← _root_.map_mul, ho i j hij, map_zero]
    rw [← (P i).projection_extend (y i), (P i).extend_projection, _root_.map_mul, h0, mul_zero]

end DefectProjections

end FurtherNotions.ConformalNets
