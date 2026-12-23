import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscQuotientChange
import Canon.Lemmas.LanglandsTheory.Tori.ModelSections.DiscProduct

/-!
# Functions on a punctured disc among those of the fully punctured one

For a smooth projective curve the functions on a punctured disc embed in those of the disc
punctured at all its points, and the ideal of a punctured point is the unit ideal.

## Main definitions

* `LanglandsTheory.pierce D`: the restriction to the fully punctured disc.
* `LanglandsTheory.pointIdeal D p`: the ideal of a point in the functions on a punctured disc.

## Main results

* `LanglandsTheory.pierce_injective`
* `LanglandsTheory.pointIdeal_eq_top`, `LanglandsTheory.map_pointIdeal`,
  `LanglandsTheory.map_pointIdeal_eq_top`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands
  LanglandsStatement LanglandsSpectral
open BeilinsonDrinfeldGrassmannian (IsBandIdeal)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Restriction to the disc punctured at all the points. -/
def pierce (D : PuncturedDiscData X) : D ⟶ punctureAll D where
  map := 𝟙 _
  exists_eq q hq := ⟨q, hq,
    (congrArg (· ≫ q) (PuncturedDiscData.testHom_id D.algebra)).trans (Category.id_comp q)⟩
  mem_punctured p hp := Or.inl (((congrArg (· ≫ p)
    (PuncturedDiscData.testHom_id D.algebra)).trans (Category.id_comp p)).symm ▸
      D.punctured_subset hp)

section Proper

variable [IsProper X.hom]

/-- Functions on a punctured disc act on those of the fully punctured one. -/
@[reducible] def fullAlgebra (D : PuncturedDiscData X) :
    Algebra (PuncturedDiscData.functionsFunctor.obj D : Type u)
      (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u) :=
  (PuncturedDiscData.functionsFunctor.map (pierce D)).hom.toRingHom.toAlgebra

attribute [local instance] fullAlgebra

instance (D : PuncturedDiscData X) :
    letI := fullAlgebra D
    IsScalarTower k (PuncturedDiscData.functionsFunctor.obj D : Type u)
      (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u) :=
  IsScalarTower.of_algebraMap_eq fun r =>
    ((PuncturedDiscData.functionsFunctor.map (pierce D)).hom.commutes r).symm

/-- The ideal of a point in the functions on a punctured disc. -/
def pointIdeal (D : PuncturedDiscData X) (p : {p // p ∈ D.points}) :
    Ideal (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
  (pointDiscIdeal D.tuple p).map (toPuncturedAt D.tuple D.puncturedLabels).hom

end Proper

attribute [local instance] fullAlgebra

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {D D' : PuncturedDiscData X}

/-- The disc map of restriction to the fully punctured disc is the identity. -/
theorem pierce_toPuncturedAt (D : PuncturedDiscData X) (r : discRing D.tuple) :
    (PuncturedDiscData.functionsFunctor.map (pierce D)).hom
        ((toPuncturedAt D.tuple D.puncturedLabels).hom r) =
      (toPuncturedAt D.tuple (punctureAll D).puncturedLabels).hom r := by
  rw [functionsMap_toPuncturedAt (pierce D) r]
  refine congrArg _ ?_
  rw [(PuncturedDiscData.isSubtuple (pierce D)).discMap_id
    (PuncturedDiscData.testHom_id D.algebra)]
  rfl

/-- The punctured disc is affine, with the ideals of its punctured points trivial on it. -/
theorem exists_isAffineOpen (D : PuncturedDiscData X) :
    IsAffineOpen (puncturedAt D.tuple D.puncturedLabels) ∧
      ∀ p : Spec (discRing D.tuple), p ∈ puncturedAt D.tuple D.puncturedLabels ↔
        ¬ ∏ i ∈ (Set.toFinite D.puncturedLabels).toFinset,
          pointDiscIdeal D.tuple i ≤ p.asIdeal := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (X := X) (S := testScheme D.algebra) D.tuple
  refine ⟨hi.isAffineOpen_puncturedAt (R := D.algebra) D.puncturedLabels, fun p => ?_⟩
  rw [p.isPrime.prod_le]
  show p ∈ (⋃ i ∈ D.puncturedLabels, PrimeSpectrum.zeroLocus _)ᶜ ↔ _
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.Finite.mem_toFinset]
  exact ⟨fun h x hx => h x hx.1 hx.2, fun h x hx hp => h x ⟨hx, hp⟩⟩

/-- A punctured point has the unit ideal. -/
theorem pointIdeal_eq_top {p : {p // p ∈ D.points}} (hp : p.1 ∈ D.punctured) :
    pointIdeal D p = ⊤ := by
  classical
  obtain ⟨hU, hmem⟩ := exists_isAffineOpen D
  have h := hU.map_eq_top_of_compl_zeroLocus hmem
  rw [IsAffineOpen.algebraMap_Spec_obj] at h
  refine top_unique (h.ge.trans (Ideal.map_mono ?_))
  exact Ideal.prod_le_inf.trans (Finset.inf_le ((Set.Finite.mem_toFinset _).2 hp))

/-- The functions on the fully punctured disc are those off the graphs. -/
theorem exists_ringEquiv_puncturedDisc (D : PuncturedDiscData X) :
    ∃ η : Γ(Spec (discRing D.tuple), show (Spec (discRing D.tuple)).Opens from
        puncturedDisc D.tuple) ≃+*
        puncturedAtFunctions D.tuple (punctureAll D).puncturedLabels,
      ∀ s, η (algebraMap (discRing D.tuple) _ s) =
        (toPuncturedAt D.tuple (punctureAll D).puncturedLabels).hom s := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (X := X) (S := testScheme D.algebra) D.tuple
  have hall : puncturedAt D.tuple (punctureAll D).puncturedLabels =
      (show (Spec (discRing D.tuple)).Opens from puncturedDisc D.tuple) := by
    refine Eq.trans ?_ ((hi.preimage_graphsComplementOpens id).symm.trans hi.preimage_compl_support)
    exact congrArg (puncturedAt D.tuple) (Set.ext fun p => iff_of_true p.2 ⟨p, rfl⟩)
  let ι := (Spec (discRing D.tuple)).presheaf.map (eqToHom hall).op
  refine ⟨(asIso ι).commRingCatIsoToRingEquiv, fun s => ?_⟩
  show ι (algebraMap (discRing D.tuple) _ s) = _
  rw [IsAffineOpen.algebraMap_Spec_obj, ← CategoryTheory.comp_apply, Category.assoc,
    ← Functor.map_comp]
  rfl

/-- Functions of the disc are functions of the fully punctured one. -/
theorem toPuncturedAt_full_injective (D : PuncturedDiscData X) :
    Function.Injective (toPuncturedAt D.tuple (punctureAll D).puncturedLabels).hom := by
  obtain ⟨η, hη⟩ := exists_ringEquiv_puncturedDisc D
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (X := X) (S := testScheme D.algebra) D.tuple
  intro a b hab
  let := (discParamMap (R := D.algebra) i).toAlgebra
  refine hi.isBandIdeal.injective (η.injective ?_)
  rw [hη, hη]
  exact hab

/-- The ideal of the graphs is invertible among the functions off them. -/
theorem exists_inverse_discKer (D : PuncturedDiscData X) :
    ∃ (m : ℕ) (t : Fin m → discRing D.tuple)
      (q : Fin m → puncturedAtFunctions D.tuple (punctureAll D).puncturedLabels),
      (∀ j, t j ∈ discKer D.tuple 0) ∧
      (∀ j, ∀ s ∈ discKer D.tuple 0,
        (toPuncturedAt D.tuple (punctureAll D).puncturedLabels).hom s * q j ∈
          (toPuncturedAt D.tuple (punctureAll D).puncturedLabels).hom.range) ∧
      ∑ j, (toPuncturedAt D.tuple (punctureAll D).puncturedLabels).hom (t j) * q j = 1 := by
  obtain ⟨η, hη⟩ := exists_ringEquiv_puncturedDisc D
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (X := X) (S := testScheme D.algebra) D.tuple
  let := (discParamMap (R := D.algebra) i).toAlgebra
  obtain ⟨m, t, q, ht, hq, h1⟩ := (hi.isBandIdeal (R := D.algebra)).exists_inverse_family 1
  refine ⟨m, t, fun j => η (q j), fun j => pow_one (discKer D.tuple 0) ▸ ht j, fun j s hs => ?_,
    ?_⟩
  · obtain ⟨a, ha⟩ := hq j s ((pow_one (discKer D.tuple 0)).symm ▸ hs)
    exact ⟨a, by rw [← hη, ← hη, ha, map_mul]⟩
  · rw [← map_one η, ← h1, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hη]

/-- **Functions on a punctured disc are functions on the fully punctured one.** -/
theorem pierce_injective (D : PuncturedDiscData X) :
    Function.Injective (PuncturedDiscData.functionsFunctor.map (pierce D)).hom := by
  classical
  obtain ⟨hU, hmem⟩ := exists_isAffineOpen D
  set U := puncturedAt D.tuple D.puncturedLabels
  set J := ∏ i ∈ (Set.toFinite D.puncturedLabels).toFinset, pointDiscIdeal D.tuple i
  let g : Γ(Spec (discRing D.tuple), U) →+*
      puncturedAtFunctions D.tuple (punctureAll D).puncturedLabels :=
    (PuncturedDiscData.functionsMap (pierce D)).hom
  suffices hg : Function.Injective g from hg
  refine (injective_iff_map_eq_zero g).2 fun z hz => ?_
  let f := algebraMap (discRing D.tuple) Γ(Spec (discRing D.tuple), U)
  have hf : ∀ r, f r = (toPuncturedAt D.tuple D.puncturedLabels).hom r := fun r => by
    simp only [f, IsAffineOpen.algebraMap_Spec_obj]
    rfl
  let 𝔞 : Ideal Γ(Spec (discRing D.tuple), U) :=
    LinearMap.ker (LinearMap.mulRight Γ(Spec (discRing D.tuple), U) z)
  have hJ : J.map f ≤ 𝔞.radical := Ideal.map_le_iff_le_comap.2 fun b hb => by
    obtain ⟨q, a, ha⟩ := hU.exists_pow_mul_eq (b := b) rfl
      (fun p hp => (hmem p).2 fun h => hp (h hb)) z
    have h0 : a = 0 := toPuncturedAt_full_injective D <| by
      refine ((pierce_toPuncturedAt D a).symm.trans ?_).trans (map_zero _).symm
      change g ((toPuncturedAt D.tuple D.puncturedLabels).hom a) = 0
      rw [← hf]
      refine (congrArg g ha.symm).trans ?_
      rw [map_mul]
      exact (congrArg (_ * ·) hz).trans (mul_zero _)
    exact ⟨q, show f b ^ q * z = 0 by rw [ha, h0, map_zero]⟩
  have htop : 𝔞 = ⊤ := Ideal.radical_eq_top.1 <| top_unique
    ((hU.map_eq_top_of_compl_zeroLocus hmem).ge.trans hJ)
  have h1 : (1 : Γ(Spec (discRing D.tuple), U)) * z = 0 := htop.ge Submodule.mem_top
  exact (one_mul z).symm.trans h1

/-- The ideal of a point goes to that of the point over it. -/
theorem map_pointIdeal (f : D ⟶ D') {p : {p // p ∈ D.points}} {q : {p // p ∈ D'.points}}
    (h : testHom f.map ≫ p.1 = q.1) :
    (pointIdeal D p).map (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom =
      pointIdeal D' q := by
  rw [pointIdeal, pointIdeal, ← (PuncturedDiscData.isSubtuple f).map_pointDiscIdeal h,
    Ideal.map_map, Ideal.map_map]
  exact congrArg (fun φ => Ideal.map φ _) (RingHom.ext fun r => functionsMap_toPuncturedAt f r)

/-- The ideal of a point that leaves the disc becomes the unit ideal. -/
theorem map_pointIdeal_eq_top (f : D ⟶ D') {p : {p // p ∈ D.points}}
    (h : LiesOffGraphs (fun q : {q // q ∈ D'.points} => q.1.left) (𝟙 _)
      (testHom f.map ≫ p.1).left) :
    (pointIdeal D p).map (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom = ⊤ := by
  rw [pointIdeal, Ideal.map_map]
  refine (congrArg (fun φ => Ideal.map φ _) (RingHom.ext (g :=
    (toPuncturedAt D'.tuple D'.puncturedLabels).hom.comp
      (PuncturedDiscData.isSubtuple f).discMap.hom)
    fun r => functionsMap_toPuncturedAt f r)).trans ?_
  rw [← Ideal.map_map]
  exact (congrArg (Ideal.map _)
    ((PuncturedDiscData.isSubtuple f).map_pointDiscIdeal_eq_top h)).trans (Ideal.map_top _)

end LanglandsTheory

end
