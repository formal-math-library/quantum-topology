import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeDiscAffine
import Canon.Lemmas.LanglandsTheory.PuncturedDiscGraphs

/-!
# The disc of a node as the disc of a tuple with repetitions

A tuple that runs over all the points of a disc, possibly with repetitions, has the same disc, as
the ideals of the graphs contain powers of each other, and the same punctured disc.  So the discs of
one tuple of labels over all parameters are discs of nodes, although points may meet.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.Hecke.exists_discFunctions_iso_of_covers`
* `LanglandsTheory.Hecke.discFunctions_natural_of_covers`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsTheory.PointsDescend

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {D : PuncturedDiscData X}
  {x : I → ((Spec (.of D.algebra)).asOver (Spec (.of k)) ⟶ X)}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Fintype I] in
/-- The points of a disc are a subtuple of a tuple that runs over them. -/
theorem isSubtuple_of_covers (hall : ∀ p ∈ D.points, ∃ i, x i = p) :
    IsSubtuple (𝟙 (testScheme D.algebra)) x D.tuple :=
  ⟨Subtype.val_injective, fun p => (hall p.1 p.2).imp fun _ hi => (Category.id_comp _).trans hi⟩

/-- **A tuple that runs over the points of a disc has the functions of the disc and of the
punctured disc.** -/
theorem exists_discFunctions_iso_of_covers (hD : D.punctured = ∅) (hmem : ∀ i, x i ∈ D.points)
    (hall : ∀ p ∈ D.points, ∃ i, x i = p) :
    ∃ (χ : discFunctions D →ₐ[k] discRing x)
      (χK : discFunctions (punctureAll D) →ₐ[k] puncturedRing x),
      Function.Bijective χ ∧ Function.Bijective χK ∧
        (∀ s, χK (discFunctionsMap (toPunctureAll D) s) =
          algebraMap (discRing x) (puncturedRing x) (χ s)) ∧
        ∀ s, χ ((toPuncturedAt D.tuple D.puncturedLabels).hom
          ((isSubtuple_of_covers hall).discMap s)) = s := by
  classical
  let h := isSubtuple_of_covers hall
  -- the disc
  have : IsIso h.discMap := by
    obtain ⟨h', hh', he⟩ := exists_discMap_eq_comp
      (a := 𝟙 (testScheme D.algebra)) (x := x) (x' := D.tuple)
      (fun i => ⟨⟨x i, hmem i⟩, Category.id_comp _⟩) h
    have key : ∀ {z : I → ((Spec (.of D.algebra)).asOver (Spec (.of k)) ⟶ X)}
        (g : IsSubtuple (𝟙 (testScheme D.algebra)) z D.tuple), z = x → IsIso g.discMap →
        IsIso h.discMap := by
      rintro z g rfl hg
      exact hg
    exact key h' (funext fun i => Category.id_comp _) hh'
  obtain ⟨χ₀, χK₀, hχ₀, hK₀, hsq₀, hχe⟩ := exists_discFunctions_iso (D := D) (x := D.tuple) hD
    Subtype.val_injective (fun i => i.2) fun p hp => ⟨⟨p, hp⟩, rfl⟩
  have hid : ∀ s, χ₀ ((toPuncturedAt D.tuple D.puncturedLabels).hom s) = s := fun s =>
    (hχe s).trans (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (IsSubtuple.discMap_id (isSubtuple_tuple (D := D) (x := D.tuple) Subtype.val_injective
        fun i => i.2) rfl)) s)
  let b := h.discMap.hom
  have hb : Function.Bijective b := ConcreteCategory.bijective_of_isIso h.discMap
  have hbk : ∀ r, b (algebraMap k (discRing x) r) = algebraMap k (discRing D.tuple) r := fun r =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (show CommRingCat.ofHom (algebraMap k (discRing x)) ≫ h.discMap =
          CommRingCat.ofHom (algebraMap k (discRing D.tuple)) by
        rw [algebraMap_discRing_eq, algebraMap_discRing_eq, Category.assoc,
          h.discBaseMap_discMap])) r
  let eb : discRing x ≃ₐ[k] discRing D.tuple :=
    AlgEquiv.ofBijective { toRingHom := b, commutes' := hbk } hb
  -- the punctured disc
  have hle : (show (Spec (discRing D.tuple)).Opens from puncturedDisc D.tuple) ≤
      Spec.map h.discMap ⁻¹ᵁ (show (Spec (discRing x)).Opens from puncturedDisc x) := by
    rw [← puncturedAt_univ x, ← puncturedAt_univ D.tuple]
    exact h.puncturedAt_le fun i _ => Or.inl ⟨⟨x i, hmem i⟩, trivial, Category.id_comp _⟩
  have hge : (show (Spec (discRing x)).Opens from puncturedDisc x) ≤
      Spec.map (inv h.discMap) ⁻¹ᵁ
        (show (Spec (discRing D.tuple)).Opens from puncturedDisc D.tuple) := by
    rw [← puncturedAt_univ x, ← puncturedAt_univ D.tuple]
    intro q hq hq'
    refine hq ?_
    obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 hq'
    obtain ⟨i, hi⟩ := hall j.1 j.2
    refine Set.mem_iUnion₂.2 ⟨i, trivial, fun a ha => ?_⟩
    have ha' : b a ∈ pointDiscIdeal D.tuple j :=
      (h.map_pointDiscIdeal (i := i) (j := j) ((Category.id_comp _).trans hi)).le
        (Ideal.mem_map_of_mem _ ha)
    have := hj ha'
    change (inv h.discMap).hom (b a) ∈ (q : PrimeSpectrum _).asIdeal at this
    rwa [show (inv h.discMap).hom (b a) = a from DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id h.discMap)) a] at this
  let eK := (Spec.map h.discMap).appLE _ _ hle
  let eK' := (Spec.map (inv h.discMap)).appLE _ _ hge
  have : IsIso eK := by
    refine ⟨eK', ?_, ?_⟩
    · exact (appLE_eq_comp (φ := 𝟙 _) (((Spec.map_comp _ _).symm.trans
        ((congrArg Spec.map (IsIso.hom_inv_id h.discMap)).trans (Spec.map_id _))).symm) hle hge
        le_rfl).symm.trans (appLE_id _)
    · exact (appLE_eq_comp (φ := 𝟙 _) (((Spec.map_comp _ _).symm.trans
        ((congrArg Spec.map (IsIso.inv_hom_id h.discMap)).trans (Spec.map_id _))).symm) hge hle
        le_rfl).symm.trans (appLE_id _)
  have hKb : Function.Bijective eK.hom := ConcreteCategory.bijective_of_isIso eK
  have hKsq : ∀ a, eK.hom (algebraMap (discRing x) (puncturedRing x) a) =
      algebraMap (discRing D.tuple) (puncturedRing D.tuple) (b a) := fun a => by
    rw [IsAffineOpen.algebraMap_Spec_obj, IsAffineOpen.algebraMap_Spec_obj]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_appLE h.discMap hle)) a
  let eKb : puncturedRing x ≃ₐ[k] puncturedRing D.tuple :=
    AlgEquiv.ofBijective
      { toRingHom := eK.hom
        commutes' := fun r => (hKsq _).trans (congrArg _ (hbk r)) } hKb
  refine ⟨eb.symm.toAlgHom.comp χ₀, eKb.symm.toAlgHom.comp χK₀, eb.symm.bijective.comp hχ₀,
    eKb.symm.bijective.comp hK₀, fun s => ?_, fun s => ?_⟩
  · refine eKb.injective ((eKb.apply_symm_apply _).trans ((hsq₀ s).trans ?_))
    exact (congrArg (algebraMap _ _) (eb.apply_symm_apply (χ₀ s)).symm).trans (hKsq _).symm
  · exact (congrArg eb.symm (hid _)).trans (eb.symm_apply_apply s)

variable {D' : PuncturedDiscData X}
  {y : I → ((Spec (.of D'.algebra)).asOver (Spec (.of k)) ⟶ X)}

/-- **The identifications respect changes of parameters.** -/
theorem discFunctions_natural_of_covers
    (hall : ∀ p ∈ D.points, ∃ i, x i = p) (hmem' : ∀ i, y i ∈ D'.points)
    (hall' : ∀ p ∈ D'.points, ∃ i, y i = p)
    {χ : discFunctions D →ₐ[k] discRing x} {χ' : discFunctions D' →ₐ[k] discRing y}
    (hχ : ∀ s, χ ((toPuncturedAt D.tuple D.puncturedLabels).hom
      ((isSubtuple_of_covers hall).discMap s)) = s)
    (hχb : Function.Bijective χ)
    (hχ' : ∀ s, χ' ((toPuncturedAt D'.tuple D'.puncturedLabels).hom
      ((isSubtuple_of_covers hall').discMap s)) = s)
    (f : D ⟶ D') (hy : ∀ j, y j = algHomEquivSpec f.map.hom ≫ x j) (s : discFunctions D) :
    χ' (discFunctionsMap f s) = discHom hy (χ s) := by
  let h := isSubtuple_of_covers hall
  obtain ⟨t, rfl⟩ : ∃ t, (toPuncturedAt D.tuple D.puncturedLabels).hom (h.discMap t) = s :=
    ⟨χ s, hχb.1 (hχ _)⟩
  rw [hχ]
  have hxy : IsSubtuple (testHom f.map) x D'.tuple := ⟨Subtype.val_injective, fun p => by
    obtain ⟨i, hi⟩ := hall' p.1 p.2
    exact ⟨i, (hy i).symm.trans hi⟩⟩
  obtain rfl : y = fun j => algHomEquivSpec f.map.hom ≫ x j := funext hy
  have hto : toPuncturedAt D.tuple D.puncturedLabels ≫ PuncturedDiscData.functionsMap f =
      (PuncturedDiscData.isSubtuple f).discMap ≫ toPuncturedAt D'.tuple D'.puncturedLabels :=
    ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap (PuncturedDiscData.puncturedAt_le f)
  have e₁ : h.discMap ≫ (PuncturedDiscData.isSubtuple f).discMap = hxy.discMap :=
    (hxy.discMap_comp h (PuncturedDiscData.isSubtuple f) (Category.comp_id _).symm).symm
  obtain ⟨h', -, he⟩ := exists_discMap_eq_comp (a := testHom f.map) (x := x) (x' := D'.tuple)
    (fun i => ⟨⟨_, hmem' i⟩, rfl⟩) hxy
  have key : h.discMap ≫ toPuncturedAt D.tuple D.puncturedLabels ≫
      PuncturedDiscData.functionsMap f =
      discRingMap (testHom f.map) x ≫ (isSubtuple_of_covers hall').discMap ≫
        toPuncturedAt D'.tuple D'.puncturedLabels := by
    rw [hto, ← Category.assoc, e₁, he, Category.assoc]
  refine (congrArg χ' (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) t)).trans
    ((hχ' _).trans ?_)
  show _ = (discHom hy).toRingHom t
  rw [toRingHom_discHom, discRingHom_eq]
  rfl

end LanglandsTheory.Hecke
