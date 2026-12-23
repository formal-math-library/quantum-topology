/-
Shifted identity webs in nFoam• whose foams are scalars.
-/
import Canon.FoamCategories.BulletHomology
import Canon.Lemmas.Bicategory.Graded

/-!
# Shifted identity webs with scalar foams

Let every foam from the identity web of a sequence of labels to itself be a scalar in `nFoam•`,
the identity being non-zero.  Then between shifted identity webs there are scalars if the shifts
agree and nothing otherwise.

* `FoamCat.HasScalarEnd`: the hypothesis.
* `FoamCat.HasScalarEnd.eq_zero_of_mem_deg`: no foams of non-zero degree.
* `FoamCat.HasScalarEnd.qIdentity_hom_eq_zero`, `FoamCat.HasScalarEnd.exists_smul_qIdentity`,
  `FoamCat.HasScalarEnd.id_qIdentity_ne_zero`: the three statements on shifted identity webs.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ)

/-- The foams from the identity web on the labels `L` to itself are exactly the scalars in
`nFoam•`. -/
structure HasScalarEnd : Prop where
  /-- Every foam is a scalar. -/
  exists_scalar : ∀ ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some L) [] [],
    ∃ c : k, ρ - c • 1 ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (bulletFoamRel k n) (some L) [] []
  /-- The scalar is unique. -/
  eq_zero : ∀ c : k, c • (1 : FoamCell k) ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
    (bulletFoamRel k n) (some L) [] [] → c = 0

variable {k n L}

open FoamTwoCategory

/-- Foams between identity webs on `L` are scalars. -/
theorem HasScalarEnd.exists_smul (h : HasScalarEnd k n L) {b : NFoamBulletDiagrams k n}
    (hb : eraseObject (label b) = some L) {f : b ⟶ b} (hf : word f = []) (η : f ⟶ f) :
    ∃ c : k, η = c • 𝟙 f := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_foam η
  have hρ' := hρ
  rw [cellsBetween, hb, hf] at hρ'
  obtain ⟨c, hc⟩ := h.exists_scalar ρ hρ'
  refine ⟨c, ?_⟩
  rw [← foam_one, ← foam_smul c (one_mem_cells _ _),
    foam_eq_foam_iff hρ (Submodule.smul_mem _ c (one_mem_cells _ _)), hb, hf]
  exact hc

/-- A multiple of the identity web of `L` is zero only for the scalar zero. -/
theorem HasScalarEnd.eq_zero_of_smul (h : HasScalarEnd k n L) {b : NFoamBulletDiagrams k n}
    (hb : eraseObject (label b) = some L) {f : b ⟶ b} (hf : word f = []) {c : k}
    (hc : c • 𝟙 f = 0) : c = 0 := by
  rw [← foam_one, ← foam_smul c (one_mem_cells _ _), ← foam_zero f f,
    foam_eq_foam_iff (Submodule.smul_mem _ c (one_mem_cells _ _)) (zero_mem _), hb, hf,
    sub_zero] at hc
  exact h.eq_zero c hc

/-- Foams of non-zero degree between identity webs on `L` vanish. -/
theorem HasScalarEnd.eq_zero_of_mem_deg (h : HasScalarEnd k n L) {b : NFoamBulletDiagrams k n}
    (hb : eraseObject (label b) = some L) {f g : b ⟶ b} (hf : word f = []) (hg : word g = [])
    {d : ℤ} (hd : d ≠ 0) {η : f ⟶ g} (hη : η ∈ Grading.deg f g d) : η = 0 := by
  obtain rfl : f = g := word_injective (hf.trans hg.symm)
  obtain ⟨c, rfl⟩ := h.exists_smul hb hf η
  exact Grading.eq_zero_of_mem_of_mem hd hη
    (smul_mem_bulletDegree c (Grading.id_mem f))

variable {a : NFoam k n}

/-- The web of the image of a shifted identity has the empty word. -/
theorem word_bulletWeb_id (b : NFoamDiagrams k n) : word (bulletWeb (𝟙 b)) = [] :=
  rfl

/-- The idempotent of the image of a shifted identity is the identity foam. -/
theorem p_val_qIdentity (i : ℤ) (p q : PUnit.{1}) :
    (((toBullet a a).obj (qIdentity a i)).p p q).1 = 𝟙 (bulletWeb (𝟙 (underObj a))) :=
  (congrArg Subtype.val (congrFun (congrFun
    (CategoryTheory.Functor.map_id (bulletShifted a a).mapMat_
      (Shifted.oneSum (Shifted.Hom.mk (𝟙 (underObj a)) (-i)))) p) q)).trans (by
    obtain ⟨⟩ := p
    obtain ⟨⟩ := q
    exact congrArg Subtype.val (Mat_.id_apply_self
      ((bulletShifted a a).mapMat_.obj
        (Shifted.oneSum (Shifted.Hom.mk (𝟙 (underObj a)) (-i)))) PUnit.unit))

/-- Between different shifts of the identity web there are no foams in `nFoam•`. -/
theorem HasScalarEnd.qIdentity_hom_eq_zero (h : HasScalarEnd k n L)
    (hb : eraseObject (label (underObj a)) = some L) {i j : ℤ} (hij : i ≠ j)
    (φ : (toBullet a a).obj (qIdentity a i) ⟶ (toBullet a a).obj (qIdentity a j)) : φ = 0 := by
  refine Idempotents.Karoubi.hom_ext _ _ (funext fun p => funext fun q => Subtype.ext ?_)
  exact h.eq_zero_of_mem_deg hb (word_bulletWeb_id _) (word_bulletWeb_id _)
    (fun e => hij (by have : -i - -j = 0 := e; omega)) (φ.f p q).2

/-- Between equal shifts of the identity web there are only multiples of the identity. -/
theorem HasScalarEnd.exists_smul_qIdentity (h : HasScalarEnd k n L)
    (hb : eraseObject (label (underObj a)) = some L) (i : ℤ)
    (φ : (toBullet a a).obj (qIdentity a i) ⟶ (toBullet a a).obj (qIdentity a i)) :
    letI : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
      Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
    letI : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) :=
      Idempotents.Karoubi.linear k
    ∃ c : k, φ = c • 𝟙 _ := by
  let _ : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  let _ : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) :=
    Idempotents.Karoubi.linear k
  obtain ⟨c, hc⟩ := h.exists_smul hb (word_bulletWeb_id _) (φ.f PUnit.unit PUnit.unit).1
  refine ⟨c, Idempotents.Karoubi.hom_ext _ _ ?_⟩
  funext p q
  refine Subtype.ext (hc.trans ?_)
  erw [← p_val_qIdentity (a := a) i p q]
  rfl

/-- The shifted identity webs are not zero. -/
theorem HasScalarEnd.id_qIdentity_ne_zero [Nontrivial k] (h : HasScalarEnd k n L)
    (hb : eraseObject (label (underObj a)) = some L) (i : ℤ) :
    𝟙 ((toBullet a a).obj (qIdentity a i)) ≠ 0 := fun e => by
  have he := congrArg Subtype.val (congrFun (congrFun
    (congrArg Idempotents.Karoubi.Hom.f e) PUnit.unit) PUnit.unit)
  refine one_ne_zero (h.eq_zero_of_smul hb (word_bulletWeb_id (underObj a)) (c := (1 : k)) ?_)
  rw [one_smul]
  exact (p_val_qIdentity i PUnit.unit PUnit.unit).symm.trans he

end FoamCat

end
