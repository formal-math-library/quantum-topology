import Canon.Lemmas.LanglandsSatake.Fibre.Translation
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation

/-!
# The translation automorphism of a family of lattice ambients

Let `σ` be an involution of a `k`-algebra `R` and `s` an element with `σ s = -s`.  The substitution
`t ↦ t + s` on the slots, together with `σ` on the scalars, is an involution of the ambient over
`R`, taken over `k`.  At a rational point it is the translation by the value of `s` followed by the
change of point, so it is the identity on the fibre at a fixed point where `s` vanishes.

## Main definitions

* `LanglandsSatake.slotTranslation`: the substitution on the slots.
* `LanglandsSatake.familyTranslation`: the involution of the ambient over `R`.

## Main results

* `LanglandsSatake.familyTranslation_hom_hom`: it lies over `σ`.
* `LanglandsSatake.familySlice_familyTranslation`: its value at rational points.
* `LanglandsSatake.familySlice_familyTranslation_eq_self`: it is the identity at the origin.
* `LanglandsSatake.familySlice_lineTranslation`: over the line, the fibres at `a` and `-a`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Matrix

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) {R : Type u} [CommRing R]

/-- The substitution `t ↦ t + s` on the slots of a level. -/
def slotTranslation (s : R) (j : Fin ρ.count) : Matrix (ρ.Slots j N) (ρ.Slots j N) R :=
  (windowTranslation (ρ.size j) (2 * N) s).submatrix Equiv.ulift Equiv.ulift

theorem slotTranslation_map {S : Type u} [CommRing S] (φ : R →+* S) (s : R) (j : Fin ρ.count) :
    (slotTranslation ρ N s j).map φ = slotTranslation ρ N (φ s) j := by
  rw [slotTranslation, ← Matrix.submatrix_map, windowTranslation_map]
  rfl

theorem slotTranslation_zero (j : Fin ρ.count) : slotTranslation ρ N (0 : R) j = 1 := by
  rw [slotTranslation, windowTranslation_zero, Matrix.submatrix_one_equiv]

theorem slotTranslation_mul_neg (s : R) (j : Fin ρ.count) :
    slotTranslation ρ N s j * slotTranslation ρ N (-s) j = 1 := by
  rw [slotTranslation, slotTranslation, Matrix.submatrix_mul_equiv, windowTranslation_mul_neg,
    Matrix.submatrix_one_equiv]

theorem slotTranslation_rightInverse (s : R) (j : Fin ρ.count) :
    ∃ D, slotTranslation ρ N s j * D = 1 :=
  ⟨_, slotTranslation_mul_neg ρ N s j⟩

variable [Algebra k R] (σ : R →ₐ[k] R) (s : R)

/-- The translation and the involution as an endomorphism of the ambient over `R`, over `k`. -/
def familyTranslationHom :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj (ρ.latticeAmbient N R) ⟶
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj (ρ.latticeAmbient N R) :=
  Over.homMk (ρ.ambientMap N σ.toRingHom (slotTranslation ρ N s)
      (slotTranslation_rightInverse ρ N s)) (by
    rw [Over.map_obj_hom, ← Category.assoc, MatrixRealisation.ambientMap_hom, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => _ ≫ Spec.map (CommRingCat.ofHom f)) σ.comp_algebraMap)

variable {σ s}

theorem familyTranslationHom_comp_self (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s) :
    familyTranslationHom ρ N σ s ≫ familyTranslationHom ρ N σ s = 𝟙 _ := by
  have h : ∀ j, slotTranslation ρ N s j * (slotTranslation ρ N s j).map σ.toRingHom = 1 :=
    fun j => by
      rw [slotTranslation_map]
      exact (congrArg (fun x => slotTranslation ρ N s j * slotTranslation ρ N x j) hs).trans
        (slotTranslation_mul_neg ρ N s j)
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.id_left]
  change ρ.ambientMap N σ.toRingHom _ _ ≫ ρ.ambientMap N σ.toRingHom _ _ = _
  rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => ⟨1, by rw [h j, mul_one]⟩]
  exact (ρ.ambientMap_congr N (congrArg AlgHom.toRingHom hσ) (funext h) _
    fun j => ⟨1, mul_one 1⟩).trans (ρ.ambientMap_one N fun j => ⟨1, mul_one 1⟩)

/-- **The translation automorphism of the family**: `t ↦ t + s` on the slots, `σ` on `R`. -/
def familyTranslation (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s) :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj (ρ.latticeAmbient N R) ≅
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj (ρ.latticeAmbient N R) where
  hom := familyTranslationHom ρ N σ s
  inv := familyTranslationHom ρ N σ s
  hom_inv_id := familyTranslationHom_comp_self ρ N hσ hs
  inv_hom_id := familyTranslationHom_comp_self ρ N hσ hs

/-- The translation lies over the involution. -/
theorem familyTranslation_hom_hom (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s) :
    (familyTranslation ρ N hσ hs).hom.left ≫ (ρ.latticeAmbient N R).hom =
      (ρ.latticeAmbient N R).hom ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  ρ.ambientMap_hom N _ _ _

/-- **At a rational point** the translation moves the fibre by the value of `s` and goes to the
fibre at the opposite point. -/
theorem familySlice_familyTranslation (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s)
    (ε : R →ₐ[k] k) :
    ρ.familySlice N ε ≫ (familyTranslation ρ N hσ hs).hom =
      ρ.linearTranslation N (fun j => slotTranslation ρ N (ε s) j)
          (slotTranslation_rightInverse ρ N (ε s)) ≫ ρ.familySlice N (ε.comp σ) := by
  have hl : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k) *
      (slotTranslation ρ N s j).map ε.toRingHom = slotTranslation ρ N (ε s) j := fun j => by
    rw [one_mul, slotTranslation_map]
    rfl
  have hr : ∀ j, slotTranslation ρ N (ε s) j *
      (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k).map (RingHom.id k) =
        slotTranslation ρ N (ε s) j := fun j => by
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.comp_left]
  change ρ.ambientMap N ε.toRingHom (fun _ => 1) _ ≫ ρ.ambientMap N σ.toRingHom _ _ =
    ρ.ambientMap N (RingHom.id k) _ _ ≫ ρ.ambientMap N (ε.comp σ).toRingHom (fun _ => 1) _
  rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j =>
      ⟨_, (congrArg (· * _) (hl j)).trans (slotTranslation_mul_neg ρ N (ε s) j)⟩,
    ρ.ambientMap_comp N _ _ _ _ _ _ fun j =>
      ⟨_, (congrArg (· * _) (hr j)).trans (slotTranslation_mul_neg ρ N (ε s) j)⟩]
  exact ρ.ambientMap_congr N rfl (funext fun j => (hl j).trans (hr j).symm) _ _

/-- **At the origin** the translation is the identity. -/
theorem familySlice_familyTranslation_eq_self (hσ : σ.comp σ = AlgHom.id k R) (hs : σ s = -s)
    {ε : R →ₐ[k] k} (h0 : ε s = 0) (hε : ε.comp σ = ε) :
    ρ.familySlice N ε ≫ (familyTranslation ρ N hσ hs).hom = ρ.familySlice N ε := by
  rw [familySlice_familyTranslation, hε]
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left]
  change ρ.ambientMap N (RingHom.id k) _ _ ≫ _ = _
  rw [ρ.ambientMap_congr N rfl
      (funext fun j => (congrArg (slotTranslation ρ N · j) h0).trans (slotTranslation_zero ρ N j))
      _ fun j => ⟨1, mul_one 1⟩,
    ρ.ambientMap_one N, Category.id_comp]

section Line

open Polynomial

/-- The involution `X ↦ -X` of the line. -/
def lineInvolution (k : Type u) [Field k] : k[X] →ₐ[k] k[X] := aeval (-X)

theorem lineInvolution_comp_self :
    (lineInvolution k).comp (lineInvolution k) = AlgHom.id k k[X] :=
  Polynomial.algHom_ext (by simp [lineInvolution])

theorem lineInvolution_X : lineInvolution k X = -X := aeval_X _

/-- The translation automorphism of the family over the line. -/
def lineTranslation :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))).obj (ρ.latticeAmbient N k[X]) ≅
      (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))).obj (ρ.latticeAmbient N k[X]) :=
  familyTranslation ρ N (lineInvolution_comp_self (k := k)) lineInvolution_X

/-- Over the line the translation goes from the fibre at `a` to that at `-a` by `t ↦ t + a`. -/
theorem familySlice_lineTranslation (a : k) :
    ρ.familySlice N (aeval a) ≫ (lineTranslation ρ N).hom =
      ρ.linearTranslation N (fun j => slotTranslation ρ N a j)
          (slotTranslation_rightInverse ρ N a) ≫ ρ.familySlice N (aeval (-a)) := by
  rw [lineTranslation, familySlice_familyTranslation]
  simp only [aeval_X]
  congr 2
  exact Polynomial.algHom_ext (by simp [lineInvolution])

/-- On the fibre at the origin of the line the translation is the identity. -/
theorem familySlice_lineTranslation_zero :
    ρ.familySlice N (aeval (0 : k)) ≫ (lineTranslation ρ N).hom = ρ.familySlice N (aeval 0) :=
  familySlice_familyTranslation_eq_self ρ N _ _ (aeval_X _)
    (Polynomial.algHom_ext (by simp [lineInvolution]))

end Line

end LanglandsSatake

end
