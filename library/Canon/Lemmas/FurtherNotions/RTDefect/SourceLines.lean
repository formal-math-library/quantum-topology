/-
The labels of lines over the algebras of one ribbon category.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.FusedWalls

/-!
# Lines at the walls of given algebras

In a theory with one region the surfaces are labelled by the Δ-separable symmetric Frobenius
algebras `A` of its category, and the lines by lists of such algebras with signs together with a
cyclic multimodule over the list.  Among the walls from a region to itself these are the walls
`A ⊠ 1`, and the lines at such walls are these labels.

* `FurtherNotions.RTDefect.labelsLine_algebras_iff`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe u v w t t'

namespace FurtherNotions.RTDefect

section Names

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t} {L' : Type t'}
  {alg : L' → Mon B.Obj} (φ : L → L') {n : ℕ} {list : Fin n → L × ℤˣ}

/-- A cyclic multimodule over algebras that get new names, different names in the list being kept
apart. -/
def rename (hφ : ∀ i j, φ (list i).1 = φ (list j).1 → (list i).1 = (list j).1)
    (M : CyclicMultimodule B (fun l => alg (φ l)) list) :
    CyclicMultimodule B alg fun i => (φ (list i).1, (list i).2) where
  obj := M.obj
  act i a h := h ▸ M.act i rfl
  act_comm := M.act_comm
  rotation p hp h := M.rotation p hp fun i =>
    Prod.ext (hφ _ _ (Prod.mk.inj (h i)).1) (Prod.mk.inj (h i)).2
  rotation_zero hp _ := M.rotation_zero hp _
  rotation_add p q hp hq hpq _ _ _ := M.rotation_add p q hp hq hpq _ _ _
  rotation_full hp _ := M.rotation_full hp _
  rotation_act p hp h i := by
    have h₀ : ∀ j, list ((finRotate n ^ p) j) = list j := fun j =>
      Prod.ext (hφ _ _ (Prod.mk.inj (h j)).1) (Prod.mk.inj (h j)).2
    have key : ∀ (j : Fin n) (a : L × ℤˣ) (h₀ : list j = a)
        (h : (φ (list j).1, (list j).2) = (φ a.1, a.2)),
        (h ▸ M.act j rfl : ModObj (signedAlgebra B alg (φ a.1, a.2)).X M.obj) = M.act j h₀ := by
      rintro j _ rfl h
      rfl
    rw [key _ _ (h₀ i) (h i)]
    exact M.rotation_act p hp h₀ i

/-- A cyclic multimodule over renamed algebras under the old names. -/
def unname (M : CyclicMultimodule B alg fun i => (φ (list i).1, (list i).2)) :
    CyclicMultimodule B (fun l => alg (φ l)) list where
  obj := M.obj
  act i a h := h ▸ M.act i rfl
  act_comm := M.act_comm
  rotation p hp h := M.rotation p hp fun i => congrArg (fun a : L × ℤˣ => (φ a.1, a.2)) (h i)
  rotation_zero hp _ := M.rotation_zero hp _
  rotation_add p q hp hq hpq _ _ _ := M.rotation_add p q hp hq hpq _ _ _
  rotation_full hp _ := M.rotation_full hp _
  rotation_act p hp h i := by
    have h' : ∀ j, (φ (list ((finRotate n ^ p) j)).1, (list ((finRotate n ^ p) j)).2) =
        (φ (list j).1, (list j).2) := fun j => congrArg (fun a : L × ℤˣ => (φ a.1, a.2)) (h j)
    have key : ∀ (j : Fin n) (a : L × ℤˣ) (h₀ : list j = a)
        (h : (φ (list j).1, (list j).2) = (φ a.1, a.2)),
        (h₀ ▸ M.act j rfl : ModObj (signedAlgebra B (fun l => alg (φ l)) a).X M.obj) =
          M.act j h := by
      rintro j _ rfl h
      rfl
    rw [key _ _ (h i) (h' i)]
    exact M.rotation_act p hp h' i

end Names

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The wall `A ⊠ 1` from a region to itself, for an algebra `A` of its category. -/
abbrev algebraWall (h : ∀ i, IsRibbon (θ i)) (r : ι) :
    letI := twistPivotal (θ r) (h r).1
    DefectTQFT.SymmetricFrobeniusAlgebra (C r) → WallLabel P :=
  letI := twistPivotal (θ r) (h r).1
  fun A => ⟨r, r, surfaceLeft P (h r) (h r) A.obj A.isDeltaSeparableSymmetric⟩

attribute [local instance] regionPivotal

/-- **The lines of one category.**  The lines at the walls of given Δ-separable symmetric Frobenius
algebras of a ribbon category, with signs, are the cyclic multimodules over this list of algebras.
Different algebras are to have different walls, since the equivariance depends on which members of
the list are equal. -/
theorem labelsLine_algebras_iff [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
    (h : ∀ i, IsRibbon (θ i)) (r : ι) [Limits.HasFiniteBiproducts (C r)] :
    letI := twistPivotal (θ r) (h r).1
    ∀ {n : ℕ} (list : Fin n → DefectTQFT.SymmetricFrobeniusAlgebra (C r) × ℤˣ)
      (_ : ∀ i j, algebraWall P h r (list i).1 = algebraWall P h r (list j).1 →
        (list i).1 = (list j).1) (X : C r),
      LabelsLine E X (fun i => (algebraWall P h r (list i).1, (list i).2)) ↔
        ∃ M : CyclicMultimodule (regionCat (k := k) r (h r)) (fun A => ⟨A.obj⟩) list,
          Nonempty (X ≅ M.obj) := by
  let _ := twistPivotal (θ r) (h r).1
  intro n list hl X
  have hr := Finset.mem_singleton_self r
  have hE : IsRibbon (regionProduct E {r}).twist := isRibbon_regionProduct _ fun _ => h _
  obtain ⟨A, h₁, h₂⟩ := exists_regionAlgebra (P := P) (E := E) rfl hr hE (h r)
  let F := regionFunctor E {r} hr
  have hb := bijective_regionFunctor_map (E := E) rfl hr
  have : F.Full := ⟨fun f => (hb _ _).2 f⟩
  have : F.Faithful := ⟨fun h => (hb _ _).1 h⟩
  let w (D : DefectTQFT.SymmetricFrobeniusAlgebra (C r)) : WallAmong P {r} :=
    ⟨algebraWall P h r D, hr, hr⟩
  have e (D : DefectTQFT.SymmetricFrobeniusAlgebra (C r)) :
      Nonempty ((⟨(A (w D)).obj⟩ : Mon (C r)) ≅ ⟨D.obj⟩) := by
    obtain ⟨e⟩ := h₁ (w D)
    exact ⟨F.mapMon.preimageIso (e ≪≫ pairOneIso F F (P r r) _ (wallFunctorIso P E {r} hr hr)
      (isMonoidal_wallFunctorIso P E {r} hr hr) ⟨D.obj⟩)⟩
  let B : LinearRibbonCat k := regionCat r (h r)
  refine (labelsLine_iff hE (fun i => (w (list i).1, (list i).2)) (fun _ => rfl) X).trans
    ((h₂ _ X).trans ⟨fun ⟨M, i⟩ => ?_, fun ⟨M, i⟩ => ?_⟩)
  · exact ⟨(unname w M).map (B' := B) (𝟭 B.Obj) (fun _ => rfl) fun D =>
      (e D).some.inv ≫ Functor.mapMonIdIso.inv.app _, i⟩
  · exact ⟨rename w (fun i j hij => hl i j (congrArg Subtype.val hij))
      (M.map (B' := B) (𝟭 B.Obj) (fun _ => rfl) fun D =>
        (e D).some.hom ≫ Functor.mapMonIdIso.inv.app _), i⟩

end FurtherNotions.RTDefect

end
