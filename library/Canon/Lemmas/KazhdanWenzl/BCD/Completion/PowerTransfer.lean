import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.KazhdanWenzl.BCD.Completion.TowerTransfer
import Canon.Lemmas.KazhdanWenzl.BCD.TowerEquivalence
import Canon.Lemmas.KazhdanWenzl.WordComoduleTower

/-!
# Power towers carried along fully faithful braided functors

* `TubaWenzl.lpowIso`: the image of a tensor power is the tensor power of the image.
* `TubaWenzl.powEnd`: a fully faithful linear monoidal functor identifies the endomorphism
  algebras of the tensor powers.
* `TubaWenzl.Tower.IsPowerTower.mapEquiv`: along a braided one a power tower stays a power tower,
  for the image of the pairing.
-/

universe w v v' u u'

namespace TubaWenzl

open CategoryTheory MonoidalCategory KazhdanWenzl Functor.LaxMonoidal Functor.OplaxMonoidal

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : D ⥤ C) [F.Monoidal] (x : D)

/-- The image of a tensor power is the tensor power of the image. -/
def lpowIso : ∀ n, F.obj (lpow x n) ≅ lpow (F.obj x) n
  | 0 => (Functor.Monoidal.εIso F).symm
  | n + 1 => (Functor.Monoidal.μIso F (lpow x n) x).symm ≪≫ whiskerRightIso (lpowIso n) (F.obj x)

variable (k : Type w) [Field k] [Preadditive D] [Linear k D] [Preadditive C] [Linear k C]
  [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- The endomorphisms of the powers of an object and of its image under a fully faithful linear
monoidal functor. -/
noncomputable def powEnd (n : ℕ) : End (lpow x n) ≃ₐ[k] End (lpow (F.obj x) n) :=
  (AlgEquiv.ofBijective
      (AlgHom.ofLinearMap (A := End (lpow x n)) (B := End (F.obj (lpow x n))) (F.mapLinearMap k)
        (F.map_id _) fun f g => F.map_comp g f)
      ⟨F.map_injective, F.map_surjective⟩).trans
    (endConjAlgEquiv k (lpowIso F x n))

/-- The identification of endomorphism algebras conjugates the image by the power isomorphism. -/
theorem powEnd_apply (n : ℕ) (f : End (lpow x n)) :
    powEnd F x k n f = (lpowIso F x n).inv ≫ F.map f ≫ (lpowIso F x n).hom :=
  endConjAlgEquiv_apply k _ _

omit [Preadditive D] [Preadditive C] [F.Additive] [F.Full] [F.Faithful] in
/-- The conjugate by the structure maps of the image of `f ▷ x`. -/
theorem conj_map_whiskerRight {Y : D} {Z : C} (φ : F.obj Y ≅ Z) (f : Y ⟶ Y) :
    ((Functor.Monoidal.μIso F Y x).symm ≪≫ whiskerRightIso φ (F.obj x)).inv ≫ F.map (f ▷ x) ≫
        ((Functor.Monoidal.μIso F Y x).symm ≪≫ whiskerRightIso φ (F.obj x)).hom =
      (φ.inv ≫ F.map f ≫ φ.hom) ▷ F.obj x := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc,
    comp_whiskerRight]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc]

omit [Preadditive D] [Preadditive C] [F.Additive] [F.Full] [F.Faithful] in
/-- The conjugate by the structure maps of the image of a morphism on the last two factors. -/
theorem conj_map_lastTwo {Y : D} {Z : C} (φ : F.obj Y ≅ Z) (e : x ⊗ x ⟶ x ⊗ x)
    (θ : F.obj ((Y ⊗ x) ⊗ x) ≅ (Z ⊗ F.obj x) ⊗ F.obj x)
    (hθ : θ = (Functor.Monoidal.μIso F (Y ⊗ x) x).symm ≪≫
      whiskerRightIso ((Functor.Monoidal.μIso F Y x).symm ≪≫ whiskerRightIso φ (F.obj x))
        (F.obj x)) :
    θ.inv ≫ F.map (lastTwo e Y) ≫ θ.hom = lastTwo (μ F x x ≫ F.map e ≫ δ F x x) Z := by
  have h := lastTwo_comm (μ F x x ≫ F.map e ≫ δ F x x) φ.hom
  rw [← cancel_epi ((φ.hom ▷ F.obj x) ▷ F.obj x), h, hθ]
  simp only [lastTwo, Functor.map_comp]
  rw [Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv]
  simp
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.map_associator_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc]

/-- The identification commutes with tensoring by the object. -/
theorem powEnd_whiskerRight (n : ℕ) (f : End (lpow x n)) :
    powEnd F x k (n + 1) (f ▷ x : lpow x n ⊗ x ⟶ lpow x n ⊗ x) =
      powEnd F x k n f ▷ F.obj x := by
  rw [powEnd_apply, powEnd_apply]
  exact conj_map_whiskerRight F x (lpowIso F x n) f

/-- The identification carries a morphism on the last two factors to its image on the last two. -/
theorem powEnd_lastTwo (e : x ⊗ x ⟶ x ⊗ x) (n : ℕ) :
    powEnd F x k (n + 2) (lastTwo e (lpow x n)) =
      lastTwo (μ F x x ≫ F.map e ≫ δ F x x) (lpow (F.obj x) n) := by
  rw [powEnd_apply]
  exact conj_map_lastTwo F x (lpowIso F x n) e _ rfl

namespace Tower.IsPowerTower

variable {P : Param k} [BraidedCategory D] [BraidedCategory C]

/-- A power tower carried along a fully faithful linear braided functor is a power tower for the
image of the pairing. -/
theorem mapEquiv (F : D ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    {T : Tower P fun n => End (lpow x n)} {p : ExactPairing x x} {γ : k}
    (hT : T.IsPowerTower p γ) :
    (T.mapEquiv (powEnd F x k)).IsPowerTower
      (letI := p; Functor.Monoidal.mapExactPairing F x x) γ := by
  let _ := p
  refine ⟨fun n a => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := (powEnd F x k n).surjective a
    rw [Tower.mapEquiv_incl, hT.incl_eq]
    exact powEnd_whiskerRight F x k n a
  · change powEnd F x k (n + 2) (T.g n : End (lpow x (n + 2))) = _
    rw [hT.g_eq, map_smul]
    refine congrArg (γ⁻¹ • ·) ((powEnd_lastTwo F x k _ n).trans ?_)
    rw [← Category.assoc, Functor.LaxBraided.braided, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  · change powEnd F x k (n + 2) (T.e n) = _
    rw [hT.e_eq, map_smul]
    refine congrArg (γ ^ 2 • ·) ((powEnd_lastTwo F x k _ n).trans ?_)
    congr 1
    change μ F x x ≫ F.map (ε_ x x ≫ η_ x x) ≫ δ F x x =
      (μ F x x ≫ F.map (ε_ x x) ≫ η F) ≫ ε F ≫ F.map (η_ x x) ≫ δ F x x
    simp
  · change (ε F ≫ F.map (η_ x x) ≫ δ F x x) ≫ μ F x x ≫ F.map (ε_ x x) ≫ η F = _
    rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp_assoc,
      show η_ x x ≫ ε_ x x = _ from hT.loop, F.map_smul, F.map_id, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η]

end Tower.IsPowerTower

end TubaWenzl
