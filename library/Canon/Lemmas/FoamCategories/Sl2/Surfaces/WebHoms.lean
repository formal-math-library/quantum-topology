/-
The 1-morphisms and 2-morphisms of the 2-category of sl2 foams.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FreeWebs
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Universal

/-!
# Webs and foams in the 2-category of `sl_2` foams

Every 1-morphism of the 2-category of `sl_2` foams is a direct sum of shifted webs. The 2-morphisms
from `u{t}` to `v{t'}` are the combinations of foams of degree `t - t'`, and two combinations are
the same 2-morphism exactly if their surfaces in space evaluate alike however they are closed off.

## Main results

* `FoamCat.Sl2.Foam.exists_iso_biproduct_web`: the 1-morphisms.
* `FoamCat.Sl2.Foam.exists_eq_matrix`, `FoamCat.Sl2.Foam.matrix_eq_matrix_iff`: the 2-morphisms.
-/

open CategoryTheory PresentedBicategory GlFoam.Brick Limits
open FurtherTheory.FreeFoam

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ ℓ' : Labels m} {u v : List (Rung m)} {t t' : ℤ} {c d : Cell m}
  {hu : wordAct Rung.act u (some ℓ) = some ℓ'} {hv : wordAct Rung.act v (some ℓ) = some ℓ'}

/-- **Every 1-morphism is a direct sum of shifted webs.** -/
theorem Foam.exists_iso_biproduct_web (F : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ')) :
    ∃ (n : ℕ) (w : Fin n → List (Rung m)) (t : Fin n → ℤ)
      (h : ∀ i, wordAct Rung.act (w i) (some ℓ) = some ℓ'),
      Nonempty (F ≅ ⨁ fun i => Foam.web (w i) (t i) (h i)) := by
  let e : Fin (Fintype.card F.ι) ≃ F.ι := (Fintype.equivFin F.ι).symm
  exact ⟨_, fun i => (F.X (e i)).1.1, fun i => (F.X (e i)).2, fun i => (F.X (e i)).1.2,
    ⟨Mat_.isoBiproductEmbedding F ≪≫ (biproduct.reindex e _).symm⟩⟩

/-- The matrix of a combination of foams of the right degree between two shifted webs. -/
theorem Foam.matrix_eq_homOf (hc : c ∈ cellsDeg (some ℓ) u v (t - t')) :
    Foam.matrix c (Foam.web u t hu) (Foam.web v t' hv) = homOf hc := by
  let f : (PresentedBicategory.mk (some ℓ) : FoamDiagrams m) ⟶ .mk (some ℓ') := homMk u hu
  let g : (PresentedBicategory.mk (some ℓ) : FoamDiagrams m) ⟶ .mk (some ℓ') := homMk v hv
  have h : FoamDiagrams.foam f g c = cellOf hc.1 := dif_pos hc.1
  have h' : FoamDiagrams.foam f g c ∈ Bicategory.Grading.deg f g (t - t') :=
    h ▸ cellOf_mem hc.1 hc.2
  exact funext fun _ => funext fun _ => (dif_pos h').trans (Subtype.ext h)

/-- **Every 2-morphism between shifted webs is a combination of foams**, of the degree of the
shifts. -/
theorem Foam.exists_eq_matrix (η : Foam.web u t hu ⟶ Foam.web v t' hv) :
    ∃ c ∈ cellsDeg (some ℓ) u v (t - t'), η = Foam.matrix c _ _ := by
  obtain ⟨c, hc, rfl⟩ := exists_homOf η
  exact ⟨c, hc, (matrix_eq_homOf hc).symm⟩

/-- **Two combinations of foams are the same 2-morphism** exactly if their surfaces in space
evaluate alike however they are closed off. -/
theorem Foam.matrix_eq_matrix_iff (hc : c ∈ cellsDeg (some ℓ) u v (t - t'))
    (hd : d ∈ cellsDeg (some ℓ) u v (t - t')) :
    Foam.matrix c (Foam.web u t hu) (Foam.web v t' hv) = Foam.matrix d _ _ ↔
      ∀ (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ) ψ, p.reduceOption = u → q.reduceOption = v →
        (c - d, ψ) ∈ surfaceValues ℓ p q H₀ H → ψ = 0 := by
  have h := sub_mem hc hd
  rw [matrix_eq_homOf hc, matrix_eq_homOf hd, homOf_eq_iff]
  constructor
  · rintro h p q H₀ H ψ rfl rfl hψ
    exact surfaceValues_eq_zero hψ h
  · exact fun h' => mem_ideal_of_mem
      (Or.inr (Or.inl ((localRelation_iff_surfaceValues h.1 ⟨_, h.2⟩).2 h'))) h.1

end FoamCat.Sl2
