/-
The algebra of the values of diagrams whose output link is a cable.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Value
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The values of diagrams with a cable as output

The class in the cabled homology of the value of a diagram is a linear function of the value, so
it is linear in every label, it is unchanged by diffeomorphisms of diagrams that fix the unit
sphere, and inserting diagrams composes.

## Main results

* `Lasagna.cableClass A T k`: the linear map to the cabled homology.
* `Lasagna.cabledValue_update`: linearity in each label.
* `Lasagna.cabledValue_natural`: invariance under diffeomorphisms of diagrams.
* `Lasagna.cabledValue_comp`: insertions.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (A : Theory.{v} R N)
  (T : Knot.Tube L)

/-- The linear map that takes the classes of all bidegrees of a cable to the cabled homology. -/
def cableClass (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    (⨁ p : ℤ × ℤ, A.space (cable T k) p) →ₗ[R] ⨁ α : Fin m → ℤ, CabledHomology A T α :=
  DirectSum.toModule R (ℤ × ℤ) _ fun p =>
    (DirectSum.lof R (Fin m → ℤ) (fun α => CabledHomology A T α)
        (fun i => (k.1 i : ℤ) - k.2 i)).comp
      ((Submodule.mkQ _).comp
        (DirectSum.lof R _ (fun q : Multiplicity (fun i => (k.1 i : ℤ) - k.2 i) × (ℤ × ℤ) =>
          A.space (cable T q.1.1) q.2) (⟨k, fun _ => rfl⟩, p)))

/-- The value of `cableClass` on a class of one bidegree. -/
theorem cableClass_of (k : (Fin m → ℕ) × (Fin m → ℕ)) (p : ℤ × ℤ) (x : A.space (cable T k) p) :
    cableClass A T k (DirectSum.of (fun q => A.space (cable T k) q) p x) =
      DirectSum.lof R (Fin m → ℤ) (fun α => CabledHomology A T α) (fun i => (k.1 i : ℤ) - k.2 i)
        (CabledHomology.mk k (fun _ => rfl) p x) := by
  rw [cableClass, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

variable {A T} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The value of a diagram, through `cableClass`. -/
theorem cabledValue_eq {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
    (D : Diagram Ls (cable T k)) (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    cabledValue A D d v = cableClass A T k
      (DirectSum.of (fun q => A.space (cable T k) q) (D.surface.degree N d) (A.evaluate D d v)) :=
  (cableClass_of A T k _ _).symm

/-- The class of the value is linear in each label. -/
theorem cabledValue_update {ι : Type} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {Ls : ι → SphereLink}
    (D : Diagram Ls (cable T k)) (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) (j : ι) (a b : R)
    (x y : A.space (Ls j) (d j)) :
    cabledValue A D d (Function.update v j (a • x + b • y)) =
      a • cabledValue A D d (Function.update v j x) +
        b • cabledValue A D d (Function.update v j y) := by
  simp only [cabledValue_eq, (A.evaluate D d).map_update_add, (A.evaluate D d).map_update_smul]
  simp only [← DirectSum.lof_eq_of R, map_add, map_smul]

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] {Ls : ι → SphereLink} {Ls' : ι' → SphereLink}

/-- **Diffeomorphisms of diagrams that fix the unit sphere keep the class of the value**, the
labels moved along, up to the sign of the renumbering. -/
theorem cabledValue_natural (D : Diagram Ls (cable T k)) (D' : Diagram Ls' (cable T k))
    (f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) (e : ι ≃ ι')
    (g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hG : IsCarriedTo f e g D.ball Ls D.surface D'.ball Ls' D'.surface)
    (hf : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (hB : f '' closedBall 0 1 = closedBall 0 1)
    (hS : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f p = p) (d : ι → ℤ × ℤ)
    (d' : ι' → ℤ × ℤ) (v : ∀ i, A.space (Ls i) (d i)) (v' : ∀ i, A.space (Ls' i) (d' i))
    (hv : ∀ i, DirectSum.of (fun p => A.space (Ls' (e i)) p) (d' (e i)) (v' (e i)) =
      DirectSum.of (fun p => A.space (Ls' (e i)) p) (d i)
        (A.transport (g i) (hG.2.2.2.2.2.1 i) (Ls i) (Ls' (e i)) (hG.2.2.2.2.2.2 i) (d i) (v i))) :
    cabledValue A D' d' v' = (koszulSign e d : ℤ) • cabledValue A D d v := by
  have hT : (cable T k).IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (cable T k) := by
    simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  rw [cabledValue_eq, cabledValue_eq, A.evaluate_natural' D D' f e g
    (Diffeomorph.refl _ _ ∞) hG hf hB hS (Manifold.Orientation.preserves_diffeomorph_refl _) hT d
    d' v v' hv, A.transport_refl', map_zsmul]

/-- **Inserting a diagram composes**: the value is that of the outer diagram with the value of the
inner one as label. -/
theorem cabledValue_comp {K : SphereLink} {Ls₁ : ι → SphereLink} {Ls₂ : ι' → SphereLink}
    (D₁ : Diagram Ls₁ K) (D₂ : Diagram (fun i : Option ι' => i.elim K Ls₂) (cable T k))
    (D : Diagram (Sum.elim Ls₁ Ls₂) (cable T k))
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface) (d₁ : ι → ℤ × ℤ) (d₂ : ι' → ℤ × ℤ)
    (v₁ : ∀ i, A.space (Ls₁ i) (d₁ i)) (v₂ : ∀ i, A.space (Ls₂ i) (d₂ i)) :
    letI := sumOrder ι ι'
    letI := optionOrder ι'
    cabledValue A D (Sum.elim d₁ d₂) (fun i => match i with
        | .inl j => v₁ j
        | .inr j => v₂ j) =
      cabledValue A D₂ (fun i : Option ι' => i.elim (D₁.surface.degree N d₁) d₂) fun i => match i with
        | none => A.evaluate D₁ d₁ v₁
        | some j => v₂ j := by
  let _ := sumOrder ι ι'
  let _ := optionOrder ι'
  rw [cabledValue_eq, cabledValue_eq]
  exact congrArg (cableClass A T k) (A.evaluate_comp' D₁ D₂ D h d₁ d₂ v₁ v₂)

end Lasagna

end
