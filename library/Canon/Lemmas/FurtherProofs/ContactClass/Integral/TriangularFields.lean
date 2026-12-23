/-
Lemmas only: triangular maps between two splittings of a fibre.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockOrientation

/-!
# Triangular fields between two splittings

A fibre split in two ways has triangular maps from the one splitting to the other.  A block diagonal
field whose second block does not depend on the time brings an operator with block diagonal
coefficients to one with block diagonal potential, and carries lifted borders to lifted borders.
Coordinates along an embedding that misses one index, with the missing one, are such a splitting.

## Main definitions

* `FurtherProofs.ContactClass.triMap`: a triangular map.

## Main results

* `FurtherProofs.ContactClass.exists_splitting`: the splitting of an embedding.
* `FurtherProofs.ContactClass.gaugedPotential_triMap`: the potential in a block diagonal field.
* `FurtherProofs.ContactClass.changeBorder_triMap`: a border in such a field.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs
open FarFloer.ContactIndependence (extendCoord restrictCoord extendBorder)

noncomputable section

namespace FurtherProofs.ContactClass

/-- The coordinates along an embedding whose range misses one index, with the missing one. -/
theorem exists_splitting {d : ℕ} (κ : Fin d ↪ Fin (d + 1)) :
    ∃ f : FibreSplitting d 1 (d + 1), (∀ v, f.inl v = extendCoord κ v) ∧
      ∀ z, f.fst z = restrictCoord κ z := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ range κ := by
    by_contra! h
    have h1 := Fintype.card_le_of_surjective κ h
    simp at h1
  have hκ : ∀ i, κ i ≠ j := fun i hi => hj ⟨i, hi⟩
  have hcover : ∀ k, k = j ∨ ∃ i, κ i = k := fun k => by
    by_contra! h
    let g : Option (Option (Fin d)) → Fin (d + 1)
      | none => j
      | some none => k
      | some (some i) => κ i
    have hg : Function.Injective g := by
      rintro (_ | _ | a) (_ | _ | b) hab
      · rfl
      · exact absurd hab.symm h.1
      · exact absurd hab.symm (hκ b)
      · exact absurd hab h.1
      · rfl
      · exact absurd hab.symm (h.2 b)
      · exact absurd hab (hκ a)
      · exact absurd hab (h.2 a)
      · exact congrArg (fun c => some (some c)) (κ.injective hab)
    have h1 := Fintype.card_le_of_injective g hg
    simp at h1
  let E : ((Fin d → ℂ) × (Fin 1 → ℂ)) ≃ₗ[ℂ] (Fin (d + 1) → ℂ) :=
    { toFun := fun z => Function.extend κ z.1 fun _ => z.2 0
      invFun := fun z => (z ∘ κ, fun _ => z j)
      map_add' := fun z z' => funext fun k => by
        rcases hcover k with rfl | ⟨i, rfl⟩
        · simp [Function.extend_apply' _ _ _ hj]
        · simp [κ.injective.extend_apply]
      map_smul' := fun c z => funext fun k => by
        rcases hcover k with rfl | ⟨i, rfl⟩
        · simp [Function.extend_apply' _ _ _ hj]
        · simp [κ.injective.extend_apply]
      left_inv := fun z => Prod.ext
        (funext fun i => κ.injective.extend_apply z.1 (fun _ => z.2 0) i)
        (funext fun i => by
          rw [Subsingleton.elim i 0]
          exact Function.extend_apply' z.1 (fun _ => z.2 0) j hj)
      right_inv := fun z => funext fun k => by
        rcases hcover k with rfl | ⟨i, rfl⟩
        · exact Function.extend_apply' _ _ _ hj
        · exact κ.injective.extend_apply _ _ _ }
  refine ⟨⟨E.toContinuousLinearEquiv, fun v w => ?_⟩, fun v => ?_, fun z => rfl⟩
  · show (∀ k, (Function.extend κ v (fun _ => w 0) k).im = 0) ↔
      (∀ k, (v k).im = 0) ∧ ∀ k, (w k).im = 0
    refine ⟨fun h => ⟨fun i => ?_, fun i => ?_⟩, fun h k => ?_⟩
    · rw [← κ.injective.extend_apply v (fun _ => w 0) i]
      exact h _
    · rw [Subsingleton.elim i 0, ← Function.extend_apply' v (fun _ => w 0) j hj]
      exact h _
    · rcases hcover k with rfl | ⟨i, rfl⟩
      · rw [Function.extend_apply' _ _ _ hj]
        exact h.2 0
      · rw [κ.injective.extend_apply]
        exact h.1 i
  · rfl

section TriMap

variable {d n m : ℕ} (f e : FibreSplitting d n m)

/-- The map between two splittings with the blocks `A` and `c` and the corner `u`. -/
def triMap (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ))
    (c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  f.inl.comp (A.comp e.fst + u.comp e.snd) + f.inr.comp (c.comp e.snd)

variable (A A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u u' : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ))
  (c c' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))

@[simp] theorem triMap_inl (v : Fin d → ℂ) : triMap f e A u c (e.inl v) = f.inl (A v) := by
  simp [triMap]

@[simp] theorem triMap_inr (w : Fin n → ℂ) :
    triMap f e A u c (e.inr w) = f.inl (u w) + f.inr (c w) := by
  simp [triMap]

/-- Triangular maps multiply triangularly. -/
theorem triMap_mul (g : FibreSplitting d n m) :
    triMap g f A' u' c' * triMap f e A u c =
      triMap g e (A' * A) (A'.comp u + u'.comp c) (c' * c) := by
  ext z : 1
  simp [triMap, add_assoc]

/-- Block diagonal maps are triangular. -/
theorem blockMap_eq_triMap : blockMap e A c = triMap e e A 0 c := by
  simp [triMap, blockMap]

/-- Triangular maps with invertible blocks are invertible. -/
theorem isUnit_triMap (hA : IsUnit A) (hc : IsUnit c) : IsUnit (triMap f e A u c) := by
  have h1 : triMap f e A u c * triMap e f (Ring.inverse A)
      (-(Ring.inverse A).comp (u.comp (Ring.inverse c))) (Ring.inverse c) = 1 := by
    rw [triMap_mul, Ring.mul_inverse_cancel _ hA, Ring.mul_inverse_cancel _ hc,
      ← blockMap_one f, blockMap_eq_triMap]
    congr 1
    ext w : 1
    show A (-(Ring.inverse A (u (Ring.inverse c w)))) + u (Ring.inverse c w) = 0
    rw [map_neg, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hA]
    exact neg_add_cancel _
  have h2 : triMap e f (Ring.inverse A) (-(Ring.inverse A).comp (u.comp (Ring.inverse c)))
      (Ring.inverse c) * triMap f e A u c = 1 := by
    rw [triMap_mul, Ring.inverse_mul_cancel _ hA, Ring.inverse_mul_cancel _ hc,
      ← blockMap_one e, blockMap_eq_triMap]
    congr 1
    ext w : 1
    show Ring.inverse A (u w) + -(Ring.inverse A (u (Ring.inverse c (c w)))) = 0
    rw [← mul_apply_eq_comp (Ring.inverse c), Ring.inverse_mul_cancel _ hc]
    exact add_neg_cancel _
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

/-- The inverse of a block diagonal map between two splittings. -/
theorem inverse_triMap (hA : IsUnit A) (hc : IsUnit c) :
    Ring.inverse (triMap f e A 0 c) = triMap e f (Ring.inverse A) 0 (Ring.inverse c) := by
  have h : triMap f e A 0 c * triMap e f (Ring.inverse A) 0 (Ring.inverse c) = 1 := by
    rw [triMap_mul, Ring.mul_inverse_cancel _ hA, Ring.mul_inverse_cancel _ hc,
      ← blockMap_one f, blockMap_eq_triMap]
    simp
  rw [← mul_one (Ring.inverse _), ← h,
    Ring.inverse_mul_cancel_left _ _ (isUnit_triMap f e A 0 c hA hc)]

/-- Triangular maps depend smoothly on their parts. -/
theorem contDiff_triMap : ContDiff ℝ ∞ fun a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
    ((Fin n → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) =>
      triMap f e a.1 a.2.1 a.2.2 :=
  (contDiff_const.clm_comp ((contDiff_fst.clm_comp contDiff_const).add
    ((contDiff_fst.comp contDiff_snd).clm_comp contDiff_const))).add
      (contDiff_const.clm_comp ((contDiff_snd.comp contDiff_snd).clm_comp contDiff_const))

/-- Fields of triangular maps with smooth parts are smooth. -/
theorem contDiffOn_triMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {A : E → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {u : E → (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)}
    {c : E → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (hA : ContDiffOn ℝ ∞ A S) (hu : ContDiffOn ℝ ∞ u S)
    (hc : ContDiffOn ℝ ∞ c S) : ContDiffOn ℝ ∞ (fun p => triMap f e (A p) (u p) (c p)) S :=
  (contDiffOn_const.clm_comp ((hA.clm_comp contDiffOn_const).add
    (hu.clm_comp contDiffOn_const))).add
      (contDiffOn_const.clm_comp (hc.clm_comp contDiffOn_const))

/-- The potential in a block diagonal field between two splittings whose second block does not
depend on the time. -/
theorem gaugedPotential_triMap {G B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B' : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} {Z : ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    {β : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} {p : ℝ × ℝ} (hp : p ∈ strip) (hG : ContDiffOn ℝ ∞ G strip)
    (hu : IsUnit (G p)) (hZ : ContDiffOn ℝ ∞ Z (Icc 0 1)) (hZu : IsUnit (Z p.1))
    (hB : B' p = blockMap f (B p) β) :
    gaugedPotential (fun q => triMap f e (G q) 0 (Z q.1)) B' p =
      blockMap e (gaugedPotential G B p)
        (Ring.inverse (Z p.1) * (derivWithin Z (Icc 0 1) p.1 + β * Z p.1)) := by
  have hd : ∀ v : ℝ × ℝ, fderivWithin ℝ (fun q : ℝ × ℝ => triMap f e (G q) 0 (Z q.1)) strip p v =
      triMap f e (fderivWithin ℝ G strip p v) 0 (v.1 • derivWithin Z (Icc 0 1) p.1) := fun v => by
    have h1 := ((hG p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 := (((hZ p.1 hp.1).differentiableWithinAt (by simp)).hasDerivWithinAt.hasFDerivWithinAt
      ).comp p (hasFDerivWithinAt_fst (s := strip)) fun q hq => hq.1
    have h3 := (((hasFDerivWithinAt_const f.inl p strip).clm_comp
      (h1.clm_comp (hasFDerivWithinAt_const e.fst p strip))).add
        ((hasFDerivWithinAt_const f.inr p strip).clm_comp
          (h2.clm_comp (hasFDerivWithinAt_const e.snd p strip)))).fderivWithin
            (uniqueDiffOn_strip p hp)
    have e1 : (fun q : ℝ × ℝ => triMap f e (G q) 0 (Z q.1)) = fun q =>
        f.inl.comp ((G q).comp e.fst) + f.inr.comp ((Z q.1).comp e.snd) := funext fun q => by
      simp [triMap]
    rw [e1, show fderivWithin ℝ (fun q => f.inl.comp ((G q).comp e.fst) +
      f.inr.comp ((Z q.1).comp e.snd)) strip p = _ from h3]
    ext w : 1
    simp [triMap]
  simp only [gaugedPotential, gaugedLead, hd, hB, inverse_triMap f e _ _ hu hZu,
    ← blockMap_mulI e, blockMap_eq_triMap, triMap_mul]
  ext z : 1
  simp [triMap]

/-- A border read in a block diagonal field between two splittings. -/
theorem changeBorder_triMap (G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Z Y : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (b : StripBorder d) :
    changeBorder (fun q => triMap f e (G q) 0 (Z q)) (fun q => triMap e f (H q) 0 (Y q))
      (liftBorder f b) = liftBorder e (changeBorder G H b) := by
  obtain ⟨k, l, ψ, Q, M⟩ := b
  have h1 : ∀ ξ : ℝ × ℝ → Fin d → ℂ, fieldMul (fun q => triMap e f (H q) 0 (Y q))
      (inclSection f ξ) = inclSection e (fieldMul H ξ) := fun ξ => funext fun q =>
    (triMap_inl e f (H q) 0 (Y q) (ξ q))
  have h2 : ∀ ξ : ℝ × ℝ → Fin m → ℂ,
      projSection f (fieldMul (fun q => triMap f e (G q) 0 (Z q)) ξ) =
        fieldMul G (projSection e ξ) := fun ξ => funext fun q => by
    show f.fst (triMap f e (G q) 0 (Z q) (ξ q)) = G q (e.fst (ξ q))
    simp [triMap]
  show (⟨k, l, fun j => fieldMul (fun q => triMap e f (H q) 0 (Y q)) (inclSection f (ψ j)),
      fun ξ => Q (projSection f (fieldMul (fun q => triMap f e (G q) 0 (Z q)) ξ)), M⟩ :
        StripBorder m) =
    ⟨k, l, fun j => inclSection e (fieldMul H (ψ j)), fun ξ => Q (fieldMul G (projSection e ξ)), M⟩
  simp only [h1, h2]

end TriMap

/-- The border extended along an embedding is the one lifted along its coordinates. -/
theorem extendBorder_eq_liftBorder {d : ℕ} {κ : Fin d ↪ Fin (d + 1)}
    {f : FibreSplitting d 1 (d + 1)} (h1 : ∀ v, f.inl v = extendCoord κ v)
    (h2 : ∀ z, f.fst z = restrictCoord κ z) (b : StripBorder d) :
    extendBorder κ b = liftBorder f b := by
  obtain ⟨k, l, ψ, Q, M⟩ := b
  have e1 : ∀ ξ : ℝ × ℝ → Fin d → ℂ, extendCoord κ ∘ ξ = inclSection f ξ := fun ξ =>
    funext fun q => (h1 (ξ q)).symm
  have e2 : ∀ ξ : ℝ × ℝ → Fin (d + 1) → ℂ, restrictCoord κ ∘ ξ = projSection f ξ := fun ξ =>
    funext fun q => (h2 (ξ q)).symm
  show (⟨k, l, fun j => extendCoord κ ∘ ψ j, fun ξ => Q (restrictCoord κ ∘ ξ), M⟩ :
    StripBorder (d + 1)) = ⟨k, l, fun j => inclSection f (ψ j), fun ξ => Q (projSection f ξ), M⟩
  simp only [e1, e2]

end FurtherProofs.ContactClass
end
