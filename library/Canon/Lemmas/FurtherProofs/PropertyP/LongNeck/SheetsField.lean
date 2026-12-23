/-
Embeddings of products with copies of a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LineHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMatrixAt
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SheetsMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SigmaField

/-!
# Products with copies of a three-manifold

The product of the line with copies of a three-manifold is the disjoint union of products.

## Main results

* `FurtherProofs.PropertyP.isPart_sheets`: embeddings of the product.
* `FurtherProofs.PropertyP.carriesField_sheets`: they carry a complex structure if they do so on
  every copy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y} [IsManifold J ∞ N] [FiniteDimensional ℝ E']
  [J.Boundaryless] [CompactSpace N] [T2Space N] [MulAction (Fin 2 → ℤˣ) N]

section Parts

variable (hE : Module.finrank ℝ E' = 3) (hf : IsLocalFrameOn J E' ∞ f univ)
  (ht : IsTwist f pairTwist) {A : ι → N → Matrix (Fin 4) (Fin 4) ℝ}
  (hA : ∀ a i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A a y i k)
  (hA' : ∀ a y, A a y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
  (hAg : ∀ a (g : Fin 2 → ℤˣ) y, A a (g • y) = A a y) {X R : Piece (Fin 2 → ℤˣ) pairTwist}
  {τ : R → ℝ} {k : OpenPartialHomeomorph (ℝ × Sheets ι N) R}
  (hR : IsProductPart (Fin 2 → ℤˣ) (sheetsFrame (fun _ => 1) f) R.frame univ τ
    (fun y => A (Sheets.index y) (Sheets.proj y)) k)

include hE hf ht hA hA' hAg hR

/-- The parts of a product with copies of a three-manifold. -/
theorem exists_isEmbedding_sheets : ∃ (P : ι → Piece (Fin 2 → ℤˣ) pairTwist) (τ' : ∀ a, P a → ℝ)
    (k' : ∀ a, OpenPartialHomeomorph (ℝ × N) (P a)) (j : ∀ a, P a → R),
    (∀ a, IsProductPart (Fin 2 → ℤˣ) f (P a).frame univ (τ' a) (A a) (k' a)) ∧
    (∀ a, Piece.IsEmbedding (j a)) ∧ Bijective (fun p : Σ a, P a => j p.1 p.2) ∧
    ∀ a x, k.symm (j a x) = (((k' a).symm x).1, Sheets.mk a ((k' a).symm x).2) := by
  choose P τ' k' hP using fun a => exists_isProductPart_line hE hf ht (hA a) (hA' a) (hAg a)
  have hk (p : ℝ × Sheets ι N) : k.symm (k p) = p := k.left_inv (hR.mem_source (mem_univ _))
  have hk' (a) (p : ℝ × N) : (k' a).symm (k' a p) = p :=
    (k' a).left_inv ((hP a).mem_source (mem_univ _))
  have hks' (a x) : ∃ p, k' a p = x :=
    ⟨_, (k' a).right_inv ((hP a).target_eq.superset (mem_univ _))⟩
  let j (a) (x : P a) : R := k (((k' a).symm x).1, Sheets.mk a ((k' a).symm x).2)
  have hjk (a) (p : ℝ × N) : j a (k' a p) = k (p.1, Sheets.mk a p.2) := by
    simp only [j, hk']
  have hj (a) (p : ℝ × N) : HasFrameMatrixAt (P a).frame R.frame (j a) 1 (k' a p) := by
    have h1 := hasFrameMatrixAt_time (J := J) (f := sheetsFrame (fun _ : ι => 1) f) (f' := f)
      (θ := id) (π := Sheets.mk a) (p := p)
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)
      ((isFrameEmbedding_sheetsMk (f := f) (G := Fin 2 → ℤˣ) (fun _ => 1) a).isLocalDiffeomorph _)
      fun i => by
        rw [← (isFrameEmbedding_sheetsMk (f := f) (J := J) (G := Fin 2 → ℤˣ) (fun _ => 1)
          a).mfderiv_eq, Units.val_one, Int.cast_one, one_smul]
    have hA2 : IsUnit (A a p.2).det := by
      rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hA' a p.2)).2]
      exact isUnit_one
    have h2 := ((hP a).hasFrameMatrixAt (mem_univ p.1)).of_comp hA2 (G := j a)
      ((HasFrameMatrixAt.comp (hR.hasFrameMatrixAt (mem_univ _)) h1).congr
        (.of_forall fun p => hjk a p))
    have h3 : (Matrix.diagonal (Fin.cons (deriv id p.1) fun _ => 1) : Matrix (Fin 4) (Fin 4) ℝ) =
        1 := by
      rw [deriv_id, ← Matrix.diagonal_one]
      exact congrArg _ (funext fun i => Fin.cases rfl (fun _ => rfl) i)
    rw [h3, one_mul] at h2
    rwa [← Matrix.nonsing_inv_mul _ hA2]
  refine ⟨P, τ', k', j, hP, fun a => ⟨fun x x' h => ?_, fun x => ?_, fun g x => ?_, fun i x => ?_⟩,
    ⟨?_, fun z => ?_⟩, fun a x => hk _⟩
  · obtain ⟨p, rfl⟩ := hks' a x
    obtain ⟨p', rfl⟩ := hks' a x'
    rw [hjk, hjk] at h
    have h1 := k.injOn (hR.mem_source (mem_univ _)) (hR.mem_source (mem_univ _)) h
    have h2 := congrArg Sheets.proj (Prod.ext_iff.1 h1).2
    exact congrArg _ (Prod.ext (Prod.ext_iff.1 h1).1 h2)
  · obtain ⟨p, rfl⟩ := hks' a x
    exact (hj a p).isLocalDiffeomorphAt.contMDiffAt
  · obtain ⟨p, rfl⟩ := hks' a x
    rw [← (hP a).smul g p.1 p.2 (mem_univ _), hjk, hjk, ← hR.smul g _ _ (mem_univ _)]
    rfl
  · obtain ⟨p, rfl⟩ := hks' a x
    exact ((hj a p).mfderiv_eq i).trans (by simp [Matrix.one_apply])
  · rintro ⟨a, x⟩ ⟨a', x'⟩ h
    obtain ⟨p, rfl⟩ := hks' a x
    obtain ⟨p', rfl⟩ := hks' a' x'
    have h1 := k.injOn (hR.mem_source (mem_univ _)) (hR.mem_source (mem_univ _))
      ((hjk a p).symm.trans (h.trans (hjk a' p')))
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    obtain rfl : a = a' := congrArg Sheets.index h3
    have h4 := congrArg Sheets.proj h3
    exact congrArg _ (congrArg _ (Prod.ext h2 h4))
  · have h1 : k (k.symm z) = z := k.right_inv (hR.target_eq.superset (mem_univ _))
    exact ⟨⟨Sheets.index (k.symm z).2, k' _ ((k.symm z).1, Sheets.proj (k.symm z).2)⟩,
      (hjk _ _).trans h1⟩

/-- **A product with copies of a three-manifold** is embedded if the product with every copy is and
the images are disjoint. -/
theorem isPart_sheets {Φ : ι → ℝ × N → X} (hd : ∀ a a' p p', Φ a p = Φ a' p' → a = a')
    (hΦ : ∀ a ⦃P : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : P → ℝ⦄ ⦃k : OpenPartialHomeomorph (ℝ × N) P⦄,
      IsProductPart (Fin 2 → ℤˣ) f P.frame univ τ (A a) k →
        Piece.IsPart fun x => Φ a (k.symm x)) :
    Piece.IsPart fun x =>
      Φ (Sheets.index (k.symm x).2) ((k.symm x).1, Sheets.proj (k.symm x).2) := by
  obtain ⟨P, τ', k', j, hP, hj, hjb, hjk⟩ := exists_isEmbedding_sheets hE hf ht hA hA' hAg hR
  have h1 (a) : Piece.IsPart fun x => Φ (Sheets.index (k.symm (j a x)).2)
      ((k.symm (j a x)).1, Sheets.proj (k.symm (j a x)).2) := by
    simp only [hjk]
    exact hΦ a (hP a)
  refine Piece.isPart_of_sigma hj hjb (fun x y hxy => ?_) h1
  obtain ⟨⟨a, x⟩, rfl⟩ := hjb.2 x
  obtain ⟨⟨a', y⟩, rfl⟩ := hjb.2 y
  have h2 := hd _ _ _ _ hxy
  simp only [hjk] at h2
  obtain rfl : a = a' := h2
  exact congrArg _ ((h1 a).injective hxy)

/-- **A product with copies of a three-manifold** carries a complex structure if the product with
every copy does. -/
theorem carriesField_sheets {Φ : ι → ℝ × N → X} {b : ι → N → ℍ[ℝ]} {u : X → ℍ[ℝ]}
    (hΦ : ∀ a ⦃P : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : P → ℝ⦄ ⦃k : OpenPartialHomeomorph (ℝ × N) P⦄,
      IsProductPart (Fin 2 → ℤˣ) f P.frame univ τ (A a) k →
        Piece.IsPart (fun x => Φ a (k.symm x)) ∧
        Piece.CarriesField (fun x => Φ a (k.symm x)) (fun x => b a (k.symm x).2) u) :
    Piece.CarriesField (fun x => Φ (Sheets.index (k.symm x).2) ((k.symm x).1,
      Sheets.proj (k.symm x).2)) (fun x => b (Sheets.index (k.symm x).2)
        (Sheets.proj (k.symm x).2)) u := by
  obtain ⟨P, τ', k', j, hP, hj, hjb, hjk⟩ := exists_isEmbedding_sheets hE hf ht hA hA' hAg hR
  refine Piece.carriesField_of_sigma hj hjb (fun a => ?_) fun a => ?_ <;> simp only [hjk]
  exacts [(hΦ a (hP a)).1, (hΦ a (hP a)).2]

end Parts

end FurtherProofs.PropertyP
