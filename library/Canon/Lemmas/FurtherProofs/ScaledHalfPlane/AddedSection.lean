/-
Weighted spaces of sections that differ by one section.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderIndex
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderedMap
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Inclusion
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Nested

/-!
# One more section

For some weights an operator has one more dimension of solutions than for larger ones.  If a section
of the first kind, and not of the second, has an image of the second kind, then it makes up for the
difference.

## Main results

* `ScaledHalfPlane.bijective_iff_of_nested`: nested operators of one index are bijective together.
* `ScaledHalfPlane.exists_inclusion_add`: the inclusion of the spaces.
* `ScaledHalfPlane.BorderedOperator.isInvertible_iff_addSection`: bordered operators on both.
-/

open MeasureTheory Set Function Module
open KnotContact (upperHalf)
open FloerAnalysis (GLUA.IsBoundedField)

noncomputable section

namespace ScaledHalfPlane

/-- Nested operators of one index are bijective together. -/
theorem bijective_iff_of_nested {W W' L L' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup L'] [NormedSpace ℝ L'] {A : W →L[ℝ] L} {A' : W' →L[ℝ] L'}
    (hA : A.IsFredholm) (hA' : A'.IsFredholm) (hind : A.toLinearMap.index = A'.toLinearMap.index)
    {i : W →L[ℝ] W'} {j : L →L[ℝ] L'} (hi : Injective i) (hd : DenseRange j)
    (h : ∀ x, A' (i x) = j (A x)) : Bijective A ↔ Bijective A' := by
  have hn (x' y) (hx : A' x' = j y) := exists_eq_of_nested hA hA' hind hi hd h hx
  constructor
  · intro hb
    have h1 : Injective A' := (injective_iff_map_eq_zero A').2 fun x' hx' => by
      obtain ⟨x, rfl, hx⟩ := hn x' 0 (by rw [hx', map_zero])
      rw [(injective_iff_map_eq_zero A).1 hb.1 x hx, map_zero]
    have := hA'.finite_coker
    have h2 := LinearMap.index_of_injective (f := A'.toLinearMap) h1
    have h3 : A.toLinearMap.index = 0 :=
      LinearEquiv.index_eq_zero (e := .ofBijective A.toLinearMap hb)
    exact ⟨h1, LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
      ((finrank_zero_iff (R := ℝ)).1 (by lia)))⟩
  · refine fun hb => ⟨(injective_iff_map_eq_zero A).2 fun x hx => hi (hb.1 ?_), fun y => ?_⟩
    · rw [h, hx, map_zero, map_zero, map_zero]
    · obtain ⟨x', hx'⟩ := hb.2 (j y)
      obtain ⟨x, -, hx⟩ := hn x' y hx'
      exact ⟨x, hx⟩

variable {d : ℕ} {X : Finset ℂ} {C C' c : ℝ} {w w' : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}
  {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- **One more section.**  The sections for a large weight, and the multiples of a section for a
smaller one, are sections for that. -/
theorem exists_inclusion_add (hX : IsMarking X) (hw : IsWeight X C w) (hw' : IsWeight X C' w')
    (h : ∀ z ∈ upperHalf \ X, w' z ≤ c * w z) (hB : GLUA.IsBoundedField (area X w) (symbol X B))
    (hB' : GLUA.IsBoundedField (area X w') (symbol X B)) {ξ : sections X w' F}
    {g : Lp (Fin d → ℂ) 4 (area X w)} (hg : operator X w' F B ξ =ᵐ[volume.restrict upperHalf] g)
    (hξ : ∀ ζ : sections X w F, ¬ζ.1 =ᵐ[volume.restrict upperHalf] ξ.1) :
    ∃ (i : sections X w F × ℝ →L[ℝ] sections X w' F)
      (j : Lp (Fin d → ℂ) 4 (area X w) →L[ℝ] Lp (Fin d → ℂ) 4 (area X w')),
      Injective i ∧ DenseRange j ∧
      (∀ ζ s, (i (ζ, s)).1 =ᵐ[volume.restrict upperHalf] fun z => ζ.1 z + s • ξ.1 z) ∧
      (∀ f, j f =ᵐ[volume.restrict upperHalf] f) ∧
      ∀ ζ s, operator X w' F B (i (ζ, s)) = j (operator X w F B ζ + s • g) := by
  have hae := ae_restrict_mem_diff X
  have hs {z : ℂ} (hz : z ∈ upperHalf \ (X : Set ℂ)) : scale X z / scale X z = 1 :=
    div_self (scale_pos hX.1 hz.2).ne'
  obtain ⟨i, j, hi, hj, hi', hj', hij⟩ := exists_inclusion hX hX hw hw' (c := max c 1)
    (le_max_right _ _) (fun z hz => by
      have hz : z ∈ upperHalf \ (X : Set ℂ) := by simpa using hz
      have h1 := scale_pos hX.1 hz.2
      exact ⟨(h z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.pos z hz).le),
        le_mul_of_one_le_left h1.le (le_max_right _ _),
        le_mul_of_one_le_left h1.le (le_max_right _ _)⟩) F
  have hi₁ (ζ : sections X w F) : (i ζ).1 =ᵐ[volume.restrict upperHalf] ζ.1 := by
    filter_upwards [hi' ζ, hae] with z h1 hz
    rw [h1, hs hz, one_smul]
  have hj₁ (f) : j f =ᵐ[volume.restrict upperHalf] f := by
    filter_upwards [hj' f, hae] with z h1 hz
    rw [h1, hs hz, one_smul]
  have hsum (ζ : sections X w F) (s : ℝ) : (i ζ + s • ξ).1 =ᵐ[volume.restrict upperHalf]
      fun z => ζ.1 z + s • ξ.1 z := by
    filter_upwards [(ae_area_iff hX hw').1 (Lp.coeFn_add (i ζ).1 (s • ξ.1)),
      (ae_area_iff hX hw').1 (Lp.coeFn_smul s ξ.1), hi₁ ζ] with z h1 h2 h3
    rw [Submodule.coe_add, Submodule.coe_smul, h1, Pi.add_apply, h2, h3, Pi.smul_apply]
  have hg' : operator X w' F B ξ = j g :=
    Lp.ext ((ae_area_iff hX hw').2 (hg.trans (hj₁ g).symm))
  refine ⟨i.coprod (.toSpanSingleton ℝ ξ), j, (injective_iff_map_eq_zero _).2 ?_, hj, hsum, hj₁,
    fun ζ s => ?_⟩
  · rintro ⟨ζ, s⟩ h0
    have h0 : i ζ + s • ξ = 0 := h0
    obtain rfl | hs0 := eq_or_ne s 0
    · rw [zero_smul, add_zero] at h0
      rw [(injective_iff_map_eq_zero i).1 hi ζ h0]
      rfl
    · refine (hξ (-s⁻¹ • ζ) ?_).elim
      have h1 := hsum ζ s
      rw [h0] at h1
      filter_upwards [h1, (ae_area_iff hX hw').1 (Lp.coeFn_zero
        ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w')),
        (ae_area_iff hX hw).1 (Lp.coeFn_smul (-s⁻¹) ζ.1)] with z h2 h3 h4
      rw [Submodule.coe_smul, h4, Pi.smul_apply, eq_neg_of_add_eq_zero_left (h2.symm.trans h3),
        neg_smul_neg, inv_smul_smul₀ hs0]
  · change operator X w' F B (i ζ + s • ξ) = _
    rw [map_add, map_smul, hij B hB hB', hg', map_add, map_smul]

namespace BorderedOperator

variable {U Q : Type*} [Fintype U] [Fintype Q]

/-- **One more section and one more unknown.**  A bordered operator is invertible for a small weight
if and only if it is so for a larger one, with the image of the missing section as the vector of one
more unknown. -/
theorem isInvertible_iff_addSection (P : BorderedOperator d U Q) (hX : IsMarking P.marks)
    (hw : IsWeight P.marks C w) (hw' : IsWeight P.marks C' P.weight)
    (hle : ∀ z ∈ upperHalf \ P.marks, P.weight z ≤ c * w z)
    (hB : GLUA.IsBoundedField (area P.marks w) (symbol P.marks P.term))
    (hB' : GLUA.IsBoundedField (area P.marks P.weight) (symbol P.marks P.term))
    (hf : ∀ i, ∀ z ∈ (P.form i).support, z ∈ upperHalf \ P.marks)
    {η ψ : ℂ → Fin d → ℂ} (hη : ContinuousOn η (upperHalf \ P.marks))
    {ξ : sections P.marks P.weight P.boundary} (hξ : ξ.1 =ᵐ[area P.marks P.weight] jet P.marks η)
    (hψ : ∀ z ∈ upperHalf \ P.marks, symbol P.marks P.term z (jet P.marks η z) =
      scale P.marks z • ψ z)
    (hv : ∀ j, MemLp (fun z => scale P.marks z • Sum.elim P.vector (fun _ : Unit => ψ) j z) 4
      (area P.marks w)) (h0 : ∀ i, ((P.form i).sum fun z ℓ => ℓ (η z)) = 0)
    (hne : ∀ ζ : sections P.marks w P.boundary, ¬ζ.1 =ᵐ[volume.restrict upperHalf] ξ.1)
    (hA : (operator P.marks w P.boundary P.term).IsFredholm)
    (hA' : (operator P.marks P.weight P.boundary P.term).IsFredholm)
    (hind : (operator P.marks P.weight P.boundary P.term).toLinearMap.index =
      (operator P.marks w P.boundary P.term).toLinearMap.index + 1) :
    (∃ M, (⟨P.marks, w, P.boundary, P.term, Sum.elim P.vector fun _ => ψ, P.form⟩ :
      BorderedOperator d (U ⊕ Unit) Q).IsInvertible M) ↔ ∃ M, P.IsInvertible M := by
  have hg := (hv (.inr ())).coeFn_toLp
  obtain ⟨i, j, hi, hj, hi', hj', hij⟩ := exists_inclusion_add hX hw hw' hle hB hB' (ξ := ξ)
    (g := (hv (.inr ())).toLp) (by
      filter_upwards [(ae_area_iff hX hw').1 (coeFn_operator hB' ξ), (ae_area_iff hX hw').1 hξ,
        (ae_area_iff hX hw).1 hg, ae_restrict_mem_diff P.marks] with z h1 h2 h3 hz
      rw [h1, h2, h3, hψ z hz]
      rfl) hne
  have hv' (k : U) : MemLp (fun z => scale P.marks z • P.vector k z) 4
      (area P.marks P.weight) := by
    refine (memLp_congr_ae ((ae_area_iff hX hw').2 ?_)).1 (Lp.memLp (j (hv (.inl k)).toLp))
    exact (hj' _).trans ((ae_area_iff hX hw).1 (hv (.inl k)).coeFn_toLp)
  obtain ⟨Ψ, E, hΨ, hE, h⟩ := P.exists_border hX hw' hv' hf
  obtain ⟨Ψ₁, E₁, hΨ₁, hE₁, h₁⟩ := exists_border (⟨P.marks, w, P.boundary, P.term,
    Sum.elim P.vector fun _ => ψ, P.form⟩ : BorderedOperator d (U ⊕ Unit) Q) hX hw hv hf
  rw [h, h₁]
  obtain ⟨h2, h3⟩ := isFredholm_border hA Ψ₁ E₁
  obtain ⟨h4, h5⟩ := isFredholm_border hA' Ψ E
  refine bijective_iff_of_nested h2 h4 ?_ (i := (i.comp (.prodMap (.id ℝ _) (.proj (.inr ())))).prod
    (.comp (.pi fun k => .proj (.inl k)) (.snd ℝ _ _))) (j := j.prodMap (.id ℝ _)) ?_ ?_ ?_
  · rw [h3, h5, hind]
    simp
    ring
  · rintro ⟨ζ, y⟩ ⟨ζ', y'⟩ hab
    have h6 : (ζ, y (.inr ())) = (ζ', y' (.inr ())) := hi (congrArg Prod.fst hab)
    refine Prod.ext (congrArg Prod.fst h6 :) (funext fun k => ?_)
    cases k
    exacts [congrFun (congrArg Prod.snd hab) _, congrArg Prod.snd h6]
  · exact hj.prodMap surjective_id.denseRange
  · rintro ⟨ζ, y⟩
    refine Prod.ext ?_ (funext fun q => ?_)
    · change operator P.marks P.weight P.boundary P.term (i (ζ, y (.inr ()))) +
        Ψ (fun k => y (.inl k)) = j (operator P.marks w P.boundary P.term ζ + Ψ₁ y)
      rw [hij, map_add, map_add, add_assoc]
      refine congrArg _ (Lp.ext ((ae_area_iff hX hw').2 ?_))
      filter_upwards [(ae_area_iff hX hw').1 (Lp.coeFn_add (j (y (.inr ()) • (hv (.inr ())).toLp))
        (Ψ fun k => y (.inl k))), hj' (y (.inr ()) • (hv (.inr ())).toLp), hj' (Ψ₁ y),
        (ae_area_iff hX hw').1 (hΨ fun k => y (.inl k)), (ae_area_iff hX hw).1 (hΨ₁ y),
        (ae_area_iff hX hw).1 (Lp.coeFn_smul (y (.inr ())) (hv (.inr ())).toLp),
        (ae_area_iff hX hw).1 hg] with z h6 h7 h8 h9 h10 h11 h12
      rw [h6, Pi.add_apply, h7, h8, h9, h10, h11, Pi.smul_apply, h12, smul_comm, ← smul_add]
      simp [add_comm]
    · change E (i (ζ, y (.inr ()))) q = E₁ ζ q
      obtain ⟨K, -, hK⟩ := exists_representative d P.marks.card C
      obtain ⟨v, hv1, -, hv2, -⟩ := hK _ _ hX le_rfl hw P.boundary ζ
      rw [hE₁ ζ v hv1 hv2, hE _ (fun z => v z + y (.inr ()) • η z)
        (hv1.add (hη.const_smul (y (.inr ())))) ?_]
      · simp only [Finsupp.sum, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        exact add_eq_left.2 ((congrArg _ (h0 q)).trans (smul_zero _))
      · refine (ae_area_iff hX hw').2 ?_
        filter_upwards [hi' ζ (y (.inr ())), (ae_area_iff hX hw).1 hv2,
          (ae_area_iff hX hw').1 hξ] with z h6 h7 h8
        rw [h6, h8, Prod.fst_add, h7]
        rfl

end BorderedOperator

end ScaledHalfPlane

end
