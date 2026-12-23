/-
Complex framings of linear maps which are realised by complex linear operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.ComplexFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.Borders
import Canon.Lemmas.FurtherProofs.SingularSigns.Framings

/-!
# Complex framings and their signs

Let a complex linear operator between Banach spaces realise a linear map on a space of good
sections, which the complex structures preserve.  Then the vectors and forms of a complex framing
can be taken from given complex families, as long as these are dense and separate.  A complex
framing extends the operator to a complex linear isomorphism.  So it has the sign `1` for the
complex orientation.

## Main results

* `FloerAnalysis.Orientation.Realisation.hasSign_complexSigns`: complex framings have the sign `1`.
* `FloerAnalysis.Orientation.Realisation.exists_isComplexFraming_of_dense`: complex framings by
  given vectors and forms.
-/

open Set SingularInstanton FarTopology.InstantonClosed.Cylinder
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.InstantonKnot (complexSigns)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}
  {D : U → T} {L : W →L[ℝ] E} {J : W →L[ℝ] W} {J' : E →L[ℝ] E} (hJ : J ∘L J = -.id ℝ W)
  (hJ' : J' ∘L J' = -.id ℝ E) (hLJ : L ∘L J = J' ∘L L) {I : U → U} {I' : T → T}
  (hI : ∀ u : U0, ∃ v : U0, (v : U) = I u ∧ R.emb v = J (R.emb u))
  (hI' : ∀ f : T0, ∃ g : T0, (g : T) = I' f ∧ R.tgt g = J' (R.tgt f))

/-- A map is a complex structure if an injective linear map carries it to one. -/
private theorem isLinearMap_of_injective {X N : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup N] [Module ℝ N] {V : Submodule ℝ X} {φ : V →ₗ[ℝ] N} (hφ : Function.Injective φ)
    {K : N →ₗ[ℝ] N} (hK : ∀ x, K (K x) = -x) {I : X → X}
    (h : ∀ u : V, ∃ v : V, (v : X) = I u ∧ φ v = K (φ u)) :
    IsLinearMap ℝ (fun u : V => I u) ∧ (∀ u ∈ V, I u ∈ V) ∧ ∀ u ∈ V, I (I u) = -u := by
  choose f hf hf' using h
  refine ⟨⟨fun u v => ?_, fun c u => ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
  · rw [← hf, ← hf, ← hf, ← Submodule.coe_add]
    exact congrArg _ (hφ (by rw [hf', map_add, map_add, map_add, hf', hf']))
  · rw [← hf, ← hf, ← Submodule.coe_smul]
    exact congrArg _ (hφ (by rw [hf', map_smul, map_smul, map_smul, hf']))
  · rw [← hf ⟨u, hu⟩]
    exact Subtype.prop _
  · have h1 : f (f ⟨u, hu⟩) = -⟨u, hu⟩ := hφ (by rw [hf', hf', hK, map_neg])
    rw [← hf ⟨u, hu⟩, ← hf, h1]
    rfl

include hJ' hLJ hI hI' in
open FurtherProofs.InstantonKnot FarFloer.Taubes in
/-- The extensions of complex linear operators by complex borders are complex linear. -/
private theorem IsExtension.comp_prodMap {k l : ℕ} {ψ : Fin (k * 2) → T}
    {Q : U → Fin (l * 2) → ℝ} {M : Matrix (Fin (l * 2)) (Fin (k * 2)) ℝ}
    {S : W × (Fin (k * 2) → ℝ) →L[ℝ] E × (Fin (l * 2) → ℝ)}
    (hS : R.IsExtension L ⟨k * 2, l * 2, ψ, Q, M⟩ S) (hR : Function.Surjective R.emb)
    (hψ : ∀ a : Fin k, ψ (finProdFinEquiv (a, (1 : Fin 2))) =
      I' (ψ (finProdFinEquiv (a, (0 : Fin 2)))))
    (hQ : ∀ u ∈ U0, Q (I u) = pairI (l * 2) (Q u))
    (hM : ∀ p, M.mulVec (pairI (k * 2) p) = pairI (l * 2) (M.mulVec p)) :
    S ∘L J.prodMap (pairI (k * 2)) = J'.prodMap (pairI (l * 2)) ∘L S := by
  have hJJ' : ∀ y, J' (J' y) = -y := DFunLike.congr_fun hJ'
  have hval (a : Fin k) : R.tgt ⟨ψ (finProdFinEquiv (a, (1 : Fin 2))), hS.mem _⟩ =
      J' (R.tgt ⟨ψ (finProdFinEquiv (a, (0 : Fin 2))), hS.mem _⟩) := by
    obtain ⟨v, hv, hv'⟩ := hI' ⟨ψ (finProdFinEquiv (a, (0 : Fin 2))), hS.mem _⟩
    rw [← hv']
    exact congrArg R.tgt (Subtype.ext ((hψ a).trans hv.symm))
  have hsum (f : Fin (k * 2) → E) : ∑ i, f i = ∑ a : Fin k,
      (f (finProdFinEquiv (a, (0 : Fin 2))) + f (finProdFinEquiv (a, (1 : Fin 2)))) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  have h1 : ∀ x p, (S (x, p)).1 = L x + ∑ j, p j • R.tgt ⟨ψ j, hS.mem j⟩ := hS.fst_eq
  have h2 : ∀ (u : U0) p, (S (R.emb u, p)).2 = Q u + M.mulVec p := hS.snd_eq
  refine ContinuousLinearMap.ext fun z => Prod.ext ?_ ?_
  · change (S (J z.1, pairI (k * 2) z.2)).1 = J' (S (z.1, z.2)).1
    rw [h1, h1, map_add, map_sum, hsum, hsum]
    refine congrArg₂ (· + ·) (DFunLike.congr_fun hLJ z.1) (Finset.sum_congr rfl fun a _ => ?_)
    rw [pairI_part_zero, pairI_part_one, map_smul, map_smul, hval, hJJ']
    module
  · obtain ⟨u, hu⟩ := hR z.1
    obtain ⟨v, hv, hv'⟩ := hI u
    change (S (J z.1, pairI (k * 2) z.2)).2 = pairI (l * 2) (S (z.1, z.2)).2
    rw [← hu, ← hv', h2, h2, hv, hQ u u.2, hM, map_add]

include hJ hJ' hLJ hI hI'

open FurtherProofs.InstantonKnot FarFloer.Taubes FurtherProofs.PropertyP in
/-- **Complex framings** of complex linear operators have the complex sign one. -/
theorem hasSign_complexSigns [CompleteSpace W] [CompleteSpace E] (hD : R.Realises D L)
    (hL : IsFredholm L) (hR : Function.Surjective R.emb) {c : Border U T}
    (hc : c.IsComplexFraming D I I' U0 T0 Q0) :
    R.HasSign L (complexSigns J J') c 1 := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hc⟩ := hc
  obtain ⟨S, hS⟩ := R.exists_isExtension hc.1 hc.2.1 L
  have hi := hS.isInvertible hD hL hc
  have h1 := IsExtension.comp_prodMap hJ' hLJ hI hI' (ψ := (Border.ofComplex I' k l ψ Q M).ψ)
    (Q := (Border.ofComplex I' k l ψ Q M).Q) (M := (Border.ofComplex I' k l ψ Q M).M) hS hR
    ofComplex_ψ (fun u hu => ofComplex_Q (hQ u hu)) ofComplex_M
  refine ⟨S, hS, hi, complexOrientation_sign_eq_one hJ hJ' (D := fun _ : Unit => L) (fun _ => ?_)
    (even_two.mul_left k) (even_two.mul_left l) hi h1 ()⟩
  rw [IsAlmostComplex, hLJ, sub_self]
  exact zero_mem _

/-- **Complex framings by given vectors and forms.** -/
theorem exists_isComplexFraming_of_dense (hD : R.Realises D L) (hL : IsFredholm L)
    {Ψ : Submodule ℝ T} (hΨ : Dense {w | ∃ f : T0, (f : T) ∈ Ψ ∧ R.tgt f = w})
    (hΨI : ∀ f ∈ Ψ, I' f ∈ Ψ) {Q₁ : Set (U → ℝ)} (hQ₁ : Q₁ ⊆ Q0)
    (hs : ∀ u : U0, (∀ q ∈ Q₁, q u = 0) → u = 0) (hQI : ∀ q ∈ Q₁, (fun u => -q (I u)) ∈ Q₁) :
    ∃ c : Border U T, c.IsComplexFraming D I I' U0 T0 Q0 ∧ (∀ j, c.ψ j ∈ Ψ) ∧
      ∀ i, (fun u => c.Q u i) ∈ Q₁ := by
  obtain ⟨i1, i2, i3⟩ := isLinearMap_of_injective R.emb_injective (K := J.toLinearMap)
    (DFunLike.congr_fun hJ) hI
  obtain ⟨j1, j2, j3⟩ := isLinearMap_of_injective R.tgt_injective (K := J'.toLinearMap)
    (DFunLike.congr_fun hJ') hI'
  have hcomm : ∀ u ∈ U0, D (I u) = I' (D u) := fun u hu => by
    obtain ⟨v, hv, hv'⟩ := hI ⟨u, hu⟩
    obtain ⟨g, hg, hg'⟩ := hI' ⟨D u, hD.mapsTo ⟨u, hu⟩⟩
    rw [← hv, ← hg]
    refine congrArg Subtype.val (R.tgt_injective (a₁ := ⟨D v, hD.mapsTo v⟩) ?_)
    rw [← hD.comm, hv', hg']
    exact (DFunLike.congr_fun hLJ _).trans (congrArg J' (hD.comm ⟨u, hu⟩))
  obtain ⟨b, hb, hbΨ, -⟩ := exists_isFraming_of_dense hD hL hΨ hQ₁ hs
  have := hD.finiteDimensional_ker hL
  refine exists_isComplexFraming_of_subset hD.isLinearMap (fun u hu => hD.mapsTo ⟨u, hu⟩)
    ⟨(LinearMap.ker hD.toLinearMap).map U0.subtype, inferInstance, fun u hu h =>
      ⟨⟨u, hu⟩, LinearMap.mem_ker.2 (Subtype.ext h), rfl⟩⟩
    ⟨Submodule.span ℝ (range b.ψ), .span_of_finite ℝ (finite_range _),
      Submodule.span_le.2 (range_subset_iff.2 hb.1),
      Submodule.span_le.2 (range_subset_iff.2 hbΨ), fun f hf => ?_⟩ i1 i2 i3 j1 j2 j3 hcomm
    (fun q hq => isLinearMap_form R hq) hΨI hQ₁
    (fun u hu h => congrArg Subtype.val (hs ⟨u, hu⟩ h)) hQI
  obtain ⟨⟨u, p⟩, ⟨hu, h⟩, -⟩ := hb.2.2.2.2 f hf 0
  have h1 : D u + ∑ j, p j • b.ψ j = f := congrArg Prod.fst h
  exact ⟨u, hu, h1 ▸ (add_sub_cancel_left (D u) _).symm ▸ Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩

end FloerAnalysis.Orientation.Realisation
