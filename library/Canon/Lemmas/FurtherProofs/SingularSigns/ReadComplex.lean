/-
Complex framings whose functions are not bounded.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadBorders

/-!
# Complex framings which are read by operators

Let a complex linear operator between Banach spaces realise a linear map on a space of good
sections, which the complex structures preserve.  Then there are complex framings by given functions
which separate the sections, for example by evaluations at points.  They have the complex sign
one.

## Main results

* `FloerAnalysis.Orientation.Realisation.hasReadSign_complexSigns`: complex framings have the sign
  one.
* `FloerAnalysis.Orientation.Realisation.exists_isComplexFraming`: **complex framings exist.**
-/

open Set SingularInstanton FarTopology.InstantonClosed.Cylinder
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.InstantonKnot (complexSigns)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

/-- The index of the part `x` (real or imaginary) of the complex coordinate `a`. -/
private abbrev part {k : ℕ} (a : Fin k) (x : Fin 2) : Fin (k * 2) :=
  finProdFinEquiv (a, x)

private theorem sum_part {β : Type*} [AddCommMonoid β] {k : ℕ} (f : Fin (k * 2) → β) :
    ∑ i, f i = ∑ a, (f (part a 0) + f (part a 1)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

/-- Operators with the same first component, which agree where it is zero, are invertible
together. -/
private theorem isInvertible_of_eq {G F V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {S S' : G →L[ℝ] F × V}
    (hS : S.IsInvertible) (h : ∀ z, (S' z).1 = (S z).1) (h0 : ∀ z, (S z).1 = 0 → S' z = S z) :
    S'.IsInvertible := by
  have h1 : Function.Injective S' := (injective_iff_map_eq_zero S').2 fun z hz => hS.injective <| by
    rw [map_zero, ← h0 z (by rw [← h, hz, Prod.fst_zero]), hz]
  refine ⟨.ofBijective S' (LinearMap.ker_eq_bot.2 h1) (LinearMap.range_eq_top.2 fun w => ?_),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  obtain ⟨z, hz⟩ := hS.surjective (w.1, 0)
  obtain ⟨y, hy⟩ := hS.surjective (0, w.2 - (S' z).2)
  refine ⟨z + y, Prod.ext ?_ ?_⟩
  · simp [h, hz, hy]
  · simp [h0 y (by rw [hy]), hy]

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

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}
  {D : U → T} {L : W →L[ℝ] E} {J : W →L[ℝ] W} {J' : E →L[ℝ] E} (hJ : J ∘L J = -.id ℝ W)
  (hJ' : J' ∘L J' = -.id ℝ E) (hLJ : L ∘L J = J' ∘L L) {I : U → U} {I' : T → T}
  (hI : ∀ u : U0, ∃ v : U0, (v : U) = I u ∧ R.emb v = J (R.emb u))
  (hI' : ∀ f : T0, ∃ g : T0, (g : T) = I' f ∧ R.tgt g = J' (R.tgt f)) (hD : R.Realises D L)
  (hL : IsFredholm L) {Q₁ : Set (U → ℝ)}
include hJ hJ' hLJ hI hI' hD hL

open FurtherProofs.InstantonKnot FarFloer.Taubes FurtherProofs.PropertyP in
/-- Complex framings are read by complex linear operators. -/
private theorem exists_reads_comm [CompleteSpace W] [CompleteSpace E] {k l : ℕ}
    {ψ : Fin (k * 2) → T} {Q : U → Fin (l * 2) → ℝ} {M : Matrix (Fin (l * 2)) (Fin (k * 2)) ℝ}
    (hb : Border.IsFraming (⟨k * 2, l * 2, ψ, Q, M⟩ : Border U T) D U0 T0 Q₁)
    (hψ : ∀ a, ψ (part a 1) = I' (ψ (part a 0))) (hQ : ∀ u ∈ U0, Q (I u) = pairI (l * 2) (Q u))
    (hM : ∀ p, M.mulVec (pairI (k * 2) p) = pairI (l * 2) (M.mulVec p)) :
    ∃ S : W × (Fin (k * 2) → ℝ) →L[ℝ] E × (Fin (l * 2) → ℝ),
      R.Reads L ⟨k * 2, l * 2, ψ, Q, M⟩ S ∧
        S ∘L J.prodMap (pairI (k * 2)) = J'.prodMap (pairI (l * 2)) ∘L S := by
  have hJJ' : ∀ y, J' (J' y) = -y := DFunLike.congr_fun hJ'
  have hpp : ∀ y, pairI (l * 2) (pairI (l * 2) y) = -y :=
    DFunLike.congr_fun (pairI_comp_pairI (even_two.mul_left l))
  let V : Submodule ℝ T0 := .span ℝ (range fun j => ⟨ψ j, hb.1 j⟩)
  have hV (j) : ⟨ψ j, hb.1 j⟩ ∈ V := Submodule.subset_span ⟨j, rfl⟩
  have : FiniteDimensional ℝ V := .span_of_finite ℝ (finite_range _)
  obtain ⟨S, hS, hS'⟩ := hD.exists_reads hL hb V
  have h0 : ∀ x p, (S (x, p)).1 = L x + ∑ j, p j • R.tgt ⟨ψ j, hb.1 j⟩ := hS.fst_eq
  have hlast (u : U0) (p : Fin (k * 2) → ℝ) (hz : (S (R.emb u, p)).1 = 0) :
      (S (R.emb u, p)).2 = Q u + M.mulVec p := by
    have h1 : D u + ∑ j, p j • ψ j = 0 :=
      (hS.fst_eq_iff hD u p 0).1 (hz.trans (map_zero _).symm)
    exact hS' u (-∑ j, p j • ⟨ψ j, hb.1 j⟩) p (neg_mem (sum_mem fun j _ => V.smul_mem _ (hV j)))
      ((eq_neg_of_add_eq_zero_left h1).trans (by simp))
  have hval (a : Fin k) : R.tgt ⟨ψ (part a 1), hb.1 _⟩ = J' (R.tgt ⟨ψ (part a 0), hb.1 _⟩) := by
    obtain ⟨v, hv, hv'⟩ := hI' ⟨ψ (part a 0), hb.1 _⟩
    rw [← hv']
    exact congrArg R.tgt (Subtype.ext ((hψ a).trans hv.symm))
  have h1 (z : W × (Fin (k * 2) → ℝ)) : (S (J z.1, pairI (k * 2) z.2)).1 = J' (S z).1 := by
    rw [h0, show S z = S (z.1, z.2) from rfl, h0, map_add, map_sum, sum_part, sum_part]
    refine congrArg₂ (· + ·) (DFunLike.congr_fun hLJ z.1) (Finset.sum_congr rfl fun a _ => ?_)
    rw [pairI_part_zero, pairI_part_one, map_smul, map_smul, hval, hJJ']
    module
  have h2 (z : W × (Fin (k * 2) → ℝ)) (hz : (S z).1 = 0) :
      (S (J z.1, pairI (k * 2) z.2)).2 = pairI (l * 2) (S z).2 := by
    obtain ⟨u, hu, -⟩ := hS.exists_good hD (x := z.1) (p := z.2) (f := 0)
      (hz.trans (map_zero _).symm)
    obtain ⟨v, hv, hv'⟩ := hI u
    have h3 := h1 z
    rw [hz, map_zero, ← hu, ← hv'] at h3
    rw [← hu, ← hv', hlast v _ h3, hv, hQ u u.2, hM, ← map_add,
      ← hlast u z.2 (by rw [hu]; exact hz), hu]
  set K := J.prodMap (pairI (k * 2))
  set K' := J'.prodMap (pairI (l * 2))
  have h3 (z) : (complexPart K K' S z).1 = (S z).1 := by
    change (2⁻¹ : ℝ) • ((S z).1 - J' (S (J z.1, pairI (k * 2) z.2)).1) = _
    rw [h1, hJJ']
    module
  have h4 (z) (hz : (S z).1 = 0) : complexPart K K' S z = S z := by
    refine Prod.ext (h3 z) ?_
    change (2⁻¹ : ℝ) • ((S z).2 - pairI (l * 2) (S (J z.1, pairI (k * 2) z.2)).2) = _
    rw [h2 z hz, hpp]
    module
  refine ⟨complexPart K K' S, ⟨⟨hb.1, fun x p => (h3 _).trans (hS.fst_eq x p)⟩,
    isInvertible_of_eq hS.isInvertible h3 h4, .id ℝ _, by simp [ContinuousLinearMap.det],
    fun u p y hz => ?_⟩, complexPart_comp (prodMap_comp_self hJ (pairI_comp_pairI
      (even_two.mul_left k))) (prodMap_comp_self hJ' (pairI_comp_pairI (even_two.mul_left l))) S⟩
  have h5 : (S (R.emb u, p)).1 = 0 := (h3 _).symm.trans (congrArg Prod.fst hz)
  exact (hlast u p h5).symm.trans (congrArg Prod.snd ((h4 _ h5).symm.trans hz))

open FurtherProofs.InstantonKnot FarFloer.Taubes FurtherProofs.PropertyP in
/-- **Complex framings** of complex linear operators have the complex sign one. -/
theorem hasReadSign_complexSigns [CompleteSpace W] [CompleteSpace E] {f : Border U T}
    (hf : f.IsComplexFraming D I I' U0 T0 Q₁) : R.HasReadSign L (complexSigns J J') f 1 := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hb⟩ := hf
  obtain ⟨S, hS, hS'⟩ := exists_reads_comm (ψ := (Border.ofComplex I' k l ψ Q M).ψ)
    (Q := (Border.ofComplex I' k l ψ Q M).Q) (M := (Border.ofComplex I' k l ψ Q M).M) hJ hJ' hLJ hI
    hI' hD hL hb ofComplex_ψ (fun u hu => ofComplex_Q (hQ u hu)) ofComplex_M
  refine ⟨S, hS, complexOrientation_sign_eq_one hJ hJ' (D := fun _ : Unit => L) (fun _ => ?_)
    (even_two.mul_left k) (even_two.mul_left l) hS.isInvertible hS' ()⟩
  rw [IsAlmostComplex, hLJ, sub_self]
  exact zero_mem _

/-- **Complex framings exist** if the functions separate the unknowns. -/
theorem exists_isComplexFraming (hQ₁ : ∀ q ∈ Q₁, IsLinearMap ℝ fun u : U0 => q u)
    (hs : ∀ u : U0, (∀ q ∈ Q₁, q u = 0) → u = 0) (hQI : ∀ q ∈ Q₁, (fun u => -q (I u)) ∈ Q₁) :
    ∃ f : Border U T, f.IsComplexFraming D I I' U0 T0 Q₁ := by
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
  obtain ⟨b, hb, -⟩ := hD.exists_isFraming hL hQ₁ hs
  have := hD.finiteDimensional_ker hL
  refine (exists_isComplexFraming_of_subset (Ψ := univ) hD.isLinearMap
    (fun u hu => hD.mapsTo ⟨u, hu⟩)
    ⟨(LinearMap.ker hD.toLinearMap).map U0.subtype, inferInstance, fun u hu h =>
      ⟨⟨u, hu⟩, LinearMap.mem_ker.2 (Subtype.ext h), rfl⟩⟩
    ⟨Submodule.span ℝ (range b.ψ), .span_of_finite ℝ (finite_range _),
      Submodule.span_le.2 (range_subset_iff.2 hb.1), subset_univ _, fun f hf => ?_⟩ i1 i2 i3 j1 j2
    j3 hcomm hQ₁ (fun _ _ => trivial) subset_rfl
    (fun u hu h => congrArg Subtype.val (hs ⟨u, hu⟩ h)) hQI).imp fun _ h => h.1
  obtain ⟨⟨u, p⟩, ⟨hu, h⟩, -⟩ := hb.2.2.2.2 f hf 0
  have h1 : D u + ∑ j, p j • b.ψ j = f := congrArg Prod.fst h
  exact ⟨u, hu, h1 ▸ (add_sub_cancel_left (D u) _).symm ▸ Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩

end FloerAnalysis.Orientation.Realisation
