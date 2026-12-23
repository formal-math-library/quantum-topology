/-
The projective completion of a vector bundle over a compact space.
-/
import Canon.Lemmas.FreeFermion.RangeBundle
import Canon.FurtherNotions.ChernClass

/-!
# The projective completion over a compact space

A complex vector bundle over a compact Hausdorff space `B` is a closed subspace of some `B × ℂ^n`.
The space of lines in the fibres of its sum with a trivial line is compact and Hausdorff.

## Main results

* `FurtherNotions.ChernClass.compactSpace_completion`, `FurtherNotions.ChernClass.t2Space_completion`.
* `FurtherNotions.ChernClass.isClosedEmbedding_embedding`: an embedded vector bundle is closed.
-/

open Bundle Function Matrix Set Topology
open scoped ComplexOrder

noncomputable section

namespace FurtherNotions.ChernClass

section Completion

variable {V B n : Type} [MulAction ℂ V] [TopologicalSpace V] [TopologicalSpace B]
  (p : C(V, B)) (f : C(V, n → ℂ))

variable {p f} in
/-- A vector and a number are not both zero when their images in `ℂ^n ⊕ ℂ` are not. -/
theorem zero_smul_ne_or_iff (hp : ∀ (a : ℂ) x, p (a • x) = p x)
    (hf : ∀ (a : ℂ) x, f (a • x) = a • f x) (h : Injective fun x => (p x, f x)) {q : V × ℂ} :
    ((0 : ℂ) • q.1 ≠ q.1 ∨ q.2 ≠ 0) ↔ (f q.1, q.2) ≠ 0 := by
  have h1 : (0 : ℂ) • q.1 = q.1 ↔ f q.1 = 0 :=
    ⟨fun hx => by rw [← hx, hf, zero_smul], fun hx =>
      h (Prod.ext (hp 0 q.1) ((hf 0 q.1).trans ((zero_smul ℂ _).trans hx.symm)))⟩
  exact not_and_or.symm.trans (not_congr ((and_congr_left' h1).trans Prod.mk_eq_zero.symm))

variable [Fintype n]

/-- The space of lines in the fibres of the sum of `V` and a trivial line is compact. -/
theorem compactSpace_completion [CompactSpace B] (hp : ∀ (a : ℂ) x, p (a • x) = p x)
    (hf : ∀ (a : ℂ) x, f (a • x) = a • f x) (h : IsClosedEmbedding fun x => (p x, f x)) :
    CompactSpace (ProjectiveCompletion V) := by
  let j : V × ℂ → B × (n → ℂ) × ℂ := fun q => (p q.1, f q.1, q.2)
  have hj : IsClosedEmbedding j :=
    (Homeomorph.prodAssoc B (n → ℂ) ℂ).isClosedEmbedding.comp (h.prodMap .id)
  let S : Set (V × ℂ) := j ⁻¹' (univ ×ˢ Metric.sphere 0 1)
  have hS : IsCompact S := hj.isCompact_preimage (isCompact_univ.prod (isCompact_sphere _ _))
  have h0 (q : V × ℂ) : ((0 : ℂ) • q.1 ≠ q.1 ∨ q.2 ≠ 0) ↔ (f q.1, q.2) ≠ 0 :=
    zero_smul_ne_or_iff hp hf h.injective
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let g : S → ProjectiveCompletion V := fun q => Quot.mk _ ⟨q.1, (h0 q.1).2 fun h => by
    have h1 : ‖(f q.1.1, q.1.2)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2.2
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩
  have hg : Continuous g := continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _)
  refine ⟨(isCompact_range hg).of_isClosed_subset isClosed_univ ?_⟩
  rintro ⟨⟨q, hq⟩⟩ -
  have h1 := norm_ne_zero_iff.2 ((h0 q).1 hq)
  have ha : ((‖(f q.1, q.2)‖ : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 h1)
  refine ⟨⟨(((‖(f q.1, q.2)‖ : ℂ))⁻¹ • q.1, ((‖(f q.1, q.2)‖ : ℂ))⁻¹ * q.2), trivial, ?_⟩,
    (Quot.sound ⟨_, ha, rfl, rfl⟩).symm⟩
  refine mem_sphere_zero_iff_norm.2 ?_
  change ‖(f (((‖(f q.1, q.2)‖ : ℂ))⁻¹ • q.1), ((‖(f q.1, q.2)‖ : ℂ))⁻¹ * q.2)‖ = 1
  rw [hf]
  change ‖((‖(f q.1, q.2)‖ : ℂ))⁻¹ • (f q.1, q.2)‖ = 1
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h1]

/-- The space of lines in the fibres of the sum of `V` and a trivial line is Hausdorff: the matrices
`u u* / |u|²` separate the lines. -/
theorem t2Space_completion [T2Space B] (hp : ∀ (a : ℂ) x, p (a • x) = p x)
    (hf : ∀ (a : ℂ) x, f (a • x) = a • f x) (h : IsClosedEmbedding fun x => (p x, f x)) :
    T2Space (ProjectiveCompletion V) := by
  let u : V × ℂ → n ⊕ Unit → ℂ := fun q => Sum.elim (f q.1) fun _ => q.2
  have hu : Continuous u := continuous_pi fun i => by
    rcases i with i | i
    · exact (continuous_apply i).comp (f.continuous.comp continuous_fst)
    · exact continuous_snd
  have hus (a : ℂ) (q : V × ℂ) : u (a • q.1, a * q.2) = a • u q := funext fun i => by
    rcases i with i | i
    · exact congrFun (hf a q.1) i
    · rfl
  have hu0 {q : V × ℂ} (hq : (0 : ℂ) • q.1 ≠ q.1 ∨ q.2 ≠ 0) : u q ≠ 0 := fun h0 =>
    (zero_smul_ne_or_iff hp hf h.injective).1 hq (Prod.ext (funext fun i => congrFun h0 (Sum.inl i))
      (congrFun h0 (Sum.inr ())))
  let m : V × ℂ → Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := fun q =>
    (star (u q) ⬝ᵥ u q)⁻¹ • vecMulVec (u q) (star (u q))
  have hm (q : V × ℂ) (w : n ⊕ Unit → ℂ) :
      m q *ᵥ w = ((star (u q) ⬝ᵥ u q)⁻¹ * (star (u q) ⬝ᵥ w)) • u q := by
    rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  let g : ProjectiveCompletion V → B × Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
    Quot.lift (fun q => (p q.1.1, m q.1)) fun q r ⟨a, ha, h1, h2⟩ => by
      have h3 : u r.1 = a • u q.1 := by rw [← hus, h1, h2]
      have h4 : star a ≠ 0 := star_ne_zero.2 ha
      refine Prod.ext (by rw [← h1, hp]) ?_
      simp only [m, h3, star_smul, smul_dotProduct, dotProduct_smul, smul_vecMulVec,
        vecMulVec_smul, smul_smul, smul_eq_mul]
      congr 1
      field_simp
  have hg : Continuous g := by
    have h1 : Continuous fun q : {q : V × ℂ // (0 : ℂ) • q.1 ≠ q.1 ∨ q.2 ≠ 0} => u q.1 :=
      hu.comp continuous_subtype_val
    refine continuous_quot_lift _ ((p.continuous.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk (((h1.star.dotProduct h1).inv₀ fun q h2 => ?_).smul
        (h1.matrix_vecMulVec h1.star)))
    exact hu0 q.2 (dotProduct_star_self_eq_zero.1 h2)
  refine .of_injective_continuous (f := g) ?_ hg
  rintro ⟨⟨q, hq⟩⟩ ⟨⟨r, hr⟩⟩ hqr
  have h1 : u r = ((star (u q) ⬝ᵥ u q)⁻¹ * (star (u q) ⬝ᵥ u r)) • u q := by
    rw [← hm, show m q = m r from congrArg Prod.snd hqr, hm, inv_mul_cancel₀, one_smul]
    exact fun h2 => hu0 hr (dotProduct_star_self_eq_zero.1 h2)
  refine Quot.sound ⟨(star (u q) ⬝ᵥ u q)⁻¹ * (star (u q) ⬝ᵥ u r), fun h2 => hu0 hr ?_,
    h.injective (Prod.ext ?_ ?_), ?_⟩
  · rw [h1, h2, zero_smul]
  · exact (hp _ _).trans (congrArg Prod.fst hqr)
  · exact (hf _ _).trans (funext fun i => (congrFun h1 (Sum.inl i)).symm)
  · exact (congrFun h1 (Sum.inr ())).symm

end Completion

/-- An embedded vector bundle is a closed subspace of the product with `ℂ^n`. -/
theorem isClosedEmbedding_embedding {B n : Type} [TopologicalSpace B] [Fintype n] [DecidableEq n]
    {ξ : ComplexVectorBundle B} (e : FreeFermion.Embedding ξ n) :
    IsClosedEmbedding fun x : TotalSpace ℂ ξ.E => (x.proj, e.map x.proj x.2) := by
  refine ⟨⟨e.isInducing, fun x y h => ?_⟩, ?_⟩
  · obtain ⟨b, v⟩ := x
    obtain ⟨b', w⟩ := y
    obtain rfl : b = b' := congrArg Prod.fst h
    exact congrArg _ (e.inj b (congrArg Prod.snd h))
  · have h : (range fun x : TotalSpace ℂ ξ.E => (x.proj, e.map x.proj x.2)) =
        {q : B × (n → ℂ) | e.proj q.1 *ᵥ q.2 = q.2} := by
      ext ⟨b, v⟩
      refine ⟨?_, fun hv => ?_⟩
      · rintro ⟨x, hx⟩
        obtain rfl : x.proj = b := congrArg Prod.fst hx
        exact ((e.isProjTo_proj x.proj).fixed v).2 ⟨x.2, congrArg Prod.snd hx⟩
      · obtain ⟨w, hw⟩ := ((e.isProjTo_proj b).fixed v).1 hv
        exact ⟨⟨b, w⟩, Prod.ext rfl hw⟩
    rw [h]
    exact isClosed_eq ((e.continuous_proj.comp continuous_fst).matrix_mulVec continuous_snd)
      continuous_snd

end FurtherNotions.ChernClass
