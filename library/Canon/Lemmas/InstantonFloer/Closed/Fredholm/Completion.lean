/-
Linear maps on good sections which are realised by Fredholm operators between Banach spaces.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.IndexCount
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Fredholm operators which extend a map on good sections

Let a linear map `D` on a space of good sections be realised by a Fredholm operator `L`.  Then the
good sections lie in the domain of `L`, with a norm equivalent to that of the graph of `D`, and `D`
has the kernel, the cokernel and the index of `L`.  It extends to a Fredholm operator with this
index on the completion of a smaller space of sections in the norm of its graph, if this space is
dense in those on which `L` acts.

## Main results

* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.exists_embedding`: the good sections, their
  norms, the kernel and the cokernel.
* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.index_map_eq`: the index.
* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.exists_isFredholm_completion`: **the
  extension.**
-/

open Set Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The estimate of a Fredholm operator** by its values and a map which is injective on its
kernel. -/
private theorem exists_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : E →L[ℝ] F} (hL : IsFredholm L) (j : E →L[ℝ] G) (hj : ∀ x, L x = 0 → j x = 0 → x = 0) :
    ∃ C, ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖j x‖) := by
  obtain ⟨p⟩ := hL.nonempty_fredholmPackage
  have hR (x : E) : L (x - p.quasiInverse (L x)) = 0 := by
    obtain ⟨y, hy⟩ : ∃ y : p.decCodom.X₁, y = L x := ⟨⟨L x, p.range_eq ▸ ⟨x, rfl⟩⟩, rfl⟩
    rw [map_sub, sub_eq_zero, ← hy]
    exact ((DFunLike.congr_fun p.eq_equiv _).trans
      (by simp [ContinuousLinearMap.FredholmPackage.quasiInverse])).symm
  have := hL.finite_ker
  obtain ⟨c, -, hc⟩ := (j.toLinearMap ∘ₗ L.ker.subtype).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (hj x x.2 hx)))
  refine ⟨‖p.quasiInverse‖ + c * (1 + ‖j‖ * ‖p.quasiInverse‖), fun x => ?_⟩
  set y := p.quasiInverse (L x)
  have h1 : ‖y‖ ≤ ‖p.quasiInverse‖ * ‖L x‖ := p.quasiInverse.le_opNorm _
  have h2 : ‖x - y‖ ≤ c * ‖j (x - y)‖ := by
    simpa using hc.le_mul_norm (map_zero _) ⟨x - y, hR x⟩
  have h3 : ‖j (x - y)‖ ≤ ‖j x‖ + ‖j‖ * ‖y‖ := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (j.le_opNorm _))
  have h4 := norm_le_norm_sub_add x y
  have h5 := mul_le_mul_of_nonneg_left (h3.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (norm_nonneg j)))) c.coe_nonneg
  have h6 := mul_nonneg (norm_nonneg p.quasiInverse) (norm_nonneg (j x))
  have h7 := mul_nonneg c.coe_nonneg (norm_nonneg (L x))
  have h8 := mul_nonneg c.coe_nonneg (mul_nonneg (norm_nonneg j) h6)
  linarith

namespace WeakSpaces

variable {U : Submodule ℝ X} {P : WeakSpaces U E F} {D : X → X} {L : E →L[ℝ] F} {f : U →ₗ[ℝ] U}

/-- **The good sections** lie in the domain of the operator, in the norm of the graph of the map,
which has the kernel and the cokernel of the operator. -/
theorem Realises.exists_embedding (h : P.Realises D L) (hL : IsFredholm L)
    (hf : ∀ u, (f u : X) = D u) :
    ∃ (J : U →ₗ[ℝ] E) (k : f.ker ≃ₗ[ℝ] L.ker) (c : (U ⧸ f.range) ≃ₗ[ℝ] F ⧸ L.range),
      (∀ u, P.incl (J u) = P.value u) ∧ (∀ u, L (J u) = P.value (f u)) ∧ (∀ u, (k u : E) = J u) ∧
      (∀ u, c (Submodule.Quotient.mk u) = Submodule.Quotient.mk (P.value u)) ∧
      ∃ C, 0 ≤ C ∧ ∀ u, ‖J u‖ ≤ C * (‖P.value (f u)‖ + ‖P.value u‖) ∧
        ‖P.value (f u)‖ + ‖P.value u‖ ≤ C * ‖J u‖ := by
  have hv (u : U) : ∃ x, P.incl x = P.value u ∧ L x = P.value (f u) := h.exists_weak u _ (hf u).symm
  let J : U →ₗ[ℝ] E := (LinearEquiv.ofInjective P.incl.toLinearMap P.incl_injective).symm ∘ₗ
    P.value.codRestrict P.incl.range fun u => (hv u).imp fun x hx => hx.1
  have hJ (u : U) : P.incl (J u) = P.value u := congrArg Subtype.val
    ((LinearEquiv.ofInjective P.incl.toLinearMap P.incl_injective).apply_symm_apply _)
  have hLJ (u : U) : L (J u) = P.value (f u) := by
    obtain ⟨x, hx, hx'⟩ := hv u
    rwa [P.incl_injective (hx.trans (hJ u).symm)] at hx'
  let k : f.ker →ₗ[ℝ] L.ker := J.restrict fun u hu => by
    rw [LinearMap.mem_ker] at hu
    exact (hLJ u).trans ((congrArg P.value hu).trans (map_zero _))
  have hk : Function.Bijective k := by
    refine ⟨fun u v huv => Subtype.ext (P.value_injective ?_), fun x => ?_⟩
    · rw [← hJ, ← hJ]
      exact congrArg (fun x : L.ker => P.incl x) huv
    · obtain ⟨u, hu, hu'⟩ := h.exists_good x 0 ((LinearMap.mem_ker.1 x.2).trans (map_zero _).symm)
      exact ⟨⟨u, Subtype.ext ((hf u).trans hu')⟩, Subtype.ext (P.incl_injective
        ((hJ u).trans hu.symm))⟩
  have hc : (L.range.mkQ ∘ₗ P.value).ker = f.range := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨v, -, hv⟩ := h.exists_good x u hx
      exact ⟨v, Subtype.ext ((hf v).trans hv)⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, hLJ v⟩
  obtain ⟨C, hC⟩ := exists_norm_le hL P.incl fun x _ hx =>
    P.incl_injective (hx.trans (map_zero _).symm)
  refine ⟨J, .ofBijective k hk, (Submodule.quotEquivOfEq _ _ hc.symm).trans
    ((L.range.mkQ ∘ₗ P.value).quotKerEquivOfSurjective (P.surjective_mkQ_value hL)), hJ, hLJ,
      fun _ => rfl, fun _ => rfl, max C (‖L‖ + ‖P.incl‖), le_max_of_le_right (by positivity),
        fun u => ⟨?_, ?_⟩⟩
  · rw [← hLJ, ← hJ]
    exact (hC _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [← hLJ, ← hJ]
    refine (add_le_add (L.le_opNorm _) (P.incl.le_opNorm _)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **The index of the map** on good sections is that of the operator. -/
theorem Realises.index_map_eq (h : P.Realises D L) (hL : IsFredholm L)
    (hf : ∀ u, (f u : X) = D u) : FiniteDimensional ℝ f.ker ∧ FiniteDimensional ℝ (U ⧸ f.range) ∧
      f.index = L.toLinearMap.index := by
  obtain ⟨-, k, c, -⟩ := h.exists_embedding hL hf
  have := hL.finite_ker
  have : FiniteDimensional ℝ (F ⧸ L.range) := hL.finite_coker
  have := k.symm.finiteDimensional
  have := c.symm.finiteDimensional
  exact ⟨inferInstance, inferInstance, by
    rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, k.finrank_eq,
      c.finrank_eq]⟩

/-- **The extension to completions** `E'` and `F'` of a dense space `V` of good sections. -/
theorem Realises.exists_isFredholm_completion [CompleteSpace E] [CompleteSpace F]
    (h : P.Realises D L) (hL : IsFredholm L) (hf : ∀ u, (f u : X) = D u) {V : Submodule ℝ X}
    (hV : V ≤ U) (hDV : ∀ u ∈ V, D u ∈ V)
    (hd : Dense {x | ∃ u : V, P.incl x = P.value (Submodule.inclusion hV u)})
    (hd' : DenseRange fun u : V => P.value (Submodule.inclusion hV u))
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {J : V →ₗ[ℝ] E'}
    {J' : V →ₗ[ℝ] F'} (hJ : DenseRange J) (hJ' : DenseRange J')
    (hJn' : ∀ w, ‖J' w‖ = ‖P.value (Submodule.inclusion hV w)‖)
    (hJn : ∃ C, 0 ≤ C ∧ ∀ u : V, ‖J u‖ ≤ C * (‖J' ⟨D u, hDV u u.2⟩‖ + ‖J' u‖) ∧
      ‖J' ⟨D u, hDV u u.2⟩‖ + ‖J' u‖ ≤ C * ‖J u‖) :
    ∃ T : E' →L[ℝ] F', IsFredholm T ∧ (∀ u w : V, D u = w → T (J u) = J' w) ∧
      T.toLinearMap.index = L.toLinearMap.index ∧
        (Function.Surjective T ↔ Function.Surjective L) := by
  obtain ⟨ι, -, -, hι, hLι, -, -, C, hC, hn⟩ := h.exists_embedding hL hf
  obtain ⟨C', hC', hn'⟩ := hJn
  let i := Submodule.inclusion hV
  have hDi (u : V) : f (i u) = i ⟨D u, hDV u u.2⟩ := Subtype.ext (hf (i u))
  simp only [hJn'] at hn'
  have h1 (u : V) : ‖ι (i u)‖ ≤ C * C' * ‖J u‖ := by
    rw [mul_assoc]
    exact (hn (i u)).1.trans (mul_le_mul_of_nonneg_left (hDi u ▸ (hn' u).2) hC)
  have h2 (u : V) : ‖J u‖ ≤ C' * C * ‖ι (i u)‖ := by
    rw [mul_assoc]
    exact (hn' u).1.trans (mul_le_mul_of_nonneg_left (hDi u ▸ (hn (i u)).2) hC')
  have hdι : DenseRange (ι ∘ₗ i) := hd.mono <| by
    rintro x ⟨u, hu⟩
    exact ⟨u, P.incl_injective ((hι (i u)).trans hu.symm)⟩
  let a : E' ≃L[ℝ] E := (LinearEquiv.refl ℝ V).extend J (ι ∘ₗ i) hJ ⟨_, h1⟩ hdι ⟨_, h2⟩
  let b : F ≃L[ℝ] F' := (LinearEquiv.refl ℝ V).extend (P.value ∘ₗ i) J' hd' ⟨1, fun u => by
    rw [one_mul]
    exact (hJn' u).le⟩ hJ' ⟨1, fun u => by
    rw [one_mul]
    exact (hJn' u).ge⟩
  have ha (u : V) : a (J u) = ι (i u) := LinearEquiv.extend_eq (LinearEquiv.refl ℝ V) _ _ _ _ _ _ u
  have hb (u : V) : b (P.value (i u)) = J' u :=
    LinearEquiv.extend_eq (LinearEquiv.refl ℝ V) _ _ _ _ _ _ u
  obtain ⟨h3, h4⟩ := FloerAnalysis.isFredholm_equiv_comp hL a b
  refine ⟨_, h3, fun u w hw => ?_, h4, ?_⟩
  · obtain rfl : (⟨D u, hDV u u.2⟩ : V) = w := Subtype.ext hw
    refine (congrArg (fun x => b (L x)) (ha u)).trans ((congrArg b ?_).trans (hb _))
    rw [hLι, hDi]
  · exact (b.comp_surjective (L ∘ a)).trans (a.surjective_comp L)

end WeakSpaces

end FurtherProofs.InstantonKnot
