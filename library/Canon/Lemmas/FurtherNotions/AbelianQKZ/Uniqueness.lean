/-
Uniqueness of the canonical solutions of a system of difference equations in several variables.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Factors
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Uniqueness of canonical solutions

A system of difference equations `Φ (s + e i) = A i s * Φ s` in the variables `s i` has at most one
solution whose inverse has given asymptotics in a zone that the translates of every point by a fixed
vector of natural numbers enter.  Equality is meant almost everywhere.

On a tensor product of modules over which commuting operators act semisimply these subspaces are
spanned by the tensors of common eigenvectors.

## Main results

* `AbelianQKZ.mem_weightTensors_of_forall_slot`: a common eigenvector of operators on the single
  factors is a sum of tensors of common eigenvectors.
* `AbelianQKZ.ae_eq_of_isSolution`: uniqueness of the solution.
-/

open Filter Function MeasureTheory Module PiTensorProduct Topology TensorProduct

noncomputable section

namespace FurtherNotions.AbelianQKZ

section Weights

variable {ι K α : Type*} [DecidableEq ι] [Finite ι] [Field K] {V : ι → Type*}
  [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]

/-- The span of the tensors of common eigenvectors of given eigenvalues. -/
def weightTensors (h : ∀ k, α → End K (V k)) (μ : ι → α → K) : Submodule K (⨂[K] k, V k) :=
  Submodule.span K {t | ∃ v : ∀ k, V k, (∀ k a, h k a (v k) = μ k a • v k) ∧ tprod K v = t}

omit [DecidableEq ι] in
/-- If the common eigenvectors of the systems of eigenvalues `w χ` span every factor, their tensors
span the product. -/
theorem iSup_weightTensors {β : Type*} {h : ∀ k, α → End K (V k)} (w : β → α → K)
    (htop : ∀ k, ⨆ χ, ⨅ a, (h k a).eigenspace (w χ a) = ⊤) :
    ⨆ μ : ι → β, weightTensors h (fun k => w (μ k)) = ⊤ := by
  let g : ∀ ⦃k⦄, {p : β × V k // ∀ a, h k a p.2 = w p.1 a • p.2} → V k := fun _ p => p.1.2
  have hg : ∀ k, Submodule.span K (Set.range (@g k)) = ⊤ := by
    intro k
    rw [eq_top_iff, ← htop k, iSup_le_iff]
    intro χ x hx
    simp only [Submodule.mem_iInf, End.mem_eigenspace_iff] at hx
    exact Submodule.subset_span ⟨⟨(χ, x), hx⟩, rfl⟩
  rw [eq_top_iff, ← submodule_span_eq_top hg, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  exact Submodule.mem_iSup_of_mem (fun k => (p k).1.1)
    (Submodule.subset_span ⟨fun k => (p k).1.2, fun k => (p k).2, rfl⟩)

/-- A common eigenvector of operators on the single factors is a sum of tensors of common
eigenvectors. -/
theorem mem_weightTensors_of_forall_slot {h : ∀ k, α → End K (V k)}
    (hc : ∀ k a b, Commute (h k a) (h k b))
    (htop : ∀ k, ⨆ χ : α → K, ⨅ a, (h k a).eigenspace (χ a) = ⊤) {μ : ι → α → K}
    {x : ⨂[K] k, V k} (hx : ∀ k a, slot k (h k a) x = μ k a • x) : x ∈ weightTensors h μ := by
  let f : ι × α → End K (⨂[K] k, V k) := fun p => slot p.1 (h p.1 p.2)
  have hf : ∀ p q, Commute (f p) (f q) := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      exact (hc i a b).map (slot i)
    · exact commute_slot hij _ _
  have hind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun p q φ =>
    End.mapsTo_maxGenEigenspace_of_comm (hf q p) φ
  have hle : ∀ ν : ι → α → K, weightTensors h ν ≤
      ⨅ p, (f p).maxGenEigenspace (uncurry ν p) := by
    intro ν
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    refine Submodule.mem_iInf _ |>.2 fun p => ?_
    refine End.genEigenspace_le_maximal _ _ 1 (End.mem_eigenspace_iff.2 ?_)
    simp only [f, slot_tprod, hv, MultilinearMap.map_update_smul, update_eq_self, uncurry_def]
  have hx' : x ∈ weightTensors h μ ⊔ ⨆ (ν) (_ : ν ≠ μ), weightTensors h ν := by
    rw [← iSup_split_single, show ⨆ ν, weightTensors h ν = ⊤ from iSup_weightTensors id htop]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
  suffices hz0 : z = 0 by rwa [hz0, add_zero]
  refine Submodule.disjoint_def.1 (hind (uncurry μ)) z ?_ ?_
  · have hxμ : y + z ∈ ⨅ p, (f p).maxGenEigenspace (uncurry μ p) :=
      Submodule.mem_iInf _ |>.2 fun p => End.genEigenspace_le_maximal _ _ 1
        (End.mem_eigenspace_iff.2 (hx p.1 p.2))
    simpa using Submodule.sub_mem _ hxμ (hle μ hy)
  · refine (iSup₂_le fun ν hν => ?_ : (⨆ (ν) (_ : ν ≠ μ), weightTensors h ν) ≤ _) hz
    exact (hle ν).trans (le_iSup₂_of_le (uncurry ν) (fun e => hν (uncurry_injective e)) le_rfl)

/-- What commutes with the operators on the single factors preserves the spans of the tensors of
common eigenvectors. -/
theorem apply_mem_weightTensors {h : ∀ k, α → End K (V k)} (hc : ∀ k a b, Commute (h k a) (h k b))
    (htop : ∀ k, ⨆ χ : α → K, ⨅ a, (h k a).eigenspace (χ a) = ⊤) {μ : ι → α → K}
    {T : End K (⨂[K] k, V k)} (hT : ∀ k a, Commute T (slot k (h k a))) {x : ⨂[K] k, V k}
    (hx : x ∈ weightTensors h μ) : T x ∈ weightTensors h μ := by
  refine mem_weightTensors_of_forall_slot hc htop fun k a => ?_
  have hxk : slot k (h k a) x = μ k a • x := by
    refine (Submodule.span_le.2 ?_ : weightTensors h μ ≤
      (slot k (h k a)).eigenspace (μ k a)) hx |> End.mem_eigenspace_iff.1
    rintro _ ⟨v, hv, rfl⟩
    refine End.mem_eigenspace_iff.2 ?_
    rw [slot_tprod, hv, MultilinearMap.map_update_smul, update_eq_self]
  rw [← End.mul_apply, ← (hT k a).eq, End.mul_apply, hxk, map_smul]

omit [DecidableEq ι] [Finite ι] in
/-- Scalar asymptotics of operators on tensors of common eigenvectors hold on their span. -/
theorem tendsto_apply_of_mem_weightTensors {V : ι → Type*} [∀ k, AddCommGroup (V k)]
    [∀ k, Module ℂ (V k)] {h : ∀ k, α → End ℂ (V k)} {μ : ι → α → ℂ} {β : Type*} {l : Filter β}
    {T : β → End ℂ (⨂[ℂ] k, V k)} {c : β → ℂ}
    (hT : ∀ v : ∀ k, V k, (∀ k a, h k a (v k) = μ k a • v k) → ∀ φ : Dual ℂ (⨂[ℂ] k, V k),
      Tendsto (fun b => c b * φ (T b (tprod ℂ v))) l (𝓝 (φ (tprod ℂ v))))
    {x : ⨂[ℂ] k, V k} (hx : x ∈ weightTensors h μ) (φ : Dual ℂ (⨂[ℂ] k, V k)) :
    Tendsto (fun b => c b * φ (T b x)) l (𝓝 (φ x)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact hT v hv φ
  | zero => simpa using tendsto_const_nhds
  | add x y _ _ hx hy => simpa only [map_add, mul_add] using hx.add hy
  | smul a x _ hx => simpa only [map_smul, smul_eq_mul, mul_left_comm] using hx.const_mul a

end Weights

section Solutions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℂ E]

omit [DecidableEq ι] in
/-- What holds almost everywhere holds almost everywhere at all translates by vectors of natural
numbers. -/
theorem ae_forall_translate {P : (ι → ℂ) → Prop} (hP : ∀ᵐ s, P s) :
    ∀ᵐ s, ∀ m : ι → ℕ, P (s + fun i => (m i : ℂ)) :=
  ae_all_iff.2 fun _ => (measurePreserving_add_right volume _).quasiMeasurePreserving.ae hP

/-- Two solutions of the same equations are moved by the same operators. -/
theorem ae_exists_mul {A : ι → (ι → ℂ) → End ℂ E} {Φ Ψ : (ι → ℂ) → End ℂ E}
    (hΦ : ∀ i, ∀ᵐ s, Φ (s + Pi.single i 1) = A i s * Φ s)
    (hΨ : ∀ i, ∀ᵐ s, Ψ (s + Pi.single i 1) = A i s * Ψ s) :
    ∀ᵐ s, ∀ m : ι → ℕ, ∃ B : End ℂ E, Φ (s + fun i => (m i : ℂ)) = B * Φ s ∧
      Ψ (s + fun i => (m i : ℂ)) = B * Ψ s := by
  filter_upwards [ae_forall_translate (ae_all_iff.2 hΦ),
    ae_forall_translate (ae_all_iff.2 hΨ)] with s hΦ hΨ m
  induction hN : ∑ i, m i generalizing m with
  | zero =>
    obtain rfl : m = 0 := funext fun i => by
      simpa using (Finset.sum_eq_zero_iff.1 hN) i (Finset.mem_univ i)
    exact ⟨1, by simp [← Pi.zero_def]⟩
  | succ N ih =>
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h
      simp [h] at hN
    have hm : m = update m i (m i - 1) + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
      · simp [hj]
    set m' := update m i (m i - 1)
    obtain ⟨B, h₁, h₂⟩ := ih m' (by
      have := congrArg (fun v : ι → ℕ => ∑ j, v j) hm
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', hN,
        Finset.mem_univ, if_true] at this
      omega)
    have e : (s + fun j => (m j : ℂ)) = (s + fun j => (m' j : ℂ)) + Pi.single i 1 := by
      rw [add_assoc]
      congr 1
      funext j
      rw [hm]
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    exact ⟨A i (s + fun j => (m' j : ℂ)) * B, by rw [e, hΦ, h₁, mul_assoc],
      by rw [e, hΨ, h₂, mul_assoc]⟩

/-- **Uniqueness of canonical solutions.** Two solutions of the same difference equations agree
almost everywhere if they are invertible in a zone that the translates of every point enter, and
their inverses have the same asymptotics there, given by a number on each of some subspaces that
span. -/
theorem ae_eq_of_isSolution [FiniteDimensional ℂ E] {A : ι → (ι → ℂ) → End ℂ E}
    {Φ Ψ : (ι → ℂ) → End ℂ E} (hΦ : ∀ i, ∀ᵐ s, Φ (s + Pi.single i 1) = A i s * Φ s)
    (hΨ : ∀ i, ∀ᵐ s, Ψ (s + Pi.single i 1) = A i s * Ψ s) {F : Filter (ι → ℂ)} (m : ι → ℕ)
    (hm : ∀ s : ι → ℂ, Tendsto (fun N : ℕ => s + fun i => ((N * m i : ℕ) : ℂ)) atTop F)
    (hΦu : ∀ᶠ s in F, IsUnit (Φ s)) (hΨu : ∀ᶠ s in F, IsUnit (Ψ s))
    {κ : Type*} {W : κ → Submodule ℂ E} (hW : ⨆ k, W k = ⊤) (c : κ → (ι → ℂ) → ℂ)
    (hΦc : ∀ k, ∀ w ∈ W k, ∀ φ : Dual ℂ E,
      Tendsto (fun s => c k s * φ (Ring.inverse (Φ s) w)) F (𝓝 (φ w)))
    (hΨc : ∀ k, ∀ w ∈ W k, ∀ φ : Dual ℂ E,
      Tendsto (fun s => c k s * φ (Ring.inverse (Ψ s) w)) F (𝓝 (φ w))) :
    Φ =ᵐ[volume] Ψ := by
  filter_upwards [ae_exists_mul hΦ hΨ] with s hB
  choose B hB₁ hB₂ using fun N : ℕ => hB fun i => N * m i
  suffices h : ∀ k, W k ≤ LinearMap.eqLocus (Φ s) (Ψ s) by
    have := hW ▸ iSup_le h
    exact LinearMap.ext fun x => this (Submodule.mem_top (x := x))
  refine fun k w hw => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  -- far in the zone both inverses, moved back to `s`, take `w` to the same vector
  refine tendsto_nhds_unique ((hΦc k w hw (φ ∘ₗ Φ s)).comp (hm s))
    (((hΨc k w hw (φ ∘ₗ Ψ s)).comp (hm s)).congr' ?_)
  filter_upwards [(hm s).eventually hΦu, (hm s).eventually hΨu] with N hu hu'
  have e₁ := LinearMap.congr_fun (Ring.mul_inverse_cancel _ hu) w
  have e₂ := LinearMap.congr_fun (Ring.mul_inverse_cancel _ hu') w
  rw [hB₁, mul_assoc, ← hB₁] at e₁
  rw [hB₂, mul_assoc, ← hB₂] at e₂
  have hsurj : Surjective (B N) := fun y => by
    obtain ⟨x, hx⟩ := ((End.isUnit_iff _).1 hu).2 y
    exact ⟨Φ s x, by rw [← hx, hB₁, End.mul_apply]⟩
  have := LinearMap.injective_iff_surjective.2 hsurj (e₂.trans e₁.symm)
  exact congrArg (fun x => c k _ * φ x) this

end Solutions

end FurtherNotions.AbelianQKZ
