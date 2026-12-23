/-
Borders of linear maps which are read by operators between Banach spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FurtherProofs.SingularSigns.Borders
import Canon.Lemmas.FurtherProofs.SingularSigns.Framings

/-!
# Borders whose functions are not bounded

A border of a linear map on good sections may use functions which are not continuous on the natural
Banach spaces, for example evaluations at points.  An operator reads such a border if it has the
vectors of the border, and its last components are the functions of the border on solutions, up to a
map of positive determinant.  So signs of invertible operators are signs of these borders.

## Main definitions

* `FloerAnalysis.Orientation.Realisation.boundedForms`: the functions which are bounded.
* `FloerAnalysis.Orientation.Realisation.Reads`: operators which read a border.
* `FloerAnalysis.Orientation.Realisation.HasReadSign`: the sign of a border.

## Main results

* `FloerAnalysis.Orientation.Realisation.Reads.isFraming`,
  `FloerAnalysis.Orientation.Realisation.Realises.exists_reads`: framings and operators.
* `FloerAnalysis.Orientation.Realisation.Reads.relSign_eq`: **the relative sign.**
-/

open Set SingularInstanton
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.InstantonKnot (BorderFunction Orients)

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 Q₁ : Set (U → ℝ)} {D : U → T} {f g b : Border U T}

private theorem isFraming_univ (hb : b.IsFraming D U0 T0 Q₁) : b.IsFraming D U0 T0 univ :=
  ⟨hb.1, fun _ => trivial, hb.2.2⟩

/-- The relative sign of two borders with the same vectors, if on the solutions without right-hand
side the functions of the first one are a linear map of those of the second one. -/
theorem relSign_eq_sign_lastMap (hD : IsLinearMap ℝ fun u : U0 => D u) {Q : U → Fin b.n → ℝ}
    {M : Matrix (Fin b.n) (Fin b.m) ℝ} {A : (Fin b.n → ℝ) →L[ℝ] Fin b.n → ℝ}
    (hf : b.IsFraming D U0 T0 Q₁)
    (hg : Border.IsFraming (⟨b.m, b.n, b.ψ, Q, M⟩ : Border U T) D U0 T0 Q₁)
    (h : ∀ (u : U0) (p : Fin b.m → ℝ), D u + ∑ j, p j • b.ψ j = 0 →
      b.Q u + b.M.mulVec p = A (Q u + M.mulVec p)) :
    relSign D (U0 : Set U) T0 Q₁ b ⟨b.m, b.n, b.ψ, Q, M⟩ = SignType.sign A.det := by
  have hQ : Q 0 = 0 := hg.Q_zero U0.zero_mem
  have hQ' : b.Q 0 = 0 := hf.Q_zero U0.zero_mem
  have hs : ∀ y : Fin b.n → ℝ, ∃! x : U × (Fin b.m → ℝ), x.1 ∈ (U0 : Set U) ∧
      Border.extend D b.ψ Q M x = (0, y) := hg.2.2.2.2 0 T0.zero_mem
  have h0 : Border.solve D (U0 : Set U) b.ψ Q M (0, 0) = 0 := Border.solve_eq (hs 0)
    ⟨U0.zero_mem, by simp [Border.extend, show D 0 = 0 from hD.map_zero, hQ]⟩
  let x : Fin b.n → U × (Fin b.m → ℝ) := fun i =>
    Border.solve D (U0 : Set U) b.ψ Q M (0, Pi.single i 1)
  have hx : ∀ i, b.Q (x i).1 - Q (x i).1 + (b.M - M).mulVec (x i).2 =
      A (Pi.single i 1) - Pi.single i 1 := fun i => by
    obtain ⟨h1, h2⟩ := Border.solve_spec (hs (Pi.single i 1)).exists
    rw [Matrix.sub_mulVec, sub_add_sub_comm]
    exact (congrArg (· - _) (h ⟨_, h1⟩ _ (congrArg Prod.fst h2))).trans
      (congrArg (fun y => A y - y) (congrArg Prod.snd h2))
  refine (relSign_eq_sign_compMatrix hD (ψ := b.ψ) (Q := b.Q) (M := b.M) hf hg).trans ?_
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    show Border.compMatrix D (U0 : Set U) b.ψ b.ψ b.Q Q b.M M =
      Matrix.fromBlocks 1 (.of fun j i => (x i).2 j) 0 (LinearMap.toMatrix' A.toLinearMap) from ?_,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  ext l k
  rcases k with j | i
  · rcases l with l | l <;> simp [Border.compMatrix, h0, hQ, hQ', Matrix.one_apply]
  · rcases l with l | l
    · simp [Border.compMatrix, x]
    · have h1 := congrFun (hx i) l
      simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
        LinearMap.toMatrix'_apply, Matrix.one_apply, Sum.inr.injEq, x] at h1 ⊢
      rw [h1]
      simp [Pi.single_apply]

namespace Realisation

/-- The functions on the good unknowns which are bounded in the norm of `W`. -/
def boundedForms (emb : U0 →ₗ[ℝ] W) : Set (U → ℝ) :=
  {q | ∃ ℓ : W →L[ℝ] ℝ, ∀ u : U0, q u = ℓ (emb u)}

/-- Linear maps to finitely many numbers are functions on all of `U`. -/
private theorem exists_boundedForms (emb : U0 →ₗ[ℝ] W) {n : ℕ} (ℓ : W →L[ℝ] Fin n → ℝ) :
    ∃ Q : U →ₗ[ℝ] Fin n → ℝ, (∀ u : U0, Q u = ℓ (emb u)) ∧
      ∀ i, (fun u => Q u i) ∈ boundedForms emb := by
  obtain ⟨Q, hQ⟩ := LinearMap.exists_extend (ℓ.toLinearMap ∘ₗ emb)
  have h1 : ∀ u : U0, Q u = ℓ (emb u) := LinearMap.congr_fun hQ
  exact ⟨Q, h1, fun i => ⟨(ContinuousLinearMap.proj i).comp ℓ, fun u => congrFun (h1 u) i⟩⟩

/-- Bounded functions separate the unknowns. -/
theorem eq_zero_of_boundedForms {emb : U0 →ₗ[ℝ] W} (h : Function.Injective emb) {u : U0}
    (hu : ∀ q ∈ boundedForms emb, q u = 0) : u = 0 := by
  refine (map_eq_zero_iff emb h).1 (not_not.1 fun h1 => ?_)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) h1
  obtain ⟨Q, hQ, hQ'⟩ := exists_boundedForms emb (n := 1) (.pi fun _ => ℓ)
  exact hℓ ((congrFun (hQ u) 0).symm.trans (hu _ (hQ' 0)))

variable (R : Realisation U0 T0 Q0 W E)

/-- The same Banach spaces with all bounded functions. -/
private def bounded : Realisation U0 T0 (boundedForms R.emb) W E where
  emb := R.emb
  tgt := R.tgt
  emb_injective := R.emb_injective
  tgt_injective := R.tgt_injective
  denseRange_tgt := R.denseRange_tgt
  exists_form _ hq := hq
  forms_separate _ hu := eq_zero_of_boundedForms R.emb_injective hu

/-- The first component of the operator `S` is `L` with the good vectors `ψ`. -/
structure HasVectors (L : W →L[ℝ] E) {m n : ℕ} (ψ : Fin m → T)
    (S : W × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ)) : Prop where
  mem (j : Fin m) : ψ j ∈ T0
  fst_eq (x : W) (p : Fin m → ℝ) : (S (x, p)).1 = L x + ∑ j, p j • R.tgt ⟨ψ j, mem j⟩

/-- The operator `S` reads the border `b`: it is invertible and has the vectors of the border, and
on the solutions without right-hand side the functions of the border are its last components up to a
linear map of positive determinant. -/
structure Reads (L : W →L[ℝ] E) (b : Border U T)
    (S : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)) : Prop extends R.HasVectors L b.ψ S where
  isInvertible : S.IsInvertible
  exists_lastMap : ∃ A : (Fin b.n → ℝ) →L[ℝ] Fin b.n → ℝ, 0 < A.det ∧
    ∀ (u : U0) (p : Fin b.m → ℝ) (y : Fin b.n → ℝ), S (R.emb u, p) = (0, y) →
      b.Q u + b.M.mulVec p = A y

/-- Some operator which reads the border `b` has the sign `s`. -/
def HasReadSign (L : W →L[ℝ] E) (σ : BorderFunction W E) (b : Border U T) (s : ℤ) : Prop :=
  ∃ S : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ), R.Reads L b S ∧ σ S = s

variable {R} {L : W →L[ℝ] E} {σ : BorderFunction W E} {s s₀ s₁ : ℤ} {𝒟 : Set (W →L[ℝ] E)}

section Vectors

variable {m n : ℕ} {ψ : Fin m → T} {S : W × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ)}

open FurtherProofs.InstantonKnot in
theorem HasVectors.corner_eq (h : R.HasVectors L ψ S) : corner S = L :=
  ContinuousLinearMap.ext fun x => by
    rw [corner_apply, h.fst_eq]
    simp

/-- The equations of good unknowns. -/
theorem HasVectors.fst_eq_iff (h : R.HasVectors L ψ S) (hD : R.Realises D L) (u : U0)
    (p : Fin m → ℝ) (f : T0) : (S (R.emb u, p)).1 = R.tgt f ↔ D u + ∑ j, p j • ψ j = f := by
  have h1 : (S (R.emb u, p)).1 = R.tgt (hD.toLinearMap u + ∑ j, p j • ⟨ψ j, h.mem j⟩) := by
    simp only [h.fst_eq, map_add, map_sum, map_smul, hD.tgt_toLinearMap]
  rw [h1, R.tgt_injective.eq_iff, Subtype.ext_iff]
  exact iff_of_eq (congrArg (· = (f : T)) (congrArg (D u + ·) (by simp)))

/-- Solutions with good right-hand side are good. -/
theorem HasVectors.exists_good (h : R.HasVectors L ψ S) (hD : R.Realises D L) {x : W}
    {p : Fin m → ℝ} {f : T0} (hx : (S (x, p)).1 = R.tgt f) :
    ∃ u : U0, R.emb u = x ∧ D u + ∑ j, p j • ψ j = f := by
  obtain ⟨u, rfl⟩ := hD.regular x (f - ∑ j, p j • ⟨ψ j, h.mem j⟩) (by
    simp only [map_sub, map_sum, map_smul]
    exact eq_sub_of_add_eq ((h.fst_eq x p).symm.trans hx))
  exact ⟨u, rfl, (h.fst_eq_iff hD u p f).1 hx⟩

/-- Functions on the solutions without right-hand side are linear in the last components. -/
theorem HasVectors.exists_lastMap (h : R.HasVectors L ψ S) (hD : R.Realises D L)
    (hS : S.IsInvertible) {Q : U → Fin n → ℝ} (hQ : IsLinearMap ℝ fun u : U0 => Q u)
    (M : Matrix (Fin n) (Fin m) ℝ) : ∃ A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ,
      ∀ (u : U0) (p : Fin m → ℝ) (y : Fin n → ℝ), S (R.emb u, p) = (0, y) →
        Q u + M.mulVec p = A y := by
  have h1 : ∀ y : Fin n → ℝ, ∃ x : U0 × (Fin m → ℝ), S (R.emb x.1, x.2) = (0, y) := fun y => by
    obtain ⟨x, hx⟩ := hS.surjective (0, y)
    obtain ⟨u, hu, -⟩ := h.exists_good hD (x := x.1) (p := x.2) (f := 0)
      ((congrArg Prod.fst hx).trans (map_zero _).symm)
    exact ⟨(u, x.2), by rw [hu, hx]⟩
  choose x hx using h1
  have h2 : ∀ (z : U0 × (Fin m → ℝ)) (y : Fin n → ℝ), S (R.emb z.1, z.2) = (0, y) → z = x y :=
    fun z y hz => by
      obtain ⟨h3, h4⟩ := Prod.mk.inj (hS.injective (hz.trans (hx y).symm))
      exact Prod.ext (R.emb_injective h3) h4
  let l : (Fin n → ℝ) →ₗ[ℝ] U0 × (Fin m → ℝ) :=
    { toFun := x
      map_add' := fun y z => (h2 (x y + x z) _ (by
        rw [Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk, map_add, hx, hx, Prod.mk_add_mk,
          add_zero])).symm
      map_smul' := fun c y => (h2 (c • x y) _ (by
        rw [Prod.smul_fst, Prod.smul_snd, map_smul, ← Prod.smul_mk, map_smul, hx, Prod.smul_mk,
          smul_zero])).symm }
  refine ⟨LinearMap.toContinuousLinearMap ((hQ.mk' _).coprod M.mulVecLin ∘ₗ l), fun u p y hu => ?_⟩
  exact congrArg (fun z : U0 × (Fin m → ℝ) => Q z.1 + M.mulVec z.2) (h2 (u, p) y hu)

end Vectors

variable {S : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)}

private theorem Realises.bounded (hD : R.Realises D L) : R.bounded.Realises D L :=
  ⟨hD.isLinearMap, hD.mapsTo, hD.comm, hD.regular⟩

/-- Operators which are extended by a border read it. -/
theorem IsExtension.reads (h : R.IsExtension L b S) (hS : S.IsInvertible) : R.Reads L b S :=
  ⟨⟨h.mem, h.fst_eq⟩, hS, .id ℝ _, by simp [ContinuousLinearMap.det], fun u p _ hu =>
    (h.snd_eq u p).symm.trans (congrArg Prod.snd hu)⟩

theorem HasSign.hasReadSign (h : R.HasSign L σ b s) : R.HasReadSign L σ b s := by
  obtain ⟨S, h, hS, rfl⟩ := h
  exact ⟨S, h.reads hS, rfl⟩

/-- **A border is a framing** if an operator reads it. -/
theorem Reads.isFraming (h : R.Reads L b S) (hD : R.Realises D L)
    (hQ₁ : ∀ q ∈ Q₁, IsLinearMap ℝ fun u : U0 => q u) (hb : ∀ i, (fun u => b.Q u i) ∈ Q₁) :
    b.IsFraming D U0 T0 Q₁ := by
  obtain ⟨A, hA, hAQ⟩ := h.exists_lastMap
  let B := A.toContinuousLinearEquivOfDetNeZero hA.ne'
  have hQ : IsLinearMap ℝ fun u : U0 => b.Q u :=
    ⟨fun u v => funext fun i => (hQ₁ _ (hb i)).map_add u v,
      fun c u => funext fun i => (hQ₁ _ (hb i)).map_smul c u⟩
  refine ⟨h.mem, hb, fun u hu v hv => hQ.map_add ⟨u, hu⟩ ⟨v, hv⟩,
    fun c u hu => hQ.map_smul c ⟨u, hu⟩, fun f hf y => ?_⟩
  obtain ⟨⟨w, q⟩, hw⟩ := h.isInvertible.surjective (R.tgt ⟨f, hf⟩, 0)
  obtain ⟨v, rfl, -⟩ := h.exists_good hD (congrArg Prod.fst hw)
  -- the last components of a solution with right-hand side `f`
  have key : ∀ (u : U0) (p : Fin b.m → ℝ), D u + ∑ j, p j • b.ψ j = f →
      b.Q u + b.M.mulVec p = A (S (R.emb u, p)).2 + (b.Q v + b.M.mulVec q) := fun u p hu => by
    have h1 := hAQ (u - v) (p - q) (S (R.emb u, p)).2 (by
      rw [map_sub, ← Prod.mk_sub_mk, map_sub, hw]
      exact Prod.ext (sub_eq_zero.2 ((h.fst_eq_iff hD u p ⟨f, hf⟩).2 hu)) (sub_zero _))
    have h2 : b.Q ((u - v : U0) : U) = b.Q u - b.Q v := hQ.map_sub u v
    rwa [h2, Matrix.mulVec_sub, sub_add_sub_comm, sub_eq_iff_eq_add] at h1
  obtain ⟨⟨x, p⟩, hx⟩ := h.isInvertible.surjective
    (R.tgt ⟨f, hf⟩, B.symm (y - (b.Q v + b.M.mulVec q)))
  obtain ⟨u, rfl, hu⟩ := h.exists_good hD (congrArg Prod.fst hx)
  refine ⟨((u : U), p), ⟨u.2, Prod.ext hu ?_⟩, fun z hz => ?_⟩
  · refine (key u p hu).trans ?_
    rw [hx]
    exact (congrArg (· + _) (B.apply_symm_apply _)).trans (sub_add_cancel _ _)
  · have h1 := congrArg Prod.fst hz.2
    have h2 := hx.trans (Prod.ext ((h.fst_eq_iff hD ⟨z.1, hz.1⟩ z.2 ⟨f, hf⟩).2 h1)
      (B.eq_symm_apply.2 (eq_sub_of_add_eq ((key ⟨z.1, hz.1⟩ z.2 h1).symm.trans
        (congrArg Prod.snd hz.2))))).symm
    obtain ⟨h3, h4⟩ := Prod.mk.inj (h.isInvertible.injective h2)
    exact Prod.ext (congrArg Subtype.val (R.emb_injective h3)).symm h4.symm

/-- **Framings exist** if the functions separate the unknowns. -/
theorem Realises.exists_isFraming (hD : R.Realises D L) (hL : IsFredholm L)
    (hQ₁ : ∀ q ∈ Q₁, IsLinearMap ℝ fun u : U0 => q u) (hs : ∀ u : U0, (∀ q ∈ Q₁, q u = 0) → u = 0) :
    ∃ b : Border U T, b.IsFraming D U0 T0 Q₁ ∧ (Function.Surjective L → b.m = 0) := by
  obtain ⟨b, hb, -, h⟩ := hD.exists_isFraming_of_dense hL (Ψ := univ)
    (R.denseRange_tgt.mono (by rintro _ ⟨f, rfl⟩; exact ⟨f, trivial, rfl⟩)) hQ₁ hs
  exact ⟨b, hb, h⟩

variable [CompleteSpace W] [CompleteSpace E]

/-- **Framings are read** by operators whose last components are the functions of the border on the
solutions with given further right-hand sides. -/
theorem Realises.exists_reads (hD : R.Realises D L) (hL : IsFredholm L)
    (hb : b.IsFraming D U0 T0 Q₁) (V : Submodule ℝ T0) [FiniteDimensional ℝ V] :
    ∃ S : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ), R.Reads L b S ∧
      ∀ (u : U0) (f : T0) (p : Fin b.m → ℝ), f ∈ V → D u = f →
        (S (R.emb u, p)).2 = b.Q u + b.M.mulVec p := by
  have := hD.finiteDimensional_ker hL
  let ψ : Fin b.m → T0 := fun j => ⟨b.ψ j, hb.1 j⟩
  have := FiniteDimensional.span_of_finite ℝ (finite_range ψ)
  have hQ : IsLinearMap ℝ fun u : U0 => b.Q u :=
    ⟨fun u v => hb.2.2.1 u u.2 v v.2, fun c u => hb.2.2.2.1 c u u.2⟩
  -- bounded functions which are those of the border on the solutions in question
  let K := (V ⊔ .span ℝ (range ψ)).comap hD.toLinearMap
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : W →L[ℝ] Fin b.n → ℝ, ∀ u ∈ K, ℓ (R.emb u) = b.Q u := by
    let e := LinearEquiv.ofInjective (R.emb ∘ₗ K.subtype) (R.emb_injective.comp K.subtype_injective)
    obtain ⟨ℓ, hℓ⟩ := ContinuousLinearMap.exist_extension_of_finiteDimensional_range
      (LinearMap.toContinuousLinearMap (hQ.mk' _ ∘ₗ K.subtype ∘ₗ e.symm.toLinearMap))
    refine ⟨ℓ, fun u hu => (DFunLike.congr_fun hℓ (e ⟨u, hu⟩)).symm.trans ?_⟩
    exact congrArg (fun v : K => b.Q v) (e.symm_apply_apply ⟨u, hu⟩)
  obtain ⟨Q, hQℓ, hQ'⟩ := exists_boundedForms R.emb ℓ
  have hK : ∀ (u : U0) (p : Fin b.m → ℝ), D u + ∑ j, p j • b.ψ j = 0 → Q u = b.Q u :=
    fun u p hu => (hQℓ u).trans (hℓ u (Submodule.mem_comap.2 (by
      have h1 : hD.toLinearMap u = -∑ j, p j • ψ j := Subtype.ext
        ((eq_neg_of_add_eq_zero_left hu).trans (by simp [ψ]))
      rw [h1]
      exact neg_mem (Submodule.mem_sup_right (sum_mem fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, rfl⟩))))))
  let b' : Border U T := ⟨b.m, b.n, b.ψ, Q, b.M⟩
  have h1 := isExtension_bordered (R := R.bounded) (b := b') hb.1
    (ℓ := fun i => (ContinuousLinearMap.proj i).comp ℓ) (fun i u => congrFun (hQℓ u) i) L
  have h2 : b'.IsFraming D U0 T0 univ := FarFloer.Taubes.isFraming_of_injective hD.isLinearMap
    (isFraming_univ hb) rfl hb.1 (fun _ => trivial) (fun u _ v _ => Q.map_add u v)
    (fun c u _ => Q.map_smul c u) fun x hx hx0 => by
      have h3 : D x.1 + ∑ j, x.2 j • b.ψ j = 0 := congrArg Prod.fst hx0
      refine (hb.2.2.2.2 0 T0.zero_mem 0).unique ⟨hx, Prod.ext h3 ?_⟩ ⟨U0.zero_mem, ?_⟩
      · exact (congrArg (· + b.M.mulVec x.2) (hK ⟨x.1, hx⟩ x.2 h3).symm).trans
          (congrArg Prod.snd hx0)
      · simp [Border.extend, show D 0 = 0 from hD.isLinearMap.map_zero,
          show b.Q 0 = 0 from hQ.map_zero]
  have h3 := h1.isInvertible hD.bounded hL ⟨h2.1, hQ', h2.2.2⟩
  have h4 : R.HasVectors L b.ψ _ := ⟨hb.1, h1.fst_eq⟩
  refine ⟨_, ⟨h4, h3, .id ℝ _, by simp [ContinuousLinearMap.det], fun u p y hu => ?_⟩,
    fun u f p hf hu => (h1.snd_eq u p).trans
      (congrArg (· + b.M.mulVec p) ((hQℓ u).trans (hℓ u ?_)))⟩
  · rw [← hK u p ((h4.fst_eq_iff hD u p 0).1 ((congrArg Prod.fst hu).trans (map_zero _).symm))]
    exact (h1.snd_eq u p).symm.trans (congrArg Prod.snd hu)
  · obtain rfl : hD.toLinearMap u = f := Subtype.ext hu
    exact Submodule.mem_sup_left hf

omit [CompleteSpace W] [CompleteSpace E] in
/-- An operator which reads a framing is an extension by a framing with bounded functions and the
same orientation. -/
private theorem Reads.exists_isExtension (h : R.Reads L b S) (hD : R.Realises D L)
    (hb : b.IsFraming D U0 T0 Q₁) : ∃ (Q : U → Fin b.n → ℝ) (M : Matrix (Fin b.n) (Fin b.m) ℝ),
      (∀ i, (fun u => Q u i) ∈ boundedForms R.emb) ∧
        R.bounded.IsExtension L ⟨b.m, b.n, b.ψ, Q, M⟩ S ∧
          Border.IsFraming (⟨b.m, b.n, b.ψ, Q, M⟩ : Border U T) D U0 T0 univ ∧
            relSign D U0 T0 univ b ⟨b.m, b.n, b.ψ, Q, M⟩ = 1 := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_boundedForms R.emb (.snd ℝ E _ ∘L S ∘L .inl ℝ W _)
  let b' : Border U T :=
    ⟨b.m, b.n, b.ψ, Q, LinearMap.toMatrix' (.snd ℝ E _ ∘ₗ S.toLinearMap ∘ₗ .inr ℝ W _)⟩
  have h1 : R.bounded.IsExtension L b' S := ⟨h.mem, h.fst_eq, fun u p => by
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hQ u) (LinearMap.toMatrix'_mulVec _ p)).symm
    change (S (R.emb u, p)).2 = (S (R.emb u, 0)).2 + (S (0, p)).2
    rw [← Prod.snd_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]⟩
  have h2 : b'.IsFraming D U0 T0 (boundedForms R.emb) := (h1.reads h.isInvertible).isFraming
    hD.bounded (fun q hq => isLinearMap_form R.bounded hq) hQ'
  obtain ⟨A, hA, hAQ⟩ := h.exists_lastMap
  refine ⟨_, _, hQ', h1, isFraming_univ h2, (relSign_eq_sign_lastMap hD.isLinearMap
    (isFraming_univ hb) (isFraming_univ h2) fun u p hu => hAQ u p _
      (Prod.ext (((h.fst_eq_iff hD u p 0).2 hu).trans (map_zero _)) (h1.snd_eq u p))).trans ?_⟩
  rw [sign_pos hA]
  rfl

open FurtherProofs.InstantonKnot in
/-- **The relative sign of two borders** is that of operators which read them. -/
theorem Reads.relSign_eq {S : W × (Fin f.m → ℝ) →L[ℝ] E × (Fin f.n → ℝ)}
    {S' : W × (Fin g.m → ℝ) →L[ℝ] E × (Fin g.n → ℝ)} (hS : R.Reads L f S) (hS' : R.Reads L g S')
    (hD : R.Realises D L) (hf : f.IsFraming D U0 T0 Q₁) (hg : g.IsFraming D U0 T0 Q₁) :
    relSign D U0 T0 Q₁ f g = sign S S' := by
  obtain ⟨Q, M, hQ, h, hf', e1⟩ := hS.exists_isExtension hD hf
  obtain ⟨Q', M', hQ', h', hg', e2⟩ := hS'.exists_isExtension hD hg
  rw [FarFloer.Taubes.relSign_eq_univ hf hg, ← relSign_trans hD.isLinearMap (isFraming_univ hf) hf'
    (isFraming_univ hg), ← relSign_trans hD.isLinearMap hf' hg' (isFraming_univ hg), e1, one_mul,
    (relSign_comm hD.isLinearMap).trans e2, mul_one,
    ← h.relSign_eq h' hS.isInvertible hS'.isInvertible hD.bounded hQ hQ']
  exact (FarFloer.Taubes.relSign_eq_univ ⟨hf'.1, hQ, hf'.2.2⟩ ⟨hg'.1, hQ', hg'.2.2⟩).symm

/-- The relative sign of two borders is the product of their signs. -/
theorem HasReadSign.relSign_eq (hf : R.HasReadSign L σ f s₀) (hg : R.HasReadSign L σ g s₁)
    (hD : R.Realises D L) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟)
    (hQ₁ : ∀ q ∈ Q₁, IsLinearMap ℝ fun u : U0 => q u) (hfQ : ∀ i, (fun u => f.Q u i) ∈ Q₁)
    (hgQ : ∀ i, (fun u => g.Q u i) ∈ Q₁) : relSign D U0 T0 Q₁ f g = s₀ * s₁ := by
  obtain ⟨S, h, rfl⟩ := hf
  obtain ⟨S', h', rfl⟩ := hg
  rw [h.relSign_eq h' hD (h.isFraming hD hQ₁ hfQ) (h'.isFraming hD hQ₁ hgQ),
    hσ.mul_eq_sign (h.corner_eq ▸ hL) (h'.corner_eq ▸ hL) h.isInvertible h'.isInvertible]

/-- All operators which read a border have the same sign. -/
theorem HasReadSign.eq (hs : R.HasReadSign L σ b s) (hs' : R.HasReadSign L σ b s₀)
    (hD : R.Realises D L) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟)
    (hQ₁ : ∀ q ∈ Q₁, IsLinearMap ℝ fun u : U0 => q u) (hb : ∀ i, (fun u => b.Q u i) ∈ Q₁) :
    s = s₀ := by
  obtain ⟨S, h, -⟩ := id hs
  refine Int.eq_of_mul_eq_one ((hs.relSign_eq hs' hD hσ hL hQ₁ hb hb).symm.trans ?_)
  exact relSign_self (h.isFraming hD hQ₁ hb) U0.zero_mem T0.zero_mem hD.isLinearMap.map_zero

/-- **The index** is the number of the functions of a framing minus the number of its vectors. -/
theorem Realises.index_eq (hD : R.Realises D L) (hL : IsFredholm L)
    (hb : b.IsFraming D U0 T0 Q₁) : L.toLinearMap.index = (b.n : ℤ) - b.m := by
  obtain ⟨S, hS, -⟩ := hD.exists_reads hL hb ⊥
  rw [← hS.corner_eq, FurtherProofs.InstantonKnot.index_corner hS.isInvertible,
    Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- An operator is onto if a framing has no vectors. -/
theorem Realises.surjective_of_isFraming (hD : R.Realises D L) (hL : IsFredholm L)
    (hb : b.IsFraming D U0 T0 Q₁) (hm : b.m = 0) : Function.Surjective L := fun f => by
  obtain ⟨S, hS, -⟩ := hD.exists_reads hL hb ⊥
  obtain ⟨x, hx⟩ := hS.isInvertible.surjective (f, 0)
  have : IsEmpty (Fin b.m) := hm ▸ Fin.isEmpty
  exact ⟨x.1, by simpa using (hS.fst_eq x.1 x.2).symm.trans (congrArg Prod.fst hx)⟩

end Realisation

end FloerAnalysis.Orientation
