/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle
import Canon.Lemmas.KTheory.Banach.FiniteVectors
import Canon.Lemmas.KTheory.ThomClass.IsometricCoordinates
import Canon.Lemmas.TangleGeneral.IdempotentRange
import Mathlib.Topology.PartitionOfUnity

/-!
# Equivariant vector bundles are summands of products with representations

Let a compact group `G` act on a compact space `X`, and let `E` be an equivariant vector bundle over
`X`.  Without the action `E` is a summand of a product bundle.  The functions on `E` that are linear
on the fibres then form a complemented subspace of a Banach space, on which `G` acts continuously,
so those in finite-dimensional invariant subspaces are dense.  Finitely many of them embed `E` in
the product with a representation.  For an invariant inner product the orthogonal projections onto
the fibres are equivariant.

## Main definitions

* `KTheory.EquivariantVectorBundle.Splitting`: a bundle as an orthogonal summand of the product with
  a representation.
* `KTheory.EquivariantVectorBundle.Splitting.coproj`: the projections onto the complement.

## Main results

* `KTheory.EquivariantVectorBundle.exists_embedding`: the embedding in a representation.
* `KTheory.EquivariantVectorBundle.nonempty_splitting`: every equivariant vector bundle over a
  compact space is an orthogonal summand of the product with a representation.
-/

noncomputable section

open Bundle Topology

namespace KTheory

section functionals

variable {G X W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Linear maps `D g x` from the fibre over `x` to that over `g • x` of a summand of a product
bundle, the images of the idempotents `D 1 x`, give a representation on the families of functionals
on this product. -/
theorem exists_functionalRepresentation {D : G → X → W →L[ℝ] W}
    (hD : Continuous fun z : G × X => D z.1 z.2)
    (hDD : ∀ g h x, D g (h • x) * D h x = D (g * h) x) :
    ∃ τ : G →* (C(X, W →L[ℝ] ℂ) →L[ℂ] C(X, W →L[ℝ] ℂ)), (∀ a, Continuous fun g => τ g a) ∧
      ∀ g a x, τ g a x = (a (g⁻¹ • x)).comp (D g⁻¹ x) + (a x).comp (1 - D 1 x) := by
  have hc : Continuous fun z : (G × C(X, W →L[ℝ] ℂ)) × X =>
      (z.1.2 (z.1.1⁻¹ • z.2)).comp (D z.1.1⁻¹ z.2) + (z.1.2 z.2).comp (1 - D 1 z.2) := by
    have h1 : Continuous fun z : (G × C(X, W →L[ℝ] ℂ)) × X => D z.1.1⁻¹ z.2 :=
      hD.comp (continuous_fst.fst.inv.prodMk continuous_snd)
    have h2 : Continuous fun z : (G × C(X, W →L[ℝ] ℂ)) × X => D 1 z.2 :=
      hD.comp (continuous_const.prodMk continuous_snd)
    have h3 : Continuous fun z : (G × C(X, W →L[ℝ] ℂ)) × X => z.1.2 (z.1.1⁻¹ • z.2) :=
      continuous_fst.snd.eval (continuous_fst.fst.inv.smul continuous_snd)
    have h4 : Continuous fun z : (G × C(X, W →L[ℝ] ℂ)) × X => z.1.2 z.2 :=
      continuous_fst.snd.eval continuous_snd
    exact (h3.clm_comp h1).add (h4.clm_comp (continuous_const.sub h2))
  let A := ContinuousMap.curry ⟨_, hc⟩
  have hA (g a x w) : A (g, a) x w = a (g⁻¹ • x) (D g⁻¹ x w) + a x (w - D 1 x w) := rfl
  have h' (g h x w) : D g (h • x) (D h x w) = D (g * h) x w := DFunLike.congr_fun (hDD g h x) w
  have h1 (g x w) : D g x (D 1 x w) = D g x w := by
    have h := h' g 1 x w
    rwa [one_smul, mul_one] at h
  let τ : G →* (C(X, W →L[ℝ] ℂ) →L[ℂ] C(X, W →L[ℝ] ℂ)) :=
    { toFun := fun g =>
        { toFun := fun a => A (g, a)
          map_add' := fun a b => by
            ext x w
            simp only [hA, ContinuousMap.add_apply, add_apply]
            ring
          map_smul' := fun c a => by
            ext x w
            simp only [hA, ContinuousMap.smul_apply, smul_apply, smul_add, RingHom.id_apply]
          cont := A.continuous.comp (Continuous.prodMk_right g) }
      map_one' := by
        ext a x w
        show A (1, a) x w = a x w
        rw [hA, inv_one, one_smul, ← map_add, add_sub_cancel]
      map_mul' := fun g h => by
        ext a x w
        show A (g * h, a) x w = A (g, A (h, a)) x w
        simp only [hA, h', h1, map_sub, mul_inv_rev, mul_smul, one_mul, sub_self, map_zero,
          add_zero, zero_add, sub_zero] }
  exact ⟨τ, fun a => A.continuous.comp (Continuous.prodMk_left a), fun g a x => rfl⟩

end functionals

namespace EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E : EquivariantVectorBundle G X)

/-- An equivariant vector bundle as an orthogonal summand of the product with a representation. -/
structure Splitting where
  /-- The space of the representation. -/
  Space : Type
  /-- It is a normed space. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- It has an inner product. -/
  [innerProductSpace : InnerProductSpace ℝ Space]
  /-- It is finite-dimensional. -/
  [finiteDimensional : FiniteDimensional ℝ Space]
  /-- The action of the group. -/
  [mulAction : MulAction G Space]
  /-- It is continuous. -/
  [continuousSMul : ContinuousSMul G Space]
  /-- The group acts by linear isometries. -/
  exists_linearIsometry : ∀ g : G, ∃ f : Space →ₗᵢ[ℝ] Space, ∀ v, f v = g • v
  /-- The inclusion of a fibre. -/
  incl : ∀ x, E.Fibre x →ₗ[ℝ] Space
  /-- The projection onto a fibre. -/
  retr : ∀ x, Space →ₗ[ℝ] E.Fibre x
  /-- It is a left inverse of the inclusion. -/
  retr_incl : ∀ x v, retr x (incl x v) = v
  /-- The projection is orthogonal. -/
  inner_incl_retr : ∀ x v w, inner ℝ (incl x (retr x v)) w = inner ℝ v (incl x (retr x w))
  /-- The inclusions are continuous. -/
  continuous_incl : Continuous fun t : E.Total => incl t.1 t.2
  /-- The projections are continuous. -/
  continuous_retr : Continuous fun q : X × Space => (⟨q.1, retr q.1 q.2⟩ : E.Total)
  /-- The inclusions are equivariant. -/
  incl_smul : ∀ (g : G) (t : E.Total), incl (g • t).1 (g • t).2 = g • incl t.1 t.2
  /-- The projections are equivariant. -/
  retr_smul : ∀ (g : G) x v, (⟨g • x, retr (g • x) (g • v)⟩ : E.Total) = g • ⟨x, retr x v⟩

namespace Splitting

variable {E} (S : E.Splitting)

instance : NormedAddCommGroup S.Space := S.normedAddCommGroup

instance : InnerProductSpace ℝ S.Space := S.innerProductSpace

instance : FiniteDimensional ℝ S.Space := S.finiteDimensional

instance : MulAction G S.Space := S.mulAction

instance : ContinuousSMul G S.Space := S.continuousSMul

/-- The projection onto the complement of a fibre. -/
def coproj (x : X) : S.Space →L[ℝ] S.Space :=
  1 - (S.incl x ∘ₗ S.retr x).toContinuousLinearMap

/-- It depends continuously on the fibre. -/
theorem continuous_coproj : Continuous S.coproj :=
  continuous_const.sub (continuous_clm_apply.2 fun _ =>
    S.continuous_incl.comp (S.continuous_retr.comp (.prodMk_left _)))

/-- It is an orthogonal projection. -/
theorem isStarProjection_coproj (x : X) : IsStarProjection (S.coproj x) := by
  refine IsStarProjection.one_sub ⟨ContinuousLinearMap.ext fun v => ?_, ?_⟩
  · exact congrArg (S.incl x) (S.retr_incl x _)
  · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w => S.inner_incl_retr x v w

/-- It is equivariant. -/
theorem coproj_smul (g : G) (x : X) (v : S.Space) :
    S.coproj (g • x) (g • v) = g • S.coproj x v := by
  obtain ⟨f, hf⟩ := S.exists_linearIsometry g
  have h := S.incl_smul g ⟨x, S.retr x v⟩
  rw [← S.retr_smul] at h
  calc g • v - S.incl (g • x) (S.retr (g • x) (g • v)) = g • v - g • S.incl x (S.retr x v) :=
        congrArg _ h
    _ = g • (v - S.incl x (S.retr x v)) := by rw [← hf, ← hf, ← hf, map_sub]

end Splitting

/-- Finite sums of vectors over the same point depend continuously on the summands. -/
theorem continuous_sum {Z ι : Type*} [TopologicalSpace Z] (s : Finset ι) {b : Z → X}
    (hb : Continuous b) {v : ι → ∀ z, E.Fibre (b z)}
    (hv : ∀ i ∈ s, Continuous fun z => (⟨b z, v i z⟩ : E.Total)) :
    Continuous fun z => (⟨b z, ∑ i ∈ s, v i z⟩ : E.Total) :=
  continuous_iff_continuousAt.2 fun z => by
    obtain ⟨n, e, hx, he⟩ := E.exists_trivialization (b z)
    have h : ContinuousAt (fun z => (b z, ∑ i ∈ s, (e ⟨b z, v i z⟩).2)) z :=
      hb.continuousAt.prodMk (tendsto_finsetSum s fun i hi =>
        ((e.toOpenPartialHomeomorph.continuousAt (e.mem_source.2 hx)).comp
          (hv i hi).continuousAt).snd)
    refine ((e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 hx)).comp h).congr ?_
    filter_upwards [hb.continuousAt (e.open_baseSet.mem_nhds hx)] with y hy
    exact (congrArg e.toOpenPartialHomeomorph.symm (Prod.ext (e.coe_fst' (x := ⟨b y, _⟩) hy)
      (map_sum (he (b y) hy).mk' _ s)).symm).trans (e.left_inv (e.mem_source.2 hy))

variable {E} in
/-- A local trivialisation identifies fibres with `ℝⁿ`. -/
theorem exists_fibreMaps {n : ℕ} {e : Trivialization (Fin n → ℝ) (π ℝ E.Fibre)}
    (he : ∀ y ∈ e.baseSet, IsLinearMap ℝ fun v : E.Fibre y => (e ⟨y, v⟩).2) (x : X) :
    ∃ (A : E.Fibre x →ₗ[ℝ] Fin n → ℝ) (B : (Fin n → ℝ) →ₗ[ℝ] E.Fibre x), x ∈ e.baseSet →
      (∀ v, A v = (e ⟨x, v⟩).2 ∧ B (A v) = v) ∧
        ∀ w, (⟨x, B w⟩ : E.Total) = e.toOpenPartialHomeomorph.symm (x, w) := by
  by_cases hx : x ∈ e.baseSet
  · have hs (w : Fin n → ℝ) : (e.toOpenPartialHomeomorph.symm (x, w)).1 = x := e.proj_symm_apply' hx
    have hm (w : Fin n → ℝ) : (⟨x, E.vector _ (hs w)⟩ : E.Total) =
        e.toOpenPartialHomeomorph.symm (x, w) := E.mk_vector _ _
    have hv (v : E.Fibre x) : e.toOpenPartialHomeomorph.symm (x, (e ⟨x, v⟩).2) = ⟨x, v⟩ := by
      have h : (x, (e ⟨x, v⟩).2) = e ⟨x, v⟩ := Prod.ext (e.coe_fst' (x := ⟨x, v⟩) hx).symm rfl
      exact (congrArg e.toOpenPartialHomeomorph.symm h).trans (e.left_inv (e.mem_source.2 hx))
    let L : E.Fibre x ≃ₗ[ℝ] (Fin n → ℝ) := { (he x hx).mk' _ with
      invFun := fun w => E.vector _ (hs w)
      left_inv := fun v => TotalSpace.mk_injective (F := ℝ) x ((hm _).trans (hv v))
      right_inv := fun w => (congrArg (fun z => (e z).2) (hm w)).trans
        (congrArg Prod.snd (e.apply_symm_apply' hx)) }
    exact ⟨L, L.symm, fun _ => ⟨fun v => ⟨rfl, L.symm_apply_apply v⟩, hm⟩⟩
  · exact ⟨0, 0, fun h => absurd h hx⟩

/-- A vector bundle over a compact space is a summand of a trivial one. -/
theorem exists_leftInverse [CompactSpace X] [T2Space X] :
    ∃ (ι : Type) (_ : Fintype ι) (j : ∀ x, E.Fibre x →ₗ[ℝ] ι → ℝ)
      (r : ∀ x, (ι → ℝ) →ₗ[ℝ] E.Fibre x),
      (∀ x v, r x (j x v) = v) ∧ (Continuous fun t : E.Total => j t.1 t.2) ∧
        Continuous fun q : X × (ι → ℝ) => (⟨q.1, r q.1 q.2⟩ : E.Total) := by
  choose n f hf hl using E.exists_trivialization
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (f x).baseSet)
    (fun x => (f x).open_baseSet) fun x _ => Set.mem_iUnion.2 ⟨x, hf x⟩
  let c (i : Fin t.card) : X := t.equivFin.symm i
  let e (i) := f (c i)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := Set.univ) isClosed_univ
    (fun i => (e i).baseSet) (fun i => (e i).open_baseSet) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
      obtain ⟨i, rfl⟩ : ∃ i, c i = y := ⟨t.equivFin ⟨y, hy⟩, by simp [c]⟩
      exact Set.mem_iUnion.2 ⟨i, hxy⟩
  choose A B h using fun i => exists_fibreMaps (hl (c i))
  have hc (i) : Continuous fun x => √(ρ i x) := (ρ i).continuous.sqrt
  have h0 (i x) (hx : x ∉ (e i).baseSet) : ∀ᶠ y in 𝓝 x, √(ρ i y) = 0 := by
    have := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hρ i h)
    filter_upwards [this] with y hy
    simp [hy]
  have hR (i) : Continuous fun q : X × (Fin (n (c i)) → ℝ) =>
      (⟨q.1, √(ρ i q.1) • B i q.1 q.2⟩ : E.Total) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.1 ∈ (e i).baseSet
    · refine (ContinuousAt.comp (g := (e i).toOpenPartialHomeomorph.symm)
        (f := fun q => (q.1, √(ρ i q.1) • q.2))
        ((e i).toOpenPartialHomeomorph.continuousAt_symm ((e i).mem_target.2 hq))
        (continuous_fst.prodMk (((hc i).comp continuous_fst).smul
          continuous_snd)).continuousAt).congr ?_
      filter_upwards [continuous_fst.continuousAt ((e i).open_baseSet.mem_nhds hq)] with p hp
      rw [← map_smul]
      exact ((h i p.1 hp).2 _).symm
    · refine (E.continuous_zeroAt.comp continuous_fst).continuousAt.congr ?_
      filter_upwards [continuous_fst.continuousAt (h0 i q.1 hq)] with p hp
      exact congrArg (TotalSpace.mk p.1)
        ((congrArg (· • _) (hp : √(ρ i p.1) = 0)).trans (zero_smul _ _)).symm
  refine ⟨(i : Fin t.card) × Fin (n (c i)), inferInstance,
    fun x => LinearMap.pi fun p => √(ρ p.1 x) • LinearMap.proj p.2 ∘ₗ A p.1 x,
    fun x => ∑ i, √(ρ i x) • B i x ∘ₗ LinearMap.funLeft ℝ ℝ fun k => ⟨i, k⟩,
    fun x v => ?_, ?_, ?_⟩
  · have h1 : ∑ i, ρ i x = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (Set.mem_univ x)
    have h2 (i) : √(ρ i x) • B i x (√(ρ i x) • A i x v) = ρ i x • v := by
      by_cases hx : x ∈ (e i).baseSet
      · rw [map_smul, ((h i x hx).1 v).2, smul_smul, Real.mul_self_sqrt (ρ.nonneg i x)]
      · have h := (h0 i x hx).self_of_nhds
        rw [h, zero_smul, (Real.sqrt_eq_zero (ρ.nonneg i x)).1 h, zero_smul]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact (Finset.sum_congr rfl fun i _ => h2 i).trans (by rw [← Finset.sum_smul, h1, one_smul])
  · refine continuous_pi fun p => continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.1 ∈ (e p.1).baseSet
    · refine ContinuousAt.smul ((hc p.1).comp E.continuous_proj).continuousAt
        (((continuous_apply p.2).continuousAt.comp (continuous_snd.continuousAt.comp
          ((e p.1).continuousAt ((e p.1).mem_source.2 hq)))).congr ?_)
      filter_upwards [E.continuous_proj.continuousAt ((e p.1).open_baseSet.mem_nhds hq)] with y hy
      exact congrFun ((h p.1 y.1 hy).1 y.2).1.symm p.2
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [E.continuous_proj.continuousAt (h0 p.1 q.1 hq)] with y hy
      exact ((congrArg (· • _) (hy : √(ρ p.1 y.1) = 0)).trans (zero_smul _ _)).symm
  · refine (E.continuous_sum Finset.univ continuous_fst
      (v := fun i (q : X × ((i : Fin t.card) × Fin (n (c i)) → ℝ)) =>
        √(ρ i q.1) • B i q.1 fun k => q.2 ⟨i, k⟩) fun i _ => (hR i).comp (continuous_fst.prodMk
          (continuous_pi fun k => (continuous_apply _).comp continuous_snd))).congr fun q => ?_
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rfl

variable [CompactSpace G] [CompactSpace X] [T2Space X]

/-- **Every equivariant vector bundle over a compact space embeds in a representation.** -/
theorem exists_embedding : ∃ (k : ℕ) (σ : G →* ((Fin k → ℂ) →L[ℝ] (Fin k → ℂ)))
    (J : ∀ x, E.Fibre x →ₗ[ℝ] Fin k → ℂ) (R : ∀ x, (Fin k → ℂ) →ₗ[ℝ] E.Fibre x),
    Continuous σ ∧ (∀ x v, R x (J x v) = v) ∧ (Continuous fun t : E.Total => J t.1 t.2) ∧
      (Continuous fun q : X × (Fin k → ℂ) => (⟨q.1, R q.1 q.2⟩ : E.Total)) ∧
        ∀ (g : G) (t : E.Total), J (g • t).1 (g • t).2 = σ g (J t.1 t.2) := by
  obtain ⟨ι, _, j, r, hrj, hj, hr⟩ := E.exists_leftInverse
  choose L hL using E.exists_linearMap_smul
  let f (t : E.Total) : ι → ℝ := j t.1 t.2
  let D (g : G) (x : X) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (j (g • x) ∘ₗ L g x ∘ₗ r x).toContinuousLinearMap
  have hDf (g : G) (x : X) (w) : D g x w = f (g • ⟨x, r x w⟩) := (congrArg f (hL g x (r x w))).symm
  have hDt (g : G) (t : E.Total) : D g t.1 (f t) = f (g • t) := by rw [hDf, hrj]
  have hD : Continuous fun z : G × X => D z.1 z.2 := continuous_clm_apply.2 fun w => by
    simp only [hDf]
    exact hj.comp (continuous_fst.smul (hr.comp (continuous_snd.prodMk continuous_const)))
  have hDD (g h x) : D g (h • x) * D h x = D (g * h) x := ContinuousLinearMap.ext fun w =>
    (hDt g ⟨h • x, L h x (r x w)⟩).trans (by rw [← hL, smul_smul, hDf])
  obtain ⟨τ, hτ, hτa⟩ := exists_functionalRepresentation hD hDD
  let e := Fintype.equivFin ι
  let c (i : Fin (Fintype.card ι)) : C(X, (ι → ℝ) →L[ℝ] ℂ) :=
    .const X (Complex.ofRealCLM.comp (.proj (e.symm i)))
  obtain ⟨k, ρ, b, a, hρ, hb, ha⟩ := exists_matrixRepresentation_norm_sub_lt hτ c one_half_pos
  let B (x : X) : (ι → ℝ) →L[ℝ] (Fin k → ℂ) := .pi fun l => b l x
  have hB : Continuous B := continuous_clm_apply.2 fun w => continuous_pi fun l =>
    (b l).continuous.clm_apply continuous_const
  let A : (Fin k → ℂ) →L[ℝ] (ι → ℝ) := .pi fun i =>
    Complex.reCLM.comp (∑ l, a l (e i) • .proj l)
  have hAB (x) : ‖1 - A.comp (B x)‖ < 1 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ one_half_pos.le fun w => ?_).trans_lt
      one_half_lt_one
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    let u : C(X, (ι → ℝ) →L[ℝ] ℂ) := ∑ l, a l (e i) • b l - c (e i)
    have h : (1 - A.comp (B x)) w i = -(u x w).re := by
      simp [u, A, B, c]
    rw [h, norm_neg]
    exact (Complex.abs_re_le_norm _).trans (((u x).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((u.norm_coe_le_norm x).trans (ha (e i)).le) (norm_nonneg w)))
  have hu (x) : IsUnit (A.comp (B x)) := by simpa using (Units.oneSub _ (hAB x)).isUnit
  let σ : G →* ((Fin k → ℂ) →L[ℝ] (Fin k → ℂ)) :=
    { toFun := fun g => (Matrix.toLin' (ρ g⁻¹).transpose).toContinuousLinearMap.restrictScalars ℝ
      map_one' := by
        ext z
        simp
      map_mul' := fun g h => by
        ext z
        simp [Matrix.transpose_mul] }
  have hσ : Continuous σ := continuous_clm_apply.2 fun z =>
    (hρ.comp continuous_inv).matrix_transpose.matrix_mulVec continuous_const
  refine ⟨k, σ, fun x => (B x).toLinearMap ∘ₗ j x,
    fun x => r x ∘ₗ (Ring.inverse (A.comp (B x))).toLinearMap ∘ₗ A.toLinearMap, hσ, fun x v => ?_,
    hB.comp E.continuous_proj |>.clm_apply hj, ?_, fun g t => ?_⟩
  · exact (congrArg (r x) (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu x)) (j x v))).trans
      (hrj x v)
  · have h : Continuous fun x => Ring.inverse (A.comp (B x)) :=
      continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := Ring.inverse)
        (NormedRing.inverse_continuousAt (hu x).unit) (continuous_const.clm_comp hB).continuousAt
    exact hr.comp (continuous_fst.prodMk ((h.comp continuous_fst).clm_apply
      (A.continuous.comp continuous_snd)))
  · ext l
    have h := DFunLike.congr_fun (hτa g⁻¹ (b l) t.1) (f t)
    have h' : ((b l (g⁻¹⁻¹ • t.1)).comp (D g⁻¹⁻¹ t.1) +
        (b l t.1).comp (1 - D 1 t.1) : (ι → ℝ) →L[ℝ] ℂ) (f t) = b l (g • t).1 (f (g • t)) := by
      simp [hDt, E.proj_smul]
    rw [hb, h'] at h
    refine h.symm.trans ?_
    simp [σ, B, f, Matrix.mulVec, dotProduct]

/-- **Every equivariant vector bundle over a compact space is an orthogonal summand** of the product
with a representation. -/
theorem nonempty_splitting : Nonempty E.Splitting := by
  obtain ⟨k, σ, J, R, hσ, hRJ, hJ, hR, hJσ⟩ := E.exists_embedding
  let : MulAction G (Fin k → ℂ) := .compHom _ σ
  have : ContinuousSMul G (Fin k → ℂ) := ⟨(hσ.comp continuous_fst).clm_apply continuous_snd⟩
  let n := Module.finrank ℝ (Fin k → ℂ)
  obtain ⟨e, he⟩ := exists_isometric_coordinates (K := G) (V := Fin k → ℂ)
    (fun g => ⟨σ g, fun _ => rfl⟩) (n := n) (.ofFinrankEq (Module.finrank_fin_fun ℝ).symm)
  let φ : (Fin k → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.trans (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hφ (g : G) (z) : ‖φ (g • z)‖ = ‖φ z‖ := by
    have h (z) : ‖φ z‖ = √(e z ⬝ᵥ e z) := by
      rw [EuclideanSpace.norm_eq]
      simp [φ, dotProduct, sq]
    rw [h, h, he]
  let : MulAction G (EuclideanSpace ℝ (Fin n)) :=
    { smul := fun g v => φ (g • φ.symm v)
      one_smul := fun v => by
        show φ ((1 : G) • φ.symm v) = v
        rw [one_smul, φ.apply_symm_apply]
      mul_smul := fun g h v => by
        show φ ((g * h) • φ.symm v) = φ (g • φ.symm (φ (h • φ.symm v)))
        rw [φ.symm_apply_apply, mul_smul] }
  have hs (g : G) (z) : g • φ z = φ (g • z) := congrArg (fun z => φ (g • z)) (φ.symm_apply_apply z)
  have : ContinuousSMul G (EuclideanSpace ℝ (Fin n)) :=
    ⟨φ.continuous.comp (continuous_fst.smul (φ.symm.continuous.comp continuous_snd))⟩
  let a (g : G) : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ⟨φ.toLinearMap ∘ₗ (σ g).toLinearMap ∘ₗ φ.symm.toLinearMap, fun v =>
      (hφ g _).trans (congrArg norm (φ.apply_symm_apply v))⟩
  let F (x : X) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (φ.toLinearMap ∘ₗ J x ∘ₗ R x ∘ₗ φ.symm.toLinearMap).toContinuousLinearMap
  have hRJ' (x v) : R x (φ.symm (φ (J x v))) = v := by rw [φ.symm_apply_apply, hRJ]
  have hFJ (x v) : F x (φ (J x v)) = φ (J x v) := congrArg (fun v => φ (J x v)) (hRJ' x v)
  have hFF (x) : IsIdempotentElem (F x) := ContinuousLinearMap.ext fun v => hFJ x _
  have hF : Continuous F := continuous_clm_apply.2 fun v =>
    φ.continuous.comp (hJ.comp (hR.comp (.prodMk_left _)))
  let P (x : X) := TangleGeneral.rangeStarProjection (F x)
  have hP : Continuous P := continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
    (TangleGeneral.contDiffAt_rangeStarProjection (hFF x)).continuousAt hF.continuousAt
  have hPs (x v w) : inner ℝ (P x v) w = inner ℝ v (P x w) :=
    (TangleGeneral.isStarProjection_rangeStarProjection (hFF x)).isSelfAdjoint.isSymmetric v w
  let I (t : E.Total) : EuclideanSpace ℝ (Fin n) := φ (J t.1 t.2)
  have hPI {x : X} {t : E.Total} (ht : t.1 = x) : P x (I t) = I t := by
    subst ht
    exact ((congrArg (P t.1) (hFJ t.1 t.2)).symm.trans (DFunLike.congr_fun
      (TangleGeneral.rangeStarProjection_mul_self (hFF t.1)) (I t))).trans (hFJ t.1 t.2)
  have hRI {x : X} {t : E.Total} (ht : t.1 = x) : (⟨x, R x (φ.symm (I t))⟩ : E.Total) = t := by
    subst ht
    exact congrArg (TotalSpace.mk t.1) (hRJ' t.1 t.2)
  have hIR (x v) : I ⟨x, R x (φ.symm (P x v))⟩ = P x v :=
    DFunLike.congr_fun (TangleGeneral.mul_rangeStarProjection (hFF x)) v
  have hIg (g : G) (t : E.Total) : I (g • t) = g • I t :=
    (congrArg φ (hJσ g t)).trans (hs g _).symm
  have hPg (g : G) (x v) : P (g • x) (g • v) = I (g • ⟨x, R x (φ.symm (P x v))⟩) :=
    ext_inner_right ℝ fun y => by
      obtain ⟨s, hs, hy⟩ : ∃ s : E.Total, s.1 = x ∧ P (g • x) y = g • I s :=
        ⟨g⁻¹ • ⟨g • x, R (g • x) (φ.symm (P (g • x) y))⟩,
          (E.proj_smul _ _).trans (inv_smul_smul g x), by rw [← hIg, smul_inv_smul, hIR]⟩
      rw [← hPI (E.proj_smul g _), hPs, hPs, hy, hIg, hIR]
      refine ((a g).inner_map_map v (I s)).trans (Eq.trans ?_ ((a g).inner_map_map _ (I s)).symm)
      rw [hPs, hPI hs]
  exact ⟨{
    Space := EuclideanSpace ℝ (Fin n)
    exists_linearIsometry := fun g => ⟨a g, fun _ => rfl⟩
    incl := fun x => φ.toLinearMap ∘ₗ J x
    retr := fun x => R x ∘ₗ φ.symm.toLinearMap ∘ₗ (P x).toLinearMap
    retr_incl := fun x v => (congrArg (fun w => R x (φ.symm w)) (hPI (t := ⟨x, v⟩) rfl)).trans
      (hRJ' x v)
    inner_incl_retr := fun x v w => by
      have h := hPs x v w
      rw [← hIR, ← hIR x w] at h
      exact h
    continuous_incl := φ.continuous.comp hJ
    continuous_retr := hR.comp (continuous_fst.prodMk (φ.symm.continuous.comp
      ((hP.comp continuous_fst).clm_apply continuous_snd)))
    incl_smul := hIg
    retr_smul := fun g x v => (congrArg (fun w => TotalSpace.mk (g • x) (R (g • x) (φ.symm w)))
      (hPg g x v)).trans (hRI (E.proj_smul g _)) }⟩

end EquivariantVectorBundle

end KTheory
