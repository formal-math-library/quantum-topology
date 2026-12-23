/-
Glued ideal tetrahedra that cover almost every point once.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.FurtherNotions.IdealDegree.EqualCounts
import Canon.Lemmas.FurtherNotions.IdealDegree.Prism
import Canon.Lemmas.FurtherNotions.IdealDegree.SiteTetrahedra

/-!
# Glued ideal tetrahedra that cover once

The tetrahedra of a system of sites of an oriented hyperbolic manifold cover almost every point
once. When their vertices are moved to infinity, compatibly with the group, the signed count does
not change. So some glued ideal tetrahedra cover almost every point once, counted with signs.

## Main results

* `FurtherNotions.IdealDegree.exists_glued_signedCount_eq_one`
-/

noncomputable section

open Finset Module Hyperbolic Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites MeasureTheory
  Hyperbolic.CompleteStructure
open scoped Pointwise MatrixGroups OnePoint

namespace FurtherNotions.IdealDegree

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The signed count of glued tetrahedra does not depend on the vertices.** -/
theorem ae_sum_signedCount_eq_of_pairing (hΓ : S.IsOriented) {ι : Type*} [Fintype ι] {ε : ι → ℤ}
    {pair : ι × Fin 4 → ι × Fin 4} (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x x' : ι → Fin 4 → Space} (hx : ∀ t i, x t i ∈ causal ∧ x t i ≠ 0)
    (hx' : ∀ t i, x' t i ∈ causal ∧ x' t i ≠ 0)
    (hglue : ∀ f, ∃ γ : S.Γ,
      (∀ j, ∃ κ : ℝ, 0 < κ ∧ S.linearAction hΓ γ (x f.1 (f.2.succAbove j)) =
        κ • x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ j, ∃ κ : ℝ, 0 < κ ∧ S.linearAction hΓ γ (x' f.1 (f.2.succAbove j)) =
        κ • x' (pair f).1 ((pair f).2.succAbove j)) :
    ∀ᵐ p : UpperHalfSpace,
      ∑ t, ε t * signedCount S (x' t) p = ∑ t, ε t * signedCount S (x t) p := by
  have key := sum_eq_sum_of_pairing
    (V := fun u : Fin 4 → {v : Space // v ∈ causal ∧ v ≠ 0} => countGerm S fun i => (u i).1)
    (fun u => sum_countGerm_eq_zero (x := fun i => (u i).1) fun i => (u i).2)
    hpair hsign (a := fun t i => ⟨x t i, hx t i⟩) (b := fun t i => ⟨x' t i, hx' t i⟩)
    fun f => by
      obtain ⟨γ, h, h'⟩ := hglue f
      refine ⟨fun u v => ∃ κ : ℝ, 0 < κ ∧ S.linearAction hΓ γ u.1 = κ • v.1,
        fun u v huv => ?_, h, h'⟩
      choose κ hκ e using huv
      exact congrArg Filter.Germ.ofFun (signedCount_congr hΓ γ hκ e).symm
  exact Filter.Germ.coe_eq.1
    ((sum_smul_countGerm ε x').symm.trans (key.trans (sum_smul_countGerm ε x)))

/-- Equivariant maps of the cells of a system of sites to the points at infinity, and of the cells
with a centre in the open cone to hyperbolic space. -/
theorem exists_cellMaps (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {ι : Type*}
    [MulAction S.Γ ι] [DecidableEq ι] {T : Sites ι} {ρ : T.Action S.Γ} (hM : ρ.IsModelOf)
    {C : T.Centres} (hC : ρ.IsEquivariant C) :
    letI := infinityAction hΓ
    ∃ (Θ : Finset ι → OnePoint ℂ) (η : Finset ι → UpperHalfSpace),
      (∀ (γ : S.Γ) A, T.IsCell A → Θ (γ • A) = γ • Θ A) ∧
      ∀ (γ : S.Γ) A, T.IsCell A → C.centre A ∈ future → η (γ • A) = γ • η A := by
  classical
  let _ := infinityAction hΓ
  obtain ⟨θ, hθ, -⟩ := h.exists_centreMap hΓ
  let η : Finset ι → UpperHalfSpace := fun A =>
    if hA : C.centre A ∈ future then rayPoint _ hA else UpperHalfSpace.mk 0 1 one_pos
  have hη : ∀ A, C.centre A ∈ future → √(quad (C.centre A)) • ofPoint (η A) = C.centre A :=
    fun A hA => by
      simp only [η, dif_pos hA]
      exact smul_ofPoint_rayPoint hA
  have hfut : ∀ (γ : S.Γ) A, T.IsCell A → (C.centre (γ • A) ∈ future ↔ C.centre A ∈ future) := by
    intro γ A hA
    rw [hC γ A hA]
    refine ⟨fun h => ?_, ρ.rep_mem_future γ _⟩
    have := ρ.rep_mem_future γ⁻¹ _ h
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
  have hη' : ∀ (γ : S.Γ) A, T.IsCell A → C.centre A ∈ future → η (γ • A) = γ • η A := by
    intro γ A hA hf
    have h1 := hη _ ((hfut γ A hA).2 hf)
    rw [hC γ A hA, ρ.quad_rep] at h1
    conv_rhs at h1 => rw [← hη A hf, map_smul, hM.rep_ofPoint]
    exact ofPoint_injective (smul_right_injective Space (Real.sqrt_pos.2 hf.2).ne' h1)
  refine ⟨fun A => if C.centre A ∈ future then θ (η A) else nullPoint (C.centre A), η,
    fun γ A hA => ?_, hη'⟩
  by_cases hf : C.centre A ∈ future
  · simp only [if_pos hf, if_pos ((hfut γ A hA).2 hf), hη' γ A hA hf, hθ]
  · simp only [if_neg hf, if_neg (mt (hfut γ A hA).1 hf)]
    obtain ⟨a, rfl⟩ := (C.singleton_or_mem_future hA).resolve_right fun h => hf h.1
    rw [Finset.smul_finset_singleton, C.centre_singleton, C.centre_singleton]
    exact hM.idealCusp_smul (moebius_lift hΓ γ)
      ⟨a, quad_eq_zero_of_mem_causal (T.site_mem a) (C.centre_singleton a ▸ hf)⟩

/-- **Some glued ideal tetrahedra cover almost every point once.** -/
theorem exists_glued_signedCount_eq_one (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := infinityAction hΓ
    ∃ (n : ℕ) (ε : Fin n → ℤ) (pair : Fin n × Fin 4 → Fin n × Fin 4)
      (x : Fin n → Fin 4 → OnePoint ℂ) (y : Fin n → Fin 4 → Fin 4 → UpperHalfSpace),
      Function.Involutive pair ∧
      (∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ))) ∧
      (∀ f, ∃ γ : S.Γ,
        (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
        ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
          y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) ∧
      ∀ᵐ p : UpperHalfSpace, ∑ t, ε t * signedCount S (infinityVector ∘ x t) p = 1 := by
  classical
  let _ := infinityAction hΓ
  obtain ⟨ι, _, T, ρ, hM⟩ := exists_isModelOf hΓ h
  obtain ⟨C, hC⟩ := ρ.nonempty_equivariant_centres
  obtain ⟨Θ, η, hΘ, hη⟩ := exists_cellMaps hΓ h hM hC
  have hor := hM.det_rep_pos hΓ
  set K := ρ.gluing C hC hor
  set R := ρ.gluingRep C hC hor
  have hpair : ∀ f : Fin K.numTet × Fin 4, (K.partner f).2 = f.2 ∧ ∃ γ : S.Γ,
      ∀ j, γ • (R f.1).vertex (f.2.succAbove j) =
        (R (K.partner f).1).vertex ((K.partner f).2.succAbove j) := fun f => by
    obtain ⟨h1, γ, hγ⟩ := ρ.exists_smulFlag_gluingRep_partner C hC hor f.1 f.2
    refine ⟨h1, γ⁻¹, fun j => ?_⟩
    have h2 := Tetrahedron.neighbour_vertex C (R f.1) (i := f.2) (f.2.succAbove_ne j)
    rw [← hγ, Action.smulFlag_vertex] at h2
    rw [← h2, inv_smul_smul, show (K.partner f).2 = f.2 from h1]
  let ε : Fin K.numTet → ℤ := fun t =>
    SignType.sign (spaceFrame.det fun i => C.centre ((R t).vertex i))
  have hsign : ∀ f, ε (K.partner f).1 * (-1) ^ ((K.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)) := fun f => by
    have hε : ∀ t, ε t = SignType.sign (spaceFrame.det spaceBasis) *
        Tetrahedron.orientation C (R t) := fun t => by
      have h := DFunLike.congr_fun (spaceFrame.det.eq_smul_basis_det spaceBasis)
        fun i => C.centre ((R t).vertex i)
      rw [AlternatingMap.smul_apply, smul_eq_mul] at h
      simp only [ε, h, sign_mul, SignType.coe_mul]
      rfl
    obtain ⟨-, γ, hγ⟩ := ρ.exists_smulFlag_gluingRep_partner C hC hor f.1 f.2
    have h1 := Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C (R f.1) f.2)
      fun j hj => Tetrahedron.neighbour_vertex C (R f.1) hj
    rw [← hγ, ρ.orientation_smulFlag hC (hor γ)] at h1
    rw [hε, hε, (hpair f).1, show Tetrahedron.orientation C (R (K.partner f).1) = _ from h1]
    ring
  refine ⟨K.numTet, ε, K.partner, fun t i => Θ ((R t).vertex i), fun t i j => η ((R t).vertex j),
    K.partner_partner, hsign, fun f => ?_, ?_⟩
  · obtain ⟨-, γ, hγ⟩ := hpair f
    refine ⟨γ, fun j => ?_, fun i j hij => ?_⟩
    · rw [← hΘ γ _ ((R f.1).isCell_vertex _), hγ]
    · rw [← hη γ _ ((R f.1).isCell_vertex _) (Flag.centre_mem_future _ C ?_), hγ]
      exact ((Fin.zero_le _).trans_lt (f.2.strictMono_succAbove hij)).ne'
  · have key := ae_sum_signedCount_eq_of_pairing hΓ (ε := ε) K.partner_partner hsign
      (x := fun t i => C.centre ((R t).vertex i))
      (x' := fun t => infinityVector ∘ fun i => Θ ((R t).vertex i))
      (fun t i => C.centre_mem_causal ((R t).isCell_vertex i))
      (fun t i => infinityVector_mem_causal _) fun f => by
        obtain ⟨-, γ, hγ⟩ := hpair f
        refine ⟨γ, fun j => ⟨1, one_pos, ?_⟩, fun j => ?_⟩
        · rw [one_smul, ← hγ, hC γ _ ((R f.1).isCell_vertex _), rep_eq_linearAction hM hΓ]
        · simp only [Function.comp_apply, ← hγ, hΘ γ _ ((R f.1).isCell_vertex _)]
          exact exists_smul_infinityVector hΓ γ _
    filter_upwards [key, ae_sum_ncard_eq_one hC hM hΓ] with p hp hp'
    rw [hp, ← Nat.cast_one, ← hp', Nat.cast_sum]
    refine sum_congr rfl fun t _ => ?_
    have h0 : spaceFrame.det (fun i => C.centre ((R t).vertex i)) ≠ 0 :=
      isUnit_iff_ne_zero.1 ((Basis.is_basis_iff_det spaceFrame).1
        ⟨(R t).linearIndependent C, ((R t).linearIndependent C).span_eq_top_of_card_eq_finrank
          (by rw [Fintype.card_fin, finrank_space])⟩)
    rw [signedCount, ← mul_assoc]
    rcases h0.lt_or_gt with h | h <;> simp [ε, h, sector, R]

end FurtherNotions.IdealDegree

end
