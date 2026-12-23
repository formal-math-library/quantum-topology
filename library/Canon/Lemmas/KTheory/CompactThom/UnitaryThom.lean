/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.UnitaryIdeal
import Canon.Lemmas.FurtherProofs.PushForward.ThomProduct

/-!
# The Thom isomorphism of a compact group that maps onto a unitary group

A compact group that acts on a complex space through a surjection onto the unitary group has
coherent states whose line only the block diagonal elements keep.  So its Thom isomorphism descends
from the subgroup of the elements that act by diagonal matrices, where it splits in lines.  Another
compact group, which acts trivially on the space, is carried along.

## Main results

* `KTheory.hasRestrictedSummands_prodMap`: representations of the product of a subgroup with any
  compact group.
* `KTheory.SpinorModule.thomHom_bijective_of_lines`: groups that act by characters.
* `KTheory.SpinorModule.thomHom_bijective_of_surjective`: groups that map onto a unitary group.
-/

noncomputable section

open Matrix Topology
open FurtherProofs.CoherentStates
open scoped OnePoint

namespace KTheory

/-- Representations of the product of a subgroup of a group of matrices with any compact group are
summands of restrictions. -/
theorem hasRestrictedSummands_prodMap {H K G p : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [Group K] [TopologicalSpace K] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype p] [DecidableEq p]
    {φ : H →* K} (R : K →* Matrix p p ℂ) (hR : Continuous R) (hRi : Function.Injective R)
    (hφ : Continuous φ) (hφi : Function.Injective φ) :
    HasRestrictedSummands (φ.prodMap (MonoidHom.id G)) := fun n σ hσ => by
  -- the image of the compact group is a group of matrices
  let u : G →* (Matrix (Fin n) (Fin n) ℂ)ˣ := (σ.comp (MonoidHom.inr H G)).toHomUnits
  have hu : Continuous u := Units.continuous_iff.2
    ⟨hσ.comp (continuous_const.prodMk continuous_id), by
      simp only [← map_inv]
      exact hσ.comp (continuous_const.prodMk continuous_inv)⟩
  have : CompactSpace u.range := isCompact_iff_compactSpace.1 (isCompact_range hu)
  let σ' : H × u.range →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun x => σ (x.1, 1) * x.2.1.val
      map_one' := by
        rw [Prod.fst_one, Prod.snd_one, ← Prod.one_eq_mk, map_one]
        exact one_mul _
      map_mul' := fun x y => by
        obtain ⟨x, _, g, rfl⟩ := x
        obtain ⟨y, _, h, rfl⟩ := y
        show σ (x * y, 1) * (σ (1, g) * σ (1, h)) = σ (x, 1) * σ (1, g) * (σ (y, 1) * σ (1, h))
        simp only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] }
  have hσ' : Continuous σ' := (hσ.comp (continuous_fst.prodMk continuous_const)).matrix_mul
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd))
  let R' : K × u.range →* Matrix (p ⊕ Fin n) (p ⊕ Fin n) ℂ := blockRep (R.comp (MonoidHom.fst _ _))
    ((Units.coeHom _).comp (u.range.subtype.comp (MonoidHom.snd _ _)))
  have hR' : Continuous R' := continuous_blockRep (hR.comp continuous_fst)
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd))
  have hRi' : Function.Injective R' := fun a b hab => by
    obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 hab
    exact Prod.ext (hRi h₁) (Subtype.ext (Units.ext h₂))
  obtain ⟨m, π, i, q, hπ, hqi, hi, hq⟩ := RestrictedRep.hasRestrictedSummands R' hR' hRi'
    (φ := φ.prodMap (MonoidHom.id u.range)) (hφ.prodMap continuous_id)
    (hφi.prodMap Function.injective_id) n σ' hσ'
  have hσσ : ∀ h, σ' (h.1, u.rangeRestrict h.2) = σ h := fun h => by
    show σ (h.1, 1) * σ (1, h.2) = σ h
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  exact ⟨m, π.comp ((MonoidHom.id K).prodMap u.rangeRestrict), i, q,
    hπ.comp (continuous_id.prodMap (hu.subtype_mk _)), hqi,
    fun h => (hi (h.1, u.rangeRestrict h.2)).trans (by rw [hσσ]),
    fun h => (by rw [← hσσ]; exact hq (h.1, u.rangeRestrict h.2))⟩

namespace CompactThom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary matrix with an entry of absolute value one has no other entry in its row and
column. -/
theorem apply_eq_zero_of_norm_eq_one {u : Matrix ι ι ℂ} (hu : u ∈ Matrix.unitaryGroup ι ℂ) {i : ι}
    (h : ‖u i i‖ = 1) {j : ι} (hj : j ≠ i) : u i j = 0 ∧ u j i = 0 := by
  have h₁ : ∑ k, ‖u i k‖ ^ 2 = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hu) i) i
    rw [star_eq_conjTranspose, mul_apply, one_apply_eq] at h
    have h' : ((∑ k, ‖u i k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]
      push_cast
      exact Finset.sum_congr rfl fun k _ => (Complex.mul_conj' (u i k)).symm
    exact_mod_cast h'
  have h₂ : ∑ k, ‖u k i‖ ^ 2 = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hu) i) i
    rw [star_eq_conjTranspose, mul_apply, one_apply_eq] at h
    have h' : ((∑ k, ‖u k i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]
      push_cast
      exact Finset.sum_congr rfl fun k _ => (Complex.conj_mul' (u k i)).symm
    exact_mod_cast h'
  have key : ∀ f : ι → ℂ, ‖f i‖ = 1 → ∑ k, ‖f k‖ ^ 2 = 1 → f j = 0 := fun f hf hs => by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => ‖f k‖ ^ 2)
      (Finset.subset_univ {i, j}) fun k _ _ => sq_nonneg _
    rw [Finset.sum_pair hj.symm, hs, hf] at hle
    have h0 : ‖f j‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact ⟨key (u i) h h₁, key (fun k => u k i) h h₂⟩

section block

variable {K : Type*} [Group K] (p : K →* Matrix.unitaryGroup ι ℂ) (s : Finset ι)

/-- A family of unitary matrices with a common block. -/
def HasBlock : Prop :=
  ∀ k i j, i ∈ s → j ∉ s → (p k : Matrix ι ι ℂ) i j = 0

variable {p s}

/-- The common block. -/
def blockHom (h : HasBlock p s) : K →* Matrix.unitaryGroup s ℂ :=
  have hmul : ∀ k l, ((p (k * l) : Matrix ι ι ℂ).submatrix Subtype.val Subtype.val :
      Matrix s s ℂ) = (p k : Matrix ι ι ℂ).submatrix Subtype.val Subtype.val *
        (p l : Matrix ι ι ℂ).submatrix Subtype.val Subtype.val := fun k l => by
    ext i j
    rw [map_mul, submatrix_apply, Matrix.UnitaryGroup.mul_val, mul_apply, mul_apply]
    refine (Finset.sum_subset (Finset.subset_univ s) fun x _ hx => ?_).symm.trans
      (Finset.sum_coe_sort s fun x => (p k : Matrix ι ι ℂ) i x * (p l : Matrix ι ι ℂ) x j).symm
    rw [h k i x i.2 hx, zero_mul]
  have hone : ((p 1 : Matrix ι ι ℂ).submatrix Subtype.val Subtype.val : Matrix s s ℂ) = 1 := by
    rw [map_one]
    exact submatrix_one _ Subtype.val_injective
  { toFun k := ⟨(p k : Matrix ι ι ℂ).submatrix Subtype.val Subtype.val,
      mem_unitaryGroup_iff.2 <| by
        have h1 := hmul k k⁻¹
        rw [mul_inv_cancel, hone, map_inv, ← Unitary.star_eq_inv] at h1
        exact h1.symm⟩
    map_one' := Subtype.ext hone
    map_mul' k l := Subtype.ext (hmul k l) }

/-- The common block depends continuously on the element. -/
theorem continuous_blockHom [TopologicalSpace K] (h : HasBlock p s) (hp : Continuous p) :
    Continuous (blockHom h) :=
  Continuous.subtype_mk ((continuous_subtype_val.comp hp).matrix_submatrix _ _) _

end block

/-- A unitary matrix extends by the identity. -/
theorem exists_extend_unitary (s : Finset ι) (u : Matrix.unitaryGroup s ℂ) :
    ∃ w : Matrix.unitaryGroup ι ℂ, (∀ i j : s, (w : Matrix ι ι ℂ) i j = (u : Matrix s s ℂ) i j) ∧
      ∀ i j, i ≠ j → ¬ (i ∈ s ∧ j ∈ s) → (w : Matrix ι ι ℂ) i j = 0 := by
  let e : s ⊕ {x // x ∉ s} ≃ ι := Equiv.sumCompl (· ∈ s)
  let F : Matrix (s ⊕ {x // x ∉ s}) (s ⊕ {x // x ∉ s}) ℂ :=
    fromBlocks (u : Matrix s s ℂ) 0 0 1
  have hF : F * star F = 1 := by
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [← star_eq_conjTranspose, mem_unitaryGroup_iff.1 u.2]
  refine ⟨⟨F.submatrix e.symm e.symm, mem_unitaryGroup_iff.2 ?_⟩, fun i j => ?_,
    fun i j hij h => ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
      ← star_eq_conjTranspose, hF, submatrix_one_equiv]
  · have h (i : s) : e.symm i = Sum.inl i := e.symm_apply_eq.2 rfl
    change F (e.symm i) (e.symm j) = _
    rw [h, h]
    rfl
  · obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    change F (e.symm (e a)) (e.symm (e b)) = 0
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rcases a with a | a <;> rcases b with b | b
    · exact absurd ⟨a.2, b.2⟩ h
    · rfl
    · rfl
    · exact one_apply_ne fun h => hij (by rw [h])

end CompactThom

namespace SpinorModule

section Lines

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [MulAction K V] [ContinuousSMul K V] {q : V → ℝ}
  (S : SpinorModule K V q) {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]

/-- **The Thom isomorphism of a compact group that acts by characters.** -/
theorem thomHom_bijective_of_lines {n : ℕ} {χ : Fin n → (K →ₜ* Circle)} (e : V ≃L[ℝ] (Fin n → ℂ))
    (he : ∀ (g : K) v i, e (g • v) i = (χ i g : ℂ) * e v i) (hq : ∀ v, q v = linesNorm (e v))
    (α : AlgAction K A) : Function.Bijective (S.thomHom α) := by
  let f : V ≃ₜ LinesSpace χ :=
    e.toHomeomorph.trans (Homeomorph.piCongrRight fun i => WeightLine.toComplex (χ i)).symm
  have hf : ∀ v, linesCoord (f v) = e v := fun v => funext fun i =>
    (WeightLine.toComplex (χ i)).apply_symm_apply (e v i)
  have hfe : ∀ (g : K) v, f (g • v) = g • f v := fun g v => funext fun i =>
    (WeightLine.toComplex (χ i)).injective <| by
      rw [Pi.smul_apply, WeightLine.toComplex_smul]
      exact ((congrFun (hf (g • v)) i).trans (he g v i)).trans
        (congrArg _ (congrFun (hf v) i).symm)
  have hL := S.isLinearSymbol e he hq
  have hclass : equivariantK0.map (onePointPullback f)
      (onePointPullback_onePointAction hfe (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (hL.isProperSymbol.symbolClass S.continuous_evenRep S.continuous_oddRep) =
      S.scalarThomClass := by
    rw [hL.isProperSymbol.map_symbolClass_comp f hfe]
    suffices ∀ c q', c = S.halfClifford → q' = q →
        ∀ h : IsProperSymbol S.evenRep S.oddRep c q',
          h.symbolClass S.continuous_evenRep S.continuous_oddRep = S.scalarThomClass from
      this _ _ (funext fun v => by simp [linesClifford, hf])
        (funext fun v => by rw [hf, hq]) _
    rintro c q' rfl rfl h
    rfl
  have key : ∀ y, α.k0EquivSpaceHomeomorph f hfe (α.thomHom
      (hL.isProperSymbol.map_infty_symbolClass S.continuous_evenRep S.continuous_oddRep) y) =
        S.thomHom α y := fun y => by
    refine α.sectionsHom_injective V ?_
    rw [α.sectionsHom_k0EquivSpaceHomeomorph, α.sectionsHom_thomHom, thomHom, α.sectionsHom_thomHom,
      map_onePointPullback_exteriorMul (he := hfe), hclass]
  rw [← show _ = ⇑(S.thomHom α) from funext key]
  exact (AddEquiv.bijective _).comp (hL.thomHom_bijective α (S.card_parts e))

end Lines

section Unitary

open CompactThom

universe u

variable {N : ℕ} {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
  [LocallyCompactSpace V] {q : V → ℝ} {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] {d : Type*} [Fintype d]
  [DecidableEq d]

/-- **The Thom isomorphism of the groups that act by a block and a diagonal matrix**, by induction
on the size of the block. -/
theorem thomHom_bijective_of_block (e : V ≃L[ℝ] (Fin N → ℂ)) (hq : ∀ v, q v = linesNorm (e v))
    (s : Finset (Fin N)) :
    ∀ {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [MulAction (K × G) V] [ContinuousSMul (K × G) V] (R : K →* Matrix d d ℂ),
      Continuous R → Function.Injective R → ∀ p : K →* Matrix.unitaryGroup (Fin N) ℂ,
      Continuous p → (∀ (k : K × G) v, e (k • v) = (p k.1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ e v) →
      (∀ w, w ∈ Set.range p ↔ ∀ i j, i ≠ j → ¬ (i ∈ s ∧ j ∈ s) →
        (w : Matrix (Fin N) (Fin N) ℂ) i j = 0) →
      ∀ (S : SpinorModule (K × G) V q) (α : AlgAction (K × G) A),
        Function.Bijective (S.thomHom α) := by
  induction s using Finset.induction_on with
  | empty =>
    intro K _ _ _ _ _ _ R hR hRi p hp he hr S α
    have h0 : ∀ k i j, i ≠ j → (p k : Matrix (Fin N) (Fin N) ℂ) i j = 0 := fun k i j hij =>
      (hr (p k)).1 ⟨k, rfl⟩ i j hij fun h => Finset.notMem_empty i h.1
    have hd : ∀ k, (p k : Matrix (Fin N) (Fin N) ℂ) =
        diagonal fun i => (p k : Matrix (Fin N) (Fin N) ℂ) i i := fun k =>
      (IsDiag.diagonal_diag fun i j hij => h0 k i j hij).symm
    have hmul : ∀ k l i, (p (k * l) : Matrix (Fin N) (Fin N) ℂ) i i =
        (p k : Matrix (Fin N) (Fin N) ℂ) i i * (p l : Matrix (Fin N) (Fin N) ℂ) i i :=
      fun k l i => by
        rw [map_mul, UnitaryGroup.mul_val, hd k, hd l, diagonal_mul_diagonal, diagonal_apply_eq,
          diagonal_apply_eq, diagonal_apply_eq]
    have hone : ∀ i, (p 1 : Matrix (Fin N) (Fin N) ℂ) i i = 1 := fun i => by
      rw [map_one]
      exact one_apply_eq i
    have hnorm : ∀ k i, (p k : Matrix (Fin N) (Fin N) ℂ) i i ∈ Submonoid.unitSphere ℂ :=
      fun k i => by
        have h := hmul k k⁻¹ i
        rw [mul_inv_cancel, hone, map_inv, ← Unitary.star_eq_inv] at h
        have h' := congrArg norm h
        rw [norm_one, norm_mul, show ((star (p k) : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) i i = star ((p k : Matrix (Fin N) (Fin N) ℂ) i i) from rfl,
          norm_star] at h'
        refine mem_sphere_zero_iff_norm.2 ?_
        nlinarith [norm_nonneg ((p k : Matrix (Fin N) (Fin N) ℂ) i i)]
    let χ (i : Fin N) : K × G →ₜ* Circle :=
      { toFun k := ⟨(p k.1 : Matrix (Fin N) (Fin N) ℂ) i i, hnorm k.1 i⟩
        map_one' := Subtype.ext (hone i)
        map_mul' k l := Subtype.ext (hmul k.1 l.1 i)
        continuous_toFun := Continuous.subtype_mk
          ((continuous_subtype_val.comp (hp.comp continuous_fst)).matrix_elem i i) _ }
    refine S.thomHom_bijective_of_lines (χ := χ) e (fun k v i => ?_) hq α
    rw [he, hd k.1, mulVec_diagonal]
    rfl
  | insert i₀ s hi ih =>
    intro K _ _ _ _ _ _ R hR hRi p hp he hr S α
    have hb : HasBlock p (insert i₀ s) := fun k i j hi hj =>
      (hr (p k)).1 ⟨k, rfl⟩ i j (fun h => hj (h ▸ hi)) fun h => hj h.2
    have hbs : Function.Surjective (blockHom hb) := fun u => by
      obtain ⟨w, hw, hw'⟩ := exists_extend_unitary (insert i₀ s) u
      obtain ⟨k, rfl⟩ := (hr w).2 hw'
      exact ⟨k, Subtype.ext (Matrix.ext hw)⟩
    -- the subgroup of the elements with a block of size one at `i₀`
    let D : Matrix.unitaryGroup (Fin N) ℂ := ⟨diagonal fun i => if i = i₀ then -1 else 1,
      mem_unitaryGroup_iff.2 <| by
        rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
          ← diagonal_one]
        congr 1
        funext i
        by_cases h : i = i₀ <;> simp [h]⟩
    have hD : ∀ w : Matrix.unitaryGroup (Fin N) ℂ, w ∈ Subgroup.centralizer {D} ↔
        ∀ j, j ≠ i₀ → (w : Matrix (Fin N) (Fin N) ℂ) i₀ j = 0 ∧
          (w : Matrix (Fin N) (Fin N) ℂ) j i₀ = 0 := fun w => by
      rw [Subgroup.mem_centralizer_singleton_iff, Subtype.ext_iff, UnitaryGroup.mul_val,
        UnitaryGroup.mul_val, ← Matrix.ext_iff]
      simp only [D, mul_diagonal, diagonal_mul]
      refine ⟨fun h j hj => ⟨?_, ?_⟩, fun h i j => ?_⟩
      · have h1 := h i₀ j
        rw [if_pos rfl, if_neg hj] at h1
        linear_combination (1 / 2 : ℂ) * h1
      · have h1 := h j i₀
        rw [if_pos rfl, if_neg hj] at h1
        linear_combination (-1 / 2 : ℂ) * h1
      · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · rw [hi, hj, mul_comm]
        · rw [hi, (h j hj).1, mul_zero, zero_mul]
        · rw [hj, (h i hi).2, mul_zero, zero_mul]
        · rw [if_neg hi, if_neg hj, mul_comm]
    let H : Subgroup K := (Subgroup.centralizer {D}).comap p
    have hHc : CompactSpace H := isCompact_iff_compactSpace.1
      ((Set.isClosed_centralizer {D}).preimage hp).isCompact
    let ψ : H × G →* K × G := H.subtype.prodMap (MonoidHom.id G)
    have hψ : Continuous ψ := continuous_subtype_val.prodMap continuous_id
    let _ : MulAction (H × G) V := MulAction.compHom V ψ
    have : ContinuousSMul (H × G) V :=
      ⟨(continuous_smul (M := K × G) (X := V)).comp
        ((hψ.comp continuous_fst).prodMk continuous_snd)⟩
    refine S.thomHom_bijective_of_comap ψ hψ (fun _ _ => rfl) α
      ((generatesUnit_unitaryStates ⟨i₀, Finset.mem_insert_self i₀ s⟩).comap
        (q := (blockHom hb).comp (MonoidHom.fst K G))
        ((continuous_blockHom hb hp).comp continuous_fst) (hbs.comp Prod.fst_surjective))
      (fun k hk => ⟨(⟨k.1, ?_⟩, k.2), rfl⟩)
      (hasRestrictedSummands_prodMap R hR hRi continuous_subtype_val Subtype.val_injective)
      (ih (R.comp H.subtype) (hR.comp continuous_subtype_val) (hRi.comp Subtype.val_injective)
        (p.comp H.subtype) (hp.comp continuous_subtype_val) (fun k v => he (ψ k) v)
        (fun w => ⟨?_, fun hw => ?_⟩) _ _)
    · exact (hD (p k.1)).2 fun j hj => apply_eq_zero_of_norm_eq_one (p k.1).2 hk hj
    · rintro ⟨k, rfl⟩ i j hij h
      have hk := (hD (p k)).1 k.2
      by_cases h' : i ∈ insert i₀ s ∧ j ∈ insert i₀ s
      · by_cases hi₀ : i = i₀
        · exact hi₀ ▸ (hk j fun h => hij (hi₀.trans h.symm)).1
        · by_cases hj₀ : j = i₀
          · exact hj₀ ▸ (hk i hi₀).2
          · exact absurd ⟨Finset.mem_of_mem_insert_of_ne h'.1 hi₀,
              Finset.mem_of_mem_insert_of_ne h'.2 hj₀⟩ h
      · exact (hr _).1 ⟨k, rfl⟩ i j hij h'
    · obtain ⟨k, rfl⟩ := (hr w).2 fun i j hij h => hw i j hij fun h' =>
        h ⟨Finset.mem_insert_of_mem h'.1, Finset.mem_insert_of_mem h'.2⟩
      exact ⟨⟨k, (hD (p k)).2 fun j hj => ⟨hw i₀ j hj.symm fun h => hi h.1,
        hw j i₀ hj fun h => hi h.2⟩⟩, rfl⟩

/-- **The Thom isomorphism of a compact group that maps onto a unitary group**, for its action on
complex space, and of the products with other compact groups. -/
theorem thomHom_bijective_of_surjective {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MulAction (K × G) V] [ContinuousSMul (K × G) V]
    (S : SpinorModule (K × G) V q) (R : K →* Matrix d d ℂ) (hR : Continuous R)
    (hRi : Function.Injective R) (p : K →* Matrix.unitaryGroup (Fin N) ℂ) (hp : Continuous p)
    (hps : Function.Surjective p) (e : V ≃L[ℝ] (Fin N → ℂ))
    (he : ∀ (k : K × G) v, e (k • v) = (p k.1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ e v)
    (hq : ∀ v, q v = linesNorm (e v)) (α : AlgAction (K × G) A) :
    Function.Bijective (S.thomHom α) :=
  thomHom_bijective_of_block e hq Finset.univ R hR hRi p hp he
    (fun w => ⟨fun _ _ _ _ h => absurd ⟨Finset.mem_univ _, Finset.mem_univ _⟩ h,
      fun _ => hps w⟩) S α

end Unitary

end SpinorModule

end KTheory
