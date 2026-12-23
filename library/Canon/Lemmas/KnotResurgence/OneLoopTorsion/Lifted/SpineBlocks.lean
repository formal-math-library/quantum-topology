/-
The blocks of the spine over the group ring are the complex of the spine of a decoration.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SpineChains
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SpineTorsion
import Canon.Lemmas.Torsion.BlockVectors
import Canon.Lemmas.Torsion.MappingCone

/-!
# The twisted spine

Let the transitions of a decoration in the adjoint representation be the images of the loops
through the sides.  Then the blocks of the differentials of the spine over the group ring are the
differentials of the spine of the decoration, so its torsion is known.

* `TuraevViro.GluedTetrahedra.spineBlocks`: the blocks.
* `TuraevViro.GluedTetrahedra.Decoration.spineBlocks_zero_mulVec`,
  `TuraevViro.GluedTetrahedra.Decoration.spineBlocks_one_mulVec_discChain`: the differentials.
* `TuraevViro.GluedTetrahedra.Decoration.exists_torsion_sq_spineBlocks`: the torsion.
-/

noncomputable section

open Function Equiv Matrix Torsion
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace Torsion

universe u

variable {F : Type u} [Field F] {ι : ℕ → Type} [∀ n, Fintype (ι n)]
  (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0) {N : ℕ → ℕ}
  (e : ∀ n, ι n ≃ Fin (N n))

/-- The vector with given coordinates in the basis of a complex of matrices. -/
theorem matrixBasis_symm (n : ℕ) (x : ι n → F) :
    (matrixBasis M hM e n).equivFun.symm (fun j => x ((e n).symm j)) = x := by
  refine (congrArg (matrixBasis M hM e n).equivFun.symm (funext fun j => ?_)).trans
    ((matrixBasis M hM e n).equivFun.symm_apply_apply x)
  exact ((Module.Basis.equivFun_apply (matrixBasis M hM e n) x ▸
    matrixBasis_repr M hM e n x j :)).symm

/-- The differential of a complex of matrices in the coordinates of its bases. -/
theorem matrixComplex_d_symm (n : ℕ) (x : ι (n + 1) → F) :
    ((matrixComplex M hM).d (n + 1) n).hom
        ((matrixBasis M hM e (n + 1)).equivFun.symm fun j => x ((e (n + 1)).symm j)) =
      (matrixBasis M hM e n).equivFun.symm fun j => (M n *ᵥ x) ((e n).symm j) := by
  rw [matrixBasis_symm M hM e (n + 1) x, matrixBasis_symm M hM e n (M n *ᵥ x),
    matrixComplex_d_apply]

end Torsion

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (h : T.IsOrientedIdeal)
  (R : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) ℂ)

/-- The blocks of the differentials of the spine. -/
def spineBlocks (n : ℕ) : Matrix (T.SpineCell n × Fin 3) (T.SpineCell (n + 1) × Fin 3) ℂ :=
  Matrix.comp _ _ _ _ ℂ ((spineMatrix γ h n).map (representationBlocks R))

/-- The blocks compose to zero. -/
theorem spineBlocks_mul (n : ℕ) : spineBlocks γ h R n * spineBlocks γ h R (n + 1) = 0 :=
  comp_map_mul_eq_zero (representationBlocks R) (spineMatrix γ h) (spineMatrix_mul γ h) n

/-- A multiple of a group element acts by the multiple of its matrix. -/
theorem representationBlocks_single_mulVec (g : FundamentalGroup M x₀) (a : ℤ) (P : Fin 3 → ℂ) :
    representationBlocks R (MonoidAlgebra.single g a) *ᵥ P = (a : ℂ) • (R g *ᵥ P) := by
  rw [representationBlocks_single, smul_mulVec, Int.cast_smul_eq_zsmul]

include h in
/-- A sum over all wedges is the sum over the cycles and their reversals. -/
theorem sum_wedge {A : Type*} [AddCommMonoid A] (H : T.Wedge → A) :
    ∑ s, H s = ∑ e, ∑ i ∈ Finset.range (edgeLength h e),
      (H ((nextWedge h)^[i] (repWedge e)) +
        H (Wedge.reverse T ((nextWedge h)^[i] (repWedge e)))) := by
  let u : (Σ e : T.Edge, Fin (edgeLength h e)) → T.Wedge :=
    fun x => (nextWedge h)^[(x.2 : ℕ)] (repWedge x.1)
  let φ : (Σ e : T.Edge, Fin (edgeLength h e)) × Bool → T.Wedge :=
    fun x => if x.2 then Wedge.reverse T (u x.1) else u x.1
  have hφ : Bijective φ := by
    refine ⟨fun x y hxy => ?_, fun s => ?_⟩
    · have hor : ∀ z, u z.1 = φ z ∨ u z.1 = Wedge.reverse T (φ z) := fun z => by
        rcases z with ⟨z, _ | _⟩
        · exact Or.inl rfl
        · exact Or.inr (Wedge.reverse_reverse T _).symm
      obtain ⟨hex, hpx, hfx⟩ := place_eq h x.1.2.2 (hor x)
      obtain ⟨hey, hpy, hfy⟩ := place_eq h y.1.2.2 (hor y)
      obtain ⟨⟨e, i⟩, b⟩ := x
      obtain ⟨⟨e', i'⟩, b'⟩ := y
      obtain rfl : e = e' := hex.symm.trans ((congrArg (Wedge.edgeClass T) hxy).trans hey)
      obtain rfl : i = i' := Fin.ext (hpx.symm.trans ((congrArg (place h) hxy).trans hpy))
      have hne : ∀ s : T.Wedge, Wedge.reverse T s ≠ s := fun s hs => by
        have h0 : (Wedge.reverse T s).2.1 0 = s.2.1 0 := by rw [hs]
        simp [Wedge.reverse, Perm.mul_apply, swap_apply_def] at h0
      cases b <;> cases b'
      · rfl
      · exact absurd hxy.symm (hne _)
      · exact absurd hxy (hne _)
      · rfl
    · obtain ⟨i, hi, e⟩ := exists_iterate_eq h s
      rcases e with e | e
      · exact ⟨(⟨_, i, hi⟩, false), e⟩
      · exact ⟨(⟨_, i, hi⟩, true), by simp [φ, u, e, Wedge.reverse_reverse]⟩
  rw [← hφ.sum_comp H, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Fintype.sum_bool, add_comm]
    simp [φ, u]

namespace Decoration

variable (D : T.Decoration) {R} (hA : ∀ t b, D.adTrans t b = R (T.sideLoop γ t b))

include hA in
/-- A parallel section is carried by the labels. -/
theorem parallel_eq_label {Y : T.Wedge → Fin 3 → ℂ} (hY : T.IsParallelSection h D.adTrans Y)
    (e : T.Edge) (i : ℕ) : Y ((nextWedge h)^[i] (repWedge e)) =
      R (wedgeLabel γ h ((nextWedge h)^[i] (repWedge e))) *ᵥ Y (repWedge e) := by
  induction i with
  | zero => simp [wedgeLabel_repWedge]
  | succ i ih =>
    rw [iterate_succ_apply', hY.next, hA, wedgeLabel_nextWedge, map_mul, ih, mulVec_mulVec]

include hA in
/-- **The first differential.** -/
theorem spineBlocks_zero_mulVec (X : T.Face → Fin 3 → ℂ) :
    spineBlocks γ h R 0 *ᵥ (fun p => X p.1 p.2) =
      fun q => T.spineBoundaryOne D.adTrans X q.1 q.2 := by
  rw [eq_sum_blockVec (representationBlocks R) fun p : T.Face × Fin 3 => X p.1 p.2, spineBlocks]
  rw [mulVec_sum]
  funext ⟨t, l⟩
  simp only [Finset.sum_apply, comp_map_mulVec_blockVec]
  show _ = (-∑ b, _ : Fin 3 → ℂ) l
  have hcol : ∀ f : T.Face, (spineMatrix γ h 0) *ᵥ (Pi.single f 1 : T.SpineCell 1 → LoopRing x₀) =
      spinePoint (T.side (f, true)).1 (T.crossingLoop γ f) -
        spinePoint (T.side (f, false)).1 1 := fun f => by
    have := spineMatrix_mulVec_spineEdge γ h f 1 1
    rw [one_smul, mul_one, spineEdge, ← MonoidAlgebra.one_def] at this
    exact this
  let F : T.Tet × Fin 4 → ℂ := fun x =>
    if (T.side.symm x).2
    then (D.adTrans (T.side ((T.side.symm x).1, false)).1 (T.side ((T.side.symm x).1, false)).2 *ᵥ
      X (T.side.symm x).1) l
    else -X (T.side.symm x).1 l
  have hrhs : (-∑ b, if (T.side.symm (t, b)).2
      then -(D.adTrans (T.side ((T.side.symm (t, b)).1, false)).1
        (T.side ((T.side.symm (t, b)).1, false)).2 *ᵥ X (T.side.symm (t, b)).1)
      else X (T.side.symm (t, b)).1 : Fin 3 → ℂ) l =
      ∑ x : T.Tet × Fin 4, if x.1 = t then F x else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t (fun x _ hx => Finset.sum_eq_zero fun b _ =>
        if_neg hx) (fun hn => absurd (Finset.mem_univ t) hn), Pi.neg_apply, Finset.sum_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [F, if_true]
    split_ifs <;> simp
  rw [hrhs, ← Equiv.sum_comp T.side, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hcol, blockVec_sub, Pi.sub_apply, Fintype.sum_bool]
  simp only [spinePoint, blockVec_single, F, Equiv.symm_apply_apply, Bool.false_eq_true,
    representationBlocks_single_mulVec, Int.cast_one, one_smul, if_false, if_true, map_one,
    one_mulVec, hA, T.sideLoop_side_false, eq_comm (a := t)]
  split_ifs <;> simp [sub_eq_add_neg]

include hA in
/-- **The second differential** on a parallel section. -/
theorem spineBlocks_one_mulVec {Y : T.Wedge → Fin 3 → ℂ}
    (hY : T.IsParallelSection h D.adTrans Y) :
    spineBlocks γ h R 1 *ᵥ (fun p => Y (repWedge p.1) p.2) =
      fun q => T.spineBoundaryTwo Y q.1 q.2 := by
  rw [eq_sum_blockVec (representationBlocks R)
    fun p : T.Edge × Fin 3 => Y (repWedge p.1) p.2, spineBlocks, mulVec_sum]
  funext ⟨f, l⟩
  simp only [Finset.sum_apply, comp_map_mulVec_blockVec]
  set t := (T.side (f, false)).1
  set b := (T.side (f, false)).2
  have htwo : T.spineBoundaryTwo Y f l =
      ∑ s : T.Wedge, if s.1 = t ∧ s.2.1 2 = b then Y s l else 0 := by
    show (∑ π : {π : Perm (Fin 4) // Perm.sign π = 1} with π.1 2 = b, Y (t, π)) l = _
    rw [Finset.sum_apply, Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single t (fun x _ hx => Finset.sum_eq_zero fun π _ => if_neg fun c => hx c.1)
        (fun hn => absurd (Finset.mem_univ t) hn)]
    exact Finset.sum_congr rfl fun π _ => if_congr (by simp) rfl rfl
  rw [htwo, sum_wedge h]
  refine Finset.sum_congr rfl fun e _ => ?_
  set u : ℕ → T.Wedge := fun i => (nextWedge h)^[i] (repWedge e) with hu
  have hcol : (spineMatrix γ h 1) *ᵥ (Pi.single e 1 : T.SpineCell 2 → LoopRing x₀) =
      arcChain γ h e (edgeLength h e) := by
    have := spineMatrix_mulVec_single_disc γ h e 1 1
    rw [one_smul, translate_one, ← MonoidAlgebra.one_def] at this
    exact this
  -- the wedge leaves through the first side, or the next one enters through it
  let H₁ : T.Wedge → ℂ := fun s => if s.1 = t ∧ s.2.1 2 = b then Y s l else 0
  let H₂ : T.Wedge → ℂ := fun s => if s.1 = t ∧ s.2.1 3 = b then Y s l else 0
  have hstep : ∀ i, blockVec (representationBlocks R) (stepChain γ h (u i))
      (Y (repWedge e)) (f, l) = H₁ (u i) - H₂ (u (i + 1)) := by
    intro i
    obtain ⟨g, c, hg⟩ := T.exists_side_eq ((u i).1, (u i).2.1 2)
    have hsymm : T.side.symm ((u i).1, (u i).2.1 2) = (g, c) := by
      rw [← hg, Equiv.symm_apply_apply]
    have h3 := nextWedge_three h (u i)
    rw [show (u i).1 = (T.side (g, c)).1 by rw [hg],
      show (u i).2.1 2 = (T.side (g, c)).2 by rw [hg]] at h3
    have hnext : u (i + 1) = nextWedge h (u i) := iterate_succ_apply' _ _ _
    have hiff : ∀ (x : T.Tet) (y : Fin 4) (g : T.Face) (c : Bool), T.side (g, c) = (x, y) →
        ((x = t ∧ y = b) ↔ (g = f ∧ c = false)) := fun x y g c hxy => by
      constructor
      · rintro ⟨rfl, rfl⟩
        exact Prod.ext_iff.1 (T.side.injective (hxy.trans rfl : T.side (g, c) = T.side (f, false)))
      · rintro ⟨rfl, rfl⟩
        exact ⟨congrArg Prod.fst hxy.symm, congrArg Prod.snd hxy.symm⟩
    have e₁ : H₁ (u i) = if g = f ∧ c = false then Y (u i) l else 0 :=
      if_congr (hiff _ _ g c hg) rfl rfl
    have e₂ : H₂ (u (i + 1)) = if g = f ∧ c = true then Y (u (i + 1)) l else 0 := by
      refine if_congr ?_ rfl rfl
      rw [hnext]
      cases c
      · rw [T.neighbourSide_side_false] at h3
        rw [hiff _ _ g true h3.symm]
        simp
      · rw [T.neighbourSide_side_true] at h3
        rw [hiff _ _ g false h3.symm]
        simp
    rw [e₁, e₂, stepChain, hsymm]
    cases c
    · rw [if_neg Bool.false_ne_true, spineEdge, blockVec_single]
      simp only [representationBlocks_single_mulVec, Int.cast_one, one_smul, eq_comm (a := f)]
      rw [show Y (u i) = _ from D.parallel_eq_label γ h hA hY e i]
      simp [u]
    · rw [if_pos rfl, spineEdge, blockVec_single]
      simp only [representationBlocks_single_mulVec, Int.cast_neg, Int.cast_one, eq_comm (a := f),
        ← hnext]
      rw [← D.parallel_eq_label γ h hA hY e (i + 1)]
      by_cases hgf : g = f <;> simp [hgf, u]
  rw [hcol, arcChain, blockVec_sum, Finset.sum_apply,
    Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_sub_distrib]
  have hrev : ∀ s, (if (Wedge.reverse T s).1 = t ∧ (Wedge.reverse T s).2.1 2 = b
      then Y (Wedge.reverse T s) l else 0) = -H₂ s := fun s => by
    have e2 : (Wedge.reverse T s).2.1 2 = s.2.1 3 := by
      simp [Wedge.reverse, Perm.mul_apply, swap_apply_def]
    rw [e2, hY.reverse]
    show (if s.1 = t ∧ s.2.1 3 = b then (-Y s) l else 0) =
      -(if s.1 = t ∧ s.2.1 3 = b then Y s l else 0)
    split_ifs <;> simp
  simp only [hrev, ← sub_eq_add_neg, Finset.sum_sub_distrib, H₁]
  congr 1
  have hloop : H₂ (u (edgeLength h e)) = H₂ (u 0) := by
    simp only [hu, iterate_edgeLength, iterate_zero, id]
  have h1 := Finset.sum_range_succ' (fun i => H₂ (u i)) (edgeLength h e)
  have h2 := Finset.sum_range_succ (fun i => H₂ (u i)) (edgeLength h e)
  rw [h1, hloop] at h2
  exact add_right_cancel h2

include hA in
/-- The second differential on weights on the discs. -/
theorem spineBlocks_one_mulVec_discChain (x : T.CuspVertex ⊕ T.Edge → ℂ) :
    spineBlocks γ h R 1 *ᵥ D.discChain x = fun q =>
      D.faceVec (D.edgeFlux (x ∘ Sum.inr) - T.boundaryFlux (x ∘ Sum.inl)) q.1 q.2 := by
  rw [← D.spineBoundaryTwo_edgeSection]
  exact D.spineBlocks_one_mulVec γ h hA (D.isParallelSection_edgeSection h _ _)

include hA in
/-- **The torsion of the twisted spine.** -/
theorem exists_torsion_sq_spineBlocks {n : ℕ} (hT : T.IsTorusCusped) (e : T.Tet ≃ T.Edge)
    (r : Fin n ↪ T.Tet) (L : Fin n → T.CuspLoop) (c : Fin n ≃ T.Cusp)
    (hc : ∀ k, T.cuspAt ((L k).step 0).1 (((L k).step 0).2 0) = c k)
    (hinc : (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet = 4)
    (htr : ∀ k, T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L k))) ≠ 0)
    (hdet : (D.scaledMatrix e r L).det ≠ 0) {N : ℕ → ℕ}
    (eN : ∀ i, T.SpineCell i × Fin 3 ≃ Fin (N i)) :
    ∃ (hb : ∀ i, Module.Basis (Fin (if i = 1 ∨ i = 2 then n else 0)) ℂ
        ((matrixComplex (spineBlocks γ h R) (spineBlocks_mul γ h R)).homology i))
      (y₁ : Fin n → (matrixComplex (spineBlocks γ h R) (spineBlocks_mul γ h R)).cycles 1)
      (y₂ : Fin n → (matrixComplex (spineBlocks γ h R) (spineBlocks_mul γ h R)).cycles 2),
      (∀ k, ((matrixComplex (spineBlocks γ h R) (spineBlocks_mul γ h R)).iCycles 1).hom (y₁ k) =
            (fun q => D.faceVec (T.complexFlux (loopFlux (L k))) q.1 q.2) ∧
          ((matrixComplex (spineBlocks γ h R) (spineBlocks_mul γ h R)).homologyπ 1).hom (y₁ k) =
            hb 1 (Fin.cast (by simp) k)) ∧
        (∀ k, ((matrixComplex (spineBlocks γ h R) (spineBlocks_mul γ h R)).iCycles 2).hom (y₂ k) =
            D.discChain (Sum.elim (fun v => if CuspVertex.cusp T v = c k then 1 else 0) 0) ∧
          ((matrixComplex (spineBlocks γ h R) (spineBlocks_mul γ h R)).homologyπ 2).hom (y₂ k) =
            hb 2 (Fin.cast (by simp) k)) ∧
        torsion _ (matrixBasis (spineBlocks γ h R) (spineBlocks_mul γ h R) eN) hb ^ 2 =
          ((D.scaledMatrix e r L).det / (2 * ∏ x, D.edgeAreaSq x)) ^ 2 := by
  have hlen : ∀ i, 2 < i → N i = 0 := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    have := Fintype.card_congr (eN (j + 3))
    simpa using this.symm
  obtain ⟨hb, y₁, y₂, h1, h2, ht⟩ := D.exists_torsion_sq_spine hT e r L c hc hinc htr hdet
    (matrixComplex (spineBlocks γ h R) (spineBlocks_mul γ h R))
    (matrixBasis (spineBlocks γ h R) (spineBlocks_mul γ h R) eN) hlen (eN 0) (eN 1) (eN 2)
    (fun X => ((matrixComplex_d_symm _ _ eN 0 fun p => X p.1 p.2).trans (by
      rw [D.spineBlocks_zero_mulVec γ h hA X])))
    (fun x => ((matrixComplex_d_symm _ _ eN 1 (D.discChain x)).trans (by
      rw [D.spineBlocks_one_mulVec_discChain γ h hA x])))
  exact ⟨hb, y₁, y₂,
    fun k => ⟨(h1 k).1.trans (matrixBasis_symm _ _ eN 1
      fun q => D.faceVec (T.complexFlux (loopFlux (L k))) q.1 q.2), (h1 k).2⟩,
    fun k => ⟨(h2 k).1.trans (matrixBasis_symm _ _ eN 2 _), (h2 k).2⟩, ht⟩

end Decoration

end TuraevViro.GluedTetrahedra

end
