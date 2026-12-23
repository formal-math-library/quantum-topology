/-
Strips cut into pieces by orthogonal idempotents.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerFreeness

/-!
# Strips cut by orthogonal idempotents

Freeness for each member of a finite orthogonal family of idempotents gives freeness for their
sum. If the idempotent of a corner is such a sum, then the pieces of a strip cut by the family on
the left decide the vanishing of higher `Tor` and the bijectivity of the product with strips of the
ring above.

## Main results

* `FloerLinks.Webster.IsLeftFree.sum`: freeness for the sum.
* `FloerLinks.Webster.Strip.isTorAcyclic_of_pieces`,
  `FloerLinks.Webster.Strip.pullHom_bijective_of_pieces`: the properties from the pieces.
-/

noncomputable section

universe u v w

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable {B R : Type u} [Ring B] [Ring R] {κ : Type w} [Fintype κ]

/-- Freeness for an orthogonal family of idempotents gives freeness for their sum. -/
theorem IsLeftFree.sum {j : B →ₙ+* R} {e : R} {ε : κ → R} {ι : κ → Type v} {a : ∀ t, ι t → B}
    {b : ∀ t, ι t → R} (h : ∀ t, IsLeftFree j (ε t) (a t) (b t))
    (hid : ∀ t, IsIdempotentElem (ε t)) (hort : Pairwise fun s t => ε s * ε t = 0)
    (he : ∑ t, ε t = e) :
    IsLeftFree j e (fun m : Σ t, ι t => a m.1 m.2) (fun m => b m.1 m.2) where
  idem m := (h m.1).idem m.2
  mul_right m := by
    rw [← he, ← (h m.1).mul_right m.2, mul_assoc, Finset.mul_sum, Finset.sum_eq_single m.1]
    · rw [(hid m.1).eq]
    · intro t _ ht
      exact hort ht.symm
    · simp
  left_mul m := (h m.1).left_mul m.2
  exists_coeff y h₁ h₂ := by
    classical
    choose c hc hs using fun t => (h t).exists_coeff (y * ε t) (by rw [← mul_assoc, h₁])
      (by rw [mul_assoc, (hid t).eq])
    refine ⟨Finsupp.sigmaFinsuppEquivPiFinsupp.symm c, fun m => ?_, ?_⟩
    · obtain ⟨t, m⟩ := m
      exact hc t m
    · have key : ∀ t, Finsupp.split (Finsupp.sigmaFinsuppEquivPiFinsupp.symm c) t = c t := fun t =>
        Finsupp.ext fun m => Finsupp.split_apply _ _ _
      rw [Finsupp.sigma_sum, Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_]
      · simp only [key]
        rw [Finset.sum_congr rfl fun t _ => hs t, ← Finset.mul_sum, he, h₂]
      · rw [show Finsupp.split (Finsupp.sigmaFinsuppEquivPiFinsupp.symm c) t = 0 from
          by_contra fun h0 => ht ((Finsupp.mem_splitSupport_iff_nonzero _ t).2 h0)]
        exact Finsupp.sum_zero_index
  eq_zero c hc hs := by
    classical
    have key : ∀ t, (Finsupp.split c t).sum (fun m x => j x * b t m) = 0 := fun t => by
      have h1 := congrArg (· * ε t) hs
      rw [zero_mul, Finsupp.sigma_sum, Finset.sum_mul, Finset.sum_eq_single t] at h1
      · rw [← h1, Finsupp.sum_mul]
        exact Finsupp.sum_congr fun m _ => by rw [mul_assoc, (h t).mul_right]
      · intro s _ hst
        rw [Finsupp.sum_mul]
        refine Finset.sum_eq_zero fun m _ => ?_
        dsimp only
        rw [mul_assoc, ← (h s).mul_right m, mul_assoc, hort hst, mul_zero, mul_zero]
      · intro ht
        have h0 : Finsupp.split c t = 0 := by
          by_contra h0
          exact ht ((Finsupp.mem_splitSupport_iff_nonzero c t).2 h0)
        simp [h0]
    refine Finsupp.ext fun m => ?_
    have := (h m.1).eq_zero _ (fun i => by
      rw [Finsupp.split_apply]
      exact hc ⟨m.1, i⟩) (key m.1)
    simpa [Finsupp.split_apply] using DFunLike.congr_fun this m.2

namespace Strip

variable {π : B →ₙ+* R} {e : B} {he : IsIdempotentElem e} {ε : κ → B}
  {hε : ∀ t, IsIdempotentElem (ε t)}

/-- A strip cut by an idempotent on the left. -/
def cutLeft (t : κ) : Strip π he π he →ₗ[he.Cornerᵐᵒᵖ] Strip π (hε t) π he where
  toFun y := mk (π (ε t) * y.val) (by rw [← mul_assoc, ← map_mul, (hε t).eq])
    (by rw [mul_assoc, y.val_right])
  map_add' y z := ext (by simp [mul_add])
  map_smul' b y := ext (by simp [mul_assoc])

/-- A piece of a strip inside the strip. -/
def ofPiece (t : κ) (h : e * ε t = ε t) :
    Strip π (hε t) π he →ₗ[he.Cornerᵐᵒᵖ] Strip π he π he where
  toFun y := mk y.val (by rw [← y.left_val, ← mul_assoc, ← map_mul, h]) y.val_right
  map_add' y z := ext rfl
  map_smul' b y := ext rfl

omit [Fintype κ] in
@[simp] theorem val_cutLeft (t : κ) (y : Strip π he π he) :
    (cutLeft (hε := hε) t y).val = π (ε t) * y.val := rfl

omit [Fintype κ] in
@[simp] theorem val_ofPiece (t : κ) (h : e * ε t = ε t) (y : Strip π (hε t) π he) :
    (ofPiece (hε := hε) t h y).val = y.val := rfl

theorem sum_ofPiece_cutLeft (hle : ∀ t, e * ε t = ε t) (hsum : ∑ t, ε t = e)
    (y : Strip π he π he) : ∑ t, ofPiece (hε := hε) t (hle t) (cutLeft t y) = y := by
  refine ext ?_
  rw [val_sum]
  simp only [val_ofPiece, val_cutLeft]
  rw [← Finset.sum_mul, ← map_sum, hsum, y.left_val]

variable {N : Type u} [AddCommGroup N] [Module he.Corner N]

/-- The vanishing of higher `Tor` passes from the pieces. -/
theorem isTorAcyclic_of_pieces (hle : ∀ t, e * ε t = ε t) (hsum : ∑ t, ε t = e)
    (h : ∀ t, IsTorAcyclic he.Corner (Strip π (hε t) π he) N) :
    IsTorAcyclic he.Corner (Strip π he π he) N := by
  intro n
  refine TorVanishes.of_family_left (M' := fun t => Strip π (hε t) π he)
    (fun t => cutLeft (hε := hε) t) (fun t => ofPiece (hε := hε) t (hle t)) ?_ fun t => h t n
  intro y
  refine ⟨Finset.univ, fun T hT => ?_⟩
  rw [Finset.univ_subset_iff.1 hT]
  exact sum_ofPiece_cutLeft (hε := hε) hle hsum y

omit [Fintype κ] in
/-- A map between strips that multiplies on the left passes the product. -/
theorem val_pullHom_map_left {f f' : B} {hf : IsIdempotentElem f} {hf' : IsIdempotentElem f'}
    {g : B} {hg : IsIdempotentElem g} (φ : Strip π hf π he →ₗ[he.Cornerᵐᵒᵖ] Strip π hf' π he)
    (c : R) (hφ : ∀ x, (φ x).val = c * x.val)
    (z : BalancedTensorProduct he.Corner (Strip π hf π he)
      (Strip (NonUnitalRingHom.id B) he (NonUnitalRingHom.id B) hg)) :
    (pullHom (map φ LinearMap.id z)).val = c * (pullHom z).val := by
  induction z using tmul_induction with
  | zero => simp
  | tmul m x => simp [hφ, mul_assoc]
  | add y y' hy hy' => simp [hy, hy', mul_add]

/-- The bijectivity of the product passes from the pieces. -/
theorem pullHom_bijective_of_pieces (hle : ∀ t, e * ε t = ε t) (hsum : ∑ t, ε t = e) {g : B}
    {hg : IsIdempotentElem g}
    (h : ∀ t, Function.Bijective (pullHom : BalancedTensorProduct he.Corner (Strip π (hε t) π he)
      (Strip (NonUnitalRingHom.id B) he (NonUnitalRingHom.id B) hg) →+ Strip π (hε t) π hg)) :
    Function.Bijective (pullHom : BalancedTensorProduct he.Corner (Strip π he π he)
      (Strip (NonUnitalRingHom.id B) he (NonUnitalRingHom.id B) hg) →+ Strip π he π hg) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · have hsplit : ∑ t, map ((ofPiece (hε := hε) t (hle t)).comp (cutLeft (hε := hε) t))
        LinearMap.id z = z := by
      clear hz
      induction z using tmul_induction with
      | zero => simp
      | tmul m x =>
        simp only [map_tmulHom, LinearMap.id_apply, LinearMap.comp_apply]
        rw [← AddMonoidHom.finsetSum_apply, ← map_sum,
          sum_ofPiece_cutLeft (hε := hε) hle hsum]
      | add y y' hy hy' => simp only [map_add, Finset.sum_add_distrib, hy, hy']
    rw [← hsplit]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h0 : map (cutLeft (hε := hε) t) LinearMap.id z = 0 :=
      (injective_iff_map_eq_zero _).1 (h t).1 _ (ext (by
        rw [val_pullHom_map_left _ (π (ε t)) (val_cutLeft t) z, hz]
        simp))
    have h1 := congrArg (map (ofPiece (hε := hε) t (hle t)) LinearMap.id) h0
    rw [map_zero, map_map, LinearMap.id_comp] at h1
    exact h1
  · choose z hz using fun t => (h t).2 (mk (π (ε t) * y.val)
      (by rw [← mul_assoc, ← map_mul, (hε t).eq]) (by rw [mul_assoc, y.val_right]))
    refine ⟨∑ t, map (ofPiece (hε := hε) t (hle t)) LinearMap.id (z t), ext ?_⟩
    rw [map_sum, val_sum]
    have h2 : ∀ t, (pullHom (map (ofPiece (hε := hε) t (hle t)) LinearMap.id (z t))).val =
        π (ε t) * y.val := fun t => by
      rw [val_pullHom_map_left _ (π (ε t)) (fun x => by rw [val_ofPiece, x.left_val]) (z t), hz,
        val_mk, ← mul_assoc, ← map_mul, (hε t).eq]
    rw [Finset.sum_congr rfl fun t _ => h2 t, ← Finset.sum_mul, ← map_sum, hsum, y.left_val]

end Strip

end FloerLinks.Webster

end
