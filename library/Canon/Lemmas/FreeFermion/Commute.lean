import Canon.Lemmas.FreeFermion.FullWeight
import Canon.Lemmas.FreeFermion.Square
import Canon.Lemmas.FreeFermion.Change

/-!
# The loop commutes with a suspension in another coordinate

A pair suspended by a generator `Γ` in one coordinate, closed to loops in another one, has as
localizers the suspension, by the diagonal copy of `Γ`, of the localizers of the pair.
-/

namespace FreeFermion

open Matrix Finset Filter Topology
open scoped unitInterval Kronecker

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X}
  {e f : G.ι → ℤˣ} {n : Type} [Fintype n] [DecidableEq n]

/-- Signs extended by one to the new generator. -/
def extSign (f e : G.ι → ℤˣ) : (G.ext f).ι → ℤˣ := fun k => k.elim 1 e

/-- A suspension coordinate is fixed by the new generator. -/
lemma extAct_suspAct (τ : G.ι → C(X, X)) (f e : G.ι → ℤˣ) (i : (G.ext f).ι) (p : X × SI) :
    extAct f (suspAct τ e) i p = suspAct (extAct f τ) (extSign f e) i p := by
  cases i
  · exact Prod.ext rfl (Subtype.ext (by simp [suspAct, extAct, extSign, siAct]))
  · rfl

/-- The identity as a map between two names of the action on a suspension. -/
lemma isMap_suspExt (τ : G.ι → C(X, X)) (f e : G.ι → ℤˣ) (Z : Set (X × SI)) :
    Data.IsMap (suspAct (extAct f τ) (extSign f e)) Z (extAct f (suspAct τ e)) Z
      (ContinuousMap.id _) :=
  ⟨fun i p => (extAct_suspAct τ f e i p).symm, fun _ h => h⟩

/-- The identity as a map in the other direction. -/
lemma isMap_extSusp (τ : G.ι → C(X, X)) (f e : G.ι → ℤˣ) (Z : Set (X × SI)) :
    Data.IsMap (extAct f (suspAct τ e)) Z (suspAct (extAct f τ) (extSign f e)) Z
      (ContinuousMap.id _) :=
  ⟨fun i p => extAct_suspAct τ f e i p, fun _ h => h⟩

/-- The order of the two new generators exchanged. -/
def swapExt (G : Symm) (f e : G.ι → ℤˣ) :
    Change ((G.ext f).ext (extSign f e)) ((G.ext e).ext (extSign e f)) :=
  Change.relabel
    (fun k => k.elim (some none) fun k => k.elim none fun i => some (some i))
    (by rintro (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl)

/-- Exchanging the order respects the actions. -/
lemma respects_swapExt (τ : G.ι → C(X, X)) (f e : G.ι → ℤˣ) :
    (swapExt G f e).Respects (extAct (extSign f e) (extAct f τ))
      (extAct (extSign e f) (extAct e τ)) :=
  Change.respects_relabel _ _ _ _ (by rintro (_ | _ | _) <;> rfl)
    (by rintro (_ | _ | _) x <;> rfl)

/-- The suspension of the class of localizers in the other coordinate. -/
noncomputable def suspLoop (G : Symm) (τ : G.ι → C(X, X)) (f e : G.ι → ℤˣ) (Y : Set X) :
    Phases ((G.ext f).ext (extSign f e)) (extAct (extSign f e) (extAct f τ)) Y →+
      Phases (G.ext e) (extAct e (suspAct τ f)) (suspSet Y) :=
  (Phases.map (ContinuousMap.id _) (isMap_extSusp τ e f (suspSet Y))).comp
    ((beta (G.ext e) (extAct e τ) (extSign e f) Y).comp
      ((swapExt G f e).push (respects_swapExt τ f e)))

omit [TopologicalSpace X] [Fintype n] [DecidableEq n] in
/-- Smoothing a constant. -/
lemma coef_const_smul (N : ℕ) (c : ℂ) (A : Matrix n n ℂ) (F : X × Circle → Matrix n n ℂ)
    (F' : (X × SI) × Circle → Matrix n n ℂ) (p : X × SI)
    (h : ∀ z, F' (p, z) = c • F (p.1, z) + A) (k : ℤ) :
    coef N F' k p = c • coef N F k p.1 + if k = 0 then A else 0 := by
  have hA : (kernelWeight N k : ℂ) • ∑ j : ZMod (2 * N + 1),
      ((ZMod.toCircle j : ℂ) ^ (-k)) • A = if k = 0 then A else 0 := by
    rw [← Finset.sum_smul, smul_smul]
    by_cases hk : |k| ≤ (N : ℤ)
    · rw [sum_toCircle_zpow]
      have hd : |-k| < ((2 * N + 1 : ℕ) : ℤ) := by rw [abs_neg]; push_cast; omega
      rw [if_congr ((intCast_zmod_eq_zero_iff hd).trans neg_eq_zero) rfl rfl]
      split_ifs with h0
      · subst h0
        have hp : ((2 * N).choose N : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
        have hq : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * N + 1 ≠ 0)
        rw [kernelWeight, if_pos (by simp), show ((N : ℤ) + 0).toNat = N by omega]
        push_cast at hq ⊢
        rw [show ((2 * N).choose N : ℂ) / ((2 * (N : ℂ) + 1) * (2 * N).choose N) *
          (2 * N + 1) = 1 by field_simp, one_smul]
      · rw [mul_zero, zero_smul]
    · rw [kernelWeight, if_neg hk, if_neg (by rintro rfl; simp at hk)]
      simp
  simp only [coef, h, smul_add, sum_add_distrib, hA]
  congr 1
  rw [smul_comm c]
  simp only [smul_sum]
  exact sum_congr rfl fun (j : ZMod (2 * N + 1)) _ =>
    congrArg _ (smul_comm ((ZMod.toCircle j : ℂ) ^ (-k)) c (F (p.1, ZMod.toCircle j)))

/-- The loop in one coordinate of a suspension in another is the suspension of the loop. -/
lemma alpha_swap_beta [CompactSpace X]
    (v : Phases (G.ext f) (extAct f (suspAct τ e)) (suspSet Y)) :
    alpha G (suspAct τ f) e (suspSet Y)
        (Phases.map (swapSquare X) (isMap_swapSquare τ f e Y)
          (beta G (suspAct τ e) f (suspSet Y) v)) =
      suspLoop G τ f e Y (alpha (G.ext f) (extAct f τ) (extSign f e) Y
        (Phases.map (ContinuousMap.id _) (isMap_suspExt τ f e (suspSet Y)) v)) := by
  suffices h : ((alpha G (suspAct τ f) e (suspSet Y)).comp
      ((Phases.map (swapSquare X) (isMap_swapSquare τ f e Y)).comp
        (beta G (suspAct τ e) f (suspSet Y)))) =
      (suspLoop G τ f e Y).comp ((alpha (G.ext f) (extAct f τ) (extSign f e) Y).comp
        (Phases.map (ContinuousMap.id _) (isMap_suspExt τ f e (suspSet Y)))) from
    DFunLike.congr_fun h v
  refine Phases.hom_ext fun {k} d => ?_
  simp only [AddMonoidHom.comp_apply, beta_cls, Phases.map_cls, alpha_cls]
  set w := foldData ((suspData d).comap (swapSquare X) (isMap_swapSquare τ f e Y)) with hw
  set d' := foldData (d.comap (ContinuousMap.id _) (isMap_suspExt τ f e (suspSet Y))) with hd'
  obtain ⟨N, hNw, hNd⟩ := ((eventually_fullWeight w).and (eventually_fullWeight d')).exists
  obtain ⟨μ, hμw, hμd⟩ := (hNw.and hNd).exists
  obtain ⟨M, hM⟩ : ∃ M : ℕ, μ + N ≤ M := exists_nat_ge _
  obtain ⟨hmw, hclw⟩ := hμw M hM
  obtain ⟨hmd, hcld⟩ := hμd M hM
  have hone : ∀ {Z : Type} (a : ℤ → Z → Matrix (Fin k) (Fin k) ℂ) (z : Z),
      localizer a (fun _ => fullMix (M := M) μ ((1 : I) : ℝ)) (fun _ => prof μ) z =
        localizer a (fun _ => fullWeight (M := M) μ) (fun _ => prof μ) z := fun a z => by
    simp [localizer, locMat, fullMix]
  rw [hclw (fun x => hone _ x ▸ (hmw x 1).1) (fun x => hone _ x ▸ (hmw x 1).2),
    hcld (fun x => hone _ x ▸ (hmd x 1).1)
      (fun x => hone _ x ▸ (hmd x 1).2)]
  simp only [suspLoop, AddMonoidHom.comp_apply, Change.push_cls, beta_cls, Phases.map_cls]
  -- the two pairs on the suspension
  set Γ : Matrix (Fin k × Site M) (Fin k × Site M) ℂ := d.rep.gam ⊗ₖ 1 with hΓ
  have hΓ2 : Γ * Γ = 1 := by
    rw [hΓ, ← mul_kronecker_mul, d.rep.gam_mul_self, Matrix.one_mul, one_kronecker_one]
  have hgam : (((swapExt G f e).rep ((d.rep.onSites (extSign f e) M).double
      (extSign f e))).gam) = fromBlocks Γ 0 0 (-Γ) := by
    show fromBlocks (d.rep.U none ⊗ₖ siteMat M (1 * 1)) 0 0
      (sgn ((-1) * (1 * 1)) • (d.rep.U none ⊗ₖ siteMat M (1 * 1))) = _
    simp [Rep.gam, siteMat_one, hΓ]
  have key : ∀ {F : (X × SI) × Circle → Matrix (Fin k) (Fin k) ℂ}
      {F' : X × Circle → Matrix (Fin k) (Fin k) ℂ}, IsHam d'.rep (loopAct (extAct f τ) (extSign f e)) F' →
      (∀ x (t : SI) z, F ((x, t), z) = (Real.sqrt (1 - (t : ℝ) ^ 2) : ℂ) • F' (x, z) +
        ((t : ℝ) : ℂ) • d.rep.gam) →
      (∀ x, IsUnit (localizer (coef N F') (fun _ => fullWeight (M := M) μ) (fun _ => prof μ) x)) →
      ∀ (p : X × SI) (u : I), IsUnit (((1 - u : ℝ) : ℂ) •
        localizer (coef N F) (fun _ => fullWeight (M := M) μ) (fun _ => prof μ) p +
        ((u : ℝ) : ℂ) • ((Real.sqrt (1 - (p.2 : ℝ) ^ 2) : ℂ) •
          localizer (coef N F') (fun _ => fullWeight (M := M) μ) (fun _ => prof μ) p.1 +
          ((p.2 : ℝ) : ℂ) • fromBlocks Γ 0 0 (-Γ))) := by
    intro F F' hF' hFF' hu p u
    set c : ℝ := Real.sqrt (1 - (p.2 : ℝ) ^ 2)
    set t : ℝ := (p.2 : ℝ)
    set L := locMat (coef N F') (fullWeight (M := M) μ) p.1
    set D := posMat (M := M) (Fin k) (prof μ)
    set r : ℝ := (1 - u) + u * c
    have hL : locMat (coef N F) (fullWeight (M := M) μ) p = (c : ℂ) • L + (t : ℂ) • Γ := by
      ext ⟨s, i⟩ ⟨s', l⟩
      have hil : i = l ↔ i.pos - l.pos = 0 := by rw [sub_eq_zero]; exact Subtype.ext_iff
      simp only [L, locMat, of_apply, Matrix.add_apply, Matrix.smul_apply, hΓ, kroneckerMap_apply,
        one_apply, smul_eq_mul,
        coef_const_smul N (c : ℂ) ((t : ℂ) • d.rep.gam) F' F p (fun z => hFF' _ _ z)]
      by_cases h : i = l
      · simp only [h, fullWeight, sub_self, if_true, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      · simp [h, hil.not.1 h]; ring
    have hanti : Γ * L = -(L * Γ) := by
      have hc : ∀ j, d.rep.gam * coef N F' j p.1 = -(coef N F' j p.1 * d.rep.gam) := fun j => by
        have h1 : ∀ z, d.rep.gam * F' (p.1, z) = -(F' (p.1, z) * d.rep.gam) := fun z => by
          have := hF'.equiv none (p.1, z)
          simpa [EquivAt, Rep.gam, loopAct, extAct, extSign, circAct, d', foldData] using this
        simp only [coef, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, h1,
          smul_neg, sum_neg_distrib]
      ext ⟨s, i⟩ ⟨s', l⟩
      have := congrFun (congrFun (hc (i.pos - l.pos)) s) s'
      simp only [mul_apply, Matrix.neg_apply] at this
      simp only [mul_apply, Matrix.neg_apply, hΓ, kroneckerMap_apply, one_apply, L, locMat,
        of_apply, Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq,
        sum_ite_eq', mem_univ, if_true]
      calc _ = (fullWeight μ i l : ℂ) *
            ∑ b, d.rep.gam s b * coef N F' (i.pos - l.pos) p.1 b s' := by
            rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
        _ = _ := by
            rw [this, mul_neg, mul_sum]
            congr 1
            exact sum_congr rfl fun b _ => by ring
    have hD : Γ * D = D * Γ := by
      ext ⟨s, i⟩ ⟨s', l⟩
      simp only [D, posMat, mul_diagonal, diagonal_mul, hΓ, kroneckerMap_apply, one_apply]
      by_cases h : i = l
      · subst h; simp [mul_comm]
      · simp [h]
    have hLh : L.IsHermitian :=
      (isCoef_coef hF' N).isHermitian_locMat (isWeight_fullWeight μ) _
    have hDh : D.IsHermitian := isHermitian_posMat _
    have hM : ((1 - u : ℝ) : ℂ) •
        localizer (coef N F) (fun _ => fullWeight (M := M) μ) (fun _ => prof μ) p +
        ((u : ℝ) : ℂ) • ((c : ℂ) •
          localizer (coef N F') (fun _ => fullWeight (M := M) μ) (fun _ => prof μ) p.1 +
          (t : ℂ) • fromBlocks Γ 0 0 (-Γ)) =
        fromBlocks ((c : ℂ) • L) ((r : ℂ) • D) ((r : ℂ) • D) (-((c : ℂ) • L)) +
          (t : ℂ) • fromBlocks Γ 0 0 (-Γ) := by
      simp only [localizer, hL, r, fromBlocks_smul, fromBlocks_add, smul_zero, add_zero]
      push_cast
      congr 1 <;> module
    rw [hM]
    refine isUnit_add_smul ((Phases.isHermitian_real_smul _ hLh).fromBlocks
      (Phases.isHermitian_real_smul _ hDh) (Phases.isHermitian_real_smul _ hLh).neg) ?_ ?_ ?_
    · simp [fromBlocks_multiply, hΓ2, ← fromBlocks_one]
    · simp [fromBlocks_multiply, fromBlocks_neg, hanti, hD]
    · rcases eq_or_ne t 0 with ht | ht
      · right
        have hc1 : c = 1 := by simp [c, show (p.2 : ℝ) = 0 from ht]
        have hr1 : r = 1 := by simp [r, hc1]
        simpa [hc1, hr1, localizer, L, D] using hu p.1
      · exact Or.inl ht
  have hfold : ∀ {A B : X × SI → Matrix (Fin k) (Fin k) ℂ} (x : X) (t : SI) (z : Circle),
      foldHam (fun q => suspHam d.rep A (swapSquare X q)) (fun q => suspHam d.rep B (swapSquare X q))
          ((x, t), z) =
        (Real.sqrt (1 - (t : ℝ) ^ 2) : ℂ) • foldHam A B (x, z) + ((t : ℝ) : ℂ) • d.rep.gam :=
    fun x t z => by
      simp only [foldHam, suspHam, swapSquare, ContinuousMap.coe_mk]
      split_ifs <;> rfl
  refine Phases.cls_eq_of_segment ?_ (fun p u => ?_) (fun p u => ?_)
  · ext1
    funext i
    cases i <;> rfl
  · have := key d'.ham (fun x t z => hfold x t z) (fun x => hone _ x ▸ (hmd x 1).1) p u
    rw [← hgam] at this
    exact this
  · have := key d'.ham₀ (fun x t z => hfold x t z) (fun x => hone _ x ▸ (hmd x 1).2) p u
    rw [← hgam] at this
    exact this

end FreeFermion
