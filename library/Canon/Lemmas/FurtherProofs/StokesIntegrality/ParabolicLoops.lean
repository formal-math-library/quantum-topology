/-
Normal loops around parabolic ideal vertices.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape

/-!
# Loops around parabolic vertices

Let one lift of each tetrahedron have ideal vertices of some shape, and let elements of a group of
matrices carry the vertices of neighbours to each other.  If the elements that fix a vertex are
parabolic or trivial, the shapes have holonomy one along every normal loop of the cusps.  The
tetrahedra may have any orientation and may be flat.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping Hyperbolic
open UpperHalfSpace (edgeParameters)
open scoped MatrixGroups OnePoint

namespace FurtherProofs.StokesIntegrality

/-- A matrix that fixes `∞` and has trace `± 2` has equal diagonal entries. -/
theorem diagonal_eq_of_trace_sq {C : SL(2, ℂ)} (h10 : C 1 0 = 0) (h : (C 0 0 + C 1 1) ^ 2 = 4) :
    C 0 0 = C 1 1 := by
  have hdet := C.det_coe
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
  have : (C 0 0 - C 1 1) ^ 2 = 0 := by linear_combination h - 4 * hdet
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The trace of a conjugate matrix. -/
theorem trace_conj (Q W : SL(2, ℂ)) :
    (Q⁻¹ * W * Q) 0 0 + (Q⁻¹ * W * Q) 1 1 = W 0 0 + W 1 1 := by
  have h : ((Q⁻¹ * W * Q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (W : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  simpa only [Matrix.trace_fin_two] using h

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **Shapes placed with parabolic vertices have holonomy one along normal loops.** -/
theorem holonomy_eq_one_of_parabolic (hT : T.IsOrientedIdeal) {z : T.Tet → ℂ} (h0 : ∀ t, z t ≠ 0)
    (h1 : ∀ t, z t ≠ 1) {g : T.Tet → SL(2, ℂ)} {Γ : Subgroup SL(2, ℂ)}
    (hstep : ∀ t b, ∃ A ∈ Γ, ∀ a ≠ b,
      moebiusAtInfinity (A * g (T.neighbourSide t b).1)
          (idealVertices (z (T.neighbourSide t b).1) (T.gluingPerm t b a)) =
        moebiusAtInfinity (g t) (idealVertices (z t) a))
    (hpar : ∀ A ∈ Γ, ∀ t a, moebiusAtInfinity (A * g t) (idealVertices (z t) a) =
      moebiusAtInfinity (g t) (idealVertices (z t) a) → (A 0 0 + A 1 1) ^ 2 = 4)
    (L : T.CuspLoop) : L.holonomy z = 1 := by
  classical
  set N := L.n + 1
  let st : ℕ → T.Tet × Equiv.Perm (Fin 4) := fun i => L.step (Fin.ofNat (L.n + 1) i)
  have hst : ∀ i, L.step (Fin.ofNat (L.n + 1) i + 1) = st (i + 1) := fun i =>
    congrArg L.step (Fin.ext (by simp [Fin.val_add, Fin.ofNat]))
  choose A hA hmap using fun i : ℕ => hstep (st i).1 ((st i).2 3)
  have hnb : ∀ i, (st (i + 1)).1 = (T.neighbourSide (st i).1 ((st i).2 3)).1 ∧
      (st (i + 1)).2 2 = T.gluingPerm (st i).1 ((st i).2 3) ((st i).2 3) ∧
      (st (i + 1)).2 0 = T.gluingPerm (st i).1 ((st i).2 3) ((st i).2 0) := fun i => by
    have h1 := L.tet_step_succ (Fin.ofNat (L.n + 1) i)
    have h2 := L.vertex_step_succ (Fin.ofNat (L.n + 1) i)
    rw [hst] at h1 h2
    exact ⟨congrArg Prod.fst h1, (congrArg Prod.snd h1).trans (T.gluingPerm_apply_self _ _).symm,
      h2⟩
  -- the translates along the loop
  obtain ⟨w, hw0, hws⟩ : ∃ w : ℕ → SL(2, ℂ), w 0 = 1 ∧ ∀ i, w (i + 1) = w i * A i :=
    ⟨fun i => Nat.rec 1 (fun j w => w * A j) i, rfl, fun _ => rfl⟩
  have hw : ∀ i, w i ∈ Γ := fun i => by
    induction i with
    | zero => exact hw0 ▸ Γ.one_mem
    | succ i ih => exact hws i ▸ Γ.mul_mem ih (hA i)
  let pt : ℕ → Fin 4 → OnePoint ℂ := fun i c =>
    moebiusAtInfinity (w i * g (st i).1) (idealVertices (z (st i).1) c)
  have hpt : ∀ i c, c ≠ (st i).2 3 →
      pt (i + 1) (T.gluingPerm (st i).1 ((st i).2 3) c) = pt i c := fun i c hc => by
    simp only [pt]
    rw [(hnb i).1, hws, mul_assoc, moebiusAtInfinity_mul (w i),
      hmap i c hc, ← moebiusAtInfinity_mul]
  have hpt0 : ∀ i, pt i ((st i).2 0) = pt 0 ((st 0).2 0) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [(hnb i).2.2, hpt i _ ((st i).2.injective.ne (by decide)), ih]
  have hN0 : st N = st 0 := congrArg L.step (Fin.ext (by simp [Fin.ofNat, N]))
  have hinjpt : ∀ i, Function.Injective (pt i) := fun i c d hcd =>
    idealVertices_injective (h0 _) (h1 (st i).1) (moebiusAtInfinity_injective _ hcd)
  -- coordinates at the cusp
  obtain ⟨Q, hQ⟩ := exists_moebiusAtInfinity_infty_eq (pt 0 ((st 0).2 0))
  let x : ℕ → Fin 4 → OnePoint ℂ := fun i j => moebiusAtInfinity Q⁻¹ (pt i ((st i).2 j))
  have hx0 : ∀ i, x i 0 = ∞ := fun i => by
    simp only [x]
    rw [hpt0, ← hQ, moebiusAtInfinity_inv_apply]
  have hxinj : ∀ i, Function.Injective (x i) := fun i a b hab =>
    (st i).2.injective (hinjpt i (moebiusAtInfinity_injective _ hab))
  have hcx : ∀ i j, j ≠ 0 → ∃ c : ℂ, x i j = c := fun i j hj => by
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 fun e => (hxinj i).ne hj (e.trans (hx0 i).symm)
    exact ⟨c, hc.symm⟩
  choose c hc using fun i (j : {j : Fin 4 // j ≠ 0}) => hcx i j.1 j.2
  let c₁ : ℕ → ℂ := fun i => c i ⟨1, by decide⟩
  let c₂ : ℕ → ℂ := fun i => c i ⟨2, by decide⟩
  let c₃ : ℕ → ℂ := fun i => c i ⟨3, by decide⟩
  let s : ℕ → ℂ := fun i => ((Equiv.Perm.sign (st i).2 : ℤ) : ℂ)
  let d : ℕ → ℂ := fun i => s i * (c₃ i - c₁ i)
  have hs0 : ∀ i, s i ≠ 0 := fun i => by simp [s]
  have hd : ∀ i, d i ≠ 0 := fun i => mul_ne_zero (hs0 i) (sub_ne_zero.2 fun e =>
    (hxinj i).ne (show (3 : Fin 4) ≠ 1 by decide) ((hc i ⟨3, by decide⟩).trans
      ((congrArg _ e).trans (hc i ⟨1, by decide⟩).symm)))
  have hfac : ∀ i, edgeParameters (z (st i).1) (leadingEdge (st i).2).parameterIndex ^
      (-(Equiv.Perm.sign (st i).2 : ℤ)) = s i * (c₂ i - c₁ i) / d i := fun i => by
    have key : shapeParameter (idealVertices (z (st i).1) ∘ (st i).2) =
        shapeParameter ![∞, (c₁ i : OnePoint ℂ), (c₂ i : OnePoint ℂ), (c₃ i : OnePoint ℂ)] := by
      rw [← shapeParameter_smul (Q⁻¹ * (w i * g (st i).1))
        (idealVertices (z (st i).1) ∘ (st i).2)]
      refine congrArg _ (funext fun j => ?_)
      show moebiusAtInfinity (Q⁻¹ * (w i * g (st i).1))
        (idealVertices (z (st i).1) ((st i).2 j)) = _
      rw [moebiusAtInfinity_mul]
      fin_cases j
      exacts [hx0 i, hc i ⟨1, by decide⟩, hc i ⟨2, by decide⟩, hc i ⟨3, by decide⟩]
    rw [shapeParameter_idealVertices (h0 _) (h1 _), shapeParameter_infty] at key
    rw [zpow_neg, key, inv_div, mul_div_mul_left _ _ (hs0 i)]
  have hnext : ∀ i, d (i + 1) = s i * (c₂ i - c₁ i) := fun i => by
    set g' := T.gluingPerm (st i).1 ((st i).2 3)
    set τ := (g' * (st i).2)⁻¹ * (st (i + 1)).2
    have hπ : (st (i + 1)).2 = g' * (st i).2 * τ := (mul_inv_cancel_left _ _).symm
    have hτ : ∀ j k, (st (i + 1)).2 j = g' ((st i).2 k) → τ j = k := fun j k h => by
      refine (g' * (st i).2).injective ?_
      rw [← Equiv.Perm.mul_apply, ← hπ, h]
      rfl
    have hxx : ∀ j k, k ≠ 3 → τ j = k → x (i + 1) j = x i k := fun j k hk h => by
      simp only [x]
      rw [hπ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h,
        hpt i _ ((st i).2.injective.ne hk)]
    have hsgn : s (i + 1) = -(s i * ((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
      simp only [s]
      rw [hπ, map_mul, map_mul, hT.sign_gluingPerm]
      push_cast
      ring
    have hco : ∀ (j k : {j : Fin 4 // j ≠ 0}), k.1 ≠ 3 → τ j.1 = k.1 → c (i + 1) j = c i k :=
      fun j k hk h => OnePoint.coe_injective
        (((hc _ j).symm.trans (hxx _ _ hk h)).trans (hc i k))
    simp only [d, c₁, c₂, c₃, hsgn]
    rcases transition_cases τ (hτ 0 0 (hnb i).2.2) (hτ 2 3 (hnb i).2.1) with
      ⟨h1, h3, hs⟩ | ⟨h1, h3, hs⟩
    · rw [hco ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) h1,
        hco ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide) h3, hs]
      push_cast
      ring
    · rw [hco ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) h1,
        hco ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide) h3, hs]
      push_cast
      ring
  have hhol : L.holonomy z = ∏ i ∈ Finset.range N, d (i + 1) / d i := by
    rw [holonomy_eq_prod L h0 h1, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hnext, ← hfac]
    simp [st]
  have htel : ∀ n, ∏ i ∈ Finset.range n, d (i + 1) / d i = d n / d 0 := fun n => by
    induction n with
    | zero => simp [hd]
    | succ n ih => rw [Finset.prod_range_succ, ih]; field_simp [hd n, hd 0]
  rw [hhol, htel, div_eq_one_iff_eq (hd 0)]
  -- the map of the loop is a translation
  set C := Q⁻¹ * w N * Q with hC
  have hCx : ∀ j, x N j = moebiusAtInfinity C (x 0 j) := fun j => by
    simp only [x, pt, hN0, ← moebiusAtInfinity_mul, hC, hw0]
    congr 1
    simp [mul_assoc]
  have h10 : C 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1
    (show moebiusAtInfinity C ∞ = ∞ by rw [← hx0 0, ← hCx, hx0, hx0])
  have h00 : C 0 0 = C 1 1 := diagonal_eq_of_trace_sq h10 <| by
    rw [hC, trace_conj]
    refine hpar (w N) (hw N) (st 0).1 ((st 0).2 0) ?_
    have := hpt0 N
    simp only [pt, hN0, hw0, one_mul] at this
    exact this
  have hd11 : C 1 1 ≠ 0 := fun h => by
    have := C.det_coe
    rw [Matrix.det_fin_two, h10, h, mul_zero, mul_zero, sub_zero] at this
    exact zero_ne_one this
  have hshift : ∀ j : {j : Fin 4 // j ≠ 0}, c N j = c 0 j + C 0 1 / C 1 1 := fun j => by
    refine OnePoint.coe_injective ?_
    rw [← hc N j, hCx, hc 0 j]
    simp [moebiusAtInfinity, Matrix.SpecialLinearGroup.toGL, OnePoint.smul_some_eq_ite, h10,
      hd11, h00, add_div]
  simp only [d, s, c₁, c₃, hN0, hshift]
  ring

end FurtherProofs.StokesIntegrality

end
