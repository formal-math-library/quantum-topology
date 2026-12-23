/-
Borders of two equations which are put far apart on a line.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderGlued
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedBorders.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniformSign

/-!
# Borders which are moved apart

Two equations on paths are put far apart on the line.  Each has a border, and these are moved with
the equations.  In the end the moved borders, one after the other, are read by an operator with the
sign of the operator which is glued from those that read the two borders.

The paths have weights, so vectors and functions which are moved get positive factors.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLocallySmall ν l h`: paths which tend to zero on bounded sets.
* `FurtherProofs.InstantonKnot.ArePaths τ Φ ν`: sections which are paths and can be moved.
* `FurtherProofs.InstantonKnot.AreLocalForms Φ ν Q₀`: forms which evaluate at one time.
* `FurtherProofs.InstantonKnot.LooksLike`: maps which look from given times like a given one.
* `FurtherProofs.InstantonKnot.IsFar`: sections which cannot be seen from far away.
* `FurtherProofs.InstantonKnot.WeakSpaces.IsPlaced`: the first half of the pieces lies at given
  times.

## Main result

* `FurtherProofs.InstantonKnot.WeakSpaces.eventually_exists_reads_append`
-/

open Set Filter Topology Module
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {X S E F E₁ F₁ E₂ F₂ ι : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup S]
  [NormedSpace ℝ S] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {U U₁ U₂ : Submodule ℝ X}

/-- The first half of the pieces lies at the times `c i`.  There the weight of the sections in `U`
is that of the sections in `U₁` up to the factors `r i`. -/
structure WeakSpaces.IsPlaced (W : WeakSpaces U E F) (W₁ : WeakSpaces U₁ E₁ F₁) (τ : ℝ → X → X)
    (Φ : U →ₗ[ℝ] ℝ → S) (l : Filter ι) (P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)) (c r : ι → ℝ) :
    Prop where
  pos (i : ι) : 0 < r i
  le : U₁ ≤ U
  tendsto_glueF {w : U₁} {v : ι → U} : (∀ i, (v i : X) = τ (c i) w) →
    Tendsto (fun i => (r i)⁻¹ • W.value (v i) - (P i).glueF (W₁.value w, 0)) l (𝓝 0)
  isLocallySmall {w : U} (hw : (w : X) ∈ U₁) {z : E₁ × E₂} {x : ι → E} {u : ι → U} :
    W₁.incl z.1 = W₁.value ⟨w, hw⟩ → (∀ᶠ i in l, W.incl (x i) = W.value (u i)) →
      Tendsto (fun i => x i - (P i).glue z) l (𝓝 0) →
        IsLocallySmall (normSeminorm ℝ S) l fun i t => r i • Φ (u i) (t + c i) - Φ w t

namespace IsLocallySmall

variable {ν : Seminorm ℝ S} {l : Filter ι} {h h' : ι → ℝ → S}

theorem of_le {g : ι → ℝ → ℝ} (hg : ∀ R, Tendsto (fun z : ι × ℝ => g z.1 z.2)
    (l ×ˢ 𝓟 (Icc (-R) R)) (𝓝 0)) (hh : ∀ i t, ν (h i t) ≤ g i t) : IsLocallySmall ν l h :=
  fun R => squeeze_zero (fun _ => apply_nonneg ν _) (fun z => hh z.1 z.2) (hg R)

theorem add (hh : IsLocallySmall ν l h) (hh' : IsLocallySmall ν l h') :
    IsLocallySmall ν l fun i t => h i t + h' i t :=
  .of_le (fun R => by simpa using (hh R).add (hh' R)) fun _ _ => map_add_le_add ν _ _

theorem congr (hh : IsLocallySmall ν l h) (e : ∀ i t, h i t = h' i t) : IsLocallySmall ν l h' := by
  rwa [← funext₂ e]

theorem neg (hh : IsLocallySmall ν l h) : IsLocallySmall ν l fun i t => -h i t :=
  fun R => by simpa only [map_neg_eq_map] using hh R

theorem sum {κ : Type*} {s : Finset κ} {h : κ → ι → ℝ → S}
    (hh : ∀ k ∈ s, IsLocallySmall ν l (h k)) : IsLocallySmall ν l fun i t => ∑ k ∈ s, h k i t := by
  induction s using Finset.cons_induction with
  | empty => exact fun R => by simpa using tendsto_const_nhds
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hh a (Finset.mem_cons_self a s)).add (ih fun k hk => hh k (Finset.mem_cons_of_mem hk))

theorem smul {a : ι → ℝ} {b : ℝ} (ha : Tendsto a l (𝓝 b)) (hh : IsLocallySmall ν l h) :
    IsLocallySmall ν l fun i t => a i • h i t := fun R => by
  simpa [map_smul_eq_mul] using (ha.comp tendsto_fst).abs.mul (hh R)

end IsLocallySmall

variable {τ : ℝ → X → X} {Φ : U →ₗ[ℝ] ℝ → S} {ν : Seminorm ℝ S} {l : Filter ι}
  {D : ι → X → X} {D₁ : X → X} {c c' r r' : ι → ℝ}

/-- Vanishing multiples of a path are small. -/
theorem isLocallySmall_smul {w : ℝ → S} (hw : Continuous fun t => ν (w t)) {a : ι → ℝ}
    (ha : Tendsto a l (𝓝 0)) : IsLocallySmall ν l fun i t => a i • w t := fun R => by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn (s := Icc (-R) R)
  refine squeeze_zero' (.of_forall fun z => apply_nonneg ν _) ?_
    (by simpa using (ha.comp (tendsto_fst (g := 𝓟 (Icc (-R) R)))).abs.mul_const C)
  refine eventually_prod_principal_iff.2 (.of_forall fun i t ht => ?_)
  rw [map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC t ht)) (norm_nonneg _)

/-- Moving is linear. -/
private theorem ArePaths.isLinearMap_comp (hΦ : ArePaths τ Φ ν) {q : X → ℝ}
    (hq : IsLinearMap ℝ fun u : U => q u) (c : ℝ) : IsLinearMap ℝ fun u : U => q (τ c u) := by
  choose y hy hy' using hΦ.exists_move c
  refine ⟨fun u v => ?_, fun a u => ?_⟩
  · have h1 : y (u + v) = y u + y v := hΦ.injective (funext fun t => by simp [hy'])
    rw [← hy, ← hy, ← hy, h1]
    exact hq.map_add _ _
  · have h1 : y (a • u) = a • y u := hΦ.injective (funext fun t => by simp [hy'])
    rw [← hy, ← hy, h1]
    exact hq.map_smul _ _

namespace WeakSpaces

variable {W : WeakSpaces U E F} {W₁ : WeakSpaces U₁ E₁ F₁} {W₂ : WeakSpaces U₂ E₂ F₂}
  {Q₀ : Set (X → ℝ)} {q : X → ℝ} {m n m' : ℕ} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}

/-- **A form of the first border** along convergent solutions. -/
private theorem IsPlaced.tendsto_form (hP : W.IsPlaced W₁ τ Φ l P c r) (hΦ : ArePaths τ Φ ν)
    (hQ₀ : AreLocalForms Φ ν Q₀) (hD : LooksLike Φ ν l D c r U₁ D₁) (hU₂ : U₂ ≤ U)
    (hr' : ∀ i, 0 < r' i)
    (hfar : IsFar Φ ν l U₂ (fun i => c i - c' i) fun i => r i / r' i) (hq : q ∈ Q₀) {z : E₁ × E₂}
    {w : U₁} (hz : W₁.incl z.1 = W₁.value w) {ψ : Fin m → X} (hψ : ∀ j, ψ j ∈ U₁) {ψ' : Fin m' → X}
    (hψ' : ∀ j, ψ' j ∈ U₂) {p : Fin m → ℝ} {p' : Fin m' → ℝ} (hw : D₁ w + ∑ j, p j • ψ j = 0)
    {u : ι → U} {x : ι → E} {a : ι → Fin m → ℝ} {a' : ι → Fin m' → ℝ}
    (hx : ∀ᶠ i in l, W.incl (x i) = W.value (u i)) (ha : Tendsto a l (𝓝 p))
    (ha' : Tendsto a' l (𝓝 p'))
    (hu : ∀ᶠ i in l, D i (u i) + (∑ j, ((r i)⁻¹ * a i j) • τ (c i) (ψ j) +
      ∑ j, ((r' i)⁻¹ * a' i j) • τ (c' i) (ψ' j)) = 0)
    (hxz : Tendsto (fun i => x i - (P i).glue z) l (𝓝 0)) :
    Tendsto (fun i => r i * q (τ (-c i) (u i))) l (𝓝 (q w)) := by
  obtain ⟨hq1, t₀, C, hC⟩ := hQ₀ q hq
  choose y hy hy' using fun j i => hΦ.exists_move (c i) ⟨ψ j, hP.le (hψ j)⟩
  choose y' hy1 hy1' using fun j i => hΦ.exists_move (c' i) ⟨ψ' j, hU₂ (hψ' j)⟩
  choose v hv hv' using fun i => hΦ.exists_move (-c i) (u i)
  have hw' : D₁ w = (-∑ j, p j • ⟨ψ j, hP.le (hψ j)⟩ : U) := by
    rw [eq_neg_of_add_eq_zero_left hw]
    simp
  have h1 := hD ⟨w, hP.le w.2⟩ _ w.2 hw' u
    (fun i => -(∑ j, ((r i)⁻¹ * a i j) • y j i + ∑ j, ((r' i)⁻¹ * a' i j) • y' j i))
    (hu.mono fun i hi => by
      rw [eq_neg_of_add_eq_zero_left hi]
      simp [hy, hy1]) (hP.isLocallySmall w.2 hz hx hxz) ?_ t₀
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
      (by simpa using h1.const_mul C))
    have h2 : r i * q (τ (-c i) (u i)) - q w = q (r i • v i - ⟨w, hP.le w.2⟩ : U) := by
      have h3 : q (r i • v i - ⟨w, hP.le w.2⟩ : U) = r i * q (v i) - q w :=
        (hq1.map_sub _ _).trans (congrArg (· - q w) (hq1.map_smul _ _))
      rw [h3, hv]
    rw [h2, Real.norm_eq_abs]
    refine (hC _).trans_eq ?_
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hv', sub_neg_eq_add]
  · have h2 : IsLocallySmall ν l fun i t => ∑ j, (a i j - p j) • Φ ⟨ψ j, hP.le (hψ j)⟩ t :=
      .sum fun j _ =>
        isLocallySmall_smul (hΦ.continuous_size _)
          (tendsto_sub_nhds_zero_iff.2 (tendsto_pi_nhds.1 ha j))
    have h3 : IsLocallySmall ν l fun i t => ∑ j, a' i j •
        (r i / r' i) • Φ ⟨ψ' j, hU₂ (hψ' j)⟩ (t + (c i - c' i)) :=
      .sum fun j _ => (hfar _ (hψ' j)).smul (tendsto_pi_nhds.1 ha' j)
    refine (h2.add h3).neg.congr fun i t => ?_
    have h4 (b : ℝ) : r i * ((r i)⁻¹ * b) = b := mul_inv_cancel_left₀ (hP.pos i).ne' b
    have h5 (b : ℝ) : r i * ((r' i)⁻¹ * b) = b * (r i / r' i) := by
      field_simp [(hr' i).ne']
    simp only [map_neg, map_add, map_sum, map_smul, Pi.neg_apply, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, hy', hy1', add_sub_cancel_right, smul_neg, smul_add, Finset.smul_sum,
      smul_smul, h4, h5, sub_smul, Finset.sum_sub_distrib, add_sub_assoc]
    abel

/-- **The first border** along convergent solutions. -/
private theorem IsPlaced.tendsto_border (hP : W.IsPlaced W₁ τ Φ l P c r) (hΦ : ArePaths τ Φ ν)
    (hQ₀ : AreLocalForms Φ ν Q₀) (hD : LooksLike Φ ν l D c r U₁ D₁) (hU₂ : U₂ ≤ U)
    (hr' : ∀ i, 0 < r' i)
    (hfar : IsFar Φ ν l U₂ (fun i => c i - c' i) fun i => r i / r' i) {L₁ : E₁ →L[ℝ] F₁}
    (h₁ : W₁.Realises D₁ L₁) {ψ : Fin m → X} {Q : X → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (hQ : ∀ k, (fun u => Q u k) ∈ Q₀) {S : E₁ × (Fin m → ℝ) →L[ℝ] F₁ × (Fin n → ℝ)}
    (hS : W₁.Reads L₁ ψ Q M S) {A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    (hA : ∀ (z : E₁ × (Fin m → ℝ)) (u : U₁) (y : Fin n → ℝ), W₁.incl z.1 = W₁.value u →
      S z = (0, y) → Q u + M.mulVec z.2 = A y) {ψ' : Fin m' → X} (hψ' : ∀ j, ψ' j ∈ U₂)
    {z : E₁ × E₂} {p : Fin m → ℝ} {p' : Fin m' → ℝ} {y : Fin n → ℝ} (hz : S (z.1, p) = (0, y))
    {u : ι → U} {x : ι → E} {a : ι → Fin m → ℝ} {a' : ι → Fin m' → ℝ}
    (hx : ∀ᶠ i in l, W.incl (x i) = W.value (u i)) (ha : Tendsto a l (𝓝 p))
    (ha' : Tendsto a' l (𝓝 p'))
    (hu : ∀ᶠ i in l, D i (u i) + (∑ j, ((r i)⁻¹ * a i j) • τ (c i) (ψ j) +
      ∑ j, ((r' i)⁻¹ * a' i j) • τ (c' i) (ψ' j)) = 0)
    (hxz : Tendsto (fun i => x i - (P i).glue z) l (𝓝 0)) (k : Fin n) :
    Tendsto (fun i => r i * (Q (τ (-c i) (u i)) k + M.mulVec (fun j => (r i)⁻¹ * a i j) k)) l
      (𝓝 (A y k)) := by
  obtain ⟨w, hw, hw'⟩ := hS.exists_good h₁ (x := z.1) (p := p) (f := 0)
    ((congrArg Prod.fst hz).trans (map_zero _).symm)
  rw [← hA (z.1, p) w y hw hz]
  have h1 := hP.tendsto_form hΦ hQ₀ hD hU₂ hr' hfar (hQ k) hw hS.mem hψ' hw' hx ha ha' hu
    hxz
  have h2 := ((continuous_apply k).comp (continuous_const.matrix_mulVec continuous_id :
    Continuous fun v => M.mulVec v)).continuousAt.tendsto.comp ha
  refine (h1.add h2).congr fun i => ?_
  have h3 : (fun j => (r i)⁻¹ * a i j) = (r i)⁻¹ • a i := rfl
  rw [h3, Matrix.mulVec_smul, mul_add, Pi.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ (hP.pos i).ne']
  rfl

section Append

variable {m₁ n₁ m₂ n₂ : ℕ}

/-- The matrix of two borders, one after the other. -/
private theorem mulVec_append (M₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (M₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (p : Fin (m₁ + m₂) → ℝ) :
    (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M₁ i₁) 0 j)
      (fun i₂ => Fin.addCases 0 (M₂ i₂) j) i : Matrix (Fin (n₁ + n₂)) (Fin (m₁ + m₂)) ℝ).mulVec p =
      Fin.append (M₁.mulVec fun j => p (Fin.castAdd m₂ j))
        (M₂.mulVec fun j => p (Fin.natAdd m₁ j)) := by
  funext i
  refine i.addCases (fun i => ?_) fun i => ?_ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- Two maps side by side. -/
private def sum (A : (Fin m₁ → ℝ) →L[ℝ] Fin m₁ → ℝ) (B : (Fin m₂ → ℝ) →L[ℝ] Fin m₂ → ℝ) :
    (Fin (m₁ + m₂) → ℝ) →L[ℝ] Fin (m₁ + m₂) → ℝ :=
  (append m₁ m₂ : _ →L[ℝ] _) ∘L A.prodMap B ∘L ((append m₁ m₂).symm : _ →L[ℝ] _)

private theorem det_sum (A : (Fin m₁ → ℝ) →L[ℝ] Fin m₁ → ℝ) (B : (Fin m₂ → ℝ) →L[ℝ] Fin m₂ → ℝ) :
    (sum A B).det = A.det * B.det :=
  (LinearMap.det_conj (A.toLinearMap.prodMap B.toLinearMap)
    (append m₁ m₂).toLinearEquiv).trans (LinearMap.det_prodMap _ _)

private theorem sum_append (A : (Fin m₁ → ℝ) →L[ℝ] Fin m₁ → ℝ) (B : (Fin m₂ → ℝ) →L[ℝ] Fin m₂ → ℝ)
    (a : Fin m₁ → ℝ) (b : Fin m₂ → ℝ) : sum A B (append m₁ m₂ (a, b)) = append m₁ m₂ (A a, B b) :=
  congrArg (fun v => append m₁ m₂ (A.prodMap B v)) ((append m₁ m₂).symm_apply_apply (a, b))

private theorem single_castAdd (j : Fin m₁) :
    Pi.single (Fin.castAdd m₂ j) 1 = append m₁ m₂ (Pi.single j 1, 0) := by
  funext k
  refine k.addCases (fun k => ?_) fun k => ?_
  · simp [append_apply, Pi.single_apply]
  · simpa [append_apply, Pi.single_apply, Fin.ext_iff] using by omega

private theorem single_natAdd (j : Fin m₂) :
    Pi.single (Fin.natAdd m₁ j) 1 = append m₁ m₂ (0, Pi.single j 1) := by
  funext k
  refine k.addCases (fun k => ?_) fun k => ?_
  · simpa [append_apply, Pi.single_apply, Fin.ext_iff] using by omega
  · simp [append_apply, Pi.single_apply]

variable {c₁ c₂ r₁ r₂ : ι → ℝ} {L : ι → E →L[ℝ] F} {D₂ : X → X} {L₁ : E₁ →L[ℝ] F₁}
  {L₂ : E₂ →L[ℝ] F₂}

section

variable {ψ₁ : Fin m₁ → X} {Q₁ : X → Fin n₁ → ℝ} {M₁ : Matrix (Fin n₁) (Fin m₁) ℝ}
  {ψ₂ : Fin m₂ → X} {Q₂ : X → Fin n₂ → ℝ} {M₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
  {S₁ : E₁ × (Fin m₁ → ℝ) →L[ℝ] F₁ × (Fin n₁ → ℝ)} {S₂ : E₂ × (Fin m₂ → ℝ) →L[ℝ] F₂ × (Fin n₂ → ℝ)}

private theorem eventually_exists_reads_of_reads [CompleteSpace E] [CompleteSpace F]
    [CompleteSpace E₁] [CompleteSpace E₂] (hΦ : ArePaths τ Φ ν) (hQ₀ : AreLocalForms Φ ν Q₀)
    (hP : IsExhausting l P) (hP₁ : W.IsPlaced W₁ τ Φ l P c₁ r₁)
    (hP₂ : W.IsPlaced W₂ τ Φ l (fun i => (P i).swap) c₂ r₂)
    (h₁₂ : IsFar Φ ν l U₂ (fun i => c₁ i - c₂ i) fun i => r₁ i / r₂ i)
    (h₂₁ : IsFar Φ ν l U₁ (fun i => c₂ i - c₁ i) fun i => r₂ i / r₁ i)
    (hD : ∀ᶠ i in l, W.Realises (D i) (L i)) (h₁ : W₁.Realises D₁ L₁) (h₂ : W₂.Realises D₂ L₂)
    (hD₁ : LooksLike Φ ν l D c₁ r₁ U₁ D₁) (hD₂ : LooksLike Φ ν l D c₂ r₂ U₂ D₂)
    (hL : IsSplitting l P L (L₁.prodMap L₂))
    (hQ₁ : ∀ k, (fun u => Q₁ u k) ∈ Q₀) (hQ₂ : ∀ k, (fun u => Q₂ u k) ∈ Q₀)
    (hS₁ : W₁.Reads L₁ ψ₁ Q₁ M₁ S₁) (hS₂ : W₂.Reads L₂ ψ₂ Q₂ M₂ S₂) :
    ∀ᶠ i in l, ∃ R : E × (Fin (m₁ + m₂) → ℝ) →L[ℝ] F × (Fin (n₁ + n₂) → ℝ),
      W.Reads (L i) (Fin.append (fun j => τ (c₁ i) (ψ₁ j)) fun j => τ (c₂ i) (ψ₂ j))
        (fun u => Fin.append (Q₁ (τ (-c₁ i) u)) (Q₂ (τ (-c₂ i) u)))
        (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M₁ i₁) 0 j)
          (fun i₂ => Fin.addCases 0 (M₂ i₂) j) i) R ∧
        relSign ((P i).glued (L i) (together S₁ S₂)) R = 1 := by
  obtain ⟨A₁, hA₁, hA₁'⟩ := hS₁.exists_lastMap
  obtain ⟨A₂, hA₂, hA₂'⟩ := hS₂.exists_lastMap
  have hmove (c : ι → ℝ) (i : ι) {v : X} (hv : v ∈ U) : τ (c i) v ∈ U := by
    obtain ⟨y, hy, -⟩ := hΦ.exists_move (c i) ⟨v, hv⟩
    exact hy ▸ y.2
  have hsplit : IsSplitting l P L (corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂)) := by
    rwa [corner_together, hS₁.toHasVectors.corner_eq, hS₂.toHasVectors.corner_eq]
  have hinv := isInvertible_together hS₁.isInvertible hS₂.isInvertible
  have key := eventually_exists_reads (W := fun _ => W) (D := D) hP hsplit hinv hD
    (ψ := fun i => Fin.append (fun j => τ (c₁ i) (ψ₁ j)) fun j => τ (c₂ i) (ψ₂ j))
    (Q := fun i u => Fin.append (Q₁ (τ (-c₁ i) u)) (Q₂ (τ (-c₂ i) u)))
    (M := fun _ => Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M₁ i₁) 0 j)
      (fun i₂ => Fin.addCases 0 (M₂ i₂) j) i)
    (a := fun i => Fin.append (fun _ => (r₁ i)⁻¹) fun _ => (r₂ i)⁻¹)
    (b := fun i => Fin.append (fun _ => r₁ i) fun _ => r₂ i) (A := sum A₁ A₂)
  refine key (fun i => ?_) (fun i j => ?_) (fun i j => ?_) (fun i j => ?_) (fun j => ?_) ?_ ?_
  · have h3 (k : Fin n₁) := hΦ.isLinearMap_comp (q := fun u => Q₁ u k) (hQ₀ _ (hQ₁ k)).1 (-c₁ i)
    have h4 (k : Fin n₂) := hΦ.isLinearMap_comp (q := fun u => Q₂ u k) (hQ₀ _ (hQ₂ k)).1 (-c₂ i)
    refine ⟨fun u v => funext fun k => ?_, fun a u => funext fun k => ?_⟩ <;>
      refine k.addCases (fun k => ?_) fun k => ?_
    · simpa using (h3 k).map_add u v
    · simpa using (h4 k).map_add u v
    · simpa using (h3 k).map_smul a u
    · simpa using (h4 k).map_smul a u
  · exact j.addCases (fun j => by simpa using hP₁.pos i) fun j => by simpa using hP₂.pos i
  · exact j.addCases (fun j => by simpa using hP₁.pos i) fun j => by simpa using hP₂.pos i
  · exact j.addCases (fun j => by simpa using hmove c₁ i (hP₁.le (hS₁.mem j))) fun j => by
      simpa using hmove c₂ i (hP₂.le (hS₂.mem j))
  · refine j.addCases (fun j => ?_) fun j => ?_
    · have h3 := hP₁.tendsto_glueF (w := ⟨ψ₁ j, hS₁.mem j⟩)
        (v := fun i => ⟨_, hmove c₁ i (hP₁.le (hS₁.mem j))⟩) fun _ => rfl
      refine h3.congr fun i => ?_
      rw [single_castAdd, together_apply, hS₁.fst_eq,
        show S₂ ((0 : E₁ × E₂).2, 0) = 0 from map_zero S₂]
      simp [Pi.single_apply]
    · have h3 : Tendsto (fun i => (r₂ i)⁻¹ • W.value ⟨_, hmove c₂ i (hP₂.le (hS₂.mem j))⟩ -
          (P i).glueF (0, W₂.value ⟨ψ₂ j, hS₂.mem j⟩)) l (𝓝 0) := hP₂.tendsto_glueF fun _ => rfl
      refine h3.congr fun i => ?_
      rw [single_natAdd, together_apply, hS₂.fst_eq,
        show S₁ ((0 : E₁ × E₂).1, 0) = 0 from map_zero S₁]
      simp [Pi.single_apply]
  · rw [det_sum]
    exact mul_pos hA₁ hA₂
  · intro y u x p hux hx hp
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (append n₁ n₂).surjective y
    set z := (together S₁ S₂).inverse (0, append n₁ n₂ (y₁, y₂)) with hz
    have hz' : together S₁ S₂ z = (0, append n₁ n₂ (y₁, y₂)) := hinv.self_apply_inverse _
    obtain ⟨⟨p₁, p₂⟩, hp'⟩ := (append m₁ m₂).surjective z.2
    rw [show z = (z.1, append m₁ m₂ (p₁, p₂)) from Prod.ext rfl hp'.symm, together_apply] at hz'
    obtain ⟨h3, h4⟩ := Prod.mk_inj.1 hz'
    obtain ⟨h3, h5⟩ := Prod.mk_inj.1 h3
    obtain ⟨h4, h6⟩ := Prod.mk_inj.1 ((append n₁ n₂).injective h4)
    rw [← hp', append_apply] at hp
    have ha₁ : Tendsto (fun i j => p i (Fin.castAdd m₂ j)) l (𝓝 p₁) :=
      tendsto_pi_nhds.2 fun j => by simpa using tendsto_pi_nhds.1 hp (Fin.castAdd m₂ j)
    have ha₂ : Tendsto (fun i j => p i (Fin.natAdd m₁ j)) l (𝓝 p₂) :=
      tendsto_pi_nhds.2 fun j => by simpa using tendsto_pi_nhds.1 hp (Fin.natAdd m₁ j)
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, mulVec_append] at hux ⊢
    have k₁ := hP₁.tendsto_border hΦ hQ₀ hD₁ hP₂.le hP₂.pos h₁₂ h₁ hQ₁ hS₁ hA₁' hS₂.mem
      (Prod.ext h3 h4) (hux.mono fun _ => And.left) ha₁ ha₂ (hux.mono fun _ => And.right) hx
    have k₂ := hP₂.tendsto_border (z := z.1.swap) hΦ hQ₀ hD₂ hP₁.le hP₁.pos h₂₁ h₂ hQ₂ hS₂
      hA₂' hS₁.mem (Prod.ext h5 h6) (hux.mono fun _ => And.left) ha₂ ha₁ (hux.mono fun i hi => by
        rw [← hi.2]
        congr 1
        exact add_comm _ _) hx
    rw [sum_append]
    refine tendsto_pi_nhds.2 fun k => k.addCases (fun k => ?_) fun k => ?_
    · simpa [append_apply] using k₁ k
    · simpa [append_apply] using k₂ k

end

/-- Operators with the same corner differ by an operator of finite rank. -/
private theorem sub_mem_of_corner_eq {S T : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}
    (h : corner S = corner T) :
    T - S ∈ approximable (E × (Fin m → ℝ)) (F × (Fin n → ℝ)) := by
  refine mem_approximable_prod ?_ (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  have h1 : .fst ℝ F (Fin n → ℝ) ∘L (T - S) = (.fst ℝ F (Fin n → ℝ) ∘L (T - S) ∘L
      .inr ℝ E (Fin m → ℝ)) ∘L .snd ℝ E (Fin m → ℝ) := ContinuousLinearMap.ext fun x => by
    have h2 : (T (x.1, 0)).1 - (S (x.1, 0)).1 = 0 := sub_eq_zero.2 (DFunLike.congr_fun h x.1).symm
    have h3 : x = (x.1, 0) + (0, x.2) := by simp
    change ((T - S) x).1 = ((T - S) (0, x.2)).1
    rw [h3, map_add, Prod.fst_add]
    exact (congrArg (· + _) h2).trans (by simp)
  rw [h1]
  exact mem_approximable_comp (mem_approximable_of_finiteDimensional _ (.inl inferInstance)) _

/-- **Borders which are moved apart** are read by operators with the sign of the operator which is
glued from those that read the borders. -/
theorem eventually_exists_reads_append [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁]
    [CompleteSpace E₂] (hΦ : ArePaths τ Φ ν) (hQ₀ : AreLocalForms Φ ν Q₀) (hP : IsExhausting l P)
    (hP₁ : W.IsPlaced W₁ τ Φ l P c₁ r₁) (hP₂ : W.IsPlaced W₂ τ Φ l (fun i => (P i).swap) c₂ r₂)
    (h₁₂ : IsFar Φ ν l U₂ (fun i => c₁ i - c₂ i) fun i => r₁ i / r₂ i)
    (h₂₁ : IsFar Φ ν l U₁ (fun i => c₂ i - c₁ i) fun i => r₂ i / r₁ i)
    (hD : ∀ᶠ i in l, W.Realises (D i) (L i)) (h₁ : W₁.Realises D₁ L₁) (h₂ : W₂.Realises D₂ L₂)
    (hD₁ : LooksLike Φ ν l D c₁ r₁ U₁ D₁) (hD₂ : LooksLike Φ ν l D c₂ r₂ U₂ D₂)
    (hL : IsSplitting l P L (L₁.prodMap L₂)) {f₁ f₂ : Border X X}
    (hf₁ : ∀ k, (fun u => f₁.Q u k) ∈ Q₀) (hf₂ : ∀ k, (fun u => f₂.Q u k) ∈ Q₀)
    {S₁ : E₁ × (Fin f₁.m → ℝ) →L[ℝ] F₁ × (Fin f₁.n → ℝ)} (hS₁ : W₁.Reads L₁ f₁.ψ f₁.Q f₁.M S₁)
    {S₂ : E₂ × (Fin f₂.m → ℝ) →L[ℝ] F₂ × (Fin f₂.n → ℝ)} (hS₂ : W₂.Reads L₂ f₂.ψ f₂.Q f₂.M S₂) :
    ∀ᶠ i in l,
      let f := (f₁.transport (τ (c₁ i)) (τ (-c₁ i))).append (f₂.transport (τ (c₂ i)) (τ (-c₂ i)))
      ∃ R : E × (Fin f.m → ℝ) →L[ℝ] F × (Fin f.n → ℝ), W.Reads (L i) f.ψ f.Q f.M R ∧
        sign ((P i).glued (L i) (together S₁ S₂)) R = 1 := by
  obtain ⟨m₁, n₁, ψ₁, Q₁, M₁⟩ := f₁
  obtain ⟨m₂, n₂, ψ₂, Q₂, M₂⟩ := f₂
  have hinv := isInvertible_together hS₁.isInvertible hS₂.isInvertible
  obtain ⟨ε, hε, h3⟩ := hP.exists_isInvertible_glued hinv
  rw [corner_together, hS₁.toHasVectors.corner_eq, hS₂.toHasVectors.corner_eq] at h3
  filter_upwards [eventually_exists_reads_of_reads hΦ hQ₀ hP hP₁ hP₂ h₁₂ h₂₁ hD h₁ h₂ hD₁ hD₂
    hL hf₁ hf₂ hS₁ hS₂, h3, hL ε hε] with i ⟨R, hR, hR'⟩ h3 h4
  refine ⟨R, hR, (sign_eq_relSign (h3 _ h4) hR.isInvertible (sub_mem_of_corner_eq ?_)).trans hR'⟩
  rw [Pieces.corner_glued, hR.toHasVectors.corner_eq]

end Append

end WeakSpaces

end FurtherProofs.InstantonKnot
