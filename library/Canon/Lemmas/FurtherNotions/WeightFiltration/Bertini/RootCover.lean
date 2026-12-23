/-
Root covers of a submanifold with a torus action.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Bertini.Transverse
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Root covers

Roots of general semi-invariant functions are adjoined to a submanifold `Y` of `ℂ^σ` with a torus
action.  The result is again a submanifold, and the torus acts on it freely.  Where some coordinates
are transverse on `Y`, they are so on the root cover.

## Main definitions

* `FurtherNotions.WeightFiltration.rootCover Y D h`: the points of `Y` together with `D`-th roots of the
  values of the functions `h k`.

## Main results

* `FurtherNotions.WeightFiltration.exists_rootCover`: for general `h k` the root cover is a submanifold,
  and transverse coordinates of `Y` are transverse on it.
-/

open Set Filter Topology Function MvPolynomial

namespace FurtherNotions.WeightFiltration

/-- Polynomials are smooth functions. -/
theorem contDiff_eval {σ : Type} [Fintype σ] (q : MvPolynomial σ ℂ) :
    ContDiff ℂ 1 fun y : σ → ℂ => eval y q :=
  (AnalyticOnNhd.eval_mvPolynomial q).contDiff

variable {σ κ : Type}

/-- The points `x` of the set `Y` together with `D`-th roots of the values `h k x`. -/
def rootCover (Y : Set (σ → ℂ)) (D : ℕ) (h : κ → MvPolynomial σ ℂ) : Set (σ ⊕ κ → ℂ) :=
  {x | x ∘ Sum.inl ∈ Y ∧ ∀ k, x (Sum.inr k) ^ D = eval (x ∘ Sum.inl) (h k)}

/-- The root cover of an algebraic set is algebraic. -/
theorem IsZariskiClosed.rootCover {Y : Set (σ → ℂ)} (hY : IsZariskiClosed Y) (D : ℕ)
    (h : κ → MvPolynomial σ ℂ) : IsZariskiClosed (rootCover Y D h) := by
  obtain ⟨P, hP⟩ := hY
  refine ⟨rename Sum.inl '' P ∪ range fun k => X (Sum.inr k) ^ D - rename Sum.inl (h k),
    fun x => ?_⟩
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, eval_rename,
    map_sub, map_pow, eval_X, sub_eq_zero]
  exact and_congr (hP _) Iff.rfl

/-- The root cover maps onto the given set. -/
theorem image_rootCover (Y : Set (σ → ℂ)) {D : ℕ} (hD : D ≠ 0) (h : κ → MvPolynomial σ ℂ) :
    (fun x => x ∘ Sum.inl) '' rootCover Y D h = Y := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => hx.1) fun y hy => ?_
  choose z hz using fun k => IsAlgClosed.exists_pow_nat_eq (eval y (h k)) (Nat.pos_of_ne_zero hD)
  exact ⟨Sum.elim y z, ⟨hy, hz⟩, rfl⟩

/-- The root cover of a compact set is compact. -/
theorem isCompact_rootCover [Fintype σ] [Fintype κ] {K : Set (σ → ℂ)} (hK : IsCompact K) {D : ℕ}
    (hD : D ≠ 0) (h : κ → MvPolynomial σ ℂ) : IsCompact (rootCover K D h) := by
  have hcont : Continuous fun x : σ ⊕ κ → ℂ => x ∘ Sum.inl := by fun_prop
  have hev : ∀ k, Continuous fun y : σ → ℂ => eval y (h k) := fun k =>
    (contDiff_eval (h k)).continuous
  have hclosed : IsClosed {x : σ ⊕ κ → ℂ | ∀ k, x (Sum.inr k) ^ D = eval (x ∘ Sum.inl) (h k)} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq (by fun_prop) ((hev k).comp hcont)
  refine Metric.isCompact_of_isClosed_isBounded ((hK.isClosed.preimage hcont).inter hclosed) ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  choose M hM using fun k => hK.exists_bound_of_continuousOn (hev k).continuousOn
  refine isBounded_iff_forall_norm_le.2 ⟨max (max R 1) (∑ k, |M k|), fun x hx => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with i | k
  · exact ((norm_le_pi_norm (x ∘ Sum.inl) i).trans (hR _ hx.1)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · rcases le_total ‖x (Sum.inr k)‖ 1 with h1 | h1
    · exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
    · calc ‖x (Sum.inr k)‖ ≤ ‖x (Sum.inr k)‖ ^ D := le_self_pow₀ h1 hD
        _ = ‖eval (x ∘ Sum.inl) (h k)‖ := by rw [← norm_pow, hx.2 k]
        _ ≤ |M k| := (hM k _ hx.1).trans (le_abs_self _)
        _ ≤ ∑ k, |M k| := Finset.single_le_sum (fun k _ => abs_nonneg (M k)) (Finset.mem_univ k)
        _ ≤ _ := le_max_right _ _

/-- The torus acts on the root cover of a stable set, when the functions `h k` are multiplied by the
`D`-th powers of characters. -/
theorem torusAct_mem_rootCover {J : Type} [Fintype J] {Y : Set (σ → ℂ)} {D : ℕ}
    {h : κ → MvPolynomial σ ℂ} {ψ : σ → J → ℤ} {χ : κ → J → ℤ} {t : J → ℂˣ}
    (hY : ∀ y ∈ Y, torusAct ψ t y ∈ Y)
    (hh : ∀ k y, eval (torusAct ψ t y) (h k) = ((∏ j, t j ^ χ k j : ℂˣ) : ℂ) ^ D * eval y (h k))
    {x : σ ⊕ κ → ℂ} (hx : x ∈ rootCover Y D h) :
    torusAct (Sum.elim ψ χ) t x ∈ rootCover Y D h := by
  refine ⟨hY _ hx.1, fun k => ?_⟩
  have h1 : torusAct (Sum.elim ψ χ) t x ∘ Sum.inl = torusAct ψ t (x ∘ Sum.inl) := rfl
  rw [h1, hh, ← hx.2 k, ← mul_pow]
  rfl

variable [Fintype σ] [Fintype κ]

/-- The root cover is a submanifold where the functions `h k` are transverse.  Coordinates that are
transverse on `Y` together with these functions are transverse on the root cover. -/
theorem isTransverseAt_rootCover {Y : Set (σ → ℂ)} {D : ℕ} (hD : D ≠ 0)
    {h : κ → MvPolynomial σ ℂ} {I : Set σ} {x : σ ⊕ κ → ℂ} (hx : x ∈ rootCover Y D h)
    (hY : IsTransverseAt Y (Sum.elim (fun (i : I) y => y i) fun k y => eval y (h k))
      (x ∘ Sum.inl)) : IsTransverseAt (rootCover Y D h) (fun (i : I) x => x (Sum.inl i)) x := by
  classical
  obtain ⟨r, g, hg, hgY, hs⟩ := hY
  let p : (σ ⊕ κ → ℂ) →L[ℂ] σ → ℂ := ContinuousLinearMap.pi fun i => .proj (Sum.inl i)
  let f : (σ ⊕ κ → ℂ) → (Fin r → ℂ) × (κ → ℂ) := fun x =>
    (g (p x), fun k => x (Sum.inr k) ^ D - eval (p x) (h k))
  have hf : ContDiffAt ℂ 1 f x := (hg.comp x p.contDiff.contDiffAt).prodMk
    (contDiffAt_pi.2 fun k => ((contDiffAt_apply ℂ ℂ (Sum.inr k) x).pow D).sub
      ((contDiff_eval (h k)).comp p.contDiff).contDiffAt)
  have hd : HasFDerivAt f (((fderiv ℂ g (x ∘ Sum.inl)).comp p).prod (ContinuousLinearMap.pi
      fun k => (D * x (Sum.inr k) ^ (D - 1)) • .proj (Sum.inr k) -
        (fderiv ℂ (fun y => eval y (h k)) (x ∘ Sum.inl)).comp p)) x := by
    refine HasFDerivAt.prodMk ?_ (hasFDerivAt_pi.2 fun k => HasFDerivAt.sub ?_ ?_)
    · exact (hg.differentiableAt one_ne_zero).hasFDerivAt.comp x p.hasFDerivAt
    · simpa using (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ => ℂ) (Sum.inr k) x).pow D
    · exact ((contDiff_eval (h k)).differentiable one_ne_zero _).hasFDerivAt.comp x p.hasFDerivAt
  refine isTransverseAt_of_equation hf ?_ ?_
  · filter_upwards [p.continuous.continuousAt.eventually hgY] with z hz
    rw [Prod.mk_eq_zero, ← hz, funext_iff]
    simp only [Pi.zero_apply, sub_eq_zero]
    rfl
  · rw [hd.fderiv]
    rintro ⟨a, b⟩ c
    obtain ⟨u, hu, huc⟩ := hs a (Sum.elim c fun k => -b k)
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at huc
    obtain ⟨huc, hub⟩ := huc
    refine ⟨Sum.elim u fun k => (b k + fderiv ℂ (fun y => eval y (h k)) (x ∘ Sum.inl) u) /
      (D * x (Sum.inr k) ^ (D - 1)), Prod.ext hu (funext fun k => ?_), fun i hi => ?_⟩
    · have hpu : ∀ w, p (Sum.elim u w) = u := fun w => rfl
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, sub_apply,
        smul_apply, ContinuousLinearMap.proj_apply, Sum.elim_inr, ContinuousLinearMap.comp_apply,
        hpu, smul_eq_mul]
      rcases eq_or_ne (x (Sum.inr k)) 0 with h0 | h0
      · have : eval (x ∘ Sum.inl) (h k) = 0 := by rw [← hx.2 k, h0, zero_pow hD]
        rw [hub k this]
        simp
      · rw [mul_div_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 hD) (pow_ne_zero _ h0)),
          add_sub_cancel_right]
    · rw [← huc i hi, (hasFDerivAt_apply _ _).fderiv, (hasFDerivAt_apply _ _).fderiv]
      rfl

omit [Fintype κ] in
/-- More functions than there are coordinates cannot be transverse where all of them vanish. -/
theorem IsTransverseAt.exists_ne_zero {Y : Set (σ → ℂ)} {h : κ → (σ → ℂ) → ℂ} {y : σ → ℂ}
    (hy : IsTransverseAt Y h y) {f : Option σ → κ} (hf : Injective f) : ∃ i, h (f i) y ≠ 0 := by
  classical
  by_contra! h0
  obtain ⟨r, g, -, -, hs⟩ := hy
  let L : (σ → ℂ) →ₗ[ℂ] Option σ → ℂ := LinearMap.pi fun i => (fderiv ℂ (h (f i)) y).toLinearMap
  have hL : Surjective L := fun b => by
    obtain ⟨v, -, hv⟩ := hs 0 (extend f b 0)
    exact ⟨v, funext fun i => (hv (f i) (h0 i)).trans (hf.extend_apply b 0 i)⟩
  have := LinearMap.finrank_le_finrank_of_surjective hL
  simp at this

/-- Let `Y` be a submanifold of `ℂ^σ` with finitely many finite families of polynomials, each
without common zeros on `Y`.  Then there are linear combinations of the members of each family,
again without common zeros, such that the root cover of `Y` is a submanifold, on which coordinates
are transverse wherever they are so on `Y`. -/
theorem exists_rootCover {J : Type} [Fintype J] {Y : Set (σ → ℂ)}
    (hY : ∀ y ∈ Y, IsSubmanifoldAt Y y) {D : ℕ} (hD : D ≠ 0) {ι : J → Type} [∀ j, Fintype (ι j)]
    {q : ∀ j, ι j → MvPolynomial σ ℂ} (hq : ∀ j, ∀ y ∈ Y, ∃ i, eval y (q j i) ≠ 0) :
    ∃ h : J × Option σ → MvPolynomial σ ℂ, (∀ k, ∃ c : ι k.1 → ℂ, h k = ∑ i, c i • q k.1 i) ∧
      (∀ j, ∀ y ∈ Y, ∃ i, eval y (h (j, i)) ≠ 0) ∧
        ∀ x ∈ rootCover Y D h, ∀ I : Set σ, IsTransverseAt Y (fun (i : I) y => y i) (x ∘ Sum.inl) →
          IsTransverseAt (rootCover Y D h) (fun (i : I) x => x (Sum.inl i)) x := by
  obtain ⟨h, hc, hh⟩ := exists_isTransverseAt (κ := J × Option σ) (ι := fun k => ι k.1) (Y := Y)
    (e := fun i y => y i) (fun i => contDiff_apply ℂ ℂ i)
    (q := fun k i y => eval y (q k.1 i)) (fun k i => contDiff_eval _) fun k => hq k.1
  choose c hc using hc
  have hc' : h = fun k y => eval y (∑ i, c k i • q k.1 i) := by
    simp [funext_iff, hc, smul_eval]
  rw [hc'] at hh
  refine ⟨_, fun k => ⟨c k, rfl⟩, fun j y hy => ?_,
    fun x hx I hI => isTransverseAt_rootCover hD hx (hh _ hx.1 I hI)⟩
  exact ((hh y hy ∅ (hY y hy).isTransverseAt_of_isEmpty).of_injective Sum.inr_injective
    fun _ => rfl).exists_ne_zero (Prod.mk_right_injective j)

end FurtherNotions.WeightFiltration
