/-
Seifert matrices of the two links of a skein triple, for a Seifert surface in band position.
-/
import Canon.Lemmas.Knot.CrossingBand.SkeinTriple
import Canon.Lemmas.Knot.BandHomologyBasis
import Canon.Lemmas.Knot.FlatEdgeBasic
import Canon.Lemmas.Knot.SeifertProperLink
import Canon.Lemmas.Knot.BandNormal
import Canon.Lemmas.Knot.BandCoreLoop
import Canon.Lemmas.Knot.SeifertTwist
import Canon.Lemmas.Surface.TypeCompact

/-!
# Seifert matrices of the two links of a skein triple, for a surface in band position

Let `F` be a Seifert surface of a link `L` in band position for two different components, with
a matrix `S` of its Seifert form.  Gluing in the half-twisted band of sign `1`, respectively
`-1`, gives Seifert surfaces of the links `L₊`, `L₋` of a skein triple `(L₊, L₋, L)`.  The old
basis curves together with a loop through the core of the band form a basis of the first
homology of either surface, and the two normal fields agree except along the band, where they
differ by one full turn about the core.  Hence the two Seifert matrices are `S` bordered by the
same row and the same column, with corner entries `m` and `m + 1`.

## Main results

* `Knot.IsBandPosition.exists_isSkeinTriple_bordered`: the skein triple and the two bordered
  Seifert matrices.
-/

open scoped ContDiff Topology Manifold
open Set

noncomputable section

namespace Knot

variable {n : ℕ}

/-- The open box `|y| < 1`, `|x|, |y|, |z| < 7` is convex. -/
theorem convex_coreBox : Convex ℝ
    {p : EuclideanSpace ℝ (Fin 3) | |p 1| < 1 ∧ ∀ k, |p k| < 7} := by
  have key : ∀ (k : Fin 3) (M : ℝ) (p q : EuclideanSpace ℝ (Fin 3)) (a b : ℝ), 0 < a → 0 < b →
      a + b = 1 → |p k| < M → |q k| < M → |(a • p + b • q) k| < M := by
    intro k M p q a b ha hb hab hp hq
    rw [abs_lt] at hp hq ⊢
    have e : (a • p + b • q) k = a * p k + b * q k := by simp
    have hM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    rw [e]
    constructor
    · nlinarith [mul_pos ha (sub_pos.2 hp.1), mul_pos hb (sub_pos.2 hq.1)]
    · nlinarith [mul_pos ha (sub_pos.2 hp.2), mul_pos hb (sub_pos.2 hq.2)]
  rw [convex_iff_forall_pos]
  intro p hp q hq a b ha hb hab
  exact ⟨key 1 1 p q a b ha hb hab hp.1 hq.1, fun k => key k 7 p q a b ha hb hab (hp.2 k) (hq.2 k)⟩

/-- **The two bordered Seifert matrices of a skein triple.**  For a Seifert state in band
position for two different components `i`, `j` of the link `L`, with matrix `S` and coordinate
vectors `x k` of the components, there are a skein triple `(L₊, L₋, L)` and Seifert matrices of
`L₊` and of `L₋` that are `S` bordered by the same column `u` and the same row `v`, with corner
entries `c` and `c + 1`.  For the components `k` other than `i` and `j`, which the core of the
band does not meet, `u ⬝ᵥ x k = v ⬝ᵥ x k`. -/
theorem IsBandPosition.exists_isSkeinTriple_bordered {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    {L₀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {xc : Fin (n + 2) → Fin r → ℤ}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin (n + 2)}
    (hpos : IsBandPosition L F i j) (hij : i ≠ j) (st : IsSeifertState L₀ S xc L F) :
    ∃ (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (u v : Fin r → ℤ) (c : ℤ),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L ∧
      IsSeifertMatrix Lp (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c))) ∧
      IsSeifertMatrix Lm (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c + 1))) ∧
      ∀ k, k ≠ i → k ≠ j → u ⬝ᵥ xc k = v ⬝ᵥ xc k := by
  obtain ⟨-, ν, hF, x₀, a₀, b₀, hsm₀, hrep₀, hS₀, hco⟩ := st
  obtain ⟨Lp, Lm, νp, νm, hT, hp, hm, hνp, hνm⟩ :=
    hpos.exists_isSkeinTriple_isOrientedSurface hij hF
  obtain ⟨c, hc, hpc, hcore, hcF, hcoreF, havoid⟩ := hpos.exists_coreLoop hF
  obtain ⟨xp, ap, bp, hrepp, hap, hcp⟩ :=
    hpos.exists_basis_bandSurface hF a₀ b₀ hrep₀ hc hpc hcore hcF (Or.inl rfl)
  obtain ⟨xm, am, bm, hrepm, ham, hcm⟩ :=
    hpos.exists_basis_bandSurface hF a₀ b₀ hrep₀ hc hpc hcore hcF (Or.inr rfl)
  have hp' := hp
  have hm' := hm
  obtain ⟨⟨gp, hgp⟩, hintp, hedgep, hνp', hunitp, hop⟩ := hp
  obtain ⟨-, -, -, hνm', -, -⟩ := hm
  have hFp : IsCompact (bandSurface F 1) := isCompact_iff_compactSpace.2 hgp.compactSpace
  -- the curves, as curves of `ℝ³`
  set a : Fin r → ℝ → EuclideanSpace ℝ (Fin 3) := fun k t => (a₀ k (Circle.exp t) : _) with ha
  set A : Fin (r + 1) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun k t => (ap k (Circle.exp t) : _) with hA
  have hAa : ∀ k, A (Fin.castSucc k) = a k := fun k => by
    funext t
    exact hap k _
  have hAc : A (Fin.last r) = c := by
    funext t
    exact hcp t
  have hAm : (fun k t => (am k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = A := by
    funext k t
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [hcm t, ← hcp t]
    · rw [ham k, ← hap k]
  have hcFp : ∀ t, c t ∈ bandSurface F 1 := fun t => by
    rw [← hcp t]
    exact (ap (Fin.last r) (Circle.exp t)).2
  have haF : ∀ k t, a k t ∈ F := fun k t => (a₀ k (Circle.exp t)).2
  have hS'p : IsSeifertMatrix.OfCurves νp a S := by
    have hfun : ∀ ε : ℝ, ∀ k, IsSeifertMatrix.pushOff νp ε (a k) =
        IsSeifertMatrix.pushOff ν ε (a k) := fun ε k => by
      funext t
      simp only [IsSeifertMatrix.pushOff, hνp _ (haF k t)]
    filter_upwards [hS₀] with ε hε k l
    rw [hfun]
    exact hε k l
  -- the old curves stay out of the open box around the core
  have haK : ∀ k t, a k t ∉ {p : EuclideanSpace ℝ (Fin 3) | |p 1| < 1 ∧ ∀ k, |p k| < 7} := by
    rintro k t ⟨h1, h7⟩
    have hmem : a k t ∈ F ∩ {p | ∀ k, |p k| ≤ 7} := ⟨haF k t, fun k => (h7 k).le⟩
    rw [hpos.surface] at hmem
    exact absurd hmem.2.1 (not_le.2 h1)
  -- the normals along the core
  have hsub : ∀ t ∈ Icc (-1 : ℝ) 1, t ∈ Icc (-2 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set N : ℝ → ℝ := fun s => Real.sqrt (Skein.hill s ^ 2 + s ^ 2) with hN
  have hNpos : ∀ s, 0 < N s := fun s => Real.sqrt_pos.2 (hill_sq_add_sq_pos s)
  have hNN : ∀ s, N s * N s = Skein.hill s ^ 2 + s ^ 2 := fun s =>
    Real.mul_self_sqrt (hill_sq_add_sq_pos s).le
  set x : ℝ → ℝ := fun t => (N t)⁻¹ * t with hx
  set y : ℝ → ℝ := fun t => (N t)⁻¹ * Skein.hill t with hy
  have hxp : ∀ t ∈ Icc (-1 : ℝ) 1, νp (c t) =
      x t • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) -
        y t • (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    intro t ht
    rw [hcore t (hsub t ht), hpos.normal_core hF (Or.inl rfl) hp' hνp ht]
    ext k
    fin_cases k <;> simp [hx, hy, hN]
  have hxm : ∀ t ∈ Icc (-1 : ℝ) 1, νm (c t) =
      x t • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) +
        y t • (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    intro t ht
    rw [hcore t (hsub t ht), hpos.normal_core hF (Or.inr rfl) hm' hνm ht]
    ext k
    fin_cases k <;> simp [hx, hy, hN]
  have hxy : ∀ t, x t ^ 2 + y t ^ 2 = 1 := by
    intro t
    have h0 := (hNpos t).ne'
    simp only [hx, hy]
    field_simp
    rw [sq (N t), hNN t]
    ring
  have hagree : ∀ t ∈ Icc (1 : ℝ) (-1 + 2 * Real.pi), νp (c t) = νm (c t) := fun t ht => by
    have ht' : t ∈ Icc (1 : ℝ) (2 * Real.pi - 1) := ⟨ht.1, by linarith [ht.2]⟩
    rw [hνp _ (hcF t ht'), hνm _ (hcF t ht')]
  have hcK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (-1 : ℝ) 1, νp (c t) ≠ νm (c t) →
      c t + ε • νp (c t) ∈ {p : EuclideanSpace ℝ (Fin 3) | |p 1| < 1 ∧ ∀ k, |p k| < 7} ∧
        c t + ε • νm (c t) ∈ {p : EuclideanSpace ℝ (Fin 3) | |p 1| < 1 ∧ ∀ k, |p k| < 7} := by
    have hmem : Ioo (0 : ℝ) 7 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with ε hε t ht hne
    have hy0 : y t ≠ 0 := by
      intro h0
      apply hne
      rw [hxp t ht, hxm t ht, h0, zero_smul, sub_zero, add_zero]
    have hhill : Skein.hill t ≠ 0 := fun h0 => hy0 (by simp only [hy, h0, mul_zero])
    have hlt : |t| < 1 := by
      by_contra hcon
      exact hhill (Skein.hill_of_one_le (not_lt.1 hcon))
    have hx1 : |x t| ≤ 1 := by
      rw [← abs_one, ← sq_le_sq]
      nlinarith [hxy t, sq_nonneg (y t)]
    have hy1 : |y t| ≤ 1 := by
      rw [← abs_one, ← sq_le_sq]
      nlinarith [hxy t, sq_nonneg (x t)]
    have hεx : |ε * x t| < 7 := by
      rw [abs_mul, abs_of_pos hε.1]
      nlinarith [abs_nonneg (x t), hε.1, hε.2]
    have hεy : |ε * y t| < 7 := by
      rw [abs_mul, abs_of_pos hε.1]
      nlinarith [abs_nonneg (y t), hε.1, hε.2]
    have hf7 : |t| < 7 := by linarith
    rw [hxp t ht, hxm t ht, hcore t (hsub t ht)]
    refine ⟨⟨?_, fun k => ?_⟩, ⟨?_, fun k => ?_⟩⟩
    · simpa using hlt
    · fin_cases k
      · simpa using hεy
      · simpa using hf7
      · simpa using hεx
    · simpa using hlt
    · fin_cases k
      · simpa using hεy
      · simpa using hf7
      · simpa using hεx
  have hstr : ∀ t ∈ Icc (-2 : ℝ) 2, c t = (0 : EuclideanSpace ℝ (Fin 3)) +
      id t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    intro t ht
    rw [hcore t ht]
    ext k
    fin_cases k <;> simp
  have hback : ∀ s ∈ Icc (2 : ℝ) (-2 + 2 * Real.pi), ∀ t ∈ Icc (-1 : ℝ) 1, c s ≠ c t := by
    intro s hs t ht
    rw [hcore t (hsub t ht)]
    exact havoid s ⟨hs.1, by linarith [hs.2]⟩ t (abs_le.2 ht)
  have hxz : ∀ t ∈ Icc (-1 : ℝ) 1, x t = 0 → t = 0 := by
    intro t _ h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (inv_eq_zero.1 h) (hNpos t).ne'
    · exact h
  have hx0 : x 0 = 0 := by simp only [hx, mul_zero]
  have hy0 : 0 < y 0 := by
    simp only [hy, Skein.hill_zero, mul_one]
    exact inv_pos.2 (hNpos 0)
  have hxd : HasDerivAt x 1 0 := by
    have hNd : DifferentiableAt ℝ N 0 := by
      have h3 : DifferentiableAt ℝ (fun s : ℝ => Skein.hill s ^ 2 + s ^ 2) 0 :=
        (((Skein.contDiff_hill.differentiable (by simp)).differentiableAt).pow 2).add
          (differentiableAt_id.pow 2)
      exact h3.sqrt (hill_sq_add_sq_pos 0).ne'
    have h4 : HasDerivAt (fun t => (N t)⁻¹ * t)
        (-(deriv N 0) / N 0 ^ 2 * 0 + (N 0)⁻¹ * 1) 0 :=
      (hNd.hasDerivAt.inv (hNpos 0).ne').mul (hasDerivAt_id 0)
    have hN0 : N 0 = 1 := by simp [hN, Skein.hill_zero]
    have e : -(deriv N 0) / N 0 ^ 2 * 0 + (N 0)⁻¹ * 1 = 1 := by
      rw [hN0]
      simp
    rw [e] at h4
    exact h4
  have he₂ : inner ℝ (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have he₃ : inner ℝ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have h23 : inner ℝ (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 1] = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hn₂ : ‖(!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hn₃ : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have htp : 0 < tripleProduct (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[-1, 0, 0]
      !₂[0, 0, 1] := by
    simp [Vassiliev.tripleProduct_eq]
  obtain ⟨u, v, m, hOp, hOm⟩ := IsSeifertMatrix.OfCurves.exists_bordered_of_frame hFp hintp
    hedgep hνp' hνm' hunitp (fun γ w hγ hw => (hop γ w hγ hw).1) hsm₀
    (fun k t => by simp only [Circle.periodic_exp t])
    (fun k t => subset_bandSurface F 1 (haF k t))
    (fun k t => by rw [hνp _ (haF k t), hνm _ (haF k t)]) convex_coreBox haK hc hpc hcFp
    (t₁ := -2) (t₁' := -1) (t₀ := 0) (t₂' := 1) (t₂ := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hcK (strictMono_id.strictMonoOn _) one_pos (hasDerivAt_id 0) hstr
    hback hagree he₂ he₃ h23 hn₂ hn₃ htp hxp hxm hxz hx0 one_pos hxd hy0
    (fun t _ => (hxy t).le) hS'p hAa hAc
  have hsmA : ∀ k, ContDiff ℝ ∞ (A k) := fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [hAc]
      exact hc
    · rw [hAa k]
      exact hsm₀ k
  refine ⟨Lp, Lm, u, v, m, hT, ⟨bandSurface F 1, νp, hp', xp, ap, bp, hsmA, hrepp, hOp⟩,
    ⟨bandSurface F (-1), νm, hm', xm, am, bm, fun k => ?_, hrepm, ?_⟩, fun k hki hkj => ?_⟩
  · have := hsmA k
    rw [← hAm] at this
    exact this
  · rw [hAm]
    exact hOm
  -- the component `k` as a curve of `F`, away from the core of the band
  obtain ⟨⟨g₀, hg₀⟩, hintF, hedgeF, -⟩ := hF
  have : ConnectedSpace F := hg₀.connectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_of_surface hintF hedgeF
  have : ConnectedSpace (bandSurface F 1) := hgp.connectedSpace
  have : PathConnectedSpace (bandSurface F 1) := pathConnectedSpace_of_surface hintp hedgep
  have hLF : ∀ t, L k t ∈ F := fun t =>
    (hedgeF _ (mem_iUnion.2 ⟨k, mem_range_self t⟩)).mem (mem_iUnion.2 ⟨k, mem_range_self t⟩)
  have hcube : ∀ t, ¬ ∀ l, |L k t l| ≤ 7 := fun t h7 => by
    have hmem : L k t ∈ L.carrier ∩ {p | ∀ l, |p l| ≤ 7} :=
      ⟨mem_iUnion.2 ⟨k, mem_range_self t⟩, h7⟩
    rw [hpos.carrier] at hmem
    obtain ⟨h2, h1, -⟩ := hmem
    obtain ⟨a', c', -, hi'⟩ := hpos.upper
    obtain ⟨b', d', -, hj'⟩ := hpos.lower
    have h0 : L k t 0 ∈ Icc (-7 : ℝ) 7 := abs_le.1 (h7 0)
    have hext : ∀ y : ℝ, L k t 1 = y → L k t = !₂[L k t 0, y, 0] := fun y hy => by
      ext l
      fin_cases l <;> simp [hy, h2]
    rcases eq_or_eq_neg_of_abs_eq h1 with h | h
    · exact hki (L.injective ((hext 1 h).trans (hi' _ h0).symm)).1
    · exact hkj (L.injective ((hext (-1) h).trans (hj' _ h0).symm)).1
  have hdisj : ∀ s t, c s ≠ L k t := fun s t h => by
    obtain ⟨s', hs', hss'⟩ := hpc.exists_mem_Ico (by positivity : (0 : ℝ) < 2 * Real.pi) s (-2)
    rw [hss'] at h
    by_cases h2 : s' ≤ 2
    · refine hcube t fun l => ?_
      rw [← h, hcore s' ⟨hs'.1, h2⟩]
      have := abs_le.2 ⟨hs'.1, h2⟩
      fin_cases l
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith
      · simp
    · exact (hcoreF s' ⟨(not_le.1 h2).le, by linarith [hs'.2]⟩).2
        (h ▸ mem_iUnion.2 ⟨k, mem_range_self t⟩)
  -- its class in the surface with the band
  obtain ⟨d, hd⟩ := exists_circleMap_of_periodic (X := F) (f := fun t => ⟨L k t, hLF t⟩)
    ((L.contDiff k).continuous.subtype_mk _) (fun t => Subtype.ext (L.periodic k t))
  have hdL : ∀ t, (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L k t := fun t => by rw [hd]
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop x₀ d
  let ι : C(F, bandSurface F 1) := ⟨Set.inclusion (subset_bandSurface F 1), by fun_prop⟩
  choose g hg using fun l => FundamentalGroup.exists_representsLoop (ι x₀) (ap l)
  let gd : Fin 2 → FundamentalGroup (bandSurface F 1) (ι x₀) :=
    ![FundamentalGroup.map ι x₀ γ, g (Fin.last r)]
  let ad : Fin 2 → C(Circle, bandSurface F 1) := ![ι.comp d, ap (Fin.last r)]
  let P : Matrix (Fin (r + 1)) (Fin 2) ℤ := Matrix.of fun l s =>
    (![Fin.snoc (α := fun _ => ℤ) (xc k) 0, Pi.single (Fin.last r) 1] :
      Fin 2 → Fin (r + 1) → ℤ) s l
  have hcast : ∀ l, ap (Fin.castSucc l) = ι.comp (a₀ l) := fun l =>
    ContinuousMap.ext fun z => Subtype.ext (hap l z)
  have hP : ∀ s, Additive.ofMul (Abelianization.of (gd s)) =
      ∑ l, P l s • Additive.ofMul (Abelianization.of (g l)) := by
    let Φ : Additive (Abelianization (FundamentalGroup F x₀)) →+
        Additive (Abelianization (FundamentalGroup (bandSurface F 1) (ι x₀))) :=
      (Abelianization.map (FundamentalGroup.map ι x₀)).toAdditive
    have hΦ : ∀ γ', Φ (Additive.ofMul (Abelianization.of γ')) = Additive.ofMul
        (Abelianization.of (FundamentalGroup.map ι x₀ γ')) := fun γ' => rfl
    have hΦb : ∀ l, Φ (b₀ l) = Additive.ofMul (Abelianization.of (g (Fin.castSucc l))) :=
      fun l => by
        obtain ⟨g', hg', hbg'⟩ := hrep₀ l
        have h' := hg'.map ι
        rw [← hcast l] at h'
        rw [hbg', hΦ]
        exact congrArg Additive.ofMul (h'.map_eq Abelianization.of (hg _))
    intro s
    fin_cases s
    · show Additive.ofMul (Abelianization.of (FundamentalGroup.map ι x₀ γ)) = _
      rw [← hΦ, ← b₀.sum_repr (Additive.ofMul (Abelianization.of γ)), map_sum,
        Fin.sum_univ_castSucc]
      simp [P, hco k d γ hdL hγ, hΦb, map_zsmul]
    · show Additive.ofMul (Abelianization.of (g (Fin.last r))) = _
      rw [Finset.sum_eq_single (Fin.last r) (fun l _ hl => by simp [P, hl])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [P]
  have hsmd : ∀ s, ContDiff ℝ ∞ fun t => (ad s (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    intro s
    fin_cases s
    · simpa [ad, ι, hdL] using L.contDiff k
    · exact hsmA _
  have hlin := eventually_curveLinkingNumber_eq_sum hFp hintp hedgep hνp' hunitp
    (fun γ w hγ hw => (hop γ w hγ hw).1) ap g hg hsmA ad gd
    (fun s => by
      fin_cases s
      · exact hγ.map ι
      · exact hg _) hsmd P hP
  have hcd := eventually_curveLinkingNumber_pushOff_eq_of_disjoint hFp hintp hedgep hνp' hunitp
    (fun γ w hγ hw => (hop γ w hγ hw).1) hc (L.contDiff k) hpc (L.periodic k) hcFp
    (fun t => subset_bandSurface F 1 (hLF t)) hdisj
  have hdc := eventually_curveLinkingNumber_pushOff_eq_of_disjoint hFp hintp hedgep hνp' hunitp
    (fun γ w hγ hw => (hop γ w hγ hw).1) (L.contDiff k) hc (L.periodic k) hpc
    (fun t => subset_bandSurface F 1 (hLF t)) hcFp (fun s t h => hdisj t s h.symm)
  obtain ⟨ε, ⟨hε, hεcd⟩, hεdc, hεO⟩ := ((hlin.and hcd).and (hdc.and hOp)).exists
  have hsymm : curveLinkingNumber (L k) c = curveLinkingNumber c (L k) := by
    unfold curveLinkingNumber
    rw [linkingIntegral_symm ((L.contDiff k).of_le ENat.LEInfty.out)
      (hc.of_le ENat.LEInfty.out) fun s t h => hdisj t s h.symm]
  have h01 := hε 0 1
  have h10 := hε 1 0
  simp only [ad, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousMap.comp_apply] at h01 h10
  have eA : ∀ l l', curveLinkingNumber
      (fun t => (ap l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun t => (ap l' (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
        ε • νp (ap l' (Circle.exp t))) = _ := fun l l' => (hεO l l').symm
  have e : curveLinkingNumber c (IsSeifertMatrix.pushOff νp ε (L k)) = v ⬝ᵥ xc k ∧
      curveLinkingNumber (L k) (IsSeifertMatrix.pushOff νp ε c) = u ⬝ᵥ xc k := by
    constructor
    · rw [← funext hcp, ← funext hdL]
      refine h10.trans ?_
      simp [eA, P, Fin.sum_univ_castSucc, dotProduct, Pi.single_apply]
    · rw [← funext hcp, ← funext hdL]
      refine h01.trans ?_
      simp [eA, P, Fin.sum_univ_castSucc, dotProduct, Pi.single_apply,
        mul_comm]
  rw [← e.1, ← e.2, hεdc, hεcd, hsymm]

end Knot
