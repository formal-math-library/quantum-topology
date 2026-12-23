import Canon.Lemmas.FundamentalGroup.VanKampenSeparating
import Canon.Lemmas.Knot.SeifertAlexanderModule
import Canon.Lemmas.Knot.SeifertPushOffHoms

/-!
# The Seifert form of a closed surface: the symmetrised form is unimodular

Let `F` be a closed connected smooth surface in `ℝ³` with a smooth field `ν` of unit normal
vectors, and let `S` be a matrix of its Seifert form: `S i j` is the linking number of a closed
curve `a i` with the push-off of `a j` along `ν`, for curves whose classes form a basis of the
first homology of `F`.  This file proves that the columns of `S` are integer combinations of the
columns of `S + Sᵀ` (`Knot.exists_add_transpose_mul_eq_of_closed`); when `det (S - Sᵀ) = 1`, which
holds by the unimodularity of the intersection form of `F`, it follows that
`det (S + Sᵀ) = ± 1` (`Knot.natAbs_det_add_transpose_of_closed`).

The proof is the Mayer–Vietoris argument for the two sides of `F`, made with fundamental groups.
The surface has a two-sided collar in `ℝ³` (`Knot.exists_bicollar_real`).  Attach to every loop
`w` in the complement of `F` the vector of its linking numbers with the curves `a i`, modulo the
columns of `S + Sᵀ`.  The two push-offs of a loop `g` of `F` have the vectors `S z` and `Sᵀ z`,
where `z` is the vector of the coordinates of the class of `g`, so their sum vanishes modulo the
columns of `S + Sᵀ`.  As `ℝ³` is simply connected, the theorem of Seifert and van Kampen for the
collar (`VanKampen.family_eq_one_of_collar`) shows that the vector of every loop in the
complement vanishes modulo these columns; for the push-off of `a j` this vector is the `j`-th
column of `S`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The inclusion of the complement of a set `F` of `ℝ³` in the complement of a closed curve `K`
of `F`. -/
def complToCompl {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ∀ t, K t ∈ F) :
    C(↥Fᶜ, ↥(Set.range K)ᶜ) :=
  ⟨fun x => ⟨(x : EuclideanSpace ℝ (Fin 3)), fun ⟨t, ht⟩ => x.2 (ht ▸ hK t)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The inclusion `Knot.complToCompl` does not move the points. -/
@[simp] theorem coe_complToCompl {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ∀ t, K t ∈ F)
    (x : ↥Fᶜ) : (complToCompl hK x : EuclideanSpace ℝ (Fin 3)) = x :=
  rfl

/-- A continuous map to `ℝ³` whose values lie off the set `F`, as a map to the complement of
`F`. -/
def toCompl {X : Type*} [TopologicalSpace X] (φ : C(X, EuclideanSpace ℝ (Fin 3)))
    (hφ : ∀ x, φ x ∉ F) : C(X, ↥Fᶜ) :=
  ⟨fun x => ⟨φ x, hφ x⟩, φ.continuous.subtype_mk _⟩

/-- The map `Knot.toCompl` does not move the points. -/
@[simp] theorem coe_toCompl {X : Type*} [TopologicalSpace X]
    (φ : C(X, EuclideanSpace ℝ (Fin 3))) (hφ : ∀ x, φ x ∉ F) (x : X) :
    (toCompl φ hφ x : EuclideanSpace ℝ (Fin 3)) = φ x :=
  rfl

/-- **A two-sided collar of a closed surface.**  A closed smooth surface `F` in `ℝ³` with unit
normal field `ν` has an open embedding `Φ` of `F × ℝ` into `ℝ³` that is the inclusion at height
`0`, and moves each point `p` along the line through `p` spanned by `ν p`, by less than `ε₀`, to
the positive side at height `1` and to the negative side at height `-1`. -/
theorem exists_bicollar_real_of_closed (hint : ∀ p ∈ F, IsSurfaceAt F p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ Φ : ↥F × ℝ → EuclideanSpace ℝ (Fin 3), Topology.IsOpenEmbedding Φ ∧
      (∀ p : F, Φ (p, 0) = p) ∧
      (∀ p : F, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ Φ (p, 1) = (p : EuclideanSpace ℝ (Fin 3)) + s • ν p) ∧
      ∀ p : F, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧
        Φ (p, -1) = (p : EuclideanSpace ℝ (Fin 3)) - s • ν p := by
  obtain ⟨Φ₀, hΦ₀, h0, hp, hm⟩ := exists_bicollar_real (K := (∅ : Set (EuclideanSpace ℝ (Fin 3))))
    isClosed_empty (fun p hp => hint p hp.1) hν hunit ho hε₀
  have hFe : F = F \ ∅ := Set.sdiff_empty.symm
  set e : ↥F ≃ₜ ↥(F \ (∅ : Set (EuclideanSpace ℝ (Fin 3)))) := Homeomorph.setCongr hFe with he
  have hopen : IsOpen ((∅ : Set (EuclideanSpace ℝ (Fin 3)))ᶜ) := isClosed_empty.isOpen_compl
  refine ⟨fun q => ((Φ₀ (e q.1, q.2) : ↥((∅ : Set (EuclideanSpace ℝ (Fin 3)))ᶜ)) :
      EuclideanSpace ℝ (Fin 3)),
    hopen.isOpenEmbedding_subtypeVal.comp
      (hΦ₀.comp (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding),
    fun p => h0 (e p), fun p => hp (e p), fun p => hm (e p)⟩

/-- **The columns of a Seifert matrix of a closed surface.**  Let `F` be a compact, path connected
smooth surface without boundary in `ℝ³` and `ν` a smooth field of unit vectors normal to `F`.
Let `a i` be smooth closed curves of `F` whose classes form a basis of the abelianised
fundamental group of `F`, and `S i j` the linking number of `a i` with the push-off of `a j` by
`ε` along `ν`, for small `ε > 0`.  Then `S = (S + Sᵀ) X` for an integer matrix `X`. -/
theorem exists_add_transpose_mul_eq_of_closed (hF : IsCompact F) [PathConnectedSpace F]
    (hint : ∀ p ∈ F, IsSurfaceAt F p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    ∃ X : Matrix (Fin r) (Fin r) ℤ, (S + S.transpose) * X = S := by
  classical
  have hFcl : IsClosed F := hF.isClosed
  have hνc : Continuous ν := hν.continuous
  choose γ hγrep hγb using hb
  -- the width of the push-offs
  obtain ⟨ε₁, hε₁, hcol⟩ := exists_pos_forall_sub_smul_ne_add_smul (C := ∅) hF
    (fun p hp => hint p hp.1) (fun p hp => absurd hp (Set.notMem_empty p)) hνc.continuousOn
    hunit ho
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
  have hδ' : (0 : ℝ) < δ := hδ
  have hmin : 0 < min δ ε₁ := lt_min hδ' hε₁
  set ε₀ : ℝ := min δ ε₁ / 2 with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hε₀δ : ε₀ < δ := by
    have := min_le_left δ ε₁
    linarith
  have hε₀ε₁ : ε₀ < ε₁ := by
    have := min_le_right δ ε₁
    linarith
  -- the push-offs by at most `ε₀` leave the surface
  have hoffp : ∀ s : ℝ, 0 < s → s ≤ ε₀ → ∀ p ∈ F, p + s • ν p ∉ F := by
    intro s hs hs' p hp hmem
    have := hcol s hs (lt_of_le_of_lt hs' hε₀ε₁) 0 ⟨le_rfl, zero_le_one⟩ (p + s • ν p) hmem p hp
    simp at this
  have hoffm : ∀ s : ℝ, 0 < s → s ≤ ε₀ → ∀ p ∈ F, p - s • ν p ∉ F := by
    intro s hs hs' p hp hmem
    have := hcol s hs (lt_of_le_of_lt hs' hε₀ε₁) 1 ⟨zero_le_one, le_rfl⟩ p hp (p - s • ν p) hmem
    simp at this
  -- the two push-offs of the surface by `ε₀`, as maps to the complement
  let pp : C(↥F, ↥Fᶜ) := toCompl
    ⟨fun p : F => (p : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν p, by fun_prop⟩
    (fun p => hoffp ε₀ hε₀pos le_rfl p p.2)
  let pm : C(↥F, ↥Fᶜ) := toCompl
    ⟨fun p : F => (p : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν p, by fun_prop⟩
    (fun p => hoffm ε₀ hε₀pos le_rfl p p.2)
  -- the collar and its two ends
  obtain ⟨Φ, hΦ, hΦ0, hΦp, hΦm⟩ := exists_bicollar_real_of_closed hint hν hunit ho hε₀pos
  have hoff : ∀ (p : F) (t : ℝ), t ≠ 0 → Φ (p, t) ∈ Fᶜ := by
    intro p t ht hmem
    have h1 : Φ (⟨_, hmem⟩, 0) = Φ (p, t) := hΦ0 _
    exact ht (congrArg Prod.snd (hΦ.injective h1)).symm
  have hcut : Fᶜᶜ = Φ '' {z : ↥F × ℝ | z.2 = 0} := by
    ext x
    constructor
    · intro hx
      have hxF : x ∈ F := not_not.1 hx
      exact ⟨(⟨x, hxF⟩, 0), rfl, hΦ0 _⟩
    · rintro ⟨⟨p, t⟩, ht, rfl⟩
      have ht' : t = 0 := ht
      subst ht'
      intro hx
      exact hx (by rw [hΦ0]; exact p.2)
  let ip : C(↥F, ↥Fᶜ) :=
    ⟨fun p => ⟨Φ (p, 1), hoff p 1 one_ne_zero⟩,
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let im : C(↥F, ↥Fᶜ) :=
    ⟨fun p => ⟨Φ (p, -1), hoff p (-1) (by norm_num)⟩,
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  -- the curves and their linking homomorphisms
  set K : Fin r → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) with hKdef
  have hK1 : ∀ i, ContDiff ℝ 1 (K i) := fun i => (hsm i).of_le (by simp)
  have hKp : ∀ i, Function.Periodic (K i) (2 * Real.pi) := fun i t => by
    simp only [hKdef, Circle.periodic_exp t]
  have hKF : ∀ i t, K i t ∈ F := fun i t => (a i (Circle.exp t)).2
  let lk : ∀ (i : Fin r) (u : ↥Fᶜ), FundamentalGroup ↥Fᶜ u →* Multiplicative ℤ := fun i u =>
    (linkingHom (hK1 i) (hKp i) (complToCompl (hKF i) u)).comp
      (FundamentalGroup.map (complToCompl (hKF i)) u)
  have hlk : ∀ (i : Fin r) {u u' : ↥Fᶜ} (p : Path u u') (g : FundamentalGroup ↥Fᶜ u),
      lk i u' (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = lk i u g := by
    intro i u u' p g
    show linkingHom (hK1 i) (hKp i) _ (FundamentalGroup.map (complToCompl (hKF i)) u'
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p g)) = _
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, linkingHom_mulEquivOfPath]
    rfl
  -- the value of the linking homomorphisms on a differentiable closed curve off the surface
  have key : ∀ (i : Fin r) (u : ↥Fᶜ) (w : FundamentalGroup ↥Fᶜ u) (c : C(Circle, ↥Fᶜ)),
      FundamentalGroup.RepresentsLoop w c →
      ContDiff ℝ 1 (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
      ((Multiplicative.toAdd (lk i u w) : ℤ) : ℝ) * (4 * Real.pi) = linkingIntegral (K i)
        (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) := by
    intro i u w c hw hc
    have hw' := hw.map (complToCompl (hKF i))
    have h1 := toAdd_linkingHom_mul_of_representsLoop (hK1 i) (hKp i) hw' hc
    exact h1
  have hround : ∀ (m : ℤ) (L : ℝ), (m : ℝ) * (4 * Real.pi) = L →
      round (L / (4 * Real.pi)) = m := by
    intro m L h
    have h4 : (4 * Real.pi) ≠ 0 := by positivity
    rw [← h, mul_div_assoc, div_self h4, mul_one, round_intCast]
  have hsmp : ∀ j, ContDiff ℝ 1 (fun t : ℝ => K j t + ε₀ • ν (K j t)) := fun j =>
    ((hsm j).add ((hν.comp (hsm j)).const_smul ε₀)).of_le (by simp)
  have hsmm : ∀ j, ContDiff ℝ 1 (fun t : ℝ => K j t - ε₀ • ν (K j t)) := fun j =>
    ((hsm j).sub ((hν.comp (hsm j)).const_smul ε₀)).of_le (by simp)
  -- the linking numbers with the two push-offs by `ε₀` of the basis curves
  have hvalp : ∀ (i j : Fin r) (u : ↥Fᶜ) (w : FundamentalGroup ↥Fᶜ u),
      FundamentalGroup.RepresentsLoop w (pp.comp (a j)) →
        Multiplicative.toAdd (lk i u w) = S i j := by
    intro i j u w hw
    have hval := key i u w (pp.comp (a j)) hw (hsmp j)
    rw [hsub ⟨hε₀pos, hε₀δ⟩ i j]
    exact (hround _ _ hval).symm
  have hvalm : ∀ (i j : Fin r) (u : ↥Fᶜ) (w : FundamentalGroup ↥Fᶜ u),
      FundamentalGroup.RepresentsLoop w (pm.comp (a j)) →
        Multiplicative.toAdd (lk i u w) = S j i := by
    intro i j u w hw
    have hval := key i u w (pm.comp (a j)) hw (hsmm j)
    have hswap : linkingIntegral (K i) (fun t : ℝ => K j t - ε₀ • ν (K j t)) =
        linkingIntegral (K j) (fun t : ℝ => K i t + ε₀ • ν (K i t)) := by
      rw [linkingIntegral_add_smul_eq_sub_smul hν (hcol ε₀ hε₀pos hε₀ε₁) (hsm j) (hsm i) (hKp j)
        (hKp i) (hKF j) (hKF i)]
      exact linkingIntegral_symm (hK1 i) (hsmm j)
        fun s t h => hoffm ε₀ hε₀pos le_rfl _ (hKF j t) (h ▸ hKF i s)
    rw [hsub ⟨hε₀pos, hε₀δ⟩ j i]
    exact (hround _ _ (hval.trans hswap)).symm
  -- the ends of the collar are homotopic to the push-offs by `ε₀`, off the surface
  have hbd : ∀ (t : unitInterval) (s : ℝ), 0 < s → s ≤ ε₀ →
      0 < (1 - (t : ℝ)) * s + (t : ℝ) * ε₀ ∧ (1 - (t : ℝ)) * s + (t : ℝ) * ε₀ ≤ ε₀ := by
    intro t s hs hs'
    have h0 := t.2.1
    have h1 := t.2.2
    refine ⟨?_, ?_⟩
    · rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
      · nlinarith [mul_nonneg h0 hε₀pos.le]
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) hs.le]
    · nlinarith [mul_le_mul_of_nonneg_left hs' (sub_nonneg.2 h1)]
  have hHp : ∀ x : unitInterval × ↥F,
      (1 - (x.1 : ℝ)) • (ip x.2 : EuclideanSpace ℝ (Fin 3)) +
        (x.1 : ℝ) • ((x.2 : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν x.2) ∉ F := by
    rintro ⟨t, p⟩ hmem
    obtain ⟨s, hs, hs', he⟩ := hΦp p
    have e : (1 - (t : ℝ)) • (ip p : EuclideanSpace ℝ (Fin 3)) +
        (t : ℝ) • ((p : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν p) =
        (p : EuclideanSpace ℝ (Fin 3)) + ((1 - (t : ℝ)) * s + (t : ℝ) * ε₀) • ν p := by
      show (1 - (t : ℝ)) • Φ (p, 1) + _ = _
      rw [he]
      module
    rw [e] at hmem
    exact hoffp _ (hbd t s hs hs').1 (hbd t s hs hs').2 p p.2 hmem
  have hHm : ∀ x : unitInterval × ↥F,
      (1 - (x.1 : ℝ)) • (im x.2 : EuclideanSpace ℝ (Fin 3)) +
        (x.1 : ℝ) • ((x.2 : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν x.2) ∉ F := by
    rintro ⟨t, p⟩ hmem
    obtain ⟨s, hs, hs', he⟩ := hΦm p
    have e : (1 - (t : ℝ)) • (im p : EuclideanSpace ℝ (Fin 3)) +
        (t : ℝ) • ((p : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν p) =
        (p : EuclideanSpace ℝ (Fin 3)) - ((1 - (t : ℝ)) * s + (t : ℝ) * ε₀) • ν p := by
      show (1 - (t : ℝ)) • Φ (p, -1) + _ = _
      rw [he]
      module
    rw [e] at hmem
    exact hoffm _ (hbd t s hs hs').1 (hbd t s hs hs').2 p p.2 hmem
  have hhp : ip.Homotopic pp := by
    refine ⟨⟨toCompl ⟨fun x : unitInterval × ↥F =>
      (1 - (x.1 : ℝ)) • (ip x.2 : EuclideanSpace ℝ (Fin 3)) +
        (x.1 : ℝ) • ((x.2 : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν x.2), by fun_prop⟩ hHp,
      fun p => ?_, fun p => ?_⟩⟩
    · refine Subtype.ext ?_
      simp
    · refine Subtype.ext ?_
      simp [pp]
  have hhm : im.Homotopic pm := by
    refine ⟨⟨toCompl ⟨fun x : unitInterval × ↥F =>
      (1 - (x.1 : ℝ)) • (im x.2 : EuclideanSpace ℝ (Fin 3)) +
        (x.1 : ℝ) • ((x.2 : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν x.2), by fun_prop⟩ hHm,
      fun p => ?_, fun p => ?_⟩⟩
    · refine Subtype.ext ?_
      simp
    · refine Subtype.ext ?_
      simp [pm]
  -- the vectors of linking numbers modulo the columns of `S + Sᵀ`
  let N : Subgroup (Fin r → Multiplicative ℤ) :=
    { carrier := {w | ∃ z : Fin r → ℤ, ∀ i,
        Multiplicative.toAdd (w i) = ((S + S.transpose).mulVec z) i}
      one_mem' := ⟨0, fun i => by simp⟩
      mul_mem' := by
        rintro w w' ⟨z, hz⟩ ⟨z', hz'⟩
        exact ⟨z + z', fun i => by
          rw [Matrix.mulVec_add, Pi.add_apply, ← hz i, ← hz' i]
          rfl⟩
      inv_mem' := by
        rintro w ⟨z, hz⟩
        exact ⟨-z, fun i => by
          rw [Matrix.mulVec_neg, Pi.neg_apply, ← hz i]
          rfl⟩ }
  let f : ∀ u : ↥Fᶜ, FundamentalGroup ↥Fᶜ u →* (Fin r → Multiplicative ℤ) ⧸ N := fun u =>
    (QuotientGroup.mk' N).comp (MonoidHom.pi fun i => lk i u)
  have hf : ∀ {u u' : ↥Fᶜ} (p : Path u u') (g : FundamentalGroup ↥Fᶜ u),
      f u' (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = f u g := by
    intro u u' p g
    show QuotientGroup.mk' N (fun i => lk i u' _) = QuotientGroup.mk' N (fun i => lk i u g)
    congr 1
    funext i
    exact hlk i p g
  -- the two push-offs of a loop of the surface
  have hbasis : ∀ j, f (im x₀) (FundamentalGroup.map im x₀ (γ j)) *
      f (ip x₀) (FundamentalGroup.map ip x₀ (γ j)) = 1 := by
    intro j
    have h1 : ∀ i, Multiplicative.toAdd (lk i (ip x₀) (FundamentalGroup.map ip x₀ (γ j))) =
        S i j := fun i =>
      hvalp i j _ _ (((hγrep j).map ip).of_homotopic
        (hhp.comp (ContinuousMap.Homotopic.refl (a j))))
    have h2 : ∀ i, Multiplicative.toAdd (lk i (im x₀) (FundamentalGroup.map im x₀ (γ j))) =
        S j i := fun i =>
      hvalm i j _ _ (((hγrep j).map im).of_homotopic
        (hhm.comp (ContinuousMap.Homotopic.refl (a j))))
    show QuotientGroup.mk' N _ * QuotientGroup.mk' N _ = 1
    rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨Pi.single j 1, fun i => ?_⟩
    rw [Matrix.mulVec_single_one]
    show Multiplicative.toAdd (lk i (im x₀) _ * lk i (ip x₀) _) = _
    rw [toAdd_mul, h1, h2]
    simp [add_comm]
  have hall : ∀ g : FundamentalGroup F x₀, f (im x₀) (FundamentalGroup.map im x₀ g) *
      f (ip x₀) (FundamentalGroup.map ip x₀ g) = 1 := by
    let φ : FundamentalGroup F x₀ →* (Fin r → Multiplicative ℤ) ⧸ N :=
      ((f (im x₀)).comp (FundamentalGroup.map im x₀)) *
        ((f (ip x₀)).comp (FundamentalGroup.map ip x₀))
    have hlin : AddMonoidHom.toIntLinearMap (MonoidHom.toAdditive (Abelianization.lift φ)) = 0 := by
      refine b.ext fun j => ?_
      rw [hγb j]
      exact congrArg Additive.ofMul (hbasis j)
    intro g
    have h := congrArg (fun L => L (Additive.ofMul (Abelianization.of g))) hlin
    exact congrArg Additive.toMul h
  have hone := VanKampen.family_eq_one_of_collar hΦ hFcl.isOpen_compl hcut f hf ip im
    (fun _ => rfl) (fun _ => rfl) x₀ hall
  -- the push-offs of the basis curves
  have hcolumn : ∀ j, ∃ z : Fin r → ℤ, ∀ i, S i j = ((S + S.transpose).mulVec z) i := by
    intro j
    have h := hone (pp x₀) (FundamentalGroup.map pp x₀ (γ j))
    have h' : (fun i => lk i (pp x₀) (FundamentalGroup.map pp x₀ (γ j))) ∈ N :=
      (QuotientGroup.eq_one_iff _).1 h
    obtain ⟨z, hz⟩ := h'
    exact ⟨z, fun i => by rw [← hz i, hvalp i j _ _ ((hγrep j).map pp)]⟩
  choose z hz using hcolumn
  refine ⟨Matrix.of fun k j => z j k, ?_⟩
  ext i j
  rw [hz j i]
  rfl

/-- **The symmetrised Seifert form of a closed surface is unimodular.**  Let `F` be a compact,
path connected smooth surface without boundary in `ℝ³` and `ν` a smooth field of unit vectors
normal to `F`.  Let `S` be the matrix of the linking numbers of smooth closed curves `a i` of
`F`, whose classes form a basis of the abelianised fundamental group of `F`, with their push-offs
along `ν`.  If `S - Sᵀ` has determinant `1`, then `S + Sᵀ` has determinant `1` or `-1`. -/
theorem natAbs_det_add_transpose_of_closed (hF : IsCompact F) [PathConnectedSpace F]
    (hint : ∀ p ∈ F, IsSurfaceAt F p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))))
    (hdet : (S - S.transpose).det = 1) : (S + S.transpose).det.natAbs = 1 := by
  obtain ⟨X, hX⟩ := exists_add_transpose_mul_eq_of_closed hF hint hν hunit ho a hsm b hb S hS
  have h1 : (S + S.transpose) * (2 • X - 1) = S - S.transpose := by
    have h2 : S.transpose = (S + S.transpose) * (1 - X) := by
      rw [mul_sub, mul_one, hX]
      abel
    calc (S + S.transpose) * (2 • X - 1) = (S + S.transpose) * X - (S + S.transpose) * (1 - X) := by
          rw [← mul_sub]
          congr 1
          abel
      _ = S - S.transpose := by rw [hX, ← h2]
  have h3 : (S + S.transpose).det * (2 • X - 1).det = 1 := by
    rw [← Matrix.det_mul, h1, hdet]
  exact Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one _ h3)

end Knot
