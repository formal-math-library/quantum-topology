/-
Paths between crossed points are read in the level of a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.BirthCuts
import Canon.Lemmas.Manifold.PathAvoidThin
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths read in the level

On a four-manifold with standard ends the points which do not cross the cut of a node tend to a
zero of index at most one forwards or of index at least two backwards, so they lie in countably
many smooth images of open subsets of a plane.  Hence a path between two crossed points is
homotopic, with fixed ends, to a path of crossed points, and along the flow to the orbit from the
first point to the level, a path in the level and the orbit back to the second point.

## Main definitions

* `HandleCalculus.Ends.orbitPath`: the orbit from a point to its crossing.

## Main results

* `HandleCalculus.Ends.exists_thin_cover`: the points tending to a zero in a direction of time;
* `HandleCalculus.Ends.IsGradient.exists_thin_compl_crossed`: the points which do not cross;
* `HandleCalculus.Ends.IsGradient.exists_homotopic_mem_crossed`: paths of crossed points;
* `HandleCalculus.Ends.IsGradient.exists_homotopic_orbitPath_level`: paths read in the level.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics HandleCalculus.Cerf
open scoped Manifold ContDiff Topology unitInterval

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {E : Ends 4 M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}

/-- The points tending to a linear zero in a direction of time lie in countably many smooth images
of open subsets of a space `P` whose linear image holds all vectors without a coordinate which
grows in that direction. -/
theorem exists_thin_cover
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) {p : M} {i : ℕ} (hp : IsLinearZero X p i) {d : ℝ} (hd : d = 1 ∨ d = -1)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (emb : P →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hemb : ∀ v : EuclideanSpace ℝ (Fin 4), (∀ l, morseSign i l = d → v l = 0) → v ∈ range emb) :
    ∃ (g : ℕ → P → M) (W : Set P), IsOpen W ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, P) (𝓡 4) ∞ (g k) W) ∧
      ∀ x, Tendsto (fun t => φ (d * t) x) atTop (𝓝 p) → ∃ k, x ∈ g k '' W := by
  obtain ⟨χ, hχ⟩ := hp.exists_chart
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset
    (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
  have hsub' : coordBox (2 * (r / 2)) ⊆ χ.target := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hsub
  set R := linearRestPoint hχ hφ hX hd (half_pos hr) hsub'
  refine ⟨fun k v => φ (-(d * k)) (χ.symm (emb v)), emb ⁻¹' χ.target,
    χ.open_target.preimage emb.continuous, fun k => ?_, fun x hx => ?_⟩
  · exact (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ.mem_atlas).comp emb.contMDiff.contMDiffOn
        Subset.rfl)
  obtain ⟨T, q, -, e⟩ := R.exists_eq_of_tendsto hx
  set w : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun l => MorseDynamics.squash (r / 2) (glue ((0 : Expanded 4 i d), q) l) with hw
  have hwt : w ∈ χ.target := hsub' fun l => (MorseDynamics.abs_squash_lt (half_pos hr) _).le
  obtain ⟨v, hv⟩ := hemb w fun l hl => by simp [hw, glue_of_eq _ hl, MorseDynamics.squash]
  refine ⟨T, v, by rwa [mem_preimage, hv], ?_⟩
  change φ (-(d * T)) (χ.symm (emb v)) = x
  rw [hv, show χ.symm w = φ (d * T) x from e.symm, hφ.neg_apply]

namespace IsGradient

/-- The points tending forwards to a zero of index at most `j`, or backwards to one of index at
least `j'`, lie in countably many smooth images of open subsets of a space `P` whose images under
two linear maps hold the coordinate planes of these zeros. -/
theorem exists_thin_cover_of_index (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hφ : IsFlowOf φ X) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {j j' : ℕ}
    (fwd bwd : P →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hfwd : ∀ i ≤ j, ∀ v : EuclideanSpace ℝ (Fin 4),
      (∀ l, morseSign i l = 1 → v l = 0) → v ∈ range fwd)
    (hbwd : ∀ i, j' ≤ i → ∀ v : EuclideanSpace ℝ (Fin 4),
      (∀ l, morseSign i l = -1 → v l = 0) → v ∈ range bwd) :
    ∃ (m : ℕ) (g : Fin m × ℕ → P → M) (W : Fin m × ℕ → Set P),
      (∀ z, IsOpen (W z)) ∧ (∀ z, ContMDiffOn 𝓘(ℝ, P) (𝓡 4) ∞ (g z) (W z)) ∧
      ∀ x p i, IsLinearZero X p i →
        (i ≤ j ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) ∨
          j' ≤ i ∧ Tendsto (fun t => φ t x) atBot (𝓝 p)) → x ∈ ⋃ z, g z '' W z := by
  let κ := {q : M × Bool // ∃ i, IsLinearZero X q.1 i ∧ if q.2 then i ≤ j else j' ≤ i}
  have : Finite κ := (((hX.finite_setOf_eq_zero hf).prod (@finite_univ Bool _)).subset
    fun q hq => ⟨IsLinearZero.field_eq_zero hq.choose_spec.1, trivial⟩).to_subtype
  have hc : ∀ q : κ, ∃ (g : ℕ → P → M) (W : Set P), IsOpen W ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, P) (𝓡 4) ∞ (g k) W) ∧
      ∀ x, Tendsto (fun t => φ ((if q.1.2 then 1 else -1) * t) x) atTop (𝓝 q.1.1) →
        ∃ k, x ∈ g k '' W := by
    rintro ⟨⟨p, d⟩, i, hp, hi⟩
    cases d
    · exact exists_thin_cover hX.pseudo.contMDiff_field hφ hp (.inr rfl) bwd
        (hbwd i (by simpa using hi))
    · exact exists_thin_cover hX.pseudo.contMDiff_field hφ hp (.inl rfl) fwd
        (hfwd i (by simpa using hi))
  choose g W hW hg hcov using hc
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨m, fun z => g (e.symm z.1) z.2, fun z => W (e.symm z.1), fun z => hW _,
    fun z => hg _ _, fun x p i hp h => ?_⟩
  have hout : ∀ q : κ,
      Tendsto (fun t => φ ((if q.1.2 then 1 else -1) * t) x) atTop (𝓝 q.1.1) →
      x ∈ ⋃ z : Fin m × ℕ, g (e.symm z.1) z.2 '' W (e.symm z.1) := fun q hq => by
    obtain ⟨k, hk⟩ := hcov q x hq
    exact mem_iUnion.2 ⟨(e q, k), by rwa [e.symm_apply_apply]⟩
  rcases h with ⟨hi, ht⟩ | ⟨hi, ht⟩
  · exact hout ⟨(p, true), i, hp, by simpa using hi⟩ (by simpa using ht)
  · exact hout ⟨(p, false), i, hp, by simpa using hi⟩
      (by simpa [comp_def] using ht.comp tendsto_neg_atTop_atBot)

/-- The points which do not cross the cut of a node lie in countably many smooth images of open
subsets of a plane. -/
theorem exists_thin_compl_crossed (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) :
    ∃ (m : ℕ) (g : Fin m × ℕ → ℝ × ℝ → M) (W : Fin m × ℕ → Set (ℝ × ℝ)),
      (∀ z, IsOpen (W z)) ∧ (∀ z, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 4) ∞ (g z) (W z)) ∧
      (IsFlowCut.crossed φ N.cut)ᶜ ⊆ ⋃ z, g z '' W z := by
  set plane : Fin 4 → Fin 4 → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun a b =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single a 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single b 1) with hplane
  obtain ⟨m, g, W, hW, hg, hcov⟩ := hX.exists_thin_cover_of_index hf hN.isFlow (j := 1) (j' := 2)
    (plane 0 1) (plane 2 3)
    (fun i hi v hv => ⟨(v 0, v 1), by
      ext l
      fin_cases l <;> simp [hplane, hv 2 (if_neg (not_lt.2 (hi.trans (by decide)))),
        hv 3 (if_neg (not_lt.2 (hi.trans (by decide))))]⟩)
    (fun i hi v hv => ⟨(v 2, v 3), by
      ext l
      fin_cases l <;> simp [hplane, hv 0 (if_pos (lt_of_lt_of_le (by decide) hi)),
        hv 1 (if_pos (lt_of_lt_of_le (by decide) hi))]⟩)
  refine ⟨m, g, W, hW, hg, fun z hz => by_contra fun hno =>
    hz ((hX.mem_crossed_iff hf hN.isFlow hN.isFlowCut hs z).2
      ⟨fun a ha hta => ?_, fun b hb htb => ?_⟩)⟩
  · obtain ⟨i, hi⟩ := hN.isLinearZero a ha
    refine (hN.neg_iff a i hi).2 (by_contra fun h => hno (hcov z a i hi (.inr ⟨?_, hta⟩)))
    omega
  · obtain ⟨i, hi⟩ := hN.isLinearZero b hb
    exact (hN.isFlowCut.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun h =>
      hno (hcov z b i hi (.inl ⟨(hN.neg_iff b i hi).1 h, htb⟩))

/-- A path between two crossed points is homotopic with fixed ends to a path of crossed points. -/
theorem exists_homotopic_mem_crossed (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) {x y : M} (γ : Path x y)
    (hx : x ∈ IsFlowCut.crossed φ N.cut) (hy : y ∈ IsFlowCut.crossed φ N.cut) :
    ∃ γ' : Path x y, (∀ t, γ' t ∈ IsFlowCut.crossed φ N.cut) ∧ γ.Homotopic γ' := by
  obtain ⟨m, g, W, hW, hg, hsub⟩ := hX.exists_thin_compl_crossed hf hN hs
  exact Manifold.exists_homotopic_path_avoid (P := ℝ × ℝ) (by simp) hW hg hsub γ hx hy

end IsGradient

/-- The orbit from a point to its crossing with a cut. -/
def orbitPath (hφ : IsFlowOf φ X) (h : M → ℝ) (x : M) : Path x (crossPoint φ h x) where
  toFun s := φ (-((s : ℝ) * IsFlowCut.crossTime φ h x)) x
  continuous_toFun :=
    hφ.continuous.comp ((continuous_subtype_val.mul continuous_const).neg.prodMk continuous_const)
  source' := by simp [hφ.map_zero]
  target' := by simp [crossPoint]

omit [T2Space M] in
/-- A path of crossed points is homotopic with fixed ends to the orbit to the level, its
crossings and the orbit back. -/
theorem exists_homotopic_orbitPath {h : M → ℝ} (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x y : M}
    (γ : Path x y) (hγ : ∀ t, γ t ∈ IsFlowCut.crossed φ h) :
    ∃ δ : Path (crossPoint φ h x) (crossPoint φ h y), (∀ t, h (δ t) = 0) ∧
      γ.Homotopic (((orbitPath hφ h x).trans δ).trans (orbitPath hφ h y).symm) := by
  have hT : Continuous fun t => IsFlowCut.crossTime φ h (γ t) := continuous_iff_continuousAt.2
    fun t => (hh.contMDiffAt_crossTime hφ (hγ t)).2.continuousAt.comp γ.continuous.continuousAt
  let K : C(I × I, M) := ⟨fun q => φ (-((q.1 : ℝ) * IsFlowCut.crossTime φ h (γ q.2))) (γ q.2),
    hφ.continuous.comp (((continuous_subtype_val.comp continuous_fst).mul
      (hT.comp continuous_snd)).neg.prodMk (γ.continuous.comp continuous_snd))⟩
  let δ : Path (crossPoint φ h x) (crossPoint φ h y) :=
    { toFun := fun t => crossPoint φ h (γ t)
      continuous_toFun := by
        exact hφ.continuous.comp (hT.neg.prodMk γ.continuous)
      source' := by simp
      target' := by simp }
  refine ⟨δ, fun t => apply_crossPoint (hγ t), ?_⟩
  -- the square of the flow carries one side to the three others
  let A : Path ((0 : I), (0 : I)) ((0 : I), (1 : I)) :=
    ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let B : Path ((0 : I), (0 : I)) ((1 : I), (0 : I)) :=
    ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let C : Path ((1 : I), (0 : I)) ((1 : I), (1 : I)) :=
    ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let D : Path ((1 : I), (1 : I)) ((0 : I), (1 : I)) :=
    ⟨⟨fun t => (σ t, 1), by fun_prop⟩, by simp, by simp⟩
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have := SimplyConnectedSpace.paths_homotopic A ((B.trans C).trans D)
  have e0 : K ((0 : I), (0 : I)) = x := by simp [K, hφ.map_zero]
  have e1 : K ((0 : I), (1 : I)) = y := by simp [K, hφ.map_zero]
  have hm := (this.map K).pathCast e0.symm e1.symm
  have eA : (A.map K.continuous).cast e0.symm e1.symm = γ := by
    ext t
    simp [A, K, hφ.map_zero]
  have eB : (((B.trans C).trans D).map K.continuous).cast e0.symm e1.symm =
      ((orbitPath hφ h x).trans δ).trans (orbitPath hφ h y).symm := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> simp [B, C, D, K, δ, orbitPath, crossPoint] <;> rfl
  rwa [eA, eB] at hm

namespace IsGradient

/-- **Paths read in the level**: a path between two crossed points is homotopic with fixed ends to
the orbit of the first to the level, a path in the level and the orbit back to the second. -/
theorem exists_homotopic_orbitPath_level (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) {x y : M} (γ : Path x y)
    (hx : x ∈ IsFlowCut.crossed φ N.cut) (hy : y ∈ IsFlowCut.crossed φ N.cut) :
    ∃ δ : Path (crossPoint φ N.cut x) (crossPoint φ N.cut y), (∀ t, δ t ∈ N.level) ∧
      γ.Homotopic (((orbitPath hN.isFlow N.cut x).trans δ).trans
        (orbitPath hN.isFlow N.cut y).symm) := by
  obtain ⟨γ', hγ', hh⟩ := hX.exists_homotopic_mem_crossed hf hN hs γ hx hy
  obtain ⟨δ, hδ, hh'⟩ := exists_homotopic_orbitPath hN.isFlowCut hN.isFlow γ' hγ'
  exact ⟨δ, hδ, hh.trans hh'⟩

end IsGradient

end Ends

end HandleCalculus

end
