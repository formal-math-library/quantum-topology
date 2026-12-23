import Canon.Lemmas.Geometry.Manifold.JetBundle.Coord
import Canon.Lemmas.Geometry.Manifold.JetBundle.Symmetric
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The charts of the jet space

For smooth manifolds `M`, `N` without boundary, a chart `φ` of `M` and a chart `ψ` of `N`, taken
in the maximal atlases, give a chart `Manifold.JetSpace.chart` of the jet space `J^k(M, N)`: a
jet with source in the domain of `φ` and target in the domain of `ψ` has for coordinates the
source read in `φ` and the derivatives of order `0, …, k`, read in the two charts, of a map that
represents it. These are symmetric multilinear maps, and every family of symmetric multilinear
maps occurs (`Manifold.JetSpace.exists_jetCoord_eq_incl`): the chart is a homeomorphism from the
jets over the two domains onto an open set of the model `Manifold.JetSpace.Model E E' k`.

## Main definitions

* `Manifold.JetSpace.coord`: the coordinates of a jet, a point of the model.
* `Manifold.JetSpace.chart`: the chart of the jet space given by two charts.
-/

open Set Filter IsManifold
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold.JetSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-! ### Coordinates of jets are symmetric, and all symmetric coordinates occur -/

/-- On a manifold without boundary the coordinates of a jet, in charts of the maximal atlases,
are symmetric multilinear maps. -/
theorem jetCoord_snd_mem_symMultilinear [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless]
    (k : ℕ) (f : C^∞⟮I, M; I', N⟯) {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) {x : M} (hx : x ∈ φ.source) (hy : f x ∈ ψ.source) (m : ℕ) :
    (jetCoord I I' φ ψ k f x).2 m ∈ symMultilinear E E' m := by
  by_cases hm : m ≤ k
  · simp only [jetCoord, if_pos hm]
    have hF : ContDiffWithinAt ℝ ∞ (ψ.extend I' ∘ f ∘ (φ.extend I).symm) (range I)
        (φ.extend I x) :=
      ((contMDiffAt_iff_of_mem_maximalAtlas hφ hψ hx hy).1 f.contMDiff.contMDiffAt).2
    rw [I.range_eq_univ] at hF ⊢
    rw [iteratedFDerivWithin_univ]
    exact iteratedFDeriv_mem_symMultilinear
      ((contDiffWithinAt_univ.1 hF).of_le (by exact_mod_cast le_top))
  · simp only [jetCoord, if_neg hm]
    exact Submodule.zero_mem _

/-- On a manifold without boundary the coordinates of a jet, in charts of the maximal atlases,
are those of a point of the model. -/
theorem incl_ofCoord_jetCoord [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless]
    (k : ℕ) (f : C^∞⟮I, M; I', N⟯) {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) {x : M} (hx : x ∈ φ.source) (hy : f x ∈ ψ.source) :
    Model.incl k (Model.ofCoord k (jetCoord I I' φ ψ k f x)) = jetCoord I I' φ ψ k f x :=
  Model.incl_ofCoord (fun m _ => jetCoord_snd_mem_symMultilinear I I' k f hφ hψ hx hy m)
    fun m hm => by simp only [jetCoord, if_neg (not_le.2 hm)]

/-- Every point of the model whose point lies in the image of a chart `φ` of `M` and whose value
lies in the image of a chart `ψ` of `N` is the family of coordinates of the jet of a smooth map
`M → N`: the map is a polynomial in the charts near the point, cut off by a bump function. -/
theorem exists_jetCoord_eq_incl [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] (k : ℕ)
    {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N H'}
    (hφ : φ ∈ maximalAtlas I ∞ M) (hψ : ψ ∈ maximalAtlas I' ∞ N) {q : Model E E' k}
    (hq : q.1 ∈ (φ.extend I).target) (hq' : Model.value k q ∈ (ψ.extend I').target) :
    ∃ f : C^∞⟮I, M; I', N⟯, f ((φ.extend I).symm q.1) ∈ ψ.source ∧
      jetCoord I I' φ ψ k f ((φ.extend I).symm q.1) = Model.incl k q := by
  set x : M := (φ.extend I).symm q.1 with hxdef
  set y₀ : E' := Model.value k q with hy₀
  have hx : x ∈ φ.source := by
    have := (φ.extend I).map_target hq
    rwa [φ.extend_source] at this
  have hxa : φ.extend I x = q.1 := (φ.extend I).right_inv hq
  set P : E → E' := Model.poly k q with hP
  have hPa : P q.1 = y₀ := Model.poly_self k q
  -- a ball around the value, inside the image of the chart of `N`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ψ.isOpen_extend_target (I := I')) y₀ hq'
  -- a neighbourhood of the point on which the polynomial stays in the ball
  have hU : {y | y ∈ φ.source ∧ P (φ.extend I y) ∈ Metric.ball y₀ ε} ∈ 𝓝 x := by
    have hc : ContinuousAt (fun y => P (φ.extend I y)) x :=
      ContinuousAt.comp (g := P) (Model.contDiff_poly k q).continuous.continuousAt
        (φ.continuousAt_extend hx)
    have hb : Metric.ball y₀ ε ∈ 𝓝 (P (φ.extend I x)) := by
      rw [hxa, hPa]; exact Metric.ball_mem_nhds y₀ hε
    exact inter_mem (φ.open_source.mem_nhds hx) (hc.preimage_mem_nhds hb)
  obtain ⟨χ, hχ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hU).mem_iff.1 hU
  -- the map to the model space of `N`
  set g : M → E' := fun y => y₀ + χ y • (P (φ.extend I y) - y₀) with hg
  have hsm : ContMDiff I 𝓘(ℝ, E') ∞ fun y => χ y • (P (φ.extend I y) - y₀) := by
    refine contMDiff_of_tsupport fun y hy => ?_
    have hyU := hχ (tsupport_smul_subset_left χ _ hy)
    have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (φ.extend I) y :=
      (φ.contMDiffOn_extend hφ).contMDiffAt (φ.open_source.mem_nhds hyU.1)
    have h2 : ContMDiffAt I 𝓘(ℝ, E') ∞ (fun y => P (φ.extend I y) - y₀) y :=
      ((Model.contDiff_poly k q).sub contDiff_const).contMDiff.contMDiffAt.comp y h1
    exact χ.contMDiff.contMDiffAt.smul h2
  have hgsm : ContMDiff I 𝓘(ℝ, E') ∞ g := contMDiff_const.add hsm
  have hgball : ∀ y, g y ∈ Metric.ball y₀ ε := by
    intro y
    rw [Metric.mem_ball, dist_eq_norm, hg, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg χ.nonneg]
    by_cases hy : χ y = 0
    · rw [hy, zero_mul]; exact hε
    · have hyU := hχ (subset_tsupport _ (Function.mem_support.2 hy))
      have h1 : ‖P (φ.extend I y) - y₀‖ < ε := by
        rw [← dist_eq_norm]; exact hyU.2
      calc χ y * ‖P (φ.extend I y) - y₀‖ ≤ 1 * ‖P (φ.extend I y) - y₀‖ :=
            mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
        _ < ε := by rw [one_mul]; exact h1
  have hgt : ∀ y, g y ∈ (ψ.extend I').target := fun y => hball (hgball y)
  have hfsm : ContMDiff I I' ∞ fun y => (ψ.extend I').symm (g y) := by
    have h := contMDiffOn_extend_symm (I := I') hψ
    rw [← ψ.extend_target' (I := I')] at h
    exact h.comp_contMDiff hgsm hgt
  have hfx : (ψ.extend I').symm (g x) ∈ ψ.source := by
    have := (ψ.extend I').map_target (hgt x)
    rwa [ψ.extend_source] at this
  refine ⟨⟨_, hfsm⟩, hfx, ?_⟩
  -- in the charts the map is the polynomial near the point
  have hev : (ψ.extend I' ∘ (fun y => (ψ.extend I').symm (g y)) ∘ (φ.extend I).symm)
      =ᶠ[𝓝 q.1] P := by
    have h1 : ∀ᶠ b in 𝓝 q.1, χ ((φ.extend I).symm b) = 1 :=
      (φ.continuousAt_extend_symm' hq).eventually χ.eventuallyEq_one
    filter_upwards [h1, (φ.isOpen_extend_target (I := I)).mem_nhds hq] with b hb hbt
    simp only [Function.comp_apply]
    rw [(ψ.extend I').right_inv (hgt _), hg]
    simp only [hb, one_smul, (φ.extend I).right_inv hbt, add_sub_cancel]
  refine Prod.ext hxa (funext fun m => ?_)
  by_cases hm : m ≤ k
  · have hm' : m < k + 1 := by omega
    have h1 := Model.incl_snd k q ⟨m, hm'⟩
    simp only [ContMDiffMap.coeFn_mk] at h1 ⊢
    rw [h1]
    simp only [jetCoord, if_pos hm]
    rw [hxa, I.range_eq_univ, iteratedFDerivWithin_univ,
      (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev m).self_of_nhds]
    exact Model.iteratedFDeriv_poly k q ⟨m, hm'⟩
  · rw [Model.incl_snd_of_lt k q (not_le.1 hm)]
    simp only [jetCoord, if_neg hm]

/-! ### The chart -/

/-- The coordinates of a jet in a chart `φ` of `M` and a chart `ψ` of `N`, as a point of the
model: the coordinates of a smooth map that represents the jet. For a jet with source in the
domain of `φ` and target in the domain of `ψ` they do not depend on the map (`coord_jet`). -/
def coord (φ : OpenPartialHomeomorph M H) (ψ : OpenPartialHomeomorph N H') (k : ℕ)
    (σ : JetSpace I I' M N k) : Model E E' k :=
  Model.ofCoord k (jetCoord I I' φ ψ k (Quotient.out σ).2 (Quotient.out σ).1)

/-- The coordinates of the jet of `f` at `x` are those of `f` at `x`. -/
theorem coord_jet [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ) (f : C^∞⟮I, M; I', N⟯)
    {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N H'}
    (hφ : φ ∈ maximalAtlas I ∞ M) (hψ : ψ ∈ maximalAtlas I' ∞ N) {x : M} (hx : x ∈ φ.source)
    (hy : f x ∈ ψ.source) :
    coord I I' φ ψ k (jet I I' k f x) = Model.ofCoord k (jetCoord I I' φ ψ k f x) := by
  have h : jet I I' k (Quotient.out (jet I I' k f x)).2 (Quotient.out (jet I I' k f x)).1 =
      jet I I' k f x := Quotient.out_eq _
  unfold coord
  generalize Quotient.out (jet I I' k f x) = p at h ⊢
  obtain ⟨y, g⟩ := p
  obtain ⟨rfl, -⟩ := (jet_eq_jet_iff I I' k g f y x).1 h
  exact congrArg _ (jetCoord_eq_of_jet_eq I I' hφ hψ hx hy h.symm).symm

/-- The coordinates of a jet over the domains of the two charts are those of a point of the
model. -/
theorem incl_coord_jet [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] (k : ℕ)
    (f : C^∞⟮I, M; I', N⟯) {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N H'}
    (hφ : φ ∈ maximalAtlas I ∞ M) (hψ : ψ ∈ maximalAtlas I' ∞ N) {x : M} (hx : x ∈ φ.source)
    (hy : f x ∈ ψ.source) :
    Model.incl k (coord I I' φ ψ k (jet I I' k f x)) = jetCoord I I' φ ψ k f x := by
  rw [coord_jet I I' k f hφ hψ hx hy, incl_ofCoord_jetCoord I I' k f hφ hψ hx hy]

/-- The point of the coordinates of a jet is its source, read in the chart of `M`. -/
theorem coord_jet_fst [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ) (f : C^∞⟮I, M; I', N⟯)
    {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N H'}
    (hφ : φ ∈ maximalAtlas I ∞ M) (hψ : ψ ∈ maximalAtlas I' ∞ N) {x : M} (hx : x ∈ φ.source)
    (hy : f x ∈ ψ.source) : (coord I I' φ ψ k (jet I I' k f x)).1 = φ.extend I x := by
  rw [coord_jet I I' k f hφ hψ hx hy]; rfl

/-- The value of the coordinates of a jet is its target, read in the chart of `N`. -/
theorem value_coord_jet [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] (k : ℕ)
    (f : C^∞⟮I, M; I', N⟯) {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N H'}
    (hφ : φ ∈ maximalAtlas I ∞ M) (hψ : ψ ∈ maximalAtlas I' ∞ N) {x : M} (hx : x ∈ φ.source)
    (hy : f x ∈ ψ.source) :
    Model.value k (coord I I' φ ψ k (jet I I' k f x)) = ψ.extend I' (f x) := by
  rw [Model.value, incl_coord_jet I I' k f hφ hψ hx hy, jetCoord_snd_zero_apply I I' k f ψ hx]

/-- The target of the chart given by `φ` and `ψ`: the points of the model whose point lies in the
image of `φ` and whose value lies in the image of `ψ`. -/
def chartTarget (φ : OpenPartialHomeomorph M H) (ψ : OpenPartialHomeomorph N H') (k : ℕ) :
    Set (Model E E' k) :=
  {q | q.1 ∈ (φ.extend I).target ∧ Model.value k q ∈ (ψ.extend I').target}

omit [ChartedSpace H M] [ChartedSpace H' N] in
/-- For models without boundary the target of the chart given by `φ` and `ψ` is open. -/
theorem isOpen_chartTarget [I.Boundaryless] [I'.Boundaryless] (φ : OpenPartialHomeomorph M H)
    (ψ : OpenPartialHomeomorph N H') (k : ℕ) : IsOpen (chartTarget I I' φ ψ k) :=
  ((φ.isOpen_extend_target (I := I)).preimage continuous_fst).inter
    ((ψ.isOpen_extend_target (I := I')).preimage (Model.continuous_value k))

/-- The coordinates in charts `φ`, `ψ` of the maximal atlases are a bijection from the jets with
source in the domain of `φ` and target in the domain of `ψ` onto the target of the chart. -/
theorem bijOn_coord [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M] [IsManifold I ∞ M]
    [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] (k : ℕ)
    {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N H'}
    (hφ : φ ∈ maximalAtlas I ∞ M) (hψ : ψ ∈ maximalAtlas I' ∞ N) :
    BijOn (coord I I' φ ψ k) (chartSet I I' k φ ψ univ) (chartTarget I I' φ ψ k) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro σ ⟨f, x, rfl, hx, hy, -⟩
    refine ⟨?_, ?_⟩
    · rw [coord_jet_fst I I' k f hφ hψ hx hy]
      exact (φ.extend I).map_source (by rwa [φ.extend_source])
    · rw [value_coord_jet I I' k f hφ hψ hx hy]
      exact (ψ.extend I').map_source (by rwa [ψ.extend_source])
  · rintro σ ⟨f, x, rfl, hx, hy, -⟩ τ ⟨g, y, rfl, hx', hy', -⟩ h
    have h' : jetCoord I I' φ ψ k f x = jetCoord I I' φ ψ k g y := by
      rw [← incl_coord_jet I I' k f hφ hψ hx hy, ← incl_coord_jet I I' k g hφ hψ hx' hy', h]
    obtain rfl : x = y :=
      (φ.extend I).injOn (by rwa [φ.extend_source]) (by rwa [φ.extend_source])
        (congrArg Prod.fst h')
    refine (jet_eq_jet_iff_of_mem_maximalAtlas I I' k f g hφ hψ hx hy).2 ⟨?_, fun m hm => ?_⟩
    · have h0 := congrArg (fun p : E × ∀ m : ℕ, E [×m]→L[ℝ] E' => p.2 0 0) h'
      simp only [jetCoord_snd_zero_apply I I' k _ ψ hx] at h0
      exact (ψ.extend I').injOn (by rwa [ψ.extend_source]) (by rwa [ψ.extend_source]) h0
    · have hm' := congrFun (congrArg Prod.snd h') m
      simpa only [jetCoord, if_pos hm] using hm'
  · intro q hq
    obtain ⟨f, hfx, hf⟩ := exists_jetCoord_eq_incl I I' k hφ hψ hq.1 hq.2
    have hx : (φ.extend I).symm q.1 ∈ φ.source := by
      have := (φ.extend I).map_target hq.1
      rwa [φ.extend_source] at this
    refine ⟨jet I I' k f ((φ.extend I).symm q.1),
      (jet_mem_chartSet_iff I I' k f _ hφ hψ univ).2 ⟨hx, hfx, mem_univ _⟩, ?_⟩
    rw [coord_jet I I' k f hφ hψ hx hfx, hf, Model.ofCoord_incl]

/-- The coordinates in charts of the maximal atlases are continuous on the jets over the domains
of the charts. -/
theorem continuousOn_coord [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N H'}
    (hφ : φ ∈ maximalAtlas I ∞ M) (hψ : ψ ∈ maximalAtlas I' ∞ N) :
    ContinuousOn (coord I I' φ ψ k) (chartSet I I' k φ ψ univ) := by
  refine (continuousOn_open_iff (isOpen_chartSet I I' k hφ hψ isOpen_univ)).2 fun t ht => ?_
  have : chartSet I I' k φ ψ univ ∩ coord I I' φ ψ k ⁻¹' t =
      chartSet I I' k φ ψ (Model.ofCoord k ⁻¹' t) := by
    ext σ
    obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
    rw [mem_inter_iff, jet_mem_chartSet_iff I I' k f x hφ hψ, jet_mem_chartSet_iff I I' k f x hφ hψ]
    constructor
    · rintro ⟨⟨hx, hy, -⟩, h⟩
      exact ⟨hx, hy, by rwa [mem_preimage, coord_jet I I' k f hφ hψ hx hy] at h⟩
    · rintro ⟨hx, hy, h⟩
      exact ⟨⟨hx, hy, mem_univ _⟩, by rwa [mem_preimage, coord_jet I I' k f hφ hψ hx hy]⟩
  rw [this]
  exact isOpen_chartSet I I' k hφ hψ (ht.preimage (Model.continuous_ofCoord k))

/-- The inverse of the coordinates in charts of the maximal atlases is continuous on the target
of the chart. -/
theorem continuousOn_invFunOn_coord [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] (k : ℕ)
    [Nonempty (JetSpace I I' M N k)] {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) :
    ContinuousOn (Function.invFunOn (coord I I' φ ψ k) (chartSet I I' k φ ψ univ))
      (chartTarget I I' φ ψ k) := by
  have hbij := bijOn_coord I I' k hφ hψ
  refine (continuousOn_open_iff (isOpen_chartTarget I I' φ ψ k)).2 fun t ht => ?_
  obtain ⟨W, hW, hWeq⟩ := (isOpen_iff_exists_chartSet I I' k hφ hψ
    (S := t ∩ chartSet I I' k φ ψ univ) inter_subset_right).1
    (ht.inter (isOpen_chartSet I I' k hφ hψ isOpen_univ))
  have : chartTarget I I' φ ψ k ∩
      Function.invFunOn (coord I I' φ ψ k) (chartSet I I' k φ ψ univ) ⁻¹' t =
      chartTarget I I' φ ψ k ∩ Model.incl k ⁻¹' W := by
    ext q
    refine and_congr_right fun hq => ?_
    have hmem := hbij.surjOn.mapsTo_invFunOn hq
    have hval := hbij.invOn_invFunOn.2 hq
    set σ := Function.invFunOn (coord I I' φ ψ k) (chartSet I I' k φ ψ univ) q with hσ
    have h1 : σ ∈ t ↔ σ ∈ chartSet I I' k φ ψ W := by
      rw [← hWeq]; exact ⟨fun h => ⟨h, hmem⟩, fun h => h.1⟩
    rw [mem_preimage, mem_preimage, h1]
    obtain ⟨f, x, hfx⟩ := exists_jet_eq I I' k σ
    rw [← hfx] at hmem hval ⊢
    obtain ⟨hx, hy, -⟩ := (jet_mem_chartSet_iff I I' k f x hφ hψ univ).1 hmem
    rw [jet_mem_chartSet_iff I I' k f x hφ hψ, ← incl_coord_jet I I' k f hφ hψ hx hy, hval]
    exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩
  rw [this]
  exact (isOpen_chartTarget I I' φ ψ k).inter (hW.preimage (Model.continuous_incl k))

/-- The chart of the jet space `J^k(M, N)` given by a chart `φ` of `M` and a chart `ψ` of `N`,
in the maximal atlases of manifolds without boundary: on the jets with source in the domain of
`φ` and target in the domain of `ψ` it takes the coordinates of a jet, a homeomorphism onto the
open set of the points of the model with point in the image of `φ` and value in the image of
`ψ`. -/
def chart [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M] [IsManifold I ∞ M]
    [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] (k : ℕ)
    [Nonempty (JetSpace I I' M N k)] {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N H'} (hφ : φ ∈ maximalAtlas I ∞ M)
    (hψ : ψ ∈ maximalAtlas I' ∞ N) :
    OpenPartialHomeomorph (JetSpace I I' M N k) (Model E E' k) where
  toFun := coord I I' φ ψ k
  invFun := Function.invFunOn (coord I I' φ ψ k) (chartSet I I' k φ ψ univ)
  source := chartSet I I' k φ ψ univ
  target := chartTarget I I' φ ψ k
  map_source' := (bijOn_coord I I' k hφ hψ).mapsTo
  map_target' := (bijOn_coord I I' k hφ hψ).surjOn.mapsTo_invFunOn
  left_inv' := fun _ hσ => (bijOn_coord I I' k hφ hψ).invOn_invFunOn.1 hσ
  right_inv' := fun _ hq => (bijOn_coord I I' k hφ hψ).invOn_invFunOn.2 hq
  open_source := isOpen_chartSet I I' k hφ hψ isOpen_univ
  open_target := isOpen_chartTarget I I' φ ψ k
  continuousOn_toFun := continuousOn_coord I I' k hφ hψ
  continuousOn_invFun := continuousOn_invFunOn_coord I I' k hφ hψ

end Manifold.JetSpace
