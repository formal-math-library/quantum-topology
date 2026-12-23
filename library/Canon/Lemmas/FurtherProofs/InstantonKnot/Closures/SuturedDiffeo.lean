/-
Diffeomorphisms of sutured manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SuturedHomeomorph

/-!
# Diffeomorphisms of sutured manifolds

A diffeomorphism of sutured manifolds carries the annuli to the annuli, with their coordinates, and
`R₊` to `R₊` and `R₋` to `R₋`.  The sutures cut the boundary into the part above and the part below
them; a diffeomorphism that keeps these parts does not turn a suture round.

## Main definitions

* `InstantonKnot.IsSuturedDiffeo γ γ' μ e`: the diffeomorphism `μ` carries the sutured manifold `γ`
  to `γ'` and the annulus `i` to the annulus `e i`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) (h : Module.finrank ℝ E = Module.finrank ℝ E')
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hb : b.orientation = o.toFun x) :
    ∃ c : Module.Basis (Fin (Module.finrank ℝ E')) ℝ (TangentSpace J (f x)),
      c.orientation = o'.toFun (f x) ∧ ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf
  let b₀ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := b
  let A₀ : E ≃ₗ[ℝ] E' := A
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (Module.finrank ℝ E)) A₀ b₀.orientation) =
        ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)).orientation := by
    rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_reindex]
  refine ⟨(b₀.map A₀).reindex (finCongr A₀.finrank_eq), ?_, fun i => ?_⟩
  · refine key.symm.trans ?_
    rw [← hb] at hAo
    exact hAo
  · have h1 : ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)) (Fin.cast h i) = A₀ (b₀ i) := by
      rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
      rfl
    exact ((hA _).symm.trans rfl).trans h1.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

section Sides

variable (γ : Sutured.SuturedManifold o)

/-- The part of the boundary above the sutures. -/
def aboveSutures : Set M := {x | x ∈ γ.rPlus ∨ ∃ i p, 0 < p.2 ∧ γ.collar i p = x}

/-- The part of the boundary below the sutures. -/
def belowSutures : Set M := {x | x ∈ γ.rMinus ∨ ∃ i p, p.2 < 0 ∧ γ.collar i p = x}

variable {γ}

theorem collar_eq_collar {i i' : Fin γ.numAnnuli} {p p' : Circle × ℝ}
    (h : γ.collar i p = γ.collar i' p') : i = i' ∧ p = p' := by
  obtain rfl : i = i' := by_contra fun hi =>
    disjoint_left.1 (γ.collar_disjoint hi) ⟨p, rfl⟩ ⟨p', h.symm⟩
  exact ⟨rfl, (γ.collar_isEmbedding i).injective h⟩

theorem collar_mem_aboveSutures {i : Fin γ.numAnnuli} {p : Circle × ℝ} :
    γ.collar i p ∈ aboveSutures γ ↔ 0 < p.2 := by
  constructor
  · rintro (h | ⟨i', p', hp, h⟩)
    · linarith [(γ.mem_rPlus_iff i p).1 h]
    · rwa [← (collar_eq_collar h).2]
  · exact fun h => Or.inr ⟨i, p, h, rfl⟩

theorem collar_mem_belowSutures {i : Fin γ.numAnnuli} {p : Circle × ℝ} :
    γ.collar i p ∈ belowSutures γ ↔ p.2 < 0 := by
  constructor
  · rintro (h | ⟨i', p', hp, h⟩)
    · linarith [(γ.mem_rMinus_iff i p).1 h]
    · rwa [← (collar_eq_collar h).2]
  · exact fun h => Or.inr ⟨i, p, h, rfl⟩

theorem disjoint_sutures : Disjoint (aboveSutures γ) (belowSutures γ) := by
  rw [disjoint_left]
  rintro x (h | ⟨i, p, hp, rfl⟩) h'
  · rcases h' with h' | ⟨i, p, hp, rfl⟩
    · exact disjoint_left.1 γ.disjoint_rPlus_rMinus h h'
    · linarith [(γ.mem_rPlus_iff i p).1 h]
  · linarith [collar_mem_belowSutures.1 h']

/-- A point of the boundary is above a suture, below it or on it. -/
theorem mem_boundary_iff_sutures (hγ : γ.tori = ∅) {x : M} : x ∈ (𝓡∂ 3).boundary M ↔
    x ∈ aboveSutures γ ∨ x ∈ belowSutures γ ∨ ∃ i z, γ.collar i (z, 0) = x := by
  constructor
  · intro hx
    rw [γ.boundary_eq, hγ, union_empty] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl (Or.inl hx))
    · obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hx
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact Or.inr (Or.inl (collar_mem_belowSutures.2 h))
      · exact Or.inr (Or.inr ⟨i, z, rfl⟩)
      · exact Or.inl (collar_mem_aboveSutures.2 h)
  · rintro ((h | ⟨i, p, -, rfl⟩) | (h | ⟨i, p, -, rfl⟩) | ⟨i, z, rfl⟩)
    · exact γ.boundary_eq ▸ Or.inl (Or.inl (Or.inl h))
    · exact γ.collar_subset i ⟨p, rfl⟩
    · exact γ.boundary_eq ▸ Or.inl (Or.inl (Or.inr h))
    · exact γ.collar_subset i ⟨p, rfl⟩
    · exact γ.collar_subset i ⟨_, rfl⟩

theorem rPlus_eq : γ.rPlus = aboveSutures γ \ ⋃ i, γ.collar i '' (univ ×ˢ Ioo 0 1) := by
  ext x
  constructor
  · refine fun h => ⟨Or.inl h, fun h' => ?_⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h'
    linarith [hp.2.2, (γ.mem_rPlus_iff i p).1 h]
  · rintro ⟨h | ⟨i, p, hp, rfl⟩, h'⟩
    · exact h
    · exact (γ.mem_rPlus_iff i p).2
        (not_lt.1 fun h => h' (mem_iUnion.2 ⟨i, p, ⟨trivial, hp, h⟩, rfl⟩))

theorem rMinus_eq : γ.rMinus = belowSutures γ \ ⋃ i, γ.collar i '' (univ ×ˢ Ioo (-1) 0) := by
  ext x
  constructor
  · refine fun h => ⟨Or.inl h, fun h' => ?_⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h'
    linarith [hp.2.1, (γ.mem_rMinus_iff i p).1 h]
  · rintro ⟨h | ⟨i, p, hp, rfl⟩, h'⟩
    · exact h
    · exact (γ.mem_rMinus_iff i p).2
        (not_lt.1 fun h => h' (mem_iUnion.2 ⟨i, p, ⟨trivial, h, hp⟩, rfl⟩))

theorem isClosed_below_or_on :
    IsClosed {x | x ∈ belowSutures γ ∨ ∃ i z, γ.collar i (z, 0) = x} := by
  have h : {x | x ∈ belowSutures γ ∨ ∃ i z, γ.collar i (z, 0) = x} =
      γ.rMinus ∪ ⋃ i, γ.collar i '' (univ ×ˢ Icc (-1) 0) := by
    ext x
    constructor
    · rintro ((h | ⟨i, ⟨z, t⟩, ht, rfl⟩) | ⟨i, z, rfl⟩)
      · exact Or.inl h
      · rcases le_or_gt t (-1) with h | h
        · exact Or.inl ((γ.mem_rMinus_iff i _).2 h)
        · exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨trivial, h.le, le_of_lt ht⟩, rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨trivial, by norm_num, le_rfl⟩, rfl⟩)
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · obtain ⟨i, ⟨z, t⟩, ⟨-, -, ht⟩, rfl⟩ := mem_iUnion.1 h
        rcases (show t ≤ 0 from ht).lt_or_eq with h | rfl
        · exact Or.inl (collar_mem_belowSutures.2 h)
        · exact Or.inr ⟨i, z, rfl⟩
  rw [h]
  exact γ.isClosed_rMinus.union (isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed)

theorem isClosed_above_or_on :
    IsClosed {x | x ∈ aboveSutures γ ∨ ∃ i z, γ.collar i (z, 0) = x} := by
  have h : {x | x ∈ aboveSutures γ ∨ ∃ i z, γ.collar i (z, 0) = x} =
      γ.rPlus ∪ ⋃ i, γ.collar i '' (univ ×ˢ Icc 0 1) := by
    ext x
    constructor
    · rintro ((h | ⟨i, ⟨z, t⟩, ht, rfl⟩) | ⟨i, z, rfl⟩)
      · exact Or.inl h
      · rcases le_or_gt 1 t with h | h
        · exact Or.inl ((γ.mem_rPlus_iff i _).2 h)
        · exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨trivial, le_of_lt ht, h.le⟩, rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨trivial, le_rfl, by norm_num⟩, rfl⟩)
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · obtain ⟨i, ⟨z, t⟩, ⟨-, ht, -⟩, rfl⟩ := mem_iUnion.1 h
        rcases (show 0 ≤ t from ht).lt_or_eq with h | rfl
        · exact Or.inl (collar_mem_aboveSutures.2 h)
        · exact Or.inr ⟨i, z, rfl⟩
  rw [h]
  exact γ.isClosed_rPlus.union (isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed)

end Sides

omit [CompactSpace M] [T2Space M] in
/-- A positive frame is not positive any more when its second vector is turned round. -/
theorem not_isPositiveFrame_neg {o : Manifold.Orientation (𝓡∂ 3) M} {p : M}
    {u v w : TangentSpace (𝓡∂ 3) p} (h : Sutured.IsPositiveFrame o p ![u, v, w]) :
    ¬ Sutured.IsPositiveFrame o p ![u, -v, w] := by
  rintro ⟨b', hb', ho'⟩
  obtain ⟨b, hb, ho⟩ := h
  have h1 := (b.orientation_eq_iff_det_pos b').1 (ho.trans ho'.symm)
  have e := (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  have h2 : ⇑b' = Function.update b (Fin.cast e 1) (-b (Fin.cast e 1)) := by
    funext k
    obtain ⟨i, rfl⟩ := (finCongr e).surjective k
    rw [finCongr_apply]
    by_cases hi : i = 1
    · subst hi
      rw [Function.update_self]
      have h3 := hb' (Fin.cast e 1)
      have h4 := hb (Fin.cast e 1)
      rw [h3, h4]
      rfl
    · rw [Function.update_of_ne (fun h => hi (Fin.cast_injective _ h)), hb', hb]
      fin_cases i
      · rfl
      · exact absurd rfl hi
      · rfl
  rw [h2, b.det.map_update_neg, Function.update_eq_self, b.det_self] at h1
  norm_num at h1

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}

omit [CompactSpace M] [T2Space M] [CompactSpace M'] [T2Space M'] in
theorem isPositiveFrame_mfderiv {μ : M → M'} {p : M} (h : o.PreservesAt o' μ p)
    {v : Fin 3 → TangentSpace (𝓡∂ 3) p} (hv : Sutured.IsPositiveFrame o p v) :
    Sutured.IsPositiveFrame o' (μ p) fun i => mfderiv (𝓡∂ 3) (𝓡∂ 3) μ p (v i) := by
  obtain ⟨b, hb, ho⟩ := hv
  obtain ⟨c, hc, hbc⟩ := exists_basis_of_preservesAt h rfl b ho
  exact ⟨c, fun i => (hbc i).symm.trans (congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) μ p) (hb i)), hc⟩

/-- A diffeomorphism of sutured manifolds does not turn a suture round and keep its sides. -/
theorem not_apply_collar_neg {γ : Sutured.SuturedManifold o} {γ' : Sutured.SuturedManifold o'}
    {μ : M → M'} (hμ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ) (h : o.Preserves o' μ) {i : Fin γ.numAnnuli}
    {i' : Fin γ'.numAnnuli} (hc : ∀ s t : ℝ, |t| ≤ 1 →
      μ (γ.collar i (Circle.exp s, t)) = γ'.collar i' (Circle.exp (-s), t)) : False := by
  set p := γ.collar i (1, 0) with hp
  have hμp : μ p = γ'.collar i' (1, 0) := by simpa using hc 0 0 (by simp)
  have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) μ p) := by
    obtain ⟨A, hA, -⟩ := h p
    rw [show ⇑(mfderiv (𝓡∂ 3) (𝓡∂ 3) μ p) = A from funext fun v => (hA v).symm]
    exact A.bijective
  have hd := hμ.mdifferentiable (by simp)
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (γ.collar_subset i ⟨(1, 0), rfl⟩)
  have hν' := hν.map_mfderiv (hd p) hbij (hμp ▸ γ'.collar_subset i' ⟨(1, 0), rfl⟩)
  have h1 := isPositiveFrame_mfderiv (h p) (γ.positive i 1 0 ν hν)
  have key (a : ℝ → M) (b : ℝ → M') (ha : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) a 0)
      (hab : μ ∘ a =ᶠ[𝓝 0] b) (q : M) (hq : a 0 = q) : (mfderiv (𝓡∂ 3) (𝓡∂ 3) μ q
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) a 0 (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) b 0 (1 : ℝ) := by
    subst hq
    rw [← hab.mfderiv_eq, mfderiv_comp 0 (hd _) ha]
    rfl
  have hb : MDifferentiable 𝓘(ℝ, ℝ) (𝓡∂ 3) fun s : ℝ => γ'.collar i' (1 * Circle.exp s, 0) :=
    ((γ'.collar i').contMDiff.comp
      ((contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const)).mdifferentiable (by simp)
  have hz := key (fun s => γ.collar i (1 * Circle.exp s, 0))
    (fun s => γ'.collar i' (1 * Circle.exp (-s), 0))
    (((γ.collar i).contMDiff.comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
      contMDiff_const)).mdifferentiable (by simp) 0)
    (Eventually.of_forall fun s => by simpa using hc s 0 (by simp)) p (by simp [hp])
  have ht := key (fun s => γ.collar i (1, s)) (fun s => γ'.collar i' (1, s))
    (((γ.collar i).contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) 0)
    (by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
      simpa using hc 0 s (by simpa using hs)) p rfl
  have hn (b : ℝ → M') (hb : MDifferentiable 𝓘(ℝ, ℝ) (𝓡∂ 3) b) :
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => b (-s)) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
        -mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) b 0 (1 : ℝ) := by
    have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) 0 (-ContinuousLinearMap.id ℝ ℝ) :=
      (hasFDerivAt_id (0 : ℝ)).neg.hasMFDerivAt
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) b 0
    have h1 : ∀ y : ℝ, y = 0 → HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) b y D := by
      rintro _ rfl
      exact (hb 0).hasMFDerivAt
    exact (DFunLike.congr_fun ((h1 _ neg_zero).comp (0 : ℝ) h0).mfderiv (1 : ℝ)).trans (D.map_neg 1)
  have h2 : ∀ q, μ p = q → Manifold.IsOutwardPointing (𝓡∂ 3) q (mfderiv (𝓡∂ 3) (𝓡∂ 3) μ p ν) ∧ 
      Sutured.IsPositiveFrame o' q ![mfderiv (𝓡∂ 3) (𝓡∂ 3) μ p ν,
        -mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => γ'.collar i' (1 * Circle.exp s, 0)) 0 (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => γ'.collar i' (1, s)) 0 (1 : ℝ)] := by
    rintro _ rfl
    refine ⟨hν', ?_⟩
    convert h1 using 1
    funext k
    fin_cases k
    exacts [rfl, (hz.trans (hn _ hb)).symm, ht.symm]
  obtain ⟨h3, h4⟩ := h2 _ hμp
  exact not_isPositiveFrame_neg (γ'.positive i' 1 0 _ h3) h4

/-- The diffeomorphism `μ` of sutured manifolds carries the annulus `i` to the annulus `e i`, with
its coordinates. -/
structure IsSuturedDiffeo (γ : Sutured.SuturedManifold o) (γ' : Sutured.SuturedManifold o')
    (μ : M ≃ₜ M') (e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli) : Prop where
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ
  contMDiff_symm : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ μ.symm
  preserves : o.Preserves o' μ
  apply_collar : ∀ i z t, |t| ≤ 1 → μ (γ.collar i (z, t)) = γ'.collar (e i) (z, t)
  image_rPlus : μ '' γ.rPlus = γ'.rPlus
  image_rMinus : μ '' γ.rMinus = γ'.rMinus

theorem IsSuturedDiffeo.isSuturedHomeomorph {γ : Sutured.SuturedManifold o}
    {γ' : Sutured.SuturedManifold o'} {μ : M ≃ₜ M'} {e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli}
    (h : IsSuturedDiffeo γ γ' μ e) : IsSuturedHomeomorph γ γ' μ e fun _ => .refl Circle :=
  ⟨Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => h.contMDiff.mdifferentiable (by simp) x) fun x _ => h.preserves x,
    fun i z t ht => h.apply_collar i z t (abs_le.2 ht), h.image_rPlus, h.image_rMinus⟩

end FurtherProofs.InstantonKnot
