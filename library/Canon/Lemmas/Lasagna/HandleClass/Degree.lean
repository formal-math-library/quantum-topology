/-
Degrees of maps to closed manifolds, read from finitely many preimages.
-/
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.Manifold.LocalCyclePushOn
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.Lasagna.Decomposition.SurfaceComparison

/-!
# Degrees from finitely many preimages

A chain whose boundary misses finitely many interior points at which it represents the
orientation is, relative to the complement of these points, the sum of small local cycles.  So
its image under a map with these points as the preimages of one point is a multiple of the local
class there, the multiple being the sum of the signs.  In a connected closed manifold such a
multiple determines the homology class of a cycle.

## Main results

* `Manifold.homologousRel_push_sum_signs`: the local class of the image.
* `Manifold.IsFundamentalCycle.cycleClass_eq_zsmul_of_homologousRel`: a cycle with given local
  multiple at one point.
-/

open scoped Manifold Topology
open Module AlgebraicTopology Set

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {o : Orientation I M} {n : ℕ}

/-- A chain whose boundary misses finitely many interior points and which represents the
orientation at each of them is homologous, relative to the complement of the points, to the sum
of any local cycles at the points which avoid the other points. -/
theorem homologousRel_sum_of_isLocalCycleAt (hn : finrank ℝ E = n) {ι : Type*} [Fintype ι]
    {x : ι → M} (hx : ∀ i, I.IsInteriorPoint (x i)) {z : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M (range x)ᶜ (n - 1))
    (hzx : ∀ i, IsLocalCycleAt o z (x i)) {c : ι → singularChain M n}
    (hc : ∀ i, singularChainBoundary M n (c i) ∈ singularChainsIn M (range x)ᶜ (n - 1))
    (hcx : ∀ i, IsLocalCycleAt o (c i) (x i))
    (hoff : ∀ i k, k ≠ i → c k ∈ singularChainsIn M {x i}ᶜ n) :
    HomologousRel (range x)ᶜ (∑ i, c i) z := by
  classical
  refine HomologousRel.of_sub ((isLocallyDetected_of_isInteriorPoint hn
    (finite_range x).isCompact (by rintro _ ⟨i, rfl⟩; exact hx i)).2 _ ?_ ?_)
  · rw [map_sub, map_sum]
    exact Submodule.sub_mem _ hz (Submodule.sum_mem _ fun i _ => hc i)
  · rintro _ ⟨i, rfl⟩
    have h1 : HomologousRel {x i}ᶜ z (c i) := (hzx i).homologousRel hn (hx i) (hcx i)
    have h2 : HomologousRel {x i}ᶜ (-∑ k ∈ Finset.univ.erase i, c k) 0 :=
      HomologousRel.of_mem (Submodule.neg_mem _
        (Submodule.sum_mem _ fun k hk => hoff i k (Finset.mem_erase.1 hk).1))
    have h3 := (h1.add (HomologousRel.refl _ (-c i))).add h2
    rw [add_neg_cancel, add_zero] at h3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show z - (c i + ∑ k ∈ Finset.univ.erase i, c k) =
        z + -c i + -∑ k ∈ Finset.univ.erase i, c k by abel]
    exact h3

omit [T2Space M] in
/-- An interior point has, in each of its neighbourhoods, a local cycle whose boundary misses the
point. -/
theorem exists_isLocalCycleAt_mem (hn : finrank ℝ E = n) {x : M} (hx : I.IsInteriorPoint x)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ c : singularChain M n, c ∈ singularChainsIn M U n ∧
      singularChainBoundary M n c ∈ singularChainsIn M {x}ᶜ (n - 1) ∧ IsLocalCycleAt o c x := by
  classical
  subst hn
  set D := interior (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' interior U
  have hg : ContinuousOn (extChartAt I x).symm (interior (extChartAt I x).target) :=
    (continuousOn_extChartAt_symm x).mono interior_subset
  have hD : IsOpen D := hg.isOpen_inter_preimage isOpen_interior isOpen_interior
  have hgD : ContinuousOn (extChartAt I x).symm D := hg.mono inter_subset_left
  have hpD : extChartAt I x x ∈ D :=
    ⟨I.isInteriorPoint_iff.1 hx, by
      rw [mem_preimage, extChartAt_to_inv]; exact mem_interior_iff_mem_nhds.2 hU⟩
  have hDx : ∀ q ∈ D, (extChartAt I x).symm q = x → q = extChartAt I x x := fun q hq h => by
    rw [← (extChartAt I x).right_inv (interior_subset hq.1), h]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD _ hpD
  obtain ⟨v, hv⟩ := exists_basis_sum_norm_lt E hr
  have ha : ∀ t, SingularSimplex.affine (frameSimplex v (extChartAt I x x)) t ∈ D := fun t =>
    hball (mem_ball_iff_norm.2 ((norm_affine_frameSimplex_sub_le v _ t).trans_lt hv))
  obtain ⟨c, hc⟩ : ∃ c : ℤ, v.orientation = o.toFun x ∧ c = 1 ∨
      v.orientation = -o.toFun x ∧ c = -1 := by
    rcases v.orientation_eq_or_eq_neg (o.toFun x) with h | h
    · exact ⟨1, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨-1, Or.inr ⟨h ▸ (neg_neg v.orientation).symm, rfl⟩⟩
  have hsmall : ∀ i, |v.repr (extChartAt I x x - extChartAt I x x) i| <
      (((finrank ℝ E : ℝ) + 1)⁻¹) ^ 2 := fun i => by
    rw [sub_self, map_zero]
    simpa using pow_pos (inv_pos.2 (by positivity : (0 : ℝ) < (finrank ℝ E : ℝ) + 1)) 2
  obtain ⟨t₀, ht₀, h₀⟩ := exists_pos_affine_frameSimplex_eq v hsmall
  refine ⟨Finsupp.single (affineSimplexOn hgD _ ha) c, ?_, ?_, ?_⟩
  · refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _
    simp only [affineSimplexOn, SingularSimplex.toMap_ofMap]
    exact interior_subset (ha t).2
  · refine singularChainBoundary_single_affineSimplexOn_mem hgD _ ha c fun t ht => ?_
    obtain ⟨k, hk⟩ := ht
    intro he
    exact (pos_of_affine_frameSimplex_eq v hsmall (hDx _ (ha t) he) k).ne' hk
  · refine isLocalCycleAt_single_affineSimplexOn_of_eq rfl hgD (hD.mem_nhds hpD)
      (extChartAt_to_inv x) hx hDx (ContinuousLinearEquiv.refl ℝ E)
      ((hasFDerivAt_id (𝕜 := ℝ) (extChartAt I x x)).congr_of_eventuallyEq (by
        filter_upwards [hD.mem_nhds hpD] with q hq
        exact (extChartAt I x).right_inv (interior_subset hq.1)))
      _ ha t₀ ht₀ h₀ v (fun i k hk => ?_) c hc
    obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
    exact (frameSimplex_succ_sub_zero v _ i).symm

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o' : Orientation I' M'}

omit [FiniteDimensional ℝ E'] in
/-- **The local class of an image from finitely many preimages.**  Let the chain `z` represent
the orientation at the interior points `x i`, its boundary missing them, let these be exactly the
preimages of the interior point `q` under `f`, and let the differential of `f` at `x i` carry the
orientation to `ε i` times that at `q`.  Then the image of `z` is homologous, relative to the
complement of `q`, to `∑ ε i` times any chain which represents the orientation at `q`. -/
theorem homologousRel_push_sum_signs (hn : finrank ℝ E = n) (hn' : finrank ℝ E' = n)
    {ι : Type*} [Fintype ι] {x : ι → M} (hinj : Function.Injective x)
    (hx : ∀ i, I.IsInteriorPoint (x i)) {z : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M (range x)ᶜ (n - 1))
    (hzx : ∀ i, IsLocalCycleAt o z (x i)) (f : C(M, M')) {q : M'} (hq : I'.IsInteriorPoint q)
    (hfx : ∀ i, f (x i) = q) (hpre : ∀ y, f y = q → y ∈ range x)
    (hd : ∀ i, MDifferentiableAt I I' f (x i)) {ε : ι → ℤ}
    (hε : ∀ i, ε i = 1 ∧ o.PreservesAt o' f (x i) ∨ ε i = -1 ∧ o.PreservesAt (-o') f (x i))
    {μ : singularChain M' n} (hμ : IsLocalCycleAt o' μ q) :
    HomologousRel {q}ᶜ (singularChainPush n f z) ((∑ i, ε i) • μ) := by
  classical
  have hW : ∀ i, IsOpen (x '' {k | k ≠ i})ᶜ := fun i =>
    ((Set.toFinite _).image x).isClosed.isOpen_compl
  have hxW : ∀ i, x i ∈ (x '' {k | k ≠ i})ᶜ := fun i ⟨k, hk, he⟩ => hk (hinj he)
  choose c hcU hcb hcl using fun i =>
    exists_isLocalCycleAt_mem (o := o) hn (hx i) ((hW i).mem_nhds (hxW i))
  have hoff : ∀ i k, k ≠ i → c k ∈ singularChainsIn M {x i}ᶜ n := fun i k hk =>
    singularChainsIn_mono (S := (x '' {l | l ≠ k})ᶜ) (T := {x i}ᶜ)
      (fun y hy hyi => hy ⟨i, hk.symm, (mem_singleton_iff.1 hyi).symm⟩) _
      (hcU k)
  have hcbd : ∀ i, singularChainBoundary M n (c i) ∈
      singularChainsIn M (range x)ᶜ (n - 1) := fun i => by
    refine singularChainsIn_mono ?_ _ (mem_singularChainsIn_inter (hcb i)
      (singularChainBoundary_mem_singularChainsIn (hcU i)))
    rintro y ⟨hy1, hy2⟩ ⟨k, rfl⟩
    exact hy2 ⟨k, fun e => hy1 (congrArg x e), rfl⟩
  have h := (homologousRel_sum_of_isLocalCycleAt hn hx hz hzx hcbd hcl hoff).symm.push f
    (S := (range x)ᶜ) (T := {q}ᶜ) fun y hy hyq => hy (hpre y hyq)
  refine h.trans ?_
  have key : ∀ i, HomologousRel {q}ᶜ (singularChainPush n f (c i)) (ε i • μ) := fun i => by
    have hfxi : ∀ y ∈ (x '' {k | k ≠ i})ᶜ, f y = f (x i) → y = x i := fun y hy he => by
      obtain ⟨k, rfl⟩ := hpre y (he.trans (hfx i))
      by_contra hne
      exact hy ⟨k, fun e => hne (congrArg x e), rfl⟩
    have hiq : I'.IsInteriorPoint (f (x i)) := (hfx i).symm ▸ hq
    rcases hε i with ⟨h1, hp⟩ | ⟨h1, hp⟩
    · have := (hcl i).push_of_mem hn f (hx i) hiq (hd i) hp (hW i) (hxW i) hfxi (hcU i)
      rw [hfx i] at this
      rw [h1, one_smul]
      exact this.homologousRel hn' hq hμ
    · have h2 := (hcl i).push_of_mem hn f (hx i) hiq (hd i) hp (hW i) (hxW i) hfxi (hcU i)
      rw [hfx i] at h2
      have h3 := h2.neg_of_toFun_eq_neg (o' := o') (neg_neg (o'.toFun q)).symm
      have h4 := (h3.homologousRel hn' hq hμ).neg
      rw [neg_neg] at h4
      rw [h1, neg_one_zsmul]
      exact h4
  rw [map_sum, Finset.sum_smul]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using HomologousRel.refl _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (key a).add ih

/-- **A cycle of a connected closed manifold is known by its local multiple at one point.** -/
theorem IsFundamentalCycle.cycleClass_eq_zsmul_of_homologousRel [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold I M] {d : ℕ} {μ z : singularChain M (d + 1)} (hμ : IsFundamentalCycle o μ)
    (hz : singularChainBoundary M (d + 1) z = 0) {q : M} {N : ℤ}
    (h : HomologousRel {q}ᶜ z (N • μ)) :
    ∃ w : singularChain M (d + 1 + 1),
      singularChainBoundary M (d + 1 + 1) w = z - N • μ := by
  obtain ⟨m, w, hw⟩ := hμ.exists_boundary_eq_sub_zsmul hz
  refine ⟨w, ?_⟩
  by_cases hm : m = N
  · rw [hw, hm]
  · exfalso
    have hq : I.IsInteriorPoint q := BoundarylessManifold.isInteriorPoint
    refine IsLocalCycleAt.zsmul_not_homologousRel_zero hμ.1 hq (hμ.2.2 q hq) (sub_ne_zero.2 hm) ?_
    have h1 : HomologousRel {q}ᶜ (m • μ) z := ⟨w, 0, Submodule.zero_mem _, by rw [hw, sub_zero]⟩
    have h2 := (h1.trans h).add (HomologousRel.refl _ (-(N • μ)))
    rw [add_neg_cancel, ← sub_eq_add_neg, ← sub_smul] at h2
    exact h2

end Manifold
