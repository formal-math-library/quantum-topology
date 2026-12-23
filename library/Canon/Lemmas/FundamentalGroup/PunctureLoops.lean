/-
Loops avoid finitely many points of a surface.
-/
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Pushing loops off finitely many points

If a space is covered by an open set `A` and disjoint open simply connected sets, each meeting
`A` in a path-connected set, every loop based in `A` is homotopic to one in `A`.  So removing
finitely many points from a surface is onto on fundamental groups.

## Main results

* `FundamentalGroup.surjective_map_of_isOpen_cover`: the covering criterion.
* `FundamentalGroup.surjective_map_inclusion_compl_finite`: surfaces less finitely many points.
-/

open Set Metric Topology Function
open scoped unitInterval

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- A path between points of `A` is homotopic to one in `A`, if the space is covered by the open
set `A` and disjoint open simply connected sets meeting it in path-connected sets. -/
theorem exists_homotopic_forall_mem {J : Type*} {A : Set X} {B : J → Set X} (hA : IsOpen A)
    (hB : ∀ j, IsOpen (B j)) (hd : Pairwise (Disjoint on B))
    (hcov : ∀ x, x ∈ A ∨ ∃ j, x ∈ B j) (hBs : ∀ j, IsSimplyConnected (B j))
    (hAB : ∀ j, IsPathConnected (A ∩ B j)) {a b : X} (ha : a ∈ A) (hb : b ∈ A) (γ : Path a b) :
    ∃ q : Path a b, (∀ t, q t ∈ A) ∧ γ.Homotopic q := by
  -- a path in a piece between points of `A` is homotopic to one in `A`
  have hpiece : ∀ {x y : X} (p : Path x y) j, (∀ t, p t ∈ B j) → x ∈ A → y ∈ A →
      ∃ e : Path x y, (∀ t, e t ∈ A) ∧ p.Homotopic e := by
    intro x y p j hp hx hy
    have hj := (hAB j).joinedIn x ⟨hx, p.source ▸ hp 0⟩ y ⟨hy, p.target ▸ hp 1⟩
    exact ⟨hj.somePath, fun t => (hj.somePath_mem t).1,
      Path.Homotopic.of_forall_mem_of_isSimplyConnected (hBs j) _ _ hp fun t =>
        (hj.somePath_mem t).2⟩
  let c : Option J → Set I := fun i => i.elim (γ ⁻¹' A) fun j => γ ⁻¹' B j
  have hc₁ : ∀ i, IsOpen (c i) := by
    rintro (_ | j)
    exacts [hA.preimage γ.continuous, (hB j).preimage γ.continuous]
  have hc₂ : (univ : Set I) ⊆ ⋃ i, c i := fun t _ => by
    rcases hcov (γ t) with h | ⟨j, h⟩
    exacts [mem_iUnion.2 ⟨none, h⟩, mem_iUnion.2 ⟨some j, h⟩]
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  have key : ∀ m, ∃ (z : X) (q : Path (γ 0) z) (d : Path z (γ (t m))),
      (γ.subpath 0 (t m)).Homotopic (q.trans d) ∧ (∀ s, q s ∈ A) ∧
        ((∀ s, d s ∈ A) ∨ ∃ j, ∀ s, d s ∈ B j) := by
    intro m
    induction m with
    | zero =>
      rw [ht0, Path.subpath_self]
      exact ⟨γ 0, .refl _, .refl _, (Path.Homotopic.refl_trans _).symm,
        fun s => γ.source.symm ▸ ha, Or.inl fun s => γ.source.symm ▸ ha⟩
    | succ m ih =>
      obtain ⟨z, q, d, h, hq, hd'⟩ := ih
      set p := γ.subpath (t m) (t (m + 1)) with hp
      have h' : (γ.subpath 0 (t (m + 1))).Homotopic ((q.trans d).trans p) :=
        (Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩).trans
          (h.hcomp (.refl _))
      have h'' : (γ.subpath 0 (t (m + 1))).Homotopic (q.trans (d.trans p)) :=
        h'.trans ⟨Path.Homotopy.transAssoc q d p⟩
      have hr : ∀ {S : Set X}, (∀ u ∈ Icc (t m) (t (m + 1)), γ u ∈ S) → ∀ s, p s ∈ S := by
        intro S hS s
        have : p s ∈ range p := mem_range_self s
        rw [hp, Path.range_subpath_of_le _ _ _ (htm (Nat.le_succ m))] at this
        obtain ⟨u, hu, hu'⟩ := this
        exact hu' ▸ hS u hu
      have hz : z ∈ A := q.target ▸ hq 1
      obtain ⟨_ | j, hi⟩ := ht m
      · have hpA := hr hi
        have hx : γ (t m) ∈ A := p.source ▸ hpA 0
        obtain ⟨e, he, hde⟩ : ∃ e : Path z (γ (t m)), (∀ s, e s ∈ A) ∧ d.Homotopic e := by
          rcases hd' with hd' | ⟨i, hd'⟩
          exacts [⟨d, hd', .refl d⟩, hpiece d i hd' hz hx]
        refine ⟨_, q.trans (e.trans p), .refl _, ?_,
          Path.trans_mem hq (Path.trans_mem he hpA), Or.inl fun s => ?_⟩
        · exact h''.trans (((Path.Homotopic.refl q).hcomp (hde.hcomp (.refl p))).trans
            (Path.Homotopic.trans_refl _).symm)
        · exact p.target ▸ hpA 1
      · have hpB := hr hi
        rcases hd' with hd' | ⟨i, hd'⟩
        · exact ⟨_, q.trans d, p, h', Path.trans_mem hq hd', Or.inr ⟨j, hpB⟩⟩
        · obtain rfl : i = j := by
            by_contra hij
            exact Set.disjoint_left.1 (hd hij) (d.target ▸ hd' 1) (p.source ▸ hpB 0)
          exact ⟨z, q, d.trans p, h'', hq, Or.inr ⟨i, Path.trans_mem hd' hpB⟩⟩
  obtain ⟨z, q, d, h, hq, hd'⟩ := key n
  obtain ⟨e, he, hde⟩ : ∃ e : Path z (γ (t n)), (∀ s, e s ∈ A) ∧ d.Homotopic e := by
    rcases hd' with hd' | ⟨i, hd'⟩
    · exact ⟨d, hd', .refl d⟩
    · exact hpiece d i hd' (q.target ▸ hq 1) (by rw [hn n le_rfl, γ.target]; exact hb)
  have hend : ∀ (u : I) (hu : u = 1) (r : Path (γ 0) (γ u)), (γ.subpath 0 u).Homotopic r →
      γ.Homotopic (r.cast γ.source.symm (by rw [hu, γ.target])) := by
    rintro _ rfl r hr
    rw [Path.subpath_zero_one] at hr
    exact Path.Homotopic.pathCast hr γ.source.symm γ.target.symm
  exact ⟨_, fun s => Path.trans_mem hq he s,
    hend _ (hn n le_rfl) _ (h.trans ((Path.Homotopic.refl q).hcomp hde))⟩

/-- **Pushing loops into an open set.**  If the space is covered by the open set `A` and disjoint
open simply connected sets meeting it in path-connected sets, the inclusion of `A` is onto on
fundamental groups. -/
theorem surjective_map_of_isOpen_cover {J : Type*} {A : Set X} {B : J → Set X} (hA : IsOpen A)
    (hB : ∀ j, IsOpen (B j)) (hd : Pairwise (Disjoint on B))
    (hcov : ∀ x, x ∈ A ∨ ∃ j, x ∈ B j) (hBs : ∀ j, IsSimplyConnected (B j))
    (hAB : ∀ j, IsPathConnected (A ∩ B j)) (a : A) :
    Function.Surjective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a) := by
  intro g
  induction g using Quotient.inductionOn with
  | _ γ =>
    obtain ⟨q, hq, hγq⟩ := exists_homotopic_forall_mem hA hB hd hcov hBs hAB a.2 a.2 γ
    refine ⟨fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)), ?_⟩
    exact (Path.Homotopic.Quotient.eq.2 hγq).symm

/-- An open set of a surface about a point contains an embedded plane centred at it. -/
theorem exists_plane_nhd {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {W : Set M} (hW : IsOpen W) {p : M}
    (hp : p ∈ W) : ∃ ι : ℂ → M, IsOpenEmbedding ι ∧ ι 0 = p ∧ range ι ⊆ W := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) p
  have hpe := mem_chart_source (EuclideanSpace ℝ (Fin 2)) p
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((e.isOpen_inter_preimage_symm hW).mem_nhds (show e p ∈ e.target ∩ e.symm ⁻¹' W from
      ⟨e.map_source hpe, show e.symm (e p) ∈ W by rwa [e.left_inv hpe]⟩))
  let j : OpenPartialHomeomorph ℂ M :=
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph.trans
      (OpenPartialHomeomorph.univBall (e p) ε)).trans e.symm
  have hsrc : j.source = univ := by
    refine eq_univ_of_forall fun z => ⟨⟨trivial, by simp⟩, (hball ?_).1⟩
    rw [← OpenPartialHomeomorph.univBall_target _ hε]
    exact (OpenPartialHomeomorph.univBall (e p) ε).map_source (by simp)
  refine ⟨j, j.isOpenEmbedding hsrc, ?_, ?_⟩
  · simp [j, e.left_inv hpe]
  · rintro _ ⟨z, rfl⟩
    refine (hball ?_).2
    rw [← OpenPartialHomeomorph.univBall_target _ hε]
    exact (OpenPartialHomeomorph.univBall (e p) ε).map_source (by simp)

/-- **Removing finitely many points from a surface is onto on fundamental groups.** -/
theorem surjective_map_inclusion_compl_finite {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {U U₁ : Set M} (hU : U ⊆ U₁) (hU₁ : IsOpen U₁)
    (hfin : (U₁ \ U).Finite) (x : U) :
    Function.Surjective (map (ContinuousMap.inclusion hU) x) := by
  obtain ⟨N, hN, hNd⟩ := hfin.t2_separation
  have hex : ∀ p : ↥(U₁ \ U), ∃ ι : ℂ → M, IsOpenEmbedding ι ∧ ι 0 = p ∧
      range ι ⊆ (U₁ ∩ N p) ∩ ((U₁ \ U) \ {(p : M)})ᶜ := fun p =>
    exists_plane_nhd ((hU₁.inter (hN p).2).inter (hfin.subset sdiff_subset).isClosed.isOpen_compl)
      ⟨⟨p.2.1, (hN p).1⟩, fun h => h.2 rfl⟩
  choose ι hι hι0 hιr using hex
  set A : Set ↥U₁ := Subtype.val ⁻¹' U with hAdef
  have hval : IsEmbedding (Subtype.val : ↥U₁ → M) := IsEmbedding.subtypeVal
  have himg : ∀ {S : Set M}, S ⊆ U₁ → Subtype.val '' (Subtype.val ⁻¹' S : Set ↥U₁) = S :=
    fun hS => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hS]
  have hA : IsOpen A := by
    rw [hAdef, ← show Subtype.val ⁻¹' (U₁ \ U)ᶜ = (Subtype.val ⁻¹' U : Set ↥U₁) by
      ext y; simp]
    exact hfin.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hsub : ∀ p, range (ι p) ⊆ U₁ := fun p => (hιr p).trans fun y hy => hy.1.1
  have hmem : ∀ p z, ι p z ∈ U ↔ z ≠ 0 := fun p z => by
    constructor
    · rintro h rfl
      exact p.2.2 (hι0 p ▸ h)
    · intro hz
      by_contra h
      refine (hιr p (mem_range_self z)).2 ⟨⟨hsub p (mem_range_self z), h⟩, fun he => hz ?_⟩
      exact (hι p).injective ((mem_singleton_iff.1 he).trans (hι0 p).symm)
  have hsurj := surjective_map_of_isOpen_cover (X := ↥U₁) (A := A)
    (B := fun p => Subtype.val ⁻¹' range (ι p)) hA
    (fun p => (hι p).isOpen_range.preimage continuous_subtype_val)
    (fun p q hpq => Disjoint.preimage _ <| Disjoint.mono (fun y hy => (hιr p hy).1.2)
      (fun y hy => (hιr q hy).1.2) (hNd p.2 q.2 (Subtype.val_injective.ne hpq)))
    (fun y => or_iff_not_imp_left.2 fun hy => ⟨⟨y.1, y.2, hy⟩, ⟨0, hι0 _⟩⟩)
    (fun p => by
      rw [← hval.isSimplyConnected_image, himg (hsub p), ← image_univ,
        (hι p).isEmbedding.isSimplyConnected_image]
      have : ContractibleSpace (univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
      exact SimplyConnectedSpace.ofContractible _)
    (fun p => by
      rw [hAdef, ← preimage_inter, hval.toIsInducing.isPathConnected_iff,
        himg (inter_subset_right.trans (hsub p))]
      have : U ∩ range (ι p) = ι p '' {0}ᶜ := by
        ext y
        constructor
        · rintro ⟨hy, z, rfl⟩
          exact mem_image_of_mem _ ((hmem p z).1 hy)
        · rintro ⟨z, hz, rfl⟩
          exact ⟨(hmem p z).2 hz, mem_range_self z⟩
      rw [this]
      exact (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) 0).image (hι p).continuous)
    ⟨⟨x.1, hU x.2⟩, x.2⟩
  intro g
  obtain ⟨g', hg'⟩ := hsurj g
  refine ⟨map (⟨fun a : A => (⟨a.1.1, a.2⟩ : U), by fun_prop⟩ : C(A, U)) _ g', ?_⟩
  subst hg'
  induction g' using Quotient.inductionOn with
  | _ l => rfl

end FundamentalGroup
