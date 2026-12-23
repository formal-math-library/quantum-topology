/-
Singular cycles of smooth retracts are homologous to smooth cycles.
-/
import Canon.Lemmas.SingularHomology.DoubledPrism
import Canon.Lemmas.SingularHomology.SmallChainMap
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Mathlib.Analysis.Convex.Combination

/-!
# Smooth and singular cycles

Let a manifold `M` be a smooth retract of an open set `U` of a normed space `V`, by `ι` and `r`.
A singular simplex whose image has its convex hull in `U` is moved to `r` of the affine simplex on
its vertices, by a straight homotopy that is smooth when the simplex is.  So every singular cycle
is homologous to a smooth one, and a smooth cycle that bounds a singular chain bounds a smooth one.

## Main results

* `Manifold.exists_smooth_cycle_of_retraction`: a smooth cycle in each homology class.
* `Manifold.exists_chainBoundary_eq_of_retraction`: a smooth cycle that bounds bounds smoothly.
-/

open scoped Manifold ContDiff Topology
open SingularSubdivision Finsupp

universe u

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {n k : ℕ}

variable (I M) in
/-- The smooth maps among the continuous maps of a standard simplex. -/
def smoothMaps (k : ℕ) : Set C(Splx k, M) := {σ | IsSmoothOnSimplex I M k σ}

/-- A smooth simplex composed with an affine map of simplices is smooth. -/
theorem comp_affine_mem_smoothMaps {σ : C(Splx n, M)} (hσ : σ ∈ smoothMaps I M n)
    (w : Fin (k + 1) → Splx n) : σ.comp (SingularSubdivision.affine w) ∈ smoothMaps I M k := by
  obtain ⟨U, g, hU, hsub, hg, hσ⟩ := hσ
  have hL : ContDiff ℝ ∞ fun x : Fin (k + 1) → ℝ => fun l => ∑ i, x i * (w i : Fin (n + 1) → ℝ) l :=
    contDiff_pi.2 fun l => ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const
  exact ⟨_, g ∘ _, hU.preimage hL.continuous, fun x hx => hsub (affine_mem w ⟨x, hx⟩),
    hg.comp hL.contMDiff.contMDiffOn fun _ h => h, fun x => hσ (SingularSubdivision.affine w x)⟩

/-- A smooth singular chain as a chain of continuous maps. -/
def toSChain (k : ℕ) : (SmoothSimplex I M k →₀ ℤ) →ₗ[ℤ] SChain M k :=
  Finsupp.lmapDomain ℤ ℤ fun σ => ⟨σ.1, σ.continuous⟩

/-- Different smooth chains are different chains of continuous maps. -/
theorem toSChain_injective : Function.Injective (toSChain (I := I) (M := M) k) :=
  Finsupp.mapDomain_injective fun _ _ h =>
    Subtype.ext (congrArg (fun f : C(Splx k, M) => (f : Splx k → M)) h)

/-- A chain of smooth maps comes from a smooth chain. -/
theorem exists_toSChain_eq {c : SChain M k} (hc : c ∈ supported ℤ ℤ (smoothMaps I M k)) :
    ∃ d, toSChain (I := I) k d = c := by
  classical
  rw [Finsupp.mem_supported] at hc
  rw [← c.sum_single]
  refine ⟨∑ σ ∈ c.support.attach, single ⟨σ.1, hc σ.2⟩ (c σ.1), ?_⟩
  rw [Finsupp.sum, map_sum, ← Finset.sum_attach c.support]
  exact Finset.sum_congr rfl fun σ _ => Finsupp.mapDomain_single

/-- A smooth chain is a chain of smooth maps. -/
theorem toSChain_mem (d : SmoothSimplex I M k →₀ ℤ) :
    toSChain k d ∈ supported ℤ ℤ (smoothMaps I M k) := by
  classical
  intro τ hτ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  exact σ.2

/-- The boundaries correspond. -/
theorem sbdry_toSChain [IsManifold I ∞ M] (d : SmoothSimplex I M (k + 1) →₀ ℤ) :
    sbdry M k (toSChain (k + 1) d) = toSChain k (chainBoundary k d) := by
  suffices h : sbdry M k ∘ₗ toSChain (I := I) (k + 1) = toSChain k ∘ₗ chainBoundary k from
    LinearMap.congr_fun h d
  refine Finsupp.lhom_ext fun σ a => ?_
  rw [← Finsupp.smul_single_one σ a, map_smul, map_smul]
  refine congrArg (a • ·) ?_
  simp only [LinearMap.comp_apply, chainBoundary_single, map_sum, map_smul]
  rw [show toSChain (I := I) (k + 1) (single σ 1) = single ⟨σ.1, σ.continuous⟩ 1 from
    Finsupp.mapDomain_single, sbdry_single]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  rw [show toSChain (I := I) k (single (σ.comap i.succAbove) 1) =
    single ⟨(σ.comap i.succAbove).1, (σ.comap i.succAbove).continuous⟩ 1 from
      Finsupp.mapDomain_single]
  rfl

/-- A linear map sends chains of smooth maps to chains of smooth maps when it does so for
simplices. -/
theorem map_mem_supported {m : ℕ} (f : SChain M n →ₗ[ℤ] SChain M m)
    (hf : ∀ σ ∈ smoothMaps I M n, f (single σ 1) ∈ supported ℤ ℤ (smoothMaps I M m))
    {c : SChain M n} (hc : c ∈ supported ℤ ℤ (smoothMaps I M n)) :
    f c ∈ supported ℤ ℤ (smoothMaps I M m) := by
  rw [Finsupp.supported_eq_span_single] at hc
  refine (Submodule.span_le (p := (supported ℤ ℤ (smoothMaps I M m)).comap f)).2 ?_ hc
  rintro _ ⟨σ, hσ, rfl⟩
  exact hf σ hσ

/-- The image of a chain of tuples under a smooth map consists of smooth maps. -/
theorem real_mem_supported {σ : C(Splx n, M)} (hσ : σ ∈ smoothMaps I M n)
    (c : TupleComplex.Chain (Splx n) (k + 1)) :
    real σ k c ∈ supported ℤ ℤ (smoothMaps I M k) := by
  classical
  intro τ hτ
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  exact comp_affine_mem_smoothMaps hσ w

/-- The operator of the small simplices theorem keeps smooth chains. -/
theorem hop_mem_supported (𝒰 : Set (Set M)) {c : SChain M n}
    (hc : c ∈ supported ℤ ℤ (smoothMaps I M n)) :
    hop 𝒰 n c ∈ supported ℤ ℤ (smoothMaps I M (n + 1)) := by
  refine map_mem_supported _ (fun σ hσ => ?_) hc
  rw [hop_single, Dsum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Sd_iterate_single, Th_real]
  exact real_mem_supported hσ _

section Straight

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : M → V} {U : Set V}

variable (n) in
/-- The map of `Δ^{2n+1}` to `Δⁿ` that folds the two halves of the vertices. -/
def collapse : C(Splx (n + 1 + n), Splx n) :=
  SingularSubdivision.affine fun l =>
    vertices n (Sum.elim id id ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l))

variable (n) in
/-- The weight of the second half of the vertices. -/
def secondWeight (x : Fin (n + 1 + n + 1) → ℝ) : ℝ :=
  ∑ l, x l * Sum.elim (fun _ : Fin (n + 1) => (0 : ℝ)) (fun _ : Fin (n + 1) => 1)
    ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l)

/-- The weight of the second half on an affine image. -/
theorem secondWeight_affine (w : Fin (k + 1) → Splx (n + 1 + n)) (t : Splx k) :
    secondWeight n (SingularSubdivision.affine w t) = ∑ i, t i * secondWeight n (w i) := by
  simp only [secondWeight, affine_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The weight of the second half at a doubled vertex. -/
theorem secondWeight_doubledVertex (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    secondWeight n (doubledVertex n x) = Sum.elim (fun _ => 0) (fun _ => 1) x := by
  simp [secondWeight, doubledVertex, vertices, Pi.single_apply]

/-- The folding at a doubled vertex. -/
theorem collapse_doubledVertex (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    collapse n (doubledVertex n x) = vertices n (Sum.elim id id x) := by
  simp only [collapse, doubledVertex, vertices, affine_vertex]
  rw [Equiv.symm_apply_apply]

/-- The folding on an affine image of doubled vertices. -/
theorem collapse_affine (w : Fin (k + 1) → Fin (n + 1) ⊕ Fin (n + 1)) (t : Splx k) :
    collapse n (SingularSubdivision.affine (doubledVertex n ∘ w) t) =
      SingularSubdivision.affine (vertices n ∘ Sum.elim id id ∘ w) t := by
  rw [show collapse n (SingularSubdivision.affine (doubledVertex n ∘ w) t) =
    SingularSubdivision.affine (fun i => collapse n ((doubledVertex n ∘ w) i)) t from
    affine_affine _ _ _]
  simp only [Function.comp_apply, collapse_doubledVertex]
  rfl

variable (ι) in
/-- The straight homotopy, in `V`, from a simplex to the affine simplex on its vertices, read on
the doubled simplex. -/
def straightValue (σ : C(Splx n, M)) (x : Splx (n + 1 + n)) : V :=
  (1 - secondWeight n x) • ι (σ (collapse n x)) +
    secondWeight n x • ∑ i, collapse n x i • ι (σ (vertices n i))

open Classical in
/-- The straight homotopy moved into `M` by `r`, or a constant when it leaves `U`. -/
def straight (hι : Continuous ι) (r : V → M) (hr : ContinuousOn r U) (n : ℕ) (σ : C(Splx n, M)) :
    C(Splx (n + 1 + n), M) :=
  if h : ∀ x, straightValue ι σ x ∈ U then
    ⟨fun x => r (straightValue ι σ x), hr.comp_continuous (by
      have hl : Continuous fun x : Splx (n + 1 + n) => secondWeight n x :=
        continuous_finsetSum _ fun l _ =>
          ((continuous_apply l).comp continuous_subtype_val).mul continuous_const
      exact ((continuous_const.sub hl).smul
          (hι.comp (σ.continuous.comp (collapse n).continuous))).add
        (hl.smul (continuous_finsetSum _ fun i _ =>
          (((continuous_apply i).comp (continuous_subtype_val.comp (collapse n).continuous))).smul
            continuous_const))) h⟩
  else ContinuousMap.const _ (σ (vertices n 0))

variable {hι : Continuous ι} {r : V → M} {hr : ContinuousOn r U}

/-- A simplex whose image has its convex hull in `U` stays in `U` along the straight homotopy. -/
theorem straightValue_mem {σ : C(Splx n, M)} {S : Set M} (hS : convexHull ℝ (ι '' S) ⊆ U)
    (hσ : Set.range σ ⊆ S) (x : Splx (n + 1 + n)) : straightValue ι σ x ∈ U := by
  refine hS ((convex_convexHull ℝ _) ?_ ?_ ?_ ?_ (sub_add_cancel _ _))
  · exact subset_convexHull ℝ _ ⟨_, hσ ⟨_, rfl⟩, rfl⟩
  · exact (convex_convexHull ℝ _).sum_mem (fun i _ => (collapse n x).2.1 i) (collapse n x).2.2
      fun i _ => subset_convexHull ℝ _ ⟨_, hσ ⟨_, rfl⟩, rfl⟩
  · rw [sub_nonneg]
    calc secondWeight n x ≤ ∑ l, x l := Finset.sum_le_sum fun l _ => by
          refine mul_le_of_le_one_right (x.2.1 l) ?_
          cases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l <;> simp
      _ = 1 := x.2.2
  · refine Finset.sum_nonneg fun l _ => mul_nonneg (x.2.1 l) ?_
    cases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l <;> simp

/-- The weight of the second half on a doubled face. -/
theorem secondWeight_doubledFace (i : Fin (n + 2)) (x : Splx (n + 1 + n)) :
    secondWeight (n + 1) (doubledFace n i x) = secondWeight n x := by
  show secondWeight (n + 1) (SingularSubdivision.affine _ x) = _
  rw [secondWeight_affine]
  refine Finset.sum_congr rfl fun l _ => congrArg (x l * ·) ?_
  rw [secondWeight_doubledVertex]
  cases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l <;> rfl

/-- The folding of a doubled face is the face of the folding. -/
theorem collapse_doubledFace (i : Fin (n + 2)) (x : Splx (n + 1 + n)) :
    collapse (n + 1) (doubledFace n i x) = face n i (collapse n x) := by
  show collapse (n + 1) (SingularSubdivision.affine (doubledVertex (n + 1) ∘ fun l =>
    Sum.map i.succAbove i.succAbove ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l)) x) = _
  rw [collapse_affine, face_eq_affine]
  simp only [collapse, affine_affine]
  refine congrArg (fun v => SingularSubdivision.affine v x) (funext fun l => ?_)
  simp only [Function.comp_apply, vertices, affine_vertex]
  cases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l <;> rfl

/-- The straight homotopy of a face is that of the simplex on the doubled face. -/
theorem straightValue_face (σ : C(Splx (n + 1), M)) (i : Fin (n + 2))
    (x : Splx (n + 1 + n)) :
    straightValue ι σ (doubledFace n i x) = straightValue ι (σ.comp (face n i)) x := by
  simp only [straightValue, secondWeight_doubledFace, collapse_doubledFace,
    ContinuousMap.comp_apply]
  congr 2
  have hv : ∀ j, face n i (vertices n j) = vertices (n + 1) (i.succAbove j) := fun j => by
    rw [face_eq_affine]; exact affine_vertex _ _
  simp only [hv]
  rw [face_eq_affine]
  simp only [affine_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [vertices, Pi.single_apply]

/-- The straight homotopy starts at the simplex. -/
theorem straightValue_inl (σ : C(Splx n, M)) (t : Splx n) :
    straightValue ι σ (SingularSubdivision.affine (doubledVertex n ∘ Sum.inl) t) = ι (σ t) := by
  simp only [straightValue, secondWeight_affine, Function.comp_apply, secondWeight_doubledVertex,
    Sum.elim_inl, mul_zero, Finset.sum_const_zero, sub_zero, one_smul, zero_smul, add_zero,
    collapse_affine]
  exact congrArg (fun x => ι (σ x)) (affine_vertices t)

/-- The straight homotopy ends at the affine simplex on the vertices. -/
theorem straightValue_inr (σ : C(Splx n, M)) (t : Splx n) :
    straightValue ι σ (SingularSubdivision.affine (doubledVertex n ∘ Sum.inr) t) =
      ∑ i, t i • ι (σ (vertices n i)) := by
  have ht : ∑ i, t i = 1 := t.2.2
  simp only [straightValue, secondWeight_affine, Function.comp_apply, secondWeight_doubledVertex,
    Sum.elim_inr, mul_one, ht, sub_self, zero_smul, one_smul, zero_add, collapse_affine]
  refine congrArg (fun x : Splx n => ∑ i, x i • ι (σ (vertices n i))) ?_
  exact affine_vertices t

/-- The ends of the straight homotopy are smooth. -/
theorem straight_inr_mem (hU : IsOpen U) (hr' : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) (σ : C(Splx n, M)) :
    (straight hι r hr n σ).comp (SingularSubdivision.affine (doubledVertex n ∘ Sum.inr)) ∈
      smoothMaps I M n := by
  unfold straight
  split_ifs with h
  · have hL : ContDiff ℝ ∞ fun x : Fin (n + 1) → ℝ => ∑ i, x i • ι (σ (vertices n i)) :=
      ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const
    refine ⟨_, r ∘ _, hU.preimage hL.continuous, fun x hx => ?_,
      hr'.comp hL.contMDiff.contMDiffOn fun _ h => h, fun x => ?_⟩
    · have hx' := h (SingularSubdivision.affine (doubledVertex n ∘ Sum.inr) ⟨x, hx⟩)
      rw [straightValue_inr] at hx'
      exact hx'
    · exact congrArg r (straightValue_inr σ x).symm
  · exact ⟨_, fun _ => σ (vertices n 0), isOpen_univ, Set.subset_univ _, contMDiffOn_const,
      fun _ => rfl⟩

/-- The straight homotopy of a smooth simplex is smooth. -/
theorem straight_mem (hι' : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr' : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) {σ : C(Splx n, M)} (hσ : σ ∈ smoothMaps I M n) :
    straight hι r hr n σ ∈ smoothMaps I M (n + 1 + n) := by
  unfold straight
  split_ifs with h
  · obtain ⟨W, g, hW, hWsub, hg, hσg⟩ := hσ
    let a : (Fin (n + 1 + n + 1) → ℝ) → Fin (n + 1) → ℝ := fun x l => ∑ m, x m *
      (vertices n (Sum.elim id id ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm m)) :
        Fin (n + 1) → ℝ) l
    have ha : ContDiff ℝ ∞ a :=
      contDiff_pi.2 fun l => ContDiff.sum fun m _ => (contDiff_apply ℝ ℝ m).mul contDiff_const
    have hl : ContDiff ℝ ∞ (secondWeight n) :=
      ContDiff.sum fun m _ => (contDiff_apply ℝ ℝ m).mul contDiff_const
    let G : (Fin (n + 1 + n + 1) → ℝ) → V := fun x => (1 - secondWeight n x) • ι (g (a x)) +
      secondWeight n x • ∑ i, a x i • ι (σ (vertices n i))
    have hG : ContMDiffOn 𝓘(ℝ, Fin (n + 1 + n + 1) → ℝ) 𝓘(ℝ, V) ∞ G (a ⁻¹' W) := by
      refine ContMDiffOn.add ((contDiff_const.sub hl).contMDiff.contMDiffOn.smul
        (hι'.comp_contMDiffOn (hg.comp ha.contMDiff.contMDiffOn fun _ h => h))) ?_
      exact (hl.smul (ContDiff.sum fun i _ =>
        ((contDiff_apply ℝ ℝ i).comp ha).smul contDiff_const)).contMDiff.contMDiffOn
    have hGeq : ∀ x : Splx (n + 1 + n), G x = straightValue ι σ x := by
      intro x
      have hax : g (a x) = σ (collapse n x) := hσg (collapse n x)
      simp only [G, straightValue, hax]
      rfl
    refine ⟨a ⁻¹' W ∩ G ⁻¹' U, r ∘ G,
      hG.continuousOn.isOpen_inter_preimage (hW.preimage ha.continuous) hU, fun x hx => ⟨?_, ?_⟩,
      hr'.comp (hG.mono Set.inter_subset_left) fun _ h => h.2, fun x => congrArg r (hGeq x)⟩
    · exact hWsub (collapse n ⟨x, hx⟩).2
    · have hx' := h ⟨x, hx⟩
      rw [← hGeq] at hx'
      exact hx'
  · exact ⟨_, fun _ => σ (vertices n 0), isOpen_univ, Set.subset_univ _, contMDiffOn_const,
      fun _ => rfl⟩

/-- The family of subsets of `M` with convex hull in `U`. -/
theorem iUnion_interior_hull (hι : Continuous ι) (hU : IsOpen U) (hmem : ∀ x, ι x ∈ U) :
    ⋃ S ∈ {S : Set M | convexHull ℝ (ι '' S) ⊆ U}, interior S = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU (ι x) (hmem x)
  refine Set.mem_biUnion (x := ι ⁻¹' Metric.ball (ι x) ε) ?_ ?_
  · exact (convexHull_min (Set.image_preimage_subset _ _) (convex_ball _ _)).trans hball
  · rw [(Metric.isOpen_ball.preimage hι).interior_eq]
    exact Metric.mem_ball_self hε

/-- Small simplices satisfy the conditions of the chain homotopy. -/
theorem sbdry_prismChain_straight (hrι : ∀ x, r (ι x) = x) {c : SChain M (n + 1)}
    (hc : SmallSupp {S : Set M | convexHull ℝ (ι '' S) ⊆ U} c) :
    sbdry M (n + 1) (prismChain (straight hι r hr) (n + 1) c) +
        prismChain (straight hι r hr) n (sbdry M n c) =
      moveChain (straight hι r hr) (n + 1) c - c := by
  refine sbdry_prismChain n fun σ hσ => ?_
  obtain ⟨S, hS, hσS⟩ := hc σ hσ
  have h := straightValue_mem hS hσS
  refine ⟨?_, fun i => ?_⟩
  · refine ContinuousMap.ext fun t => ?_
    simp only [straight, dif_pos h, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      straightValue_inl, hrι]
  · have hf : ∀ x, straightValue ι (σ.comp (face n i)) x ∈ U := fun x => by
      rw [← straightValue_face]
      exact h _
    refine ContinuousMap.ext fun x => ?_
    simp only [straight, dif_pos h, dif_pos hf, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      straightValue_face]

/-- The moved chain is smooth. -/
theorem moveChain_straight_mem (hU : IsOpen U) (hr' : ContMDiffOn 𝓘(ℝ, V) I ∞ r U)
    (c : SChain M n) :
    moveChain (straight hι r hr) n c ∈ supported ℤ ℤ (smoothMaps I M n) := by
  rw [moveChain, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported ℤ 1 (straight_inr_mem hU hr' σ)

end Straight

variable [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : M → V}
  {U : Set V} {r : V → M}

/-- Every singular cycle of positive degree of a smooth retract is homologous to a smooth one. -/
theorem exists_smooth_cycle_of_retraction (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x)
    {z : SChain M (n + 1)} (hz : sbdry M n z = 0) :
    ∃ c : SmoothSimplex I M (n + 1) →₀ ℤ, chainBoundary n c = 0 ∧
      ∃ w, sbdry M (n + 1) w = toSChain (n + 1) c - z := by
  have h𝒰 := iUnion_interior_hull hι.continuous hU hmem
  let K := straight hι.continuous r hr.continuousOn
  let D := hop {S : Set M | convexHull ℝ (ι '' S) ⊆ U}
  set z₁ := z - sbdry M (n + 1) (D (n + 1) z) with hz₁
  have hsmall : SmallSupp {S : Set M | convexHull ℝ (ι '' S) ⊆ U} z₁ := by
    have h := smallSupp_sub_hop h𝒰 z
    rwa [hz, map_zero, sub_zero] at h
  have hb : sbdry M n z₁ = 0 := by
    rw [hz₁, map_sub (sbdry M n), hz, sbdry_sbdry, sub_zero]
  obtain ⟨c, hc⟩ := exists_toSChain_eq
    (moveChain_straight_mem (hι := hι.continuous) (hr := hr.continuousOn) hU hr z₁)
  have he := sbdry_prismChain_straight (hι := hι.continuous) (hr := hr.continuousOn) hrι hsmall
  rw [hb, map_zero, add_zero, ← hc] at he
  refine ⟨c, toSChain_injective ?_, prismChain K (n + 1) z₁ - D (n + 1) z, ?_⟩
  · rw [← sbdry_toSChain, map_zero]
    have h := congrArg (sbdry M n) he
    rw [map_sub (sbdry M n), hb, sub_zero, sbdry_sbdry] at h
    exact h.symm
  · rw [map_sub (sbdry M (n + 1)), he, hz₁]
    abel

/-- A smooth cycle of positive degree of a smooth retract that bounds a singular chain bounds a
smooth chain. -/
theorem exists_chainBoundary_eq_of_retraction (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x)
    {c : SmoothSimplex I M (n + 1) →₀ ℤ} {w : SChain M (n + 2)}
    (hw : sbdry M (n + 1) w = toSChain (n + 1) c) :
    ∃ v : SmoothSimplex I M (n + 2) →₀ ℤ, chainBoundary (n + 1) v = c := by
  have h𝒰 := iUnion_interior_hull hι.continuous hU hmem
  let K := straight hι.continuous r hr.continuousOn
  let D := hop {S : Set M | convexHull ℝ (ι '' S) ⊆ U}
  set z := toSChain (n + 1) c with hzdef
  have hz : sbdry M n z = 0 := by rw [← hw, sbdry_sbdry]
  let z₁ := z - sbdry M (n + 1) (D (n + 1) z)
  let w₁ := w - sbdry M (n + 2) (D (n + 2) w) - D (n + 1) z
  have hz₁ : SmallSupp {S : Set M | convexHull ℝ (ι '' S) ⊆ U} z₁ := by
    have h := smallSupp_sub_hop h𝒰 z
    rwa [hz, map_zero, sub_zero] at h
  have hw₁ : SmallSupp {S : Set M | convexHull ℝ (ι '' S) ⊆ U} w₁ := by
    have h := smallSupp_sub_hop h𝒰 w
    rwa [hw] at h
  have hbw : sbdry M (n + 1) w₁ = z₁ := by
    show sbdry M (n + 1) (w - _ - _) = _
    rw [map_sub, map_sub, hw, sbdry_sbdry, sub_zero]
  have e₁ := sbdry_prismChain_straight (hι := hι.continuous) (hr := hr.continuousOn) hrι hw₁
  rw [hbw] at e₁
  have h := congrArg (sbdry M (n + 1)) e₁
  rw [map_add, sbdry_sbdry, zero_add] at h
  erw [map_sub (sbdry M (n + 1)) (moveChain K (n + 2) w₁) w₁] at h
  rw [hbw] at h
  have hmem₁ : D (n + 1) z - prismChain K (n + 1) z₁ +
      moveChain K (n + 2) w₁ ∈ supported ℤ ℤ (smoothMaps I M (n + 2)) := by
    refine Submodule.add_mem _ (Submodule.sub_mem _ (hop_mem_supported _ (toSChain_mem c)) ?_)
      (moveChain_straight_mem (hι := hι.continuous) (hr := hr.continuousOn) hU hr w₁)
    have hz₁' : z₁ ∈ supported ℤ ℤ (smoothMaps I M (n + 1)) := by
      refine Submodule.sub_mem _ (toSChain_mem c) ?_
      obtain ⟨d, hd⟩ := exists_toSChain_eq (hop_mem_supported
        {S : Set M | convexHull ℝ (ι '' S) ⊆ U} (toSChain_mem c))
      rw [show D (n + 1) z = _ from hd.symm, sbdry_toSChain]
      exact toSChain_mem _
    refine map_mem_supported _ (fun σ hσ => ?_) hz₁'
    simp only [prismChain, Finsupp.linearCombination_single, one_smul]
    exact real_mem_supported (straight_mem hι hU hr hσ) _
  obtain ⟨v, hv⟩ := exists_toSChain_eq hmem₁
  refine ⟨v, toSChain_injective ?_⟩
  rw [← sbdry_toSChain, hv, map_add, map_sub]
  have h' : sbdry M (n + 1) (moveChain K (n + 2) w₁) =
      sbdry M (n + 1) (prismChain K (n + 1) z₁) + z₁ := eq_add_of_sub_eq h.symm
  rw [h', ← hzdef]
  show _ - _ + (_ + (z - _)) = z
  abel

end Manifold
