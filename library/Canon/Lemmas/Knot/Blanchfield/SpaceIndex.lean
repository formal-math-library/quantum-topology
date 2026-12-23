/-
The intersection number in space of a closed curve and a chain bounded by another one.
-/
import Canon.Knot.LinkingNumber
import Canon.Knot.TripleProduct
import Canon.Lemmas.Knot.Blanchfield.CrossingCount
import Canon.Lemmas.Knot.PositiveSpaceChart
import Canon.Lemmas.Knot.RayCrossing
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# Intersection numbers in space are linking numbers

A map `ι` of a real normed space into the 3-sphere makes `Knot.crossingIndex` an intersection
number of chains of the space.  Cycles have intersection number zero, so the number of a 1-cycle
and a 2-chain depends on the boundary of the chain alone.  For `ℝ³`, with `ι` differentiable with
positive frames, the number of a closed curve `γ` and a chain bounded by a closed curve `β` is
the linking number of `γ` and `β`: as such a chain one takes the band swept by `β` as it is
pushed far away along a generic direction, and its meetings with `γ` are the points of `γ` on
the rays from `β` in this direction.

## Main results

* `Knot.crossingIndex_eq_zero_of_cycles`: cycles have intersection number zero.
* `Knot.crossingIndex_eq_of_boundary_eq`: the number depends on the boundary of the 2-chain.
* `Knot.crossingIndex_loopChain_eq_curveLinkingNumber`: it is the linking number.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology Filter
open scoped RealInnerProductSpace Topology

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- The chain of a curve lies on the curve. -/
theorem loopChain_mem_range (c : C(Circle, X)) :
    loopChain c ∈ singularChainsIn X (range c) 1 :=
  single_mem_singularChainsIn_of_forall_mem _
    (fun t => mem_range_self (f := c) (Circle.loopSimplex t)) 1

/-- The chain of a homotopy lies in its image. -/
theorem annulusChain_mem_range (G : C(unitInterval × Circle, X)) :
    annulusChain G ∈ singularChainsIn X (range G) 2 :=
  Submodule.sub_mem _
    (single_mem_singularChainsIn_of_forall_mem _
      (fun t => mem_range_self (f := G) (annulusLower t)) 1)
    (single_mem_singularChainsIn_of_forall_mem _
      (fun t => mem_range_self (f := G) (annulusUpper t)) 1)

/-- The constant triangle bounds the constant edge. -/
theorem singularChainBoundary_single_const_two (q : X) (m : ℤ) :
    singularChainBoundary X 2
        (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ q)) m) =
      Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ q)) m := by
  rw [singularChainBoundary_single_succ, Fin.sum_univ_three]
  have hδ : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of X)).δ i
      (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 3)) q)) =
      SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 2)) q) := fun i => rfl
  simp only [hδ]
  simp

/-- A contracted curve bounds the chain of its contraction and a constant triangle. -/
theorem singularChainBoundary_contraction (G : C(unitInterval × Circle, X)) (q : X)
    (c : C(Circle, X)) (h₀ : ∀ z, G (0, z) = q) (h₁ : ∀ z, G (1, z) = c z) :
    singularChainBoundary X 2 (annulusChain G +
        Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ q)) 1) = loopChain c := by
  have hc : loopChain (ContinuousMap.const Circle q) =
      Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ q)) (1 : ℤ) := rfl
  rw [map_add, singularChainBoundary_annulusChain G (ContinuousMap.const Circle q) c h₀ h₁,
    singularChainBoundary_single_const_two, hc, sub_add_cancel]

/-- In a normed space every 1-cycle bounds. -/
theorem exists_boundary_eq_of_normedSpace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {γ : singularChain V 1} (hγ : singularChainBoundary V 1 γ = 0) :
    ∃ Γ : singularChain V 2, singularChainBoundary V 2 Γ = γ := by
  let H : (ContinuousMap.const V (0 : V)).Homotopy (ContinuousMap.id V) :=
    { toFun := fun p => (p.1 : ℝ) • p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }
  obtain ⟨w, hw⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy H γ hγ
  obtain ⟨m, hm⟩ := exists_singularChainPush_const_eq (0 : V) 1 γ
  have hid : singularChainPush 1 (ContinuousMap.id V) γ = γ := by
    rw [singularChainPush, Finsupp.lmapDomain_apply, show singularSimplexMap 1
      (ContinuousMap.id V) = id from
        funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
  change singularChainBoundary V 2 w = singularChainPush 1 (ContinuousMap.id V) γ -
    singularChainPush 1 (ContinuousMap.const V 0) γ at hw
  rw [hid, hm, ← singularChainBoundary_single_const_two, eq_sub_iff_add_eq, ← map_add] at hw
  exact ⟨_, hw⟩

end AlgebraicTopology

namespace Knot

section Cycles

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (π : C(V, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hπ : IsLocallyInjective π)

/-- A 1-cycle and a 2-cycle of a normed space have intersection number zero. -/
theorem crossingIndex_eq_zero_of_cycles {γ : singularChain V 1} {z : singularChain V 2}
    (hγ : singularChainBoundary V 1 γ = 0) (hz : singularChainBoundary V 2 z = 0) :
    crossingIndex π hπ γ z = 0 := by
  obtain ⟨Γ, rfl⟩ := exists_boundary_eq_of_normedSpace hγ
  rw [crossingIndex_boundary_symm π hπ (by rw [hz]; exact (ChainsDisjoint.zero_left).symm), hz]
  exact crossingIndex_eq_zero_of_disjoint π hπ ChainsDisjoint.zero_left

/-- The intersection number of a 1-cycle and a 2-chain depends only on the boundary of the
2-chain, as long as the cycle misses it. -/
theorem crossingIndex_eq_of_boundary_eq {γ : singularChain V 1} {σ σ' : singularChain V 2}
    (hγ : singularChainBoundary V 1 γ = 0)
    (hσ : singularChainBoundary V 2 σ = singularChainBoundary V 2 σ')
    (h : ChainsDisjoint γ (singularChainBoundary V 2 σ')) :
    crossingIndex π hπ γ σ = crossingIndex π hπ γ σ' := by
  have h0 : ∀ c : singularChain V 2, ChainsDisjoint (singularChainBoundary V 1 γ) c :=
    fun c => by rw [hγ]; exact ChainsDisjoint.zero_left
  have hd : singularChainBoundary V 2 (σ - σ') = 0 := by rw [map_sub, hσ, sub_self]
  have h1 := crossingIndex_add_right π hπ (h0 (σ - σ'))
    (by rw [hd]; exact (ChainsDisjoint.zero_left).symm) (h0 σ') h
  rw [sub_add_cancel, crossingIndex_eq_zero_of_cycles π hπ hγ hd, zero_add] at h1
  exact h1

end Cycles

section Difference

variable {E : Type} [TopologicalSpace E] [T2Space E]
  (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hπ : IsLocallyInjective π)

/-- The intersection number of a 1-cycle with a difference of 2-chains. -/
theorem crossingIndex_sub_right {α : singularChain E 1} {c c' : singularChain E 2}
    (hα : singularChainBoundary E 1 α = 0)
    (h : ChainsDisjoint α (singularChainBoundary E 2 c))
    (h' : ChainsDisjoint α (singularChainBoundary E 2 c')) :
    crossingIndex π hπ α (c - c') = crossingIndex π hπ α c - crossingIndex π hπ α c' := by
  have h0 : ∀ d : singularChain E 2, ChainsDisjoint (singularChainBoundary E 1 α) d :=
    fun d => by rw [hα]; exact ChainsDisjoint.zero_left
  rw [show c - c' = c + (-1 : ℤ) • c' by simp [sub_eq_add_neg],
    crossingIndex_add_right π hπ (h0 c) h (h0 _) (by rw [map_zsmul]; exact h'.zsmul_right _),
    crossingIndex_zsmul_right π hπ (h0 c') h']
  ring

end Difference

variable {ι : C(EuclideanSpace ℝ (Fin 3), sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A closed curve started at the point of angle `a`. -/
def rotatedLoop {X : Type} [TopologicalSpace X] (a : ℝ) (c : C(Circle, X)) : C(Circle, X) :=
  c.comp ⟨fun z => Circle.exp a * z, by fun_prop⟩

/-- A turned curve at `exp u`. -/
theorem rotatedLoop_exp {X : Type} [TopologicalSpace X] (a u : ℝ) (c : C(Circle, X)) :
    rotatedLoop a c (Circle.exp u) = c (Circle.exp (a + u)) := by
  rw [Circle.exp_add]
  rfl

/-- The sign of a meeting of a curve with the band of a second curve pushed along `d`: the frame
is a positive multiple of the triple product of the two velocities and `d`. -/
theorem sign_crossingDet_eq_sign_tripleProduct
    {x : EuclideanSpace ℝ (Fin 3)} (A B d : EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 < T)
    (hpos : 0 < (Matrix.of ![(ι x : EuclideanSpace ℝ (Fin 4)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x (EuclideanSpace.single 1 1)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x
        (EuclideanSpace.single 2 1)).ofLp]).det) :
    SignType.sign (Matrix.of ![(ι x : EuclideanSpace ℝ (Fin 4)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x ((2 * Real.pi) • A)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x ((2 * Real.pi) • B)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x
        ((2 * Real.pi) • B + T • d)).ofLp]).det = SignType.sign (tripleProduct A B d) := by
  have h : tripleProduct ((2 * Real.pi) • A) ((2 * Real.pi) • B) ((2 * Real.pi) • B + T • d) =
      4 * Real.pi ^ 2 * T * tripleProduct A B d := by
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  rw [det_frame_eq_mul_tripleProduct (fun y => (ι y : EuclideanSpace ℝ (Fin 4))), h, sign_mul,
    sign_pos hpos, one_mul, sign_mul, sign_pos (by positivity), one_mul]

/-- The band swept by a closed curve that is pushed by `T • d`. -/
def pushedBandMap (β : C(Circle, EuclideanSpace ℝ (Fin 3))) (T : ℝ) (d : EuclideanSpace ℝ (Fin 3)) :
    C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun p => β p.2 + ((p.1 : ℝ) * T) • d, by fun_prop⟩

/-- **Reduction to the band.**  A 2-chain bounded by `β` is traded for the band swept by the
turned curve pushed beyond `γ`, and `γ` may be turned. -/
theorem crossingIndex_eq_neg_pushedBand (hι : IsLocallyInjective ι)
    (γ β : C(Circle, EuclideanSpace ℝ (Fin 3))) (hne : ∀ z w, γ z ≠ β w) (a b T : ℝ)
    (d : EuclideanSpace ℝ (Fin 3)) (M : ℝ)
    (hM : ∀ z, ⟪γ z, d⟫ ≤ M) (hfar : ∀ w, M < ⟪β w + T • d, d⟫)
    {σ : singularChain (EuclideanSpace ℝ (Fin 3)) 2}
    (hσ : singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 2 σ = loopChain β) :
    crossingIndex ι hι (loopChain γ) σ = -crossingIndex ι hι (loopChain (rotatedLoop a γ))
        (annulusChain (pushedBandMap (rotatedLoop b β) T d)) ∧
      ChainsDisjoint (loopChain (rotatedLoop a γ))
        (singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 2
        (annulusChain (pushedBandMap (rotatedLoop b β) T d))) := by
  set γa := rotatedLoop a γ
  set βb := rotatedLoop b β
  let Gγ : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => γ (Circle.exp ((p.1 : ℝ) * a) * p.2), by fun_prop⟩
  let Gβ : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => β (Circle.exp ((p.1 : ℝ) * b) * p.2), by fun_prop⟩
  set G := pushedBandMap βb T d with hG
  let far : C(Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => βb z + T • d, by fun_prop⟩
  let q : EuclideanSpace ℝ (Fin 3) := far 1
  let Gfar : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => (1 - (p.1 : ℝ)) • q + (p.1 : ℝ) • far p.2, by fun_prop⟩
  set W := annulusChain Gfar + Finsupp.single (SingularSimplex.ofMap
    (ContinuousMap.const (stdSimplex ℝ (Fin 3)) q)) (1 : ℤ)
  set A := annulusChain G
  have hbγ : singularChainBoundary _ 2 (annulusChain Gγ) = loopChain γa - loopChain γ :=
    singularChainBoundary_annulusChain Gγ γ γa (fun z => by simp [Gγ]) (fun z => by
      simp [Gγ, γa, rotatedLoop])
  have hbβ : singularChainBoundary _ 2 (annulusChain Gβ) = loopChain βb - loopChain β :=
    singularChainBoundary_annulusChain Gβ β βb (fun z => by simp [Gβ]) (fun z => by
      simp [Gβ, βb, rotatedLoop])
  have hbA : singularChainBoundary _ 2 A = loopChain far - loopChain βb :=
    singularChainBoundary_annulusChain G βb far
      (fun z => show βb z + ((0 : ℝ) * T) • d = βb z by simp)
      (fun z => show βb z + ((1 : ℝ) * T) • d = βb z + T • d by rw [one_mul])
  have hbW : singularChainBoundary _ 2 W = loopChain far :=
    singularChainBoundary_contraction Gfar q far (fun z => by simp [Gfar]) (fun z => by
      simp [Gfar])
  -- where they lie
  set Sγ := range γ
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {x | M < ⟪x, d⟫}
  set Sβ := range β ∪ U
  have hfarU : ∀ z, far z ∈ U := fun z => hfar (Circle.exp b * z)
  have hU : Disjoint Sγ U := Set.disjoint_left.2 fun x ⟨z, hz⟩ hx => by
    have h1 := hM z
    rw [hz] at h1
    exact absurd hx (not_lt.2 h1)
  have hγS : Disjoint Sγ (range β) := Set.disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ =>
    hne z w (hz.trans hw.symm)
  have hγβ : Disjoint Sγ Sβ := Disjoint.union_right hγS hU
  have mem1 : ∀ c : C(Circle, EuclideanSpace ℝ (Fin 3)), ∀ S, (∀ z, c z ∈ S) →
      loopChain c ∈ singularChainsIn _ S 1 := fun c S h =>
    singularChainsIn_mono (range_subset_iff.2 h) 1 (loopChain_mem_range c)
  have mγ : loopChain γ ∈ singularChainsIn _ Sγ 1 := mem1 _ _ fun z => mem_range_self z
  have mγa : loopChain γa ∈ singularChainsIn _ Sγ 1 := mem1 _ _ fun z => mem_range_self _
  have mβ : loopChain β ∈ singularChainsIn _ Sβ 1 := mem1 _ _ fun z => .inl (mem_range_self z)
  have mβb : loopChain βb ∈ singularChainsIn _ Sβ 1 :=
    mem1 _ _ fun z => .inl (mem_range_self _)
  have mfar : loopChain far ∈ singularChainsIn _ Sβ 1 := mem1 _ _ fun z => .inr (hfarU z)
  have mGγ : annulusChain Gγ ∈ singularChainsIn _ Sγ 2 :=
    singularChainsIn_mono (range_subset_iff.2 fun _ => mem_range_self _) 2
      (annulusChain_mem_range Gγ)
  have mGβ : annulusChain Gβ ∈ singularChainsIn _ Sβ 2 :=
    singularChainsIn_mono (range_subset_iff.2 fun p =>
      .inl (mem_range_self (f := β) (Circle.exp ((p.1 : ℝ) * b) * p.2))) 2
      (annulusChain_mem_range Gβ)
  have mW : W ∈ singularChainsIn _ Sβ 2 := by
    refine Submodule.add_mem _ (singularChainsIn_mono (range_subset_iff.2 fun p => .inr ?_) 2
      (annulusChain_mem_range Gfar))
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => .inr ?_) 1)
    · show M < ⟪(1 - (p.1 : ℝ)) • q + (p.1 : ℝ) • far p.2, d⟫
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 : M < ⟪q, d⟫ := hfarU 1
      have h2 : M < ⟪far p.2, d⟫ := hfarU p.2
      have e : M = (1 - (p.1 : ℝ)) * M + (p.1 : ℝ) * M := by ring
      rcases eq_or_lt_of_le p.1.2.1 with h | h
      · rw [← h]; simpa using h1
      · nlinarith [mul_lt_mul_of_pos_left h2 h,
          mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 p.1.2.2)]
    · exact hfarU 1
  have cγ0 : singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 1 (loopChain γ) = 0 :=
    singularChainBoundary_loopChain γ
  have cγa0 : singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 1 (loopChain γa) = 0 :=
    singularChainBoundary_loopChain γa
  have dis1 : ∀ {x : singularChain (EuclideanSpace ℝ (Fin 3)) 1}
      {y : singularChain (EuclideanSpace ℝ (Fin 3)) 1},
      x ∈ singularChainsIn _ Sγ 1 → y ∈ singularChainsIn _ Sβ 1 → ChainsDisjoint x y :=
    fun hx hy => ChainsDisjoint.of_mem hx hy hγβ
  -- the chain may be turned and replaced by the band
  have e1 : crossingIndex ι hι (loopChain γ) σ = -crossingIndex ι hι (loopChain γ) A := by
    have h1 : crossingIndex ι hι (loopChain γ) (σ + annulusChain Gβ) =
        crossingIndex ι hι (loopChain γ) σ := by
      rw [crossingIndex_add_right ι hι (by rw [cγ0]; exact ChainsDisjoint.zero_left)
        (by rw [hσ]; exact dis1 mγ mβ) (by rw [cγ0]; exact ChainsDisjoint.zero_left)
        (by rw [hbβ]; exact dis1 mγ (Submodule.sub_mem _ mβb mβ)),
        crossingIndex_eq_zero_of_disjoint ι hι (ChainsDisjoint.of_mem mγ mGβ hγβ), add_zero]
    have h2 : singularChainBoundary _ 2 (σ + annulusChain Gβ) =
        singularChainBoundary _ 2 (W - A) := by
      rw [map_add, map_sub, hσ, hbβ, hbW, hbA]
      abel
    rw [← h1, crossingIndex_eq_of_boundary_eq ι hι cγ0 h2
      (by rw [map_sub, hbW, hbA]
          exact dis1 mγ (Submodule.sub_mem _ mfar (Submodule.sub_mem _ mfar mβb))),
      crossingIndex_sub_right ι hι cγ0 (by rw [hbW]; exact dis1 mγ mfar)
        (by rw [hbA]; exact dis1 mγ (Submodule.sub_mem _ mfar mβb)),
      crossingIndex_eq_zero_of_disjoint ι hι (ChainsDisjoint.of_mem mγ mW hγβ), zero_sub]
  have e2 : crossingIndex ι hι (loopChain γa) A = crossingIndex ι hι (loopChain γ) A := by
    have hdA : ∀ {x : singularChain (EuclideanSpace ℝ (Fin 3)) 1},
        x ∈ singularChainsIn _ Sγ 1 →
          ChainsDisjoint x (singularChainBoundary _ 2 A) := fun hx => by
      rw [hbA]; exact dis1 hx (Submodule.sub_mem _ mfar mβb)
    have hdd : singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 1
        (singularChainBoundary _ 2 (annulusChain Gγ)) = 0 := by
      rw [hbγ, map_sub, cγ0, cγa0, sub_self]
    have mb : singularChainBoundary _ 2 (annulusChain Gγ) ∈ singularChainsIn _ Sγ 1 := by
      rw [hbγ]; exact Submodule.sub_mem _ mγa mγ
    rw [show loopChain γa = singularChainBoundary _ 2 (annulusChain Gγ) + loopChain γ by
        rw [hbγ, sub_add_cancel],
      crossingIndex_add_left ι hι (by rw [hdd]; exact ChainsDisjoint.zero_left) (hdA mb)
        (by rw [cγ0]; exact ChainsDisjoint.zero_left) (hdA mγ),
      crossingIndex_boundary_symm ι hι (hdA mb),
      crossingIndex_eq_zero_of_disjoint ι hι (ChainsDisjoint.of_mem
        (by rw [hbA]; exact Submodule.sub_mem _ mfar mβb) mGγ hγβ.symm), zero_add]
  exact ⟨e1.trans (by rw [← e2]), by rw [hbA]; exact dis1 mγa (Submodule.sub_mem _ mfar mβb)⟩

/-- A simplex given by a map `g` near an interior point has the derivative of `g` followed by the
derivative of the coordinates. -/
theorem hasFDerivAt_simplexInCoordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → EuclideanSpace ℝ (Fin 4)} {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) (g : (Fin n → ℝ) → E)
    {g' : (Fin n → ℝ) →L[ℝ] E} {z : stdSimplex ℝ (Fin (n + 1))} (hz : ∀ i, 0 < z.1 i)
    (hs : ∀ y, SingularSimplex.toMap s y = g (Fin.tail y.1))
    (hg : HasFDerivAt g g' (Fin.tail z.1)) {P' : E →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hP : HasFDerivAt P P' (SingularSimplex.toMap s z)) :
    HasFDerivAt (simplexInCoordinates P s) (P'.comp g') (Fin.tail z.1) := by
  rw [hs z] at hP
  refine (hP.comp _ hg).congr_of_eventuallyEq ?_
  filter_upwards [eventually_cons_mem_stdSimplex hz] with x hx
  rw [simplexInCoordinates, dif_pos hx]
  exact congrArg P ((hs ⟨_, hx⟩).trans (by rw [Fin.tail_cons]))

/-- A meeting of the turned curve with a point of the band is a crossing along the direction, below
the diagonal when the push is long. -/
theorem exists_crossing_of_meeting {cγ cβ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b T : ℝ}
    {d : EuclideanSpace ℝ (Fin 3)} {C : Finset (ℝ × ℝ)} {τ : ℝ × ℝ → ℝ}
    (hd : d ≠ 0) (hT0 : 0 < T) (hne : ∀ s t, cγ s ≠ cβ t)
    (hτ : ∀ p ∈ C, 0 < τ p ∧ cγ p.1 = cβ p.2 + τ p • d)
    (hall : ∀ p ∈ Icc a (a + 2 * Real.pi) ×ˢ Icc b (b + 2 * Real.pi), ∀ τ > (0 : ℝ),
      cγ p.1 = cβ p.2 + τ • d → p ∈ C)
    (hTC : ∀ p ∈ C, τ p * (2 * Real.pi) < T * (p.2 - b))
    {u w r : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (h : cγ (a + 2 * Real.pi * u) = cβ (b + 2 * Real.pi * w) + (r * T) • d) :
    (a + 2 * Real.pi * u, b + 2 * Real.pi * w) ∈ C ∧
      τ (a + 2 * Real.pi * u, b + 2 * Real.pi * w) = r * T ∧ r < w := by
  have hr0 : 0 < r := lt_of_le_of_ne hr fun h0 => hne _ _ (by simpa [← h0] using h)
  have hpi := Real.pi_pos
  have hmem : (a + 2 * Real.pi * u, b + 2 * Real.pi * w) ∈
      Icc a (a + 2 * Real.pi) ×ˢ Icc b (b + 2 * Real.pi) :=
    ⟨⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, by nlinarith [hw.1], by nlinarith [hw.2]⟩
  have hp := hall _ hmem (r * T) (mul_pos hr0 hT0) h
  have hτp : τ (a + 2 * Real.pi * u, b + 2 * Real.pi * w) = r * T :=
    smul_left_injective ℝ hd (add_left_cancel ((hτ _ hp).2.symm.trans h))
  have h1 := hTC _ hp
  rw [hτp] at h1
  refine ⟨hp, hτp, lt_of_mul_lt_mul_right (a := T * (2 * Real.pi)) ?_ (by positivity)⟩
  simp only [add_sub_cancel_left] at h1
  linarith

/-- The velocity of the curve at an interior point of its edge. -/
theorem fderiv_edge_apply {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Differentiable ℝ c) (a : ℝ)
    (x : Fin 1 → ℝ) : ∃ L : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun x : Fin 1 → ℝ => c (a + 2 * Real.pi * x 0)) L x ∧
      L (Pi.single 0 1) = (2 * Real.pi) • deriv c (a + 2 * Real.pi * x 0) := by
  refine ⟨_, (hc _).hasDerivAt.hasFDerivAt.comp x
    ((((ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul
      (2 * Real.pi)).const_add a), ?_⟩
  simp

/-- The two velocities of the band. -/
theorem fderiv_band_apply {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Differentiable ℝ c) (b T : ℝ)
    (d : EuclideanSpace ℝ (Fin 3)) (x : Fin 2 → ℝ) :
    ∃ L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun x : Fin 2 → ℝ => c (b + 2 * Real.pi * (x 0 + x 1)) + (x 1 * T) • d) L x ∧
      L (Pi.single 0 1) = (2 * Real.pi) • deriv c (b + 2 * Real.pi * (x 0 + x 1)) ∧
      L (Pi.single 1 1) = (2 * Real.pi) • deriv c (b + 2 * Real.pi * (x 0 + x 1)) + T • d := by
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  refine ⟨_, ((hc _).hasDerivAt.hasFDerivAt.comp x (((((ContinuousLinearMap.proj 0 :
      (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)).add (pr1.hasFDerivAt (x := x))).const_mul
        (2 * Real.pi)).const_add b)).add
    (((pr1.hasFDerivAt (x := x)).mul_const T).smul_const d), ?_, ?_⟩ <;> simp [pr1]

/-- **The band counts the crossings.**  The turned curve meets the band, below its diagonal, in
the crossings of the square along the direction, with the signs of their triple products. -/
theorem crossingIndex_pushedBand_eq_sum (hι : IsLocallyInjective ι)
    (hdiff : Differentiable ℝ fun x => (ι x : EuclideanSpace ℝ (Fin 4)))
    (hpos : ∀ x, 0 < (Matrix.of ![(ι x : EuclideanSpace ℝ (Fin 4)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x (EuclideanSpace.single 1 1)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x
        (EuclideanSpace.single 2 1)).ofLp]).det)
    (γ β : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hγ : Differentiable ℝ fun s => γ (Circle.exp s))
    (hβ : Differentiable ℝ fun s => β (Circle.exp s)) (hne : ∀ z w, γ z ≠ β w)
    {a b T : ℝ} {d : EuclideanSpace ℝ (Fin 3)} {C : Finset (ℝ × ℝ)} {τ : ℝ × ℝ → ℝ}
    (hd : d ≠ 0) (hT0 : 0 < T)
    (hC : ∀ p ∈ C, p ∈ Ioo a (a + 2 * Real.pi) ×ˢ Ioo b (b + 2 * Real.pi))
    (hτ : ∀ p ∈ C, 0 < τ p ∧ γ (Circle.exp p.1) = β (Circle.exp p.2) + τ p • d)
    (hall : ∀ p ∈ Icc a (a + 2 * Real.pi) ×ˢ Icc b (b + 2 * Real.pi), ∀ τ > (0 : ℝ),
      γ (Circle.exp p.1) = β (Circle.exp p.2) + τ • d → p ∈ C)
    (hTC : ∀ p ∈ C, τ p * (2 * Real.pi) < T * (p.2 - b))
    (hdet : ∀ p ∈ C, tripleProduct (deriv (fun s => γ (Circle.exp s)) p.1)
      (deriv (fun s => β (Circle.exp s)) p.2) d ≠ 0)
    (hdA : ChainsDisjoint (loopChain (rotatedLoop a γ))
      (singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 2
        (annulusChain (pushedBandMap (rotatedLoop b β) T d)))) :
    crossingIndex ι hι (loopChain (rotatedLoop a γ))
        (annulusChain (pushedBandMap (rotatedLoop b β) T d)) =
      -∑ p ∈ C, (SignType.sign (tripleProduct (deriv (fun s => γ (Circle.exp s)) p.1)
        (deriv (fun s => β (Circle.exp s)) p.2) d) : ℤ) := by
  set γa := rotatedLoop a γ
  set βb := rotatedLoop b β
  set cγ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => γ (Circle.exp s)
  set cβ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => β (Circle.exp s)
  have hcne : ∀ s t, cγ s ≠ cβ t := fun s t => hne _ _
  have cγa0 : singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 1 (loopChain γa) = 0 :=
    singularChainBoundary_loopChain γa
  set G := pushedBandMap βb T d
  set A := annulusChain G
  set e := Hurewicz.mapSimplex 1 (γa.comp Circle.loopSimplex)
  set L := Hurewicz.mapSimplex 2 (G.comp annulusLower)
  set R := Hurewicz.mapSimplex 2 (G.comp annulusUpper)
  have he : ∀ x : stdSimplex ℝ (Fin 2),
      SingularSimplex.toMap e x = cγ (a + 2 * Real.pi * x 1) := fun x => rotatedLoop_exp a _ γ
  have hL : ∀ y : stdSimplex ℝ (Fin 3), SingularSimplex.toMap L y =
      cβ (b + 2 * Real.pi * y 2) + ((y 1 + y 2) * T) • d := fun y => by
    show βb (Circle.exp (2 * Real.pi * y 2)) +
      (((Set.projIcc 0 1 zero_le_one (y 1 + y 2) : unitInterval) : ℝ) * T) • d = _
    rw [rotatedLoop_exp, Set.coe_projIcc]
    have h : y 0 + y 1 + y 2 = 1 := by rw [← Fin.sum_univ_three]; exact y.2.2
    have n : ∀ i, 0 ≤ y i := y.2.1
    rw [min_eq_right (by linarith [n 0]), max_eq_right (by linarith [n 1, n 2])]
  have hR : ∀ y : stdSimplex ℝ (Fin 3), SingularSimplex.toMap R y =
      cβ (b + 2 * Real.pi * (y 1 + y 2)) + (y 2 * T) • d := fun y => by
    show βb (Circle.exp (2 * Real.pi * (y 1 + y 2))) +
      (((Set.projIcc 0 1 zero_le_one (y 2) : unitInterval) : ℝ) * T) • d = _
    rw [rotatedLoop_exp, Set.coe_projIcc]
    have h : y 0 + y 1 + y 2 = 1 := by rw [← Fin.sum_univ_three]; exact y.2.2
    have n : ∀ i, 0 ≤ y i := y.2.1
    rw [min_eq_right (by linarith [n 0, n 1]), max_eq_right (n 2)]
  have hsum3 : ∀ y : stdSimplex ℝ (Fin 3), y 0 + y 1 + y 2 = 1 := fun y => by
    rw [← Fin.sum_univ_three]; exact y.2.2
  have hsum2 : ∀ y : stdSimplex ℝ (Fin 2), y 0 + y 1 = 1 := fun y => by
    rw [← Fin.sum_univ_two]; exact y.2.2
  have hpt : ∀ {n : ℕ} (z : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)), z i ∈ Icc (0 : ℝ) 1 :=
    fun z i => ⟨z.2.1 i, stdSimplex.le_one z i⟩
  have hpt2 : ∀ y : stdSimplex ℝ (Fin 3), y 1 + y 2 ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨by linarith [(hpt y 1).1, (hpt y 2).1], by linarith [(hpt y 0).1, hsum3 y]⟩
  -- the lower triangle misses the curve
  have hdL : ChainsDisjoint (loopChain γa) (Finsupp.single L (1 : ℤ)) := by
    intro s hs t ht
    obtain rfl : s = e := Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
    obtain rfl : t = L := Finset.mem_singleton.1 (Finsupp.support_single_subset ht)
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    rw [he, hL] at hy
    have h := exists_crossing_of_meeting hd hT0 hcne hτ hall hTC (hpt x 1) (hpt y 2)
      (hpt2 y).1 hy.symm
    linarith [(hpt y 1).1, h.2.2]
  have hA : A = Finsupp.single L (1 : ℤ) - Finsupp.single R (1 : ℤ) := rfl
  have hdR : ChainsDisjoint (loopChain γa)
      (singularChainBoundary _ 2 (Finsupp.single R (1 : ℤ))) := by
    rw [show Finsupp.single R (1 : ℤ) = Finsupp.single L (1 : ℤ) + (-1 : ℤ) • A by
      rw [hA, neg_one_zsmul]; abel, map_add, map_zsmul]
    exact hdL.boundary_right.add_right (hdA.zsmul_right _)
  rw [hA, crossingIndex_sub_right ι hι cγa0 hdL.boundary_right hdR,
    crossingIndex_eq_zero_of_disjoint ι hι hdL, zero_sub, neg_inj,
    show loopChain γa = Finsupp.single e (1 : ℤ) from rfl]
  -- the meetings
  let f : stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3) → ℝ × ℝ := fun z =>
    (a + 2 * Real.pi * z.1 1, b + 2 * Real.pi * (z.2 1 + z.2 2))
  set M : Set (stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3)) :=
    {z | SingularSimplex.toMap e z.1 = SingularSimplex.toMap R z.2}
  have hMC : ∀ z ∈ M, f z ∈ C ∧ τ (f z) = z.2 2 * T ∧ z.2 2 < z.2 1 + z.2 2 := fun z hz =>
    exists_crossing_of_meeting hd hT0 hcne hτ hall hTC (hpt z.1 1) (hpt2 z.2) (hpt z.2 2).1
      ((he z.1).symm.trans ((hz : _ = _).trans (hR z.2)))
  have hinj : InjOn f M := by
    intro z hz z' hz' h
    have h1 : z.1 1 = z'.1 1 :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (add_left_cancel (congrArg Prod.fst h))
    have h2 : z.2 1 + z.2 2 = z'.2 1 + z'.2 2 :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (add_left_cancel (congrArg Prod.snd h))
    have h3 : z.2 2 = z'.2 2 := mul_right_cancel₀ hT0.ne'
      ((hMC z hz).2.1.symm.trans ((congrArg τ h).trans (hMC z' hz').2.1))
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
    · fin_cases i
      · show z.1 0 = z'.1 0
        linarith [hsum2 z.1, hsum2 z'.1]
      · exact h1
    · fin_cases i
      · show z.2 0 = z'.2 0
        linarith [hsum3 z.2, hsum3 z'.2]
      · show z.2 1 = z'.2 1
        linarith
      · exact h3
  have hMfin : M.Finite := Set.Finite.of_finite_image
    (C.finite_toSet.subset (image_subset_iff.2 fun z hz => (hMC z hz).1)) hinj
  have hint : ∀ z ∈ hMfin.toFinset, (∀ i, 0 < z.1.1 i) ∧ ∀ i, 0 < z.2.1 i := by
    intro z hz
    obtain ⟨hp, hτz, hlt⟩ := hMC z (hMfin.mem_toFinset.1 hz)
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hC _ hp
    simp only [f] at a1 a2 b1 b2
    have x1 : 0 < z.1 1 := by nlinarith [Real.pi_pos]
    have x0 : z.1 1 < 1 := by nlinarith [Real.pi_pos]
    have y0 : z.2 1 + z.2 2 < 1 := by nlinarith [Real.pi_pos]
    have y2 : 0 < z.2 2 := pos_of_mul_pos_left (hτz ▸ (hτ _ hp).1) hT0.le
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · show 0 < z.1 0
        linarith [hsum2 z.1]
      · exact x1
    · fin_cases i
      · show 0 < z.2 0
        linarith [hsum3 z.2]
      · show 0 < z.2 1
        linarith
      · exact y2
  -- the signs
  set P := fun x => (ι x : EuclideanSpace ℝ (Fin 4))
  have hkey : ∀ z ∈ hMfin.toFinset, DifferentiableAt ℝ (simplexInCoordinates P e)
        (Fin.tail z.1.1) ∧ DifferentiableAt ℝ (simplexInCoordinates P R) (Fin.tail z.2.1) ∧
      SignType.sign (crossingDet P e R z.1 z.2) =
        SignType.sign (tripleProduct (deriv cγ (f z).1) (deriv cβ (f z).2) d) := by
    intro z hz
    have hz' : SingularSimplex.toMap e z.1 = SingularSimplex.toMap R z.2 :=
      hMfin.mem_toFinset.1 hz
    obtain ⟨L₁, hL₁, v₁⟩ := fderiv_edge_apply hγ a (Fin.tail z.1.1)
    obtain ⟨L₂, hL₂, v₂, v₃⟩ := fderiv_band_apply hβ b T d (Fin.tail z.2.1)
    have D₁ := hasFDerivAt_simplexInCoordinates (P := P) e _ (hint z hz).1 he hL₁
      (hdiff (SingularSimplex.toMap e z.1)).hasFDerivAt
    have D₂ := hasFDerivAt_simplexInCoordinates (P := P) R _ (hint z hz).2 hR hL₂
      (hdiff (SingularSimplex.toMap R z.2)).hasFDerivAt
    refine ⟨D₁.differentiableAt, D₂.differentiableAt, ?_⟩
    rw [crossingDet, D₁.fderiv, D₂.fderiv, ← hz', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, v₁, v₂, v₃]
    exact sign_crossingDet_eq_sign_tripleProduct _ _ d hT0 (hpos _)
  rw [crossingIndex_single_eq_sum_sign ι hι e R hMfin.toFinset (fun z => hMfin.mem_toFinset.symm)
    hint (fun z hz => (hkey z hz).1) (fun z hz => (hkey z hz).2.1) fun z hz => by
      rw [← sign_ne_zero, (hkey z hz).2.2, sign_ne_zero]
      exact hdet _ (hMC z (hMfin.mem_toFinset.1 hz)).1]
  refine Finset.sum_nbij f (fun z hz => (hMC z (hMfin.mem_toFinset.1 hz)).1)
    (fun z hz z' hz' h => hinj (hMfin.mem_toFinset.1 hz) (hMfin.mem_toFinset.1 hz') h)
    (fun p hp => ?_) fun z hz => by rw [← (hkey z hz).2.2]
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hC p hp
  obtain ⟨hτpos, hpe⟩ := hτ p hp
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set u := (p.1 - a) / (2 * Real.pi) with hu
  set w := (p.2 - b) / (2 * Real.pi) with hw
  set r := τ p / T with hr
  have hu0 : 0 < u := div_pos (by linarith) hpi
  have hu1 : u < 1 := (div_lt_one hpi).2 (by linarith)
  have hw1 : w < 1 := (div_lt_one hpi).2 (by linarith)
  have hr0 : 0 < r := div_pos hτpos hT0
  have hrw : r < w := by
    rw [hr, hw, div_lt_div_iff₀ hT0 hpi]
    linarith [hTC p hp]
  have eu : a + 2 * Real.pi * u = p.1 := by
    rw [hu, mul_div_cancel₀ _ hpi.ne', add_sub_cancel]
  have ew : b + 2 * Real.pi * (w - r + r) = p.2 := by
    rw [sub_add_cancel, hw, mul_div_cancel₀ _ hpi.ne', add_sub_cancel]
  let z : stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3) :=
    (⟨![1 - u, u], fun i => by fin_cases i <;> simp <;> linarith, by simp⟩,
      ⟨![1 - w, w - r, r], fun i => by fin_cases i <;> simp <;> linarith,
        by simp [Fin.sum_univ_three]⟩)
  refine ⟨z, ?_, ?_⟩
  · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    show SingularSimplex.toMap e z.1 = SingularSimplex.toMap R z.2
    rw [he, hR]
    show cγ (a + 2 * Real.pi * u) = cβ (b + 2 * Real.pi * (w - r + r)) + (r * T) • d
    rw [eu, ew, hr, div_mul_cancel₀ _ hT0.ne']
    exact hpe
  · show (a + 2 * Real.pi * u, b + 2 * Real.pi * (w - r + r)) = p
    rw [eu, ew]

/-- **The intersection number in space is the linking number.**  For `ι` a differentiable map
of `ℝ³` into the sphere, locally injective and with positive frames, and disjoint closed curves
`γ`, `β` of class `C²`, the intersection number of `γ` with a 2-chain bounded by `β` is the
linking number of `γ` and `β`. -/
theorem crossingIndex_loopChain_eq_curveLinkingNumber (hι : IsLocallyInjective ι)
    (hdiff : Differentiable ℝ fun x => (ι x : EuclideanSpace ℝ (Fin 4)))
    (hpos : ∀ x, 0 < (Matrix.of ![(ι x : EuclideanSpace ℝ (Fin 4)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x (EuclideanSpace.single 1 1)).ofLp,
      (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x
        (EuclideanSpace.single 2 1)).ofLp]).det)
    (γ β : C(Circle, EuclideanSpace ℝ (Fin 3))) (hγ : ContDiff ℝ 2 fun s => γ (Circle.exp s))
    (hβ : ContDiff ℝ 2 fun s => β (Circle.exp s)) (hne : ∀ z w, γ z ≠ β w)
    {σ : singularChain (EuclideanSpace ℝ (Fin 3)) 2}
    (hσ : singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 2 σ = loopChain β) :
    crossingIndex ι hι (loopChain γ) σ =
      curveLinkingNumber (fun s => γ (Circle.exp s)) (fun s => β (Circle.exp s)) := by
  obtain ⟨d, a, b, C, hd, hC, hall, hdet, hsum⟩ := exists_direction_linkingIntegral_eq_sum hγ hβ
    (fun s => congrArg γ (Circle.periodic_exp s)) (fun s => congrArg β (Circle.periodic_exp s))
    (fun s t => hne _ _)
  choose! τ hτ using fun p (hp : p ∈ C) => (hC p hp).2
  obtain ⟨M, hM⟩ := (isCompact_range (f := fun z => ⟪γ z, d⟫) (by fun_prop)).bddAbove
  obtain ⟨M', hM'⟩ := (isCompact_range (f := fun z => ⟪β z, d⟫) (by fun_prop)).bddBelow
  have hd2 : 0 < ⟪d, d⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 hd) 2
  obtain ⟨T, hT0, hTC, hTfar⟩ : ∃ T : ℝ, 0 < T ∧
      (∀ p ∈ C, τ p * (2 * Real.pi) < T * (p.2 - b)) ∧ M < M' + T * ⟪d, d⟫ :=
    ((eventually_gt_atTop (0 : ℝ)).and (((Filter.eventually_all_finset C).2
      fun p hp => (Tendsto.atTop_mul_const (sub_pos.2 ((hC p hp).1.2.1))
        tendsto_id).eventually_gt_atTop _).and
      ((tendsto_atTop_add_const_left atTop M'
        (Tendsto.atTop_mul_const hd2 tendsto_id)).eventually_gt_atTop M))).exists
  have hfar : ∀ w, M < ⟪β w + T • d, d⟫ := fun w => by
    rw [inner_add_left, real_inner_smul_left]
    have : M' ≤ ⟪β w, d⟫ := hM' (mem_range_self w)
    linarith
  obtain ⟨h1, h2⟩ := crossingIndex_eq_neg_pushedBand (ι := ι) hι γ β hne a b T d M
    (fun z => hM (mem_range_self z)) hfar hσ
  rw [h1, crossingIndex_pushedBand_eq_sum hι hdiff hpos γ β (hγ.differentiable (by norm_num))
    (hβ.differentiable (by norm_num)) hne hd hT0 (fun p hp => (hC p hp).1) hτ hall hTC hdet h2,
    neg_neg, curveLinkingNumber, hsum, mul_div_cancel_left₀ _ (by positivity)]
  refine (round_intCast (α := ℝ) _).symm.trans (congrArg round ?_)
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases lt_trichotomy (tripleProduct (deriv (fun s => γ (Circle.exp s)) p.1)
    (deriv (fun s => β (Circle.exp s)) p.2) d) 0 with h | h | h
  · simp [Real.sign_of_neg h, sign_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h, sign_pos h]

end Knot
