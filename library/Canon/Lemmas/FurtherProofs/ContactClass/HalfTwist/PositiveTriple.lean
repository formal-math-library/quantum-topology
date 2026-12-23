/-
Positive triples of tangent vectors of an oriented three-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold3.OrientedSurgery

/-!
# Positive triples of tangent vectors

Three tangent vectors at a point of an oriented three-manifold are positive if their determinant in
a positive basis is.  With two vectors fixed the third ones form a convex set, and a triple that
varies continuously stays positive for a while.

## Main definitions and results

* `FurtherProofs.ContactClass.IsPositiveTriple o x u v w`: the triple is positive.
* `IsPositiveTriple.eventually`: nearby triples are positive.
* `isPositiveTriple_of_preservesAt`: triples in coordinates that preserve orientation.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {x : M}

/-- A linear isomorphism that carries one basis to a positive one carries the sign of determinants
along. -/
theorem det_map_pos_iff {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {b : Basis (Fin 3) ℝ V} {b' : Basis (Fin 3) ℝ W} {A : V ≃ₗ[ℝ] W}
    (h : 0 < b'.det fun i => A (b i)) (v : Fin 3 → V) :
    (0 < b'.det fun i => A (v i)) ↔ 0 < b.det v := by
  have h1 := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b
    (b'.det.compLinearMap A.toLinearMap)) v
  have h2 : (b'.det fun i => A (v i)) = (b'.det fun i => A (b i)) * b.det v := h1
  rw [h2, mul_pos_iff_of_pos_left h]

/-- The triple `u, v, w` of tangent vectors at `x` is positive. -/
def IsPositiveTriple (o : Manifold.Orientation (𝓡 3) M) (x : M) (u v w : TangentSpace (𝓡 3) x) :
    Prop :=
  ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x ∧
      0 < b.det ![u, v, w]

/-- Every tangent space has a positive basis. -/
theorem exists_positiveBasis (o : Manifold.Orientation (𝓡 3) M) (x : M) :
    ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
    finBasis ℝ (EuclideanSpace ℝ (Fin 3))
  refine ⟨(b₀.adjustToOrientation (o.toFun x)).reindex (finCongr finrank_euclideanSpace_fin), ?_⟩
  refine Eq.trans (congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_))
    (b₀.orientation_adjustToOrientation (o.toFun x))
  simp

/-- The sign of a triple does not depend on the positive basis. -/
theorem isPositiveTriple_iff {b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)}
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u v w : TangentSpace (𝓡 3) x} : IsPositiveTriple o x u v w ↔ 0 < b.det ![u, v, w] := by
  refine ⟨fun ⟨b', hb', h⟩ => ?_, fun h => ⟨b, hb, h⟩⟩
  have h1 := (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin rfl b' b (LinearEquiv.refl ℝ _)).1 (by
      rw [hb, hb']
      simp)
  exact (det_map_pos_iff h1 _).2 h

/-- The third vectors of the positive triples with two given first vectors form a half space, which
is not all of the tangent space if the two vectors are independent. -/
theorem exists_isPositiveTriple_iff (o : Manifold.Orientation (𝓡 3) M)
    (u v : TangentSpace (𝓡 3) x) :
    ∃ l : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ, (∀ w, IsPositiveTriple o x u v w ↔ 0 < l w) ∧ l u = 0 ∧
      l v = 0 ∧ (LinearIndependent ℝ ![u, v] → l ≠ 0) := by
  obtain ⟨b, hb⟩ := exists_positiveBasis o x
  let l : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ := b.det.toMultilinearMap.toLinearMap ![u, v, 0] 2
  have hl : ∀ w, l w = b.det ![u, v, w] := fun w => by
    refine congrArg b.det (funext fun i => ?_)
    fin_cases i <;> simp
  refine ⟨l, fun w => by rw [isPositiveTriple_iff hb, hl], ?_, ?_, fun h h0 => ?_⟩
  · rw [hl]
    exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · rw [hl]
    exact b.det.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  · have : FiniteDimensional ℝ (TangentSpace (𝓡 3) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    have h3 : finrank ℝ (TangentSpace (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
    obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank h (by omega)
    have h1 := (b.is_basis_iff_det.1 ⟨hw, hw.span_eq_top_of_card_eq_finrank (by simp [h3])⟩).ne_zero
    refine h1 ?_
    have h2 : (Fin.snoc ![u, v] w : Fin 3 → TangentSpace (𝓡 3) x) = ![u, v, w] := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg b.det h2).trans ((hl w).symm.trans (by rw [h0]; rfl))

/-- A triple that varies continuously and is positive somewhere is positive nearby. -/
theorem IsPositiveTriple.eventually {X : Type*} [TopologicalSpace X] {f : X → M} {p₀ : X}
    {u v w : (p : X) → TangentSpace (𝓡 3) (f p)}
    (hu : ContinuousAt (fun p => (⟨f p, u p⟩ : TangentBundle (𝓡 3) M)) p₀)
    (hv : ContinuousAt (fun p => (⟨f p, v p⟩ : TangentBundle (𝓡 3) M)) p₀)
    (hw : ContinuousAt (fun p => (⟨f p, w p⟩ : TangentBundle (𝓡 3) M)) p₀)
    (h : IsPositiveTriple o (f p₀) (u p₀) (v p₀) (w p₀)) :
    ∀ᶠ p in 𝓝 p₀, IsPositiveTriple o (f p) (u p) (v p) (w p) := by
  obtain ⟨b, hb, hpos⟩ := h
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b
  let t : (p : X) → TangentSpace (𝓡 3) (f p) → EuclideanSpace ℝ (Fin 3) := fun p y =>
    tangentCoordChange (𝓡 3) (f p) (f p₀) (f p) y
  have ht : ∀ {y : (p : X) → TangentSpace (𝓡 3) (f p)},
      ContinuousAt (fun p => (⟨f p, y p⟩ : TangentBundle (𝓡 3) M)) p₀ →
      ContinuousAt (fun p => t p (y p)) p₀ := fun hy =>
    ((FiberBundle.continuousAt_totalSpace _ _).1 hy).2
  have ht₀ : ∀ y, t p₀ y = y := fun y => tangentCoordChange_self (mem_extChartAt_source _)
  have hD : ContinuousAt (fun p => B.det ![t p (u p), t p (v p), t p (w p)]) p₀ := by
    refine (Manifold.continuous_basis_det B).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [ht hu, ht hv, ht hw]
  have hD₀ : 0 < B.det ![t p₀ (u p₀), t p₀ (v p₀), t p₀ (w p₀)] := by
    rw [ht₀, ht₀, ht₀]
    exact hpos
  filter_upwards [hD.eventually (lt_mem_nhds hD₀),
    ((FiberBundle.continuousAt_totalSpace _ _).1 hu).1.eventually (o.locally_const (f p₀))]
    with p h1 ⟨A, hA, hAo⟩
  obtain ⟨b', hb'⟩ := exists_positiveBasis o (f p)
  refine ⟨b', hb', ?_⟩
  have h2 := (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin rfl b' b A).1 (by
      rw [hb', hb]
      simpa using hAo)
  refine (det_map_pos_iff h2 _).1 (lt_of_lt_of_eq h1 (congrArg b.det (funext fun i => ?_)))
  fin_cases i <;> exact (hA _).symm

/-- A map from the product of the line and the plane that preserves orientation carries positive
triples to positive ones. -/
theorem isPositiveTriple_of_preservesAt {f : ℝ × ℂ → M} {p : ℝ × ℂ}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o f p) {u v w : ℝ × ℂ}
    (hd : 0 < Manifold3.realComplexBasis.det ![u, v, w]) :
    IsPositiveTriple o (f p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p u) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p v)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p w) := by
  obtain ⟨A, hA, hAo⟩ := h
  obtain ⟨b, hb⟩ := exists_positiveBasis o (f p)
  let e : Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℂ) p) := Manifold3.realComplexBasis
  have h1 := (Manifold.reindex_map_orientation_eq_iff Manifold3.finrank_real_prod_complex
    finrank_euclideanSpace_fin A.finrank_eq e b A).1 (by
      rw [hb, ← hAo]
      exact congrArg (fun s : Orientation ℝ (ℝ × ℂ) (Fin (finrank ℝ (ℝ × ℂ))) =>
        Orientation.reindex ℝ _ (finCongr A.finrank_eq) (Orientation.map _ A s))
        Manifold3.stdOrientationRealComplex_eq.symm)
  refine ⟨b, hb, lt_of_lt_of_eq ((det_map_pos_iff h1 ![u, v, w]).2 hd)
    (congrArg b.det (funext fun i => ?_))⟩
  fin_cases i <;> exact hA _

end FurtherProofs.ContactClass
