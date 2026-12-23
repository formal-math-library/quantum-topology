/-
The end value under renamings of the vertices and the legs.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.Blocks
import Canon.Lemmas.Jacobi.Invariance.Renaming

/-!
# Renaming on a plane of feet

A renaming of the vertices and the legs permutes the coordinates, the slopes and the constraints
alike, so it keeps the determinants, the crossings and the end value.

## Main definitions

* `Jacobi.Strands.legPairEquiv`: the pairs of legs after a renaming.

## Main results

* `Jacobi.Strands.endValue_rename`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram TangleDiagram

variable {t s t' s' n : ℕ} (p v w : Feet n) (col' : Fin s' → Fin n) (e : Fin t ≃ Fin t')
  (g : Fin s ≃ Fin s') (D : Diagram (Fin t) (Fin s))

/-- The pairs of legs of one line after a renaming. -/
def legPairEquiv : LegPair (col' ∘ g) ≃ LegPair col' where
  toFun q := ⟨(g q.1.1, g q.1.2), fun h => q.2.1 (g.injective h), q.2.2⟩
  invFun q := ⟨(g.symm q.1.1, g.symm q.1.2), fun h => q.2.1 (g.symm.injective h), by
    simpa using q.2.2⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

/-- The coordinates after a renaming. -/
def renamePoint : PlaneCoord t s ≃ₗ[ℝ] PlaneCoord t' s' :=
  LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sumCongr (halfEdgeEquiv e g) (Equiv.refl (Fin 2))).symm

theorem renamePoint_inl (x : PlaneCoord t s) (h : HalfEdge (Fin t) (Fin s)) :
    renamePoint e g x (Sum.inl (halfEdgeEquiv e g h)) = x (Sum.inl h) :=
  congrArg x ((Equiv.sumCongr (halfEdgeEquiv e g) (Equiv.refl (Fin 2))).symm_apply_apply (Sum.inl h))

theorem renamePoint_inr (x : PlaneCoord t s) (k : Fin 2) :
    renamePoint e g x (Sum.inr k) = x (Sum.inr k) :=
  congrArg x ((Equiv.sumCongr (halfEdgeEquiv e g) (Equiv.refl (Fin 2))).symm_apply_apply (Sum.inr k))

theorem planePoint_renamePoint (b : Fin t ⊕ Fin s) (k : Fin 3) :
    (planePoint p v w col' (Sum.map e g b) k).comp (renamePoint e g).toLinearMap.toAffineMap =
      planePoint p v w (col' ∘ g) b k := by
  refine AffineMap.ext fun x => ?_
  rcases b with a | l
  · simpa [planePoint] using renamePoint_inl e g x (Sum.inl (a, k))
  · fin_cases k
    · simp [planePoint, footMap, renamePoint_inr]
    · simp [planePoint, footMap, renamePoint_inr]
    · simpa [planePoint] using renamePoint_inl e g x (Sum.inr l)

theorem planeDiff_renamePoint (h : HalfEdge (Fin t) (Fin s)) (k : Fin 3) :
    (planeDiff p v w col' (D.map (halfEdgeEquiv e g)) (halfEdgeEquiv e g h) k).comp
        (renamePoint e g).toLinearMap.toAffineMap =
      planeDiff p v w (col' ∘ g) D h k := by
  rw [planeDiff, planeDiff, map_pair_apply, Invariance.vertexOf_halfEdgeEquiv,
    Invariance.vertexOf_halfEdgeEquiv, ← planePoint_renamePoint, ← planePoint_renamePoint]
  rfl

theorem planeConstraint_renamePoint (c : Constraint t (col' ∘ g)) :
    (planeConstraint p v w col' (D.map (halfEdgeEquiv e g))
        (Equiv.sumCongr (halfEdgeEquiv e g) (legPairEquiv col' g) c)).comp
          (renamePoint e g).toLinearMap.toAffineMap =
      planeConstraint p v w (col' ∘ g) D c := by
  rcases c with h | q
  · exact planeDiff_renamePoint p v w col' e g D h 2
  · refine AffineMap.ext fun x => ?_
    simpa [planeConstraint, legPairEquiv] using congrArg₂ (· - ·)
      (renamePoint_inl e g x (Sum.inr q.1.2)) (renamePoint_inl e g x (Sum.inr q.1.1))

variable (T : Finset (HalfEdge (Fin t) (Fin s)))

theorem norm_renamePoint (x : PlaneCoord t s) :
    (planeSystem p v w col' (D.map (halfEdgeEquiv e g))
        (T.map (halfEdgeEquiv e g).toEmbedding)).norm (renamePoint e g x) =
      (planeSystem p v w (col' ∘ g) D T).norm x := by
  have hs : s' = s := (Fin.equiv_iff_eq.1 ⟨g⟩).symm
  simp only [planeSystem, LinearMap.coe_toAffineMap, LinearMap.smul_apply, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.coe_proj, Function.eval, smul_eq_mul, hs]
  congr 1
  exact (Fintype.sum_equiv g _ _ fun l => (renamePoint_inl e g x (Sum.inr l)).symm).symm

theorem mem_map_halfEdgeEquiv (h : HalfEdge (Fin t) (Fin s)) :
    halfEdgeEquiv e g h ∈ T.map (halfEdgeEquiv e g).toEmbedding ↔ h ∈ T :=
  Finset.mem_map' _

theorem tailIn_rename (h : HalfEdge (Fin t) (Fin s)) :
    tailIn (D.map (halfEdgeEquiv e g)) (T.map (halfEdgeEquiv e g).toEmbedding)
        (halfEdgeEquiv e g h) = halfEdgeEquiv e g (tailIn D T h) := by
  simp only [tailIn, mem_map_halfEdgeEquiv, map_pair_apply]
  split_ifs <;> rfl

variable (u : HalfEdge (Fin t) (Fin s) → ℝ)

theorem det_rename {c : PlaneCoord t s →ᵃ[ℝ] ℝ} {c' : PlaneCoord t' s' →ᵃ[ℝ] ℝ}
    (hc : c'.comp (renamePoint e g).toLinearMap.toAffineMap = c) :
    ((planeSystem p v w col' (D.map (halfEdgeEquiv e g))
        (T.map (halfEdgeEquiv e g).toEmbedding)).borderedMatrix c'
          (u ∘ (halfEdgeEquiv e g).symm)).det =
      ((planeSystem p v w (col' ∘ g) D T).borderedMatrix c u).det := by
  set ρ := Equiv.sumCongr (halfEdgeEquiv e g) (Equiv.refl (Fin 2))
  rw [← Matrix.det_submatrix_equiv_self ρ]
  congr 1
  ext i j
  have hsingle : (Pi.single (ρ j) 1 : PlaneCoord t' s') = renamePoint e g (Pi.single j 1) := by
    funext k
    change _ = (Pi.single j (1 : ℝ) : PlaneCoord t s) (ρ.symm k)
    simp only [Pi.single_apply]
    exact if_congr (Equiv.symm_apply_eq ρ).symm rfl rfl
  have hlin : ∀ (f' : PlaneCoord t' s' →ᵃ[ℝ] ℝ) (f : PlaneCoord t s →ᵃ[ℝ] ℝ),
      f'.comp (renamePoint e g).toLinearMap.toAffineMap = f →
        f'.linear (Pi.single (ρ j) 1) = f.linear (Pi.single j 1) := fun f' f h => by
    rw [← h, hsingle]
    rfl
  rcases i with h | r
  · rw [Matrix.submatrix_apply,
      show ρ (Sum.inl h) = Sum.inl (halfEdgeEquiv e g h) from rfl]
    rw [LineSystem.borderedMatrix_inl, LineSystem.borderedMatrix_inl]
    simp only [planeSystem_num, planeSystem_den, tailIn_rename, mem_map_halfEdgeEquiv,
      Function.comp_apply, Equiv.symm_apply_apply]
    exact congrArg₂ (fun a b => a - u h * b)
      (hlin _ _ (planeDiff_renamePoint p v w col' e g D _ _))
      (hlin _ _ (planeDiff_renamePoint p v w col' e g D _ _))
  · fin_cases r
    · rw [Matrix.submatrix_apply]
      exact (LineSystem.borderedMatrix_inr_zero _ _ _ _).trans ((hlin (planeSystem p v w col' _ _).norm
        (planeSystem p v w (col' ∘ g) D T).norm (AffineMap.ext fun x =>
          norm_renamePoint p v w col' e g D T x)).trans
          (LineSystem.borderedMatrix_inr_zero _ _ _ _).symm)
    · rw [Matrix.submatrix_apply]
      exact (LineSystem.borderedMatrix_inr_one _ _ _ _).trans ((hlin _ _ hc).trans
        (LineSystem.borderedMatrix_inr_one _ _ _ _).symm)

variable (Φ' : (LegPair col' → SignType) → ℝ) (ψ' : (Fin 2 → ℝ) → ℝ)

/-- The end terms after a renaming. -/
theorem endTerm_rename (c : Constraint t (col' ∘ g)) :
    endTerm p v w col' (D.map (halfEdgeEquiv e g)) (T.map (halfEdgeEquiv e g).toEmbedding) Φ'
        (fun x => ψ' (planeParameter x))
        (Equiv.sumCongr (halfEdgeEquiv e g) (legPairEquiv col' g) c)
        (u ∘ (halfEdgeEquiv e g).symm) =
      endTerm p v w (col' ∘ g) D T (fun σ => Φ' (σ ∘ (legPairEquiv col' g).symm))
        (fun x => ψ' (planeParameter x)) c u := by
  set Γ := Equiv.sumCongr (halfEdgeEquiv (V := Fin t) e g) (legPairEquiv col' g) with hΓ
  set T' := T.map (halfEdgeEquiv e g).toEmbedding with hT'
  set D' := D.map (halfEdgeEquiv e g) with hD'
  set u' := u ∘ (halfEdgeEquiv e g).symm with hu'
  have hrate : ∀ c', constraintRate p v w col' D' T' u' (Γ c') =
      constraintRate p v w (col' ∘ g) D T u c' := fun c' => by
    simp only [constraintRate, LineSystem.linear_direction]
    exact det_rename p v w col' e g D T u (planeConstraint_renamePoint p v w col' e g D c')
  rw [endTerm, endTerm, hrate]
  split_ifs with hc
  · rfl
  have hd : ((planeSystem p v w (col' ∘ g) D T).borderedMatrix
      (planeConstraint p v w (col' ∘ g) D c) u).det ≠ 0 := by
    rwa [← LineSystem.linear_direction]
  obtain ⟨hline, hz⟩ := LineSystem.onLine_crossing hd
  set x := (planeSystem p v w (col' ∘ g) D T).crossing (planeConstraint p v w (col' ∘ g) D c) u
    with hx
  have hcross : (planeSystem p v w col' D' T').crossing (planeConstraint p v w col' D' (Γ c)) u' =
      renamePoint e g x := by
    refine (LineSystem.eq_crossing ?_ ⟨fun h' => ?_, ?_⟩ ?_).symm
    · rwa [det_rename p v w col' e g D T u (planeConstraint_renamePoint p v w col' e g D c)]
    · obtain ⟨h, rfl⟩ := (halfEdgeEquiv e g).surjective h'
      simp only [planeSystem_num, planeSystem_den, hD', hT', tailIn_rename, mem_map_halfEdgeEquiv,
        hu', Function.comp_apply, Equiv.symm_apply_apply]
      have h1 : ∀ k, planeDiff p v w col' (D.map (halfEdgeEquiv e g))
          (halfEdgeEquiv e g (tailIn D T h)) k (renamePoint e g x) =
            planeDiff p v w (col' ∘ g) D (tailIn D T h) k x := fun k =>
        congrArg (fun f : PlaneCoord t s →ᵃ[ℝ] ℝ => f x)
          (planeDiff_renamePoint p v w col' e g D (tailIn D T h) k)
      rw [h1, h1]
      exact hline.1 h
    · rw [hD', hT', norm_renamePoint]
      exact hline.2
    · exact (congrArg (fun f : PlaneCoord t s →ᵃ[ℝ] ℝ => f x)
        (planeConstraint_renamePoint p v w col' e g D c)).trans hz
  have hval : ∀ c', crossingValue p v w col' D' T' (Γ c) u' (Γ c') =
      crossingValue p v w (col' ∘ g) D T c u c' := fun c' => by
    rw [crossingValue, hcross]
    exact congrArg (fun f : PlaneCoord t s →ᵃ[ℝ] ℝ => f x)
      (planeConstraint_renamePoint p v w col' e g D c')
  have hψ : planeParameter (renamePoint e g x) = planeParameter x :=
    funext fun k => renamePoint_inr e g x k
  have hcount : tightCount (crossingValue p v w col' D' T' (Γ c) u')
      (constraintRate p v w col' D' T' u') =
      tightCount (crossingValue p v w (col' ∘ g) D T c u) (constraintRate p v w (col' ∘ g) D T u) := by
    simp only [tightCount]
    refine (Finset.card_equiv Γ fun c' => ?_).symm
    simp [hval, hrate]
  have hjump : ∀ sg, orientedWeight col' T' Φ' (sideSigns (crossingValue p v w col' D' T' (Γ c) u')
      (constraintRate p v w col' D' T' u') sg) =
      orientedWeight (col' ∘ g) T (fun σ => Φ' (σ ∘ (legPairEquiv col' g).symm))
        (sideSigns (crossingValue p v w (col' ∘ g) D T c u)
          (constraintRate p v w (col' ∘ g) D T u) sg) := fun sg => by
    set σ := sideSigns (crossingValue p v w (col' ∘ g) D T c u)
      (constraintRate p v w (col' ∘ g) D T u) sg with hσ
    set σ' := sideSigns (crossingValue p v w col' D' T' (Γ c) u')
      (constraintRate p v w col' D' T' u') sg with hσ'
    have hs : ∀ c', σ' (Γ c') = σ c' := fun c' => by
      simp [hσ, hσ', sideSigns, hval, hrate]
    rw [orientedWeight, orientedWeight]
    have hiff : (∃ c', σ' c' = 0) ↔ ∃ c', σ c' = 0 :=
      ⟨fun ⟨c', h⟩ => ⟨Γ.symm c', by rw [← hs, Equiv.apply_symm_apply, h]⟩,
        fun ⟨c', h⟩ => ⟨Γ c', by rw [hs, h]⟩⟩
    rw [if_congr hiff rfl rfl]
    split_ifs
    · rfl
    congr 1
    · rw [hT', Finset.prod_map]
      exact Finset.prod_congr rfl fun h _ => by rw [← hs]; rfl
    · refine congrArg Φ' (funext fun q => ?_)
      rw [Function.comp_apply, ← hs]
      simp [hΓ]
  rw [hcount, hcross, hψ]
  simp only [jump, hjump]

/-- **A renaming keeps the end value.** -/
theorem endValue_rename (hT : D.IsEdgeDirection T) {T' : Finset (HalfEdge (Fin t') (Fin s'))}
    (hT' : (D.map (halfEdgeEquiv e g)).IsEdgeDirection T') :
    endValue p v w col' (D.map (halfEdgeEquiv e g)) T' Φ' (fun x => ψ' (planeParameter x)) =
      endValue p v w (col' ∘ g) D T (fun σ => Φ' (σ ∘ (legPairEquiv col' g).symm))
        (fun x => ψ' (planeParameter x)) := by
  have hT₁ := Invariance.isEdgeDirection_map (halfEdgeEquiv e g) hT
  rw [endValue_tails p v w col' _ Φ' _ hT₁ hT', endValue, endValue]
  set M := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (halfEdgeEquiv e g)
  have hM : MeasurePreserving M volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) (halfEdgeEquiv e g)
  rw [← hM.integral_comp' (g := endDensity p v w col' (D.map (halfEdgeEquiv e g))
    (T.map (halfEdgeEquiv e g).toEmbedding) Φ' fun x => ψ' (planeParameter x))]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hu : M u = u ∘ (halfEdgeEquiv e g).symm := funext fun h => by
    obtain ⟨h, rfl⟩ := (halfEdgeEquiv e g).surjective h
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (halfEdgeEquiv e g) u h
  simp only [hu, endDensity]
  congr 1
  · simp only [slopeProduct, Finset.prod_map, Function.comp_apply, Equiv.coe_toEmbedding,
      map_pair_apply, Equiv.symm_apply_apply]
  · rw [← (Equiv.sumCongr (halfEdgeEquiv e g) (legPairEquiv col' g)).sum_comp]
    exact Finset.sum_congr rfl fun c _ => endTerm_rename p v w col' e g D T u Φ' ψ' c

end Jacobi.Strands

end
