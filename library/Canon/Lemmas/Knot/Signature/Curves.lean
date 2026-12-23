/-
A Seifert matrix of a knot in curves that avoid the knot.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SeifertSymplecticLink

/-!
# A Seifert matrix in curves off the knot

The basis curves of a Seifert matrix may touch the knot.  Curves crossing in pairs on the surface
avoid it and give a congruent matrix, so one with the same signature of the symmetrisation.

## Main results

* `Knot.IsSeifertMatrix.exists_curves_off_knot`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set

namespace Knot

/-- **A basis of curves off the knot.**  A Seifert surface `F` of a knot has smooth closed curves
off the knot whose classes form a basis of its first homology; their linking matrix `S'` is
congruent to every matrix `S` of the Seifert form of `F` and so has the same signature of
`S' + S'ᵀ` and as many rows. -/
theorem IsSeifertMatrix.exists_curves_off_knot
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface K F ν) {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) :
    ∃ (x₀ : F) (a : Fin r → C(Circle, F)) (g : Fin r → FundamentalGroup F x₀)
      (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
      (S' : Matrix (Fin r) (Fin r) ℤ),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i z, (a i z : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier) ∧
      (∀ i, FundamentalGroup.RepresentsLoop (g i) (a i)) ∧
      (∀ i, b i = Additive.ofMul (Abelianization.of (g i))) ∧
      IsSeifertMatrix.OfCurves ν (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S' ∧
      (∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P.det ∧ S' = Pᵀ * S * P) ∧
      ((S' + S'ᵀ).map (Int.cast : ℤ → ℝ)).signature =
        ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature := by
  classical
  obtain ⟨⟨g₀, hType⟩, hint, hedge, hν, hunit, ho⟩ := h
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w hγ hw => (ho γ w hγ hw).1
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hFconn : ConnectedSpace F := hType.connectedSpace
  have hFpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  have hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier :=
    fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩
  obtain ⟨x₁, a₁, b₁, hsm₁, hb₁, hS⟩ := hS
  -- the rank of the first homology
  obtain ⟨x₂, a₂, b₂, hsm₂, hb₂⟩ := exists_basis_smooth_loops K.isClosed_carrier hF hint hedge hν
    hunit ho' hType hplanar
  obtain ⟨P₀, Q₀, hPQ, hQP, -⟩ := exists_matrix_eventually_curveLinkingNumber_eq_sum hF hint hedge
    hν hunit ho' a₁ b₁ hsm₁ hb₁ a₂ b₂ hsm₂ hb₂
  have hr : r = 2 * g₀ := by
    let e : (Fin (2 * g₀) → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) := Matrix.toLin'OfInv hQP hPQ
    simpa using e.finrank_eq.symm
  subst hr
  -- curves crossing in pairs, off the knot
  obtain ⟨α, β, hα, hβ, hαK, hβK, -, -, hgen⟩ :=
    exists_symplectic_curves_of_link K hint hedge hType 0
  let e : Fin g₀ ⊕ Fin g₀ ≃ Fin (2 * g₀) := finSumFinEquiv.trans (finCongr (two_mul g₀).symm)
  let a : Fin (2 * g₀) → C(Circle, F) := fun i => Sum.elim α β (e.symm i)
  have hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    intro i
    show ContDiff ℝ ∞ fun t : ℝ =>
      (Sum.elim α β (e.symm i) (Circle.exp t) : EuclideanSpace ℝ (Fin 3))
    rcases e.symm i with k | k
    exacts [hα k, hβ k]
  have haK : ∀ i z, (a i z : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier := by
    intro i z
    show (Sum.elim α β (e.symm i) z : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier
    rcases e.symm i with k | k
    exacts [hαK k z, hβK k z]
  choose g hg using fun i => FundamentalGroup.exists_representsLoop x₂ (a i)
  have hd : ∀ i : Fin 1, ∃ d : C(Circle, F),
      ∀ t : ℝ, (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = K i t := by
    intro i
    obtain ⟨d, hd⟩ := exists_circleMap_of_periodic (X := F)
      (f := fun t => (⟨K i t, IsSurfaceWithEdgeAt.mem
        (hedge _ (Set.mem_iUnion.2 ⟨i, t, rfl⟩)) (Set.mem_iUnion.2 ⟨i, t, rfl⟩)⟩ : F))
      ((K.contDiff i).continuous.subtype_mk _) (fun t => Subtype.ext (K.periodic i t))
    exact ⟨d, fun t => congrArg Subtype.val (hd t)⟩
  choose d hd using hd
  choose γd hγd using fun i => FundamentalGroup.exists_representsLoop x₂ (d i)
  have hclosure : Subgroup.closure (Set.range fun i => Abelianization.of (g i)) = ⊤ := by
    have h1 := hgen x₂ (fun k => g (e (Sum.inl k))) (fun k => g (e (Sum.inr k))) d γd
      (fun k => by simpa [a] using hg (e (Sum.inl k)))
      (fun k => by simpa [a] using hg (e (Sum.inr k))) hd hγd
    rw [eq_top_iff, ← h1]
    refine Subgroup.closure_mono ?_
    rintro _ ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨i, hi, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact absurd (Fin.ext (by omega)) hi
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range fun i =>
      Additive.ofMul (Abelianization.of (g i))) := by
    intro m _
    obtain ⟨v, hv⟩ := exists_sum_zsmul_eq_of_closure_eq_top g hclosure m
    rw [← hv]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  let b := basisOfTopLeSpanOfCardEqFinrank _ hspan (Module.finrank_eq_card_basis b₂).symm
  have hb : ∀ i, b i = Additive.ofMul (Abelianization.of (g i)) := fun i => by simp [b]
  obtain ⟨S', hS'⟩ := exists_isSeifertMatrixOfCurves hF hint hedge hν hunit ho'
    (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm
    (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2)
  obtain ⟨P, Q, hPQ', -, hev⟩ := exists_matrix_eventually_curveLinkingNumber_eq_sum hF hint hedge
    hν hunit ho' a₁ b₁ hsm₁ hb₁ a b hsm fun i => ⟨g i, hg i, hb i⟩
  have hcongr : S' = Pᵀ * S * P := by
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((hev.and hS').and hS).exists
    ext i k
    refine (h2 i k).trans ((h1 i k).trans ?_)
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : curveLinkingNumber (fun t => (a₁ j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (a₁ l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • ν (a₁ l (Circle.exp t))) = S j l := (h3 j l).symm
    rw [e, Matrix.transpose_apply, mul_assoc]
  refine ⟨x₂, a, g, b, S', hsm, haK, hg, hb, hS',
    ⟨P, (Matrix.isUnit_iff_isUnit_det P).1 (IsUnit.of_mul_eq_one _ hPQ'), hcongr⟩, ?_⟩
  have hsymm : ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_map,
      Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hP : IsUnit (P.map (Int.cast : ℤ → ℝ)).det := by
    have h1 : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 (IsUnit.of_mul_eq_one _ hPQ')
    have h2 := h1.map (Int.castRingHom ℝ)
    rwa [RingHom.map_det] at h2
  rw [← hsymm.signature_congr _ hP, hcongr]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add, add_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end Knot
