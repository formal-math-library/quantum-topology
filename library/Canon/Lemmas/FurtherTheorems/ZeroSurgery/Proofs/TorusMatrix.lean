/-
Torus bundles over the circle are those of matrices.
-/
import Canon.Lemmas.Checks.Manifold3.TorusBundleClassification
import Canon.Lemmas.CircleFibration.MappingTorus
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TorusMonodromy
import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Lemmas.Topology.MappingTorus.Isotopy
import Canon.Lemmas.TorusBundle.FirstHomology
import Canon.Lemmas.TorusBundle.Homeomorphic
import Canon.Surface.Wajnryb.Proofs.GenusOne
import Canon.Topology.FiberBundle.Classical

/-!
# The monodromy of a torus bundle

A closed oriented three-manifold that is a bundle of tori over the circle is the mapping torus of a
matrix in `SL(2, ℤ)`.  If its first homology is infinite cyclic, the trace of the matrix is `1` or
`3`.  The matrix is determined, up to conjugation in `GL(2, ℤ)` and inversion, by the quotients of
the fundamental group.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isPresentation_torusAutomorphism`: the matrix.
* `FurtherTheorems.ZeroSurgery.trace_eq_one_or_three`: its trace.
* `FurtherTheorems.ZeroSurgery.exists_conj_of_surjective`: a quotient that determines it.
* `FurtherTheorems.ZeroSurgery.exists_isPresentation_of_conj`: conjugate matrices have one mapping
  torus.
-/

open scoped Manifold ContDiff MatrixGroups
open Bundle Set Topology Matrix TorusBundle

namespace FurtherTheorems.ZeroSurgery

/-- A homeomorphism of a closed oriented surface of genus one that preserves orientation is
isotopic, in the coordinates of the torus, to a linear automorphism. -/
theorem exists_isotopicB_torusAutomorphism {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    (s : Surface.ClosedOriented S 1) {φ : S ≃ₜ S}
    (hφ : s.orientation.HomeomorphPreserves s.orientation φ) :
    ∃ (A : SL(2, ℤ)) (Φ : S ≃ₜ Circle × Circle), Homeomorph.IsotopicB φ
      ((Φ.trans (Manifold3.torusAutomorphism A).toHomeomorph).trans Φ.symm) := by
  obtain ⟨D, hD⟩ := Surface.Wajnryb.exists_diffeomorph_torus s
  obtain ⟨Λ, hΛ⟩ := Surface.Wajnryb.exists_equiv_specialLinearGroup s D.toHomeomorph
    (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => D.contMDiff.mdifferentiable (by simp) x) fun x _ => hD x)
  have hmem : φ ∈ Surface.homeoGroup s.orientation (∅ : Set S) :=
    Surface.mem_homeoGroup_empty hφ
  set Φ := D.toHomeomorph
  set A := Λ (QuotientGroup.mk ⟨φ, hmem⟩)
  set a : S ≃ₜ S := (Φ.trans (Manifold3.torusAutomorphism A).toHomeomorph).trans Φ.symm with ha
  have h1 := (((ContinuousMap.Homotopic.refl (a.symm : C(S, S))).comp
    (ContinuousMap.Homotopic.refl (Φ.symm : C(Circle × Circle, S)))).comp (hΛ ⟨φ, hmem⟩)).comp
      (ContinuousMap.Homotopic.refl (Φ : C(S, Circle × Circle)))
  have h2 : ((φ.trans a.symm : S ≃ₜ S) : C(S, S)).Homotopic (ContinuousMap.id S) := by
    convert h1 using 1
    · ext x
      show a.symm (φ x) = a.symm (Φ.symm (Φ (φ (Φ.symm (Φ x)))))
      rw [Φ.symm_apply_apply, Φ.symm_apply_apply]
    · ext x
      show x = a.symm (Φ.symm (Torus.monomialMap A.1 (Φ x)))
      rw [a.eq_symm_apply]
      rfl
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1
    (Surface.Wajnryb.isotopicThrough_one_of_homotopic s h2)
  refine ⟨A, Φ, ⟨⟨⟨⟨fun p => a (K p), a.continuous.comp K.continuous⟩, fun x => ?_, fun x => ?_⟩,
    fun t => ?_⟩⟩⟩
  · exact (congrArg a (hK0 x)).trans (a.apply_symm_apply _)
  · exact congrArg a (hK1 x)
  · obtain ⟨k, -, hk⟩ := hK t
    convert (k.trans a).isHomeomorph using 1
    exact funext fun x => congrArg a (hk x).symm

/-- **The monodromy of a torus bundle.**  A closed oriented three-manifold that is a bundle over the
circle with torus fibres is the mapping torus of a linear automorphism of the torus. -/
theorem exists_isPresentation_torusAutomorphism {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {F : Type*} [TopologicalSpace F]
    (hF : Surface.IsOfType F 1 0 0) {p : C(M, Circle)} (hp : Bundle.IsFiberBundle F p) :
    ∃ (A : SL(2, ℤ)) (q : (Circle × Circle) × ℝ → M),
      MappingTorusB.IsPresentation (Manifold3.torusAutomorphism A).toHomeomorph q := by
  have := hF.connectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨x₀⟩ : Nonempty M := ConnectedSpace.toNonempty
  obtain ⟨e₀, he₀⟩ := hp (p x₀)
  let ε₀ : ↥(p ⁻¹' {p x₀}) ≃ₜ F := e₀.preimageSingletonHomeomorph he₀
  have : ConnectedSpace ↥(p ⁻¹' {p x₀}) := ε₀.symm.surjective.connectedSpace ε₀.symm.continuous
  obtain ⟨φ, q, hq⟩ := Topology.CircleBundle.exists_isPresentation p (fun b => by
    obtain ⟨e, he⟩ := hp b
    exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph he).symm, he⟩) x₀
  let s := Surface.flatTorusClosedOriented
  have := s.isOfType.connectedSpace
  obtain ⟨e₁⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hF
  obtain ⟨e₂⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard s.isOfType
  have hq' := hq.conj_homeomorph
    (((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ _)).trans
      (Homeomorph.Set.univ _)).trans ((ε₀.trans e₁).trans e₂.symm))
  obtain ⟨A, Φ, hA⟩ := exists_isotopicB_torusAutomorphism s
    (FurtherProofs.InstantonKnot.homeomorphPreserves_of_isPresentation s.orientation o hq')
  obtain ⟨r, hr⟩ := hq'.exists_isPresentation_of_isotopicB hA
  have h := hr.conj_homeomorph Φ
  rw [show (Φ.symm.trans ((Φ.trans (Manifold3.torusAutomorphism A).toHomeomorph).trans
    Φ.symm)).trans Φ = (Manifold3.torusAutomorphism A).toHomeomorph from
      Homeomorph.ext fun x => by simp] at h
  exact ⟨A, _, h⟩

/-- If the product of the integers with an abelian group is infinite cyclic, the group is
trivial. -/
theorem subsingleton_of_int_prod {Q : Type*} [AddCommGroup Q] (e : ℤ × Q ≃+ ℤ) :
    Subsingleton Q := by
  have h0 : e (1, 0) ≠ 0 := fun h => by
    have := congrArg Prod.fst ((map_eq_zero_iff e e.injective).1 h)
    exact one_ne_zero this
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ x : Q, x = 0 from (h x).trans (h y).symm
  intro x
  have h1 : e (0, x) • (1, 0) - e (1, 0) • (0, x) = (0 : ℤ × Q) := by
    refine (map_eq_zero_iff e e.injective).1 ?_
    rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have h2 : e (0, x) = 0 := by simpa using congrArg Prod.fst h1
  exact congrArg Prod.snd ((map_eq_zero_iff e e.injective).1 h2)

/-- If the first homology of a torus bundle is infinite cyclic, the trace of its monodromy is `1`
or `3`. -/
theorem trace_eq_one_or_three {M : Type*} [TopologicalSpace M] {A : SL(2, ℤ)}
    {q : (Circle × Circle) × ℝ → M}
    (hq : MappingTorusB.IsPresentation (Manifold3.torusAutomorphism A).toHomeomorph q) {x : M}
    (E : Abelianization (FundamentalGroup M x) ≃* Multiplicative ℤ) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) = 3 := by
  obtain ⟨E'⟩ := nonempty_abelianization_fundamentalGroup isOpenQuotientMap_torusProj
    torusProj_eq_iff (torusAutomorphism_torusProj A) hq x
  have := subsingleton_of_int_prod (MulEquiv.toAdditive (E'.symm.trans E))
  have hs : Function.Surjective ((A : Matrix (Fin 2) (Fin 2) ℤ) - 1).mulVec := fun v => by
    obtain ⟨w, hw⟩ := (QuotientAddGroup.eq_zero_iff (N := monodromyDefect A) v).1
      (Subsingleton.elim _ _)
    exact ⟨w, hw⟩
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hs
  have h1 := congrArg Matrix.det hB
  rw [Matrix.det_mul, Matrix.det_one] at h1
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet h1
  rw [Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, sub_zero, one_ne_zero] at h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
  · left; linarith
  · right; linarith

/-- A homomorphism onto the group of a torus bundle from that of another whose monodromy has not
trace two makes the monodromies conjugate in `GL(2, ℤ)`, up to inversion. -/
theorem exists_conj_of_surjective {A B : SL(2, ℤ)}
    (hA : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2) {φ : Deck A →* Deck B}
    (hφ : Function.Surjective φ) :
    ∃ P : GL (Fin 2) ℤ,
      P * SpecialLinearGroup.toGL A * P⁻¹ = SpecialLinearGroup.toGL B ∨
        P * SpecialLinearGroup.toGL A * P⁻¹ = (SpecialLinearGroup.toGL B)⁻¹ := by
  obtain ⟨P, hP⟩ := Deck.exists_matrix_of_hom hA φ
  set k := (φ ⟨0, 1⟩).deg with hk
  have hdeg : ∀ g, (φ g).deg = g.deg * k := fun g => by
    rw [Deck.eq_translation_mul_zpow g, map_mul, map_zpow, Deck.deg_mul, hP, Deck.deg_zpow,
      ← Deck.eq_translation_mul_zpow, zero_add]
  have hk1 : k = 1 ∨ k = -1 := by
    obtain ⟨g, hg⟩ := hφ ⟨0, 1⟩
    exact (Int.eq_one_or_neg_one_of_mul_eq_one' ((hdeg g).symm.trans (congrArg Deck.deg hg))).elim
      (fun e => .inl e.2) fun e => .inr e.2
  have hs : Function.Surjective P.mulVec := fun v => by
    obtain ⟨g, hg⟩ := hφ ⟨v, 0⟩
    have h0 : g.deg = 0 :=
      (mul_eq_zero.1 ((hdeg g).symm.trans (congrArg Deck.deg hg))).resolve_right
        (by rcases hk1 with h | h <;> rw [h] <;> decide)
    refine ⟨g.vec, ?_⟩
    rw [show g = ⟨g.vec, 0⟩ from Deck.ext rfl h0, hP] at hg
    exact congrArg Deck.vec hg
  obtain ⟨Q, hQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hs
  let Pu : GL (Fin 2) ℤ := ⟨P, Q, hQ, mul_eq_one_comm.1 hQ⟩
  have hconj : Pu * SpecialLinearGroup.toGL A * Pu⁻¹ = SpecialLinearGroup.toGL (B ^ k) := by
    rw [mul_inv_eq_iff_eq_mul]
    exact Units.ext (Deck.matrix_mul_eq_of_hom φ hP)
  refine ⟨Pu, ?_⟩
  rcases hk1 with e | e <;> rw [e] at hconj
  · exact Or.inl (by simpa using hconj)
  · exact Or.inr (by simpa using hconj)

/-- Matrices that are conjugate in `GL(2, ℤ)`, up to inversion, have one mapping torus. -/
theorem exists_isPresentation_of_conj {M : Type*} [TopologicalSpace M] {A B : SL(2, ℤ)}
    {q : (Circle × Circle) × ℝ → M}
    (hq : MappingTorusB.IsPresentation (Manifold3.torusAutomorphism A).toHomeomorph q)
    {P : GL (Fin 2) ℤ} (hP : P * SpecialLinearGroup.toGL A * P⁻¹ = SpecialLinearGroup.toGL B ∨
      P * SpecialLinearGroup.toGL A * P⁻¹ = (SpecialLinearGroup.toGL B)⁻¹) :
    ∃ r : (Circle × Circle) × ℝ → M,
      MappingTorusB.IsPresentation (Manifold3.torusAutomorphism B).toHomeomorph r := by
  have h1 := hq.conj (Checks.TorusBundleClassification.latticeHomeomorph P)
  have h2 : ∀ C : GL (Fin 2) ℤ, P * SpecialLinearGroup.toGL A * P⁻¹ = C →
      Checks.TorusBundleClassification.latticeHomeomorph P *
        (Manifold3.torusAutomorphism A).toHomeomorph *
          (Checks.TorusBundleClassification.latticeHomeomorph P)⁻¹ =
            Checks.TorusBundleClassification.latticeHomeomorph C := fun C hC => by
    rw [mul_inv_eq_iff_eq_mul, ← Checks.TorusBundleClassification.latticeHomeomorph_toGL,
      ← Checks.TorusBundleClassification.latticeHomeomorph_mul,
      ← Checks.TorusBundleClassification.latticeHomeomorph_mul, ← hC, inv_mul_cancel_right]
  rcases hP with h | h
  · rw [h2 _ h, Checks.TorusBundleClassification.latticeHomeomorph_toGL] at h1
    exact ⟨_, h1⟩
  · have h3 := h1.inv
    rw [h2 _ h, inv_eq_of_mul_eq_one_right (show
      Checks.TorusBundleClassification.latticeHomeomorph (SpecialLinearGroup.toGL B)⁻¹ *
        (Manifold3.torusAutomorphism B).toHomeomorph = 1 by
          rw [← Checks.TorusBundleClassification.latticeHomeomorph_toGL,
            ← Checks.TorusBundleClassification.latticeHomeomorph_mul, inv_mul_cancel]
          exact Homeomorph.ext Checks.TorusBundleClassification.linMap_one_apply)] at h3
    exact ⟨_, h3⟩

end FurtherTheorems.ZeroSurgery
