/-
The one structure of a three-manifold without classes modulo two that is its own conjugate.
-/
import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Classification
import Canon.Lemmas.FurtherTheory.ChargeChern.IndependentFields
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.FrameExists
import Canon.Lemmas.Topology.SpinorTurn

/-!
# Structures that are their own conjugates

The class in second cohomology of a field without zeros in a frame changes its sign with the field,
since the spinors of opposite vectors are orthogonal. So the double of the class of a structure that
is its own conjugate is zero. Without classes of degree one modulo two the class itself is zero, and
there is only one such structure, that of the fields of a frame.

## Main results

* `FurtherProofs.FloerNaturality.exists_cochain_neg`: the cochains of opposite maps;
* `FurtherProofs.FloerNaturality.existsUnique_conj_eq_self`: one structure is its own conjugate.
-/

open CategoryTheory Simplicial Set AlgebraicTopology SingularSimplex PoleDegree EulerVect
  FloerAnalysis.SpinClass SpinorCocycle ComplexConjugate
open scoped Real Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The orthogonal pair depends continuously on the pair. -/
theorem continuous_orth : Continuous orth := by
  unfold orth
  fun_prop

/-- The factor of the orthogonal pairs of two spinors. -/
theorem spinorFactor_orth {v : ℝ × ℂ} (hv : v ≠ 0) {s s' : ℂ × ℂ} (h : IsSpinor v s) (hs : s ≠ 0)
    (h' : IsSpinor v s') : spinorFactor (orth s) (orth s') = conj (spinorFactor s s') := by
  have h1 : ∀ c : ℂ, orth (c * s.1, c * s.2) = (conj c * (orth s).1, conj c * (orth s).2) :=
    fun c => by simp [orth]
  conv_lhs => rw [eq_spinorFactor hv h hs h', h1]
  exact spinorFactor_mul (orth_ne_zero hs) _

/-- A conjugate function turns back. -/
theorem logTurn_conj {n : ℕ} {f : stdSimplex ℝ (Fin (n + 1)) → ℂ} (hf : Continuous f)
    (h0 : ∀ t, f t ≠ 0) (a b : stdSimplex ℝ (Fin (n + 1))) :
    logTurn (fun t => conj (f t)) a b = -logTurn f a b := by
  have := simplyConnectedSpace_stdSimplex n
  obtain ⟨l, hl, hle⟩ := exists_log hf h0
  rw [logTurn_eq hl hle, logTurn_eq (l := fun t => conj (l t)) (Complex.continuous_conj.comp hl)
    fun t => by rw [Complex.exp_conj, hle]]
  simp only [Complex.conj_im]
  ring

/-- Differences along the boundary of a triangle cancel. -/
theorem sum_stdFace_sub (A : stdSimplex ℝ (Fin 3) → ℝ) :
    ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) • (A (stdFace i (stdSimplex.vertex 1)) -
      A (stdFace i (stdSimplex.vertex 0))) = 0 := by
  simp only [Fin.sum_univ_three, stdFace, ContinuousMap.coe_mk, stdSimplex.map_vertex,
    show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide,
    Fin.val_zero, Fin.val_one, Fin.val_two, zsmul_eq_mul]
  push_cast
  ring

section Edges

variable {p : C(stdSimplex ℝ (Fin 2), ℝ × ℂ)} (h0 : ∀ t, p t ≠ 0)
  {L : stdSimplex ℝ (Fin 2) → ℂ × ℂ} (hL : Continuous L)
  (hx : ∀ t, IsSpinor (p t) (L t) ∧ L t ≠ 0)
include h0 hL hx

/-- The factor of a lift of an edge is continuous and has no zero. -/
theorem continuous_spinorFactor_edgeLift :
    (Continuous fun t => spinorFactor (edgeLift p t) (L t)) ∧
      ∀ t, spinorFactor (edgeLift p t) (L t) ≠ 0 := by
  obtain ⟨he, hex, -⟩ := edgeLift_spec h0
  exact ⟨continuousOn_univ.1 (continuousOn_spinorFactor he.continuousOn hL.continuousOn
    fun t _ => (hex t).2), fun t =>
      spinorFactor_ne_zero (h0 t) (hex t).1 (hex t).2 (hx t).1 (hx t).2⟩

/-- The turn of the orthogonal lift of the opposite edge. -/
theorem edgeTurn_orth :
    edgeTurn (-p) (orth ∘ L) = edgeTurn (-p) (orth ∘ edgeLift p) - edgeTurn p L := by
  obtain ⟨he, hex, -⟩ := edgeLift_spec h0
  obtain ⟨hc, hc0⟩ := continuous_spinorFactor_edgeLift h0 hL hx
  rw [edgeTurn_of_factor (p := -p) (fun t => neg_ne_zero.2 (h0 t)) (continuous_orth.comp he)
    (continuous_orth.comp hL) (fun t => ⟨(hex t).1.orth, orth_ne_zero (hex t).2⟩)
    fun t => ⟨(hx t).1.orth, orth_ne_zero (hx t).2⟩, sub_eq_add_neg, edgeTurn.eq_1 p,
    ← logTurn_conj hc hc0]
  congr 2
  funext t
  exact spinorFactor_orth (h0 t) (hex t).1 (hex t).2 (hx t).1

/-- The turn of a lift of an edge is the difference of arguments at the ends up to an integer. -/
theorem exists_edgeTurn_sub : ∃ k : ℤ, (k : ℝ) = edgeTurn p L -
    (Complex.arg (spinorFactor (spinorAt (p (stdSimplex.vertex 1))) (L (stdSimplex.vertex 1))) /
      (2 * π) - Complex.arg (spinorFactor (spinorAt (p (stdSimplex.vertex 0)))
        (L (stdSimplex.vertex 0))) / (2 * π)) := by
  obtain ⟨hc, hc0⟩ := continuous_spinorFactor_edgeLift h0 hL hx
  obtain ⟨k, hk⟩ := exists_logTurn_sub_arg hc hc0 (stdSimplex.vertex 0) (stdSimplex.vertex 1)
  rw [(edgeLift_spec h0).2.2, (edgeLift_spec h0).2.2] at hk
  exact ⟨k, hk⟩

end Edges

section Cochains

variable {X : Type*} [TopologicalSpace X] {G : C(X, ℝ × ℂ)} (h0 : ∀ x, G x ≠ 0)
include h0

/-- The cochain of a map without zeros is read on any lift. -/
theorem cast_cochain (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌)
    {L : stdSimplex ℝ (Fin 3) → ℂ × ℂ} (hL : Continuous L)
    (hx : ∀ t, IsSpinor (G (toMap σ t)) (L t) ∧ L t ≠ 0) :
    (cochain G σ : ℝ) = triangleTurn (G.comp (toMap σ)) L := by
  set p := G.comp (toMap σ)
  have hp : ∀ t, p t ≠ 0 := fun t => h0 _
  obtain ⟨hc, hcx⟩ := (exists_simplexLift p hp).choose_spec
  choose k hk using fun i : Fin 3 => exists_edgeTurn_sub (p := p.comp (stdFace i)) (fun t => hp _)
    (hL.comp (stdFace i).continuous) fun t => hx _
  have key : triangleTurn p L = ((∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) • k i : ℤ) : ℝ) := by
    have h := sum_stdFace_sub fun t =>
      Complex.arg (spinorFactor (spinorAt (p t)) (L t)) / (2 * π)
    rw [triangleTurn, ← sub_eq_zero, ← h, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_id, hk]
    simp only [ContinuousMap.comp_apply, Function.comp_apply]
    ring
  rw [cochain, dif_pos hp, triangleTurn_eq hp hL hc hx hcx, key, round_intCast]

/-- **The cochains of opposite maps** are opposite up to a coboundary. -/
theorem exists_cochain_neg : ∃ η, cochain G + cochain (-G) = singularCoboundary ℤ X ℤ 1 η := by
  have h0' : ∀ x, (-G) x ≠ 0 := fun x => neg_ne_zero.2 (h0 x)
  have hk : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, ∃ k : ℤ, (k : ℝ) =
      edgeTurn (-G.comp (toMap σ)) (orth ∘ edgeLift (G.comp (toMap σ))) -
        (Complex.arg (spinorFactor (spinorAt (-G (toMap σ (stdSimplex.vertex 1))))
          (orth (spinorAt (G (toMap σ (stdSimplex.vertex 1)))))) / (2 * π) -
        Complex.arg (spinorFactor (spinorAt (-G (toMap σ (stdSimplex.vertex 0))))
          (orth (spinorAt (G (toMap σ (stdSimplex.vertex 0)))))) / (2 * π)) := fun σ => by
    obtain ⟨he, hex, hev⟩ := edgeLift_spec (p := G.comp (toMap σ)) fun t => h0 _
    obtain ⟨k, hk⟩ := exists_edgeTurn_sub (p := -G.comp (toMap σ)) (fun t => h0' _)
      (continuous_orth.comp he) fun t => ⟨(hex t).1.orth, orth_ne_zero (hex t).2⟩
    refine ⟨k, hk.trans ?_⟩
    simp only [Function.comp_apply, hev]
    rfl
  choose η hη using hk
  refine ⟨η, funext fun σ => Int.cast_injective (α := ℝ) ?_⟩
  obtain ⟨L, hL, hx⟩ := exists_simplexLift (G.comp (toMap σ)) fun t => h0 _
  have h3 := sum_stdFace_sub fun t => Complex.arg (spinorFactor (spinorAt (-G (toMap σ t)))
    (orth (spinorAt (G (toMap σ t))))) / (2 * π)
  rw [Pi.add_apply, Int.cast_add, cast_cochain h0 σ hL hx,
    cast_cochain h0' σ (continuous_orth.comp hL) fun t => ⟨(hx t).1.orth, orth_ne_zero (hx t).2⟩]
  show _ = ((∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
    η ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) : ℤ) : ℝ)
  rw [triangleTurn, triangleTurn, ← Finset.sum_add_distrib, ← sub_eq_zero, ← h3, Int.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : edgeTurn (((-G).comp (toMap σ)).comp (stdFace i)) ((orth ∘ L) ∘ stdFace i) = _ :=
    edgeTurn_orth (p := (G.comp (toMap σ)).comp (stdFace i)) (L := L ∘ stdFace i) (fun t => h0 _)
      (hL.comp (stdFace i).continuous) fun t => hx _
  rw [h4, smul_eq_mul, Int.cast_mul, hη, toMap_δ_eq]
  simp only [zsmul_eq_mul, ContinuousMap.comp_apply, ContinuousMap.comp_assoc]
  ring

end Cochains

/-- A cochain whose double is a coboundary is one itself when there are no classes modulo two one
degree below. -/
theorem exists_coboundary_of_add_self {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : Subsingleton (singularCohomologyB (ZMod 2) X (ZMod 2) (n + 1)))
    {α : singularCochain X ℤ (n + 1 + 1)} {η : singularCochain X ℤ (n + 1)}
    (hη : singularCoboundary ℤ X ℤ (n + 1) η = α + α) :
    ∃ γ, singularCoboundary ℤ X ℤ (n + 1) γ = α := by
  have hcast : ∀ (n : ℕ) (ψ : singularCochain X ℤ n),
      singularCoboundary (ZMod 2) X (ZMod 2) n (fun s => (ψ s : ZMod 2)) =
        fun s => ((singularCoboundary ℤ X ℤ n ψ s : ℤ) : ZMod 2) := fun n ψ =>
    funext fun s => by
      simp only [singularCoboundary_apply_eq_sum, Int.cast_sum, zsmul_eq_mul, Int.cast_mul,
        Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hc : (fun s => (η s : ZMod 2)) ∈ singularCocyclesB (ZMod 2) X (ZMod 2) (n + 1) :=
    mem_singularCocycles_iff.2 (by
      rw [hcast, hη]
      exact funext fun s => by
        rw [Pi.add_apply, ← two_mul, Int.cast_mul]
        exact zero_mul _)
  obtain ⟨ξ, hξ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (Subsingleton.elim (α := singularCohomologyB (ZMod 2) X (ZMod 2) (n + 1))
      (Submodule.Quotient.mk ⟨_, hc⟩) 0))
  choose ψ hψ using fun s => ZMod.intCast_surjective (ξ s)
  obtain rfl : (fun s => (ψ s : ZMod 2)) = ξ := funext hψ
  rw [hcast] at hξ
  choose γ hγ using fun s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (congrFun hξ s)
  refine ⟨γ, ?_⟩
  have h2 := congrArg (singularCoboundary ℤ X ℤ (n + 1))
    (show η - singularCoboundary ℤ X ℤ n ψ = (2 : ℤ) • γ from funext hγ)
  rw [map_sub, hη, singularCoboundary_sq_apply, sub_zero, map_zsmul, ← two_zsmul] at h2
  exact (smul_right_injective _ (two_ne_zero (α := ℤ)) h2).symm

/-- **One structure is its own conjugate** on a three-manifold without classes of degree one modulo
two. -/
theorem existsUnique_conj_eq_self (X : FloerAnalysis.BasedThreeManifold)
    (h : Subsingleton (singularCohomologyB (ZMod 2) X.carrier (ZMod 2) 1)) :
    ∃! s : X.SpinClass, SmoothEulerStructure.conj s = s := by
  obtain ⟨e, he⟩ := DInvariant.FloerAnalysis.SpinClass.exists_isLocalFrameOn X.orientation
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace X.orientation (n := 3)
    (by simp)
  have hμ0 : singularChainBoundary X.carrier 3 μ = 0 := by
    have h := hμ.2.1
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set _))) h h
  -- the double of the class of such a structure
  have key : ∀ (u : ∀ x : X.carrier, TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      SmoothEulerStructure.conj (SmoothEulerStructure.mk u hu) = SmoothEulerStructure.mk u hu →
        cochain (fieldMap he u hu) + cochain (fieldMap he u hu) ∈
          singularCoboundariesB ℤ X.carrier ℤ 2 := fun u hu hc => by
    rw [SmoothEulerStructure.conj_mk_eq_mk_neg hu] at hc
    have h1 := capChain_sub_mem_of_homologous he hu hu.neg (Quotient.exact hc.symm) hμ0
    have h2 : fieldMap he _ hu.neg = -fieldMap he u hu := ContinuousMap.ext fun x => by
      show frameCoord he x (-u x) = -frameCoord he x (u x)
      simp [frameCoord, Prod.ext_iff, Complex.ext_iff]
    obtain ⟨η, hη⟩ := exists_cochain_neg (fieldMap_ne_zero he hu)
    rw [h2, ← capChain_sub_left] at h1
    have h3 := hμ.mem_singularCoboundaries_of_capChain_eq_boundary (p := 1) (q := 0) rfl
      (mem_singularCocycles_iff.2 (by
        rw [map_sub, singularCoboundary_cochain_fieldMap,
          singularCoboundary_cochain_eq_zero _ fun x => neg_ne_zero.2 (fieldMap_ne_zero he hu x),
          sub_self])) h1
    have h4 : cochain (fieldMap he u hu) + cochain (fieldMap he u hu) =
      (cochain (fieldMap he u hu) - cochain (-fieldMap he u hu)) +
        (cochain (fieldMap he u hu) + cochain (-fieldMap he u hu)) := by abel
    rw [h4, hη]
    exact add_mem h3 (mem_singularCoboundaries_succ_iff.2 ⟨η, rfl⟩)
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · have hc : ∀ i, Continuous fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 3) X.carrier) := fun i =>
      (contMDiffOn_univ.1 (he.contMDiffOn i)).continuous
    refine ⟨_, FurtherTheory.ChargeChern.conj_mk_eq_self (u := e 0) (w := e 1)
      ⟨hc 0, fun x h0 => ?_, fun x hx => ?_⟩ (hc 1) fun x a b hab => ?_⟩
    · exact (he.linearIndependent (mem_univ x)).ne_zero 0 h0
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
    · have h1 := Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ x)) ![a, b, 0]
        (by simpa [Fin.sum_univ_three] using hab)
      exact ⟨h1 0, h1 1⟩
  · obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
    obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep t
    obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (sub_mem (key u hu hs) (key v hv ht))
    obtain ⟨γ, hγ⟩ := exists_coboundary_of_add_self h (hη.trans (by
      show _ = (cochain (fieldMap he u hu) - cochain (fieldMap he v hv)) +
        (cochain (fieldMap he u hu) - cochain (fieldMap he v hv))
      abel))
    exact mk_eq_mk_of_capChain_sub_mem he hu hv hμ
      (exists_singularChainBoundary_eq_capChain_sub_left 1 2 3 rfl
        (mem_singularCoboundaries_succ_iff.2 ⟨γ, hγ⟩) μ hμ0)

end FurtherProofs.FloerNaturality

end
