/-
Odd Khovanov complexes with the same relations between their arrows.
-/
import Canon.Lemmas.Khovanov.Odd.CubeVectorIso
import Canon.Lemmas.Khovanov.Odd.PointIndependence
import Canon.Lemmas.Khovanov.Odd.AnticommutingHomology
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The odd complex from the relations between the arrows

The free group on the circles of a state is presented by the arrows of the state and the pieces
of the code, the relations being those between the arrows alone, and this presentation is
natural along the edges modulo their vectors.  So two codes with corresponding crossings, as
many pieces, and in every state the same relations between the arrows have isomorphic odd
Khovanov homology: it is determined by these relations and by the signs of the crossings.

* `KhovanovOdd.circlePresentation`: the presentation.
* `KhovanovOdd.exists_cubeVectorIso`: the isomorphism of circle vectors.
* `KhovanovOdd.nonempty_homologyEquiv_of_arrowKernel`: the homology.
-/

namespace KhovanovOdd

open Diagram OddKhovanov Function

universe u

variable {D D' : PD}

/-- The presentation of the circles of a state by its arrows and the chosen circles of the
pieces. -/
noncomputable def circlePresentation (a : Arrows D) (s : D.State) :
    (D.Crossing → ℤ) × (Piece D →₀ ℤ) →ₗ[ℤ] (D.Circle s →₀ ℤ) :=
  (arrowSum a s).coprod (Finsupp.lmapDomain ℤ ℤ (pieceCircle s))

/-- The presentation is onto. -/
theorem circlePresentation_surjective (a : Arrows D) (s : D.State) :
    Surjective (circlePresentation a s) := fun v => by
  obtain ⟨x, hx⟩ := sub_section_mem_range a s v
  refine ⟨(x, Finsupp.lmapDomain ℤ ℤ (circlePiece s) v), ?_⟩
  rw [circlePresentation, LinearMap.coprod_apply, hx, sub_add_cancel]

/-- Its relations are those between the arrows. -/
theorem circlePresentation_eq_zero (a : Arrows D) (s : D.State) (x : D.Crossing → ℤ)
    (p : Piece D →₀ ℤ) :
    circlePresentation a s (x, p) = 0 ↔ arrowSum a s x = 0 ∧ p = 0 := by
  constructor
  · intro h
    rw [circlePresentation, LinearMap.coprod_apply] at h
    have hp : p = 0 := by
      have e := congrArg (Finsupp.lmapDomain ℤ ℤ (circlePiece s)) h
      rw [map_add, arrowSum_apply, map_sum, map_zero,
        Finset.sum_eq_zero fun b _ => by rw [map_smul, pieceMap_arrowVec, smul_zero], zero_add,
        Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
        show circlePiece s ∘ pieceCircle s = id from funext (circlePiece_pieceCircle s),
        Finsupp.mapDomain_id] at e
      exact e
    refine ⟨?_, hp⟩
    rwa [hp, map_zero, add_zero] at h
  · rintro ⟨hx, rfl⟩
    rw [circlePresentation, LinearMap.coprod_apply, hx, map_zero, add_zero]

/-- The presentation is natural along an edge, modulo the vector of the edge. -/
theorem transfer_circlePresentation (a : Arrows D) {s t : D.State} {c : D.Crossing}
    (hc : s c = false) (ht : t = update s c true) (z : (D.Crossing → ℤ) × (Piece D →₀ ℤ)) :
    Finsupp.lmapDomain ℤ ℤ (circleTransfer D s t) (circlePresentation a s z) -
      circlePresentation a t z ∈ Submodule.span ℤ {arrowVec a t c} := by
  subst ht
  obtain ⟨x, p⟩ := z
  simp only [circlePresentation, LinearMap.coprod_apply, map_add, add_sub_add_comm]
  refine Submodule.add_mem _ ?_ ?_
  · rw [arrowSum_apply, arrowSum_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ (transfer_arrowVec a hc b)
  · induction p using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hf hg
    | single q r =>
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [← Finsupp.smul_single_one _ r, ← Finsupp.smul_single_one (pieceCircle _ q) r, ← smul_sub]
      refine Submodule.smul_mem _ r ?_
      rcases q with q | l
      · exact transfer_dartCircle a hc (q.out, 0)
      · show Finsupp.single (D.loopCircle _ l) (1 : ℤ) - Finsupp.single (D.loopCircle _ l) 1 ∈ _
        rw [sub_self]
        exact Submodule.zero_mem _

/-- **The same relations between the arrows give isomorphic circle vectors.** -/
theorem exists_cubeVectorIso (a : Arrows D) (a' : Arrows D') (e : D.Crossing ≃ D'.Crossing)
    (θ : Piece D ≃ Piece D')
    (hker : ∀ s x, arrowSum a s x = 0 ↔
      arrowSum a' (e.arrowCongr (Equiv.refl Bool) s) (x ∘ e.symm) = 0) :
    ∃ I : CubeVectorIso a a', I.crossing = e := by
  classical
  set σ := e.arrowCongr (Equiv.refl Bool) with hσ
  let Z := (LinearEquiv.funCongrLeft ℤ ℤ e.symm).prodCongr (Finsupp.domLCongr (R := ℤ) (M := ℤ) θ)
  let G : ∀ s, (D.Crossing → ℤ) × (Piece D →₀ ℤ) →ₗ[ℤ] (D'.Circle (σ s) →₀ ℤ) :=
    fun s => circlePresentation a' (σ s) ∘ₗ Z.toLinearMap
  have hG : ∀ s, Surjective (G s) := fun s =>
    (circlePresentation_surjective a' (σ s)).comp Z.surjective
  have hk : ∀ s, LinearMap.ker (circlePresentation a s) = LinearMap.ker (G s) := by
    intro s
    ext ⟨x, p⟩
    simp only [LinearMap.mem_ker, G, Z, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.prodCongr_apply, circlePresentation_eq_zero, LinearEquiv.map_eq_zero_iff]
    rw [hker]
    rfl
  let f := fun s => ((circlePresentation a s).quotKerEquivOfSurjective
      (circlePresentation_surjective a s)).symm.trans ((Submodule.quotEquivOfEq _ _ (hk s)).trans
        ((G s).quotKerEquivOfSurjective (hG s)))
  have hf : ∀ s z, f s (circlePresentation a s z) = G s z := by
    intro s z
    simp only [f, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
      Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  have harrow : ∀ s c, f s (arrowVec a s c) = arrowVec a' (σ s) (e c) := by
    intro s c
    have h1 : circlePresentation a s (Pi.single c 1, 0) = arrowVec a s c := by
      rw [circlePresentation, LinearMap.coprod_apply, map_zero, add_zero, arrowSum,
        Fintype.linearCombination_apply_single, one_smul]
    rw [← h1, hf]
    show circlePresentation a' (σ s) (Z (Pi.single c 1, 0)) = _
    have h2 : Z (Pi.single c 1, 0) = (Pi.single (e c) 1, 0) := by
      refine Prod.ext ?_ (LinearEquiv.map_zero (Finsupp.domLCongr (R := ℤ) (M := ℤ) θ))
      funext x
      show (Pi.single c (1 : ℤ) : D.Crossing → ℤ) (e.symm x) =
        (Pi.single (e c) (1 : ℤ) : D'.Crossing → ℤ) x
      by_cases h : x = e c
      · subst h
        rw [e.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (by rw [← h', e.apply_symm_apply])]
    rw [h2, circlePresentation, LinearMap.coprod_apply, map_zero, add_zero, arrowSum,
      Fintype.linearCombination_apply_single, one_smul]
  refine ⟨⟨e, f, harrow, fun s c hc v => ?_⟩, rfl⟩
  obtain ⟨z, rfl⟩ := circlePresentation_surjective a s v
  set t := update s c true with ht
  have hc' : σ s (e c) = false := by simpa [σ] using hc
  have ht' : σ t = update (σ s) (e c) true := by
    funext x
    obtain ⟨x, rfl⟩ := e.surjective x
    by_cases h : x = c
    · subst h
      simp [σ, ht]
    · simp [σ, ht, update_of_ne h, update_of_ne (e.injective.ne h)]
  have h1 : f t (Finsupp.lmapDomain ℤ ℤ (circleTransfer D s t) (circlePresentation a s z)) -
      G t z ∈ Submodule.span ℤ {arrowVec a' (σ t) (e c)} := by
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.1 (transfer_circlePresentation a hc ht z)
    rw [← hf, ← map_sub, ← hn, map_smul, harrow]
    exact Submodule.smul_mem _ n (Submodule.mem_span_singleton_self _)
  have h2 := transfer_circlePresentation a' hc' ht' (Z z)
  show f t _ - Finsupp.lmapDomain ℤ ℤ (circleTransfer D' (σ s) (σ t))
    (f s (circlePresentation a s z)) ∈ _
  rw [hf]
  have e12 := Submodule.sub_mem _ h1 h2
  rw [show G t z = circlePresentation a' (σ t) (Z z) from rfl, sub_sub_sub_cancel_right] at e12
  exact e12

/-- **Odd Khovanov homology is determined by the relations between the arrows.**  Two oriented
codes with corresponding crossings of equal signs, corresponding pieces and, for some arrows,
the same relations between the arrows in every state have isomorphic odd Khovanov homology, for
all arrows and anticommuting signs, over every ring. -/
theorem nonempty_homologyEquiv_of_arrowKernel (R : Type u) [CommRing R] {a : Arrows D}
    {a₀ : Arrows D'} (e : D.Crossing ≃ D'.Crossing) (θ : Piece D ≃ Piece D')
    (hker : ∀ s x, arrowSum a s x = 0 ↔
      arrowSum a₀ (e.arrowCongr (Equiv.refl Bool) s) (x ∘ e.symm) = 0)
    (o : D.Orientation) (o' : D'.Orientation) (hsign : ∀ c, D'.sign o' (e c) = D.sign o c)
    {a' : Arrows D'} {ε : OddKhovanov.Edge D → ℤˣ} {ε' : OddKhovanov.Edge D' → ℤˣ}
    (hε : IsAnticommuting a ε) (hε' : IsAnticommuting a' ε') (i j : ℤ) :
    Nonempty (homology R D o a ε i j ≃ₗ[R] homology R D' o' a' ε' i j) := by
  obtain ⟨I, rfl⟩ := exists_cubeVectorIso a a₀ e θ hker
  obtain ⟨ε₀, hε₀, h⟩ := I.exists_isAnticommuting_homology (R := R) o o' hsign hε
  obtain ⟨e₁⟩ := h i j
  obtain ⟨k, η, hη, hk, h₂⟩ := exists_pointHomology_of_isAnticommuting R o' a₀ ε₀ hε₀
  obtain ⟨k', η', hη', hk', h₃⟩ := exists_pointHomology_of_isAnticommuting R o' a' ε' hε'
  obtain ⟨e₂⟩ := h₂ i j
  obtain ⟨e₃⟩ := nonempty_pointHomology_equiv R hk hk' hη hη'
    (rawHeight ⟨D', o'⟩ i) (rawDegree ⟨D', o'⟩ j)
  obtain ⟨e₄⟩ := h₃ i j
  exact ⟨e₁.trans (e₂.trans (e₃.trans e₄.symm))⟩

end KhovanovOdd
