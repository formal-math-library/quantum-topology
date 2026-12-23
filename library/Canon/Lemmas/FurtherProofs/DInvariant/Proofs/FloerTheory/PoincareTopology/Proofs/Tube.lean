import Canon.Lemmas.FloerTheory.PoincareFilling.Proofs.Blocks
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.Brieskorn.SeifertBlocks
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SurgeryMapSnoc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.UnitFramedBracket

/-!
# A surgery triangle through the Poincaré sphere

With the exponents in the order `5`, `3`, `2` the Poincaré sphere `P` has Seifert blocks with the
pairs `(4, 5)`, `(-1, 3)`, `(-1, 2)`, so on the key chain the coefficients are `4/5`, `3`, `2`.
Changing the last coefficient gives manifolds `L` and `M`, with `∞` and `1` there, and along a
tube of the last core in `L` the surgeries with coefficients `0` and `1` give `M` and `P`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.PoincareTopology.isBrieskornManifold_permute`: the exponents
  may be permuted.
* `FurtherProofs.DInvariant.FloerTheory.PoincareTopology.exists_keyChain_triangle`: the manifolds
  and the tube. -/

open scoped Manifold ContDiff

open Set Metric Module Manifold3 FurtherProofs.DInvariant.Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.PoincareTopology

open _root_.FloerTheory

open FurtherProofs.DInvariant

section Permute

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Brieskorn manifolds do not see the order of the exponents.**  A permutation of the
coordinates is complex linear and unitary, so it keeps the Kähler square. -/
theorem isBrieskornManifold_permute {p : Fin 3 → ℕ} (h : IsBrieskornManifold p M o)
    (σ : Equiv.Perm (Fin 3)) : IsBrieskornManifold (p ∘ σ) M o := by
  obtain ⟨hp, F, hF, hrange, hor⟩ := h
  let Φ : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ.symm
  have hΦ : ∀ z i, Φ z i = z (σ i) := fun z i => by
    simp [Φ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  let Ψ : EuclideanSpace ℂ (Fin 3) ≃L[ℝ] EuclideanSpace ℂ (Fin 3) :=
    Φ.toContinuousLinearEquiv.restrictScalars ℝ
  have hd : ∀ x (v : TangentSpace (𝓡 3) x),
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) (Ψ ∘ F) x v =
        Ψ (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) F x v) := fun x v => by
    rw [mfderiv_comp x Ψ.differentiableAt.mdifferentiableAt
      (hF.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, Ψ.fderiv]
    rfl
  refine ⟨fun i => hp (σ i), Ψ ∘ F, hF.diffeomorph_comp Ψ.toDiffeomorph, ?_, fun x b hb => ?_⟩
  · rw [range_comp, hrange]
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hsum⟩, rfl⟩
      refine ⟨(Φ.norm_map z).trans hz, ?_⟩
      change ∑ i, Φ z i ^ p (σ i) = 0
      simp only [hΦ]
      rw [Equiv.sum_comp σ fun i => z i ^ p i]
      exact hsum
    · rintro ⟨hw, hsum⟩
      refine ⟨Φ.symm w, ⟨(Φ.symm.norm_map w).trans hw, ?_⟩, Φ.apply_symm_apply w⟩
      rw [← Equiv.sum_comp σ fun i => (Φ.symm w) i ^ p i]
      simpa [← hΦ] using hsum
  · have hout : brieskornOutward (p ∘ σ) ((Ψ ∘ F) x) = Φ (brieskornOutward p (F x)) := by
      ext i
      change Φ (F x) i / (p (σ i) : ℂ) = Φ (brieskornOutward p (F x)) i
      simp [hΦ, brieskornOutward]
    have h0 := hor x b hb
    have hk : ∀ u : Fin 4 → EuclideanSpace ℂ (Fin 3), kahlerSquare (fun j => Φ (u j)) =
        kahlerSquare u := fun u => by
      simp only [kahlerSquare, LinearIsometryEquiv.inner_map_map]
    rw [← hk] at h0
    refine lt_of_lt_of_eq h0 (congrArg kahlerSquare ?_)
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hout.symm
    · exact (hd x _).symm

end Permute

/-- An orientation preserving diffeomorphism carries the result of a surgery. -/
theorem isOrientedDehnSurgery_of_diffeomorph {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} (hs : IsOrientedDehnSurgery oY T p q oM)
    (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hφ : oM.Preserves oN φ) :
    IsOrientedDehnSurgery oY T p q oN := by
  obtain ⟨-, hT, e, g, r, s, he, hes, ⟨oU, hoU, hoe⟩, hgs, hgo, hcov, hdet, hglue⟩ := hs
  refine ⟨inferInstance, hT, φ ∘ e, fun i => φ ∘ g i, r, s,
    φ.toHomeomorph.isOpenEmbedding.comp he, φ.contMDiff.comp hes, ⟨oU, hoU, fun x => ?_⟩,
    fun i => φ.contMDiff.comp (hgs i), fun i x => ?_, ?_, hdet,
    fun i y t u θ hy => congrArg φ (hglue i y t u θ hy)⟩
  · exact Manifold.Orientation.PreservesAt.comp (g := φ) (f := e) (hφ _) (hoe x)
      (φ.contMDiff.mdifferentiableAt (by simp)) (hes.mdifferentiableAt (by simp))
  · exact Manifold.Orientation.PreservesAt.comp (g := φ) (f := g i) (hφ _) (hgo i x)
      (φ.contMDiff.mdifferentiableAt (by simp)) ((hgs i).mdifferentiableAt (by simp))
  · simp only [range_comp, ← image_iUnion, ← image_union, hcov, image_univ]
    exact φ.surjective.range_eq

variable {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {o : Manifold.Orientation (𝓡 3) P}

/-- The Poincaré sphere on the key chain, with the exponents in the order `5`, `3`, `2`. -/
theorem isOrientedDehnSurgery_keyChain_poincare (hP : IsBrieskornManifold ![2, 3, 5] P o) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![4, 3, 2] ![5, 1, 1]
      o := by
  have h' : IsBrieskornManifold ![5, 3, 2] P o := by
    have := isBrieskornManifold_permute hP (Equiv.swap 0 2)
    rwa [show (![2, 3, 5] : Fin 3 → ℕ) ∘ Equiv.swap 0 2 = ![5, 3, 2] from
      funext fun i => by fin_cases i <;> rfl] at this
  have := h'.t2Space
  have hp : ∀ i : Fin 3, 2 ≤ ![5, 3, 2] i := by decide
  have hu : ∑ i, (![-4, 1, 1] : Fin 3 → ℤ) i * brieskornWeight ![5, 3, 2] i = 1 := by
    simp [Fin.sum_univ_three, brieskornWeight]
  obtain ⟨_, _, _, ⟨B₀⟩, -⟩ := exists_seifertBlocks_of_isBrieskornManifold h' hp
    fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have : Nonempty P := ⟨B₀.torus 0 (0, 0)⟩
  obtain ⟨-, F, hF, hrange, hor⟩ := id h'
  obtain ⟨B⟩ := nonempty_seifertBlocks hu hp hrange hF hor
  have h₃ := PoincareFilling.isOrientedDehnSurgery_keyChain B
  convert h₃ using 1 <;> funext i <;> fin_cases i <;> simp

/-- **The triangle through the Poincaré sphere.**  A closed manifold `L` with a tube of a knot on
which `0` and `1` surgery give `M` and the Poincaré sphere, with `L` and `M` as surgeries on the
key chain. -/
theorem exists_keyChain_triangle (hP : IsBrieskornManifold ![2, 3, 5] P o) :
    ∃ (L M : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) L.carrier 1)
      (T : Knot.Tube K), T.PreservesOrientation L.orientation ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![4, 3, 1] ![5, 1, 0]
        L.orientation ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![4, 3, 1] ![5, 1, 1]
        M.orientation ∧
      IsOrientedDehnSurgery L.orientation T (fun _ => 0) (fun _ => 1) M.orientation ∧
      IsOrientedDehnSurgery L.orientation T (fun _ => 1) (fun _ => 1) o := by
  have hkey := isOrientedDehnSurgery_keyChain_poincare hP
  have := hkey.1
  have hTk := hkey.2.1
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  obtain ⟨L, hL⟩ := exists_closed_isOrientedDehnSurgery S
    (KeyChain.tube.sublink Fin.castSuccEmb) (fun j => hTk j.castSucc) (p := ![4, 3])
    (q := ![5, 1]) fun i => by fin_cases i <;> (simp [Int.isCoprime_iff_gcd_eq_one]; try decide)
  obtain ⟨g, hg⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hL
  obtain ⟨K, U, hU, hUg⟩ := hg.exists_pushedTube (T := KeyChain.tube) (b := Fin.last 2) hTk
    Fin.castSucc_ne_last
  have both : ∀ {a b : ℤ} {W : BordismB.ClosedOrientedManifold 3} {p q : Fin 3 → ℤ},
      IsOrientedDehnSurgery L.orientation U (fun _ => a) (fun _ => b) W.orientation →
      Fin.snoc ![4, 3] a = p → Fin.snoc ![5, 1] b = q →
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube p q W.orientation := by
    intro a b W p q hW hp hq
    obtain ⟨g₂, hg₂⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hW
    subst hp hq
    exact (hg.snoc (T := KeyChain.tube) hTk (fun _ _ => rfl) (hUg 0) hg₂).isOrientedDehnSurgery
  obtain ⟨M, hM⟩ := exists_closed_isOrientedDehnSurgery L U hU (p := fun _ => 1) (q := fun _ => 1)
    fun _ => isCoprime_one_right
  obtain ⟨W, hW⟩ := exists_closed_isOrientedDehnSurgery L U hU (p := fun _ => 2) (q := fun _ => 1)
    fun _ => isCoprime_one_right
  obtain ⟨φ, hφ⟩ := (both hW (p := ![4, 3, 2]) (q := ![5, 1, 1])
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)).exists_diffeomorph hkey
  refine ⟨L, M, K, U.twist fun _ => 1, fun i => (Knot.Tube.twist_preserves_iff _).2 (hU i),
    both (isOrientedDehnSurgery_one_zero L.orientation U hU)
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl),
    both hM (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl), ?_, ?_⟩
  · exact IsOrientedDehnSurgery.twist (k := fun _ => 1) (p := fun _ => 0) (by simpa using hM)
  · exact IsOrientedDehnSurgery.twist (k := fun _ => 1) (p := fun _ => 1)
      (isOrientedDehnSurgery_of_diffeomorph (by simpa using hW) φ hφ)

end FurtherProofs.DInvariant.FloerTheory.PoincareTopology

end
