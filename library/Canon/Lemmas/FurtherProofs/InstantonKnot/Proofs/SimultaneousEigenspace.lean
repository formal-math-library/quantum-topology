/-
Sutured instanton homology consists of common eigenvectors.
-/
import Canon.Lemmas.InstantonFloer.Admissible.NearbyFibres
import Canon.Lemmas.LinearAlgebra.CommonEigenvector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws

/-!
# Sutured instanton homology is a simultaneous eigenspace

The operators of a surface `R` and of a point on the instanton homology of a closed 3-manifold need
not be diagonalisable.  But the homology of the product of `R` with the circle acts on it, both
operators may be moved from one factor to the other, and the top part of the product is a line.  So
all generalised eigenvectors for the top eigenvalues are eigenvectors.

## Main results

* `InstantonFloer.Admissible.OrientationData.suturedHomology_eq_inf_eigenspace`: sutured instanton
  homology is the simultaneous eigenspace.
-/

open scoped Manifold ContDiff
open Module FurtherProofs.InstantonKnot FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {z p : ℂ}
  {R P : End ℂ V} {R' P' : End ℂ W} {m : W →ₗ[ℂ] V →ₗ[ℂ] V}

/-- If an operator may be moved from one factor to the other, then generalised eigenvectors for
different eigenvalues have product zero. -/
private theorem apply_eq_zero (hR : ∀ y x, m (R' y) x = m y (R x)) {w : ℂ} (hw : w ≠ z) {y : W}
    (hy : y ∈ End.maxGenEigenspace R' w) {x : V} (hx : x ∈ End.maxGenEigenspace R z) :
    m y x = 0 := by
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hy
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx
  clear hy hx
  induction k generalizing y n x with
  | zero => simp [show y = 0 by simpa using hk]
  | succ k ih =>
    induction n generalizing x with
    | zero => simp [show x = 0 by simpa using hn]
    | succ n ih' =>
      have h1 := ih (y := (R' - w • (1 : End ℂ W)) y) (by rwa [← End.mul_apply, ← pow_succ])
        (n + 1) hn
      have h2 := ih' (x := (R - z • (1 : End ℂ V)) x) (by rwa [← End.mul_apply, ← pow_succ])
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul,
        hR] at h1 h2
      have h3 : (z - w) • m y x = 0 := by
        rw [sub_smul, ← sub_eq_zero.1 h1, ← sub_eq_zero.1 h2, sub_self]
      exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hw.symm)

/-- **Generalised eigenvectors that come from a line are eigenvectors.**  Let `W` act on `V` so that
two commuting operators may be moved from one factor to the other, and some vector acts as the
identity.  If a common generalised eigenspace of `W` is a line, then that of `V` for the same
eigenvalues consists of common eigenvectors. -/
theorem jointEigenspace_eq_inf_eigenspace [FiniteDimensional ℂ W] (h : Commute R P)
    (h' : Commute R' P') {y₀ : W} (h₀ : ∀ x, m y₀ x = x) (hR : ∀ y x, m (R' y) x = m y (R x))
    (hP : ∀ y x, m (P' y) x = m y (P x)) (h1 : finrank ℂ ↥(jointEigenspace R' P' z p) = 1) :
    jointEigenspace R P z p = End.eigenspace R z ⊓ End.eigenspace P p := by
  set K : Submodule ℂ W := ⨅ x : ↥(jointEigenspace R P z p), LinearMap.ker (m.flip x)
  have hK {y : W} : y ∈ K ↔ ∀ x ∈ jointEigenspace R P z p, m y x = 0 := by
    simp [K, Submodule.mem_iInf]
  have htop : ⊤ ≤ jointEigenspace R' P' z p ⊔ K := by
    rw [← End.iSup_maxGenEigenspace_eq_top P']
    refine iSup_le fun q => ?_
    by_cases hq : q = p
    · subst hq
      rw [Submodule.eq_iSup_inf_genEigenspace ⊤ (End.mapsTo_maxGenEigenspace_of_comm h'.symm q)
        (End.iSup_maxGenEigenspace_eq_top R')]
      refine iSup_le fun w => ?_
      by_cases hw : w = z
      · subst hw
        exact inf_comm (End.maxGenEigenspace R' w) _ ▸ le_sup_left
      · exact le_sup_of_le_right fun y hy => hK.2 fun x hx => apply_eq_zero hR hw hy.2 hx.1
    · exact le_sup_of_le_right fun y hy => hK.2 fun x hx => apply_eq_zero hP hq hy hx.2
  obtain ⟨y, hy, k, hk, hyk⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top (x := y₀)))
  have hid {x : V} (hx : x ∈ jointEigenspace R P z p) : m y x = x := by
    have h2 := h₀ x
    rwa [← hyk, map_add, LinearMap.add_apply, hK.1 hk x hx, add_zero] at h2
  obtain ⟨hy1, hy2⟩ := (End.inf_maxGenEigenspace_eq_inf_eigenspace h' h1).le hy
  replace hy1 := End.mem_eigenspace_iff.1 hy1
  replace hy2 := End.mem_eigenspace_iff.1 hy2
  refine le_antisymm (fun x hx => ⟨End.mem_eigenspace_iff.2 ?_, End.mem_eigenspace_iff.2 ?_⟩)
    (inf_le_inf End.eigenspace_le_maxGenEigenspace End.eigenspace_le_maxGenEigenspace)
  · rw [← hid (x := R x) ⟨End.mapsTo_maxGenEigenspace_of_comm (.refl R) z hx.1,
      End.mapsTo_maxGenEigenspace_of_comm h.symm p hx.2⟩, ← hR, hy1, map_smul,
      LinearMap.smul_apply, hid hx]
  · rw [← hid (x := P x) ⟨End.mapsTo_maxGenEigenspace_of_comm h z hx.1,
      End.mapsTo_maxGenEigenspace_of_comm (.refl P) p hx.2⟩, ← hP, hy2, map_smul,
      LinearMap.smul_apply, hid hx]

end Algebra

/-- The laws that determine the values of surfaces hold. -/
theorem valueLaws : ValueLaws := by
  obtain ⟨o₀, ho₀, hσ, hS⟩ := exists_isOfficial
  obtain ⟨V⟩ := (numbers ho₀ hσ hS).nonempty_values
  exact V.valueLaws allOperatorLaws triangleLaw fun _ => exists_hasValues ho₀ hσ hS

end FurtherProofs.InstantonKnot

namespace InstantonFloer.Admissible

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {w : Set Y} {R : FibreSurface (𝓡 3) Y}

/-- **Sutured instanton homology is the simultaneous eigenspace.**  Let `R` be a connected surface
of genus `g` in a closed connected oriented 3-manifold, and let the bundle be odd on `R`.  Then
`I_*(Y|R)_w` consists of the common eigenvectors of `μ(R)` and `μ(point)` for `2g - 2` and `2`. -/
theorem OrientationData.suturedHomology_eq_inf_eigenspace {a : FloerData o w}
    (d : OrientationData a) (hR : IsConnected R.carrier) (hw : R.IsOdd w) :
    d.suturedHomology R =
      End.eigenspace (d.mu R) (2 * (R.genus : ℂ) - 2) ⊓ End.eigenspace d.muPoint 2 := by
  rw [OrientationData.suturedHomology, if_neg fun h => h.2 hw]
  obtain ⟨z, ht, ho⟩ := hw
  obtain ⟨z, g, hS, hg⟩ := Supplements.exists_isOddSurface o hR ht ho
  have L := valueLaws
  obtain rfl | h0 := g.eq_zero_or_pos
  · have : Subsingleton d.homology := L.subsingleton_homology (A := hS.marked o) hS d
    exact Submodule.eq_bot_of_subsingleton.trans Submodule.eq_bot_of_subsingleton.symm
  have hmu : d.muOfMap (hS.marked o).surface = d.mu R :=
    (L.isAdditive_mu (A := hS.marked o) d).eq_of_sameClassOn ⟨R.2.2.1, R.2.2.2.1⟩
      (hS.marked o).isCircleMap_surface (.const_mul (Circle.norm_coe z) _ _)
  obtain ⟨P, b, d', m, y₀, hP, h1, hs, hpt⟩ := L.exists_action (A := hS.marked o) h0 hS d
  have := Marked.finiteDimensional_homology (A := P) d'
  have hd := L.finrank_topEigenspace_of_isProductOf h0 hP d'
  rw [topEigenspace_natCast] at hd
  rw [← hg, topEigenspace_natCast, ← hmu, Int.cast_natCast]
  exact jointEigenspace_eq_inf_eigenspace (L.commute_muPoint (A := hS.marked o) d
    (hS.marked o).isCircleMap_surface) (L.commute_muPoint d' P.isCircleMap_surface) h1 hs hpt hd

end InstantonFloer.Admissible
