/-
Weyl images at punctures with regular semisimple monodromy.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.Lemmas.FockGoncharov.DualFlag
import Canon.Lemmas.FockGoncharov.PunctureMonodromy
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Weyl images at punctures with regular semisimple monodromy

A matrix with `m` different eigenvalues fixes just the flags spanned by its eigenlines in some
order.  So where the monodromy around the punctures is of this kind, a Weyl image is the
reordering of the eigenlines that give the framing, and is unique near the punctures.

## Main definitions and statements

* `FockGoncharov.diagonalGL d`: the diagonal matrix of units.
* `FockGoncharov.flag_eq_permuted_of_fixed`: the flag in position `w` fixed by the matrix.
* `FockGoncharov.FramedLocalSystem.IsEigenframe L p z g`: the columns of `g` are eigenlines of a
  small monodromy at `z` that span the framing in their order.
* `FockGoncharov.isWeylImage_iff_eigenlines`: the images are the reorderings of the eigenlines.
* `FockGoncharov.IsWeylImage.eventually_eq`: the image is unique.
-/

open scoped MatrixGroups
open Matrix Filter Topology HigherTeichmuller

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ}

/-- The diagonal matrix with the entries `d`. -/
def diagonalGL : (Fin m → Kˣ) →* GL (Fin m) K :=
  (Units.map (Matrix.diagonalRingHom (Fin m) K : (Fin m → K) →* Matrix (Fin m) (Fin m) K)).comp
    (MulEquiv.piUnits (M := fun _ : Fin m => K)).symm.toMonoidHom

theorem coe_diagonalGL (d : Fin m → Kˣ) :
    (diagonalGL d : Matrix (Fin m) (Fin m) K) = diagonal fun i => (d i : K) :=
  rfl

/-- A regular diagonal matrix fixes the flag in position `w` to the standard one only if that is
the flag of the coordinate lines `w 0, w 1, …`. -/
theorem flag_eq_permGL_of_fixed {d : Fin m → Kˣ} (hd : Function.Injective d) {F' : Flag K m}
    {w : Equiv.Perm (Fin m)} (h : HasRelativePosition ((1 : GL (Fin m) K) : Flag K m) F' w)
    (hfix : ProjGenLinGroup.mk (diagonalGL d) • F' = F') :
    F' = ((permGL w : GL (Fin m) K) : Flag K m) := by
  obtain ⟨g, a, hg, rfl, e⟩ := h
  obtain rfl : a = g * permGL w := Units.ext (e.trans (mul_permGL g w).symm)
  have hgB : g ∈ borelUpper m K := by simpa using QuotientGroup.eq.1 hg.symm
  set u : GL (Fin m) K := g⁻¹ * diagonalGL d * g with hu
  have hfix' := (projGenLinGroup_smul_flag_eq_iff _ _).1 hfix
  have hperm : ∀ A : GL (Fin m) K, ∀ i j,
      (((permGL w)⁻¹ * A * permGL w : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j =
        (A : Matrix (Fin m) (Fin m) K) (w i) (w j) := fun A i j => by
    rw [mul_permGL]
    show ((1 : Matrix (Fin m) (Fin m) K).submatrix w id * (A : Matrix (Fin m) (Fin m) K))
        i (w j) = _
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hpos : ∀ i j, (u : Matrix (Fin m) (Fin m) K) i j ≠ 0 → w.symm i ≤ w.symm j :=
      fun i j hij => by
    by_contra hlt
    apply hij
    have := hfix' (show id (w.symm j) < id (w.symm i) from not_le.1 hlt)
    rw [show (g * permGL w)⁻¹ * diagonalGL d * (g * permGL w) =
      (permGL w)⁻¹ * u * permGL w by rw [hu]; group] at this
    rw [hperm, w.apply_symm_apply, w.apply_symm_apply] at this
    exact this
  have hgu : ∀ i j, (d i : K) * (g : Matrix (Fin m) (Fin m) K) i j =
      ∑ k, (g : Matrix (Fin m) (Fin m) K) i k * (u : Matrix (Fin m) (Fin m) K) k j := fun i j => by
    have e : diagonalGL d * g = g * u := by rw [hu]; group
    have := congrArg (fun A : GL (Fin m) K => (A : Matrix (Fin m) (Fin m) K) i j) e
    simpa [Matrix.mul_apply, coe_diagonalGL, Matrix.diagonal_apply, ite_mul] using this
  have huB : u ∈ borelUpper m K := by
    refine (borelUpper m K).mul_mem ((borelUpper m K).mul_mem ((borelUpper m K).inv_mem hgB) ?_) hgB
    exact blockTriangular_diagonal _
  have hdiag : ∀ j, (u : Matrix (Fin m) (Fin m) K) j j = d j := fun j => by
    have hj := hgu j j
    rw [Finset.sum_eq_single j (fun k _ hk => ?_) (by simp), mul_comm (d j : K)] at hj
    · have hne : (g : Matrix (Fin m) (Fin m) K) j j ≠ 0 := by
        have hdet : (g : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
          ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
        rw [Matrix.det_of_isUpperTriangular hgB] at hdet
        exact Finset.prod_ne_zero_iff.1 hdet j (Finset.mem_univ _)
      exact (mul_left_cancel₀ hne hj).symm
    · rcases lt_or_gt_of_ne hk with hlt | hlt
      · rw [hgB (show id k < id j from hlt), zero_mul]
      · rw [huB (show id j < id k from hlt), mul_zero]
  have key : ∀ j i, (g : Matrix (Fin m) (Fin m) K) i j ≠ 0 → w.symm i ≤ w.symm j := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j IH =>
      intro i hij
      by_cases hji : i = j
      · rw [hji]
      by_contra hlt
      have hsum : ∑ k, (g : Matrix (Fin m) (Fin m) K) i k * (u : Matrix (Fin m) (Fin m) K) k j =
          (g : Matrix (Fin m) (Fin m) K) i j * d j := by
        rw [Finset.sum_eq_single j (fun k _ hk => ?_) (by simp), hdiag]
        by_contra hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
        have hkj : k < j := lt_of_le_of_ne (not_lt.1 fun h => h2 (huB (show id j < id k from h))) hk
        exact hlt ((IH k hkj i h1).trans (hpos k j h2))
      rw [← hgu, mul_comm] at hsum
      exact hji (hd (Units.ext (mul_left_cancel₀ hij hsum)))
  refine QuotientGroup.eq.2 fun i j hij => ?_
  rw [show (g * permGL w)⁻¹ * permGL w = (permGL w)⁻¹ * g⁻¹ * permGL w by group, hperm]
  have hinv : ∀ i j : Fin m, w.symm j < w.symm i →
      ((g⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j = 0 := by
    have hbt : (g : Matrix (Fin m) (Fin m) K).BlockTriangular w.symm := fun a b hab =>
      by_contra fun hne => absurd (key b a hne) (not_le.2 hab)
    let _ := g.invertible
    intro a b hab
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hbt hab
  exact hinv _ _ (by simpa using hij)

/-- A matrix with the eigenlines of the columns of `g` and different eigenvalues fixes the flag
in position `w` to that of `g` only if it is spanned by the columns `w 0, w 1, …` of `g`. -/
theorem flag_eq_permuted_of_fixed {d : Fin m → Kˣ} (hd : Function.Injective d) {g : GL (Fin m) K}
    {F' : Flag K m} {w : Equiv.Perm (Fin m)} (h : HasRelativePosition (g : Flag K m) F' w)
    (hfix : ProjGenLinGroup.mk (g * diagonalGL d * g⁻¹) • F' = F') :
    F' = ((g * permGL w : GL (Fin m) K) : Flag K m) := by
  have hinv : ProjGenLinGroup.mk g⁻¹ • (g : Flag K m) = ((1 : GL (Fin m) K) : Flag K m) := by
    show ((g⁻¹ * g : GL (Fin m) K) : Flag K m) = _
    rw [inv_mul_cancel]
  have h1 := h.smul (ProjGenLinGroup.mk g⁻¹)
  rw [hinv] at h1
  have h2 := flag_eq_permGL_of_fixed hd h1 <| by
    conv_rhs => rw [← hfix]
    simp only [map_mul, map_inv, mul_smul]
    rw [inv_smul_smul]
  calc F' = ProjGenLinGroup.mk g • (ProjGenLinGroup.mk g⁻¹ • F') := by
        rw [map_inv, smul_inv_smul]
    _ = _ := by rw [h2]; rfl

variable {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- The columns of `g` span the framing of `L` at `z` in their order and are eigenlines, for
different eigenvalues, of the monodromy of a loop at `z` in `U`. -/
def FramedLocalSystem.IsEigenframe (L : FramedLocalSystem K m P) (p : P) (U : Set M)
    (z : ↥((P : Set M)ᶜ)) (g : GL (Fin m) K) : Prop :=
  L.flag p z = (g : Flag K m) ∧ ∃ (γ : Path z z) (d : Fin m → Kˣ), (∀ t, (γ t : M) ∈ U) ∧
    Function.Injective d ∧ transport L.localSystem γ = ProjGenLinGroup.mk (g * diagonalGL d * g⁻¹)

/-- Near a puncture a Weyl image is spanned by the eigenlines of the monodromy that span the
framing, in the order of `w`. -/
theorem IsWeylImage.eventually_flag_eq [NeZero 2] {w : P → Equiv.Perm (Fin m)}
    {L L' : FramedLocalSystem K m P} (h : IsWeylImage w L L') (p : P)
    (hp : (p : M) ∉ TopManifold.boundary 2 M) :
    ∃ U ∈ 𝓝 (p : M), ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∀ g : GL (Fin m) K,
      L.IsEigenframe p U z g → L'.flag p z = ((g * permGL (w p) : GL (Fin m) K) : Flag K m) := by
  obtain ⟨U, hU, hflat⟩ := L'.flag_flat p
  refine ⟨U, hU, (h.2 p).mono fun z hz g hg => ?_⟩
  obtain ⟨hF, γ, d, hγ, hd, ht⟩ := hg
  refine flag_eq_permuted_of_fixed hd (hF ▸ hz.2 hp) ?_
  rw [← ht, ← h.1]
  exact (hflat z z γ hγ).symm

/-- **The symmetric group acts on the orderings of the eigenlines.**  Where small loops about the
punctures have different eigenvalues, the images under `w` are the framings of the same local
system that agree with `L` at the special points and are spanned, near a puncture, by the
eigenlines that span the framing of `L`, in the order of `w`. -/
theorem isWeylImage_iff_eigenlines [NeZero 2] {w : P → Equiv.Perm (Fin m)}
    {L L' : FramedLocalSystem K m P} (hreg : ∀ p : P, (p : M) ∉ TopManifold.boundary 2 M →
      ∀ U ∈ 𝓝 (p : M), ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∃ g, L.IsEigenframe p U z g) :
    IsWeylImage w L L' ↔ L'.localSystem = L.localSystem ∧
      ∀ p : P, ∀ᶠ z in comap Subtype.val (𝓝 (p : M)),
        ((p : M) ∈ TopManifold.boundary 2 M → L'.flag p z = L.flag p z) ∧
        ((p : M) ∉ TopManifold.boundary 2 M → ∃ g : GL (Fin m) K,
          L.IsEigenframe p Set.univ z g ∧
            L'.flag p z = ((g * permGL (w p) : GL (Fin m) K) : Flag K m)) := by
  refine ⟨fun h => ⟨h.1, fun p => ?_⟩, fun h => ⟨h.1, fun p => (h.2 p).mono fun z hz =>
    ⟨hz.1, fun hp => ?_⟩⟩⟩
  · by_cases hp : (p : M) ∈ TopManifold.boundary 2 M
    · exact (h.2 p).mono fun z hz => ⟨hz.1, fun hp' => absurd hp hp'⟩
    obtain ⟨U, hU, h1⟩ := h.eventually_flag_eq p hp
    filter_upwards [h1, hreg p hp U hU] with z h1 ⟨g, hg⟩
    exact ⟨fun hp' => absurd hp' hp, fun _ =>
      ⟨g, ⟨hg.1, hg.2.imp fun γ => .imp fun d hd => ⟨fun _ => trivial, hd.2⟩⟩, h1 g hg⟩⟩
  · obtain ⟨g, hg, hL'⟩ := hz.2 hp
    exact ⟨g, g * permGL (w p), hg.1.symm, hL'.symm, mul_permGL g (w p)⟩

/-- Where small loops have eigenframes, two Weyl images agree near every marked point. -/
theorem IsWeylImage.eventually_eq [NeZero 2] {w : P → Equiv.Perm (Fin m)}
    {L L' L'' : FramedLocalSystem K m P} (h : IsWeylImage w L L') (h' : IsWeylImage w L L'')
    (p : P) (hreg : (p : M) ∉ TopManifold.boundary 2 M → ∀ U ∈ 𝓝 (p : M),
      ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∃ g, L.IsEigenframe p U z g) :
    ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), L'.flag p z = L''.flag p z := by
  by_cases hp : (p : M) ∈ TopManifold.boundary 2 M
  · exact ((h.2 p).and (h'.2 p)).mono fun z hz => (hz.1.1 hp).trans (hz.2.1 hp).symm
  obtain ⟨U, hU, h1⟩ := h.eventually_flag_eq p hp
  obtain ⟨U', hU', h2⟩ := h'.eventually_flag_eq p hp
  filter_upwards [h1, h2, hreg hp (U ∩ U') (inter_mem hU hU')] with z h1 h2 ⟨g, hF, γ, d, hγ, hd,
      ht⟩
  rw [h1 g ⟨hF, γ, d, fun t => (hγ t).1, hd, ht⟩, h2 g ⟨hF, γ, d, fun t => (hγ t).2, hd, ht⟩]

/-- So the two images are isomorphic. -/
theorem IsWeylImage.isIsomorphic [NeZero 2] {w : P → Equiv.Perm (Fin m)}
    {L L' L'' : FramedLocalSystem K m P} (h : IsWeylImage w L L') (h' : IsWeylImage w L L'')
    (hreg : ∀ p : P, (p : M) ∉ TopManifold.boundary 2 M → ∀ U ∈ 𝓝 (p : M),
      ∀ᶠ z in comap Subtype.val (𝓝 (p : M)), ∃ g, L.IsEigenframe p U z g) :
    L'.IsIsomorphic L'' :=
  ⟨fun _ => 1, fun x y γ => by rw [h.1, h'.1]; simp, fun p =>
    (h.eventually_eq h' p (hreg p)).mono fun z hz => by rw [hz, one_smul]⟩

end FockGoncharov
