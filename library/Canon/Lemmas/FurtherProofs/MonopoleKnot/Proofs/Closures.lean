/-
The monopole homology of a balanced sutured manifold does not depend on the closure.
-/
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Genera
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CommonManifold
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.Regluing
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.SummandSubset
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Connected.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.HomologySums

/-!
# Sutured monopole homology and closures

Closures of one genus differ by regluing along their surfaces.  The surfaces of two closures of
different genus are, in a common manifold, multiples of one surface up to tori, and a torus has the
value zero wherever the monopole groups do not vanish.

## Main results

* `MonopoleKnot.hasChernValue_of_sameClassOn`: the value depends on the class of the surface.
* `MonopoleKnot.Laws.nonempty_equiv_of_isMultiple`: multiples of a surface.
* `MonopoleKnot.Laws.nonempty_equiv_closures`: closures of a sutured manifold that is not empty.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set Topology Function MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (AreReglued SameClassOn)
open PropertyP (IsCircleMap)

section Values

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {θ η : Y → ℂ} {a : ℤ}

/-- The value on some copies of a surface. -/
theorem hasChernValue_pow (h : HasChernValue o s θ a) (k : ℕ) :
    HasChernValue o s (fun y => θ y ^ k) (k * a) := by
  induction k with
  | zero => simpa using hasChernValue_exp o s (F := fun _ => 0) contMDiff_const
  | succ k ih =>
    have h1 := hasChernValue_mul ih h
    simp only [← pow_succ] at h1
    rwa [show ((k + 1 : ℕ) : ℤ) * a = k * a + a by push_cast; ring]

end Values

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}

variable (L : Laws)

include L

/-- **Multiples of a surface.**  The groups in the top degree of a surface are those in the top
degree of another one that has the class of some copies of the first one and a torus. -/
theorem Laws.nonempty_equiv_of_isMultiple {η η' τ : Z → ℂ} (hη : IsCircleMap η)
    (hη' : IsCircleMap η') (hτ : IsCircleMap τ) (hT : Surface.IsOfType {z | τ z = 1} 1 0 0)
    (hreg : ∀ z, τ z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) τ z ≠ 0) {k : ℕ} (hk : k ≠ 0)
    (h : SameClassOn univ (fun z => η z ^ k * τ z) η') {a : ℤ} (ha : a ≠ 0) {V W : ModuleCat.{0} ℤ}
    (hV : IsHomologySum oZ {s | HasChernValue oZ s η a} V)
    (hW : IsHomologySum oZ {s | HasChernValue oZ s η' (k * a)} W) : Nonempty (V ≃ₗ[ℤ] W) := by
  have h0 : ∀ {s b}, HasChernValue oZ s τ b → b ≠ 0 → ∀ {X : ModuleCat.{0} ℤ[X]},
      IsCheckHomology oZ s X → Subsingleton X := fun hs hb _ hX =>
    L.subsingleton_of_lt_abs oZ hT le_rfl hreg hs (by simpa using hb) hX
  have h1 : ∀ {s b c}, HasChernValue oZ s η b → HasChernValue oZ s τ c →
      HasChernValue oZ s η' (k * b + c) := fun hb hc =>
    hasChernValue_of_sameClassOn (hasChernValue_mul (hasChernValue_pow hb k) hc) hη' h
  refine L.nonempty_equiv_of_diffeomorph (o := oZ) (o' := oZ) (.refl (𝓡 3) Z ∞) (.id oZ) (η := η)
    (θ := η') ha (isHomologySum_of_subset inter_subset_left hV fun s hs hs' _ hX => ?_)
    (isHomologySum_of_subset inter_subset_right hW fun s hs hs' _ hX => ?_)
  · obtain ⟨b, hb⟩ := exists_hasChernValue oZ s hτ
    refine h0 hb (fun hb0 => hs' ⟨hs, ?_⟩) hX
    have := h1 hs hb
    rwa [hb0, add_zero] at this
  · obtain ⟨b, hb⟩ := exists_hasChernValue oZ s hτ
    obtain ⟨c, hc⟩ := exists_hasChernValue oZ s hη
    refine h0 hb (fun hb0 => hs' ⟨?_, hs⟩) hX
    have h2 := hasChernValue_unique (h1 hc hb) hs
    rw [hb0, add_zero] at h2
    rwa [mul_left_cancel₀ (by exact_mod_cast hk) h2] at hc

variable [ConnectedSpace Y]

/-- Regluing along a surface keeps the groups in its top degree. -/
theorem Laws.nonempty_equiv_of_areReglued {g : ℕ} (hg : 2 ≤ g) {θ : Y → ℂ} {η : Z → ℂ}
    (hθ : IsCircleMap θ) (hη : IsCircleMap η) {Ψ : Y ≃ Z} (h : AreReglued oY oZ g θ η Ψ)
    {V W : ModuleCat.{0} ℤ}
    (hV : IsHomologySum oY {s | HasChernValue oY s θ (2 * g - 2)} V)
    (hW : IsHomologySum oZ {s | HasChernValue oZ s η (2 * g - 2)} W) :
    Nonempty (V ≃ₗ[ℤ] W) := by
  obtain ⟨S, _, _, _, s, u, v, f, hu, hf, h1, h2, h3⟩ := h
  exact L.nonempty_equiv_of_isSmoothlyReglued s.isOfType hg h1 hu hf hθ h2 hη h3 hV hW

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- Closures of one genus have the same monopole homology. -/
theorem Laws.nonempty_equiv_of_genus_eq (hγ : γ.IsBalanced) (i : Fin γ.numAnnuli)
    (C : γ.Closure oY) (D : γ.Closure oZ) (h : C.genus = D.genus) (hg : 2 ≤ C.genus)
    {V W : ModuleCat.{0} ℤ} (hV : C.IsMonopoleHomology V) (hW : D.IsMonopoleHomology W) :
    Nonempty (V ≃ₗ[ℤ] W) := by
  obtain ⟨g, η, Ψ, hgC, hη1, hη, hr⟩ := InstantonKnot.exists_areReglued_of_genus_eq hγ i C D h
  refine L.nonempty_equiv_of_areReglued (by omega) ⟨C.contMDiff_dual, C.norm_dual⟩ hη1 hr
    (hgC ▸ hV.isHomologySum) ?_
  have h1 : {s | HasChernValue oZ s D.dual (2 * g - 2)} =
      {s | HasChernValue oZ s η (2 * g - 2)} := ext fun s =>
    ⟨fun h => hasChernValue_of_sameClassOn h hη1 hη,
      fun h => hasChernValue_of_sameClassOn h ⟨D.contMDiff_dual, D.norm_dual⟩ hη.symm⟩
  have h2 := hW.isHomologySum
  rwa [← h, ← hgC, h1] at h2

/-- The sums of the groups in the top degree agree for a closure whose surface is a multiple. -/
theorem Laws.nonempty_equiv_of_genusT_eq_of_isHomologySum (hγ : γ.IsBalanced)
    (i : Fin γ.numAnnuli) (C : γ.Closure oY) (hC : C.HasNonseparatingCurve) (hg : 2 ≤ C.genus)
    {m : ℕ} (hm : 0 < m) (D : γ.Closure oZ)
    (hD : (D.genusT : ℤ) = C.genusT + m * (C.genus - 1)) {V W : ModuleCat.{0} ℤ}
    (hV : IsHomologySum oY {s | HasChernValue oY s C.dual (2 * C.genus - 2)} V)
    (hW : IsHomologySum oZ {s | HasChernValue oZ s D.dual (2 * D.genus - 2)} W) :
    Nonempty (V ≃ₗ[ℤ] W) := by
  obtain ⟨X, _, _, _, oX, g, g', η, η', τ, _, _, _, _, _, _, _, hgC, hgD, h1, h2, -, hη, hη', -, hτ,
    hT, hreg, hs, -⟩ := InstantonKnot.exists_areReglued_multiple hγ i C hC hm D hD isCompact_empty
      (empty_subset _)
  have hgg : (2 * g' - 2 : ℤ) = (m + 1 : ℕ) * (2 * g - 2) := by
    have h3 := C.genus_eq
    have h4 := D.genus_eq
    rw [← hgC] at h3 hD
    push_cast
    linarith
  have hg2 : 2 ≤ g := by omega
  have hg2' : 2 ≤ g' := by
    have : (2 : ℤ) * (2 * g - 2) ≤ (m + 1 : ℕ) * (2 * g - 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm) (by omega)
    omega
  have h0 : (2 * g - 2 : ℤ) ≠ 0 := by omega
  obtain ⟨A, hA⟩ := L.exists_isHomologySum oX h0
    (A := {s | HasChernValue oX s η (2 * g - 2)}) fun _ h => h
  obtain ⟨B, hB⟩ := L.exists_isHomologySum oX (k := 2 * g' - 2) (by omega)
    (A := {s | HasChernValue oX s η' (2 * g' - 2)}) fun _ h => h
  obtain ⟨e⟩ := L.nonempty_equiv_of_areReglued hg2 ⟨C.contMDiff_dual, C.norm_dual⟩ hη h1
    (by rw [hgC]; exact hV) hA
  obtain ⟨e'⟩ := L.nonempty_equiv_of_areReglued hg2' ⟨D.contMDiff_dual, D.norm_dual⟩ hη' h2
    (by rw [hgD]; exact hW) hB
  obtain ⟨f⟩ := L.nonempty_equiv_of_isMultiple hη hη' hτ hT hreg m.succ_ne_zero hs h0 hA (hgg ▸ hB)
  exact ⟨e.trans (f.trans e'.symm)⟩

/-- A closure whose surface is a multiple has the same monopole homology. -/
theorem Laws.nonempty_equiv_of_genusT_eq (hγ : γ.IsBalanced) (i : Fin γ.numAnnuli)
    (C : γ.Closure oY) (hC : C.HasNonseparatingCurve) (hg : 2 ≤ C.genus) {m : ℕ} (hm : 0 < m)
    (D : γ.Closure oZ) (hD : (D.genusT : ℤ) = C.genusT + m * (C.genus - 1))
    {V W : ModuleCat.{0} ℤ} (hV : C.IsMonopoleHomology V) (hW : D.IsMonopoleHomology W) :
    Nonempty (V ≃ₗ[ℤ] W) :=
  L.nonempty_equiv_of_genusT_eq_of_isHomologySum hγ i C hC hg hm D hD hV.isHomologySum
    hW.isHomologySum

/-- **Sutured monopole homology does not depend on the closure**, for sutured manifolds that are not
empty. -/
theorem Laws.nonempty_equiv_closures [Nonempty M] (hγ : γ.IsBalanced) (C : γ.Closure oY)
    (D : γ.Closure oZ) (hgC : 2 ≤ C.genus) (hC : C.HasNonseparatingCurve) (hgD : 2 ≤ D.genus)
    (hD : D.HasNonseparatingCurve) {V W : ModuleCat.{0} ℤ} (hV : C.IsMonopoleHomology V)
    (hW : D.IsMonopoleHomology W) : Nonempty (V ≃ₗ[ℤ] W) := by
  obtain ⟨i⟩ : Nonempty (Fin γ.numAnnuli) := by
    obtain ⟨x, -, hx⟩ := hγ.1 (Classical.arbitrary M)
    obtain ⟨y, -, hy⟩ := hγ.2.2 x hx
    obtain ⟨i, -⟩ := mem_iUnion.1 hy
    exact ⟨i⟩
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hgC)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hgD)
  obtain ⟨X, _, _, _, _, _, oX, E, -, hE, -⟩ := InstantonKnot.exists_closure_genusT hγ
    (C.genusT + (2 * b + 1) * (a + 1))
  have := InstantonKnot.connectedSpace_of_isBalanced E hγ
  have h1 : (E.genusT : ℤ) = C.genusT + (2 * b + 1 : ℕ) * (C.genus - 1) := by
    rw [hE, show C.genus - 1 = a + 1 by linarith]
    push_cast
    exact rfl
  have h2 : (E.genusT : ℤ) = D.genusT + (2 * a + 1 : ℕ) * (D.genus - 1) := by
    have h3 := C.genus_eq
    have h4 := D.genus_eq
    rw [hE, show D.genus - 1 = b + 1 by linarith,
      show (D.genusT : ℤ) = C.genusT + b - a by linarith]
    push_cast
    ring
  have h3 : 2 ≤ E.genus := by
    have h4 := C.genus_eq
    have h5 := E.genus_eq
    have h6 : 0 ≤ ((2 * b + 1 : ℕ) : ℤ) * (C.genus - 1) := mul_nonneg (by positivity)
        (sub_nonneg.2 (one_le_two.trans hgC))
    linarith
  obtain ⟨U, hU⟩ := L.exists_isHomologySum oX (k := 2 * E.genus - 2) (by omega)
    (A := {s | HasChernValue oX s E.dual (2 * E.genus - 2)}) fun _ h => h
  obtain ⟨e⟩ := L.nonempty_equiv_of_genusT_eq_of_isHomologySum hγ i C hC hgC (Nat.succ_pos _) E h1
    hV.isHomologySum hU
  obtain ⟨e'⟩ := L.nonempty_equiv_of_genusT_eq_of_isHomologySum hγ i D hD hgD (Nat.succ_pos _) E h2
    hW.isHomologySum hU
  exact ⟨e.trans e'.symm⟩

end FurtherProofs.MonopoleKnot
