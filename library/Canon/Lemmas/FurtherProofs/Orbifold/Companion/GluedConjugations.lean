/-
Isomorphisms of a glued bundle over an orbifold which are conjugations on a dense part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames

/-!
# Glued bundles and conjugations

A bundle over an orbifold is glued from two parts of a bundle `F` by a section `v`.  Another bundle
is isomorphic to `F` over both parts, by the conjugations with the unit quaternions `f` and `g` over
a dense set.  If `f v = g` where the parts meet, the glued bundle is isomorphic to the other one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_isConjugation`: conjugations are
  maps of bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.IsGlued.areIsomorphicAlong_of_isConjugation`: the
  glued bundle.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T₁ T₂ : MetricFrame I M 4}
  {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {V O O' : Set M}

/-- **Conjugations over an open set** are maps of bundles which keep the frames. -/
theorem exists_isBundleMap_of_isConjugation (hT : T.IsIdentification T₂ (.refl M))
    (hO : IsOpen O) {f : M → ℍ[ℝ]} (hf : F.IsConjugation F₂ (.ofSet O hO) V f) :
    ∃ U b, F.IsBundleMap F₂ (.ofSet O hO) U (fun _ => 1) b ∧ ∀ x ∈ O, x ∈ V →
      (lift x : Cover I M) ∈ regular → ∀ q, U x q = f x * q * (f x)⁻¹ := by
  obtain ⟨U, hU, hmul, hUf⟩ := hf.exists_isCovered
  have h1 : T.IsIdentification T₂ (.ofSet O hO) :=
    (hT.restrOpen hO).of_eqOnSource ⟨(univ_inter O).symm, fun _ _ => rfl⟩
  obtain ⟨U', b, hb, hU'⟩ := h1.exists_isBundleMap hmul hU
  exact ⟨U', b, hb, fun x hx hxV hxr q => by rw [hU' x hx hxr, hUf x ⟨hx, hxV⟩]⟩

/-- **A glued bundle is isomorphic to another one** if the two parts are so, by conjugations with
unit quaternions over a dense set which match. -/
theorem IsGlued.areIsomorphicAlong_of_isConjugation
    (hV : Dense (proj ⁻¹' V : Set (Cover I M))) {v : M → ℍ[ℝ]} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b b' : M → FormSpace} (h : F₁.IsGlued F O O' v U b b') {P : Set M} (hP : IsOpen P)
    (hPO : P ⊆ O) (hPO' : P ∪ O' = univ) {f g : M → ℍ[ℝ]}
    (hf : F.IsConjugation F₂ (.ofSet P hP) V f) (hg : F.IsConjugation F₂ (.ofSet O' h.isOpen') V g)
    (hfg : ∀ x ∈ P ∩ O' ∩ V, f x * v x = g x) {C : Set M} (hCP : C ⊆ P) {s : M → ℍ[ℝ]}
    (hs : ∀ᶠ x in 𝓝ˢ C, F.IsSmoothAt s x ∧ ‖s x‖ = 1 ∧ (x ∈ V → f x = s x))
    (hF : F₂.IsRelative F C) : F.AreIsomorphicAlong C F₁ F₂ := by
  classical
  have hT := hF.isIdentification_frame.symm
  rw [OpenPartialHomeomorph.refl_symm] at hT
  obtain ⟨Uf, bf, hUf, hUf'⟩ := exists_isBundleMap_of_isConjugation hT hP hf
  obtain ⟨Ug, bg, hUg, hUg'⟩ := exists_isBundleMap_of_isConjugation hT h.isOpen' hg
  -- near `C`
  obtain ⟨K, hK, -, hKC, e⟩ := hF.exists_isIdentification
  obtain ⟨N, hN, hCN, hN'⟩ : ∃ N, IsOpen N ∧ C ⊆ N ∧ N ⊆
      {x | (F.IsSmoothAt s x ∧ ‖s x‖ = 1 ∧ (x ∈ V → f x = s x)) ∧ x ∈ Kᶜ ∧ x ∈ P} :=
    mem_nhdsSet_iff_exists.1 (inter_mem hs (inter_mem (hK.isOpen_compl.mem_nhdsSet.2 fun x hx =>
      disjoint_right.1 hKC hx) (hP.mem_nhdsSet.2 hCP)))
  have h0 {x : M} (hx : x ∈ N) : s x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hN' hx).1.2.1])
  have hs' (x : M) (hx : x ∈ N) : F.IsSmoothAt (fun x => (s x)⁻¹) x ∧ ‖(s x)⁻¹‖ = 1 :=
    ⟨isSmoothAt_inv (hN' hx).1.1 (h0 hx), by simp [(hN' hx).1.2.1]⟩
  obtain ⟨W, c, hW, hWs⟩ := exists_isBundleMap_conj hN hs'
  -- the isomorphisms near each point
  have h1 := h.isBundleMap.trans (hW.trans (isBundleMap_of_isIdentification e.symm))
  have h2 := h.isBundleMap.trans hUf
  have h3 := h.isBundleMap'.trans hUg
  let Ψ (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if x ∈ N then W x else if x ∈ P then Uf x else (U x).trans (Ug x)
  have hΨN {x : M} (hx : x ∈ N) : Ψ x = W x := if_pos hx
  have hΨP {x : M} (hx : x ∈ P) (hxV : x ∈ V) (hxr : (lift x : Cover I M) ∈ regular) :
      Ψ x = Uf x := by
    by_cases hxN : x ∈ N
    · refine (hΨN hxN).trans (LinearIsometryEquiv.ext fun q => ?_)
      rw [hWs x hxN, hUf' x hx hxV hxr, (hN' hxN).1.2.2 hxV, inv_inv]
    · exact (if_neg hxN).trans (if_pos hx)
  have hΨO {x : M} (hx : x ∈ O') (hxV : x ∈ V) (hxr : (lift x : Cover I M) ∈ regular) :
      Ψ x = (U x).trans (Ug x) := by
    by_cases hxP : x ∈ P
    · refine (hΨP hxP hxV hxr).trans (LinearIsometryEquiv.ext fun q => ?_)
      have h4 := hfg x ⟨⟨hxP, hx⟩, hxV⟩
      have h5 : v x ≠ 0 := fun h5 => by
        have h6 := hg.norm_eq_one x
        rw [← h4, h5, mul_zero, norm_zero] at h6
        exact zero_ne_one h6
      rw [hUf' x hxP hxV hxr, LinearIsometryEquiv.trans_apply, hUg' x hx hxV hxr,
        h.apply_eq q (hPO hxP) hx, ← h4]
      simp [mul_assoc, h5]
    · exact (if_neg fun hxN => hxP (hN' hxN).2.2).trans (if_neg hxP)
  obtain ⟨a, ha⟩ := exists_isBundleMap_of_forall_dense (F := F₁) (G := F₂) (j := .refl M)
    (U := Ψ) hV (fun x p q => by
      simp only [Ψ]
      split_ifs
      exacts [hW.map_mul x p q, hUf.map_mul x p q, h3.map_mul x p q]) fun x _ => by
      by_cases hxN : x ∈ N
      · exact ⟨_, _, _, _, h1, ⟨hPO (hN' hxN).2.2, hxN, (hN' hxN).2.1⟩, by simp, hΨN hxN,
          fun y hy => ⟨mem_univ y, rfl, fun _ _ => hΨN hy.2.1⟩⟩
      by_cases hxP : x ∈ P
      · exact ⟨_, _, _, _, h2, ⟨hPO hxP, hxP⟩, by simp, (if_neg hxN).trans (if_pos hxP),
          fun y hy => ⟨mem_univ y, rfl, fun hyV hyr => hΨP hy.2 hyV hyr⟩⟩
      · have hx := (hPO'.ge (mem_univ x)).resolve_left hxP
        exact ⟨_, _, _, _, h3, ⟨hx, hx⟩, by simp, (if_neg hxN).trans (if_neg hxP),
          fun y hy => ⟨mem_univ y, rfl, fun hyV hyr => hΨO hy.1 hyV hyr⟩⟩
  refine ⟨Ψ, a, fun x => (s x)⁻¹, ha, ?_⟩
  filter_upwards [hN.mem_nhdsSet.2 hCN] with x hx
  exact ⟨hs' x hx, fun q => by rw [hΨN hx, hWs x hx]⟩

end FurtherProofs.Orbifold.QuaternionBundle
