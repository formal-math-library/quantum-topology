/-
The eigenvalues of surfaces in instanton homology follow from those of two manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Laws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.Similar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.Tori
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.TorusGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.Triangles
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Rotation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Turn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights

/-!
# Eigenvalues of surfaces

The eigenvalues of a surface of genus `g` on instanton homology are `2 k` and `2 k i`, `|k| < g`,
and the top summand of the product of the surface with the circle is a line.

## Main results

* `InstantonKnot.ValueLaws.hasValues`: the eigenvalues.
* `InstantonKnot.ValueLaws.finrank_topEigenspace`: the top summand.
* `InstantonKnot.ValueLaws.laws`: all laws of instanton homology.
-/

open scoped Manifold ContDiff TensorProduct
open Set Module InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Marked.finiteDimensional_homology

/-- Similar manifolds have isomorphic homologies. -/
theorem BasicLaws.exists_equiv (L : BasicLaws) {A B : Marked} {a : FloerData A.orientation A.curve}
    {b : FloerData B.orientation B.curve} (h : A.IsSimilar B) (d : OrientationData a)
    (d' : OrientationData b) :
    ∃ e : d.homology ≃ₗ[ℂ] d'.homology,
        (∀ x, e (d.muOfMap A.surface x) = d'.muOfMap B.surface (e x)) ∧
      ∀ x, e (d.muPoint x) = d'.muPoint (e x) := by
  obtain ⟨f, hf, hs, hw⟩ := h
  obtain ⟨e, he, hpt, -⟩ := L.exists_equiv_of_diffeomorph f hf hw d d'
  refine ⟨e, fun x => ?_, hpt⟩
  have hB := B.isCircleMap_surface
  rw [← he _ hB, (L.isAdditive_mu d).eq_of_sameClassOn A.isCircleMap_surface
    ⟨hB.contMDiff.comp f.contMDiff, fun y => hB.norm_eq_one (f y)⟩ hs]

namespace ValueLaws

open Marked

variable (L : ValueLaws) {A B : Marked} {g : ℕ} {a : FloerData A.orientation A.curve}
  {b : FloerData B.orientation B.curve}
include L

/-- The degrees modulo eight turn the values. -/
theorem jointEigenspace_turn (d : OrientationData a) {θ : A.Y → ℂ} (hθ : IsCircleMap θ) {z p : ℂ}
    (h : jointEigenspace (d.muOfMap θ) d.muPoint z p ≠ ⊥) :
    jointEigenspace (d.muOfMap θ) d.muPoint (-Complex.I * z) (-p) ≠ ⊥ := by
  obtain ⟨δ, hδ⟩ := L.exists_degree d
  obtain ⟨T, hT, hT', -⟩ := d.exists_turn hδ
  obtain ⟨x, hx, hR, hP⟩ := exists_eigenvector (L.commute_muPoint d hθ) h
  refine jointEigenspace_ne_bot_of_apply_eq (T.map_ne_zero_iff.2 hx) ?_ ?_
  · have h1 := hT θ x
    rw [hR, map_smul] at h1
    rw [mul_smul, h1, smul_smul]
    simp
  · have h1 := hT' x
    rw [hP, map_smul] at h1
    rw [neg_smul, h1, neg_neg]

/-- Similar manifolds have the same values. -/
theorem hasValues_of_isSimilar (h : A.IsSimilar B) (d : OrientationData a) {d' : OrientationData b}
    (hB : HasValues (d'.muOfMap B.surface) d'.muPoint g ∧
      finrank ℂ ↥(topEigenspace (d'.muOfMap B.surface) d'.muPoint g) = 1) :
    HasValues (d.muOfMap A.surface) d.muPoint g ∧
      finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint g) = 1 := by
  obtain ⟨e, he, hpt⟩ := L.exists_equiv h d d'
  refine ⟨fun z p h0 => hB.1 z p ?_, ?_⟩
  · rw [← map_jointEigenspace e he hpt]
    exact mt Submodule.map_eq_bot_iff.1 h0
  · rw [← hB.2]
    have h1 := map_jointEigenspace e he hpt (2 * ((g : ℤ) : ℂ) - 2) 2
    exact (e.finrank_map_eq _).symm.trans (congrArg (fun S : Submodule ℂ _ => finrank ℂ ↥S) h1)

/-- **Values of a surface** are values of the product of the surface with the circle. -/
theorem hasValues_of_isProductOf (hg : 0 < g) (hP : ∀ {P : Marked}, P.IsProductOf g →
    ∀ {b : FloerData P.orientation P.curve} (d : OrientationData b),
      HasValues (d.muOfMap P.surface) d.muPoint g)
    (hA : IsOddSurface A.curve A.surface g) (d : OrientationData a) :
    HasValues (d.muOfMap A.surface) d.muPoint g := by
  intro z p h0
  obtain ⟨P, b, d', m, y₀, hP', h1, hs, hpt⟩ := L.exists_action hg hA d
  obtain ⟨x, hx, hR, hQ⟩ := exists_eigenvector (L.commute_muPoint d A.isCircleMap_surface) h0
  refine hP hP' d' z p (jointEigenspace_ne_bot (L.commute_muPoint d' P.isCircleMap_surface)
    (φ := m.flip x) (fun h => hx ?_) (fun y => ?_) fun y => ?_)
  · rw [← h1 x, ← m.flip_apply, h, LinearMap.zero_apply]
  · rw [m.flip_apply, hs, hR, map_smul, m.flip_apply]
  · rw [m.flip_apply, hpt, hQ, map_smul, m.flip_apply]

/-- The values of the 3-torus. -/
theorem hasValues_of_isProductOf_one (hA : A.IsProductOf 1) (d : OrientationData a) :
    HasValues (d.muOfMap A.surface) d.muPoint 1 ∧
      finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint (1 : ℕ)) = 1 := by
  obtain ⟨B, b, d', hB, h⟩ := L.exists_hasValues 1 one_pos one_le_two
  exact L.hasValues_of_isSimilar (hA.isTwistedProduct.isSimilar hB) d h

/-- The values of a torus. -/
theorem hasValues_one (hA : IsOddSurface A.curve A.surface 1) (d : OrientationData a) :
    HasValues (d.muOfMap A.surface) d.muPoint 1 :=
  L.hasValues_of_isProductOf one_pos (fun hP _ d' => (L.hasValues_of_isProductOf_one hP d').1) hA d

/-- The values of a point, if the bundle is odd on a torus. -/
theorem eq_two_or_eq_neg_two {τ : A.Y → ℂ} (hτ : IsOddSurface A.curve τ 1) (d : OrientationData a)
    {R : End ℂ d.homology} {z p : ℂ} (h0 : jointEigenspace R d.muPoint z p ≠ ⊥) :
    p = 2 ∨ p = -2 := by
  obtain ⟨w, hw⟩ := exists_jointEigenspace_ne_bot (L.commute_muPoint d hτ.toIsCircleMap)
    fun h => h0 (le_bot_iff.1 (inf_le_right.trans h.le))
  obtain ⟨k, -, hk⟩ := L.hasValues_one (A := hτ.marked A.orientation) hτ d w p hw
  exact hk.imp And.right And.right

/-- The values of a surface follow from those where the point has the value `2`. -/
theorem hasValues_of_forall (d : OrientationData a) {θ : A.Y → ℂ} (hθ : IsCircleMap θ)
    (hp : ∀ z p, jointEigenspace (d.muOfMap θ) d.muPoint z p ≠ ⊥ → p = 2 ∨ p = -2)
    (h : ∀ z, jointEigenspace (d.muOfMap θ) d.muPoint z 2 ≠ ⊥ → ∃ k : ℤ, |k| < g ∧ z = 2 * k) :
    HasValues (d.muOfMap θ) d.muPoint g := by
  intro z p h0
  obtain rfl | rfl := hp z p h0
  · obtain ⟨k, hk, rfl⟩ := h z h0
    exact ⟨k, hk, .inl ⟨rfl, rfl⟩⟩
  · have h1 := L.jointEigenspace_turn d hθ h0
    rw [neg_neg] at h1
    obtain ⟨k, hk, hz⟩ := h _ h1
    refine ⟨k, hk, .inr ⟨?_, rfl⟩⟩
    linear_combination Complex.I * hz + z * Complex.I_mul_I

/-- A torus on which the bundle is odd is nilpotent where the point has the value `2`. -/
theorem maxGenEigenspace_le {τ : A.Y → ℂ} (hτ : IsOddSurface A.curve τ 1)
    (d : OrientationData a) :
    End.maxGenEigenspace d.muPoint 2 ≤ End.maxGenEigenspace (d.muOfMap τ) 0 := by
  refine maxGenEigenspace_le_of_forall (L.commute_muPoint d hτ.toIsCircleMap) fun w hw => ?_
  obtain ⟨k, hk, h⟩ := L.hasValues_one (A := hτ.marked A.orientation) hτ d w 2 hw
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := h <;> simp

theorem topEigenspace_one {τ : A.Y → ℂ} (hτ : IsOddSurface A.curve τ 1) (d : OrientationData a) :
    topEigenspace (d.muOfMap τ) d.muPoint 1 = End.maxGenEigenspace d.muPoint 2 := by
  rw [topEigenspace, Int.cast_one, mul_one, sub_self]
  exact inf_eq_right.2 (L.maxGenEigenspace_le hτ d)

/-- **The values of a twisted product**: its top part is a line. -/
theorem hasValues_of_isTwistedProduct (hg : 0 < g) (hA : A.IsTwistedProduct g)
    (d : OrientationData a) : HasValues (d.muOfMap A.surface) d.muPoint g ∧
      finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint g) = 1 := by
  induction g generalizing A with
  | zero => exact absurd hg (lt_irrefl 0)
  | succ g ih =>
    obtain h2 | h2 := le_or_gt (g + 1) 2
    · obtain ⟨B, b, d', hB, h⟩ := L.exists_hasValues (g + 1) hg h2
      exact L.hasValues_of_isSimilar (hA.isSimilar hB) d h
    obtain ⟨M, P, B, E, τ, hE, hM, hP, hB, hτ, hfit⟩ :=
      exists_excision_isTwistedProduct (g := g) (by omega)
    obtain ⟨m, ⟨dM⟩⟩ := L.exists_data M
    obtain ⟨p, ⟨dP⟩⟩ := L.exists_data P
    obtain ⟨b, ⟨dB⟩⟩ := L.exists_data B
    obtain ⟨hvM, hlM⟩ := ih (by omega) hM dM
    obtain ⟨hvP, hlP⟩ : HasValues (dP.muOfMap P.surface) dP.muPoint 2 ∧
        finrank ℂ ↥(topEigenspace (dP.muOfMap P.surface) dP.muPoint (2 : ℕ)) = 1 := by
      obtain ⟨N, n, dN, hN, h⟩ := L.exists_hasValues 2 two_pos le_rfl
      exact L.hasValues_of_isSimilar (hP.isSimilar hN) dP h
    have hline {K : Marked} {θ : K.Y → ℂ} (hθ : IsOddSurface K.curve θ E.genus)
        (hS : IsProduct E.S θ) {a : FloerData K.orientation K.curve} (d : OrientationData a) :
        finrank ℂ ↥(topEigenspace (d.muOfMap θ) d.muPoint E.genus) ≤ 1 := by
      rw [hE] at hθ ⊢
      exact (L.hasValues_of_isProductOf_one (A := hθ.marked K.orientation)
        ⟨hθ, exists_isRotation (A := hθ.marked K.orientation) hS⟩ d).2.le
    obtain ⟨e, hmu, hb, -⟩ := L.multiplies E hline dM dP dB
    have htop {N : Marked} {θ : N.Y → ℂ} (hθ : IsOddSurface N.curve θ E.genus)
        {n : FloerData N.orientation N.curve} (dN : OrientationData n) :
        topEigenspace (dN.muOfMap θ) dN.muPoint E.genus = End.maxGenEigenspace dN.muPoint 2 := by
      rw [hE] at hθ ⊢
      exact L.topEigenspace_one hθ dN
    rw [htop E.isOddSurface_left, htop E.isOddSurface_right, htop E.isOddSurface] at hb
    have he := hmu M.isCircleMap_surface (P.isCircleMap_surface.mul hτ.toIsCircleMap)
      B.isCircleMap_surface hfit
    rw [(L.isAdditive_mu dP).mul P.isCircleMap_surface hτ.toIsCircleMap] at he
    have hPτ := L.commute_mu dP P.isCircleMap_surface hτ.toIsCircleMap
    have hadd := jointEigenspace_add hPτ (L.maxGenEigenspace_le hτ dP)
    have hcM := L.commute_muPoint dM M.isCircleMap_surface
    have hcP := (L.commute_muPoint dP P.isCircleMap_surface).add_left
      (L.commute_muPoint dP hτ.toIsCircleMap)
    have hgM z (h0 : jointEigenspace (dM.muOfMap M.surface) dM.muPoint z 2 ≠ ⊥) :=
      hvM.exists_eq_two_mul h0
    have hgP z (h0 : jointEigenspace (dP.muOfMap P.surface + dP.muOfMap τ) dP.muPoint z 2 ≠ ⊥) :=
      hvP.exists_eq_two_mul (hadd z ▸ h0)
    refine L.hasValues_of_isSimilar (hA.isSimilar hB) d (d' := dB) ⟨?_, ?_⟩
    · obtain ⟨_, _, _, σ, hσ, -⟩ := hB
      refine L.hasValues_of_forall dB B.isCircleMap_surface
        (fun z p h0 => L.eq_two_or_eq_neg_two hσ dB h0) fun z h0 => ?_
      obtain ⟨w, w', hw, hw', rfl⟩ := exists_add_eq_of_bijOn hcM hcP he hb h0
      obtain ⟨k, hk, rfl⟩ := hgM w hw
      obtain ⟨k', hk', rfl⟩ := hgP w' hw'
      refine ⟨k + k', ?_, by push_cast; ring⟩
      have h3 := abs_add_le k k'
      omega
    · rw [topEigenspace_natCast] at hlM hlP ⊢
      rw [← hadd] at hlP
      have h3 := finrank_jointEigenspace_eq_one hcM hcP he hb hgM hgP hlM hlP
      rwa [show 2 * (g : ℂ) - 2 + (2 * ((2 : ℕ) : ℂ) - 2) = 2 * ((g + 1 : ℕ) : ℂ) - 2 by
        push_cast; ring] at h3

/-- **Surgery triangles**: if one of the two surgeries has no such value, the other one has it as
often as the manifold. -/
theorem finrank_jointEigenspace_of_isTriangle {C : Marked} (h : A.IsTriangle B C)
    (d : OrientationData a) (d' : OrientationData b) {c : FloerData C.orientation C.curve}
    (d'' : OrientationData c) (z p : ℂ) :
    (jointEigenspace (d'.muOfMap B.surface) d'.muPoint z p = ⊥ →
      finrank ℂ ↥(jointEigenspace (d.muOfMap A.surface) d.muPoint z p) =
        finrank ℂ ↥(jointEigenspace (d''.muOfMap C.surface) d''.muPoint z p)) ∧
    (jointEigenspace (d''.muOfMap C.surface) d''.muPoint z p = ⊥ →
      finrank ℂ ↥(jointEigenspace (d.muOfMap A.surface) d.muPoint z p) =
        finrank ℂ ↥(jointEigenspace (d'.muOfMap B.surface) d'.muPoint z p)) := by
  obtain ⟨κ, f, ν, f', ν', hB, hC, hw, hw'⟩ := h
  obtain ⟨T⟩ := L.triangle hB hC hw hw' d d' d''
  have hs := hC.surface
  rw [solidTorus_turnedTube] at hs
  obtain ⟨s, s', s''⟩ := T.mu A.isCircleMap_surface B.isCircleMap_surface C.isCircleMap_surface
    hB.surface hs
  have hA := L.commute_muPoint d A.isCircleMap_surface
  have hB := L.commute_muPoint d' B.isCircleMap_surface
  have hC := L.commute_muPoint d'' C.isCircleMap_surface
  exact ⟨finrank_jointEigenspace_eq hB hC T.range_snd T.range_thd s T.fst_muPoint s' T.snd_muPoint
    s'' T.thd_muPoint, fun h0 => (finrank_jointEigenspace_eq hC hA T.range_thd T.range_fst s'
      T.snd_muPoint s'' T.thd_muPoint s T.fst_muPoint h0).symm⟩

/-- The values of another surface in the same class. -/
theorem hasValues_of_hasSurface (hg : ∀ {A : Marked}, IsOddSurface A.curve A.surface g →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a),
      HasValues (d.muOfMap A.surface) d.muPoint g) (hA : A.HasSurface g) (d : OrientationData a) :
    HasValues (d.muOfMap A.surface) d.muPoint g := by
  obtain ⟨θ, hs, hθ⟩ := hA
  have h1 := hg (A := hθ.marked A.orientation) hθ d
  have h2 := (L.isAdditive_mu d).eq_of_sameClassOn A.isCircleMap_surface hθ.toIsCircleMap hs
  rw [← h2]
  exact h1

/-- **The values of a product** follow from those of smaller surfaces. -/
theorem hasValues_of_forall_lt (hg : 2 ≤ g)
    (ih : ∀ {A : Marked}, IsOddSurface A.curve A.surface (g - 1) →
      ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a),
        HasValues (d.muOfMap A.surface) d.muPoint (g - 1))
    (hA : A.IsProductOf g) (d : OrientationData a) : HasValues (d.muOfMap A.surface) d.muPoint g ∧
      finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint g) = 1 := by
  by_cases hT : A.IsTwistedProduct g
  · exact L.hasValues_of_isTwistedProduct (by omega) hT d
  let A₁ : Marked := { A with
    grading := fun _ => 1
    contMDiff_grading := contMDiff_const
    norm_grading := fun _ => norm_one }
  have h₁ : A₁.IsProductOf g := ⟨hA.1, hA.2.imp fun _ h => ⟨h.toIsFreeCircleAction, h.surface_act⟩⟩
  obtain ⟨B, C, A', B', hBC, hAB, hA', hB, hB', -⟩ := h₁.exists_isTriangle hg
    (fun h => hT ⟨h.1, h.2.imp fun _ h => ⟨⟨h.1.toIsFreeCircleAction, h.1.surface_act⟩, h.2⟩⟩)
    fun _ => rfl
  obtain ⟨b, ⟨dB⟩⟩ := L.exists_data B
  obtain ⟨c, ⟨dC⟩⟩ := L.exists_data C
  obtain ⟨a', ⟨dA'⟩⟩ := L.exists_data A'
  obtain ⟨b', ⟨dB'⟩⟩ := L.exists_data B'
  have hvB := L.hasValues_of_hasSurface ih hB dB
  have hvB' := L.hasValues_of_hasSurface ih hB' dB'
  obtain ⟨hvA', hlA'⟩ := L.hasValues_of_isTwistedProduct (by omega) hA' dA'
  have key {z p : ℂ} (h0 : jointEigenspace (dB.muOfMap B.surface) dB.muPoint z p = ⊥)
      (h0' : jointEigenspace (dB'.muOfMap B'.surface) dB'.muPoint z p = ⊥) :
      finrank ℂ ↥(jointEigenspace (d.muOfMap A.surface) d.muPoint z p) =
        finrank ℂ ↥(jointEigenspace (dA'.muOfMap A'.surface) dA'.muPoint z p) :=
    ((L.finrank_jointEigenspace_of_isTriangle (A := A₁) hBC d dB dC z p).1 h0).trans
      ((L.finrank_jointEigenspace_of_isTriangle hAB dC dA' dB' z p).2 h0')
  have hmono {k : ℤ} (hk : |k| < ((g - 1 : ℕ) : ℤ)) : |k| < (g : ℤ) := by omega
  refine ⟨fun z p h0 => ?_, ?_⟩
  · by_cases h1 : jointEigenspace (dB.muOfMap B.surface) dB.muPoint z p = ⊥
    · by_cases h2 : jointEigenspace (dB'.muOfMap B'.surface) dB'.muPoint z p = ⊥
      · refine hvA' z p fun h3 => h0 ?_
        have h4 := key h1 h2
        rw [h3, finrank_bot] at h4
        exact Submodule.finrank_eq_zero.1 h4
      · exact (hvB' z p h2).imp fun k h => ⟨hmono h.1, h.2⟩
    · exact (hvB z p h1).imp fun k h => ⟨hmono h.1, h.2⟩
  · have h1 {N : Marked} {n : FloerData N.orientation N.curve} {dN : OrientationData n}
        (h : HasValues (dN.muOfMap N.surface) dN.muPoint (g - 1)) :
        jointEigenspace (dN.muOfMap N.surface) dN.muPoint (2 * g - 2) 2 = ⊥ := by
      by_contra h0
      obtain ⟨k, hk, h2⟩ := h.exists_eq_two_mul h0
      have h3 : k = g - 1 := by
        have h4 : (k : ℂ) = ((g - 1 : ℤ) : ℂ) := by
          push_cast
          linear_combination -h2 / 2
        exact_mod_cast h4
      have h4 := le_abs_self k
      omega
    rw [topEigenspace_natCast] at hlA' ⊢
    rw [key (h1 hvB) (h1 hvB'), hlA']

/-- If the bundle is odd on a sphere, there is no homology. -/
theorem subsingleton_homology (hA : IsOddSurface A.curve A.surface 0) (d : OrientationData a) :
    Subsingleton d.homology := by
  obtain ⟨b, d', _⟩ := L.exists_subsingleton_homology hA
  have : A.IsSimilar A := by
    refine ⟨.refl _ _ _, .id _, ⟨fun _ => 0, continuousOn_const, fun y _ => by simp⟩,
      fun _ _ => 1, fun z _ => ⟨univ, Filter.univ_mem, by simp⟩, fun z hz => ?_⟩
    simp at hz
  obtain ⟨e, -⟩ := L.exists_equiv this d d'
  exact e.toEquiv.subsingleton

/-- **The values of a surface of genus `g`.** -/
theorem hasValues (hA : IsOddSurface A.curve A.surface g) (d : OrientationData a) :
    HasValues (d.muOfMap A.surface) d.muPoint g := by
  induction g generalizing A with
  | zero =>
    have := L.subsingleton_homology hA d
    exact fun z p h0 => (h0 (Subsingleton.elim _ _)).elim
  | succ g ih =>
    obtain rfl | hg := g.eq_zero_or_pos
    · exact L.hasValues_one hA d
    · exact L.hasValues_of_isProductOf g.succ_pos (fun hP _ d' =>
        (L.hasValues_of_forall_lt (g := g + 1) (by omega) (fun h _ d => ih h d) hP d').1) hA d

/-- The values of a surface, where the point has the value `2`. -/
theorem exists_eq_two_mul {θ : A.Y → ℂ} (hθ : IsOddSurface A.curve θ g) (d : OrientationData a)
    {z : ℂ} (h0 : jointEigenspace (d.muOfMap θ) d.muPoint z 2 ≠ ⊥) : ∃ k : ℤ, |k| < g ∧ z = 2 * k :=
  (L.hasValues (A := hθ.marked A.orientation) hθ d).exists_eq_two_mul h0

/-- The other values. -/
theorem exists_eq_two_mul_I {θ : A.Y → ℂ} (hθ : IsOddSurface A.curve θ g) (d : OrientationData a)
    {z p : ℂ} (hp : p ≠ 2) (h0 : jointEigenspace (d.muOfMap θ) d.muPoint z p ≠ ⊥) :
    p = -2 ∧ ∃ k : ℤ, |k| < g ∧ z = 2 * k * Complex.I := by
  obtain ⟨k, hk, ⟨-, h⟩ | ⟨hz, h⟩⟩ := L.hasValues (A := hθ.marked A.orientation) hθ d z p h0
  · exact (hp h).elim
  · exact ⟨h, k, hk, hz⟩

/-- The top part of a product of a surface with the circle is a line. -/
theorem finrank_topEigenspace_of_isProductOf (hg : 0 < g) (hA : A.IsProductOf g)
    (d : OrientationData a) : finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint g) = 1 := by
  obtain rfl | hg := (Nat.succ_le_of_lt hg).eq_or_lt
  · exact (L.hasValues_of_isTwistedProduct hg hA.isTwistedProduct d).2
  · exact (L.hasValues_of_forall_lt hg (fun h _ d => L.hasValues h d) hA d).2

/-- **The top part of the product of a surface with the circle is a line.** -/
theorem finrank_topEigenspace {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {θ : A.Y → ℂ} (hg : 0 < g)
    (hθ : IsOddSurface A.curve θ g) (hS : IsProduct S θ) (d : OrientationData a) :
    finrank ℂ ↥(topEigenspace (d.muOfMap θ) d.muPoint g) = 1 :=
  L.finrank_topEigenspace_of_isProductOf (A := hθ.marked A.orientation) hg
    ⟨hθ, exists_isRotation (A := hθ.marked A.orientation) hS⟩ d

/-- **All laws of instanton homology** follow from those that determine the eigenvalues. -/
theorem laws : Laws where
  toBasicLaws := L.toBasicLaws
  exists_eq_two_mul := fun hθ _ d _ h => L.exists_eq_two_mul hθ d h
  exists_eq_two_mul_I := fun hθ _ d _ _ hp h => L.exists_eq_two_mul_I hθ d hp h
  finrank_topEigenspace := fun hg hθ hS _ d => L.finrank_topEigenspace hg hθ hS d
  excision := fun E => L.multiplies E fun {K θ} hθ hS a d => by
    obtain h | h := E.genus.eq_zero_or_pos
    · have : Subsingleton d.homology :=
        L.subsingleton_homology (A := hθ.marked K.orientation) (h ▸ hθ) d
      exact (Submodule.finrank_le _).trans (finrank_zero_of_subsingleton.trans_le zero_le_one)
    · exact (L.finrank_topEigenspace h hθ hS d).le

end ValueLaws

end FurtherProofs.InstantonKnot
