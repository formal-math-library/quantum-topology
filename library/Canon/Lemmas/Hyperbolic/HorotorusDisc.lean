/-
Discs in a complete hyperbolic 3-manifold whose boundary lies on a horotorus of a cusp.
-/
import Canon.Hyperbolic.Cusp
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Surface.Circle

/-!
# Discs with boundary on a horotorus

Let `S` be a complete hyperbolic structure on `X` and let the closed horoball with coordinate `g`
cover a rank two cusp of `S`. For `c > 1` the image in `X` of the horosphere of height `c` of
this coordinate is a torus inside the cusp, a horotorus.

* `Hyperbolic.CompleteStructure.exists_isClosedEmbedding_of_isCuspHoroball`: the image of the
  horoball is a closed end `(S¹ × S¹) × [1, ∞)` of `X`, whose levels are the images of the
  horospheres.
* `Hyperbolic.CompleteStructure.exists_continuous_range_subset_horotorus`: a continuous map of the
  closed disc into `X` that sends the boundary circle into the horotorus agrees on the circle
  with a continuous map of the disc into the horotorus. The disc lifts to `H³`; the lift of the
  circle stays in one translate of the horoball, hence on one horosphere, and the lifted disc is
  projected onto this horosphere along the geodesics that end at its centre.
-/

open Set Metric Matrix

namespace Hyperbolic.CompleteStructure

open UpperHalfSpace

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The translates of the open horoball of a cusp under two elements of the group are equal or
disjoint. -/
theorem image_horoball_eq_or_disjoint {g : SpecialLinearGroup (Fin 2) ℂ} (hg : S.IsCuspHoroball g)
    {γ δ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) (hδ : δ ∈ S.Γ) :
    γ '' horoball g = δ '' horoball g ∨ Disjoint (γ '' horoball g) (δ '' horoball g) := by
  obtain ⟨hinv, γ₁, γ₂, w₁, w₂, h₁, h₂, -, hstab⟩ := hg
  by_cases hne : (γ '' horoball g ∩ δ '' horoball g).Nonempty
  · left
    obtain ⟨x, ⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩ := hne
    have hsub : horoball g ⊆ closedHoroball g := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, le_of_lt (show 1 < r.t from hr), rfl⟩
    have hmem : δ⁻¹ * γ ∈ S.Γ := S.Γ.mul_mem (S.Γ.inv_mem hδ) hγ
    have hfix : (δ⁻¹ * γ) '' closedHoroball g = closedHoroball g := by
      rcases hinv _ hmem with h | h
      · exact h
      · refine absurd (hsub hq) (disjoint_left.1 h ⟨p, hsub hp, ?_⟩)
        change δ.symm (γ p) = q
        rw [← hpq]
        exact δ.symm_apply_apply q
    have hcl := (hstab _).1 ⟨hmem, hfix⟩
    have himg := image_smul_setOf_t_mem_of_mem_closure h₁ h₂ hcl (Ioi 1)
    have himg' : (δ⁻¹ * γ) '' horoball g = horoball g := himg
    calc γ '' horoball g = δ '' ((δ⁻¹ * γ) '' horoball g) := by
          rw [image_image]
          refine image_congr fun r _ => ?_
          change γ r = δ (δ.symm (γ r))
          rw [δ.apply_symm_apply]
      _ = δ '' horoball g := by rw [himg']
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne))

/-- A disc with boundary on a horotorus of a cusp: if the closed horoball with coordinate `g`
covers a rank two cusp and a continuous map `d` of the closed disc into `X` sends the boundary
circle into the image of the horosphere of height `c > 1` of this coordinate, then `d` agrees on
the circle with a continuous map of the disc into this image. -/
theorem exists_continuous_range_subset_horotorus {g : SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) {c : ℝ} (hc : 1 < c) {d : closedBall (0 : ℂ) 1 → X}
    (hd : Continuous d)
    (hT : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      d z ∈ S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = c})) :
    ∃ e : closedBall (0 : ℂ) 1 → X, Continuous e ∧
      range e ⊆ S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = c}) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e z = d z := by
  have hc0 : 0 < c := lt_trans one_pos hc
  have hsc : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  have hlpc : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have cov := S.proj_isCoveringMap
  let a₀ : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  obtain ⟨e₀, he₀⟩ := S.proj_surj (d a₀)
  obtain ⟨d', ⟨-, hd'⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨d, hd⟩ a₀ e₀ he₀
  have hd'q : ∀ z, S.proj (d' z) = d z := fun z => congrFun hd' z
  -- the lift of the boundary circle lies in one translate of the open horoball
  set B : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1} with hB
  have hBconn : IsPreconnected B := by
    rw [hB, ← Circle.range_toClosedBall]
    exact isPreconnected_range Circle.toClosedBall.continuous
  have hBne : B.Nonempty := ⟨⟨1, by simp⟩, by simp [hB]⟩
  have hlift : ∀ z ∈ B, ∃ γ ∈ S.Γ, ∃ p : UpperHalfSpace, p.t = c ∧ γ (g • p) = d' z := by
    intro z hz
    obtain ⟨_, ⟨p, hp, rfl⟩, hpz⟩ := hT z hz
    rw [← hd'q z] at hpz
    obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hpz
    exact ⟨γ, hγ, p, hp, hγp⟩
  obtain ⟨γ₀, hγ₀⟩ :
      ∃ γ₀ : S.Γ, d' '' B ⊆ (γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball g := by
    refine (hBconn.image d' d'.continuous.continuousOn).exists_subset_of_subset_iUnion
      (hBne.image d') (U := fun γ : S.Γ => (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball g)
      (fun γ => (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).toHomeomorph.isOpenMap _ (isOpen_horoball g))
      (fun γ δ => S.image_horoball_eq_or_disjoint hg γ.2 δ.2) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨γ, hγ, p, hp, hγp⟩ := hlift z hz
    exact mem_iUnion.2 ⟨⟨γ, hγ⟩, g • p, ⟨p, show 1 < p.t by rw [hp]; exact hc, rfl⟩, hγp⟩
  obtain ⟨hinv, γ₁, γ₂, w₁, w₂, h₁, h₂, -, hstab⟩ := hg
  -- the lift of the boundary circle lies on the horosphere of height `c` of this translate
  set q : closedBall (0 : ℂ) 1 → UpperHalfSpace :=
    fun z => g⁻¹ • (γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm (d' z) with hq
  have hqc : Continuous q :=
    (continuous_const_smul g⁻¹).comp
      ((γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm.continuous.comp d'.continuous)
  have hgq : ∀ z, g • q z = (γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm (d' z) := fun z => by
    rw [hq, smul_inv_smul]
  have hqt : ∀ z ∈ B, (q z).t = c := by
    intro z hz
    obtain ⟨γ, hγ, p, hp, hγp⟩ := hlift z hz
    obtain ⟨_, ⟨r, hr, rfl⟩, hrz⟩ := hγ₀ ⟨z, hz, rfl⟩
    have hqr : q z = r := by
      rw [hq]
      simp only
      rw [← hrz, IsometryEquiv.symm_apply_apply, inv_smul_smul]
    have hmem : (γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ * γ ∈ S.Γ :=
      S.Γ.mul_mem (S.Γ.inv_mem γ₀.2) hγ
    have hval : ((γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ * γ) (g • p) = g • r := by
      change (γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm (γ (g • p)) = g • r
      rw [hγp, ← hrz, IsometryEquiv.symm_apply_apply]
    have hfix : ((γ₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ * γ) '' closedHoroball g =
        closedHoroball g := by
      rcases hinv _ hmem with h | h
      · exact h
      · refine absurd (⟨r, le_of_lt (show 1 < r.t from hr), rfl⟩ : g • r ∈ closedHoroball g)
          (disjoint_left.1 h ⟨g • p, ⟨p, ?_, rfl⟩, hval⟩)
        show 1 ≤ p.t
        rw [hp]
        exact le_of_lt hc
    obtain ⟨m, n, hmn⟩ := (mem_closure_pair_iff_of_translation h₁ h₂).1 ((hstab _).1 ⟨hmem, hfix⟩)
    have hr' : r = UpperHalfSpace.mk (p.z + (m * w₁ + n * w₂)) p.t p.t_pos :=
      MulAction.injective g (hval.symm.trans (hmn p))
    rw [hqr, hr', mk_t, hp]
  refine ⟨fun z => S.proj (g • UpperHalfSpace.mk (q z).z c hc0), ?_, ?_, ?_⟩
  · refine S.proj_continuous.comp ((continuous_const_smul g).comp ?_)
    exact Continuous.subtype_mk
      (((continuous_fst.comp continuous_coords).comp hqc).prodMk continuous_const) _
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, ⟨_, mk_t _ _ _, rfl⟩, rfl⟩
  · intro z hz
    have hmk : UpperHalfSpace.mk (q z).z c hc0 = q z :=
      UpperHalfSpace.ext (mk_z _ _ _) (by rw [mk_t, hqt z hz])
    change S.proj (g • UpperHalfSpace.mk (q z).z c hc0) = d z
    rw [hmk, hgq, ← hd'q z]
    have := S.proj_apply_of_mem (S.Γ.inv_mem γ₀.2) (d' z)
    exact this

/-- A rank two cusp is a closed end of the form `(S¹ × S¹) × [1, ∞)`: if the closed horoball with
coordinate `g` covers a rank two cusp, its image in `X` is the image of a closed embedding `E` of
`(S¹ × S¹) × [1, ∞)`, and for every set `J` of heights the part of the end at the levels in `J`
is the image of the set of the points of the horoball whose height in the coordinate `g` lies in
`J`. -/
theorem exists_isClosedEmbedding_of_isCuspHoroball [T2Space X]
    {g : SpecialLinearGroup (Fin 2) ℂ} (hg : S.IsCuspHoroball g) :
    ∃ E : (Circle × Circle) × Ici (1 : ℝ) → X, Topology.IsClosedEmbedding E ∧
      ∀ J : Set ℝ, E '' {q | (q.2 : ℝ) ∈ J} =
        S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t ∧ p.t ∈ J}) := by
  obtain ⟨hinv, γ₁, γ₂, w₁, w₂, h₁, h₂, hli, hstab⟩ := hg
  have hγ₁ : γ₁ ∈ S.Γ := ((hstab γ₁).2 (Subgroup.subset_closure (mem_insert _ _))).1
  have hγ₂ : γ₂ ∈ S.Γ := ((hstab γ₂).2 (Subgroup.subset_closure (mem_insert_of_mem _ rfl))).1
  obtain ⟨G, hG, -, hform⟩ := S.exists_isClosedEmbedding_torus_prod_Ici hγ₁ hγ₂ h₁ h₂ hli
    fun p q hp hq hpq => by
      obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hpq
      have hfix : γ '' closedHoroball g = closedHoroball g := by
        rcases hinv γ hγ with h | h
        · exact h
        · exact absurd (hγp ▸ ⟨q, hq, rfl⟩ : γ (g • p) ∈ closedHoroball g)
            (disjoint_left.1 h ⟨g • p, ⟨p, hp, rfl⟩, rfl⟩)
      obtain ⟨m, n, hmn⟩ :=
        (mem_closure_pair_iff_of_translation h₁ h₂).1 ((hstab γ).1 ⟨hγ, hfix⟩)
      have e : q = UpperHalfSpace.mk (p.z + (m * w₁ + n * w₂)) p.t p.t_pos :=
        MulAction.injective g (hγp.symm.trans (hmn p))
      exact ⟨m, n, by rw [e, mk_z], by rw [e, mk_t]⟩
  refine ⟨fun q => G (q.1.1, q.1.2, q.2),
    hG.comp (Homeomorph.prodAssoc Circle Circle (Ici (1 : ℝ))).isClosedEmbedding, fun J => ?_⟩
  ext x
  constructor
  · rintro ⟨⟨⟨u, v⟩, t⟩, ht, rfl⟩
    obtain ⟨a, rfl⟩ := Circle.isOpenQuotientMap_exp_two_pi_mul.surjective u
    obtain ⟨b, rfl⟩ := Circle.isOpenQuotientMap_exp_two_pi_mul.surjective v
    change G (_, _, t) ∈ _
    rw [hform]
    refine ⟨_, ⟨UpperHalfSpace.mk (a * w₁ + b * w₂) t (lt_of_lt_of_le one_pos t.2), ⟨?_, ?_⟩, rfl⟩,
      rfl⟩
    · exact t.2
    · exact ht
  · rintro ⟨_, ⟨p, ⟨hp1, hpJ⟩, rfl⟩, rfl⟩
    obtain ⟨a, b, hz⟩ : ∃ a b : ℝ, p.z = a * w₁ + b * w₂ := by
      set B := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hB
      have hz := B.sum_repr p.z
      rw [Fin.sum_univ_two, hB, coe_basisOfLinearIndependentOfCardEqFinrank] at hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at hz
      exact ⟨_, _, hz.symm⟩
    refine ⟨((Circle.exp (2 * Real.pi * a), Circle.exp (2 * Real.pi * b)), ⟨p.t, hp1⟩), hpJ, ?_⟩
    change G (_, _, _) = _
    rw [hform]
    congr 2
    exact UpperHalfSpace.ext hz.symm rfl

end Hyperbolic.CompleteStructure
