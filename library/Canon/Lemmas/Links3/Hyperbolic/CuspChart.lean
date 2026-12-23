/-
Charts of the rank two cusps of a complete hyperbolic 3-manifold: the covering translations.
-/
import Canon.Published3.Hyperbolic.CuspChart
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Hyperbolic.StructureHausdorff

/-!
# Charts of rank two cusps

A chart `e` of a rank two cusp of a complete hyperbolic manifold `X = H³/Γ`, for the translations by
`w₁` and `w₂`, comes from a closed horoball that covers a cusp.

* `Published3.IsTorusCuspChart.exists_isCuspHoroball`: the translations by `w₁` and `w₂` belong to
  `Γ`, and they generate the group of the elements that preserve the horoball.
* `Published3.IsTorusCuspChart.isClosedEmbedding`,
  `Published3.IsTorusCuspChart.isCuspNeighbourhood`: a chart is a closed embedding, and its image is
  a cusp neighbourhood.
* `Published3.exists_isTorusCuspChart`: a horoball that covers a cusp, with two translations that
  generate its group, gives a chart.
-/

open Hyperbolic Matrix Set

namespace Published3

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {w₁ w₂ : ℂ}
  {e : UnitAddCircle × UnitAddCircle × Ici (1 : ℝ) → X}

/-- A translation of a horoball that does not change the images of its points in `X` belongs to the
group of the structure. -/
theorem exists_mem_of_proj_shift_eq {g : SpecialLinearGroup (Fin 2) ℂ} {v : ℂ}
    (h : ∀ p : UpperHalfSpace, 1 ≤ p.t → S.proj (g • UpperHalfSpace.shift v p) = S.proj (g • p)) :
    ∃ γ ∈ S.Γ, ∀ p, γ (g • p) = g • UpperHalfSpace.shift v p := by
  set τ : UpperHalfSpace ≃ᵢ UpperHalfSpace := moebius g * translation v * (moebius g)⁻¹ with hτ
  have hτp : ∀ p, τ (g • p) = g • UpperHalfSpace.shift v p := fun p => by
    change moebius g (translation v ((moebius g)⁻¹ (moebius g p))) = _
    rw [show (moebius g)⁻¹ (moebius g p) = p from (moebius g).symm_apply_apply p]
    rfl
  obtain ⟨q, hq⟩ := horoball_nonempty g
  have hp : ∀ q ∈ horoball g, S.proj (τ q) = S.proj q := by
    rintro _ ⟨p, hp, rfl⟩
    exact (congrArg S.proj (hτp p)).trans (h p (le_of_lt hp))
  obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 (hp q hq).symm
  refine ⟨γ, hγ, fun p => ?_⟩
  obtain ⟨V, hV, hqV, hinj⟩ := S.proj_isCoveringMap.isLocalHomeomorph.isLocallyInjective (τ q)
  have h1 : γ = τ := eq_of_forall_mem_apply_eq
    (((hV.preimage γ.continuous).inter (hV.preimage τ.continuous)).inter
      (isOpen_horoball g)) ⟨q, ⟨(hγq ▸ hqV : γ q ∈ V), hqV⟩, hq⟩
    fun x hx => hinj hx.1.1 hx.1.2 ((S.proj_apply_of_mem hγ x).trans (hp x hx.2).symm)
  rw [h1, hτp]

/-- Let two elements of the group of the structure be the translations by `w₁` and `w₂` in the
coordinate `g` of a closed horoball, and let two points of the horoball have the same image in `X`
only if they differ by an integer combination of `w₁` and `w₂`.  Then
`(x, y, t) ↦ [g (x w₁ + y w₂, t)]` is a closed embedding of the product of a torus and a ray. -/
theorem exists_isClosedEmbedding_torusCusp {g : SpecialLinearGroup (Fin 2) ℂ}
    {γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ₁ : γ₁ ∈ S.Γ) (hγ₂ : γ₂ ∈ S.Γ)
    (h₁ : ∀ p, γ₁ (g • p) = g • UpperHalfSpace.shift w₁ p)
    (h₂ : ∀ p, γ₂ (g • p) = g • UpperHalfSpace.shift w₂ p) (hli : LinearIndependent ℝ ![w₁, w₂])
    (hpq : ∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t → S.proj (g • p) = S.proj (g • q) →
      ∃ m n : ℤ, q.z = p.z + (m * w₁ + n * w₂) ∧ q.t = p.t) :
    ∃ e : UnitAddCircle × UnitAddCircle × Ici (1 : ℝ) → X, Topology.IsClosedEmbedding e ∧
      range e = S.proj '' closedHoroball g ∧ ∀ (x y : ℝ) (t : Ici (1 : ℝ)), e (x, y, t) =
        S.proj (g • UpperHalfSpace.mk (x * w₁ + y * w₂) t (lt_of_lt_of_le one_pos t.2)) := by
  have := (CompleteStructure.t2Space_and_secondCountableTopology S).1
  obtain ⟨G, hG, hrange, hexp⟩ :=
    CompleteStructure.exists_isClosedEmbedding_torus_prod_Ici hγ₁ hγ₂ h₁ h₂ hli hpq
  set c : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero with hc
  have hcx : ∀ x : ℝ, c x = Circle.exp (2 * Real.pi * x) := fun x => by
    rw [hc, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  refine ⟨G ∘ c.prodCongr (c.prodCongr (.refl _)), hG.comp (Homeomorph.isClosedEmbedding _), ?_,
    fun x y t => ?_⟩
  · rw [EquivLike.range_comp]
    exact hrange
  · rw [← hexp, ← hcx, ← hcx]
    rfl

namespace IsTorusCuspChart

/-- The two translation vectors of a chart are linearly independent. -/
theorem linearIndependent (h : IsTorusCuspChart S w₁ w₂ e) : LinearIndependent ℝ ![w₁, w₂] := by
  obtain ⟨hinj, g, hg⟩ := h
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 : ∀ s : ℝ, ((s * a : ℝ) : UnitAddCircle) = 0 ∧ ((s * b : ℝ) : UnitAddCircle) = 0 := by
    intro s
    have h2 : ((s * a : ℝ) : ℂ) * w₁ + ((s * b : ℝ) : ℂ) * w₂ = (0 : ℝ) * w₁ + (0 : ℝ) * w₂ := by
      rw [Complex.real_smul, Complex.real_smul] at hab
      push_cast
      linear_combination (s : ℂ) * hab
    have h3 := (hg (s * a) (s * b) ⟨1, self_mem_Ici⟩).trans ((congrArg (fun z => S.proj (g •
      UpperHalfSpace.mk z 1 one_pos)) h2).trans (hg 0 0 ⟨1, self_mem_Ici⟩).symm)
    have h4 := hinj h3
    rw [Prod.mk.injEq, Prod.mk.injEq] at h4
    exact ⟨h4.1, h4.2.1⟩
  have h5 : ∀ a : ℝ, (∀ s : ℝ, ((s * a : ℝ) : UnitAddCircle) = 0) → a = 0 := by
    intro a ha
    by_contra h0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (ha (1 / 2 / a))
    rw [div_mul_cancel₀ _ h0, zsmul_one] at hn
    have h6 : (2 : ℤ) * n = 1 := by
      have h7 : (2 : ℝ) * n = 1 := by linarith
      exact_mod_cast h7
    omega
  exact ⟨h5 a fun s => (h1 s).1, h5 b fun s => (h1 s).2⟩

/-- A chart comes from a closed horoball, with some coordinate `g`, that projects onto its image:
the translations of the horoball by `w₁` and `w₂` belong to the group of the structure, and two
points of the horoball have the same image in `X` only if they differ by an integer combination of
`w₁` and `w₂`. -/
theorem exists_translation (h : IsTorusCuspChart S w₁ w₂ e) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      (∃ γ ∈ S.Γ, ∀ p, γ (g • p) = g • UpperHalfSpace.shift w₁ p) ∧
      (∃ γ ∈ S.Γ, ∀ p, γ (g • p) = g • UpperHalfSpace.shift w₂ p) ∧
      (∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t → S.proj (g • p) = S.proj (g • q) →
        ∃ m n : ℤ, q.z = p.z + (m * w₁ + n * w₂) ∧ q.t = p.t) ∧
      range e = S.proj '' closedHoroball g ∧
      ∀ (x y : ℝ) (t : Ici (1 : ℝ)), e (x, y, t) =
        S.proj (g • UpperHalfSpace.mk (x * w₁ + y * w₂) t (lt_of_lt_of_le one_pos t.2)) := by
  have hli := h.linearIndependent
  obtain ⟨hinj, g, hg⟩ := h
  have hz : ∀ p : UpperHalfSpace, ∃ x y : ℝ, x * w₁ + y * w₂ = p.z := fun p => by
    have h1 := (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).sum_repr p.z
    rw [Fin.sum_univ_two, coe_basisOfLinearIndependentOfCardEqFinrank] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at h1
    exact ⟨_, _, h1⟩
  have hg' : ∀ (p : UpperHalfSpace) (hp : 1 ≤ p.t) (x y : ℝ), x * w₁ + y * w₂ = p.z →
      e (x, y, ⟨p.t, hp⟩) = S.proj (g • p) := fun p hp x y hxy =>
    (hg x y ⟨p.t, hp⟩).trans (congrArg (fun q => S.proj (g • q)) (UpperHalfSpace.ext hxy rfl))
  refine ⟨g, exists_mem_of_proj_shift_eq fun p hp => ?_,
    exists_mem_of_proj_shift_eq fun p hp => ?_, fun p q hp hq hpq => ?_,
    Subset.antisymm ?_ ?_, hg⟩
  · obtain ⟨x, y, hxy⟩ := hz p
    rw [← hg' p hp x y hxy, ← AddCircle.coe_add_period 1 x]
    exact (hg' (UpperHalfSpace.shift w₁ p) hp (x + 1) y (by
      rw [UpperHalfSpace.shift, UpperHalfSpace.mk_z, ← hxy]
      push_cast
      ring)).symm
  · obtain ⟨x, y, hxy⟩ := hz p
    rw [← hg' p hp x y hxy, ← AddCircle.coe_add_period 1 y]
    exact (hg' (UpperHalfSpace.shift w₂ p) hp x (y + 1) (by
      rw [UpperHalfSpace.shift, UpperHalfSpace.mk_z, ← hxy]
      push_cast
      ring)).symm
  · obtain ⟨x, y, hxy⟩ := hz p
    obtain ⟨x', y', hxy'⟩ := hz q
    rw [← hg' p hp x y hxy, ← hg' q hq x' y' hxy'] at hpq
    have h1 := hinj hpq
    rw [Prod.mk.injEq, Prod.mk.injEq] at h1
    have h2 : ∀ a b : ℝ, (a : UnitAddCircle) = b → ∃ k : ℤ, b = a + k := fun a b hab => by
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
        ((AddCircle.coe_sub 1 b a).trans (sub_eq_zero.2 hab.symm))
      exact ⟨k, by rw [zsmul_one] at hk; linarith⟩
    obtain ⟨m, hm⟩ := h2 x x' h1.1
    obtain ⟨n, hn⟩ := h2 y y' h1.2.1
    refine ⟨m, n, ?_, (congrArg Subtype.val h1.2.2).symm⟩
    rw [← hxy, ← hxy', hm, hn]
    push_cast
    ring
  · rintro _ ⟨⟨⟨x⟩, ⟨y⟩, t⟩, rfl⟩
    exact ⟨_, ⟨_, t.2, rfl⟩, (hg x y t).symm⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨x, y, hxy⟩ := hz p
    exact ⟨_, hg' p hp x y hxy⟩

/-- A chart is a closed embedding of the product of a torus and a ray. -/
theorem isClosedEmbedding (h : IsTorusCuspChart S w₁ w₂ e) : Topology.IsClosedEmbedding e := by
  obtain ⟨g, ⟨γ₁, hγ₁, h₁⟩, ⟨γ₂, hγ₂, h₂⟩, hpq, -, hg⟩ := h.exists_translation
  obtain ⟨G, hG, -, hGe⟩ := exists_isClosedEmbedding_torusCusp hγ₁ hγ₂ h₁ h₂ h.linearIndependent hpq
  have he : e = G := by
    ext ⟨⟨x⟩, ⟨y⟩, t⟩
    exact (hg x y t).trans (hGe x y t).symm
  exact he ▸ hG

/-- A chart comes from a closed horoball that covers a rank two cusp, and the elements of the group
of the structure that preserve this horoball form the group generated by its translations by `w₁`
and `w₂`. -/
theorem exists_isCuspHoroball (h : IsTorusCuspChart S w₁ w₂ e) :
    ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      S.IsCuspHoroball g ∧ range e = S.proj '' closedHoroball g ∧
      (∀ p, γ₁ (g • p) = g • UpperHalfSpace.shift w₁ p) ∧
      (∀ p, γ₂ (g • p) = g • UpperHalfSpace.shift w₂ p) ∧
      (∀ γ, γ ∈ S.Γ ∧ γ '' closedHoroball g = closedHoroball g ↔
        γ ∈ Subgroup.closure {γ₁, γ₂}) ∧
      ∀ (x y : ℝ) (t : Ici (1 : ℝ)), e (x, y, t) =
        S.proj (g • UpperHalfSpace.mk (x * w₁ + y * w₂) t (lt_of_lt_of_le one_pos t.2)) := by
  obtain ⟨g, ⟨γ₁, hγ₁, h₁⟩, ⟨γ₂, hγ₂, h₂⟩, hpq, hrange, hg⟩ := h.exists_translation
  have key : ∀ γ ∈ S.Γ, ∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t → γ (g • p) = g • q →
      γ ∈ Subgroup.closure {γ₁, γ₂} := by
    intro γ hγ p q hp hq hγp
    obtain ⟨m, n, hz, ht⟩ := hpq p q hp hq (S.proj_eq_iff_exists_mem.2 ⟨γ, hγ, hγp⟩)
    have hδ : γ₁ ^ m * γ₂ ^ n ∈ S.Γ := S.Γ.mul_mem (S.Γ.zpow_mem hγ₁ m) (S.Γ.zpow_mem hγ₂ n)
    have h3 : (γ₁ ^ m * γ₂ ^ n) (g • p) = γ (g • p) := by
      rw [zpow_mul_zpow_apply_smul h₁ h₂, hγp]
      exact congrArg _ (UpperHalfSpace.ext hz.symm ht.symm)
    have h4 : (γ₁ ^ m * γ₂ ^ n)⁻¹ * γ = 1 := S.free _ (S.Γ.mul_mem (S.Γ.inv_mem hδ) hγ) (g • p) (by
      rw [IsometryEquiv.mul_apply, ← h3, IsometryEquiv.inv_apply_self])
    rw [← inv_mul_eq_one.1 h4]
    exact (Subgroup.closure {γ₁, γ₂}).mul_mem
      ((Subgroup.closure {γ₁, γ₂}).zpow_mem (Subgroup.subset_closure (mem_insert _ _)) m)
      ((Subgroup.closure {γ₁, γ₂}).zpow_mem (Subgroup.subset_closure (mem_insert_of_mem _ rfl)) n)
  have himg : ∀ γ ∈ Subgroup.closure {γ₁, γ₂}, γ '' closedHoroball g = closedHoroball g :=
    fun γ hγ => image_smul_setOf_t_mem_of_mem_closure h₁ h₂ hγ (Ici 1)
  have hle : Subgroup.closure {γ₁, γ₂} ≤ S.Γ := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    exacts [hγ₁, hγ₂]
  have hstab : ∀ γ, γ ∈ S.Γ ∧ γ '' closedHoroball g = closedHoroball g ↔
      γ ∈ Subgroup.closure {γ₁, γ₂} := by
    refine fun γ => ⟨?_, fun hγ => ⟨hle hγ, himg γ hγ⟩⟩
    rintro ⟨hγ, hγg⟩
    have hp : g • UpperHalfSpace.mk 0 1 one_pos ∈ closedHoroball g :=
      ⟨_, (le_refl (1 : ℝ) : (1 : ℝ) ≤ (UpperHalfSpace.mk 0 1 one_pos).t), rfl⟩
    obtain ⟨q, hq, hγq⟩ := hγg ▸ mem_image_of_mem γ hp
    exact key γ hγ _ q le_rfl hq hγq.symm
  refine ⟨g, γ₁, γ₂, ⟨fun γ hγ => ?_, γ₁, γ₂, w₁, w₂, h₁, h₂, h.linearIndependent, hstab⟩, hrange,
    h₁, h₂, hstab, hg⟩
  by_cases hd : Disjoint (γ '' closedHoroball g) (closedHoroball g)
  · exact Or.inr hd
  · obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, hγp⟩, ⟨q, hq, rfl⟩⟩ := Set.not_disjoint_iff.1 hd
    exact Or.inl (himg γ (key γ hγ p q hp hq hγp))

/-- The image of a chart is a cusp neighbourhood. -/
theorem isCuspNeighbourhood (h : IsTorusCuspChart S w₁ w₂ e) : S.IsCuspNeighbourhood (range e) := by
  obtain ⟨g, -, -, hg, hrange, -⟩ := h.exists_isCuspHoroball
  exact ⟨g, hg, hrange⟩

end IsTorusCuspChart

/-- Let a closed horoball, with coordinate `g`, cover a rank two cusp: the elements of the group of
the structure preserve it or move it off itself, and those that preserve it form the group generated
by two elements, which are the translations of the horoball by `w₁` and `w₂`.  Then the cusp has a
chart for `w₁` and `w₂`. -/
theorem exists_isTorusCuspChart {g : SpecialLinearGroup (Fin 2) ℂ}
    {γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hinv : ∀ γ ∈ S.Γ, γ '' closedHoroball g = closedHoroball g ∨
      Disjoint (γ '' closedHoroball g) (closedHoroball g))
    (h₁ : ∀ p, γ₁ (g • p) = g • UpperHalfSpace.shift w₁ p)
    (h₂ : ∀ p, γ₂ (g • p) = g • UpperHalfSpace.shift w₂ p) (hli : LinearIndependent ℝ ![w₁, w₂])
    (hstab : ∀ γ, γ ∈ S.Γ ∧ γ '' closedHoroball g = closedHoroball g ↔
      γ ∈ Subgroup.closure {γ₁, γ₂}) :
    ∃ e : UnitAddCircle × UnitAddCircle × Ici (1 : ℝ) → X, IsTorusCuspChart S w₁ w₂ e ∧
      range e = S.proj '' closedHoroball g ∧ ∀ (x y : ℝ) (t : Ici (1 : ℝ)), e (x, y, t) =
        S.proj (g • UpperHalfSpace.mk (x * w₁ + y * w₂) t (lt_of_lt_of_le one_pos t.2)) := by
  obtain ⟨e, he, hrange, hg⟩ := exists_isClosedEmbedding_torusCusp
    ((hstab γ₁).2 (Subgroup.subset_closure (mem_insert _ _))).1
    ((hstab γ₂).2 (Subgroup.subset_closure (mem_insert_of_mem _ rfl))).1 h₁ h₂ hli
    (fun p q hp hq hpq => by
      obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hpq
      have hfix := (hinv γ hγ).resolve_right fun h =>
        Set.disjoint_left.1 h (mem_image_of_mem γ ⟨p, hp, rfl⟩) (hγp ▸ ⟨q, hq, rfl⟩)
      obtain ⟨m, n, hmn⟩ := (mem_closure_pair_iff_of_translation h₁ h₂).1 ((hstab γ).1 ⟨hγ, hfix⟩)
      have h : q = UpperHalfSpace.mk (p.z + (m * w₁ + n * w₂)) p.t p.t_pos :=
        MulAction.injective g (hγp.symm.trans (hmn p))
      exact ⟨m, n, h ▸ rfl, h ▸ rfl⟩)
  exact ⟨e, ⟨he.injective, g, hg⟩, hrange, hg⟩

end Published3
