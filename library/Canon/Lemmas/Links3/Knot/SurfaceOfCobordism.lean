/-
Surfaces in four-space from link cobordisms.
-/
import Canon.Knot.SurfaceInFourSpace
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.Knot.Cobordism.EdgeFrame

/-!
# Surfaces in four-space from link cobordisms

The surface of a link cobordism is a surface in four-space, and so is its image under a smooth
homeomorphism of `ℝ³ × ℝ` with smooth inverse that keeps all heights and fixes the levels `0` and
`1`.

## Main results

* `Published3.SurfaceOfCobordism.exists_surface_image`: the image of the surface of a link
  cobordism.
* `Published3.SurfaceOfCobordism.exists_surface`: the surface of a link cobordism.
* `Published3.SurfaceOfCobordism.exists_surface_moved`: the same, moved sideways between the ends.
* `Published3.SurfaceOfCobordism.exists_surface_birth`: a disc that ends in the round unknot.
-/

open scoped Manifold ContDiff

namespace Published3

namespace SurfaceOfCobordism

open Knot

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {T : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}

/-- A positive parametrization whose second parameter is the height, below the height `1`, is a
half-plane parametrization of the part in the slab. -/
theorem isHalfPlaneChart_of_height (h : IsPositiveChart T c V φ) (hφ : ∀ q ∈ V, (φ q).2 = q.2)
    (hV : ∀ q ∈ V, q.2 < 1) : IsHalfPlaneChart (T ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) c V φ := by
  refine ⟨h.isOpen, h.contDiffOn, h.injOn.mono Set.inter_subset_left, fun V' hV' hV'o => ?_,
    fun q hq h0 => ⟨h.wedge_pos hq, ?_⟩⟩
  · obtain ⟨W, hW, hWe⟩ := h.exists_isOpen_image hV' hV'o
    refine ⟨W, hW, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨q, ⟨hq, h0⟩, rfl⟩
      have hm := hWe.subset ⟨q, hq, rfl⟩
      have he := hφ q (hV' hq)
      exact ⟨⟨hm.1, he.symm ▸ h0, he.symm ▸ (hV q (hV' hq)).le⟩, hm.2⟩
    · rintro p ⟨⟨hp, h0, -⟩, hpW⟩
      obtain ⟨q, hq, rfl⟩ := hWe.symm.subset ⟨hp, hpW⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      show 0 ≤ q.2
      rwa [← hφ q (hV' hq)]
  · rw [hφ q hq]
    exact ⟨fun h => h.resolve_right (hV q hq).ne, Or.inl⟩

/-- The half turn of the strip `0 ≤ q.2 ≤ 1`. -/
def turn : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (-q.1, 1 - q.2)
  invFun q := (-q.1, 1 - q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A positive parametrization whose second parameter is the height, above the height `0`, becomes
a half-plane parametrization of the part in the slab after a half turn of the parameters. -/
theorem isHalfPlaneChart_of_height_turn (h : IsPositiveChart T c V φ)
    (hφ : ∀ q ∈ V, (φ q).2 = q.2) (hV : ∀ q ∈ V, 0 < q.2) :
    IsHalfPlaneChart (T ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) c (turn ⁻¹' V) (φ ∘ turn) := by
  have hs : ContDiff ℝ ∞ turn := by
    show ContDiff ℝ ∞ fun q : ℝ × ℝ => (-q.1, 1 - q.2)
    fun_prop
  refine ⟨h.isOpen.preimage turn.continuous, h.contDiffOn.comp hs.contDiffOn fun q hq => hq,
    (h.injOn.comp turn.injective.injOn fun q hq => hq).mono Set.inter_subset_left,
    fun V' hV' hV'o => ?_, fun q hq h0 => ⟨?_, ?_⟩⟩
  · obtain ⟨W, hW, hWe⟩ := h.exists_isOpen_image (V' := turn '' V')
      (by rintro _ ⟨q, hq, rfl⟩; exact hV' hq) (turn.isOpenMap _ hV'o)
    refine ⟨W, hW, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨q, ⟨hq, h0⟩, rfl⟩
      have hm := hWe.subset ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have he : ((φ ∘ turn) q).2 = 1 - q.2 := hφ _ (hV' hq)
      have hp : 0 < 1 - q.2 := hV _ (hV' hq)
      have h0' : 0 ≤ q.2 := h0
      exact ⟨⟨hm.1, he.symm ▸ hp.le, by rw [he]; linarith⟩, hm.2⟩
    · rintro p ⟨⟨hp, -, h1⟩, hpW⟩
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hWe.symm.subset ⟨hp, hpW⟩
      have he : (φ (turn q)).2 = 1 - q.2 := hφ _ (hV' hq)
      rw [he] at h1
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      show 0 ≤ q.2
      linarith
  · have hσ : HasFDerivAt turn (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) q := by
      refine ((hasFDerivAt_fst.neg).prodMk (hasFDerivAt_snd.const_sub 1)).congr_fderiv ?_
      ext <;> simp
    have hw := h.wedge_pos (show turn q ∈ V from hq)
    rw [((h.differentiableAt (show turn q ∈ V from hq)).hasFDerivAt.comp q hσ).fderiv]
    simp only [wedge] at hw ⊢
    simpa using hw
  · have he : ((φ ∘ turn) q).2 = 1 - q.2 := hφ _ hq
    have hp : 0 < 1 - q.2 := hV _ hq
    rw [he]
    constructor
    · rintro (e | e) <;> linarith
    · intro e
      exact Or.inr (by linarith)

/-- A positive parametrization between the heights `0` and `1` becomes a half-plane parametrization
of the part in the slab after a translation of the parameters. -/
theorem exists_isHalfPlaneChart_of_inner (h : IsPositiveChart T c V φ) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ V)
    (h0 : 0 < (φ q₀).2) (h1 : (φ q₀).2 < 1) :
    ∃ U ψ, IsHalfPlaneChart (T ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) c U ψ ∧ ∃ q ∈ U, 0 ≤ q.2 ∧ ψ q = φ q₀ := by
  set k : ℝ × ℝ := (0, q₀.2 - 1) with hk
  have hV' : IsOpen (V ∩ φ ⁻¹' (Prod.snd ⁻¹' Set.Ioo (0 : ℝ) 1)) :=
    h.contDiffOn.continuousOn.isOpen_inter_preimage h.isOpen (isOpen_Ioo.preimage continuous_snd)
  refine ⟨(fun q => q + k) ⁻¹' (V ∩ φ ⁻¹' (Prod.snd ⁻¹' Set.Ioo (0 : ℝ) 1)) ∩ {q | 0 < q.2},
    fun q => φ (q + k), ⟨?_, ?_, ?_, ?_, ?_⟩, (q₀.1, 1), ⟨?_, ?_⟩, zero_le_one, ?_⟩
  · exact (hV'.preimage (continuous_add_const k)).inter (isOpen_lt continuous_const continuous_snd)
  · exact h.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn fun q hq => hq.1.1
  · exact fun q hq r hr he => add_right_cancel (h.injOn hq.1.1.1 hr.1.1.1 he)
  · intro U' hU' hU'o
    obtain ⟨W, hW, hWe⟩ := h.exists_isOpen_image (V' := (fun q => q + k) '' U')
      (by rintro _ ⟨q, hq, rfl⟩; exact (hU' hq).1.1) (isOpenMap_add_right k _ hU'o)
    refine ⟨W ∩ Prod.snd ⁻¹' Set.Ioo (0 : ℝ) 1, hW.inter (isOpen_Ioo.preimage continuous_snd),
      Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      have hm := hWe.subset ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have h2 := (hU' hq).1.2
      exact ⟨⟨hm.1, h2.1.le, h2.2.le⟩, hm.2, h2⟩
    · rintro p ⟨⟨hp, -⟩, hpW, -⟩
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hWe.symm.subset ⟨hp, hpW⟩
      have hpos : (0 : ℝ) < q.2 := (hU' hq).2
      exact ⟨q, ⟨hq, hpos.le⟩, rfl⟩
  · intro q hq _
    refine ⟨?_, ?_⟩
    · rw [show fderiv ℝ (fun q => φ (q + k)) q = fderiv ℝ φ (q + k) from fderiv_comp_add_right k]
      exact h.wedge_pos hq.1.1
    · have h2 := hq.1.2
      have hpos : (0 : ℝ) < q.2 := hq.2
      constructor
      · rintro (e | e) <;> linarith [h2.1, h2.2]
      · intro e
        linarith
  · have hs : ((q₀.1, (1 : ℝ)) : ℝ × ℝ) + k = q₀ := by simp [hk]
    simp only [Set.mem_preimage, hs, Set.mem_inter_iff, Set.mem_Ioo]
    exact ⟨hq₀, h0, h1⟩
  · exact (one_pos : (0 : ℝ) < 1)
  · simp [hk]

/-- The image of the surface of a link cobordism under a smooth homeomorphism `Ψ` of `ℝ³ × ℝ` with
smooth inverse that keeps all heights and fixes every point of height `0` or `1` is a surface in
four-space with the same ends, with the orientation that `Ψ` carries over. -/
theorem exists_surface_image (C : LinkCobordism L₀ L₁)
    (Ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ)) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨ' : ContDiff ℝ ∞ Ψ.symm) (hΨt : ∀ p, (Ψ p).2 = p.2)
    (hend : ∀ x t, t = 0 ∨ t = 1 → Ψ (x, t) = (x, t)) :
    ∃ S : SurfaceInFourSpace L₀ L₁, S.surface = Ψ '' C.surface ∧
      ∀ p u w, wedge (S.coframe (Ψ p)) (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p w) =
        wedge (C.coframe p) u w := by
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  obtain ⟨δ, hδ, ht⟩ := C.top'
  have hd : ∀ p, DifferentiableAt ℝ Ψ p := fun p => (hΨ.differentiable (by simp)).differentiableAt
  have hd' : ∀ p, DifferentiableAt ℝ Ψ.symm p :=
    fun p => (hΨ'.differentiable (by simp)).differentiableAt
  have hsymt : ∀ p, (Ψ.symm p).2 = p.2 := fun p => by rw [← hΨt, Ψ.apply_symm_apply]
  have hsymend : ∀ x t, t = 0 ∨ t = 1 → Ψ.symm (x, t) = (x, t) := fun x t h => by
    rw [Homeomorph.symm_apply_eq, hend x t h]
  -- the pair of forms, carried over by `Ψ`
  let c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
    fun p => ((C.coframe (Ψ.symm p)).1.comp (fderiv ℝ Ψ.symm p),
      (C.coframe (Ψ.symm p)).2.comp (fderiv ℝ Ψ.symm p))
  have hinv : ∀ p u, fderiv ℝ Ψ.symm (Ψ p) (fderiv ℝ Ψ p u) = u := fun p u => by
    have h := (hd' (Ψ p)).hasFDerivAt.comp p (hd p).hasFDerivAt
    have hid : (Ψ.symm ∘ Ψ : EuclideanSpace ℝ (Fin 3) × ℝ → _) = id :=
      funext fun q => Ψ.symm_apply_apply q
    rw [hid] at h
    exact congrArg (fun f : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] _ => f u)
      (h.unique (hasFDerivAt_id p))
  have hw : ∀ p u w, wedge (c (Ψ p)) (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p w) =
      wedge (C.coframe p) u w := fun p u w => by
    simp only [wedge, c, ContinuousLinearMap.comp_apply, hinv, Ψ.symm_apply_apply]
  have hsurf : Ψ '' C.surface = Ψ '' C.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, h⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, by simpa only [Set.mem_ofPred_eq, hΨt] using h⟩
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      exact ⟨q, ⟨hq, by simpa only [Set.mem_ofPred_eq, hΨt] using h⟩, rfl⟩
  -- the pieces over the two collars
  have hcyl : ∀ {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (J : Set ℝ), IsOpen J → (∀ t ∈ J, (∀ x, (x, t) ∈ C.carrier ↔ x ∈ L.carrier) ∧
        ∀ i s, C.coframe (L i s, t) = collarCoframe (deriv (L i) s)) → ∀ i s,
      IsPositiveChart (Ψ '' C.carrier) c (Set.Ioo (s - Real.pi) (s + Real.pi) ×ˢ J)
        (Ψ ∘ fun q : ℝ × ℝ => (L i q.1, q.2)) := by
    intro n L J hJ hLJ i s
    have h1 := isPositiveChart_cylinderMap L C.coframe i hJ s le_rfl fun t ht r => by
      rw [(hLJ t ht).2]
      exact wedge_collarCoframe_pos (L.deriv_ne_zero i r)
    have h2 := h1.of_inter_eq (S' := C.carrier) (c' := C.coframe) (U₀ := Prod.snd ⁻¹' J)
      (hJ.preimage continuous_snd) (Set.ext fun p => ⟨fun h => ⟨((hLJ _ h.2).1 p.1).2 h.1, h.2⟩,
        fun h => ⟨((hLJ _ h.2).1 p.1).1 h.1, h.2⟩⟩) (fun q hq => hq.2) fun _ _ => rfl
    exact h2.comp_homeomorph Ψ hΨ fun q hq => by
      rw [hw]
      exact h2.wedge_pos hq
  -- the derivative of the inverse of `Ψ` keeps heights, and horizontal vectors at both ends
  have hder2 : ∀ p w, (fderiv ℝ Ψ.symm p w).2 = w.2 := fun p w => by
    have h := hasFDerivAt_snd.comp p (hd' p).hasFDerivAt
    rw [show (Prod.snd ∘ Ψ.symm : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) = Prod.snd from
      funext hsymt] at h
    exact congrArg (fun f : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ => f w) (h.unique hasFDerivAt_snd)
  have hder1 : ∀ y t, t = 0 ∨ t = 1 → ∀ x, fderiv ℝ Ψ.symm (y, t) (x, 0) = (x, 0) := by
    intro y t h x
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => (z, t)) _ y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y)
    have h2 := (hd' (y, t)).hasFDerivAt.comp y h1
    rw [show (Ψ.symm ∘ fun z : EuclideanSpace ℝ (Fin 3) => (z, t)) = fun z => (z, t) from
      funext fun z => hsymend z t h] at h2
    have h3 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] _ => f x) (h2.unique h1)
    simpa using h3
  refine ⟨⟨Ψ '' C.surface, c, C.isCompact'.image Ψ.continuous, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, hw⟩
  · rw [hsurf]
    exact Set.inter_subset_right
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht0, ht1⟩, rfl⟩
    rw [hsurf]
    have ht0' : 0 ≤ t := ht0
    have ht1' : t ≤ 1 := ht1
    rcases eq_or_lt_of_le ht0' with rfl | ht0'
    · obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((hb 0 hε).1 x).1 hx)
      refine ⟨_, _, isHalfPlaneChart_of_height (hcyl L₀ (Set.Iio (min ε 1)) isOpen_Iio
        (fun t ht => hb t (lt_of_lt_of_le ht (min_le_left _ _))) i s) (fun q _ => hΨt _)
        fun q hq => lt_of_lt_of_le hq.2 (min_le_right _ _), (s, 0), ⟨⟨?_, ?_⟩, ?_⟩, le_rfl, rfl⟩
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · exact lt_min hε one_pos
    rcases eq_or_lt_of_le ht1' with rfl | ht1'
    · obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((ht 1 (by linarith)).1 x).1 hx)
      refine ⟨_, _, isHalfPlaneChart_of_height_turn (hcyl L₁ (Set.Ioi (max (1 - δ) 0)) isOpen_Ioi
        (fun t ht' => ht t (lt_of_le_of_lt (le_max_left _ _) ht')) i s) (fun q _ => hΨt _)
        fun q hq => lt_of_le_of_lt (le_max_right _ _) hq.2, (-s, 0), ⟨⟨?_, ?_⟩, ?_⟩, le_rfl, ?_⟩
      · show s - Real.pi < - -s
        linarith [Real.pi_pos]
      · show - -s < s + Real.pi
        linarith [Real.pi_pos]
      · show max (1 - δ) 0 < 1 - 0
        exact max_lt (by linarith) (by norm_num)
      · simp [turn]
    · obtain ⟨V, φ, h, q₀, hq₀, hφ⟩ := C.exists_chart' (x, t) hx
      have h' := h.comp_homeomorph Ψ hΨ (c' := c) fun q hq => by
        rw [hw]
        exact h.wedge_pos hq
      have he : ((Ψ ∘ φ) q₀).2 = t := by
        rw [Function.comp_apply, hΨt, hφ]
      obtain ⟨U, ψ, hψ, q, hq, hq0, e⟩ := exists_isHalfPlaneChart_of_inner h' hq₀
        (by rw [he]; exact ht0') (by rw [he]; exact ht1')
      exact ⟨U, ψ, hψ, q, hq, hq0, by rw [e, Function.comp_apply, hφ]⟩
  · intro x
    conv_lhs => rw [← hend x 0 (Or.inl rfl), Ψ.injective.mem_set_image]
    exact ⟨fun h => ((hb 0 hε).1 x).1 h.1, fun h => ⟨((hb 0 hε).1 x).2 h, le_rfl, zero_le_one⟩⟩
  · intro x
    conv_lhs => rw [← hend x 1 (Or.inr rfl), Ψ.injective.mem_set_image]
    exact ⟨fun h => ((ht 1 (by linarith)).1 x).1 h.1,
      fun h => ⟨((ht 1 (by linarith)).1 x).2 h, zero_le_one, le_rfl⟩⟩
  · intro U φ h q hq h0 i s hφ
    have hmem : ∀ r ∈ U, 0 < r.2 → φ r ∈ Ψ '' C.surface := fun r hr hr0 => by
      obtain ⟨W, -, hW⟩ := h.2.2.2.1 U subset_rfl h.1
      exact (hW.subset ⟨r, ⟨hr, hr0.le⟩, rfl⟩).1
    have := EdgeFrame.mul_inner_pos h.1 hq h0
      ((h.2.1.contDiffAt (h.1.mem_nhds hq)).differentiableAt (by simp))
      (fun r hr hr0 => (h.2.2.2.2 r hr hr0.ge).2.2 hr0) (σ := 1) (v := deriv (L₀ i) s)
      (fun r hr hr0 => by
        have h1 := hmem r hr hr0
        rw [hsurf] at h1
        rw [hφ]
        linarith [h1.2.1]) (Or.inl rfl) (h.2.2.2.2 q hq h0.ge).1 (fun w => ?_) fun x => ?_
    · simpa using this
    · simp only [c, hφ, hsymend _ 0 (Or.inl rfl), (hb 0 hε).2, ContinuousLinearMap.comp_apply]
      simp [collarCoframe, hder2]
    · simp only [c, hφ, hsymend _ 0 (Or.inl rfl), (hb 0 hε).2, ContinuousLinearMap.comp_apply,
        hder1 _ 0 (Or.inl rfl)]
      simp [collarCoframe]
  · intro U φ h q hq h0 i s hφ
    have hmem : ∀ r ∈ U, 0 < r.2 → φ r ∈ Ψ '' C.surface := fun r hr hr0 => by
      obtain ⟨W, -, hW⟩ := h.2.2.2.1 U subset_rfl h.1
      exact (hW.subset ⟨r, ⟨hr, hr0.le⟩, rfl⟩).1
    have := EdgeFrame.mul_inner_pos h.1 hq h0
      ((h.2.1.contDiffAt (h.1.mem_nhds hq)).differentiableAt (by simp))
      (fun r hr hr0 => (h.2.2.2.2 r hr hr0.ge).2.2 hr0) (σ := -1) (v := deriv (L₁ i) s)
      (fun r hr hr0 => by
        have h1 := hmem r hr hr0
        rw [hsurf] at h1
        rw [hφ]
        linarith [h1.2.2]) (Or.inr rfl) (h.2.2.2.2 q hq h0.ge).1 (fun w => ?_) fun x => ?_
    · linarith
    · simp only [c, hφ, hsymend _ 1 (Or.inr rfl), (ht 1 (by linarith)).2,
        ContinuousLinearMap.comp_apply]
      simp [collarCoframe, hder2]
    · simp only [c, hφ, hsymend _ 1 (Or.inr rfl), (ht 1 (by linarith)).2,
        ContinuousLinearMap.comp_apply, hder1 _ 1 (Or.inr rfl)]
      simp [collarCoframe]

/-- The surface of a link cobordism is a surface in four-space, with the same orientation. -/
theorem exists_surface (C : LinkCobordism L₀ L₁) :
    ∃ S : SurfaceInFourSpace L₀ L₁, S.surface = C.surface ∧
      ∀ p u w, wedge (S.coframe p) u w = wedge (C.coframe p) u w := by
  obtain ⟨S, hS, hw⟩ := exists_surface_image C (Homeomorph.refl _) contDiff_id contDiff_id
    (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨S, hS.trans (Set.image_id _), fun p u w => ?_⟩
  have h := hw p u w
  rwa [show (⇑(Homeomorph.refl (EuclideanSpace ℝ (Fin 3) × ℝ))) = id from rfl, fderiv_id] at h

/-- Half-plane parametrizations are carried over by a smooth homeomorphism that keeps all heights
and carries the one pair of forms to the other. -/
theorem isHalfPlaneChart_image (h : IsHalfPlaneChart T c V φ)
    (Ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ)) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨt : ∀ p, (Ψ p).2 = p.2)
    {c' : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    (hw : ∀ p u w, wedge (c' (Ψ p)) (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p w) = wedge (c p) u w) :
    IsHalfPlaneChart (Ψ '' T) c' V (Ψ ∘ φ) := by
  refine ⟨h.1, hΨ.comp_contDiffOn h.2.1, Ψ.injective.comp_injOn h.2.2.1, fun U' hU' hU'o => ?_,
    fun q hq h0 => ⟨?_, ?_⟩⟩
  · obtain ⟨W, hW, hWe⟩ := h.2.2.2.1 U' hU' hU'o
    exact ⟨Ψ '' W, Ψ.isOpenMap W hW, by rw [Set.image_comp, hWe, Set.image_inter Ψ.injective]⟩
  · rw [fderiv_comp q (hΨ.differentiable (by simp)).differentiableAt
      ((h.2.1.contDiffAt (h.1.mem_nhds hq)).differentiableAt (by simp))]
    exact (hw _ _ _).symm ▸ (h.2.2.2.2 q hq h0).1
  · rw [Function.comp_apply, hΨt]
    exact (h.2.2.2.2 q hq h0).2

/-- The surface of a link cobordism, moved at the height `t` by the vector `β t • e`, is a surface
in four-space, for every smooth function `β` with `β 0 = β 1 = 0`. -/
theorem exists_surface_moved (C : LinkCobordism L₀ L₁) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (h0 : β 0 = 0) (h1 : β 1 = 0) (e : EuclideanSpace ℝ (Fin 3)) :
    ∃ S : SurfaceInFourSpace L₀ L₁, ∀ x t, (x + β t • e, t) ∈ S.surface ↔ (x, t) ∈ C.surface := by
  have hβc : Continuous β := hβ.continuous
  let Ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    { toFun := fun p => (p.1 + β p.2 • e, p.2)
      invFun := fun p => (p.1 - β p.2 • e, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨S, hS, -⟩ := exists_surface_image C Ψ
    ((contDiff_fst.add ((hβ.comp contDiff_snd).smul contDiff_const)).prodMk contDiff_snd)
    ((contDiff_fst.sub ((hβ.comp contDiff_snd).smul contDiff_const)).prodMk contDiff_snd)
    (fun _ => rfl) (by rintro x t (rfl | rfl) <;> simp [Ψ, h0, h1])
  refine ⟨S, fun x t => ?_⟩
  rw [hS]
  exact Ψ.injective.mem_set_image (a := (x, t))

/-- The birth of the round unknot: a disc over the unit disc of the plane that has no point below
the height `1 / 2` and ends in the round unknot. -/
theorem exists_surface_birth :
    ∃ S : SurfaceInFourSpace (unlink 0) unknot, (∀ x t, (x, t) ∈ S.surface →
      x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ x 2 = 0 ∧ 1 / 2 ≤ t) ∧ (0, (1 / 2 : ℝ)) ∈ S.surface := by
  obtain ⟨S, hS, -⟩ := exists_surface capCobordism
  refine ⟨S, fun x t hx => ?_, ?_⟩
  · rw [hS] at hx
    obtain ⟨⟨h2, h01⟩, -, ht1⟩ := hx
    have h01' : x 0 ^ 2 + x 1 ^ 2 = capProfile t := h01
    refine ⟨?_, h2, ?_⟩
    · rw [h01']
      rcases le_or_gt (3 / 5) t with h | h
      · exact (capProfile_of_ge h).le
      · have h0 := Real.smoothTransition.nonneg (20 * t - 11)
        have h1 := Real.smoothTransition.le_one (20 * t - 11)
        unfold capProfile
        nlinarith
    · by_contra h
      have := capProfile_neg (not_le.1 h)
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · rw [hS]
    refine ⟨⟨by simp, ?_⟩, by norm_num, by norm_num⟩
    show (0 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (0 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = capProfile (1 / 2)
    rw [capProfile_of_le (by norm_num)]
    simp

/-- The shear of `ℝ³ × ℝ` that moves the point `(x, t)` by `u * t * (1 - t) * χ x` along the vector
`e`, for a smooth function `χ` that is constant in the direction of `e`. -/
noncomputable def shear (e : EuclideanSpace ℝ (Fin 3)) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (he : ∀ x (a : ℝ), χ (x + a • e) = χ x) (u : ℝ) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun p := (p.1 + (u * (p.2 * (1 - p.2)) * χ p.1) • e, p.2)
  invFun p := (p.1 + (-(u * (p.2 * (1 - p.2)) * χ p.1)) • e, p.2)
  left_inv p := Prod.ext (by simp only [he, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero])
    rfl
  right_inv p := Prod.ext (by simp only [he, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero])
    rfl
  contMDiff_toFun := by
    refine ContDiff.contMDiff ?_
    show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (p.1 + (u * (p.2 * (1 - p.2)) * χ p.1) • e, p.2)
    fun_prop
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (p.1 + (-(u * (p.2 * (1 - p.2)) * χ p.1)) • e, p.2)
    fun_prop

theorem shear_apply (e : EuclideanSpace ℝ (Fin 3)) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (he : ∀ x (a : ℝ), χ (x + a • e) = χ x) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    shear e χ hχ he u p = (p.1 + (u * (p.2 * (1 - p.2)) * χ p.1) • e, p.2) := rfl

/-- The shears carry the surface of a link cobordism onto surfaces in four-space with the same ends,
and half-plane parametrizations to half-plane parametrizations. -/
theorem exists_surface_shear (C : LinkCobordism L₀ L₁) (e : EuclideanSpace ℝ (Fin 3))
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ) (he : ∀ x (a : ℝ), χ (x + a • e) = χ x) :
    ∃ S S' : SurfaceInFourSpace L₀ L₁, S.surface = C.surface ∧
      shear e χ hχ he 1 '' S.surface = S'.surface ∧
      ∀ U φ, IsHalfPlaneChart S.surface S.coframe U φ →
        IsHalfPlaneChart S'.surface S'.coframe U (shear e χ hχ he 1 ∘ φ) := by
  have hc := (shear e χ hχ he 1).contMDiff.contDiff
  have hc' := (shear e χ hχ he 1).symm.contMDiff.contDiff
  obtain ⟨S, hS, hw⟩ := exists_surface C
  obtain ⟨S', hS', hw'⟩ := exists_surface_image C (shear e χ hχ he 1).toHomeomorph hc hc'
    (fun _ => rfl) (by
      rintro x t (rfl | rfl) <;> exact (shear_apply e χ hχ he 1 _).trans (by simp))
  refine ⟨S, S', hS, by rw [hS, hS']; rfl, fun U φ h => ?_⟩
  have := isHalfPlaneChart_image h (shear e χ hχ he 1).toHomeomorph hc (fun _ => rfl)
    (c' := S'.coframe) fun p u w => by rw [hw', hw]
  rwa [hS, ← hS'] at this

end SurfaceOfCobordism

end Published3
