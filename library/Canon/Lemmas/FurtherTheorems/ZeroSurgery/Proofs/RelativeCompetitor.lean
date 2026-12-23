import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.BentFunction

/-!
# Relative competitors in a taut piece

A surface in a taut piece that meets the edge off the sutures is completed, along a collar of the
edge, by the part of `R₋` on its positive side and the part of `R₊` on its negative side. The result
is a competitor when none of its components is a sphere, so tautness bounds the Euler characteristic
of the surface.

## Main results

* `FurtherTheorems.ZeroSurgery.IsEdgeCollar.sphereFree_bent`
* `FurtherTheorems.ZeroSurgery.eulerCharacteristic_level_add_le`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- At a zero the second function of a transversal pair may be multiplied by a function that is
not zero there. -/
theorem surjective_pair_mul {h u v : N → ℝ} {x : N}
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x) (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x)
    (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) v x) (hux : u x ≠ 0) (hvx : v x = 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, v y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, u y * v y)) x) := by
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x
  let U : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  have hm := hu.hasMFDerivAt.mul hv.hasMFDerivAt
  intro w
  obtain ⟨z, hz⟩ := hs ((show ℝ × ℝ from w).1, (show ℝ × ℝ from w).2 / u x)
  have e := (mfderiv_pair_apply hh hv z).symm.trans hz
  refine ⟨z, (mfderiv_pair_apply hh hm.mdifferentiableAt z).trans (Prod.ext
    (congrArg Prod.fst e :) ?_)⟩
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L z) hm.mfderiv).trans ?_
  show u x * B z + v x * U z = (show ℝ × ℝ from w).2
  rw [hvx, zero_mul, add_zero, show B z = _ from congrArg Prod.snd e, mul_div_cancel₀ _ hux]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {C : Piece N} {f : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Of two disjoint compact sets with a union that has an Euler characteristic each has one. -/
private theorem exists_hasEulerChar_left {A B : Set N} (hA : IsCompact A) (hB : IsCompact B)
    (hd : Disjoint A B) {e : ℤ} (h : HasEulerChar ↥(A ∪ B) e) : ∃ a, HasEulerChar A a := by
  have hc : (Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B : Set ↥(A ∪ B)) = univ :=
    eq_univ_of_forall fun x => x.2
  have hd' : Disjoint (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) (Subtype.val ⁻¹' B) := hd.preimage _
  have ho : ∀ {X Y : Set ↥(A ∪ B)}, IsClosed Y → X ∪ Y = univ → Disjoint X Y → IsOpen X :=
    fun {X Y} hY hc hd => by
      rw [← (IsCompl.of_eq hd.symm.eq_bot ((union_comm _ _).trans hc)).compl_eq]
      exact hY.isOpen_compl
  have : IsEmpty ↥((Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ∩ Subtype.val ⁻¹' B) :=
    ⟨fun x => hd'.le_bot x.2⟩
  obtain ⟨a, ha⟩ := h.exists_of_cover (ho (hB.isClosed.preimage continuous_subtype_val) hc hd')
    (ho (hA.isClosed.preimage continuous_subtype_val) ((union_comm _ _).trans hc) hd'.symm) hc
    hasEulerChar_of_isEmpty
  exact ⟨a, ha.of_homeomorph (subsetHomeomorph subset_union_left).symm⟩

/-- The parts into which a transversal function negative on the sutures splits the parts of the
edge have Euler characteristics. -/
theorem exists_hasEulerChar_edgeParts (hN : IsOrientableManifold 3 N)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : ∀ x ∈ C.sutures, f x < 0)
    (htr : ∀ x ∈ C.edge, f x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (C.height y, f y)) x)) :
    ∃ a b c, HasEulerChar ↥(C.rMinus ∩ {x | 0 ≤ f x}) b ∧
      HasEulerChar ↥(C.rPlus ∩ {x | 0 ≤ f x}) c ∧ HasEulerChar C.rPlus (a + c) ∧
      HasEulerChar ↥((C.rPlus ∩ {x | f x ≤ 0}) ∪ (C.rMinus ∩ {x | 0 ≤ f x})) (a + b) := by
  have hne : ∀ {x}, x ∈ C.edge → 0 ≤ f x → C.sign x ≠ 0 := fun hx h0 h =>
    (hs _ ⟨hx, h⟩).not_ge h0
  have hle : IsClosed {x | f x ≤ 0} := isClosed_le hf.continuous continuous_const
  have hge : IsClosed {x | 0 ≤ f x} := isClosed_le continuous_const hf.continuous
  have hdiff : ∀ {g : N → ℝ} {x : N}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg => hg.mdifferentiableAt (by simp)
  set A := C.rPlus ∩ {x | f x ≤ 0}
  set B := C.rMinus ∩ {x | 0 ≤ f x}
  set D := C.rPlus ∩ {x | 0 ≤ f x}
  have hA : IsCompact A := C.isCompact_rPlus.inter_right hle
  have hB : IsCompact B := C.isCompact_rMinus.inter_right hge
  have hD : IsCompact D := C.isCompact_rPlus.inter_right hge
  have hAB : Disjoint A B := disjoint_left.2 fun x h h' =>
    hne h.1.1 h'.2 (le_antisymm h'.1.2 h.1.2)
  have hDB : Disjoint D B := disjoint_left.2 fun x h h' =>
    hne h.1.1 h'.2 (le_antisymm h'.1.2 h.1.2)
  obtain ⟨P, k, hk, hPh, hPs, -⟩ := exists_piece_of_transverse C.isCompactSide C.isConnected
    (s := fun x => -f x * C.sign x) (hf.neg.mul C.contMDiff_sign) fun x hx h0 => by
      rcases eq_or_ne (f x) 0 with h | h
      · rw [show (fun y => (C.height y, -f y * C.sign y)) = fun y => (C.height y, -C.sign y * f y)
          from funext fun y => by rw [neg_mul, neg_mul, mul_comm]]
        exact surjective_pair_mul (hdiff C.isCompactSide.contMDiff) (hdiff C.contMDiff_sign.neg)
          (hdiff hf) (neg_ne_zero.2 (hne hx h.ge)) h (htr x hx h)
      · have hx0 : C.sign x = 0 := (mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 h)
        exact surjective_pair_mul (hdiff C.isCompactSide.contMDiff) (hdiff hf.neg)
          (hdiff C.contMDiff_sign) (neg_ne_zero.2 h) hx0
          (C.transverse x hx (by rw [hx0, abs_zero]; exact zero_le_one))
  obtain ⟨Q, l, hl, hQh, hQs, -⟩ := exists_piece_of_transverse C.isCompactSide C.isConnected hf htr
  have hP : P.rPlus = A ∪ B := by
    ext x
    show P.height x = 0 ∧ 0 ≤ P.sign x ↔ _
    rw [hPh, hPs, mul_nonneg_iff_of_pos_left hk]
    constructor
    · rintro ⟨hx, h⟩
      rcases lt_trichotomy (C.sign x) 0 with h' | h' | h'
      · exact Or.inr ⟨⟨hx, h'.le⟩, by
          show 0 ≤ f x
          nlinarith⟩
      · exact Or.inl ⟨⟨hx, h'.ge⟩, (hs x ⟨hx, h'⟩).le⟩
      · exact Or.inl ⟨⟨hx, h'.le⟩, by
          show f x ≤ 0
          nlinarith⟩
    · rintro (h | h)
      · exact ⟨h.1.1, mul_nonneg (neg_nonneg.2 h.2) h.1.2⟩
      · exact ⟨h.1.1, mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 h.2) h.1.2⟩
  have hQ : Q.rPlus = D ∪ B := by
    ext x
    show Q.height x = 0 ∧ 0 ≤ Q.sign x ↔ _
    rw [hQh, hQs, mul_nonneg_iff_of_pos_left hl]
    exact ⟨fun h => (le_total 0 (C.sign x)).imp (fun h' => ⟨⟨h.1, h'⟩, h.2⟩)
      fun h' => ⟨⟨h.1, h'⟩, h.2⟩, fun h => h.elim (fun h => ⟨h.1.1, h.2⟩) fun h => ⟨h.1.1, h.2⟩⟩
  obtain ⟨p, hp⟩ := P.exists_hasEulerChar_rPlus hN
  obtain ⟨q, hq⟩ := Q.exists_hasEulerChar_rPlus hN
  rw [hP] at hp
  rw [hQ] at hq
  obtain ⟨a, ha⟩ := exists_hasEulerChar_left hA hB hAB hp
  obtain ⟨b, hb⟩ := exists_hasEulerChar_left hB hA hAB.symm (union_comm A B ▸ hp)
  obtain ⟨c, hc⟩ := exists_hasEulerChar_left hD hB hDB hq
  refine ⟨a, b, c, hb, hc, ?_, IsLevelSplit.hasEulerChar_of_disjoint hA hB hAB ha hb⟩
  refine IsLevelSplit.hasEulerChar (O := {x | 0 < C.sign x}) (G := C.height) (s := f)
    ⟨isOpen_lt continuous_const C.continuous_sign, C.isCompactSide.contMDiff, hf, C.isCompact_rPlus,
      hA.isClosed, hD.isClosed, ?_, fun x hx => lt_of_le_of_ne hx.1.1.2 (hne hx.1.1.1 hx.2.2).symm,
      fun x hx => ⟨fun h => h.1, fun h => ⟨h, le_of_lt hx⟩⟩, fun x _ hx => ⟨fun h => h.2,
        fun h => ⟨hx, h⟩⟩, fun x _ hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩, fun x hx => ?_⟩ ha hc
  · rw [← inter_union_distrib_left]
    exact inter_eq_left.2 fun x _ => show f x ≤ 0 ∨ 0 ≤ f x from le_total _ _
  · exact surjective_mfderiv_swap_pair (hdiff hf) (hdiff C.isCompactSide.contMDiff)
      (htr x hx.1.1.1 (le_antisymm hx.1.2 hx.2.2))

namespace IsEdgeCollar

variable {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)} {T : ℝ} {x : N}
  (hc : IsEdgeCollar C f Φ X T)
include hc

omit [T2Space N] [SigmaCompactSpace N] in
/-- Over a suture the zero of the bent function is the suture itself. -/
theorem height_eq_zero_of_foot (hs : ∀ x ∈ C.sutures, f x < 0)
    (hx : x ∈ C.side ∩ bent C f Φ T ⁻¹' {0}) (hxT : C.height x ≤ T / 2)
    (h : Φ (-C.height x) x ∈ C.sutures) : C.height x = 0 :=
  (hc.bent_flow_eq_zero hs h.1 ⟨hx.1, hxT⟩ (by rw [hc.flow_foot]; exact hx.2)).2 0
    ⟨le_rfl, (half_pos hc.pos).le⟩ (by rw [hc.isFlowOf.map_zero, hc.bent_edge h.1, h.2])

omit [SigmaCompactSpace N] in
/-- A sphere of zeros of the bent function through the lift of a component of the zeros of `f` in
the edge gives a disc with its rim in that component. -/
theorem exists_isDiscMap_rim (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : ∀ x ∈ C.sutures, f x < 0)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) {K : Set N}
    (hK : K ⊆ C.side ∩ bent C f Φ T ⁻¹' {0})
    (e : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hx : x ∈ C.edge ∩ {x | f x = 0})
    (hup : ∀ q ∈ connectedComponentIn (C.edge ∩ {x | f x = 0}) x, Φ (T / 2) q ∈ K) :
    ∃ F, IsDiscMap F ∧ MapsTo F (closedBall 0 1) C.side ∧
      MapsTo F (sphere 0 1) (connectedComponentIn (C.edge ∩ {x | f x = 0}) x) := by
  have hT := hc.pos
  have hT2 : 0 < T / 2 := half_pos hT
  set Y := C.edge ∩ {x | f x = 0}
  set Γ := connectedComponentIn Y x
  have hΓY : Γ ⊆ Y := connectedComponentIn_subset Y x
  have hflow : Continuous fun q : ℝ × N => Φ q.1 q.2 := hc.isFlowOf.continuous
  have hback : ∀ t y, Φ (-t) (Φ t y) = y := fun t y => by
    rw [← hc.isFlowOf.map_add, neg_add_cancel, hc.isFlowOf.map_zero]
  obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq
    (C.isCompact_edge.inter_right (isClosed_eq hf.continuous continuous_const))
    (hasArcs_level_pair (C.isCompactSide.contMDiff.prodMk_space hf) isOpen_univ
      (by ext x; simp [Piece.edge]) fun x hx => hc.surjective_edge hf hreg hx.1 hx.2) hx
  have hγΓ : ∀ u, γ u ∈ Γ := fun u => hγr.subset (mem_range_self u)
  let γ₀ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun u =>
    e ⟨Φ (T / 2) (γ u), hup _ (hγΓ u)⟩
  have hγ₀ : Continuous γ₀ := e.continuous.comp
    ((hflow.comp (continuous_const.prodMk γ.continuous)).subtype_mk _)
  obtain ⟨G, -, ⟨hGc, hGi, hGS⟩, -, -⟩ := exists_two_sphere_discs hγ₀ fun a b h => hγi (by
    rw [← hback (T / 2) (γ a), ← hback (T / 2) (γ b)]
    exact congrArg (Φ (-(T / 2))) (congrArg Subtype.val (e.injective h)))
  let D : ℂ → N := fun w => e.symm (G w)
  have hD : IsDiscMap D :=
    ⟨continuous_subtype_val.comp_continuousOn (e.symm.continuous.comp_continuousOn hGc),
      fun a ha b hb h => hGi ha hb (e.symm.injective (Subtype.ext h))⟩
  have hDr : ∀ ζ ∈ sphere (0 : ℂ) 1, ∃ q ∈ Γ, D ζ = Φ (T / 2) q := fun ζ hζ => by
    obtain ⟨u, hu⟩ := hGS.subset (mem_image_of_mem G hζ)
    refine ⟨γ u, hγΓ u, ?_⟩
    show ((e.symm (G ζ) : K) : N) = _
    rw [← hu, e.symm_apply_apply]
  let A : ℂ → ℝ → N := fun ζ t => Φ (-(T / 2 * t)) (D ζ)
  have hA : ∀ ζ ∈ sphere (0 : ℂ) 1, ∃ q ∈ Γ, D ζ = Φ (T / 2) q ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      A ζ t = Φ (T / 2 * (1 - t)) q ∧ C.height (A ζ t) = T / 2 * (1 - t) ∧
        T / 2 * (1 - t) ∈ Icc 0 (T / 2) := fun ζ hζ => by
    obtain ⟨q, hq, hqD⟩ := hDr ζ hζ
    refine ⟨q, hq, hqD, fun t ht => ?_⟩
    have h1 : A ζ t = Φ (T / 2 * (1 - t)) q := by
      show Φ _ (D ζ) = _
      rw [hqD, ← hc.isFlowOf.map_add]
      congr 1
      ring
    have h2 : T / 2 * (1 - t) ∈ Icc 0 (T / 2) :=
      ⟨mul_nonneg hT2.le (by linarith [ht.2]), mul_le_of_le_one_right hT2.le (by linarith [ht.1])⟩
    refine ⟨h1, ?_, h2⟩
    rw [h1, hc.height_flow q (hΓY hq).1 _ (by rw [abs_of_nonneg h2.1]; linarith [h2.2])]
  obtain ⟨F, hF, hFr, hFi⟩ := hD.exists_extend_annulus (A := A)
    (hflow.comp_continuousOn (ContinuousOn.prodMk (by fun_prop)
      ((hD.continuousOn.mono sphere_subset_closedBall).comp continuousOn_fst fun p hp => hp.1)))
    (by
      rintro ⟨ζ, t⟩ ⟨hζ, ht⟩ ⟨ζ', t'⟩ ⟨hζ', ht'⟩ h
      have h' : A ζ t = A ζ' t' := h
      obtain ⟨q, -, -, h1⟩ := hA ζ hζ
      obtain ⟨q', -, -, h1'⟩ := hA ζ' hζ'
      have h2 := (h1 t ht).2.1
      rw [h', (h1' t' ht').2.1] at h2
      obtain rfl : t = t' := by
        have := mul_left_cancel₀ hT2.ne' h2
        linarith
      refine Prod.ext (hD.injOn (sphere_subset_closedBall hζ) (sphere_subset_closedBall hζ') ?_) rfl
      have h3 := congrArg (Φ (-(-(T / 2 * t)))) h'
      rwa [hback, hback] at h3)
    (fun ζ _ => by
      show Φ _ _ = _
      rw [mul_zero, neg_zero, hc.isFlowOf.map_zero])
    (by
      rintro ζ hζ t ht ⟨v, -, hv⟩
      obtain ⟨q, hq, hqD, h1⟩ := hA ζ hζ
      obtain ⟨h2, -, h3⟩ := h1 t ⟨ht.1.le, ht.2⟩
      have h4 := (hc.bent_flow_eq_zero hs (hΓY hq).1 ⟨hT2.le, le_rfl⟩
        (hqD ▸ (hK (e.symm (G ζ)).2).2)).2 _ h3 (by
          rw [← h2, ← hv]
          exact (hK (e.symm (G v)).2).2)
      have := mul_left_cancel₀ hT2.ne' ((mul_one _).trans h4)
      linarith [ht.1])
  refine ⟨F, hF, fun w hw => ?_, fun ζ hζ => ?_⟩
  · rcases hFi w hw with ⟨v, -, hv⟩ | ⟨ζ, hζ, t, ht, h, -⟩
    · rw [← hv]
      exact (hK (e.symm (G v)).2).1
    · obtain ⟨q, -, -, h1⟩ := hA ζ hζ
      show 0 ≤ C.height (F w)
      rw [h, (h1 t ht).2.1]
      exact (h1 t ht).2.2.1
  · obtain ⟨q, hq, -, h1⟩ := hA ζ hζ
    rw [hFr ζ hζ, (h1 1 ⟨zero_le_one, le_rfl⟩).1, sub_self, mul_zero, hc.isFlowOf.map_zero]
    exact hq

/-- No component of the zeros of the bent function is a sphere. -/
theorem sphereFree_bent (hN : IsOrientableManifold 3 N) (hC : C.IsTaut)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : ∀ x ∈ C.sutures, f x < 0)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hfree : SphereFree (C.side ∩ {x | f x = 0}))
    (hm : ∀ D, IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
      ¬ MapsTo D (sphere 0 1) (C.rMinus ∩ {x | f x = 0}))
    (hp : ∀ D, IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
      MapsTo D (sphere 0 1) (C.rPlus ∩ {x | f x = 0}) →
      (connectedComponentIn (C.edge ∩ {x | f x ≤ 0}) (D 1) ∩ C.sutures).Nonempty) :
    SphereFree (C.side ∩ bent C f Φ T ⁻¹' {0}) := by
  have hT := hc.pos
  have hT2 : 0 < T / 2 := half_pos hT
  have hg := hc.contMDiff_bent hf
  set Z := C.side ∩ bent C f Φ T ⁻¹' {0}
  have hZc : IsCompact Z := C.isCompact_side.inter_right (isClosed_singleton.preimage hg.continuous)
  intro x hx
  refine ⟨fun e => ?_⟩
  set K := connectedComponentIn Z x
  have hKZ : K ⊆ Z := connectedComponentIn_subset Z x
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hKp : IsPreconnected K := isPreconnected_connectedComponentIn
  have hKc : IsCompact K := isCompact_iff_compactSpace.2 e.symm.compactSpace
  -- the sphere is relatively open and misses the edge
  obtain ⟨O, hO, hKO, hK0⟩ : ∃ O, IsOpen O ∧ K = Z ∩ O ∧ ∀ y ∈ K, C.height y ≠ 0 := by
    have hL : Z = {x | x ∈ univ ∧ 0 ≤ C.height x ∧ bent C f Φ T x = 0} :=
      Set.ext fun x => ⟨fun h => ⟨mem_univ x, h⟩, fun h => h.2⟩
    have hregZ : ∀ y ∈ Z, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (bent C f Φ T) y ≠ 0 := fun y hy =>
      hc.mfderiv_bent_ne_zero hf hs hreg hy.1 hy.2
    have htrZ : ∀ y ∈ Z, C.height y = 0 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (bent C f Φ T z, C.height z)) y) := fun y hy h0 =>
      surjective_mfderiv_swap_pair (hg.mdifferentiableAt (by simp))
        (C.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hc.surjective_bent_edge hf h0 hy.2)
    obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_levelPart C.isCompactSide hg isOpen_univ hL
      hZc hregZ htrZ
    have := hM.locallyPathConnectedSpace
    obtain ⟨O, hO, hXO⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨x, hx⟩ : Z)))
    refine ⟨O, hO, ?_, fun y hy h0 => ?_⟩
    · rw [← Subtype.image_preimage_coe, hXO, ← connectedComponentIn_eq_image hx]
    obtain ⟨χ, hχ, -, h1, -⟩ := exists_hasEulerChar_component_levelPart hN C.isCompactSide hg
      isOpen_univ hL hZc hregZ htrZ ⟨x, hx⟩
    have h2 := (hχ.of_homeomorph ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm).trans
        e))).eulerCharacteristic_eq
    rw [eulerCharacteristic_sphere (EuclideanSpace ℝ (Fin 3)) (m := 1)
      finrank_euclideanSpace_fin] at h2
    norm_num at h2
    obtain ⟨y', hy', rfl⟩ := (connectedComponentIn_eq_image hx).subset hy
    have := h1 ⟨y', hy', h0⟩
    omega
  set A := Z ∩ {x | C.height x ≤ T / 2}
  have hfoot : Continuous fun x => Φ (-C.height x) x := hc.contMDiff_foot.continuous
  by_cases hmid : ∃ z ∈ K, C.height z = T / 2
  · obtain ⟨z, hzK, hzT⟩ := hmid
    have hpe : Φ (-C.height z) z ∈ C.edge := hc.foot_mem z (hKZ hzK).1 (by linarith)
    set q := Φ (-C.height z) z
    have hflow : Φ (T / 2) q = z := by rw [← hzT, hc.flow_foot]
    have habs : |T / 2| ≤ T := by rw [abs_of_pos hT2]; linarith
    have hqY : q ∈ C.edge ∩ {x | f x = 0} := ⟨hpe, by
      show f q = 0
      rw [← hc.apply_flow q hpe _ habs, hflow, ← hc.bent_of_le hzT.ge]
      exact (hKZ hzK).2⟩
    set Γ := connectedComponentIn (C.edge ∩ {x | f x = 0}) q
    have hΓY : Γ ⊆ C.edge ∩ {x | f x = 0} := connectedComponentIn_subset _ q
    have hΓp : IsPreconnected Γ := isPreconnected_connectedComponentIn
    -- the component moved up to the middle lies in the sphere
    have hup : Φ (T / 2) '' Γ ⊆ K := by
      have hcont : Continuous (Φ (T / 2)) :=
        hc.isFlowOf.continuous.comp (Continuous.prodMk_right (T / 2))
      rw [show K = connectedComponentIn Z (Φ (T / 2) q) from hflow ▸ connectedComponentIn_eq hzK]
      refine (hΓp.image _ hcont.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hqY)) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hc.height_flow y (hΓY hy).1 _ habs
      refine ⟨show 0 ≤ C.height _ by rw [h1]; exact hT2.le, ?_⟩
      show bent C f Φ T _ = 0
      rw [hc.bent_of_le h1.ge, hc.apply_flow y (hΓY hy).1 _ habs]
      exact (hΓY hy).2
    obtain ⟨F, hF, hFC, hFr⟩ := hc.exists_isDiscMap_rim hf hs hreg hKZ e hqY fun y hy =>
      hup (mem_image_of_mem _ hy)
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    rcases hΓp.subset_or_subset (isOpen_lt continuous_const C.continuous_sign)
      (isOpen_lt C.continuous_sign continuous_const)
      (disjoint_left.2 fun y (h : 0 < C.sign y) (h' : C.sign y < 0) => (h.trans h').false)
      (fun y hy => (show C.sign y ≠ 0 from fun h0 => (hs y ⟨(hΓY hy).1, h0⟩).ne
        (hΓY hy).2).lt_or_gt.symm) with h | h
    · obtain ⟨s, hsQ, hsS⟩ := hp F hF hFC fun ζ hζ =>
        ⟨⟨(hΓY (hFr hζ)).1, le_of_lt (h (hFr hζ))⟩, (hΓY (hFr hζ)).2⟩
      -- the part of the edge below the sphere is closed together with the rest, off the sutures
      have hlow : IsClosed {x | C.height x ≤ T / 2} :=
        isClosed_le C.continuous_height continuous_const
      set V := C.rPlus ∩ (fun x => Φ (-C.height x) x) '' (K ∩ {x | C.height x ≤ T / 2})
      set W := C.rMinus ∪ (fun x => Φ (-C.height x) x) '' (Z ∩ Oᶜ ∩ {x | C.height x ≤ T / 2})
      have hVs : ∀ y ∈ V, y ∉ C.sutures := by
        rintro _ ⟨-, y, hy, rfl⟩ hys
        exact hK0 y hy.1 (hc.height_eq_zero_of_foot hs (hKZ hy.1) hy.2 hys)
      have hVW : ∀ y ∈ V, y ∉ W := by
        rintro y hy (hy' | ⟨b, hb, hby⟩)
        · exact hVs y hy ⟨hy'.1, le_antisymm hy'.2 hy.1.2⟩
        · obtain ⟨-, a, ha, hay⟩ := hy
          obtain rfl := hc.injOn_foot hs ⟨hKZ ha.1, ha.2⟩ ⟨hb.1.1, hb.2⟩ (hay.trans hby.symm)
          exact hb.1.2 (hKO.subset ha.1).2
      have hF1 : F 1 ∈ V := ⟨⟨(hΓY (hFr h1s)).1, le_of_lt (h (hFr h1s))⟩, Φ (T / 2) (F 1),
        ⟨hup (mem_image_of_mem _ (hFr h1s)), (hc.height_flow _ (hΓY (hFr h1s)).1 _ habs).le⟩,
        hc.foot_flow (hΓY (hFr h1s)).1 habs⟩
      have hF1Q := mem_connectedComponentIn (F := C.edge ∩ {x | f x ≤ 0}) (x := F 1)
        ⟨(hΓY (hFr h1s)).1, (hΓY (hFr h1s)).2.le⟩
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn V W
        (C.isCompact_rPlus.isClosed.inter ((hKc.inter_right hlow).image hfoot).isClosed)
        (C.isCompact_rMinus.isClosed.union (((hZc.inter_right hO.isClosed_compl).inter_right
          hlow).image hfoot).isClosed) (fun y hy => ?_)
        (eq_empty_of_forall_notMem fun y hy => hVW y hy.2.1 hy.2.2)).elim
          (fun hQ => hVs s (hQ hsQ) hsS) fun hQ => hVW _ hF1 (hQ hF1Q)
      obtain ⟨hye, hyf⟩ := connectedComponentIn_subset _ _ hy
      rcases le_total 0 (C.sign y) with h0 | h0
      · obtain ⟨a, ha, rfl⟩ := (hc.image_foot hs).symm.subset (Or.inl ⟨⟨hye, h0⟩, hyf⟩)
        by_cases haK : a ∈ K
        · exact Or.inl ⟨⟨hye, h0⟩, mem_image_of_mem _ ⟨haK, ha.2⟩⟩
        · exact Or.inr (Or.inr (mem_image_of_mem _
            ⟨⟨ha.1, fun haO => haK (hKO.symm.subset ⟨ha.1, haO⟩)⟩, ha.2⟩))
      · exact Or.inr (Or.inl ⟨hye, h0⟩)
    · exact hm F hF hFC fun ζ hζ =>
        ⟨⟨(hΓY (hFr hζ)).1, le_of_lt (h (hFr hζ))⟩, (hΓY (hFr hζ)).2⟩
  push Not at hmid
  rcases hKp.subset_or_subset (isOpen_lt continuous_const C.continuous_height)
    (isOpen_lt C.continuous_height continuous_const)
    (disjoint_left.2 fun y (h : T / 2 < _) (h' : _ < T / 2) => (h.trans h').false)
    (fun y hy => (hmid y hy).lt_or_gt.symm) with hup | hlow
  · -- above the middle of the collar it is a component of the zeros of `f`
    have hKW : K ⊆ C.side ∩ {x | f x = 0} := fun y hy => ⟨(hKZ hy).1, by
      show f y = 0
      rw [← hc.bent_of_le (hup hy).le]
      exact (hKZ hy).2⟩
    refine (hfree x (hKW hxK)).false ((Homeomorph.setCongr (Subset.antisymm ?_
      (hKp.subset_connectedComponentIn hxK hKW))).trans e)
    have hW : C.side ∩ {x | f x = 0} ∩ (O ∩ {x | T / 2 < C.height x}) ⊆ K := fun y hy => by
      rw [hKO]
      exact ⟨⟨hy.1.1, (hc.bent_of_le (le_of_lt hy.2.2)).trans hy.1.2⟩, hy.2.1⟩
    refine fun y hy => (isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_connectedComponentIn
      (F := C.side ∩ {x | f x = 0}) (x := x)) _ _ (hO.inter (isOpen_lt continuous_const
        C.continuous_height)) hKc.isClosed.isOpen_compl ?_ ?_).elim (fun h => hW
          ⟨connectedComponentIn_subset _ _ hy, h hy⟩) fun h => ?_
    · intro y hy
      by_cases hyK : y ∈ K
      · exact Or.inl ⟨(hKO.subset hyK).2, hup hyK⟩
      · exact Or.inr hyK
    · exact eq_empty_of_forall_notMem fun y hy => hy.2.2 (hW ⟨connectedComponentIn_subset _ _ hy.1,
        hy.2.1⟩)
    · exact absurd hxK (h (mem_connectedComponentIn (hKW hxK)))
  · -- below it, the edge is a sphere without sutures
    have hKA : K ⊆ A := fun y hy =>
      ⟨hKZ hy, show C.height y ≤ T / 2 from le_of_lt (hlow hy)⟩
    obtain ⟨i⟩ := Piece.exists_homeomorph_image hKc hfoot.continuousOn
      ((hc.injOn_foot hs).mono hKA)
    have hE := Piece.eq_edge_of_homeomorph_sphere hC.spheresBoundBalls (image_subset_iff.2
      fun y hy => hc.foot_mem y (hKZ hy).1 (by linarith [show C.height y < T / 2 from hlow hy]))
      (i.symm.trans e)
    have hEp : IsPreconnected C.edge := hE ▸ hKp.image _ hfoot.continuousOn
    have hne : ∀ p ∈ C.edge, C.sign p ≠ 0 := fun p hp h0 => by
      obtain ⟨y, hy, rfl⟩ := hE.symm.subset hp
      exact hK0 y hy (hc.height_eq_zero_of_foot hs (hKZ hy) (hKA hy).2 ⟨hp, h0⟩)
    have hpe : Φ (-C.height x) x ∈ C.edge := hE.subset (mem_image_of_mem _ hxK)
    have key : ∀ {R : Set N}, R = C.edge → SphereFree R → False := fun {R} hR hS => by
      subst hR
      exact (hS _ hpe).false ((Homeomorph.setCongr ((hEp.connectedComponentIn hpe).trans
        hE.symm)).trans (i.symm.trans e))
    rcases hEp.subset_or_subset (isOpen_lt continuous_const C.continuous_sign)
      (isOpen_lt C.continuous_sign continuous_const)
      (disjoint_left.2 fun y (h : 0 < C.sign y) (h' : C.sign y < 0) => (h.trans h').false)
      (fun y hy => (hne y hy).lt_or_gt.symm) with h | h
    · exact key (R := C.rPlus) (Subset.antisymm (fun y hy => hy.1)
        fun y hy => ⟨hy, le_of_lt (h hy)⟩) hC.sphereFree_rPlus
    · exact key (R := C.rMinus) (Subset.antisymm (fun y hy => hy.1)
        fun y hy => ⟨hy, le_of_lt (h hy)⟩) hC.sphereFree_rMinus

/-- The inequality for a function constant along the orbits of a collar. -/
theorem eulerCharacteristic_add_le (hN : IsOrientableManifold 3 N) (hC : C.IsTaut)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : ∀ x ∈ C.sutures, f x < 0)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hfree : SphereFree (C.side ∩ {x | f x = 0}))
    (hm : ∀ D, IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
      ¬ MapsTo D (sphere 0 1) (C.rMinus ∩ {x | f x = 0}))
    (hp : ∀ D, IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
      MapsTo D (sphere 0 1) (C.rPlus ∩ {x | f x = 0}) →
      (connectedComponentIn (C.edge ∩ {x | f x ≤ 0}) (D 1) ∩ C.sutures).Nonempty) :
    eulerCharacteristic ↥(C.side ∩ {x | f x = 0}) +
        eulerCharacteristic ↥(C.rMinus ∩ {x | 0 ≤ f x}) ≤
      eulerCharacteristic ↥(C.rPlus ∩ {x | 0 ≤ f x}) := by
  obtain ⟨a, b, c, hb, hc', hR, hE⟩ := exists_hasEulerChar_edgeParts hN hf hs fun x hx h0 =>
    hc.surjective_edge hf hreg hx h0
  obtain ⟨w, hw, hZ⟩ := hc.exists_hasEulerChar_bent hN hf hs hreg hE
  have := hC.chi_le _ (hc.isCompetitor_bent hf hs hreg
    (hc.sphereFree_bent hN hC hf hs hreg hfree hm hp))
  rw [hZ.eulerCharacteristic_eq, hR.eulerCharacteristic_eq] at this
  rw [hw.eulerCharacteristic_eq, hb.eulerCharacteristic_eq, hc'.eulerCharacteristic_eq]
  omega

end IsEdgeCollar

/-- **Relative competitors**: for a surface in a taut piece with its rim in the edge, off the
sutures, the Euler characteristics of the surface and of the part of `R₋` on its positive side
together are at most that of the part of `R₊` there, when no component of the surface is a sphere,
no circle of its rim in `R₋` bounds a disc in the piece, and one in `R₊` that does is joined to
the sutures on the negative side. -/
theorem eulerCharacteristic_level_add_le (hN : IsOrientableManifold 3 N) (hC : C.IsTaut)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hs : ∀ x ∈ C.sutures, f x < 0)
    (hreg : ∀ x ∈ C.side, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (htr : ∀ x ∈ C.edge, f x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (C.height y, f y)) x))
    (hfree : SphereFree (C.side ∩ {x | f x = 0}))
    (hm : ∀ D, IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
      ¬ MapsTo D (sphere 0 1) (C.rMinus ∩ {x | f x = 0}))
    (hp : ∀ D, IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
      MapsTo D (sphere 0 1) (C.rPlus ∩ {x | f x = 0}) →
      (connectedComponentIn (C.edge ∩ {x | f x ≤ 0}) (D 1) ∩ C.sutures).Nonempty) :
    eulerCharacteristic ↥(C.side ∩ {x | f x = 0}) +
        eulerCharacteristic ↥(C.rMinus ∩ {x | 0 ≤ f x}) ≤
      eulerCharacteristic ↥(C.rPlus ∩ {x | 0 ≤ f x}) := by
  obtain ⟨k, Φ, X, T, hk, hc⟩ := exists_isEdgeCollar C hf htr
  have h0 : {x | softSign (k * f x) = 0} = {x | f x = 0} := by
    ext x
    simp [softSign_eq_zero_iff, hk.ne']
  have hge : {x | 0 ≤ softSign (k * f x)} = {x | 0 ≤ f x} := by
    ext x
    simp [softSign_nonneg_iff, hk]
  have hle : {x | softSign (k * f x) ≤ 0} = {x | f x ≤ 0} := by
    ext x
    show softSign (k * f x) ≤ 0 ↔ f x ≤ 0
    rw [← neg_nonneg, ← softSign_neg, softSign_nonneg_iff, ← mul_neg,
      mul_nonneg_iff_of_pos_left hk, neg_nonneg]
  have h := hc.eulerCharacteristic_add_le hN hC
    (contDiff_softSign.contMDiff.comp (contMDiff_const.mul hf))
    (fun x hx => lt_of_not_ge fun h => (hs x hx).not_ge (hge.subset h)) (fun x hx h1 hz => ?_)
    (h0 ▸ hfree) (h0 ▸ hm) (by rw [h0, hle]; exact hp)
  · rwa [h0, hge] at h
  · have hx0 : f x = 0 := h0.subset h1
    obtain ⟨v, hv⟩ := surjective_mfderiv_of_ne_zero (hreg x hx hx0) (1 : ℝ)
    have hd := ((((hasDerivAt_softSign _).comp (f x) ((hasDerivAt_id _).const_mul
      k)).hasFDerivAt.hasMFDerivAt).comp x (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h2 : (0 : ℝ) = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) *
        (deriv Real.smoothTransition ((k * f x + 1) / 2) * (k * 1)) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (hz.symm.trans hd)
    have h3 : 0 < deriv Real.smoothTransition ((k * f x + 1) / 2) := by
      rw [hx0]
      exact deriv_smoothTransition_pos (by norm_num) (by norm_num)
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) = 1 from hv] at h2
    have := mul_pos h3 hk
    linarith

end FurtherTheorems.ZeroSurgery
