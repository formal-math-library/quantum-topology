/-
The surface of a closed three-manifold is visible if the complement is, with some sutures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossGluingExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.DualSurfaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CollarTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.Visibility
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Splitting
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.InsertedSide
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.FibreComplement
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Visible

/-!
# Visible surfaces by insertion

The complement of a surface in a closed three-manifold gets sutures when annuli of the surface
change their sign.  The manifold is inserted into another one, outside of which a map to the circle
turns.  If the fibre of this map is visible then so is the surface, since the fibre is made of the
surface and of smaller ones.

## Main results

* `FurtherProofs.InstantonKnot.IsCrossGluing.connectedSpace`
* `FurtherProofs.InstantonKnot.IsSurfaceTheory.exists_apply_eq_complexity`
-/

noncomputable section

open Set Filter Function Topology Complex Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

section Classes

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The value of a homomorphism on a map whose square is a product. -/
theorem IsAdditive.two_nsmul_eq {A : Type*} [AddCommGroup A] {K : (N → ℂ) → A}
    {E θ σ σ' : N → ℂ} {f : N → ℝ} (hK : IsAdditive K) (hE : IsCircleMap E) (hθ : IsCircleMap θ)
    (hσ : IsCircleMap σ) (hσ' : IsCircleMap σ') (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (h : ∀ x, E x ^ 2 = θ x ^ 2 * (σ x * σ' x) * Complex.exp (f x * I)) :
    2 • K E = 2 • K θ + (K σ + K σ') := by
  rw [← hK.pow hE, funext h, hK.mul ((hθ.pow 2).mul (hσ.mul hσ')) (.exp hf), hK.exp hf, add_zero,
    hK.mul (hθ.pow 2) (hσ.mul hσ'), hK.pow hθ, hK.mul hσ hσ']

end Classes

section Gluing

variable {S Y₁ Y₂ Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
  [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
  {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z}
  {Ψ : Y₁ ⊕ Y₂ ≃ Z}

/-- A crosswise gluing is connected if one of the surfaces does not separate. -/
theorem IsCrossGluing.connectedSpace [ConnectedSpace S] [ConnectedSpace Y₁]
    (X : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ)
    (hu : IsPreconnected (range fun p => u₂ (p, 0))ᶜ) : ConnectedSpace Z := by
  obtain ⟨i₁, i₂, -⟩ := X.injective
  obtain ⟨p₀⟩ := ‹ConnectedSpace S›.toNonempty
  have k1 : ∀ s, ∀ t ≤ 0, Ψ (.inl (u₁ (s, t))) = v₁ (s, t) := fun s =>
    X.isReglued.apply_of_nonpos (.inl s)
  have k2 : ∀ s, ∀ t > 0, Ψ (.inr (u₂ (s, t))) = v₁ (s, t) := fun s =>
    X.isReglued.apply_of_pos (.inr s)
  have k3 : ∀ s, ∀ t ≤ 0, Ψ (.inr (u₂ (s, t))) = v₂ (s, t) := fun s =>
    X.isReglued.apply_of_nonpos (.inr s)
  have k4 : ∀ s, ∀ t > 0, Ψ (.inl (u₁ (s, t))) = v₂ (s, t) := fun s =>
    X.isReglued.apply_of_pos (.inl s)
  suffices h : ∀ f : Z → Bool, Continuous f → ∀ z, f z = f (v₁ (p₀, 1)) from
    { toPreconnectedSpace := ⟨isPreconnected_of_forall_constant fun f hf x _ y _ =>
        (h f (continuousOn_univ.1 hf) x).trans (h f (continuousOn_univ.1 hf) y).symm⟩
      toNonempty := ⟨v₁ (p₀, 1)⟩ }
  intro f hf
  have h₁ : ∀ x, f (v₁ x) = f (v₁ (p₀, 1)) := fun x => PreconnectedSpace.constant inferInstance
    (hf.comp X.isLocalDiffeomorph_fst.contMDiff.continuous)
  have hmid : ∀ s, ∀ t ≠ 0, u₂ (s, t) ∈ (range fun p => u₂ (p, 0))ᶜ := fun s t ht ⟨p, hp⟩ =>
    ht (congrArg Prod.snd (i₂ hp)).symm
  have hout : ∀ y ∈ (range fun p => u₂ (p, 0))ᶜ, f (Ψ (.inr y)) = f (v₁ (p₀, 1)) := fun y hy => by
    rw [← k2 p₀ 1 one_pos]
    exact hu.constant (f := fun y => f (Ψ (.inr y))) (fun y hy => (hf.continuousAt.comp
      (X.isLocalDiffeomorphAt_inr y hy).contMDiffAt.continuousAt).continuousWithinAt) hy
        (hmid p₀ 1 one_ne_zero)
  have h₂ : ∀ x, f (v₂ x) = f (v₁ (p₀, 1)) := fun x => by
    rw [← hout _ (hmid p₀ (-1) (by norm_num)), k3 p₀ (-1) (by norm_num)]
    exact PreconnectedSpace.constant inferInstance
      (hf.comp X.isLocalDiffeomorph_snd.contMDiff.continuous)
  have h₁' : ∀ x, f (Ψ (.inl (u₁ x))) = f (v₁ (p₀, 1)) := fun x => by
    rcases le_or_gt x.2 0 with hx | hx
    · exact (congrArg f (k1 x.1 x.2 hx)).trans (h₁ x)
    · exact (congrArg f (k4 x.1 x.2 hx)).trans (h₂ x)
  have hc : Continuous fun y => f (Ψ (.inl y)) := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ range fun p => u₁ (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      refine (continuousAt_const (y := f (v₁ (p₀, 1)))).congr ?_
      filter_upwards [X.isLocalDiffeomorph_left.isOpenMap.range_mem_nhds (p, 0)]
      rintro _ ⟨x, rfl⟩
      exact (h₁' x).symm
    · exact hf.continuousAt.comp (X.isLocalDiffeomorphAt_inl y hy).contMDiffAt.continuousAt
  intro z
  obtain ⟨y | y, rfl⟩ := Ψ.surjective z
  · rw [← h₁' (p₀, 0)]
    exact PreconnectedSpace.constant inferInstance hc
  · by_cases hy : y ∈ range fun p => u₂ (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      exact (congrArg f (k3 p 0 le_rfl)).trans (h₂ _)
    · exact hout y hy

end Gluing

section Visible

variable {B : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → ((N → ℂ) → ℂ) → Prop}
  {odd : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
      Set N → (N → ℂ) → Prop}
  {S Y N : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {F : Y → ℂ} {J : S × ℝ → Y} {ρ r : ℝ} {q q' : S → ℝ} {P : Piece Y}
  {u : S × ℝ → N} {h : N → ℝ} {a b E θ : N → ℂ} {σ : ℤˣ → N → ℂ} {c : ℝ → N}

/-- **The surface of a closed manifold is visible** if the fibres of all maps that turn outside its
complement, with some sutures, are visible. -/
theorem IsSurfaceTheory.exists_apply_eq_complexity (hB : IsSurfaceTheory B odd)
    (hX : IsCrossingTheory B odd) (oS : Manifold.Orientation (𝓡 2) S)
    (oY : Manifold.Orientation (𝓡 3) Y) (oN : Manifold.Orientation (𝓡 3) N)
    (hF : IsConnectedFibre F) (hJ : IsCollar F J ρ) (hρ : ρ < Real.pi) (hr : r ∈ Ioo 0 ρ)
    (hJo : (oS.prod Manifold3.realLine).Preserves oY fun p => J (p.1, squeeze ρ p.2))
    (hP : IsCutPiece P F J r q q')
    (hV : PassesOver (fun N _ _ _ _ E => ∀ [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N)
      w, odd N w E → ∃ K, B N o w K ∧ K E = complexity E) ⟨Y, P⟩)
    (H : IsProductContext u q q' h a b E) (huo : (oS.prod Manifold3.realLine).Preserves oN u)
    (HS : IsClassSplitting u E θ σ c) {w : Set Y} (hw : odd Y w F) :
    ∃ K, B Y oY w K ∧ K F = complexity F := by
  have hu := H.isOpenEmbedding
  obtain ⟨h1, h2, h3⟩ := hJ.exists_openCollar hρ hF.contMDiff.continuous hF.norm_eq_one
  obtain ⟨μ, hμ, hμ0, hμ1, hθu⟩ := HS.exists_turn
  -- a map that is dual to the surface
  obtain ⟨D, hD, hDc, hDr, -⟩ := exists_isDual hu H.isLocalDiffeomorph one_pos
  have hDd : HasDegree D c 1 := by
    obtain ⟨f, hf, hDf⟩ := hD.sameClassOn_of_turn hu hμ.continuous one_half_pos hμ0 hμ1 hθu
      HS.eq_one
    have hf := continuousOn_univ.1 hf
    have hc := HS.isClosedCurve
    have h4 := HS.hasDegree_turn.mul (g := fun y => exp (f y * I)) (n := 0)
      ⟨fun t => f (c t) / (2 * Real.pi), by have := hc.continuous; fun_prop,
        fun t => by simp [hc.periodic t], fun t => by push_cast; field_simp⟩
    rwa [add_zero, ← funext fun y => hDf y trivial] at h4
  obtain ⟨Z, _, _, _, oZ, v₁, v₂, Ψ, _, _, X⟩ :=
    exists_isCrossGluing oS oY oN h2 hu h1 H.isLocalDiffeomorph hJo huo
  have hDi : {y | D y = 1} = range fun p => u (p, 0) := ext hD.eq_one_iff
  have hZ : ConnectedSpace Z := X.connectedSpace (by
    rw [← hDi]
    exact isPreconnected_ne_one hDc.contMDiff hDc.norm_eq_one
      (fun y hy => mfderiv_ne_zero hy (hDr y hy))
      (hDi ▸ isConnected_range (hu.continuous.comp (.prodMk_left 0))) HS.isClosedCurve hDd)
  -- the curve in the new manifold
  obtain ⟨w', hw'⟩ := hX.exists_odd HS.isClosedCurve
  obtain ⟨κ, hκ, hκ'⟩ := hX.exists_curve X hF h3 hw hDc hD (hw' hDc hDd odd_one)
  have hcut : ∀ s, ∀ᶠ x in 𝓝 (s, (0 : ℝ)), x.2 < 1 / 2 ∧ E (u x) = -1 := fun s => by
    filter_upwards [prod_mem_nhds univ_mem (Ioo_mem_nhds (by norm_num : -(1 / 2) < (0 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
    exact ⟨hx.2.2, (H.apply_eq x.1 x.2 (abs_le.2 ⟨hx.2.1.le, hx.2.2.le⟩)).2⟩
  have hnear : ∀ {α : Type} {f : N → α} {z : α}, (∀ s, ∀ᶠ x in 𝓝 (s, (0 : ℝ)), f (u x) = z) →
      ∀ s, ∀ᶠ y in 𝓝 (u (s, 0)), f y = z := fun h s => by
    rw [← hu.map_nhds_eq, eventually_map]
    exact h s
  have hEc : IsCircleMap E := ⟨H.contMDiff, H.norm_eq_one⟩
  -- the fibre outside the inserted manifold is visible
  obtain ⟨hc, hcopies⟩ := H.insert hP hF.toIsCircleMap hJ hρ hr X
  obtain ⟨K, hK, hKE⟩ := hV.holdsOver_insert ∅ (by simp) hB.isVisibility.holdsOver_empty Z oZ _ _
    _ _ hc (by rwa [insert_empty_eq]) oZ κ (hκ hEc (fun s => (hcut s).mono fun x hx => hx.2)
      (hw' hEc HS.hasDegree odd_one))
  rw [X.complexity_eq hEc.contMDiff.continuous (fun p => (hcut p).self_of_nhds.2)
    (by norm_num)] at hKE
  have hKadd := hB.isAdditive hK
  -- the smaller fibres
  obtain ⟨p₀⟩ := ‹ConnectedSpace S›.toNonempty
  choose z hz1 hz using HS.exists_value
  have hσ : ∀ i, IsCircleMap (Sum.elim (fun _ => z i) (σ i) ∘ Ψ.symm) ∧
      ∃ m : ℤ, K (Sum.elim (fun _ => z i) (σ i) ∘ Ψ.symm) = m ∧
        m ≤ complexity E + AlgebraicTopology.eulerCharacteristic S := fun i => by
    have h4 := HS.isConnectedFibre i
    have h5 := h4.insert X (hnear (hz i)) ((hz i p₀).self_of_nhds ▸ h4.norm_eq_one _) (hz1 i)
    obtain ⟨m, hm, hle⟩ := hB.isBounded hK h5 (hκ h4.toIsCircleMap (hz i)
      (hw' h4.toIsCircleMap (HS.hasDegree_smaller i) (by
        rcases Int.units_eq_one_or i with rfl | rfl <;> decide)))
    refine ⟨h5.toIsCircleMap, m, hm, hle.trans_eq ?_⟩
    rw [X.complexity_eq h4.contMDiff.continuous (fun p => (hz i p).self_of_nhds) (hz1 i),
      HS.complexity_eq]
  -- the maps of the new manifold
  obtain ⟨f, α, hf, hfα, hEf⟩ := HS.exists_eq_mul
  have hθ0 : ∀ s, ∀ t ≤ 1 / 2, θ (u (s, t)) = 1 := fun s t ht => by simp [hθu, hμ0 t ht]
  have hθZ : IsCircleMap (Sum.elim (fun _ => 1) θ ∘ Ψ.symm) :=
    (X.isCircleMap (θ₁ := fun _ => 1) ⟨contMDiff_const, fun _ => norm_one⟩ HS.isCircleMap
      fun s => (hcut s).mono fun x hx => (hθ0 x.1 x.2 hx.1.le).symm).1
  have hfZ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Sum.elim (fun _ => α) f ∘ Ψ.symm) := fun y => by
    obtain ⟨g, -, hg⟩ | ⟨g, hgd, hg⟩ := X.exists_isLocalDiffeomorphAt (f₁ := fun _ => α) (f₂ := f)
      (fun s => (hfα s).mono fun x hx => hx.symm) y
    exacts [contMDiffAt_const.congr_of_eventuallyEq hg,
      (hf.contMDiffAt.comp y hgd.contMDiffAt).congr_of_eventuallyEq hg]
  -- the turn is dual to the surface
  have hv : IsOpenEmbedding v₁ := X.isReglued.isOpenEmbedding_target.comp
    (IsOpenEmbedding.inl.prodMap .id)
  obtain ⟨D', hD', hDc', -⟩ := exists_isDual hv X.isLocalDiffeomorph_fst one_pos
  have hKD : K (Sum.elim (fun _ => 1) θ ∘ Ψ.symm) = K D' := by
    refine hKadd.eq_of_sameClassOn hDc' hθZ (hD'.sameClassOn_of_turn hv hμ.continuous one_half_pos
      hμ0 hμ1 (fun s t => ?_) fun y hy => ?_).symm
    · rcases le_or_gt t 0 with ht | ht
      · rw [← show Ψ (.inl _) = v₁ (s, t) from X.isReglued.apply_of_nonpos (.inl s) t ht]
        simp [hμ0 t (ht.trans (by norm_num))]
      · rw [← show Ψ (.inr _) = v₁ (s, t) from X.isReglued.apply_of_pos (.inr s) t ht]
        simp [hθu]
    · obtain ⟨y | y, rfl⟩ := Ψ.surjective y
      · simp
      · simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        by_cases hy' : y ∈ range u
        · obtain ⟨⟨s, t⟩, rfl⟩ := hy'
          exact hθ0 s t (not_lt.1 fun ht => hy
            ⟨(s, t), (X.isReglued.apply_of_pos (.inr s) t (by linarith)).symm⟩)
        · exact HS.eq_one y hy'
  obtain ⟨n, hn, hnF, hnK⟩ := hκ' hK hDc' hD'
  refine hnK (hnF.antisymm ?_)
  obtain ⟨hσ₁, m₁, hm₁, h₁⟩ := hσ 1
  obtain ⟨hσ₂, m₂, hm₂, h₂⟩ := hσ (-1)
  have hsum := hKadd.two_nsmul_eq ⟨hc.contMDiff, hc.norm_eq_one⟩ hθZ hσ₁ hσ₂ hfZ fun y => by
    obtain ⟨y | y, rfl⟩ := Ψ.surjective y
    · have h4 := hEf (u (p₀, 0))
      simp only [comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      rwa [(hcut p₀).self_of_nhds.2, hθ0 p₀ 0 (by norm_num), (hz 1 p₀).self_of_nhds,
        (hz (-1) p₀).self_of_nhds, (hfα p₀).self_of_nhds] at h4
    · simpa using hEf y
  rw [hKE, hKD, hn, hm₁, hm₂] at hsum
  have hsum' : 2 * complexity E = 2 * n + (m₁ + m₂) := by
    exact_mod_cast (by simpa [two_smul, two_mul] using hsum :
      ((2 * complexity E : ℤ) : ℂ) = ((2 * n + (m₁ + m₂) : ℤ) : ℂ))
  have := hJ.complexity_eq
  linarith

end Visible

end FurtherProofs.InstantonKnot

end
