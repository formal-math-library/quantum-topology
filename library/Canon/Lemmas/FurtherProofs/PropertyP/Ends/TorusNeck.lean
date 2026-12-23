/-
Torus ends as one end which is a half cylinder over a union of tori.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.DiscreteSheets
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EndTube
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd

/-!
# Torus ends as a product end

The torus ends of a framed four-manifold are the components of one end, which is a half cylinder
over a union of tori.

## Main definitions

* `FurtherProofs.PropertyP.IsTorusUnion J p`: the tori `p k` make up a three-manifold.

## Main results

* `FurtherProofs.PropertyP.isTorusUnion_sheets`: copies of the torus.
* `FurtherProofs.PropertyP.IsTorusTime.exists_isProductEnd`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {κ : Type*}

/-- The three-manifold `N` consists of tori with the coordinates `p k`. -/
structure IsTorusUnion (p : κ → (Fin 3 → ℝ) → N) : Prop where
  isLocalDiffeomorph (k : κ) : IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) J ∞ (p k)
  exists_eq (y : N) : ∃ k x, p k x = y
  eq_iff (k l : κ) (x x' : Fin 3 → ℝ) :
    p k x = p l x' ↔ k = l ∧ ∃ n : Fin 3 → ℤ, ∀ i, x i = x' i + n i

/-- Copies of the torus `ℝ³ / ℤ³`. -/
theorem isTorusUnion_sheets {κ : Type} : IsTorusUnion (𝓡 3) fun (k : κ) (x : Fin 3 → ℝ) =>
    Sheets.mk k (FlatTorus.proj (WithLp.toLp 2 x)) where
  isLocalDiffeomorph k x := by
    have h1 : IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ fun x : Fin 3 → ℝ =>
        FlatTorus.proj (WithLp.toLp 2 x) := fun x =>
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toDiffeomorph.isLocalDiffeomorph x).comp (𝓡 3)
        (FlatTorus 3) (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _)
    exact IsLocalDiffeomorphAt.of_comp_left (q := Sheets.proj)
      (f := fun x => Sheets.mk k (FlatTorus.proj (WithLp.toLp 2 x)))
      ((Sheets.isOpenEmbedding_mk k).continuous.comp h1.contMDiff.continuous).continuousAt
      (Sheets.isLocalDiffeomorph_proj _) (h1 x)
  exists_eq y := by
    obtain ⟨x, hx⟩ := Manifold.FlatTorus.proj_surjective (Sheets.proj y)
    exact ⟨Sheets.index y, x, congrArg (Sheets.mk _) hx⟩
  eq_iff k l x x' := by
    refine ⟨fun h => ⟨congrArg Sheets.index h, ?_⟩, fun ⟨h, n, hn⟩ => ?_⟩
    · choose n hn using Manifold.FlatTorus.proj_eq_proj_iff.1 (congrArg Sheets.proj h).symm
      exact ⟨n, fun i => eq_add_of_sub_eq' (hn i)⟩
    · subst h
      exact congrArg _ (Manifold.FlatTorus.proj_eq_proj_iff.2 fun i =>
        ⟨-n i, by simp [hn i]⟩)

variable {J} {p : κ → (Fin 3 → ℝ) → N}

/-- The coordinates in the other direction. -/
theorem IsTorusUnion.neg (h : IsTorusUnion J p) : IsTorusUnion J fun k x => p k (-x) where
  isLocalDiffeomorph k x :=
    ((ContinuousLinearEquiv.neg ℝ (M := Fin 3 → ℝ)).toDiffeomorph.isLocalDiffeomorph x).comp J N
      (h.isLocalDiffeomorph k _)
  exists_eq y := by
    obtain ⟨k, x, hx⟩ := h.exists_eq y
    exact ⟨k, -x, by rwa [neg_neg]⟩
  eq_iff k l x x' := by
    rw [h.eq_iff]
    refine and_congr_right fun _ => ⟨fun ⟨n, hn⟩ => ⟨-n, fun i => ?_⟩,
      fun ⟨n, hn⟩ => ⟨-n, fun i => ?_⟩⟩
    · have := hn i
      simp at this ⊢
      linarith
    · simp [hn i]
      ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [MulAction G N]
  {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- **Torus ends are a product end.** -/
theorem IsTorusTime.exists_isProductEnd [Nonempty N] (he : IsLocalFrameOn I E ∞ e univ)
    (hΦ : IsTorusTime τ Φ) (hp : IsTorusUnion J p) {f : Fin 3 → (y : N) → TangentSpace J y}
    (hf : ∀ k x i, mfderiv 𝓘(ℝ, Fin 3 → ℝ) J (p k) x (Pi.single i (1 : ℝ) : Fin 3 → ℝ) =
      (Φ k).length i • f i (p k x))
    {R : N → Matrix (Fin 4) (Fin 4) ℝ} (hR : ∀ k x, R (p k x) = (Φ k).turn x)
    (hG : ∀ k (g : G) x, g • p k x = p k fun i => x i + (Φ k).shift g i) :
    ∃ j : OpenPartialHomeomorph (ℝ × N) M, IsProductEnd G f e τ R j ∧
      ∀ k t x, 0 < t → j (t, p k x) = (Φ k).toFun (t, x) := by
  choose κ' q hq using hp.exists_eq
  let F : ℝ × N → M := fun w => (Φ (κ' w.2)).toFun (w.1, q w.2)
  have hF : ∀ k t x, 0 < t → F (t, p k x) = (Φ k).toFun (t, x) := fun k t x ht => by
    obtain ⟨h1, n, hn⟩ := (hp.eq_iff _ _ _ _).1 (hq (p k x))
    show (Φ (κ' (p k x))).toFun (t, q (p k x)) = _
    rw [h1]
    exact ((Φ k).toFun_eq_iff _ _ _ _ ht ht).2 ⟨rfl, n, hn⟩
  have hU : IsOpen {w : ℝ × N | 0 < w.1} := isOpen_lt continuous_const continuous_fst
  have hprod : ∀ k t x, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℝ).prod J) ∞
      (Prod.map id (p k) : ℝ × (Fin 3 → ℝ) → ℝ × N) (t, x) := fun k t x => by
    have h1 := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
      (hp.isLocalDiffeomorph k x)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  have hFp : ∀ k t x, 0 < t → F ∘ Prod.map id (p k) =ᶠ[𝓝 (t, x)] (Φ k).toFun := fun k t x ht => by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (t, x) ∈ {w : ℝ × (Fin 3 → ℝ) | 0 < w.1} from ht)] with w hw
    exact hF k w.1 w.2 hw
  have hloc : ∀ w ∈ {w : ℝ × N | 0 < w.1}, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ F w := by
    rintro ⟨t, y⟩ ht
    obtain ⟨k, x, rfl⟩ := hp.exists_eq y
    exact isLocalDiffeomorphAt_of_eventually_comp_eq (w := (t, x)) (hprod k t x)
      ((Φ k).isLocalDiffeomorphAt he (p := (t, x)) ht) (hFp k t x ht)
  have hinj : InjOn F {w : ℝ × N | 0 < w.1} := by
    rintro ⟨t, y⟩ ht ⟨t', y'⟩ ht' h
    obtain ⟨k, x, rfl⟩ := hp.exists_eq y
    obtain ⟨l, x', rfl⟩ := hp.exists_eq y'
    rw [hF k t x ht, hF l t' x' ht'] at h
    have h1 : t = t' := by rw [← hΦ.height k t x ht, h, hΦ.height l t' x' ht']
    subst h1
    obtain rfl := hΦ.disjoint k l t x x' ht h
    exact Prod.ext rfl ((hp.eq_iff _ _ _ _).2 ⟨rfl, (((Φ k).toFun_eq_iff _ _ _ _ ht ht).1 h).2⟩)
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := exists_openPartialHomeomorph_of_injOn hU hinj hloc
  refine ⟨j, ⟨hj1.trans (by ext; simp), hj2.trans ?_, hj4, hj5, fun i l y => ?_, fun y => ?_,
    ?_, ?_, ?_⟩, fun k t x ht => ?_⟩
  · ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨⟨t, y⟩, ht, rfl⟩
      obtain ⟨k, x, rfl⟩ := hp.exists_eq y
      exact ht.trans_eq ((hΦ.height k t x ht).symm.trans (congrArg τ (hF k t x ht).symm))
    · obtain ⟨k, x, hx⟩ := hΦ.exists_eq z hz
      exact ⟨(τ z, p k x), hz, (hF k _ x hz).trans hx⟩
  · obtain ⟨k, x, rfl⟩ := hp.exists_eq y
    have h1 := hp.isLocalDiffeomorph k x
    refine (((Φ k).contDiff_turn i l).contDiffAt.contMDiffAt.comp (p k x)
      h1.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h1.localInverse_eventuallyEq_right] with z hz
    rw [Function.comp_apply, ← hR]
    exact congrArg (fun z => R z i l) hz.symm
  · obtain ⟨k, x, rfl⟩ := hp.exists_eq y
    rw [hR]
    exact (Φ k).turn_mem x
  · rintro ⟨t, y⟩ i ht
    obtain ⟨k, x, rfl⟩ := hp.exists_eq y
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓘(ℝ, ℝ).prod J)
        (Prod.map id (p k) : ℝ × (Fin 3 → ℝ) → ℝ × N) (t, x) ((ContinuousLinearMap.id ℝ ℝ).prodMap
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) J (p k) x)) := by
      have h2 := HasMFDerivAt.prodMap (p := (t, x)) (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t)
        (((hp.isLocalDiffeomorph k).contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [mfderiv_id, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
      exact h2
    have h2 := (((hloc _ ht).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, x)
      h1).mfderiv
    rw [(hFp k t x ht).mfderiv_eq] at h2
    have h3 := (DFunLike.congr_fun h2 (endBasis i)).symm.trans ((Φ k).mfderiv_toFun t x i ht)
    rw [hj3, hR, hF k t x ht]
    let L : ℝ × E' →L[ℝ] E := mfderiv (𝓘(ℝ, ℝ).prod J) I F (t, p k x)
    refine Fin.cases (fun h3 => ?_) (fun i h3 => ?_) i h3
    · exact (congrArg (fun v : E' => L (1, v)) (map_zero (mfderiv 𝓘(ℝ, Fin 3 → ℝ) J
        (p k) x)).symm).trans (h3.trans (one_smul ℝ _))
    · refine smul_right_injective E ((Φ k).length_pos i).ne' ?_
      exact ((L.map_smul _ _).symm.trans (congrArg L (Prod.ext (smul_zero _)
        (hf k x i).symm))).trans h3
  · rintro ⟨t, y⟩ ht
    obtain ⟨k, x, rfl⟩ := hp.exists_eq y
    rw [hj3, hF k t x ht, hΦ.height k t x ht]
  · intro g t y ht
    obtain ⟨k, x, rfl⟩ := hp.exists_eq y
    rw [hj3, hG, hF k t _ ht, hF k t x ht, (Φ k).smul_toFun g t x ht]
  · rw [hj3, hF k t x ht]

end FurtherProofs.PropertyP
