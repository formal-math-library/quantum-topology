/-
Families at the gates and the ends of two rectangles with one walk.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.EndFamily
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.GateFamily
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.OpenCells
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.SqueezeMap
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.TurnChart
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Walk
import Canon.Lemmas.Skein.Relative.GermTube

/-!
# The zones of two rectangles with one walk

Two rectangles between coloured points which have one walk through the cells have their cross
fields on one side at every gate, as they have at the first end.  So, squeezed away from the ends,
they are joined near every gate and near both ends by families of bands.

## Main definitions

* `FurtherTheory.ColouredRelUnique.IsArcPair`.

## Main results

* `FurtherTheory.ColouredRelUnique.IsArcPair.exists_zones`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ} {N : ℕ}

/-- The rectangles `a 0` and `a 1` run between coloured points, with the same ends, along one
walk through the cells. -/
structure IsArcPair (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (t : Fin (N + 1) → ℝ)
    (cell : Fin N → Fin nV ⊕ Fin nE) (a : ℝ → ℝ × ℝ → F) : Prop where
  /-- The rectangles are smooth. -/
  smooth : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (a j) bandRect
  /-- The rectangles are immersed. -/
  immersed : ∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ bandRect,
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (a j) bandRect q)
  /-- The cores are simple. -/
  injOn : ∀ j ∈ ({0, 1} : Set ℝ), InjOn (fun s => a j (s, 0)) (Icc 0 1)
  /-- Between the ends the rectangles lie in the interior. -/
  mem : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1,
    a j (s, r) ∈ interior G.pointSurface
  /-- The cores have one walk. -/
  walk : ∀ j ∈ ({0, 1} : Set ℝ), IsGateWalk G colour t cell fun s => a j (s, 0)
  /-- They pass the same gates. -/
  same : ∀ k, a 0 (t k, 0) = a 1 (t k, 0)
  /-- The cells belong to the pointed surface. -/
  cell_disc : ∀ k v, cell k = .inl v → (G.halfEdges v).card ≠ 1
  /-- The ends are the same intervals at univalent vertices. -/
  ends : ∀ i ∈ ({0, 1} : Set ℝ), ∃ (e : Fin nE) (b : Bool) (y : ℝ → ℝ),
    (G.halfEdges (G.ends e b)).card = 1 ∧
    (∀ r ∈ Icc (-1 : ℝ) 1, y r ∈ Ioo (-1 : ℝ) 1) ∧
    ∀ j ∈ ({0, 1} : Set ℝ), ∀ r ∈ Icc (-1 : ℝ) 1, a j (i, r) = G.strip e (endCoord b 0, y r)

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The determinant of the frame does not see the interval of the parameter. -/
theorem coreDet_subset {f : ℝ × ℝ → F} {J J' : Set ℝ} {s : ℝ} (h : J' ⊆ J) (hs : s ∈ J')
    (hu : UniqueDiffWithinAt ℝ J' s)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f (J ×ˢ Icc (-1) 1)) :
    coreDet f J' s = coreDet f J s := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact congrArg frameDet (mfderivWithin_subset (prod_mono_left h)
    (hu.prod (uniqueDiffOn_Icc (by norm_num) 0 h0)).uniqueMDiffWithinAt
    (hf.mdifferentiableOn (by simp) _ ⟨h hs, h0⟩))

/-- A family of rectangles at the common left end of two rectangles. -/
theorem exists_leftEnd {a : ℝ → ℝ × ℝ → F} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hsm : ∀ j ∈ ({0, 1} : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (a j) bandRect)
    (hi : ∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ bandRect,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (a j) bandRect q))
    (hm : ∀ j ∈ ({0, 1} : Set ℝ), ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1,
      a j (s, r) ∈ interior G.pointSurface)
    {e : Fin nE} {b : Bool} {y : ℝ → ℝ} (hcard : (G.halfEdges (G.ends e b)).card = 1)
    (hy : ∀ r ∈ Icc (-1 : ℝ) 1, y r ∈ Ioo (-1 : ℝ) 1)
    (he : ∀ j ∈ ({0, 1} : Set ℝ), ∀ r ∈ Icc (-1 : ℝ) 1,
      a j (0, r) = G.strip e (endCoord b 0, y r)) :
    ∃ (δ' : ℝ) (H : ℝ × ℝ × ℝ → F), 0 < δ' ∧ δ' ≤ δ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ H (Icc 0 1 ×ˢ (Icc 0 δ' ×ˢ Icc (-1) 1)) ∧
      (∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ Icc 0 δ' ×ˢ Icc (-1 : ℝ) 1, H (j, q) = a j q) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, H (u, 0, r) = a 0 (0, r)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc 0 δ', ∀ r ∈ Icc (-1 : ℝ) 1,
        H (u, s, r) ∈ openCell G (.inr e)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => H (u, s, 0)) (Icc 0 δ')) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 δ', ∀ r ∈ Icc (-1 : ℝ) 1, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => H (u, q)) (Icc 0 δ' ×ˢ Icc (-1) 1) (s, r))) ∧
      0 < coreDet (a 0) (Icc 0 1) 0 * coreDet (a 1) (Icc 0 1) 0 := by
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hδ1.le
  have hu : UniqueDiffOn ℝ (Icc 0 δ) := uniqueDiffOn_Icc hδ
  obtain ⟨δ', H, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := exists_endFamily hcard hδ hy
    (fun j hj => (hsm j hj).mono (prod_mono_left hsub)) he
    (fun j hj s hs r hr => hm j hj s ⟨hs.1, hs.2.trans_lt hδ1⟩ r hr)
    (fun j hj r hr => by
      rw [mfderivWithin_subset (prod_mono_left hsub)
        ((hu 0 ⟨le_rfl, hδ.le⟩).prod (uniqueDiffOn_Icc (by norm_num) r hr)).uniqueMDiffWithinAt
        ((hsm j hj).mdifferentiableOn (by simp) _ ⟨⟨le_rfl, zero_le_one⟩, hr⟩)]
      exact hi j hj _ ⟨⟨le_rfl, zero_le_one⟩, hr⟩)
  refine ⟨δ', H, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, ?_⟩
  rwa [coreDet_subset hsub ⟨le_rfl, hδ.le⟩ (hu 0 ⟨le_rfl, hδ.le⟩) (hsm 0 (by simp)),
    coreDet_subset hsub ⟨le_rfl, hδ.le⟩ (hu 0 ⟨le_rfl, hδ.le⟩) (hsm 1 (by simp))] at h₉

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A band run backwards is immersed where the band is. -/
theorem injective_mfderivWithin_reflect {f : ℝ × ℝ → F} {J : Set ℝ} {T : Set ℝ} {q : ℝ × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f (J ×ˢ T)) {J' : Set ℝ}
    (hJ : MapsTo (fun s => 1 - s) J' J) (hq : q ∈ J' ×ˢ T)
    (hu : UniqueDiffWithinAt ℝ (J' ×ˢ T) q)
    (hi : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (1 - q.1, q.2))) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => f (1 - p.1, p.2)) (J' ×ˢ T) q) := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => ((1 - p.1, p.2) : ℝ × ℝ))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
  refine (injective_comp_iff (g := fun p : ℝ × ℝ => ((1 - p.1, p.2) : ℝ × ℝ))
    (hf.mdifferentiableOn (by simp) _ ⟨hJ hq.1, hq.2⟩)
    hd.differentiableAt.differentiableWithinAt hu (fun p hp => ⟨hJ hp.1, hp.2⟩) hi).2 ?_
  rw [hd.hasFDerivWithinAt.fderivWithin hu]
  intro v w hvw
  exact Prod.ext (neg_injective (congrArg Prod.fst hvw)) (congrArg Prod.snd hvw :)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A member of a family is immersed within a smaller set where it is within a larger one. -/
theorem injective_mfderivWithin_member {H : ℝ × ℝ × ℝ → F} {A B : Set (ℝ × ℝ)} {u : ℝ} {q : ℝ × ℝ}
    (hH : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ H (Icc 0 1 ×ˢ B)) (hu : u ∈ Icc (0 : ℝ) 1)
    (hAB : A ⊆ B) (hA : UniqueDiffWithinAt ℝ A q) (hq : q ∈ A)
    (hi : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => H (u, p)) B q)) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => H (u, p)) A q) := by
  have hs : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => H (u, p)) B q :=
    (hH.comp (contDiff_prodMk_right u).contMDiff.contMDiffOn fun p hp => ⟨hu, hp⟩).mdifferentiableOn
      (by simp) q (hAB hq)
  rwa [mfderivWithin_subset hAB hA.uniqueMDiffWithinAt hs]

/-- **The zones at the gates and the ends of two rectangles with one walk.** -/
theorem IsArcPair.exists_zones (o : Manifold.Orientation (𝓡 2) F) {t : Fin (N + 1) → ℝ}
    {cell : Fin N → Fin nV ⊕ Fin nE} {a : ℝ → ℝ × ℝ → F} (ha : IsArcPair G colour t cell a) :
    ∃ (δ : ℝ) (κ₀ : ℝ → ℝ) (Z : Fin (N + 1) → ℝ × ℝ × ℝ → F),
      0 < δ ∧ (∀ k : Fin N, 2 * δ < t k.succ - t k.castSucc) ∧ ContDiff ℝ ∞ κ₀ ∧
      (∀ s, s ≤ δ ∨ 1 - δ ≤ s → κ₀ s = 0) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (Z k)
        (Icc 0 1 ×ˢ ((Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1) 1))) ∧
      (∀ k, ∀ j ∈ ({0, 1} : Set ℝ),
        ∀ q ∈ (Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1 : ℝ) 1,
          Z k (j, q) = a j (squeezeMap κ₀ q)) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, Z k (u, t k, 0) = a 0 (t k, 0)) ∧
      (∀ k : Fin N, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (t k.castSucc) (t k.castSucc + δ),
        Z k.castSucc (u, s, 0) ∈ openCell G (cell k)) ∧
      (∀ k : Fin N, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (t k.succ - δ) (t k.succ),
        Z k.succ (u, s, 0) ∈ openCell G (cell k)) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
        InjOn (fun s => Z k (u, s, 0)) (Icc (t k - δ) (t k + δ) ∩ Icc 0 1)) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (t k - δ) (t k + δ) ∩ Icc (0 : ℝ) 1,
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => Z k (u, q))
          ((Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1) 1) (s, 0))) ∧
      (∀ k, k = 0 ∨ k = Fin.last N → ∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1,
        Z k (u, t k, r) = a 0 (t k, r) ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => Z k (u, q))
          ((Icc (t k - δ) (t k + δ) ∩ Icc 0 1) ×ˢ Icc (-1) 1) (t k, r)) ∧
        ∀ s ∈ Icc (t k - δ) (t k + δ) ∩ Icc (0 : ℝ) 1, s ≠ t k →
          Z k (u, s, r) ∈ interior G.pointSurface) := by
  classical
  let T : Set ℝ := Icc (-1) 1
  have h0T : (0 : ℝ) ∈ T := ⟨by norm_num, by norm_num⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc (by norm_num)
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have m0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  have m1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := by simp
  obtain ⟨hm, hz, hl, -, -, -⟩ := ha.walk 0 m0
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h
    exact zero_ne_one (hz.symm.trans hl)
  have htI : ∀ k, t k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨hz ▸ hm.monotone (Fin.zero_le k), hl ▸ hm.monotone (Fin.le_last k)⟩
  obtain ⟨δ₀, hδ₀, hgap⟩ : ∃ δ₀ > 0, ∀ k : Fin N, 2 * δ₀ < t k.succ - t k.castSucc := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k : Fin N => t k.succ - t k.castSucc
    have := hm (Fin.castSucc_lt_succ (i := k₀))
    exact ⟨(t k₀.succ - t k₀.castSucc) / 3, by linarith, fun k => by linarith [hk₀ k]⟩
  let first : Fin N := ⟨0, hN⟩
  let last : Fin N := ⟨N - 1, by omega⟩
  have hfirst : first.castSucc = 0 := Fin.ext rfl
  have hlast : last.succ = Fin.last N := Fin.ext (by simp [last]; omega)
  have hδ₀1 : 2 * δ₀ < 1 := by
    have := hgap first
    linarith [(htI first.succ).2, (htI first.castSucc).1]
  -- the two ends
  obtain ⟨e₀, b₀, y₀, hc₀, hy₀, he₀⟩ := ha.ends 0 m0
  obtain ⟨e₁, b₁, y₁, hc₁, hy₁, he₁⟩ := ha.ends 1 m1
  obtain ⟨dl, L, hdl, hdl', hL, hLβ, hL0, hLm, hLc, hLi, hsign⟩ :=
    exists_leftEnd (δ := δ₀ / 2) (by linarith) (by linarith) ha.smooth ha.immersed ha.mem hc₀ hy₀ he₀
  have hrefl : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨dr, R, hdr, hdr', hR, hRβ, hR0, hRm, hRc, hRi, -⟩ :=
    exists_leftEnd (G := G) (a := fun j q => a j (1 - q.1, q.2)) (δ := δ₀ / 2) (by linarith)
      (by linarith)
      (fun j hj => (ha.smooth j hj).comp (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
        fun q hq => ⟨hrefl hq.1, hq.2⟩)
      (fun j hj q hq => injective_mfderivWithin_reflect (ha.smooth j hj) hrefl hq
        ((hI.prod hT) q hq) (ha.immersed j hj _ ⟨hrefl hq.1, hq.2⟩))
      (fun j hj s hs r hr => ha.mem j hj _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ r hr)
      hc₁ hy₁ fun j hj r hr => by
        show a j (1 - 0, r) = _
        rw [sub_zero]
        exact he₁ j hj r hr
  -- the frames are on one side at all gates
  let w₀ := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  have hside : ∀ c ∈ Icc (0 : ℝ) 1, a 0 (c, 0) = a 1 (c, 0) →
      0 < coreDet (a 0) (Icc 0 1) c * coreDet (a 1) (Icc 0 1) c := by
    intro c hc he
    have h := mul_pos
      (frameSide_mul_pos o w₀ zero_lt_one (ha.smooth 0 m0)
        (fun s hs => ha.immersed 0 m0 _ ⟨hs, h0T⟩) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) hc)
      (frameSide_mul_pos o w₀ zero_lt_one (ha.smooth 1 m1)
        (fun s hs => ha.immersed 1 m1 _ ⟨hs, h0T⟩) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) hc)
    rw [← he, show a 1 (0, 0) = a 0 (0, 0) from
      (he₀ 1 m1 0 h0T).trans (he₀ 0 m0 0 h0T).symm] at h
    set σ := o.sign w₀ (a 0 (0, 0)) * o.sign w₀ (a 0 (c, 0))
    have h' : 0 < (σ * σ * (coreDet (a 0) (Icc 0 1) 0 * coreDet (a 1) (Icc 0 1) 0)) *
        (coreDet (a 0) (Icc 0 1) c * coreDet (a 1) (Icc 0 1) c) := by
      refine lt_of_lt_of_eq h ?_
      simp only [σ]
      ring
    exact pos_of_mul_pos_right h' (mul_nonneg (mul_self_nonneg σ) hsign.le)
  -- the inner gates
  have hgate : ∀ k k' : Fin N, (k : ℕ) + 1 = k' → ∃ δ₁ K : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ 0 < K ∧
      ∀ κ : ℝ → ℝ, ContDiff ℝ ∞ κ →
      (∀ s ∈ Icc (t k'.castSucc - δ₁) (t k'.castSucc + δ₁), K ≤ κ s) →
      ∃ (d : ℝ) (Z : ℝ × ℝ × ℝ → F), 0 < d ∧ d ≤ δ₁ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ Z
          (Icc 0 1 ×ˢ (Icc (t k'.castSucc - d) (t k'.castSucc + d) ×ˢ T)) ∧
        (∀ j ∈ ({0, 1} : Set ℝ), ∀ q ∈ Icc (t k'.castSucc - d) (t k'.castSucc + d) ×ˢ T,
          Z (j, q) = a j (squeezeMap κ q)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, Z (u, t k'.castSucc, 0) = a 0 (t k'.castSucc, 0)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (t k'.castSucc - d) (t k'.castSucc),
          Z (u, s, 0) ∈ openCell G (cell k)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (t k'.castSucc) (t k'.castSucc + d),
          Z (u, s, 0) ∈ openCell G (cell k')) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun s => Z (u, s, 0))
          (Icc (t k'.castSucc - d) (t k'.castSucc + d))) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (t k'.castSucc - d) (t k'.castSucc + d),
          Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => Z (u, q))
            (Icc (t k'.castSucc - d) (t k'.castSucc + d) ×ˢ T) (s, 0)) := by
    intro k k' hk
    obtain ⟨E, hE, hE', hEt, hpE, hp0, hhalf⟩ := ((ha.walk 0 m0).turn k k' hk).exists_chart
    have hkk : k.succ = k'.castSucc := Fin.ext (by simpa using hk)
    have g₁ := hgap k
    have g₂ := hgap k'
    rw [hkk] at g₁
    have hcI : Icc (t k'.castSucc - δ₀) (t k'.castSucc + δ₀) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (by linarith [(htI k.castSucc).1]) (by linarith [(htI k'.succ).2])
    have hcm : t k'.castSucc ∈ Icc (t k'.castSucc - δ₀) (t k'.castSucc + δ₀) :=
      ⟨by linarith, by linarith⟩
    have huc := uniqueDiffOn_Icc (show t k'.castSucc - δ₀ < t k'.castSucc + δ₀ by linarith) _ hcm
    refine exists_gateFamily (β := a) (c := t k'.castSucc) (p := a 0 (t k'.castSucc, 0)) hE hE'
      hEt hpE hp0 hhalf hδ₀ (fun j hj => (ha.smooth j hj).mono (prod_mono_left hcI))
      (fun j hj => ?_) (fun j hj s hs => (ha.walk j hj).mem k s ⟨by linarith [hs.1], hkk ▸ hs.2⟩)
      (fun j hj s hs => (ha.walk j hj).mem k' s ⟨hs.1, by linarith [hs.2]⟩) ?_
    · rcases hj with rfl | rfl
      exacts [rfl, (ha.same _).symm]
    · rw [coreDet_subset hcI hcm huc (ha.smooth 0 m0), coreDet_subset hcI hcm huc (ha.smooth 1 m1)]
      exact hside _ (htI _) (ha.same _)
  -- the squeeze
  choose dg Kg hdg hdg' hKg hfam using fun k : {k : Fin N // 0 < (k : ℕ)} =>
    hgate ⟨k.1 - 1, by omega⟩ k.1 (Nat.succ_pred_eq_of_pos k.2)
  obtain ⟨K, hK⟩ : ∃ K, ∀ k, Kg k ≤ K := (Finite.bddAbove_range Kg).imp fun K h k =>
    h (mem_range_self k)
  let ε : ℝ := δ₀ / 2
  let κ₀ : ℝ → ℝ := fun s =>
    K * (Real.smoothTransition ((s - ε) / ε) * Real.smoothTransition ((1 - ε - s) / ε))
  have hκ : ContDiff ℝ ∞ κ₀ := contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)))
  have hε : 0 < ε := by simp only [ε]; linarith
  have hκ0 : ∀ s, s ≤ ε ∨ 1 - ε ≤ s → κ₀ s = 0 := by
    intro s hs
    rcases hs with h | h
    · simp [κ₀, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hε.le)]
    · simp [κ₀, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hε.le)]
  have hκK : ∀ s, 2 * ε ≤ s → s ≤ 1 - 2 * ε → κ₀ s = K := fun s h h' => by
    simp [κ₀, Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith : ε ≤ s - ε)),
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith : ε ≤ 1 - ε - s))]
  choose dg' Zg hdg₁ hdg₂ hZsm hZβ hZ0 hZl hZr hZc hZi using fun k => hfam k κ₀ hκ fun s hs => by
    have hpos := hm (show ((⟨k.1 - 1, by omega⟩ : Fin N).castSucc) < k.1.castSucc from
      Fin.lt_def.2 (by simpa using Nat.pred_lt k.2.ne'))
    have g₁ := hgap ⟨k.1 - 1, by omega⟩
    have g₂ := hgap k.1
    rw [show (⟨k.1 - 1, by omega⟩ : Fin N).succ = k.1.castSucc from
      Fin.ext (Nat.succ_pred_eq_of_pos k.2)] at g₁
    rw [hκK s (by simp only [ε]; linarith [hs.1, hdg' k,
        (htI (⟨k.1 - 1, by omega⟩ : Fin N).castSucc).1])
      (by simp only [ε]; linarith [hs.2, hdg' k, (htI k.1.succ).2])]
    exact hK k
  obtain ⟨δ, hδ, hδl, hδr, hδg⟩ : ∃ δ > 0, δ ≤ dl ∧ δ ≤ dr ∧ ∀ k, δ ≤ dg' k := by
    obtain ⟨d, hd, hd'⟩ : ∃ d > 0, ∀ k, d ≤ dg' k := by
      rcases isEmpty_or_nonempty {k : Fin N // 0 < (k : ℕ)} with h | h
      · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
      · obtain ⟨k₀, hk₀⟩ := Finite.exists_min dg'
        exact ⟨_, hdg₁ k₀, hk₀⟩
    exact ⟨min d (min dl dr), lt_min hd (lt_min hdl hdr),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun k => (min_le_left _ _).trans (hd' k)⟩
  have hδ₀' : δ ≤ δ₀ / 2 := hδl.trans hdl'
  let Z : Fin (N + 1) → ℝ × ℝ × ℝ → F := fun k =>
    if h0 : (k : ℕ) = 0 then L
    else if hN' : (k : ℕ) = N then fun x => R (x.1, 1 - x.2.1, x.2.2)
    else Zg ⟨⟨k, by omega⟩, Nat.pos_of_ne_zero h0⟩
  have hZfirst : Z 0 = L := by simp [Z]
  have hZlast : Z (Fin.last N) = fun x => R (x.1, 1 - x.2.1, x.2.2) := by
    simp only [Z, Fin.val_last, dif_neg hN.ne']
    simp
  have hZmid : ∀ k : {k : Fin N // 0 < (k : ℕ)}, Z k.1.castSucc = Zg k := fun k => by
    simp only [Z, Fin.val_castSucc, dif_neg k.2.ne', dif_neg (Fin.is_lt k.1).ne]
  -- the windows
  let W : Fin (N + 1) → Set ℝ := fun k => Icc (t k - δ) (t k + δ) ∩ Icc 0 1
  have hW0 : W 0 = Icc 0 δ := by
    show Icc (t 0 - δ) (t 0 + δ) ∩ Icc 0 1 = _
    rw [hz, Icc_inter_Icc]
    congr 1
    · exact max_eq_right (by linarith)
    · exact (min_eq_left (by linarith)).trans (zero_add δ)
  have hW1 : W (Fin.last N) = Icc (1 - δ) 1 := by
    show Icc (t (Fin.last N) - δ) (t (Fin.last N) + δ) ∩ Icc 0 1 = _
    rw [hl, Icc_inter_Icc]
    congr 1
    · exact max_eq_left (by linarith)
    · exact min_eq_right (by linarith)
  have hWm : ∀ k : {k : Fin N // 0 < (k : ℕ)}, W k.1.castSucc ⊆
      Icc (t k.1.castSucc - dg' k) (t k.1.castSucc + dg' k) := fun k =>
    inter_subset_left.trans (Icc_subset_Icc (by linarith [hδg k]) (by linarith [hδg k]))
  have hWu : ∀ k, UniqueDiffOn ℝ (W k) := fun k => by
    show UniqueDiffOn ℝ (Icc (t k - δ) (t k + δ) ∩ Icc 0 1)
    rw [Icc_inter_Icc]
    exact uniqueDiffOn_Icc (max_lt (lt_min (by linarith) (by linarith [(htI k).2]))
      (lt_min (by linarith [(htI k).1]) (by norm_num)))
  have hcases : ∀ k : Fin (N + 1), k = 0 ∨ k = Fin.last N ∨
      ∃ k' : {k : Fin N // 0 < (k : ℕ)}, k'.1.castSucc = k := fun k => by
    rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
    · exact .inl (Fin.ext h)
    rcases (Nat.lt_succ_iff.1 k.isLt).eq_or_lt with h' | h'
    · exact .inr (.inl (Fin.ext h'))
    · exact .inr (.inr ⟨⟨⟨k, h'⟩, h⟩, Fin.ext rfl⟩)
  have hmapR : ∀ u ∈ Icc (0 : ℝ) 1, MapsTo (fun q : ℝ × ℝ => (u, 1 - q.1, q.2))
      (Icc (1 - δ) 1 ×ˢ T) (Icc 0 1 ×ˢ (Icc 0 dr ×ˢ T)) := fun u hu q hq =>
    ⟨hu, ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
  have hcell₀ : cell first = .inr e₀ := by
    have hs : δ ∈ Ioc (0 : ℝ) dl := ⟨hδ, hδl⟩
    have h1 := hLm 0 ⟨le_rfl, zero_le_one⟩ δ hs 0 h0T
    rw [hLβ 0 m0 _ ⟨⟨hδ.le, hδl⟩, h0T⟩] at h1
    refine eq_of_mem_openCell ((ha.walk 0 m0).mem first δ ⟨?_, ?_⟩) (interior_subset h1)
    · rw [hfirst, hz]; exact hδ
    · linarith [hgap first, (htI first.castSucc).1]
  have hcell₁ : cell last = .inr e₁ := by
    have h1 := hRm 0 ⟨le_rfl, zero_le_one⟩ δ ⟨hδ, hδr⟩ 0 h0T
    rw [hRβ 0 m0 _ ⟨⟨hδ.le, hδr⟩, h0T⟩] at h1
    refine eq_of_mem_openCell ((ha.walk 0 m0).mem last (1 - δ) ⟨?_, ?_⟩) (interior_subset h1)
    · have := hgap last
      rw [hlast, hl] at this
      linarith
    · rw [hlast, hl]; linarith
  refine ⟨δ, κ₀, Z, hδ, fun k => by linarith [hgap k], hκ, fun s hs => hκ0 s ?_, fun k => ?_,
    fun k j hj q hq => ?_, fun k u hu => ?_, fun k u hu s hs => ?_, fun k u hu s hs => ?_,
    fun k u hu => ?_, fun k u hu s hs => ?_, fun k hk u hu r hr => ?_⟩
  · exact hs.imp (fun h => h.trans hδ₀') fun h => le_trans (by simp only [ε]; linarith) h
  · rcases hcases k with rfl | rfl | ⟨k', rfl⟩
    · rw [hZfirst, show Icc (t 0 - δ) (t 0 + δ) ∩ Icc 0 1 = Icc 0 δ from hW0]
      exact hL.mono (prod_mono_right (prod_mono_left (Icc_subset_Icc_right hδl)))
    · rw [hZlast,
        show Icc (t (Fin.last N) - δ) (t (Fin.last N) + δ) ∩ Icc 0 1 = Icc (1 - δ) 1 from hW1]
      exact hR.comp (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
        fun x hx => hmapR x.1 hx.1 hx.2
    · rw [hZmid]
      exact (hZsm k').mono (prod_mono_right (prod_mono_left (hWm k')))
  · rcases hcases k with rfl | rfl | ⟨k', rfl⟩
    · have hq' : q.1 ∈ Icc 0 δ := hW0.subset hq.1
      rw [hZfirst, hLβ j hj q ⟨⟨hq'.1, hq'.2.trans hδl⟩, hq.2⟩,
        squeezeMap_of_eq_zero (hκ0 _ (.inl (hq'.2.trans hδ₀')))]
    · have hq' : q.1 ∈ Icc (1 - δ) 1 := hW1.subset hq.1
      rw [hZlast, squeezeMap_of_eq_zero (hκ0 _ (.inr (by simp only [ε]; linarith [hq'.1])))]
      show R (j, 1 - q.1, q.2) = _
      rw [hRβ j hj (1 - q.1, q.2) ⟨⟨by linarith [hq'.2], by linarith [hq'.1]⟩, hq.2⟩]
      show a j (1 - (1 - q.1), q.2) = _
      rw [sub_sub_cancel]
    · rw [hZmid]
      exact hZβ k' j hj q ⟨hWm k' hq.1, hq.2⟩
  · rcases hcases k with rfl | rfl | ⟨k', rfl⟩
    · rw [hZfirst, hz]
      exact hL0 u hu 0 h0T
    · rw [hZlast, hl]
      show R (u, 1 - 1, 0) = _
      rw [sub_self, hR0 u hu 0 h0T, sub_zero]
    · rw [hZmid]
      exact hZ0 k' u hu
  · rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
    · obtain rfl : k = first := Fin.ext h
      rw [hfirst, hz, zero_add] at hs
      rw [hfirst, hZfirst, hcell₀]
      exact hLm u hu s ⟨hs.1, hs.2.trans hδl⟩ 0 h0T
    · rw [hZmid ⟨k, h⟩]
      exact hZr ⟨k, h⟩ u hu s ⟨hs.1, hs.2.trans (by linarith [hδg ⟨k, h⟩])⟩
  · rcases (show (k : ℕ) + 1 ≤ N from k.isLt).eq_or_lt with h | h
    · obtain rfl : k = last := Fin.ext (by simp [last]; omega)
      rw [hlast, hl] at hs
      rw [hlast, hZlast, hcell₁]
      exact hRm u hu _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ 0 h0T
    · let k' : {k : Fin N // 0 < (k : ℕ)} := ⟨⟨k + 1, h⟩, Nat.succ_pos _⟩
      have hk : k.succ = k'.1.castSucc := Fin.ext rfl
      rw [hk] at hs ⊢
      rw [hZmid k']
      have := hZl k' u hu s ⟨by linarith [hs.1, hδg k'], hs.2⟩
      simpa [k'] using this
  · rcases hcases k with rfl | rfl | ⟨k', rfl⟩
    · rw [hZfirst, show Icc (t 0 - δ) (t 0 + δ) ∩ Icc 0 1 = Icc 0 δ from hW0]
      exact (hLc u hu).mono (Icc_subset_Icc_right hδl)
    · rw [hZlast,
        show Icc (t (Fin.last N) - δ) (t (Fin.last N) + δ) ∩ Icc 0 1 = Icc (1 - δ) 1 from hW1]
      intro x hx x' hx' he
      have := hRc u hu (x₁ := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (x₂ := 1 - x') ⟨by linarith [hx'.2], by linarith [hx'.1]⟩ he
      linarith
    · rw [hZmid]
      exact (hZc k' u hu).mono (hWm k')
  · rcases hcases k with rfl | rfl | ⟨k', rfl⟩
    · have hs' : s ∈ Icc 0 δ := hW0.subset hs
      rw [hZfirst, show Icc (t 0 - δ) (t 0 + δ) ∩ Icc 0 1 = Icc 0 δ from hW0]
      exact injective_mfderivWithin_member hL hu (prod_mono_left (Icc_subset_Icc_right hδl))
        (((uniqueDiffOn_Icc hδ).prod hT) (s, 0) ⟨hs', h0T⟩) ⟨hs', h0T⟩
        (hLi u hu s ⟨hs'.1, hs'.2.trans hδl⟩ 0 h0T)
    · have hs' : s ∈ Icc (1 - δ) 1 := hW1.subset hs
      rw [hZlast,
        show Icc (t (Fin.last N) - δ) (t (Fin.last N) + δ) ∩ Icc 0 1 = Icc (1 - δ) 1 from hW1]
      exact injective_mfderivWithin_reflect (f := fun q => R (u, q))
        (hR.comp (contDiff_prodMk_right u).contMDiff.contMDiffOn fun q hq => ⟨hu, hq⟩)
        (J' := Icc (1 - δ) 1) (q := (s, 0))
        (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩) ⟨hs', h0T⟩
        (((uniqueDiffOn_Icc (by linarith)).prod hT) _ ⟨hs', h0T⟩)
        (hRi u hu _ ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ 0 h0T)
    · rw [hZmid]
      exact injective_mfderivWithin_member (hZsm k') hu (prod_mono_left (hWm k'))
        (((hWu _).prod hT) (s, 0) ⟨hs, h0T⟩) ⟨hs, h0T⟩ (hZi k' u hu s (hWm k' hs))
  · rcases hk with rfl | rfl
    · rw [hZfirst, show Icc (t 0 - δ) (t 0 + δ) ∩ Icc 0 1 = Icc 0 δ from hW0, hz]
      have h00 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
      refine ⟨hL0 u hu r hr, ?_, fun s hs hne => openCell_subset_interior (c := .inr e₀)
        (by simp) (hLm u hu s ⟨lt_of_le_of_ne hs.1 (Ne.symm hne), hs.2.trans hδl⟩ r hr)⟩
      exact injective_mfderivWithin_member hL hu (prod_mono_left (Icc_subset_Icc_right hδl))
        (((uniqueDiffOn_Icc hδ).prod hT) (0, r) ⟨h00, hr⟩) ⟨h00, hr⟩
        (hLi u hu 0 ⟨le_rfl, hdl.le⟩ r hr)
    · rw [hZlast, hl,
        show Icc (1 - δ) (1 + δ) ∩ Icc (0 : ℝ) 1 = Icc (1 - δ) 1 by rw [← hW1]; simp only [W, hl]]
      have h11 : (1 : ℝ) ∈ Icc (1 - δ) 1 := ⟨by linarith, le_rfl⟩
      refine ⟨?_, ?_, fun s hs hne => openCell_subset_interior (c := .inr e₁) (by simp)
        (hRm u hu (1 - s) ⟨sub_pos.2 (lt_of_le_of_ne hs.2 hne), by linarith [hs.1]⟩ r hr)⟩
      · show R (u, 1 - 1, r) = _
        rw [sub_self, hR0 u hu r hr, sub_zero]
      · refine injective_mfderivWithin_reflect (f := fun q => R (u, q))
          (hR.comp (contDiff_prodMk_right u).contMDiff.contMDiffOn fun q hq => ⟨hu, hq⟩)
          (J' := Icc (1 - δ) 1) (q := (1, r))
          (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩) ⟨h11, hr⟩
          (((uniqueDiffOn_Icc (by linarith)).prod hT) _ ⟨h11, hr⟩) ?_
        rw [show (1 : ℝ) - (1, r).1 = 0 from sub_self 1]
        exact hRi u hu 0 ⟨le_rfl, hdr.le⟩ r hr

end FurtherTheory.ColouredRelUnique
