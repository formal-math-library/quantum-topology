/-
Maps of four-manifolds which are standard over a cell.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LeftInverse
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Move
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumMoves

/-!
# Maps which are standard over a cell

A tube about a cell of a four-manifold `N` is a system of coordinates `(x, v)` in `ℝᵏ × ℝˡ`; the
cell is given by `v = 0`.  Let a map `f` to `N` be standard over the outer part of the cell, and let
the part of its source over the cell be a disc, cut out transversally by the normal coordinate and
placed in the standard way at its end.  Then `f` is homotopic, by a homotopy near the disc, to a map
that is standard over the whole cell.

## Main definitions

* `HandleCalculus.Gompf.IsCellTube`: a positive tube about a cell.
* `HandleCalculus.Gompf.IsDiscFibre`: the part over the cell is a disc.

## Main results

* `HandleCalculus.Gompf.IsDiscFibre.exists_standard`,
  `HandleCalculus.Gompf.IsDiscFibre.exists_isMoveOver`: the map is made standard.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open FurtherTheorems.StableTheory (FourOver)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {k l : ℕ}

/-- The model of a tube about a cell of dimension `k` with normal directions of dimension `l`. -/
abbrev CellModel (k l : ℕ) :=
  EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)

/-- A positive tube about a cell. -/
structure IsCellTube (N : ClosedFour) (φ : CellModel k l → N.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) (𝓡∂ 4) ∞ φ
  injective : Injective φ
  preserves : ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean l)).Preserves
    N.orientation φ

namespace IsCellTube

variable {φ : CellModel k l → N.carrier}

/-- The dimensions add up to four. -/
theorem add_eq (hφ : IsCellTube N φ) : k + l = 4 := by
  have h := ((hφ.isLocalDiffeomorph 0).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv.finrank_eq
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := h
  simpa using h1

/-- The range of a tube is open. -/
theorem isOpen_range (hφ : IsCellTube N φ) : IsOpen (range φ) :=
  hφ.isLocalDiffeomorph.isOpen_range

/-- The coordinates of a tube are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_invFun (hφ : IsCellTube N φ) (p : CellModel k l) :
    IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) ∞ (invFun φ) (φ p) :=
  Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hφ.isLocalDiffeomorph p)
    ((Diffeomorph.refl ((𝓡 k).prod (𝓡 l)) (CellModel k l) ∞).isLocalDiffeomorph p)
    (Eventually.of_forall (leftInverse_invFun hφ.injective))

/-- The coordinates of a tube are continuous. -/
theorem continuousOn_invFun (hφ : IsCellTube N φ) : ContinuousOn (invFun φ) (range φ) := by
  rintro _ ⟨p, rfl⟩
  exact (hφ.isLocalDiffeomorphAt_invFun p).contMDiffAt.continuousAt.continuousWithinAt

end IsCellTube

/-- The part of `M` over the cell of the tube `φ` is the disc `σ`: the map `f` is smooth near it,
its normal coordinate is regular there, and `σ` is an injective immersion of `ℝᵏ` onto this part
which is the standard one at its end. -/
structure IsDiscFibre (f : M.carrier → N.carrier) (φ : CellModel k l → N.carrier)
    (σ : EuclideanSpace ℝ (Fin k) → M.carrier) : Prop where
  contMDiff : ContMDiff (𝓡 k) (𝓡∂ 4) ∞ σ
  injective : Injective σ
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡 k) (𝓡∂ 4) σ x)
  range_eq : range σ = f ⁻¹' (φ '' {p | p.2 = 0})
  contMDiffAt : ∀ x, ∀ᶠ y in 𝓝 (σ x), ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y
  surjective_mfderiv : ∀ x,
    Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (f y)).2) (σ x))
  exists_eq : ∃ R, ∀ x, R ≤ ‖x‖ → f (σ x) = φ (x, 0)

/-- An admissible manifold over `N` stays so if its map is changed by a homotopy. -/
theorem IsAdmissible.of_homotopic {A : FourOver N.carrier} (hA : IsAdmissible A)
    {g : C(A.space.carrier, N.carrier)} (h : A.map.Homotopic g) : IsAdmissible ⟨A.space, g⟩ :=
  ⟨hA.connectedSpace, fun γ ⟨y, hy⟩ => hA.injectiveOnLoops γ ⟨y, (h.comp (.refl γ)).trans hy⟩,
    hA.surjectiveOnPaths.of_homotopic h, hA.not_turnBounds⟩

/-- A homotopy over `W` is a change over `W`. -/
theorem isMoveOver_of_homotopic {A : FourOver N.carrier} {W : Set N.carrier}
    {g : C(A.space.carrier, N.carrier)} (h : A.map.Homotopic g)
    (hW : ∀ y, g y ≠ A.map y → A.map y ∈ W ∧ g y ∈ W) : IsMoveOver W A ⟨A.space, g⟩ := by
  have h1 : ∀ y, A.map y ∉ W → g y = A.map y := fun y hy => by_contra fun h => hy (hW y h).1
  refine ⟨⟨0, BordismB.Equiv.refl _⟩, ⟨id, ⟨fun y hy => ?_, injOn_id _, fun y hy => ⟨y, ?_, rfl⟩⟩,
    fun y hy => ⟨(Diffeomorph.refl (𝓡∂ 4) A.space.carrier ∞).isLocalDiffeomorph y,
      A.space.orientation.preservesAt_id y, h1 y hy⟩⟩, fun hA => hA.of_homotopic h⟩
  · show g y ∉ W
    rwa [h1 y hy]
  · show A.map y ∉ W
    have h2 : g y = A.map y := by_contra fun h => hy (hW y h).2
    rwa [← h2]

namespace IsDiscFibre

variable {f : C(M.carrier, N.carrier)} {φ : CellModel k l → N.carrier}
  {σ : EuclideanSpace ℝ (Fin k) → M.carrier} {r : ℝ}

/-- The points of the disc lie over the cell. -/
theorem apply_eq (h : IsDiscFibre f φ σ) (hφ : IsCellTube N φ) (x : EuclideanSpace ℝ (Fin k)) :
    f (σ x) ∈ range φ ∧ (invFun φ (f (σ x))).2 = 0 := by
  obtain ⟨p, hp, he⟩ := h.range_eq.subset (mem_range_self x)
  rw [← he, leftInverse_invFun hφ.injective p]
  exact ⟨mem_range_self p, hp⟩

/-- The normal coordinate is smooth near the disc. -/
theorem contMDiffAt_normal (h : IsDiscFibre f φ σ) (hφ : IsCellTube N φ)
    (x : EuclideanSpace ℝ (Fin k)) : ∀ᶠ y in 𝓝 (σ x),
      ContMDiffAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) ∞ (fun y => invFun φ (f y)) y := by
  filter_upwards [h.contMDiffAt x,
    f.continuous.continuousAt.preimage_mem_nhds (hφ.isOpen_range.mem_nhds (h.apply_eq hφ x).1)]
    with y hy ⟨p, hp⟩
  have h1 := (hφ.isLocalDiffeomorphAt_invFun p).contMDiffAt
  rw [hp] at h1
  exact h1.comp y hy

/-- A left inverse of the disc and the normal coordinate together are coordinates. -/
theorem bijective_mfderiv (h : IsDiscFibre f φ σ) (hφ : IsCellTube N φ)
    {a : M.carrier → EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin k)}
    (ha : MDifferentiableAt (𝓡∂ 4) (𝓡 k) a (σ x)) (hx : a ∘ σ =ᶠ[𝓝 x] id) :
    Bijective (mfderiv (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) (fun y => (a y, (invFun φ (f y)).2)) (σ x)) := by
  have hb : MDifferentiableAt (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (f y)).2) (σ x) :=
    (contMDiffAt_snd.comp _ (h.contMDiffAt_normal hφ x).self_of_nhds).mdifferentiableAt (by simp)
  have hσ : MDifferentiableAt (𝓡 k) (𝓡∂ 4) σ x := h.contMDiff.mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡 k) (𝓡∂ 4) σ x).toLinearMap
  let B : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) :=
    (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (f y)).2) (σ x)).toLinearMap
  have hBD : B ∘ₗ D = 0 := by
    have h1 := mfderiv_comp x hb hσ
    have h2 : (fun y => (invFun φ (f y)).2) ∘ σ = fun _ => 0 := funext fun x => (h.apply_eq hφ x).2
    rw [h2, mfderiv_const] at h1
    exact LinearMap.ext fun u => (DFunLike.congr_fun h1 u).symm
  have hker : LinearMap.range D = LinearMap.ker B := by
    refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.2 hBD) ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker B
    rw [LinearMap.range_eq_top.2 (show Surjective B from h.surjective_mfderiv x),
      finrank_top] at h1
    have h2 := LinearMap.finrank_range_of_inj (f := D) (h.injective_mfderiv x)
    have h3 := hφ.add_eq
    rw [h2]
    simp only [finrank_euclideanSpace_fin] at h1 ⊢
    omega
  have hw : ∀ w : EuclideanSpace ℝ (Fin 4), B w = 0 → ∃ u, D u = w := fun w hw =>
    LinearMap.mem_range.1 (hker ▸ LinearMap.mem_ker.2 hw)
  have hinj : Injective (mfderiv (𝓡∂ 4) ((𝓡 k).prod (𝓡 l))
      (fun y => (a y, (invFun φ (f y)).2)) (σ x)) := by
    refine (injective_iff_map_eq_zero _).2 fun w h0 => ?_
    rw [mfderiv_prodMk ha hb] at h0
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
    obtain ⟨u, rfl⟩ := hw w h2
    have h3 := DFunLike.congr_fun (mfderiv_comp x ha hσ) u
    rw [hx.mfderiv_eq, mfderiv_id] at h3
    have h4 : u = 0 := h3.trans h1
    rw [h4]
    exact map_zero D
  refine ⟨hinj, ?_⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) := by
    simp [hφ.add_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (mfderiv (𝓡∂ 4)
    ((𝓡 k).prod (𝓡 l)) (fun y => (a y, (invFun φ (f y)).2)) (σ x)).toLinearMap) hd).1 hinj

/-- Where the map is standard at the end of the cell the disc is so. -/
theorem norm_lt (h : IsDiscFibre f φ σ) (hφ : IsCellTube N φ)
    (hs : IsStandardOver f (φ '' {p | r ≤ ‖p.1‖ ∧ p.2 = 0})) {R : ℝ} (hR1 : r ≤ R)
    (hR : ∀ x, R ≤ ‖x‖ → f (σ x) = φ (x, 0)) {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ < R) :
    ‖(invFun φ (f (σ x))).1‖ < R := by
  by_contra! hc
  obtain ⟨⟨p, hp⟩, h0⟩ := h.apply_eq hφ x
  rw [← hp, leftInverse_invFun hφ.injective p] at hc h0
  obtain ⟨y, v⟩ := p
  obtain rfl : v = 0 := h0
  have hy : f (σ y) = f (σ x) := (hR y hc).trans hp
  have hm : f (σ x) ∈ φ '' {p | r ≤ ‖p.1‖ ∧ p.2 = 0} := ⟨_, ⟨hR1.trans hc, rfl⟩, hp⟩
  exact hx.not_ge (h.injective (hs.injOn (show f (σ y) ∈ _ from hy ▸ hm) hm hy) ▸ hc)

/-- **A map is made standard over a cell over which there is a disc.** -/
theorem exists_standard (h : IsDiscFibre f φ σ) (hφ : IsCellTube N φ) (hk : 0 < k)
    (hs : IsStandardOver f (φ '' {p | r ≤ ‖p.1‖ ∧ p.2 = 0})) :
    ∃ (g : C(M.carrier, N.carrier)) (K : Set N.carrier), IsCompact K ∧ K ⊆ range φ ∧
      f.Homotopic g ∧ (∀ y, g y ≠ f y → f y ∈ K ∧ g y ∈ K) ∧
      IsStandardOver g (φ '' {p | p.2 = 0}) := by
  obtain ⟨R, hR0, hR1, hR⟩ : ∃ R, 0 ≤ R ∧ r ≤ R ∧ ∀ x, R ≤ ‖x‖ → f (σ x) = φ (x, 0) :=
    let ⟨R, hR⟩ := h.exists_eq
    ⟨max |r| R, le_max_of_le_left (abs_nonneg r), le_max_of_le_left (le_abs_self r),
      fun x hx => hR x ((le_max_right _ _).trans hx)⟩
  set P : M.carrier → CellModel k l := fun y => invFun φ (f y) with hP
  have hφP : ∀ y, f y ∈ range φ → φ (P y) = f y := fun y hy => invFun_eq hy
  have hPσ : ∀ x, R ≤ ‖x‖ → P (σ x) = (x, 0) := fun x hx => by
    simp only [hP, hR x hx, leftInverse_invFun hφ.injective _]
  have hV : IsOpen (f ⁻¹' range φ) := hφ.isOpen_range.preimage f.continuous
  have hPc : ContinuousOn P (f ⁻¹' range φ) :=
    hφ.continuousOn_invFun.comp f.continuous.continuousOn fun y hy => hy
  -- a left inverse of the disc
  obtain ⟨Ψ, hΨ, hΨσ⟩ := exists_contMDiff_leftInverse (I := 𝓡∂ 4) (σ := σ)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) (R + 2))
    (fun x _ => Eventually.of_forall fun y => h.contMDiff y) h.injective.injOn
    fun x _ => h.injective_mfderiv x
  -- a cut-off function
  set O : Set M.carrier := f ⁻¹' range φ ∩ P ⁻¹' {p | p.2 ≠ 0 ∨ ‖p.1‖ < R + 2} with hO
  have hOo : IsOpen O := hPc.isOpen_inter_preimage hV
    ((isOpen_ne_fun continuous_snd continuous_const).union
      (isOpen_lt continuous_fst.norm continuous_const))
  have hKO : Disjoint Oᶜ (σ '' closedBall 0 (R + 1)) := by
    rw [disjoint_compl_left_iff_subset]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(h.apply_eq hφ x).1, .inr ?_⟩
    rcases lt_or_ge ‖x‖ R with hxR | hxR
    · exact (h.norm_lt hφ hs hR1 hR hxR).trans (by linarith)
    · rw [hPσ x hxR]
      exact (mem_closedBall_zero_iff.1 hx).trans_lt (by linarith)
  obtain ⟨β, hβ0, hβ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡∂ 4)
    hOo.isClosed_compl (((isCompact_closedBall _ _).image h.contMDiff.continuous).isClosed) hKO
  have hβ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ β := ContMDiffMap.contMDiff β
  have hβ0' : ∀ y ∉ O, ∀ᶠ z in 𝓝 y, β z = 0 := fun y hy =>
    hβ0.filter_mono (nhds_le_nhdsSet hy)
  -- the homotopy
  classical
  let Q : ℝ × M.carrier → CellModel k l := fun p =>
    ((P p.2).1 + (p.1 * β p.2) • (Ψ p.2 - (P p.2).1), (P p.2).2)
  let G : ℝ × M.carrier → N.carrier := fun p => if f p.2 ∈ range φ then φ (Q p) else f p.2
  have hG : ∀ s y, s * β y = 0 → G (s, y) = f y := fun s y hs => by
    by_cases hy : f y ∈ range φ
    · simp only [G, Q, if_pos hy, hs, zero_smul, add_zero]
      exact hφP y hy
    · exact if_neg hy
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun ⟨s, y⟩ => by
    by_cases hy : f y ∈ range φ
    · have h1 : ∀ᶠ p : ℝ × M.carrier in 𝓝 (s, y), φ (Q p) = G p :=
        eventually_of_mem ((hV.preimage continuous_snd).mem_nhds hy) fun p hp => (if_pos hp).symm
      have h2 : ContinuousAt (fun p : ℝ × M.carrier => P p.2) (s, y) :=
        ContinuousAt.comp (f := Prod.snd) (x := (s, y)) (hPc.continuousAt (hV.mem_nhds hy))
          continuousAt_snd
      have h3 : ContinuousAt Q (s, y) := (h2.fst.add (ContinuousAt.smul
        (continuousAt_fst.mul (hβ.continuous.continuousAt.comp continuousAt_snd))
        ((hΨ.continuous.continuousAt.comp continuousAt_snd).sub h2.fst))).prodMk h2.snd
      exact (hφ.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp h3).congr h1
    · refine (f.continuous.continuousAt.comp continuousAt_snd).congr ?_
      filter_upwards [continuousAt_snd.eventually (hβ0' y fun hc => hy hc.1)] with p hp
      exact (hG p.1 p.2 (by rw [hp, mul_zero])).symm
  let g : C(M.carrier, N.carrier) := ⟨fun y => G (1, y), by fun_prop⟩
  have hgβ : ∀ y, g y ≠ f y → y ∈ tsupport β := fun y hy =>
    subset_tsupport _ fun h0 => hy (hG 1 y (by rw [h0, mul_zero]))
  have hSO : tsupport β ⊆ O := fun y hy => by_contra fun hc =>
    (mem_closure_iff_frequently.1 hy) ((hβ0' y hc).mono fun z hz => by simpa using hz)
  have hS : IsCompact (tsupport β) := (isClosed_tsupport _).isCompact
  -- the new map on the disc
  have hQσ : ∀ x, (Q (1, σ x)).1 = x := fun x => by
    show (P (σ x)).1 + (1 * β (σ x)) • (Ψ (σ x) - (P (σ x)).1) = x
    by_cases hxR : ‖x‖ ≤ R + 1
    · rw [hβ1.self_of_nhdsSet _ ⟨x, mem_closedBall_zero_iff.2 hxR, rfl⟩,
        hΨσ x (mem_closedBall_zero_iff.2 (by linarith)), one_mul, one_smul, add_sub_cancel]
    · rw [hPσ x (by linarith)]
      by_cases hx : ‖x‖ ≤ R + 2
      · rw [hΨσ x (mem_closedBall_zero_iff.2 hx), sub_self, smul_zero, add_zero]
      · have h0 : β (σ x) = 0 := (hβ0' _ fun hc => by
          have := hc.2
          rw [mem_preimage, hPσ x (by linarith)] at this
          exact this.elim (fun h => h rfl) fun h => by
            linarith [show ‖x‖ < R + 2 from h]).self_of_nhds
        rw [h0, mul_zero, zero_smul, add_zero]
  have hgσ : ∀ x, g (σ x) = φ (x, 0) := fun x => by
    obtain ⟨h1, h2⟩ := h.apply_eq hφ x
    show G (1, σ x) = _
    rw [show G (1, σ x) = φ (Q (1, σ x)) from if_pos h1]
    exact congrArg φ (Prod.ext (hQσ x) h2)
  have hgQ : ∀ x, φ ∘ (fun y => Q (1, y)) =ᶠ[𝓝 (σ x)] g := fun x =>
    eventually_of_mem (hV.mem_nhds (h.apply_eq hφ x).1) fun y hy => (if_pos hy).symm
  have hgd : ∀ x, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (σ x) := fun x => by
    have h1 : ∀ᶠ y in 𝓝 (σ x),
        ContMDiffAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) ∞ (fun y => Q (1, y)) y := by
      filter_upwards [h.contMDiffAt_normal hφ x] with y hy
      have h1 : ContMDiffAt (𝓡∂ 4) (𝓡 k) ∞ (fun y => (P y).1) y := contMDiffAt_fst.comp y hy
      have h2 : ContMDiffAt (𝓡∂ 4) (𝓡 l) ∞ (fun y => (P y).2) y := contMDiffAt_snd.comp y hy
      exact (h1.add ((contMDiffAt_const.mul hβ.contMDiffAt).smul (hΨ.contMDiffAt.sub h1))).prodMk h2
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (HandleCalculus.Wall.isInteriorPoint _) h1 ?_) (hφ.isLocalDiffeomorph _)) (hgQ x)
    exact h.bijective_mfderiv hφ
      ((contMDiffAt_fst.comp _ h1.self_of_nhds).mdifferentiableAt (by simp))
      (Eventually.of_forall hQσ)
  have hgp : ∀ x, M.orientation.PreservesAt N.orientation g (σ x) := by
    have ho : IsOpen {x | M.orientation.PreservesAt N.orientation g (σ x)} :=
      isOpen_iff_mem_nhds.2 fun x hx => h.contMDiff.continuous.continuousAt.eventually
        (Manifold.Orientation.PreservesAt.eventually hx ((hgd x).contMDiffAt.of_le (by simp)))
    have hc : IsClosed {x | M.orientation.PreservesAt N.orientation g (σ x)} :=
      isClosed_of_closure_subset fun x hx =>
        Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) (hgd x)
          (closure_mono (image_subset_iff.2 fun _ h => h)
            (image_closure_subset_closure_image h.contMDiff.continuous ⟨x, hx, rfl⟩))
    have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hk)
    obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin k)) (show 0 ≤ R + 2 by linarith)
    refine fun y => (IsClopen.eq_univ ⟨hc, ho⟩ ⟨x, ?_⟩).superset (mem_univ y)
    have h1 : σ x ∉ O := fun hc => by
      have := hc.2
      rw [mem_preimage, hPσ x (by linarith)] at this
      exact this.elim (fun h => h rfl) fun h => (hx ▸ h : ‖x‖ < ‖x‖).false
    refine (hs.preservesAt (p := σ x) ⟨(x, 0), ⟨by linarith, rfl⟩, ?_⟩).congr_of_eventuallyEq
      ((hβ0' _ h1).mono fun y hy => (hG 1 y (by rw [hy, mul_zero])).symm)
    exact (hR x (by linarith)).symm
  refine ⟨g, f '' tsupport β ∪ g '' tsupport β, (hS.image f.continuous).union
    (hS.image g.continuous), ?_, ⟨⟨⟨fun p => G (p.1, p.2), by fun_prop⟩,
      fun y => hG _ y (by simp), fun y => by simp [g]⟩⟩,
    fun y hy => ⟨.inl ⟨y, hgβ y hy, rfl⟩, .inr ⟨y, hgβ y hy, rfl⟩⟩, ?_⟩
  · rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact (hSO hy).1
    · exact ⟨Q (1, y), (if_pos (hSO hy).1).symm⟩
  · rintro _ ⟨⟨x, v⟩, hv, rfl⟩
    obtain rfl : v = 0 := hv
    refine ⟨σ x, Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 (hgσ x)), hgd x, hgp x⟩
    have hyV : f y ∈ range φ := by_contra fun hc =>
      hc ((if_neg hc : G (1, y) = f y).symm.trans hy ▸ mem_range_self _)
    have h1 : Q (1, y) = (x, 0) := hφ.injective ((if_pos hyV : G (1, y) = _).symm.trans hy)
    obtain ⟨x', rfl⟩ := h.range_eq.superset
      (show f y ∈ φ '' {p | p.2 = 0} from ⟨P y, (Prod.ext_iff.1 h1).2, hφP y hyV⟩)
    exact congrArg σ ((hQσ x').symm.trans (congrArg Prod.fst h1))

/-- **A four-manifold over `N` is made standard over a cell** over which there is a disc. -/
theorem exists_isMoveOver {A : FourOver N.carrier} {σ : EuclideanSpace ℝ (Fin k) → A.space.carrier}
    (h : IsDiscFibre A.map φ σ) (hφ : IsCellTube N φ) (hk : 0 < k)
    (hs : IsStandardOver A.map (φ '' {p | r ≤ ‖p.1‖ ∧ p.2 = 0})) :
    ∃ (B : FourOver N.carrier) (K : Set N.carrier), IsCompact K ∧ K ⊆ range φ ∧ IsMoveOver K A B ∧
      IsStandardOver B.map (φ '' {p | p.2 = 0}) := by
  obtain ⟨g, K, hK, hKφ, hg, hgK, hgs⟩ := h.exists_standard hφ hk hs
  exact ⟨⟨A.space, g⟩, K, hK, hKφ, isMoveOver_of_homotopic hg hgK, hgs⟩

end IsDiscFibre

end HandleCalculus.Gompf
