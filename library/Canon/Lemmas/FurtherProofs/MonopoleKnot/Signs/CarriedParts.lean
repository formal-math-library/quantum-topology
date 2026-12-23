/-
Isomorphisms which act on both summands of a sum of two bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumPieces

/-!
# Isomorphisms of sums of bundles

Let the sections of a sum of two bundles be carried along a map, and the fibres part by part.  Then
the sections of both summands are carried along.

## Main results

* `FurtherProofs.InstantonKnot.IsCarriedAlong.exists_parts`: **the sections of both summands**.
* `FurtherProofs.InstantonKnot.IsCarriedAlong.mapJets_comm`,
  `FurtherProofs.InstantonKnot.IsCarriedAlong.compLpL_comm`: parallel maps which commute with
  those of the fibres.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An isomorphism of direct sums which maps each summand to a summand. -/
private theorem exists_eq_prod {E₁ E₂ G₁ G₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (e : (E₁ × E₂) ≃L[ℝ] G₁ × G₂)
    (h₁ : ∀ x, x.1 = 0 → (e x).1 = 0) (h₂ : ∀ x, x.2 = 0 → (e x).2 = 0) :
    ∃ (e₁ : E₁ ≃L[ℝ] G₁) (e₂ : E₂ ≃L[ℝ] G₂), ∀ x, e x = (e₁ x.1, e₂ x.2) := by
  have h3 (x : E₁ × E₂) : e x = ((e (x.1, 0)).1, (e (0, x.2)).2) := by
    have h4 : x = (x.1, 0) + (0, x.2) := by simp
    have h5 := congrArg e h4
    rw [map_add] at h5
    rw [h5]
    exact Prod.ext (by simp [h₁ (0, x.2) rfl]) (by simp [h₂ (x.1, 0) rfl])
  have h6 (y : G₁ × G₂) : (y.1 = 0 → (e.symm y).1 = 0) ∧ (y.2 = 0 → (e.symm y).2 = 0) := by
    have h7 := h3 (e.symm y)
    rw [e.apply_symm_apply] at h7
    constructor <;> intro hy
    · have h8 : e ((e.symm y).1, 0) = 0 := by
        rw [h3]
        exact Prod.ext ((congrArg Prod.fst h7).symm.trans hy) (h₂ (0, 0) rfl)
      exact congrArg Prod.fst ((map_eq_zero_iff e e.injective).1 h8)
    · have h8 : e (0, (e.symm y).2) = 0 := by
        rw [h3]
        exact Prod.ext (h₁ (0, 0) rfl) ((congrArg Prod.snd h7).symm.trans hy)
      exact congrArg Prod.snd ((map_eq_zero_iff e e.injective).1 h8)
  refine ⟨.equivOfInverse (.fst ℝ G₁ G₂ ∘L e.toContinuousLinearMap ∘L .inl ℝ E₁ E₂)
    (.fst ℝ E₁ E₂ ∘L e.symm.toContinuousLinearMap ∘L .inl ℝ G₁ G₂) (fun u => ?_) fun v => ?_,
    .equivOfInverse (.snd ℝ G₁ G₂ ∘L e.toContinuousLinearMap ∘L .inr ℝ E₁ E₂)
    (.snd ℝ E₁ E₂ ∘L e.symm.toContinuousLinearMap ∘L .inr ℝ G₁ G₂) (fun u => ?_) fun v => ?_, h3⟩
  · have h7 : e (u, 0) = ((e (u, 0)).1, 0) := Prod.ext rfl (h₂ _ rfl)
    exact congrArg Prod.fst (e.symm_apply_eq.2 h7.symm)
  · have h7 : e.symm (v, 0) = ((e.symm (v, 0)).1, 0) := Prod.ext rfl ((h6 _).2 rfl)
    exact congrArg Prod.fst (e.symm_apply_eq.1 h7).symm
  · have h7 : e (0, u) = (0, (e (0, u)).2) := Prod.ext (h₁ _ rfl) rfl
    exact congrArg Prod.snd (e.symm_apply_eq.2 h7.symm)
  · have h7 : e.symm (0, v) = (0, (e.symm (0, v)).2) := Prod.ext ((h6 _).1 rfl) rfl
    exact congrArg Prod.snd (e.symm_apply_eq.1 h7).symm

section Lp

variable {X X₁ W W' : Type*} [MeasurableSpace X] {μ : Measure X} [MeasurableSpace X₁]
  {μ₁ : Measure X₁} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {φ : X₁ → X} {B : X₁ → W →L[ℝ] W} {B' : X₁ → W' →L[ℝ] W'}
  (hφ : Tendsto φ (ae μ₁) (ae μ))
include hφ

/-- The parts of a pair of functions which is carried along. -/
private theorem lpProd_carried {f : Lp (WithLp 2 (W × W')) 2 μ} {g : Lp (WithLp 2 (W × W')) 2 μ₁}
    (h : g =ᵐ[μ₁] fun x => toLp 2 (B x (f (φ x)).fst, B' x (f (φ x)).snd)) :
    (lpProd W W' μ₁ g).1 =ᵐ[μ₁] (fun x => B x ((lpProd W W' μ f).1 (φ x))) ∧
      (lpProd W W' μ₁ g).2 =ᵐ[μ₁] fun x => B' x ((lpProd W W' μ f).2 (φ x)) := by
  constructor
  · filter_upwards [(fstL 2 ℝ W W').coeFn_compLpL (p := 2) g, h,
      hφ ((fstL 2 ℝ W W').coeFn_compLpL (p := 2) f)] with x h1 h2 h3
    refine h1.trans ?_
    rw [h2]
    exact congrArg (B x) (Eq.symm h3)
  · filter_upwards [(sndL 2 ℝ W W').coeFn_compLpL (p := 2) g, h,
      hφ ((sndL 2 ℝ W W').coeFn_compLpL (p := 2) f)] with x h1 h2 h3
    refine h1.trans ?_
    rw [h2]
    exact congrArg (B' x) (Eq.symm h3)

/-- An isomorphism which carries the values of both summands along. -/
private theorem exists_parts_of_values {E G E₁ E₂ G₁ G₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] {a : E ≃L[ℝ] G}
    {p : E ≃L[ℝ] E₁ × E₂} {q : G ≃L[ℝ] G₁ × G₂} {w : E₁ →L[ℝ] Lp W 2 μ} {w' : E₂ →L[ℝ] Lp W' 2 μ}
    {v : G₁ →L[ℝ] Lp W 2 μ₁} {v' : G₂ →L[ℝ] Lp W' 2 μ₁} (hv : Function.Injective v)
    (hv' : Function.Injective v') (h : ∀ u, v (q (a u)).1 =ᵐ[μ₁] (fun y => B y (w (p u).1 (φ y))) ∧
      v' (q (a u)).2 =ᵐ[μ₁] fun y => B' y (w' (p u).2 (φ y))) :
    ∃ (a₁ : E₁ ≃L[ℝ] G₁) (a₂ : E₂ ≃L[ℝ] G₂), (∀ u, v (a₁ u) =ᵐ[μ₁] fun y => B y (w u (φ y))) ∧
      (∀ u, v' (a₂ u) =ᵐ[μ₁] fun y => B' y (w' u (φ y))) ∧
        ∀ u, q (a u) = (a₁ (p u).1, a₂ (p u).2) := by
  have h0 (x) : v (p.symm.trans (a.trans q) x).1 =ᵐ[μ₁] (fun y => B y (w x.1 (φ y))) ∧
      v' (p.symm.trans (a.trans q) x).2 =ᵐ[μ₁] fun y => B' y (w' x.2 (φ y)) := by
    have h1 := h (p.symm x)
    rwa [p.apply_symm_apply] at h1
  have h1 (x) (hx : x.1 = 0) : (p.symm.trans (a.trans q) x).1 = 0 := hv <| Lp.ext <| by
    rw [map_zero]
    filter_upwards [(h0 x).1, hφ (Lp.coeFn_zero W 2 μ), Lp.coeFn_zero W 2 μ₁] with y h4 h5 h6
    rw [h4, hx, h6, map_zero]
    exact (congrArg (B y) h5).trans (map_zero _)
  have h2 (x) (hx : x.2 = 0) : (p.symm.trans (a.trans q) x).2 = 0 := hv' <| Lp.ext <| by
    rw [map_zero]
    filter_upwards [(h0 x).2, hφ (Lp.coeFn_zero W' 2 μ), Lp.coeFn_zero W' 2 μ₁] with y h4 h5 h6
    rw [h4, hx, h6, map_zero]
    exact (congrArg (B' y) h5).trans (map_zero _)
  obtain ⟨a₁, a₂, h5⟩ := exists_eq_prod _ h1 h2
  refine ⟨a₁, a₂, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · have h6 := (h0 (u, 0)).1
    rwa [h5] at h6
  · have h6 := (h0 (0, u)).2
    rwa [h5] at h6
  · exact (congrArg (fun u => q (a u)) (p.symm_apply_apply u)).symm.trans (h5 _)

end Lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [MeasurableSpace M₁] [BorelSpace M₁] {T₁ : MetricFrame I₁ M₁ n}
  {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {W W' : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F₁ : MetricBundle T₁ V}
  {F₁' : MetricBundle T₁ V'} {φ : M₁ → M}

namespace IsCarriedAlong

section Parallel

variable {a : F.jets ≃L[ℝ] F₁.jets} {b : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T₁.volume}
  {A : M₁ → V →L[ℝ] V} {B : M₁ → W →L[ℝ] W} (h : IsCarriedAlong a b φ A B)
include h

/-- Maps of the values which commute with those of the fibres. -/
theorem compLpL_comm {K : W →L[ℝ] W} (hB : ∀ x w, B x (K w) = K (B x w))
    (f : Lp W 2 T.volume) : b (K.compLpL 2 T.volume f) = K.compLpL 2 T₁.volume (b f) := by
  refine Lp.ext ?_
  filter_upwards [h.apply_eq (K.compLpL 2 T.volume f), h.tendsto_ae (K.coeFn_compLpL f),
    K.coeFn_compLpL (p := 2) (b f), h.apply_eq f] with x h1 h2 h3 h4
  rw [h1, h3, h4, ← hB]
  exact congrArg (B x) h2

/-- Parallel maps which commute with those of the fibres. -/
theorem mapJets_comm [BoundarylessManifold I₁ M₁] [SigmaCompactSpace M₁] [T2Space M₁]
    {L : V →ₗ[ℝ] V} (hL : IsParallel F F L) (hL₁ : IsParallel F₁ F₁ L)
    (hA : ∀ x v, A x (L v) = L (A x v)) (u : F.jets) :
    a (MetricBundle.mapJets hL u) = MetricBundle.mapJets hL₁ (a u) := by
  refine F₁.injective_jetValue (Lp.ext ?_)
  filter_upwards [h.jetValue_eq (MetricBundle.mapJets hL u),
    h.tendsto_ae (MetricBundle.coeFn_jetValue_mapJets hL u),
    MetricBundle.coeFn_jetValue_mapJets hL₁ (a u), h.jetValue_eq u] with x h1 h2 h3 h4
  rw [h1, h3, h4]
  exact (congrArg (A x) h2).trans (hA x _)

end Parallel

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I₁ M₁]
  [SigmaCompactSpace M₁] [T2Space M₁] {a : (F.prod F').jets ≃L[ℝ] (F₁.prod F₁').jets}
  {b : Lp (WithLp 2 (W × W')) 2 T.volume ≃L[ℝ] Lp (WithLp 2 (W × W')) 2 T₁.volume}
  {C : M₁ → WithLp 2 (V × V') →L[ℝ] WithLp 2 (V × V')}
  {D : M₁ → WithLp 2 (W × W') →L[ℝ] WithLp 2 (W × W')}
  {A : M₁ → V →L[ℝ] V} {A' : M₁ → V' →L[ℝ] V'} {B : M₁ → W →L[ℝ] W} {B' : M₁ → W' →L[ℝ] W'}

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] in
/-- The values of the parts of a pair of sections. -/
private theorem jetValue_prodJets (u : (F.prod F').jets) :
    (F.jetValue (MetricBundle.prodJets F F' u).1, F'.jetValue (MetricBundle.prodJets F F' u).2) =
      lpProd V V' T.volume ((F.prod F').jetValue u) :=
  Prod.ext (MetricBundle.jetValue_mapJets isParallel_fstL u)
    (MetricBundle.jetValue_mapJets isParallel_sndL u)

/-- **The sections of both summands** are carried along. -/
theorem exists_parts (h : IsCarriedAlong a b φ C D)
    (hC : ∀ x p, C x p = toLp 2 (A x p.fst, A' x p.snd))
    (hD : ∀ x p, D x p = toLp 2 (B x p.fst, B' x p.snd)) :
    ∃ (a₁ : F.jets ≃L[ℝ] F₁.jets) (b₁ : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T₁.volume)
      (a₂ : F'.jets ≃L[ℝ] F₁'.jets) (b₂ : Lp W' 2 T.volume ≃L[ℝ] Lp W' 2 T₁.volume),
      IsCarriedAlong a₁ b₁ φ A B ∧ IsCarriedAlong a₂ b₂ φ A' B' ∧
      (∀ u, MetricBundle.prodJets F₁ F₁' (a u) =
        (a₁ (MetricBundle.prodJets F F' u).1, a₂ (MetricBundle.prodJets F F' u).2)) ∧
      ∀ f, lpProd W W' T₁.volume (b f) =
        (b₁ (lpProd W W' T.volume f).1, b₂ (lpProd W W' T.volume f).2) := by
  have h0 (u) := lpProd_carried h.tendsto_ae
    ((h.jetValue_eq u).trans (.of_forall fun x => hC x _))
  simp only [← jetValue_prodJets] at h0
  have h1 := exists_parts_of_values (a := a) (p := MetricBundle.prodJets F F')
    (q := MetricBundle.prodJets F₁ F₁') (v := F₁.jetValue) (v' := F₁'.jetValue) (w := F.jetValue)
    (w' := F'.jetValue) (B := A) (B' := A') h.tendsto_ae F₁.injective_jetValue
    F₁'.injective_jetValue h0
  obtain ⟨a₁, a₂, h1, h2, h3⟩ := h1
  have h4 (f) := lpProd_carried h.tendsto_ae ((h.apply_eq f).trans (.of_forall fun x => hD x _))
  have h5 := exists_parts_of_values (a := b) (p := lpProd W W' T.volume)
    (q := lpProd W W' T₁.volume) (v := .id ℝ (Lp W 2 T₁.volume)) (v' := .id ℝ (Lp W' 2 T₁.volume))
    (w := .id ℝ (Lp W 2 T.volume)) (w' := .id ℝ (Lp W' 2 T.volume)) (B := B) (B' := B')
    h.tendsto_ae Function.injective_id Function.injective_id h4
  obtain ⟨b₁, b₂, h4, h5, h6⟩ := h5
  exact ⟨a₁, b₁, a₂, b₂, ⟨h.tendsto_ae, h1, h4⟩, ⟨h.tendsto_ae, h2, h5⟩, h3, h6⟩

end IsCarriedAlong

end FurtherProofs.InstantonKnot
