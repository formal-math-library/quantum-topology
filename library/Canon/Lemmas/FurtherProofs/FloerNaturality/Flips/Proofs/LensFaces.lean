/-
The boundary of the complement of a lens is a double with two faces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Flip
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.MovedFaces

/-!
# The faces of a lens

The boundary of the complement of a lens is the double of the surface under the lens. The pushed
face is a face of this double. The other one is the pushed face of the lens over the other side, and
rolling the basepoint over the edge leads from there to the first lens.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.IsCollapse.exists_isFace`: the pushed face;
* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_hasFaces`: both faces;
* `FurtherProofs.FloerNaturality.SideReading.exists_lens_faces`: lenses with faces.
-/

noncomputable section

open CategoryTheory Set Metric Topology Canon FloerAnalysis FundamentalGroup
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A map that carries one circle to another one carries the loops that they represent. -/
theorem Body.bounds_comap_mapOfEq_iff {F D : BasedSurface} {X : Body F} (hX : X.Normal)
    {p : C(D, F)} (hp : p D.point = F.point) {δ : SimpleClosedCurve (𝓡 2) D}
    {γ : SimpleClosedCurve (𝓡 2) F} (h : ∀ t, p (δ t) = γ t) :
    Body.Bounds (X.comap (mapOfEq p hp)) δ ↔ X.Bounds γ := by
  obtain ⟨z, hz⟩ := exists_loopRepresents δ
  have h1 : LoopRepresents γ.toFun (mapOfEq p hp z) := by
    convert hz.mapOfEq p hp using 1
    exact funext fun t => (h t).symm
  exact ⟨fun h2 => bounds_iff.2 ⟨_, h2.mem (hX.comap _) hz, h1⟩,
    fun h2 => bounds_iff.2 ⟨z, h2.mem hX h1, hz⟩⟩

namespace IsRoundHole

variable {F F' : BasedSurface} {e : F → ℝ} {d : EuclideanSpace ℝ (Fin 2) → F} {c : ℝ}
  (h : IsRoundHole e d c)
include h

/-- A round hole is in an open disc. -/
theorem isOpenEmbedding : IsOpenEmbedding d :=
  h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective

/-- Round holes are carried along. -/
theorem symm_comp (σ : F' ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {e' : F' → ℝ} (he : ∀ y, e' y = e (σ y)) :
    IsRoundHole e' (σ.symm ∘ d) c := by
  refine ⟨h.mem_Ioo, fun x => (h.isLocalDiffeomorph x).comp _ _ (σ.symm.isLocalDiffeomorph _),
    σ.symm.injective.comp h.injective, fun x => ?_, fun y hy => ?_⟩
  · rw [he, h.le_iff, image_comp]
    exact ⟨fun h1 => ⟨_, h1, σ.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ => by rwa [← hyx, σ.apply_symm_apply]⟩
  · rw [he, Function.comp_apply, σ.apply_symm_apply, h.apply_eq y hy]

end IsRoundHole

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T} {L : R.Lens V}

namespace SideReading

namespace Lens

/-- The boundary of the side of a lens is in the lens. -/
theorem incl_side_mem (L : R.Lens V) (x : R.surface L.side) :
    R.incl L.side x ∈ L.side.carrierᶜ := by
  obtain ⟨y, t, ht, h0, h⟩ := L.range_incl_side.le (mem_range_self x)
  exact L.compl_side.ge ⟨y, t, ht, h0.ge, h⟩

/-- A loop of the double that dies in the lens dies in the surface. -/
theorem IsCollapse.upper_le_ker {p q : C(R.surface L.side, R.surface V)} (h : L.IsCollapse p q) :
    T.upper (R.pair L.side) ≤ (mapOfEq q h.map_point.2).ker := by
  rw [R.upper_pair L.side L.incl_side_mem]
  have hf : ContinuousOn L.foot L.side.carrierᶜ := L.continuousOn_foot.mono fun y hy => by
    obtain ⟨x, t, ht, -, rfl⟩ := L.compl_side.le hy
    have ht' := Icc_subset_Icc (show (-16 : ℝ) ≤ -4 by norm_num) (show (4 : ℝ) ≤ 16 by norm_num) ht
    rwa [mem_preimage, L.time_flow ht']
  let f : C(↥(L.side.carrierᶜ), R.surface V) := ⟨_, hf.domRestrict⟩
  let j : C(R.surface L.side, ↥(L.side.carrierᶜ)) :=
    ⟨fun x => ⟨R.incl L.side x, L.incl_side_mem x⟩, by fun_prop⟩
  have hq : ∀ y, f (j y) = q y := fun y => by
    obtain ⟨t, ht, hy⟩ := h.exists_flow_eq y
    exact (congrArg L.foot hy).trans (L.foot_flow (Icc_subset_Icc (by norm_num) (by norm_num) ht) _)
  obtain rfl : f.comp j = q := ContinuousMap.ext hq
  intro z hz
  have h1 : mapOfEq j rfl z = 1 := by
    rw [mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact MonoidHom.mem_ker.1 hz
  rw [MonoidHom.mem_ker, ← Canon.mapOfEq_comp f j rfl h.map_point.2, h1, map_one]

/-- **The pushed face** of a lens with a round hole. -/
theorem IsCollapse.exists_isFace {p q : C(R.surface L.side, R.surface V)} (h : L.IsCollapse p q)
    {d : EuclideanSpace ℝ (Fin 2) → R.surface V} {c : ℝ} (hd : IsRoundHole L.height d c) :
    ∃ u, (∀ x, c < L.height x →
        R.incl L.side (u x) = L.flow (2 + 2 * L.height x) (R.incl V x)) ∧
      IsFace {x | c < L.height x} u (mapOfEq p h.map_point.1) (mapOfEq q h.map_point.2)
        (T.upper (R.pair L.side)) := by
  have hc := hd.mem_Ioo
  obtain ⟨A, B, r, s, u, v, hD, hs, hu, -⟩ := h.exists_isDouble hd
  have hu' : ∀ x, c < L.height x →
      R.incl L.side (u x) = L.flow (2 + 2 * L.height x) (R.incl V x) := fun x hx =>
    hu x (by linarith [hc.1])
  obtain ⟨r', hr', hr2, -, hlt⟩ := hd.exists_radius (b := c) ⟨by linarith, le_rfl⟩
  obtain rfl : r' = 1 := by nlinarith [hr'.1]
  exact ⟨u, hu', hD.isFace hs ((hlt _).1 (by rw [L.isLensHeight.apply_point]; exact hc.1))
    (fun x hx h1 => ((hlt x).2 h1).not_gt hx) h.upper_le_ker (L.exists_dual hd hu')⟩

/-- **The faces of the double** over a lens with a round hole. -/
theorem exists_hasFaces (L : R.Lens V) {d : EuclideanSpace ℝ (Fin 2) → R.surface V} {c : ℝ}
    (hd : IsRoundHole L.height d c) {σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V}
    (hσ : ∀ y, R.incl V (σ y) = R.incl (otherSide V) y)
    {p q : C(R.surface L.side, R.surface V)} (h : L.IsCollapse p q)
    {p' q' : C(R.surface L.side, R.surface (otherSide V))} (h' : L.IsUpperCollapse c σ p' q') :
    ∃ u v, HasFaces σ {x | c < L.height x} u v (mapOfEq p h.map_point.1)
        (mapOfEq q h.map_point.2) (mapOfEq p' h'.map_point.1) (mapOfEq q' h'.map_point.2)
        (T.upper (R.pair L.side)) ∧
      (∀ x, c < L.height x →
        R.incl L.side (u x) = L.flow (2 + 2 * L.height x) (R.incl V x)) ∧
      ∀ x, c < L.height (σ x) → R.incl L.side (v x) = R.incl V (σ x) := by
  have hc := hd.mem_Ioo
  obtain ⟨u, hu, hF⟩ := h.exists_isFace hd
  obtain ⟨L', r, hr, hrs, g, ho, hg, hrf⟩ := L.exists_roll_of_isOpposite hc.1 hσ
  obtain ⟨p₁, q₁, h₁⟩ := L'.exists_isCollapse
  obtain ⟨u₁, hu₁, hF₁⟩ := h₁.exists_isFace (hd.symm_comp σ ho.height_eq)
  obtain ⟨-, -, -, -, -, hN, -⟩ := T.exists_system (R.pair L.side)
  rw [← R.move_pair r hr hrs g hg, T.upper_move] at hF₁
  obtain ⟨hp, hq⟩ := h'.mapOfEq_eq hc.1
    (ho.isUpperCollapse hc.1 r.toDiffeomorph.injective hrf hg h₁) hd.isOpenEmbedding
    fun x hx => image_subset_range _ _ ((hd.le_iff x).1 hx)
  have hv : ∀ x, c < L.height (σ x) → R.incl L.side (g.symm (u₁ x)) = R.incl V (σ x) :=
    fun x hx => r.toDiffeomorph.injective (by
      have h1 := hrf _ hx.le 0 ⟨le_rfl, by norm_num⟩
      rw [L.isCollared.isFlowOf.map_zero] at h1
      refine (hg _).symm.trans (Eq.trans ?_ h1.symm)
      rw [show g (g.symm (u₁ x)) = u₁ x from g.toDiffeomorph.apply_symm_apply _,
        hu₁ x (by rwa [ho.height_eq]), ho.flow_eq, ho.height_eq, hσ]
      ring_nf)
  have key : ∀ (f : C(R.surface L'.side, R.surface (otherSide V)))
      (hf : f (R.surface L'.side).point = (R.surface (otherSide V)).point),
      mapOfEq (f.comp ⟨g, g.toDiffeomorph.continuous⟩) ((congrArg f g.map_point).trans hf) =
        (mapOfEq f hf).comp g.loops :=
    fun f hf => MonoidHom.ext fun x => (Canon.mapOfEq_comp f _ g.map_point hf _ x).symm
  refine ⟨u, g.symm ∘ u₁, ⟨hF, ?_, ?_, fun {X} hX γ' hγ' γ hγ δ hδ => ?_,
    fun {X} hX γ' hγ' γ hγ δ hδ => ?_⟩, hu, hv⟩
  · have h1 := hF₁.symm_comp g hN
    simp only [ho.height_eq] at h1
    rw [hp, hq, key p₁ h₁.map_point.1, key q₁ h₁.map_point.2]
    exact h1
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 := (hv y hy).symm.trans ((congrArg _ hxy).trans (hu x hx))
    have h2 := (L.eq_of_flow_eq ((L.isCollared.isFlowOf.map_zero _).trans h1)).1
    linarith [hc.1, show c < L.height x from hx]
  · refine Body.bounds_comap_mapOfEq_iff hX h.map_point.1 fun t => ?_
    have hy : c < L.height (σ (γ' t)) := hγ' ⟨t, rfl⟩
    have h1 := hv _ hy
    have h2 := (h.eq_of_incl_eq (h1.trans (L.isCollared.isFlowOf.map_zero _).symm)).2
    rw [hδ, hγ, Function.comp_apply]
    exact (h.lower _ (by rw [h2]; linarith [hc.1]) (by rw [h2]; exact h1)).trans h2
  · refine Body.bounds_comap_mapOfEq_iff hX h'.map_point.1 fun t => σ.injective ?_
    have hy : c < L.height (γ t) := by
      rw [hγ]
      exact hγ' ⟨t, rfl⟩
    rw [hδ]
    exact (h'.upper _ _ hy (hu _ hy)).trans (hγ t)

end Lens

/-- **Lenses with faces** exist for every side, off a given closed set of the surface: the set is
above the height `c`, and what is below is in a disc. -/
theorem exists_lens_faces (R : SideReading S T) (V : BasedSide X) {K : Set (R.surface V)}
    (hK : IsClosed K) (hw : (R.surface V).point ∉ K) :
    ∃ (L : R.Lens V) (c : ℝ) (d : EuclideanSpace ℝ (Fin 2) → R.surface V), 0 < c ∧
      (∀ x ∈ K, c < L.height x) ∧ IsOpenEmbedding d ∧ (∀ x, L.height x ≤ c → x ∈ range d) ∧
      ∀ {σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V},
        (∀ y, R.incl V (σ y) = R.incl (otherSide V) y) →
        ∀ {p q : C(R.surface L.side, R.surface V)} (h : L.IsCollapse p q)
          {p' q' : C(R.surface L.side, R.surface (otherSide V))} (h' : L.IsUpperCollapse c σ p' q'),
        ∃ u v, HasFaces σ {x | c < L.height x} u v (mapOfEq p h.map_point.1)
            (mapOfEq q h.map_point.2) (mapOfEq p' h'.map_point.1) (mapOfEq q' h'.map_point.2)
            (T.upper (R.pair L.side)) ∧
          (∀ x, c < L.height x →
            R.incl L.side (u x) = L.flow (2 + 2 * L.height x) (R.incl V x)) ∧
          ∀ x, c < L.height (σ x) → R.incl L.side (v x) = R.incl V (σ x) := by
  obtain ⟨L, d, c, hd, hKc⟩ := R.exists_lens_disc V hK hw
  exact ⟨L, c, d, hd.mem_Ioo.1, hKc, hd.isOpenEmbedding,
    fun x hx => image_subset_range _ _ ((hd.le_iff x).1 hx),
    fun {_} hσ {_ _} h {_ _} h' => L.exists_hasFaces hd hσ h h'⟩

end SideReading

end FurtherProofs.FloerNaturality

end
