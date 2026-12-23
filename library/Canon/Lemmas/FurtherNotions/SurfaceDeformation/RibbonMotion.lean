/-
A deformation of a diagram over a surface that stands still near the ends of the ribbons is an
isotopy.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Carry
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.Lemmas.RibbonGraph.Surface.LegDirection

/-!
# Deformations that stand still near the ends of the ribbons

Let a diagram over a surface be deformed through diagrams in such a way that the ribbons stand still
near their ends, and so do the coupons near the places where ribbons are attached to them. Then the
diagrams at any two times are isotopic: near a time the ribbons, with their velocities and framings,
and the coupons are carried along by maps of space, which exist near each point and glue, and
`RibbonGraphB.SurfaceDiagram.exists_isomorphic_of_family` applies.

## Main statements

* `FurtherNotions.SurfaceDeformation.isomorphic_of_motion`.
* `FurtherNotions.SurfaceDeformation.isomorphic_of_ribbon_motion`: the case that no coupon moves.
-/

open FurtherNotions
open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter RibbonGraphB
  RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.SurfaceDeformation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The moving points of a family of curves and squares: the points of the curves, each taken
twice to carry two vectors, and the points of the squares. -/
def movingPoint {m n : ℕ} (γ : Fin m → ℝ × ℝ → M × ℝ) (κ : Fin n → ℝ × ℝ × ℝ → M × ℝ) :
    (Fin m × Icc (0 : ℝ) 1 × Bool) ⊕ (Fin n × unitSquare) → ℝ → M × ℝ :=
  Sum.elim (fun i t => γ i.1 (t, i.2.1)) fun i t => κ i.1 (t, i.2)

/-- The moving vectors of a family of curves with framings: the framing vectors and the velocities
at the points of the curves. -/
def movingVector {m n : ℕ} (γ : Fin m → ℝ × ℝ → M × ℝ) (ν : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ) :
    (Fin m × Icc (0 : ℝ) 1 × Bool) ⊕ (Fin n × unitSquare) → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun i t => if i.2.2 then ν i.1 (t, i.2.1)
    else spaceDeriv (fun s => γ i.1 (t, s)) i.2.1 1) fun _ _ => 0

/-- Two curves in `M × ℝ` that agree on `[0, 1]` near one of its parameters have the same velocity
there. -/
theorem spaceDeriv_congr_Icc {f g : ℝ → M × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) f s)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) g s)
    (h : f =ᶠ[𝓝[Icc 0 1] s] g) (w : ℝ) : spaceDeriv f s w = spaceDeriv g s w := by
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    (uniqueDiffOn_Icc one_pos s hs).uniqueMDiffWithinAt
  rw [spaceDeriv_eq_mfderiv hf, spaceDeriv_eq_mfderiv hg, ← mfderivWithin_eq_mfderiv hU hf,
    ← mfderivWithin_eq_mfderiv hU hg]
  exact congrArg (fun L : ℝ →L[ℝ] (ℝ × ℝ) × ℝ => ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ (L w))
    (h.mfderivWithin_eq (h.self_of_nhdsWithin hs))

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {Γ : RibbonGraphB} {x : Γ.Colouring C}
  {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

/-- At a point of a ribbon that lies on no coupon the motion of the ribbons is carried by maps of
space. -/
theorem exists_carriesFrom_of_strand (hs : IsSmoothFamily univ γ ν κ)
    (hD : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t) {a : ℝ}
    {r : Fin Γ.ribbons} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hc₀ : ∀ c, ∀ q ∈ unitSquare, κ c (a, q) ≠ γ r (a, s₀)) :
    ∃ D G, CarriesFrom (movingPoint γ κ) (movingVector γ ν) a D G ∧ (a, γ r (a, s₀)) ∈ D := by
  let S : ℝ → SurfaceDiagram U A B := fun t => ofData _ (hD t)
  have hun : (univ : Set ℝ) ×ˢ (univ : Set ℝ) = univ := univ_prod_univ
  obtain ⟨O, P, hO, hmem, hP, hPc⟩ := exists_moving_patch (γ := γ r) (ν := ν r)
    (contMDiffOn_univ.1 (hun ▸ (hs.strand r).1)) (contDiffOn_univ.1 (hun ▸ (hs.strand r).2))
    (contMDiffOn_univ.1 (hun ▸ (hs.framing r).1)) (contDiffOn_univ.1 (hun ▸ (hs.framing r).2)) a s₀
  obtain ⟨hP₀, hD₀⟩ := hPc a s₀ hmem
  have hPd : ∀ {t p}, (t, p) ∈ O →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (P t) p := fun {t p} hp =>
    ((hP.contMDiffAt (hO.mem_nhds hp)).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hinj : Injective (spaceDeriv (P a) (s₀, 0)) := by
    have hli := (S a).framing_independent r s₀ hs₀
    rw [LinearIndependent.pair_iff] at hli
    intro u w huw
    rw [hD₀ u.1 u.2, hD₀ w.1 w.2] at huw
    obtain ⟨h1, h2⟩ := hli (u.1 - w.1) (u.2 - w.2) (by
      rw [sub_smul, sub_smul, sub_add_sub_comm]
      exact sub_eq_zero.2 huw)
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  obtain ⟨D₁, G, Q, hD₁, hy₀, hQ, hpQ, hG, hGa, hGe⟩ :=
    Manifold.exists_family_extending_immersion (R := P) hO hP hmem (fun u w huw => hinj
      ((spaceDeriv_eq_mfderiv (hPd hmem) u).trans ((congrArg
        (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) huw).trans
          (spaceDeriv_eq_mfderiv (hPd hmem) w).symm)))
  rw [hP₀] at hy₀
  -- the differentials carry the vectors of the patch
  have key : ∀ {t s}, (s, (0 : ℝ)) ∈ Q → (t, γ r (a, s)) ∈ D₁ →
      G t (γ r (a, s)) = γ r (t, s) ∧ ∀ u w : ℝ, spaceMapDeriv (G t) (γ r (a, s))
        (u • spaceDeriv (fun s => γ r (a, s)) s 1 + w • ν r (a, s)) =
          u • spaceDeriv (fun s => γ r (t, s)) s 1 + w • ν r (t, s) := by
    intro t s hq ht
    obtain ⟨hpO, hpe⟩ := hGe _ hq
    obtain ⟨e1, e2⟩ := hPc a s hpO
    rw [← e1] at ht
    obtain ⟨htO, hte⟩ := hpe t ht
    obtain ⟨e1', e2'⟩ := hPc t s htO
    refine ⟨by rw [← e1, hte, e1'], fun u w => ?_⟩
    have hev : ∀ᶠ p in 𝓝 (s, (0 : ℝ)), G t (P a p) = P t p := by
      have h2 : Filter.Tendsto (fun p => (t, P a p)) (𝓝 (s, (0 : ℝ))) (𝓝 (t, P a (s, 0))) :=
        ((continuous_const.prodMk continuous_id).tendsto _).comp (hPd hpO).continuousAt
      filter_upwards [hQ.eventually_mem hq, h2.eventually (hD₁.mem_nhds ht)] with p hp hpD
      exact ((hGe p hp).2 t hpD).2
    have hg : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (G t) (P a (s, 0)) :=
      (contMDiffAt_family hD₁ hG ht).self_of_nhds.mdifferentiableAt (by simp)
    rw [← e2, ← e2', ← e1, ← spaceMapCLM_apply, ← spaceDeriv_comp_space hg (hPd hpO)]
    exact spaceDeriv_congr hev _
  -- near the point there are only points of this ribbon with nearby parameters
  set N₁ : Set ℝ := (fun s => (s, (0 : ℝ))) ⁻¹' Q with hN₁
  have hN₁o : IsOpen N₁ := hQ.preimage (continuous_id.prodMk continuous_const)
  set N₂ : Set ℝ := N₁ ∪ {s | Γ.annular r = true ∧ (s + 1 ∈ N₁ ∨ s - 1 ∈ N₁)} with hN₂
  have hN₂o : IsOpen N₂ := by
    by_cases han : Γ.annular r = true
    · have e : N₂ = N₁ ∪ ((fun s => s + 1) ⁻¹' N₁ ∪ (fun s => s - 1) ⁻¹' N₁) := by
        ext s
        simp [hN₂, han]
      rw [e]
      exact hN₁o.union ((hN₁o.preimage (continuous_id.add continuous_const)).union
        (hN₁o.preimage (continuous_id.sub continuous_const)))
    · have e : N₂ = N₁ := by
        ext s
        simp [hN₂, han]
      rw [e]
      exact hN₁o
  set Z : Set (M × ℝ) := (⋃ c, (S a).plaque c '' unitSquare) ∪
    (⋃ r' ∈ {r' | r' ≠ r}, (S a).strand r' '' Icc 0 1) ∪
      (S a).strand r '' (Icc 0 1 \ N₂) with hZdef
  have hZ : IsClosed Z :=
    ((isClosed_iUnion_of_finite fun c => ((isCompact_Icc.prod isCompact_Icc).image
      ((S a).contMDiff_plaque c).continuous).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun r' _ =>
        (isCompact_Icc.image ((S a).contMDiff_strand r').continuous).isClosed)).union
      ((isCompact_Icc.diff hN₂o).image ((S a).contMDiff_strand r).continuous).isClosed
  have hnot : γ r (a, s₀) ∉ Z := by
    rintro ((h | h) | ⟨s, hs', h⟩)
    · obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 h
      exact hc₀ c q hq h
    · obtain ⟨r', hr', s, hs', h⟩ := mem_iUnion₂.1 h
      exact hr' ((S a).strand_injective r' r s s₀ hs' hs₀ h).1
    · rcases ((S a).strand_injective r r s s₀ hs'.1 hs₀ h).2 with rfl | ⟨han, habs⟩
      · exact hs'.2 (Or.inl hpQ)
      · refine hs'.2 (Or.inr ⟨han, ?_⟩)
        rcases (abs_eq zero_le_one).1 habs with h' | h'
        · right
          rw [show s - 1 = s₀ by linarith]
          exact hpQ
        · left
          rw [show s + 1 = s₀ by linarith]
          exact hpQ
  have hpar : ∀ r' s, s ∈ Icc (0 : ℝ) 1 → γ r' (a, s) ∉ Z → r' = r ∧
      ∃ s', (s', (0 : ℝ)) ∈ Q ∧ ∀ t, γ r (t, s') = γ r' (t, s) ∧ ν r (t, s') = ν r' (t, s) ∧
        spaceDeriv (fun s => γ r (t, s)) s' 1 = spaceDeriv (fun s => γ r' (t, s)) s 1 := by
    intro r' s hs' hx
    obtain rfl : r' = r := by_contra fun h =>
      hx (Or.inl (Or.inr (mem_iUnion₂.2 ⟨r', h, s, hs', rfl⟩)))
    refine ⟨rfl, ?_⟩
    have hsN : s ∈ N₂ := by_contra fun h => hx (Or.inr ⟨s, ⟨hs', h⟩, rfl⟩)
    have hd : ∀ t, MDifferentiable 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) fun s => γ r' (t, s) :=
      fun t => ((S t).contMDiff_strand r').mdifferentiable (by simp)
    rcases hsN with h | ⟨han, h | h⟩
    · exact ⟨s, h, fun t => ⟨rfl, rfl, rfl⟩⟩
    · refine ⟨s + 1, h, fun t => ?_⟩
      obtain ⟨hp1, hp2⟩ := (S t).annular_periodic r' han
      exact ⟨hp1 s, hp2 s, spaceDeriv_periodic (hd t) hp1 s 1⟩
    · refine ⟨s - 1, h, fun t => ?_⟩
      obtain ⟨hp1, hp2⟩ := (S t).annular_periodic r' han
      exact ⟨hp1.sub_eq s, hp2.sub_eq s, by
        simpa using (spaceDeriv_periodic (hd t) hp1 (s - 1) 1).symm⟩
  refine ⟨D₁ ∩ univ ×ˢ Zᶜ, G, ⟨hD₁.inter (isOpen_univ.prod hZ.isOpen_compl),
    hG.mono inter_subset_left, fun y hy => hGa y hy.1, ?_, ?_⟩, hy₀, mem_univ _, hnot⟩
  · rintro t (⟨r', s, b⟩ | ⟨c, q⟩) ht
    · obtain ⟨rfl, s', hq, he⟩ := hpar r' s s.2 ht.2.2
      have h := ht.1
      simp only [movingPoint, Sum.elim_inl] at h ⊢
      rw [← (he a).1] at h ⊢
      rw [(key hq h).1, (he t).1]
    · exact (ht.2.2 (Or.inl (Or.inl (mem_iUnion.2 ⟨c, q, q.2, rfl⟩)))).elim
  · rintro t (⟨r', s, b⟩ | ⟨c, q⟩) ht
    · obtain ⟨rfl, s', hq, he⟩ := hpar r' s s.2 ht.2.2
      have h := ht.1
      simp only [movingPoint, movingVector, Sum.elim_inl] at h ⊢
      rw [← (he a).1] at h ⊢
      rw [← (he a).2.1, ← (he a).2.2, ← (he t).2.1, ← (he t).2.2]
      cases b
      · simpa using (key hq h).2 1 0
      · simpa using (key hq h).2 0 1
    · exact (ht.2.2 (Or.inl (Or.inl (mem_iUnion.2 ⟨c, q, q.2, rfl⟩)))).elim

/-- At a point of a coupon that lies on no ribbon the motion of the coupon is carried by maps of
space. -/
theorem exists_carriesFrom_of_plaque (hs : IsSmoothFamily univ γ ν κ)
    (hD : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t) {a : ℝ}
    {c : Fin Γ.coupons} {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ unitSquare)
    (hr₀ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r (a, s) ≠ κ c (a, q₀)) :
    ∃ D G, CarriesFrom (movingPoint γ κ) (movingVector γ ν) a D G ∧ (a, κ c (a, q₀)) ∈ D := by
  let S : ℝ → SurfaceDiagram U A B := fun t => ofData _ (hD t)
  have hun : (univ : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) = univ := univ_prod_univ
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (κ c) :=
    (contMDiffOn_univ.1 (hun ▸ (hs.plaque c).1)).prodMk
      (contDiffOn_univ.1 (hun ▸ (hs.plaque c).2)).contMDiff
  have hpr : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun z : ℝ × ℝ × ℝ => (z.1, z.2) := contMDiff_fst.prodMk_space contMDiff_snd
  obtain ⟨D₁, G, Q, hD₁, hy₀, hQ, hqQ, hG, hGa, hGe⟩ :=
    Manifold.exists_family_extending_immersion (R := fun t q => κ c (t, q)) isOpen_univ
      (hsm.comp hpr).contMDiffOn (mem_univ (a, q₀)) fun u w huw => (S a).plaque_immersion c q₀ hq₀
        ((spaceDeriv_eq_mfderiv (((S a).contMDiff_plaque c).mdifferentiableAt (by simp)) u).trans
          ((congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) huw).trans (spaceDeriv_eq_mfderiv
            (((S a).contMDiff_plaque c).mdifferentiableAt (by simp)) w).symm))
  -- near the point there are only points of this coupon with nearby parameters
  set Z : Set (M × ℝ) := (⋃ r, (S a).strand r '' Icc 0 1) ∪
    (⋃ c' ∈ {c' | c' ≠ c}, (S a).plaque c' '' unitSquare) ∪
      (S a).plaque c '' (unitSquare \ Q) with hZdef
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hZ : IsClosed Z :=
    ((isClosed_iUnion_of_finite fun r => (isCompact_Icc.image
      ((S a).contMDiff_strand r).continuous).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun c' _ =>
        (hsq.image ((S a).contMDiff_plaque c').continuous).isClosed)).union
      ((hsq.diff hQ).image ((S a).contMDiff_plaque c).continuous).isClosed
  have hnot : κ c (a, q₀) ∉ Z := by
    rintro ((h | h) | ⟨q, hq, h⟩)
    · obtain ⟨r, s, hs', h⟩ := mem_iUnion.1 h
      exact hr₀ r s hs' h
    · obtain ⟨c', hc', q, hq, h⟩ := mem_iUnion₂.1 h
      exact hc' ((S a).plaque_injective c' c q q₀ hq hq₀ h).1
    · obtain ⟨-, rfl⟩ := (S a).plaque_injective c c q q₀ hq.1 hq₀ h
      exact hq.2 hqQ
  have hpar : ∀ c', ∀ q ∈ unitSquare, κ c' (a, q) ∉ Z → c' = c ∧ q ∈ Q := by
    intro c' q hq hx
    obtain rfl : c' = c := by_contra fun h =>
      hx (Or.inl (Or.inr (mem_iUnion₂.2 ⟨c', h, q, hq, rfl⟩)))
    exact ⟨rfl, by_contra fun h => hx (Or.inr ⟨q, ⟨hq, h⟩, rfl⟩)⟩
  refine ⟨D₁ ∩ univ ×ˢ Zᶜ, G, ⟨hD₁.inter (isOpen_univ.prod hZ.isOpen_compl),
    hG.mono inter_subset_left, fun y hy => hGa y hy.1, ?_, ?_⟩, hy₀, mem_univ _, hnot⟩
  · rintro t (⟨r, s, b⟩ | ⟨c', q⟩) ht
    · exact (ht.2.2 (Or.inl (Or.inl (mem_iUnion.2 ⟨r, s, s.2, rfl⟩)))).elim
    · obtain ⟨rfl, hq⟩ := hpar c' q q.2 ht.2.2
      exact ((hGe _ hq).2 t ht.1).2
  · rintro t (⟨r, s, b⟩ | ⟨c', q⟩) ht
    · exact (ht.2.2 (Or.inl (Or.inl (mem_iUnion.2 ⟨r, s, s.2, rfl⟩)))).elim
    · show spaceMapDeriv (G t) _ 0 = 0
      rw [← spaceMapCLM_apply, map_zero]

omit [T2Space M] in
/-- Maps of space that carry the points of the diagrams of a family from one time to another are
injective on the diagram if the ribbons and coupons meet in the same points at all times. -/
theorem injOn_of_carriesFrom (hD : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t)
    {a t : ℝ} (hmix : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, γ r (t, s) = κ c (t, q) →
      γ r (a, s) = κ c (a, q))
    {D : Set (ℝ × M × ℝ)} {G : ℝ → M × ℝ → M × ℝ}
    (hG : CarriesFrom (movingPoint γ κ) (movingVector γ ν) a D G)
    (hmem : ∀ y ∈ (ofData _ (hD a)).support, (t, y) ∈ D) :
    InjOn (G t) (ofData _ (hD a)).support := by
  let S : ℝ → SurfaceDiagram U A B := fun t => ofData _ (hD t)
  have hr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, G t (γ r (a, s)) = γ r (t, s) := fun r s hs =>
    hG.apply_point t (Sum.inl (r, ⟨s, hs⟩, true))
      (hmem _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)))
  have hc : ∀ c, ∀ q ∈ unitSquare, G t (κ c (a, q)) = κ c (t, q) := fun c q hq =>
    hG.apply_point t (Sum.inr (c, ⟨q, hq⟩)) (hmem _ (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)))
  rintro y (hy | hy) y' (hy' | hy') h
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨r', s', hs', rfl⟩ := mem_iUnion.1 hy'
    have h' : γ r (t, s) = γ r' (t, s') := (hr r s hs).symm.trans (h.trans (hr r' s' hs'))
    obtain ⟨rfl, rfl | ⟨han, habs⟩⟩ := (S t).strand_injective r r' s s' hs hs' h'
    · rfl
    · obtain ⟨hp, -⟩ := (S a).annular_periodic r han
      rcases (abs_eq zero_le_one).1 habs with e | e
      · rw [show s = s' + 1 by linarith]
        exact hp s'
      · rw [show s' = s + 1 by linarith]
        exact (hp s).symm
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy'
    exact hmix r c s hs q hq ((hr r s hs).symm.trans (h.trans (hc c q hq)))
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hy'
    exact (hmix r c s hs q hq ((hr r s hs).symm.trans (h.symm.trans (hc c q hq)))).symm
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨c', q', hq', rfl⟩ := mem_iUnion.1 hy'
    obtain ⟨rfl, rfl⟩ := (S t).plaque_injective c c' q q' hq hq'
      ((hc c q hq).symm.trans (h.trans (hc c' q' hq')))
    rfl

omit [T2Space M] in
/-- Maps of space that carry the points of the diagrams of a family, with the velocities and
framings, from one time to another carry the figure. -/
theorem figure_of_carriesFrom (hD : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t)
    {a t : ℝ} {D : Set (ℝ × M × ℝ)} {G : ℝ → M × ℝ → M × ℝ}
    (hG : CarriesFrom (movingPoint γ κ) (movingVector γ ν) a D G)
    (hmem : ∀ y ∈ (ofData _ (hD a)).support, (t, y) ∈ D) :
    (ofData _ (hD t)).figure = (ofData _ (hD a)).figure.mapSpace (G t) := by
  let S : ℝ → SurfaceDiagram U A B := fun t => ofData _ (hD t)
  have hr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (t, γ r (a, s)) ∈ D := fun r s hs =>
    hmem _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))
  have hpt : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, G t (γ r (a, s)) = γ r (t, s) := fun r s hs =>
    hG.apply_point t (Sum.inl (r, ⟨s, hs⟩, true)) (hr r s hs)
  have hvel : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, spaceMapCLM (G t) (γ r (a, s))
      (spaceDeriv (fun s => γ r (a, s)) s 1) = spaceDeriv (fun s => γ r (t, s)) s 1 :=
    fun r s hs => hG.apply_vector t (Sum.inl (r, ⟨s, hs⟩, false)) (hr r s hs)
  have hfr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, spaceMapCLM (G t) (γ r (a, s)) (ν r (a, s)) = ν r (t, s) :=
    fun r s hs => hG.apply_vector t (Sum.inl (r, ⟨s, hs⟩, true)) (hr r s hs)
  have hz : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ α β w : ℝ,
      (G t (γ r (a, s)),
        spaceMapDeriv (G t) (γ r (a, s)) (α • spaceDeriv (fun s => γ r (a, s)) s 1),
        spaceMapDeriv (G t) (γ r (a, s))
          (β • ν r (a, s) + w • spaceDeriv (fun s => γ r (a, s)) s 1), x.ribbon r) =
      (γ r (t, s), α • spaceDeriv (fun s => γ r (t, s)) s 1,
        β • ν r (t, s) + w • spaceDeriv (fun s => γ r (t, s)) s 1, x.ribbon r) := by
    intro r s hs α β w
    simp only [← spaceMapCLM_apply, map_add, map_smul, hpt r s hs, hvel r s hs, hfr r s hs]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨r, s, hs, α, hα, β, hβ, w, rfl⟩
    exact ⟨_, ⟨r, s, hs, α, hα, β, hβ, w, rfl⟩, hz r s hs _ β w⟩
  · rintro ⟨_, ⟨r, s, hs, α, hα, β, hβ, w, rfl⟩, rfl⟩
    exact ⟨r, s, hs, α, hα, β, hβ, w, hz r s hs _ β w⟩
  · show range _ = _ '' range _
    rw [← range_comp]
    refine congrArg range (funext fun c => Prod.ext (funext fun q => ?_) rfl)
    exact (hG.apply_point t (Sum.inr (c, q)) (hmem _ (Or.inr (mem_iUnion.2 ⟨c, q, q.2, rfl⟩)))).symm

/-- **Motions away from the ends of the ribbons are isotopies.** Let a family of diagrams over a
surface on one coloured graph depend smoothly on the time, with ribbons that stand still near their
ends, annuli excepted, and coupons that stand still near the points where they meet a ribbon. Then
the diagrams at any two times are isomorphic. Nothing is asked of the curves, vectors and squares at
parameters outside `[0, 1]` and outside the unit square. -/
theorem isomorphic_of_motion (hs : IsSmoothFamily univ γ ν κ) {S : ℝ → SurfaceDiagram U A B}
    (hS : ∀ t, (S t).data = dataAt x γ ν κ t)
    (hκ : ∀ c, ∀ q ∈ unitSquare, (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, γ r (0, s) = κ c (0, q)) →
      ∀ᶠ q' in 𝓝[unitSquare] q, ∀ t, κ c (t, q') = κ c (0, q'))
    (hend : ∀ r, Γ.annular r = false → ∀ e, ∀ᶠ s in 𝓝[Icc 0 1] (level e), ∀ t,
      γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s)) (t t' : ℝ) :
    (S t).SpaceIsotopic (S t') := by
  have hD : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t := fun t => ⟨S t, hS t⟩
  obtain rfl : S = fun t => ofData _ (hD t) := funext fun t => data_injective (hS t)
  set S : ℝ → SurfaceDiagram U A B := fun t => ofData _ (hD t) with hSdef
  by_cases hU : ∃ p : M, p ∈ U
  swap
  · -- over the empty surface there are neither ribbons nor coupons
    have h1 : IsEmpty (Fin Γ.ribbons) := ⟨fun r => hU ⟨_, ((S 0).strand_mem r 2⁻¹ (by norm_num)
      fun e _ => by cases e <;> norm_num [level]).1⟩⟩
    have h2 : IsEmpty (Fin Γ.coupons) := ⟨fun c => hU ⟨_, ((S 0).plaque_mem c (0, 0)
      (by simp [unitSquare, Prod.le_def])).1⟩⟩
    have e : S t = S t' := data_injective (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext
      (funext fun r => h1.elim r) (Prod.ext (funext fun r => h1.elim r)
        (funext fun c => h2.elim c))))))
    rw [e]
    exact Relation.EqvGen.refl _
  obtain ⟨p, hp⟩ := hU
  have hsame : ∀ {X Y : SurfaceDiagram U A B}, X.figure = Y.figure → X.SpaceIsotopic Y :=
    fun h => Relation.EqvGen.rel _ _ (isotopicB_of_figure_eq h.symm hp)
  -- the parameters at which a ribbon or a coupon stands still
  set V : Fin Γ.ribbons → Set ℝ := fun r =>
    interior {s | s ∈ Icc (0 : ℝ) 1 →
      ∀ t, γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s)} with hV
  have hVs : ∀ {r s}, s ∈ V r → s ∈ Icc (0 : ℝ) 1 →
      ∀ t, γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s) := fun {r s} h => interior_subset
    (s := {s | s ∈ Icc (0 : ℝ) 1 → ∀ t, γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s)}) h
  have hVe : ∀ r, Γ.annular r = false → ∀ e, level e ∈ V r := fun r hr e =>
    mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 (hend r hr e))
  set W : Fin Γ.coupons → Set (ℝ × ℝ) := fun c =>
    interior {q | q ∈ unitSquare → ∀ t, κ c (t, q) = κ c (0, q)} with hW
  have hWs : ∀ {c q}, q ∈ W c → q ∈ unitSquare → ∀ t, κ c (t, q) = κ c (0, q) := fun {c q} h =>
    interior_subset (s := {q | q ∈ unitSquare → ∀ t, κ c (t, q) = κ c (0, q)}) h
  have hWe : ∀ c, ∀ q ∈ unitSquare, (∃ r, ∃ s ∈ Icc (0 : ℝ) 1, γ r (0, s) = κ c (0, q)) →
      q ∈ W c := fun c q hq h =>
    mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 (hκ c q hq h))
  have hlevel : ∀ e, level e ∈ Icc (0 : ℝ) 1 := fun e => by cases e <;> simp [level]
  -- ribbons and coupons meet in the same points at all times
  have hmix : ∀ a t r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, γ r (t, s) = κ c (t, q) →
      γ r (a, s) = κ c (a, q) := by
    intro a t r c s hs' q hq h
    obtain ⟨e, top, hleg, rfl, -⟩ := (S t).strand_plaque r c s q hs' hq h
    have han : Γ.annular r = false := by
      by_contra han
      exact Γ.annular_not_leg r e c top (by simpa using han) hleg
    obtain ⟨x₀, hx₀, h0, -⟩ := (S 0).exists_isSurfaceLegAt hleg
    have hq₀ := Diagram.mem_unitSquare_level hx₀ top
    have hr := fun t => (hVs (hVe r han e) (hlevel e) t).1
    have hc := hWs (hWe c _ hq₀ ⟨r, level e, hlevel e, h0⟩) hq₀
    obtain ⟨-, rfl⟩ := (S t).plaque_injective c c _ _ hq₀ hq
      ((hc t).trans (h0.symm.trans ((hr t).symm.trans h)))
    exact (hr a).trans (h0.trans (hc a).symm)
  set faces : Set (M × ℝ) := ⋃ top : Bool,
    (fun c : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool => ((c.1.proj, level top) : M × ℝ)) ''
      (if top then B else A).pts with hfaces
  have hfc : IsClosed faces := (finite_iUnion fun top => Set.Finite.image _
    (if top then B else A).finite).isClosed
  have hlocal : ∀ a, ∃ η > 0, ∀ t, |t - a| < η → (S a).SpaceIsotopic (S t) := by
    intro a
    have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
    set N₀ : Set (M × ℝ) := ((⋃ r, (S a).strand r '' (Icc 0 1 \ V r)) ∪
      ⋃ c, (S a).plaque c '' (unitSquare \ W c))ᶜ with hN₀
    have hN₀o : IsOpen N₀ := ((isClosed_iUnion_of_finite fun r =>
      ((isCompact_Icc.diff isOpen_interior).image
        ((S a).contMDiff_strand r).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun c => ((hsq.diff isOpen_interior).image
        ((S a).contMDiff_plaque c).continuous).isClosed)).isOpen_compl
    have hN₀V : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r (a, s) ∈ N₀ → s ∈ V r := fun r s hs' h =>
      by_contra fun hsV => h (Or.inl (mem_iUnion.2 ⟨r, s, ⟨hs', hsV⟩, rfl⟩))
    have hN₀W : ∀ c, ∀ q ∈ unitSquare, κ c (a, q) ∈ N₀ → q ∈ W c := fun c q hq h =>
      by_contra fun hqW => h (Or.inr (mem_iUnion.2 ⟨c, q, ⟨hq, hqW⟩, rfl⟩))
    have h₀ : CarriesFrom (movingPoint γ κ) (movingVector γ ν) a (univ ×ˢ N₀) fun _ y => y := by
      refine ⟨isOpen_univ.prod hN₀o, contMDiffOn_snd, fun _ _ => rfl, ?_, ?_⟩
      · rintro t (⟨r, s, b⟩ | ⟨c, q⟩) ht
        · have h := hVs (hN₀V r s s.2 ht.2) s.2
          exact (h a).1.trans (h t).1.symm
        · have h := hWs (hN₀W c q q.2 ht.2) q.2
          exact (h a).trans (h t).symm
      · rintro t (⟨r, s, b⟩ | ⟨c, q⟩) ht
        · have h := hN₀V r s s.2 ht.2
          rw [spaceMapDeriv_id]
          cases b
          · refine spaceDeriv_congr_Icc s.2 (((S a).contMDiff_strand r).mdifferentiableAt (by simp))
              (((S t).contMDiff_strand r).mdifferentiableAt (by simp)) ?_ 1
            filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds h),
              self_mem_nhdsWithin] with s' hs' hs''
            exact (hVs hs' hs'' a).1.trans (hVs hs' hs'' t).1.symm
          · exact (hVs h s.2 a).2.trans (hVs h s.2 t).2.symm
        · exact spaceMapDeriv_id _ _
    obtain ⟨D, G, hG, hmem, hfix⟩ := exists_carriesFrom_of_isCompact (S a).isCompact_support hfc h₀
      fun y _ => by
        by_cases hy : y ∈ N₀
        · exact Or.inl ⟨mem_univ _, hy⟩
        rcases not_not.1 hy with hy | hy
        · obtain ⟨r, s, ⟨hs', hsV⟩, rfl⟩ := mem_iUnion.1 hy
          refine Or.inr ⟨fun hf => ?_, exists_carriesFrom_of_strand hs hD hs' fun c q hq h => ?_⟩
          · obtain ⟨top, c, hc, h⟩ := mem_iUnion.1 hf
            obtain ⟨b, hb, hbc⟩ := (S a).boundary_covered top c hc
            obtain ⟨rfl, h' | ⟨h', -⟩⟩ := (S a).strand_injective r b.1 s (level b.2) hs'
              (hlevel b.2) (h.symm.trans hbc.symm)
            · exact hsV (h' ▸ hVe _ hb.1 b.2)
            · exact absurd hb.1 (by simpa using h')
          · obtain ⟨e, top, hleg, rfl, -⟩ := (S a).strand_plaque r c s q hs' hq h.symm
            exact hsV (hVe r (by
              by_contra han
              exact Γ.annular_not_leg r e c top (by simpa using han) hleg) e)
        · obtain ⟨c, q, ⟨hq, hqW⟩, rfl⟩ := mem_iUnion.1 hy
          refine Or.inr ⟨fun hf => ?_, exists_carriesFrom_of_plaque hs hD hq fun r s hs' h =>
            hqW (hWe c q hq ⟨r, s, hs', hmix 0 a r c s hs' q hq h⟩)⟩
          obtain ⟨top, b, -, h⟩ := mem_iUnion.1 hf
          have h1 := ((S a).plaque_mem c q hq).2
          rw [← h] at h1
          cases top <;> simp [level] at h1
    obtain ⟨Q, W', hQ, hW', haQ, hSW, hQW⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
      (S a).isCompact_support hG.isOpen fun z hz => by
        obtain rfl : z.1 = a := hz.1
        exact hmem _ hz.2
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hQ a (haQ rfl)
    refine ⟨η, hη, fun t ht => ?_⟩
    set σ : ℝ → ℝ := fun s => a + (t - a) * Real.smoothTransition s with hσ
    have hσQ : ∀ s, σ s ∈ Q := fun s => hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [hσ, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _)
        (Real.smoothTransition.le_one s)) ht)
    have hσD : ∀ s, ∀ y ∈ W', (σ s, y) ∈ D := fun s y hy => hQW ⟨hσQ s, hy⟩
    have hσS : ∀ s, ∀ y ∈ (S a).support, (σ s, y) ∈ D := fun s y hy => hσD s y (hSW hy)
    obtain ⟨E, hE, hEf⟩ := (S a).exists_isomorphic_of_family (F := fun s => G (σ s)) hW' hSW
      (hG.contMDiffOn.comp
        (((contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun z hz => hσD z.1 z.2 hz.2)
      (fun y hy => by
        simp only [hσ, Real.smoothTransition.zero, mul_zero, add_zero]
        refine hG.apply_self y ?_
        simpa [hσ] using hσD 0 y hy)
      (fun s _ => ⟨injOn_of_carriesFrom hD (hmix a (σ s)) hG (hσS s), S (σ s),
        figure_of_carriesFrom hD hG (hσS s)⟩)
      (fun top c hc => (hfix _ (mem_iUnion.2 ⟨top, c, hc, rfl⟩)).mono fun y hy s => hy _)
    refine Relation.EqvGen.trans _ _ _ hE (hsame (hEf.trans ?_))
    have hσ1 : σ 1 = t := by simp [hσ]
    have h1 := figure_of_carriesFrom hD hG (hσS 1)
    rw [hσ1] at h1 ⊢
    exact h1.symm
  have hconst : IsLocallyConstant fun s : ℝ => (S t).SpaceIsotopic (S s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    obtain ⟨η, hη, hstep⟩ := hlocal a
    filter_upwards [Metric.ball_mem_nhds a hη] with s hs'
    have h := hstep s hs'
    exact propext ⟨fun h' => Relation.EqvGen.trans _ _ _ h' (Relation.EqvGen.symm _ _ h),
      fun h' => Relation.EqvGen.trans _ _ _ h' h⟩
  exact (hconst.apply_eq_of_preconnectedSpace t t').mp (Relation.EqvGen.refl _)

/-- **Ribbon motions are isotopies.** Let a family of diagrams over a surface on one coloured graph
depend smoothly on the time, with coupons that stand still and ribbons that stand still near their
ends, annuli excepted. Then the diagrams at any two times are isomorphic. Nothing is asked of the
curves and vectors at parameters outside `[0, 1]`. -/
theorem isomorphic_of_ribbon_motion (hs : IsSmoothFamily univ γ ν κ) {S : ℝ → SurfaceDiagram U A B}
    (hS : ∀ t, (S t).data = dataAt x γ ν κ t) (hκ : ∀ c t q, κ c (t, q) = κ c (0, q))
    (hend : ∀ r, Γ.annular r = false → ∀ e, ∀ᶠ s in 𝓝[Icc 0 1] (level e), ∀ t,
      γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s)) (t t' : ℝ) :
    (S t).SpaceIsotopic (S t') :=
  isomorphic_of_motion hs hS (fun c _ _ _ => Eventually.of_forall fun q' t => hκ c t q') hend t t'

end FurtherNotions.SurfaceDeformation

end
