/-
Surfaces between two links and open embeddings.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Orientation
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Equations

/-!
# Surfaces between two links

A surface in the product of the line with a closed 3-manifold is cut at two times near which it
stands still.  The bordism between the two links depends only on the points of the surface, up to
isomorphisms, and it is kept by open embeddings which change only the time near the ends.

## Main definitions

* `FurtherProofs.Orbifold.Ground.LinkSlice G 𝒮`: links with their closed three-orbifolds.
* `FurtherProofs.Orbifold.Ground.LinkSlice.neck`: the neck at a time.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsSurface.exists_isIsomorphism_of_isCompact`: any necks.
* `FurtherProofs.Orbifold.Bordism.IsSurface.exists_isIsomorphism_of_zeros`: necks at two times.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace SliceType
open SingularCube (IsSubmanifoldAt IsSurface)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

namespace Ground

/-- A link which is that of the ground near the region, with its closed three-orbifold. -/
structure LinkSlice (G : Ground Y) (𝒮 : Type*) [SliceType 𝒮] where
  /-- The link. -/
  link : ConeStructure (𝓡 3) Y
  subset_agreeSet : closure G.region ⊆ G.link.agreeSet link
  /-- The closed three-orbifold. -/
  slice : 𝒮
  /-- Its points are those of the manifold. -/
  point : (datum slice).Slice ≃ₜ Y
  isSlice : G.IsSlice link (datum slice) point

variable {G : Ground Y} {𝒮 : Type*} [SliceType 𝒮]

/-- The neck at the time `s`. -/
def LinkSlice.neck (K : G.LinkSlice 𝒮) (E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)) (s : ℝ)
    {ε : ℝ} (hε : 0 < ε) : OpenPartialHomeomorph (ℝ × (datum K.slice).Slice) (ConeManifold E) :=
  graphNeck (Homeomorph.refl (ℝ × Y)) K.point (.const Y s) hε

theorem LinkSlice.neck_apply (K : G.LinkSlice 𝒮)
    (E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)) (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : ℝ × (datum K.slice).Slice) : K.neck E s hε p = (s + ε * p.1, K.point p.2) :=
  rfl

section

variable (K : G.LinkSlice 𝒮) (E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)) (s : ℝ) {ε : ℝ}
  (hε : 0 < ε)

theorem LinkSlice.isGraphNeck_neck : IsGraphNeck (M := ConeManifold E) (Homeomorph.refl (ℝ × Y))
    K.point (fun _ => s) ε (K.neck E s hε) :=
  isGraphNeck_graphNeck (Homeomorph.refl (ℝ × Y)) K.point (.const Y s) hε

theorem LinkSlice.closure_target_neck :
    closure (K.neck E s hε).target ⊆ (Icc (s - ε) (s + ε) ×ˢ univ : Set (ℝ × Y)) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_Icc.prod isClosed_univ)
  obtain ⟨p, hp, rfl⟩ := (K.neck E s hε).surjOn hx
  have h2 : p.1 ∈ Ioo (-1 : ℝ) 1 := ((K.isGraphNeck_neck E s hε).source_eq.le hp).1
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · show s - ε ≤ s + ε * p.1
    nlinarith [h2.1]
  · show s + ε * p.1 ≤ s + ε
    nlinarith [h2.2]

end

/-- The neck lies where the surface stands still. -/
theorem LinkSlice.isNeck {K : G.LinkSlice 𝒮} {E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
    {s ε : ℝ} (hε : 0 < ε) (hE : Icc (s - ε) (s + ε) ×ˢ univ ⊆ K.link.stillSet E) :
    G.IsNeck (datum K.slice) (K.neck E s hε) :=
  ⟨K.link, K.point, .const Y s, ε, K.isSlice, contMDiff_const, hε, K.isGraphNeck_neck E s hε,
    (K.closure_target_neck E s hε).trans hE⟩

end Ground

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- Equations which do not depend on the time, after a change of the time. -/
private theorem ConeStructure.isConformalAt_of_time {C : ConeStructure (𝓡 3) Y}
    {E E' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)} {φ : ℝ × Y → ℝ × Y} {p : ℝ × Y}
    (hp : p ∈ C.stillSet E) (hp' : φ p ∈ C.stillSet E')
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ)
    (h : ∀ᶠ q in 𝓝 p, (φ q).2 = q.2) {k : E.Index} {l : E'.Index} (hk : p ∈ E.source k)
    (hl : φ p ∈ E'.source l) :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (E'.equation l ∘ φ) (E.equation k) p := by
  obtain ⟨m, k', hm, hk', h1⟩ := hp
  obtain ⟨m', l', hm', hl', h2⟩ := hp'
  rw [h.self_of_nhds] at hm'
  have h3 := ((E'.isEquationSystem.isConformalAt hl hl').trans h2).comp hφ
  have h4 := (C.isEquationSystem.isConformalAt hm' hm).comp (φ := (Prod.snd : ℝ × Y → Y))
    (contMDiff_snd (I := 𝓘(ℝ, ℝ)))
  exact (h3.trans (h4.congr (h.mono fun q hq => congrArg (C.equation m') hq) .rfl)).trans
    (h1.symm.trans (E.isEquationSystem.isConformalAt hk' hk))

variable [ConnectedSpace Y] {G : Ground Y} {𝒮 : Type*} [SliceType 𝒮]
  {E E' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}

/-- **Open embeddings which carry one surface to another** give isomorphic bordisms.  Off a compact
set `A` they change only the time, and there the surfaces stand still. -/
theorem Bordism.IsSurface.exists_isIsomorphism_of_isCompact {N N' : 𝒮} [Nonempty (datum N).Slice]
    {X X' : Bordism (fun _ : Unit => N) fun _ : Unit => N'} {U U' : Set (ℝ × Y)}
    {c : OpenPartialHomeomorph (ℝ × (datum N).Slice) (ConeManifold E)}
    {c' : OpenPartialHomeomorph (ℝ × (datum N').Slice) (ConeManifold E)}
    {d : OpenPartialHomeomorph (ℝ × (datum N).Slice) (ConeManifold E')}
    {d' : OpenPartialHomeomorph (ℝ × (datum N').Slice) (ConeManifold E')}
    (hX : X.IsSurface G (U : Set (ConeManifold E)) (fun _ => c) fun _ => c')
    (hX' : X'.IsSurface G (U' : Set (ConeManifold E')) (fun _ => d) fun _ => d')
    {φ : ℝ × Y → ℝ × Y}
    (hφ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ) (hi : Injective φ)
    (h0 : ∀ p, p ∈ E.zeros ↔ φ p ∈ E'.zeros) (hφU : φ '' U = U')
    (hφG : ∀ p, (φ p).2 ∈ G.core → p.2 ∈ G.core) {A W : Set (ℝ × Y)} (hA : IsCompact A)
    (hφA : ∀ p ∉ A, (∀ᶠ q in 𝓝 p, (φ q).2 = q.2) ∧
      ∃ C : ConeStructure (𝓡 3) Y, p ∈ C.stillSet E ∧ φ p ∈ C.stillSet E') (hW : IsOpen W)
    (hAW : A ⊆ W) (hWU : W ⊆ U) (hWG : ∀ p : ℝ × Y, p.2 ∈ G.core → p ∉ W ∧ ∃ θ : ℝ → ℝ,
      ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ ∀ᶠ q in 𝓝 p, φ q = (θ q.1, q.2))
    (hc : ∀ p ∈ c.source, c p ∉ W ∧ φ (c p) = d p)
    (hc' : ∀ p ∈ c'.source, c' p ∉ W ∧ φ (c' p) = d' p) : ∃ i V, X.IsIsomorphism X' i V := by
  have hs (p : ℝ × Y) :
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ p) :=
    ((hφ p).mfderivToContinuousLinearEquiv (by simp)).surjective
  let B : Set (ℝ × Y) := E.agreeSet (E'.comap hφ.contMDiff hs)
  have hB : IsOpen B := E.isOpen_agreeSet _
  have hBA : Bᶜ ⊆ A := fun p hp => by
    by_contra hpA
    obtain ⟨h3, C, hC, hC'⟩ := hφA p hpA
    obtain ⟨k, hk⟩ := E.exists_mem_source p
    obtain ⟨l, hl⟩ := E'.exists_mem_source (φ p)
    exact hp ⟨k, l, hk, hl, ConeStructure.isConformalAt_of_time hC hC' hφ.contMDiff h3 hk hl⟩
  obtain ⟨j, hj, hjl, hjW, hjV⟩ := ConeManifold.exists_isLocalDiffeomorphAt (C := E) (C' := E') hφ
    hi h0 hW hB (hA.of_isClosed_subset hB.isClosed_compl hBA) (hBA.trans hAW) fun p hp k l hk hl =>
      ConeStructure.isConformalAt_of_mem_agreeSet hp hk hl
  obtain ⟨T, F, u, hF, hcF, hcF', hu⟩ := hX.exists_isEmbedded
  obtain ⟨T', F', u', hF', hdF, hdF', hu'⟩ := hX'.exists_isEmbedded
  have h3 (p) (hp : p ∈ c.source) : j (c p) = d p :=
    (hjW _ (hc p hp).1).self_of_nhds.trans (hc p hp).2
  have h4 (p) (hp : p ∈ c'.source) : j (c' p) = d' p :=
    (hjW _ (hc' p hp).1).self_of_nhds.trans (hc' p hp).2
  have h5 : G.KeepsCore j :=
    { mem_core := fun {p} _ hp => by
        by_contra h5
        obtain ⟨q, hq, h6⟩ := (hjV {p | p.2 ∉ G.core} fun p hp h =>
          (hWG p h).1 hp).le (mem_image_of_mem j h5)
        exact hq (hφG q (h6 ▸ hp))
      exists_eventually_eq := fun {p} _ hp => by
        obtain ⟨h5, θ, hθ, hθ', h6⟩ := hWG p hp
        exact ⟨θ, hθ, hθ', ((hjW p h5).and h6).mono fun q hq => hq.1.trans hq.2⟩ }
  have h6 : T.IsPositive T' j := by
    have h7 := (hcF ()).agreesAlong.symm.trans (hdF ()).agreesAlong
    have h8 : c.target.Nonempty := by
      obtain ⟨y⟩ := ‹Nonempty (datum N).Slice›
      exact ⟨_, c.map_source (x := (0, y)) ((hcF ()).source_eq.ge
        ⟨⟨neg_one_lt_zero, one_pos⟩, trivial⟩)⟩
    first
      | refine isPositive_of_isPreconnected (fun p _ => hjl p) ?_ c.open_target ?_ ?_
      | refine T.isPositive_of_isPreconnected (fun p _ => hjl p) ?_ c.open_target ?_ ?_
      | refine T'.isPositive_of_isPreconnected (fun p _ => hjl p) ?_ c.open_target ?_ ?_
    · rw [hj]
      exact isPreconnected_univ (α := ℝ × Y)
    · exact h8.imp fun p hp => ⟨hj.ge trivial, hp⟩
    refine (h7.of_eqOn ?_ ?_).isPositive
    · intro p hp
      refine ⟨hp.2, ?_⟩
      obtain ⟨q, hq, rfl⟩ := c.surjOn hp.2
      show c.symm (c q) ∈ d.source
      rw [c.left_inv hq]
      exact (hdF ()).source_eq.ge ((hcF ()).source_eq.le hq)
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := c.surjOn hp.2
      exact (h3 q hq).trans (congrArg d (c.left_inv hq).symm)
  exact hX.exists_isIsomorphism hX' h5 hF.isPositiveOver hF'.isPositiveOver h6
    (fun p _ => hj.ge trivial) ((hjV U hWU).trans hφU) (fun _ p hp _ => h3 p hp)
    fun _ p hp _ => h4 p hp

variable {K K' : G.LinkSlice 𝒮} {X X' : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice}

/-- **Open embeddings which carry one surface to another** give isomorphic bordisms.  Near the ends
and over the region they change only the time, and there the surfaces stand still. -/
theorem Bordism.IsSurface.exists_isIsomorphism_of_zeros {s s' t t' ε ε' δ δ' : ℝ} {hε : 0 < ε}
    {hε' : 0 < ε'} {hδ : 0 < δ} {hδ' : 0 < δ'}
    (hX : X.IsSurface G (Ioo s s' ×ˢ univ : Set (ℝ × Y)) (fun _ => K.neck E s hε)
      fun _ => K'.neck E s' hε')
    (hX' : X'.IsSurface G (Ioo t t' ×ˢ univ : Set (ℝ × Y)) (fun _ => K.neck E' t hδ)
      fun _ => K'.neck E' t' hδ') {φ : ℝ × Y → ℝ × Y}
    (hφ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ) (hi : Injective φ)
    (h0 : ∀ p, p ∈ E.zeros ↔ φ p ∈ E'.zeros)
    (hφU : φ '' (Ioo s s' ×ˢ univ) = Ioo t t' ×ˢ univ)
    (hφG : ∀ p, (φ p).2 ∈ G.core → p.2 ∈ G.core) {a b : ℝ} (ha : s + ε < a) (hb : b < s' - ε')
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t)
    (hφθ : ∀ p, p.1 < a ∨ b < p.1 ∨ p.2 ∈ G.region → (∀ᶠ q in 𝓝 p, φ q = (θ q.1, q.2)) ∧
      ∃ C : ConeStructure (𝓡 3) Y, p ∈ C.stillSet E ∧ φ p ∈ C.stillSet E')
    (h1 : ∀ r ∈ Ioo (-1 : ℝ) 1, θ (s + ε * r) = t + δ * r)
    (h2 : ∀ r ∈ Ioo (-1 : ℝ) 1, θ (s' + ε' * r) = t' + δ' * r) :
    ∃ i V, X.IsIsomorphism X' i V := by
  have : Nonempty (datum K.slice).Slice := K.point.surjective.nonempty
  refine hX.exists_isIsomorphism_of_isCompact hX' hφ hi h0 hφU hφG
    (A := (Icc a b ×ˢ univ) \ univ ×ˢ G.region) (W := Ioo (s + ε) (s' - ε') ×ˢ G.coreᶜ)
    ((isCompact_Icc.prod isCompact_univ).diff (isOpen_univ.prod G.isOpen_region)) (fun p hp => ?_)
    (isOpen_Ioo.prod G.isClosed_core.isOpen_compl)
    (fun p hp => ⟨⟨ha.trans_le hp.1.1.1, hp.1.1.2.trans_lt hb⟩,
      fun h => hp.2 ⟨trivial, G.core_subset h⟩⟩)
    (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩)
    (fun p hp => ⟨fun h => h.2 hp, θ, hθ, hθ', (hφθ p (.inr (.inr (G.core_subset hp)))).1⟩)
    (fun p hp => ?_) fun p hp => ?_
  · obtain ⟨h3, h4⟩ := hφθ p (by
      by_contra! h
      exact hp ⟨⟨⟨h.1, h.2.1⟩, trivial⟩, fun h' => h.2.2 h'.2⟩)
    exact ⟨h3.mono fun q hq => by rw [hq], h4⟩
  · have hp1 : p.1 ∈ Ioo (-1 : ℝ) 1 := ((K.isGraphNeck_neck E s hε).source_eq.le hp).1
    have h3 : s + ε * p.1 < s + ε := by nlinarith [hp1.2]
    exact ⟨fun h => (h3.trans h.1.1).false,
      (hφθ _ (.inl (h3.trans ha))).1.self_of_nhds.trans (Prod.ext (h1 _ hp1) rfl)⟩
  · have hp1 : p.1 ∈ Ioo (-1 : ℝ) 1 := ((K'.isGraphNeck_neck E s' hε').source_eq.le hp).1
    have h3 : s' - ε' < s' + ε' * p.1 := by nlinarith [hp1.1]
    exact ⟨fun h => (h3.trans h.1.2).false,
      (hφθ _ (.inr (.inl (hb.trans h3)))).1.self_of_nhds.trans (Prod.ext (h2 _ hp1) rfl)⟩

end FurtherProofs.Orbifold
