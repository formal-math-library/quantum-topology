/-
The data of a closed presentation by a link with dots.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Complement
import Canon.Bridge.Proofs.Kirby.HollowBoundary
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Generator
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Inverse
import Canon.Lemmas.Kirby.DottedBasic

/-!
# The data of a closed presentation

A closed four-manifold presented by a link with dots is the union of a copy of the hollowed trace
and of a closed set, into whose interior a flow carries it and inside which a copy of a second
hollow ball is again carried into its own interior and receives the closed set in some time.  The
maps of the two hollow balls and of the handles come with inverses near these compact sets, and
the discs of either configuration are numbered.

## Main definitions

* `HandleCalculus.Presentation.Data`.

## Main results

* `HandleCalculus.Presentation.exists_data`.
-/

noncomputable section

open Set Metric Filter Function Canon
open scoped Manifold ContDiff Topology
open Kirby (secondCoord hollowBall hollowSphere IsDotConfiguration IsHollowCopy attachingMap)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The closed bidisc. -/
abbrev bidisc : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1

/-- A closed presentation: a hollowed trace with its inverses, the closing set with its flow, and
the second hollow ball. -/
structure Data (M : Type*) [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
    (o : Manifold.Orientation (𝓡 4) M) {m k : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3) (c : Fin k → ℂ) (ε : ℝ) where
  /-- The discs form a configuration. -/
  config : IsDotConfiguration (range c) ε
  /-- The discs are numbered once. -/
  injective : Injective c
  /-- The attaching regions keep off the discs. -/
  offDiscs : ∀ j p i, ε < ‖secondCoord (t j p : E4) - c i‖
  /-- The copy of the hollowed trace. -/
  φ : Kirby.Trace.hollow t (range c) ε → M
  /-- The map of the hollow ball. -/
  g : E4 → M
  /-- The maps of the handles. -/
  η : Fin m → ℂ × ℂ → M
  copy : IsHollowCopy t (range c) ε φ g η
  oriented : ∀ p ∈ hollowBall (range c) ε, (Manifold.Orientation.euclidean 4).PreservesAt o g p
  /-- The neighbourhood on which the map of the ball is inverted. -/
  ballNhds : Set E4
  /-- The inverse of the map of the ball. -/
  ginv : M → E4
  ginv_spec : IsInverseNhds 4 g (hollowBall (range c) ε) ballNhds ginv
  /-- The neighbourhoods on which the maps of the handles are inverted. -/
  handleNhds : Fin m → Set (ℂ × ℂ)
  /-- The inverses of the maps of the handles. -/
  ηinv : Fin m → M → ℂ × ℂ
  ηinv_spec : ∀ j, IsInverseNhds 4 (η j) bidisc (handleNhds j) (ηinv j)
  /-- The closing set. -/
  C : Set M
  isClosed_C : IsClosed C
  union : range φ ∪ C = univ
  inter : range φ ∩ C = φ '' {x | (x : Kirby.Trace t) ∈ Kirby.Trace.hollowBoundary t (range c) ε}
  /-- The number of discs of the second hollow ball. -/
  count' : ℕ
  /-- Their centres. -/
  c' : Fin count' → ℂ
  /-- Their radius. -/
  ε' : ℝ
  config' : IsDotConfiguration (range c') ε'
  injective' : Injective c'
  /-- The map of the second hollow ball. -/
  k : E4 → M
  /-- The neighbourhood on which it is inverted. -/
  topNhds : Set E4
  /-- Its inverse. -/
  kinv : M → E4
  kinv_spec : IsInverseNhds 4 k (hollowBall (range c') ε') topNhds kinv
  /-- The field of the closing flow. -/
  Θ : M → EuclideanSpace ℝ (Fin 4)
  /-- The closing flow. -/
  θ : ℝ → M → M
  contMDiff_Θ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Θ x⟩ : TangentBundle (𝓡 4) M)
  isFlow : IsFlowOf θ Θ
  mapsTo_C : ∀ s, 0 < s → MapsTo (θ s) C (interior C)
  mapsTo_top : ∀ s, 0 < s →
    MapsTo (θ s) (k '' hollowBall (range c') ε') (interior (k '' hollowBall (range c') ε'))
  top_subset : k '' hollowBall (range c') ε' ⊆ interior C
  reach : ∃ s, 0 < s ∧ MapsTo (θ s) C (interior (k '' hollowBall (range c') ε'))

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 n} {d : Set (Fin n)}

/-- A closed presentation gives its data; the dotted components are numbered by `a`, the others
by `f`. -/
theorem exists_data (h : Kirby.IsDottedPresentation L d M o) :
    ∃ (T : Knot.Tube L.toLink) (c : Fin n → ℂ) (ε : ℝ) (m k : ℕ) (f : Fin m ↪ Fin n)
      (a : Fin k ↪ Fin n), range f = dᶜ ∧ range a = d ∧
      (∀ i ∈ d, L.framing i = 0 ∧ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
        {x : S3 | ‖secondCoord x - c i‖ ≤ ε}) ∧
      (∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      Nonempty (Data M o (fun j => attachingMap T (f j)) (c ∘ a) ε) := by
  classical
  obtain ⟨-, T, c, ε, m, f, hcfg, hf, hdot, hlk, φ, g, η, hφ, hgφ, hgs, hgo, hηφ, hηs, hηb,
    hend⟩ := h
  have hint : ∀ x : M, (𝓡 4).IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  have hfd : ∀ j, f j ∉ d := fun j => hf.subset (mem_range_self j)
  rcases hend with ⟨-, hbd, -⟩ | ⟨-, S', ε', ψ, hcfg', hψ, hun, hin, -, hcopy⟩
  · -- a handlebody has a boundary
    obtain ⟨T', -, ⟨e₁⟩⟩ := Kirby.Trace.exists_tube_homeomorph_hollowBoundary hcfg hf hdot hlk
    obtain ⟨x, hx⟩ := Kirby.Trace.exterior_nonempty (attachingMap T')
      fun i j p q e => Kirby.attachingMap_injective T' i j p q e
    set y := e₁ ⟨_, Or.inl ⟨x, hx, rfl⟩⟩
    have := hbd.ge (mem_image_of_mem φ (x := ⟨y.1, y.2.1⟩) y.2)
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at this
    exact this.elim
  -- the dotted components have different discs
  have hcinj : InjOn c d := fun i hi j hj hij => by
    have hx : T i (0, 0) ∈ T j '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
      rw [(hdot j hj).2, ← hij, ← (hdot i hi).2]
      exact mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_self zero_le_one⟩
    obtain ⟨⟨s, b⟩, -, hb⟩ := hx
    exact (T.injective hb).1.symm
  set a : Fin (Fintype.card d) ↪ Fin n :=
    (Fintype.equivFin d).symm.toEmbedding.trans (Embedding.subtype _)
  have ha : range a = d := by
    ext i
    exact ⟨fun ⟨l, hl⟩ => hl ▸ ((Fintype.equivFin d).symm l).2,
      fun hi => ⟨Fintype.equivFin d ⟨i, hi⟩, by simp [a]⟩⟩
  have hmem : ∀ j p, (attachingMap T (f j) p : E4) ∈ hollowBall (c '' d) ε := fun j p =>
    Kirby.attachingMap_mem_hollowBall T (fun i hi => (hdot i hi).2) (hfd j) p
  generalize hSd : c '' d = S at *
  obtain rfl : S = range (c ∘ a) := by rw [← hSd, range_comp, ha]
  -- the same for the closing piece
  obtain ⟨k, θ, hks, hkb, hkinj, hθ, hθ0, hθadd, hθC, hθY, hkC, s₀, hs₀⟩ := hcopy
  obtain ⟨Θ, hΘ, hflow⟩ := exists_field_isFlowOf hθ hθ0 hθadd
  obtain ⟨k', c', hc'inj, hc'⟩ : ∃ (k' : ℕ) (c' : Fin k' → ℂ), Injective c' ∧ range c' = S' :=
    ⟨_, fun l => (hcfg'.1.toFinset.equivFin.symm l : ℂ),
      Subtype.val_injective.comp hcfg'.1.toFinset.equivFin.symm.injective, by
      ext z
      exact ⟨fun ⟨l, hl⟩ => hl ▸ hcfg'.1.mem_toFinset.1 (Finset.coe_mem _),
        fun hz => ⟨hcfg'.1.toFinset.equivFin ⟨z, hcfg'.1.mem_toFinset.2 hz⟩, by simp⟩⟩⟩
  subst hc'
  let θh : ℝ → M ≃ₜ M := fun s =>
    { toFun := θ s
      invFun := θ (-s)
      left_inv := fun x => by rw [← hθadd, neg_add_cancel, hθ0]
      right_inv := fun x => by rw [← hθadd, add_neg_cancel, hθ0]
      continuous_toFun := hθ.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hθ.continuous.comp (continuous_const.prodMk continuous_id) }
  have hθs : ∀ s, ContMDiff (𝓡 4) (𝓡 4) ∞ (θ s) := fun s =>
    hθ.comp (contMDiff_const.prodMk contMDiff_id)
  let F₁ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M :=
    { toEquiv := (θh 1).toEquiv, contMDiff_toFun := hθs 1, contMDiff_invFun := hθs (-1) }
  set k₁ : E4 → M := θ 1 ∘ k
  have hk₁ : k₁ '' hollowBall (range c') ε' = θ 1 '' (k '' hollowBall (range c') ε') :=
    image_comp _ _ _
  have hk₁int : interior (k₁ '' hollowBall (range c') ε') =
      θ 1 '' interior (k '' hollowBall (range c') ε') := by
    rw [hk₁]; exact ((θh 1).image_interior _).symm
  have hcopy' : IsHollowCopy (fun j => attachingMap T (f j)) (range (c ∘ a)) ε φ g η :=
    ⟨hφ, hgφ, hηφ, fun j => Kirby.continuous_attachingMap T (f j), fun i j p q e => by
      obtain ⟨h1, h2⟩ := Kirby.attachingMap_injective T _ _ p q e
      exact ⟨f.injective h1, h2⟩, hmem⟩
  obtain ⟨U, ginv, hginv⟩ := exists_inverse_nhds (n := 4)
    (Kirby.isCompact_hollowBall (range (c ∘ a)) ε)
    (fun p hp => hgs p hp (Or.inr (hint _))) (fun p hp => by
      obtain ⟨A, hA, -⟩ := hgo p hp (Or.inr (hint _))
      exact (funext hA : ⇑A = _) ▸ A.bijective)
    hcopy'.injOn_ball
  choose V ηinv hηinv using fun j => exists_inverse_nhds (n := 4)
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))
    (fun q hq => hηs j q hq (Or.inr (hint _))) (fun q hq => hηb j q hq (Or.inr (hint _)))
    fun p hp q hq e => (hcopy'.handle_eq hp hq e).2
  obtain ⟨U', kinv, hkinv⟩ := exists_inverse_nhds (n := 4)
    (Kirby.isCompact_hollowBall (range c') ε')
    (f := k₁) (fun p hp => (hθs 1).contMDiffAt.comp p (hks p hp)) (fun p hp =>
      Manifold.bijective_mfderiv_comp_diffeomorph (by simp) F₁
        ((hks p hp).mdifferentiableAt (by simp))
        (hkb p hp))
    ((θh 1).injective.comp_injOn hkinj)
  refine ⟨T, c, ε, m, _, f, a, hf, ha, hdot, hlk, ?_⟩
  have hcomm : ∀ s x, θ s (θ 1 x) = θ 1 (θ s x) := fun s x => by rw [← hθadd, add_comm, hθadd]
  have hmove : ∀ s, 0 < s → MapsTo (θ s) (k₁ '' hollowBall (range c') ε')
      (interior (k₁ '' hollowBall (range c') ε')) := by
    rintro s hs _ ⟨p, hp, rfl⟩
    rw [hk₁int]
    exact ⟨θ s (k p), hθY s hs (mem_image_of_mem k hp), (hcomm s (k p)).symm⟩
  exact ⟨{
    config := hcfg
    injective := fun i j e => a.injective (hcinj (ha.subset (mem_range_self i))
      (ha.subset (mem_range_self j)) e)
    offDiscs := fun j p i => by
      by_contra hle
      have hi : a i ∈ d := ha.subset (mem_range_self i)
      obtain ⟨⟨s, b⟩, -, hsb⟩ := (hdot (a i) hi).2.symm.subset
        (show ‖secondCoord (attachingMap T (f j) p : E4) - c (a i)‖ ≤ ε from not_lt.1 hle)
      exact hfd j ((T.injective hsb).1 ▸ hi)
    φ := φ
    g := g
    η := η
    copy := hcopy'
    oriented := fun p hp => hgo p hp (Or.inr (hint _))
    ballNhds := U
    ginv := ginv
    ginv_spec := hginv
    handleNhds := V
    ηinv := ηinv
    ηinv_spec := hηinv
    C := range ψ
    isClosed_C := hψ.isClosed_range
    union := hun
    inter := hin
    count' := k'
    c' := c'
    ε' := ε'
    config' := hcfg'
    injective' := hc'inj
    k := k₁
    topNhds := U'
    kinv := kinv
    kinv_spec := hkinv
    Θ := Θ
    θ := θ
    contMDiff_Θ := hΘ
    isFlow := hflow
    mapsTo_C := hθC
    mapsTo_top := hmove
    top_subset := by
      rw [hk₁]
      rintro _ ⟨x, hx, rfl⟩
      exact hθC 1 one_pos (hkC hx)
    reach := ⟨max s₀ 0 + 2, by positivity, fun x hx => by
      rw [hk₁int]
      refine ⟨θ (max s₀ 0 + 1) x, ?_, by rw [← hθadd]; ring_nf⟩
      rw [show max s₀ 0 + 1 = (max s₀ 0 - s₀ + 1) + s₀ by ring, hθadd]
      exact hθY _ (by linarith [le_max_left s₀ 0]) (hs₀ hx)⟩ }⟩

end HandleCalculus.Presentation

end
