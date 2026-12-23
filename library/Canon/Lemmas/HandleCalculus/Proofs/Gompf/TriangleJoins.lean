/-
The fibres over the triangles of a triangulated four-manifold are joined.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CoveredFibre
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalJoins

/-!
# Joining the fibres over the triangles

Let a map of closed four-manifolds be standard over the edges of a triangulation and regular over
its triangles.  By a small change off the part over the triangles, the part over each triangle comes
to lie in a connected set that is mapped into a given tube of the triangle.

## Main result

* `HandleCalculus.Gompf.exists_joined_triangles`
-/

open Set Function Filter Topology Relation Metric
open HandleCalculus.Wall (ClosedFour)
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A chain uses finitely many pairs. -/
theorem exists_finite_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : ReflTransGen R a b) : ∃ L : Set (α × α), L.Finite ∧ (∀ p ∈ L, R p.1 p.2) ∧
      ReflTransGen (fun x y => (x, y) ∈ L) a b := by
  induction h with
  | refl => exact ⟨∅, finite_empty, by simp, .refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨L, hL, hLR, hab⟩ := ih
    refine ⟨insert (b, c) L, hL.insert _, ?_,
      (ReflTransGen.mono (fun x y h => .inr h) _ _ hab).tail (.inl rfl)⟩
    rintro p (rfl | hp)
    exacts [hbc, hLR p hp]

/-- Chains between finitely many points use finitely many pairs. -/
theorem exists_finite_forall_reflTransGen {α : Type*} {R : α → α → Prop} {P : Set α}
    (hP : P.Finite) (h : ∀ a ∈ P, ∀ b ∈ P, ReflTransGen R a b) :
    ∃ L : Set (α × α), L.Finite ∧ (∀ p ∈ L, R p.1 p.2) ∧
      ∀ a ∈ P, ∀ b ∈ P, ReflTransGen (fun x y => (x, y) ∈ L) a b := by
  choose! L hL hLR hab using fun a ha b hb => exists_finite_of_reflTransGen (h a ha b hb)
  refine ⟨⋃ a ∈ P, ⋃ b ∈ P, L a b, hP.biUnion fun a ha => hP.biUnion fun b hb => hL a ha b hb,
    fun p hp => ?_, fun a ha b hb => ReflTransGen.mono (fun x y h =>
      mem_iUnion₂.2 ⟨a, ha, mem_iUnion₂.2 ⟨b, hb, h⟩⟩) _ _ (hab a ha b hb)⟩
  obtain ⟨a, ha, b, hb, hp⟩ : ∃ a ∈ P, ∃ b ∈ P, p ∈ L a b := by simpa using hp
  exact hLR a ha b hb p hp

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

/-- The part over a triangle is locally connected. -/
theorem exists_isPreconnected_mem_nhdsWithin {f : C(M.carrier, N.carrier)} {s : T.Simplex 2}
    {φ : CellModel 2 2 → N.carrier} (hφ : IsSimplexTube s φ) {a : M.carrier}
    (ha : f a ∈ φ '' {p | p.2 = 0})
    (hr : IsStandardAt f (f a) ∨ IsRegularOver f (T.simplex s.1) a) :
    ∃ C, IsPreconnected C ∧ a ∈ C ∧ MapsTo f C (φ '' {p | p.2 = 0}) ∧
      C ∈ 𝓝[f ⁻¹' (φ '' {p | p.2 = 0})] a := by
  rcases hr with h | ⟨ψ, hψ, hψs, haψ, hf, hd⟩
  · have : Nonempty M.carrier := ⟨a⟩
    obtain ⟨U, hU, haU, hfU⟩ := IsStandardOver.exists_isOpen f.continuous (A := {f a})
      fun q hq => mem_singleton_iff.1 hq ▸ h
    obtain ⟨g, hfg, hgf, hg⟩ := hfU.exists_inverse hU
    obtain ⟨⟨x₀, v₀⟩, hv₀, hx₀⟩ := ha
    obtain rfl : v₀ = 0 := hv₀
    have hφc := hφ.isLocalDiffeomorph.contMDiff.continuous
    have hj : Continuous fun x : EuclideanSpace ℝ (Fin 2) => φ (x, 0) :=
      hφc.comp (by fun_prop)
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hU.preimage hj) x₀
      (show φ (x₀, 0) ∈ U from hx₀ ▸ haU rfl)
    have hC : ∀ x ∈ ball x₀ ε, f (g (φ (x, 0))) = φ (x, 0) := fun x hx => hfg _ (hεU hx)
    refine ⟨(fun x => g (φ (x, 0))) '' ball x₀ ε, (convex_ball x₀ ε).isPreconnected.image _
      fun x hx => (ContinuousAt.comp (f := fun x => φ (x, 0))
        (hg _ (hεU hx)).1.contMDiffAt.continuousAt hj.continuousAt).continuousWithinAt,
      ⟨x₀, mem_ball_self hε, ?_⟩, ?_, ?_⟩
    · show g (φ (x₀, 0)) = a
      rw [hx₀]
      exact hgf a (haU rfl)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, 0), rfl, (hC x hx).symm⟩
    · have h1 : φ '' (ball x₀ ε ×ˢ univ) ∩ U ∈ 𝓝 (f a) := Filter.inter_mem
        ((hφ.isLocalDiffeomorph.isOpenMap _ (isOpen_ball.prod isOpen_univ)).mem_nhds
          ⟨(x₀, 0), ⟨mem_ball_self hε, trivial⟩, hx₀⟩) (hU.mem_nhds (haU rfl))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (f.continuous.continuousAt.preimage_mem_nhds h1)]
        with y ⟨⟨x, v⟩, hv, hx⟩ ⟨⟨p, hp, hpy⟩, hyU⟩
      obtain rfl : v = 0 := hv
      obtain rfl := hφ.injective (hpy.trans hx.symm)
      exact ⟨x, hp.1, (congrArg g hx).trans (hgf y hyU)⟩
  · have hzero : ∀ z, f z ∈ range ψ → f z ∈ T.simplex s.1 → (invFun ψ (f z)).2 = 0 := by
      rintro z ⟨p, hp⟩ hz
      rw [← hp, leftInverse_invFun hψ.injective]
      exact (hψs p).1 (hp ▸ hz)
    have hsφ : φ '' {p | p.2 = 0} ⊆ T.simplex s.1 := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hφ.mem_simplex_iff p).2 hp
    have haφ : f a ∈ range φ := image_subset_range _ _ ha
    have hn : ∀ᶠ z in 𝓝 a, ContMDiffAt (𝓡∂ 4) (𝓡 2) ∞ (fun z => (invFun ψ (f z)).2) z := by
      filter_upwards [hf, (hψ.isOpen_range.preimage f.continuous).mem_nhds haψ] with z hz hzψ
      exact contMDiffAt_snd.comp z (hψ.contMDiffAt_invFun_comp hz hzψ)
    obtain ⟨c, hc, hc0, hcU, hcy⟩ := exists_disc_of_surjective_mfderiv (k := 2)
      BoundarylessManifold.isInteriorPoint hn hd (by simp) (Filter.inter_mem
        ((hψ.isOpen_range.preimage f.continuous).mem_nhds haψ)
        ((hφ.isOpen_range.preimage f.continuous).mem_nhds haφ))
    refine ⟨range c, isPreconnected_range hc.continuous, ⟨0, hc0⟩, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨⟨⟨q, hq⟩, ⟨p, hp⟩⟩, ht⟩ := hcU t
      refine ⟨p, (hφ.mem_simplex_iff p).1 ?_, hp⟩
      rw [hp, ← hq, hψs, ← leftInverse_invFun hψ.injective q, hq, ht]
      exact hzero a haψ (hsφ ha)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hcy,
        mem_nhdsWithin_of_mem_nhds ((hψ.isOpen_range.preimage f.continuous).mem_nhds haψ)]
        with y hy h1 h2
      exact h1 ((hzero y h2 (hsφ hy)).trans (hzero a haψ (hsφ ha)).symm)

/-- **The fibres over the triangles are joined.**  Let a surjective map be standard over the edges,
and at each point over a triangle standard or regular.  Let the target be covered by balls about
points `w k` over which the map is standard, the parts over which lie in connected open sets `V k`
that are mapped into the balls.  The map is homotopic to one with the same part over the triangles,
for which the part over the tube `φ s` of each triangle lies in a connected set that is mapped into
the tube. -/
theorem exists_joined_triangles (hT : T.IsOfClass (𝓡∂ 4) ∞) {f : C(M.carrier, N.carrier)}
    (hf : Surjective f) (hs : IsStandardOver f (skeleton T 2))
    (hr : ∀ (s : T.Simplex 2) (y : M.carrier), f y ∈ T.simplex s.1 →
      IsStandardAt f (f y) ∨ IsRegularOver f (T.simplex s.1) y)
    {κ : Type*} {w : κ → N.carrier} (hw : ∀ k, IsStandardAt f (w k)) {r : κ → ℝ}
    (hr0 : ∀ k, 0 < r k) (hrw : ∀ k, ∀ x ∈ coordsBall T (w k) (r k), carrier T (w k) ⊆ carrier T x)
    {V : κ → Set M.carrier} (hV : ∀ k, IsOpen (V k)) (hVc : ∀ k, IsPreconnected (V k))
    (hVr : ∀ k, MapsTo f (V k) (coordsBall T (w k) (r k))) (hVw : ∀ k, f ⁻¹' {w k} ⊆ V k)
    (hcov : ∀ q : N.carrier, ∃ k, ∃ U ∈ 𝓝 q, U ⊆ coordsBall T (w k) (r k) ∧ f ⁻¹' U ⊆ V k)
    {φ : T.Simplex 2 → CellModel 2 2 → N.carrier} (hφ : ∀ s, IsSimplexTube s (φ s)) :
    ∃ (g : C(M.carrier, N.carrier)) (F : f.Homotopy g),
      (∀ t x, F (t, x) = f x ∨ ∃ k, x ∈ V k ∧ F (t, x) ∈ coordsBall T (w k) (r k)) ∧
      (∀ x, f x ∈ skeleton T 3 ∨ g x ∈ skeleton T 3 → g =ᶠ[𝓝 x] f) ∧
      ∀ s, ∃ D, IsPreconnected D ∧ g ⁻¹' (φ s '' (closedBall 0 1 ×ˢ {0})) ⊆ D ∧
        MapsTo g D (range (φ s)) := by
  classical
  have : LocallyConnectedSpace N.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) N.carrier
  -- pairs of points that can be joined
  let R (s : T.Simplex 2) (a b : M.carrier) : Prop := ∃ (k : κ) (Ω : Set N.carrier), IsOpen Ω ∧
    IsPreconnected Ω ∧ Ω ⊆ coordsBall T (w k) (r k) ∧ Ω ⊆ range (φ s) ∧ a ∈ V k ∩ f ⁻¹' Ω ∧
      b ∈ V k ∩ f ⁻¹' Ω
  let Q (s : T.Simplex 2) : Set N.carrier := φ s '' (closedBall 0 1 ×ˢ {0})
  have hQc : ∀ s, IsPreconnected (Q s) := fun s =>
    ((convex_closedBall _ _).prod (convex_singleton _)).isPreconnected.image _
      (hφ s).isLocalDiffeomorph.contMDiff.continuous.continuousOn
  have hQφ : ∀ s, Q s ⊆ φ s '' {p | p.2 = 0} := fun s => image_mono fun p hp => hp.2
  have hφD : ∀ s, φ s '' {p | p.2 = 0} ⊆ T.simplex s.1 := by
    rintro s _ ⟨p, hp, rfl⟩
    exact ((hφ s).mem_simplex_iff p).2 hp
  have hφK : ∀ s, φ s '' {p | p.2 = 0} ⊆ skeleton T 3 := fun s q hq =>
    (Finset.card_le_card (mem_simplex_iff_carrier_subset.1 (hφD s hq))).trans s.2.2.le
  have hchain : ∀ s a b, f a ∈ Q s → f b ∈ Q s → ReflTransGen (R s) a b := fun s a b ha hb => by
    refine (hQc s).induction₂' (fun y y' => ∀ a b, f a = y → f b = y' → ReflTransGen (R s) a b)
      (fun y hy => ?_) (fun x y z _ _ _ h1 h2 a b ha hb => ?_) ha hb a b rfl rfl
    · obtain ⟨k, U, hU, hUr, hUV⟩ := hcov y
      have hy' : y ∈ interior U ∩ range (φ s) :=
        ⟨mem_interior_iff_mem_nhds.2 hU, image_subset_range _ _ hy⟩
      have hΩ := connectedComponentIn_subset (interior U ∩ range (φ s)) y
      have hΩo : IsOpen (connectedComponentIn (interior U ∩ range (φ s)) y) :=
        (isOpen_interior.inter (hφ s).isOpen_range).connectedComponentIn
      have hyΩ := mem_connectedComponentIn hy'
      have hUV' : ∀ a, f a ∈ interior U → a ∈ V k := fun a ha =>
        hUV (show f a ∈ U from interior_subset ha)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hΩo.mem_nhds hyΩ)] with y' hy'
      have h1 : ∀ a b, f a ∈ connectedComponentIn (interior U ∩ range (φ s)) y →
          f b ∈ connectedComponentIn (interior U ∩ range (φ s)) y → ReflTransGen (R s) a b :=
        fun a b ha hb => .single ⟨k, _, hΩo, isPreconnected_connectedComponentIn,
          fun q hq => hUr (interior_subset (hΩ hq).1), fun q hq => (hΩ hq).2,
          ⟨hUV' a (hΩ ha).1, ha⟩, hUV' b (hΩ hb).1, hb⟩
      exact ⟨fun a b ha hb => h1 a b (ha ▸ hyΩ) (hb ▸ hy'),
        fun a b ha hb => h1 a b (ha ▸ hy') (hb ▸ hyΩ)⟩
    · obtain ⟨c, hc⟩ := hf y
      exact (h1 a c ha hc).trans (h2 c b hc hb)
  -- finitely many of them suffice
  have hP : ∀ s, ∃ (P : Set M.carrier) (C : M.carrier → Set M.carrier), P.Finite ∧
      P ⊆ f ⁻¹' Q s ∧ (∀ a ∈ P, IsPreconnected (C a) ∧ a ∈ C a ∧
        MapsTo f (C a) (φ s '' {p | p.2 = 0})) ∧ f ⁻¹' Q s ⊆ ⋃ a ∈ P, C a := fun s => by
    choose! C hC haC hCφ hCn using fun a (ha : f a ∈ Q s) =>
      exists_isPreconnected_mem_nhdsWithin (hφ s) (hQφ s ha) (hr s a (hφD s (hQφ s ha)))
    have hQk : IsCompact (Q s) := ((isCompact_closedBall _ _).prod isCompact_singleton).image
      (hφ s).isLocalDiffeomorph.contMDiff.continuous
    obtain ⟨t, ht, hcov⟩ := (hQk.isClosed.preimage f.continuous).isCompact.elim_nhdsWithin_subcover
      C fun a ha => nhdsWithin_mono _ (preimage_mono (hQφ s)) (hCn a ha)
    exact ⟨t, C, t.finite_toSet, ht, fun a ha => ⟨hC a (ht a ha), haC a (ht a ha), hCφ a (ht a ha)⟩,
      hcov⟩
  choose P C hP hPQ hC hcovP using hP
  choose L hL hLR hLP using fun s => exists_finite_forall_reflTransGen (hP s) fun a ha b hb =>
    hchain s a b (hPQ s ha) (hPQ s hb)
  have : ∀ s, Finite (L s) := fun s => (hL s).to_subtype
  choose k Ω hΩo hΩc hΩr hΩφ ha hb using fun i : Σ s : T.Simplex 2, L s => hLR i.1 i.2 i.2.2
  obtain ⟨g, F, hF, hgK, hX⟩ := exists_local_joins f (isClosed_skeleton T 3)
    (fun x y hxy hx => (congrArg Finset.card hxy).ge.trans hx) (isCoveredBy_skeleton hT)
    (isCoveredBy_preimage_skeleton hT hs hr)
    (fun i => hw (k i)) (fun i => hr0 (k i)) (fun i => hrw (k i)) (fun i => hV (k i))
    (fun i => hVc (k i)) (fun i => hVr (k i)) (fun i => hVw (k i)) hΩo hΩc hΩr ha hb
  refine ⟨g, F, fun t x => (hF t x).imp_right fun ⟨i, hi⟩ => ⟨k i, hi⟩, hgK, fun s => ?_⟩
  -- the component which contains them
  have hgf : ∀ x, f x ∈ φ s '' {p | p.2 = 0} ∨ g x ∈ φ s '' {p | p.2 = 0} → g x = f x := fun x hx =>
    (hgK x (hx.imp (fun h => hφK s h) fun h => hφK s h)).eq_of_nhds
  have hL' : ∀ a b, (a, b) ∈ L s → connectedComponentIn (g ⁻¹' range (φ s)) a =
      connectedComponentIn (g ⁻¹' range (φ s)) b := fun a b hab => by
    obtain ⟨X, hX, haX, hbX, hXΩ⟩ := hX ⟨s, (a, b), hab⟩
    have h1 : X ⊆ g ⁻¹' range (φ s) := fun x hx => hΩφ ⟨s, (a, b), hab⟩ (hXΩ hx)
    exact connectedComponentIn_eq (hX.subset_connectedComponentIn haX h1 hbX)
  have hLt : ∀ a b, ReflTransGen (fun x y => (x, y) ∈ L s) a b →
      connectedComponentIn (g ⁻¹' range (φ s)) a = connectedComponentIn (g ⁻¹' range (φ s)) b :=
    fun a b h => by
      induction h with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hL' _ _ hbc)
  rcases (P s).eq_empty_or_nonempty with h0 | ⟨a₀, ha₀⟩
  · refine ⟨∅, isPreconnected_empty, fun x hx => ?_, by simp [MapsTo]⟩
    have h1 : f x ∈ Q s := hgf x (.inr (hQφ s hx)) ▸ hx
    simpa [h0] using hcovP s h1
  · refine ⟨connectedComponentIn (g ⁻¹' range (φ s)) a₀, isPreconnected_connectedComponentIn,
      fun x hx => ?_, connectedComponentIn_subset _ _⟩
    have h1 : f x ∈ Q s := hgf x (.inr (hQφ s hx)) ▸ hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hcovP s h1)
    obtain ⟨h2, h3, h4⟩ := hC s a ha
    rw [hLt a₀ a (hLP s a₀ ha₀ a ha)]
    refine h2.subset_connectedComponentIn h3 (fun y hy => ?_) hxa
    rw [mem_preimage, hgf y (.inl (h4 hy))]
    exact image_subset_range _ _ (h4 hy)

end HandleCalculus.Gompf
