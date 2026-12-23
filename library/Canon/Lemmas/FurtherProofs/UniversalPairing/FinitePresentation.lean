/-
The fundamental group of a compact semilocally simply connected space is finitely presented.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.LocalCocycleTransport
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.SatakeTheory.IndCompletion.CompactGroups

/-!
# The fundamental group of a compact manifold is finitely presented

Let `X` be a compact, path-connected, locally path-connected and semilocally simply connected
space, with a finite cover by open sets `V j` such that `V j ∪ V k` is relatively simply connected
whenever `V j` meets `V k`.  The group `Q` with one generator for each pair `(j, k)` and the
relations `(j, k) (k, l) = (j, l)` for each triple with a common point is finitely presented.  The
transition classes of the cover are a homomorphism from `Q` to the fundamental group, the holonomy
of the covering space with these transitions is one back, and their composite is conjugation by a
loop.  So the fundamental group is a retract of `Q`.

## Main results

* `FurtherProofs.isFinitelyPresented_fundamentalGroup`
* `FurtherProofs.isFinitelyPresented_fundamentalGroup_of_chartedSpace`: compact manifolds with
  boundary and corners.
-/

open Filter Topology Set
open scoped unitInterval

noncomputable section

namespace FurtherProofs

variable {X : Type*}

namespace RelSimplyConnectedCover

open _root_.RelSimplyConnectedCover

/-- The relations `(j, k) (k, l) = (j, l)` between the transitions of a cover, one for each triple
of members with a common point. -/
def relations (V : X → Set X) (t : Finset X) : Set (FreeGroup (t × t)) :=
  (fun a : t × t × t => .of (a.1, a.2.1) * .of (a.2.1, a.2.2) * (.of (a.1, a.2.2))⁻¹) ''
    {a | (V a.1 ∩ V a.2.1 ∩ V a.2.2).Nonempty}

variable {V : X → Set X} {t : Finset X}

/-- The transitions between three members with a common point compose. -/
theorem of_mul_of {j k l : t} {z : X} (hj : z ∈ V j) (hk : z ∈ V k) (hl : z ∈ V l) :
    (PresentedGroup.of (j, k) * PresentedGroup.of (k, l) : PresentedGroup (relations V t)) =
      PresentedGroup.of (j, l) := by
  rw [← mul_inv_eq_one]
  exact PresentedGroup.one_of_mem ⟨(j, k, l), ⟨z, ⟨hj, hk⟩, hl⟩, rfl⟩

variable [TopologicalSpace X]

/-- The transitions of an open cover are a local cocycle. -/
theorem isLocalCocycle_of {c : X → t} (hVo : ∀ c, IsOpen (V c)) (hc : ∀ x, x ∈ V (c x)) :
    IsLocalCocycle fun x y => (PresentedGroup.of (c x, c y) : PresentedGroup (relations V t)) where
  self x := by simpa using of_mul_of (hc x) (hc x) (hc x)
  trans x := by
    filter_upwards [(hVo (c x)).mem_nhds (hc x)] with y hy
    filter_upwards [(hVo (c x)).mem_nhds hy, (hVo (c y)).mem_nhds (hc y)] with z hz hz'
    exact (of_mul_of hz hz' (hc z)).symm

variable [PathConnectedSpace X]

/-- The transition classes of the cover satisfy the relations. -/
theorem exists_hom_eq_transition (x₀ : X) (hpc : ∀ c, IsPathConnected (V c)) (hV₀ : ∀ c, c ∈ V c)
    (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k)) :
    ∃ p : PresentedGroup (relations V t) →* FundamentalGroup X x₀,
      ∀ (j k : t) (z : X) (hj : z ∈ V j) (hk : z ∈ V k), p (.of (j, k)) =
        (FundamentalGroup.fromPath (transition x₀ hpc hV₀ j k z hj hk))⁻¹ := by
  classical
  let f : t × t → FundamentalGroup X x₀ := fun a =>
    if h : (V a.1 ∩ V a.2).Nonempty then
      (FundamentalGroup.fromPath (transition x₀ hpc hV₀ a.1 a.2 h.some h.some_mem.1
        h.some_mem.2))⁻¹
    else 1
  have hf : ∀ (j k : t) (z : X) (hj : z ∈ V j) (hk : z ∈ V k), f (j, k) =
      (FundamentalGroup.fromPath (transition x₀ hpc hV₀ j k z hj hk))⁻¹ := fun j k z hj hk => by
    have h : (V j ∩ V k).Nonempty := ⟨z, hj, hk⟩
    exact (dif_pos h).trans (congrArg (fun q => (FundamentalGroup.fromPath q)⁻¹)
      (transition_eq x₀ hpc hV₀ hV j k _ z _ _ hj hk))
  refine ⟨PresentedGroup.toGroup (f := f) ?_, fun j k z hj hk => ?_⟩
  · rintro _ ⟨⟨j, k, l⟩, ⟨z, ⟨hj, hk⟩, hl⟩, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    rw [hf j k z hj hk, hf k l z hk hl, hf j l z hj hl, ← mul_inv_rev, inv_inj]
    rw [FundamentalGroup.mul_def]
    simp only [transition, Path.Homotopic.Quotient.trans_assoc, symm_trans_trans]
  · rw [PresentedGroup.toGroup.of, hf j k z hj hk]

omit [PathConnectedSpace X] in
/-- The reverse of the reverse of a path class. -/
theorem symm_symm_eq {a b : X} (p : Path.Homotopic.Quotient a b) : p.symm.symm = p := by
  obtain ⟨p⟩ := p
  exact congrArg Path.Homotopic.Quotient.mk p.symm_symm

omit [PathConnectedSpace X] in
/-- The part of a path from its start to a point, followed by a further part. -/
theorem mk_cast_subpath_trans {a b : X} (γ : Path a b) (s s' : I) :
    (Path.Homotopic.Quotient.mk ((γ.subpath 0 s).cast γ.source.symm rfl)).trans
        (.mk (γ.subpath s s')) =
      .mk ((γ.subpath 0 s').cast γ.source.symm rfl) := by
  have key : ∀ {a₀ x y : X} (h : a = a₀) (p : Path a₀ x) (q : Path x y) (r : Path a₀ y),
      (p.trans q).Homotopic r → (Path.Homotopic.Quotient.mk (p.cast h rfl)).trans (.mk q) =
        .mk (r.cast h rfl) := by
    rintro _ x y rfl p q r h
    exact Path.Homotopic.Quotient.eq.2 h
  exact key _ _ _ _ ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩

/-- Up to a conjugation, the holonomy of the transitions is inverted by the transition classes. -/
theorem map_holonomy_eq {c : X → t} (x₀ : X) (hpc : ∀ c, IsPathConnected (V c))
    (hV₀ : ∀ c, c ∈ V c) (hV : ∀ j k, (V j ∩ V k).Nonempty → IsRelSimplyConnected (V j ∪ V k))
    (hVo : ∀ c, IsOpen (V c)) (hc : ∀ x, x ∈ V (c x))
    (p : PresentedGroup (relations V t) →* FundamentalGroup X x₀)
    (hp : ∀ (j k : t) (z : X) (hj : z ∈ V j) (hk : z ∈ V k), p (.of (j, k)) =
        (FundamentalGroup.fromPath (transition x₀ hpc hV₀ j k z hj hk))⁻¹)
    (g : FundamentalGroup X x₀) :
    p ((isLocalCocycle_of hVo hc).holonomy x₀ g) =
      (FundamentalGroup.fromPath (refClass x₀ hpc hV₀ (c x₀) x₀ (hc x₀)))⁻¹ * g *
        FundamentalGroup.fromPath (refClass x₀ hpc hV₀ (c x₀) x₀ (hc x₀)) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  have hφ := isLocalCocycle_of hVo hc
  have hψ : IsLocalCocycle fun x y => p (.of (c x, c y)) :=
    ⟨fun x => (congrArg p (hφ.self x)).trans (map_one p), fun x => (hφ.trans x).mono fun y hy =>
      hy.mono fun z hz => (congrArg p hz).trans (map_mul p _ _)⟩
  obtain ⟨ν, hν, -⟩ := hφ.exists_follows γ.continuous (1 : PresentedGroup (relations V t))
  have hν' : ∀ s, ∀ᶠ s' in 𝓝 s, (ν s')⁻¹ = (ν s)⁻¹ * .of (c (γ s), c (γ s')) := fun s =>
    (hν s).mono fun s' h => by rw [h, smul_eq_mul, mul_inv_rev, inv_mul_cancel_right]
  let k : ∀ s, Path.Homotopic.Quotient x₀ (γ s) := fun s =>
    .mk ((γ.subpath 0 s).cast γ.source.symm rfl)
  let h : I → FundamentalGroup X x₀ := fun s =>
    (refClass x₀ hpc hV₀ (c (γ s)) (γ s) (hc _)).trans (k s).symm
  have hh : ∀ s, ∀ᶠ s' in 𝓝 s, h s' = h s * p (.of (c (γ s), c (γ s'))) := fun s => by
    obtain ⟨a, b, hs, hB, hBV⟩ := exists_Icc_mem_subset_of_mem_nhds
      (γ.continuous.continuousAt.preimage_mem_nhds ((hVo (c (γ s))).mem_nhds (hc (γ s))))
    have hk : ∀ s', (k s).trans (.mk (γ.subpath s s')) = k s' := mk_cast_subpath_trans γ s
    filter_upwards [hB] with s' hs'
    have hδ : ∀ r, γ.subpath s s' r ∈ V (c (γ s)) := fun r => by
      have hr : γ.subpath s s' r ∈ γ '' uIcc s s' := γ.range_subpath s s' ▸ mem_range_self r
      obtain ⟨u, hu, hur⟩ := hr
      exact hur ▸ hBV (ordConnected_Icc.uIcc_subset hs hs' hu)
    rw [hp _ _ (γ s') (hBV hs') (hc _)]
    show (refClass x₀ hpc hV₀ (c (γ s')) (γ s') (hc _)).trans (k s').symm =
      Path.Homotopic.Quotient.trans (transition x₀ hpc hV₀ _ _ _ _ _).symm
        ((refClass x₀ hpc hV₀ (c (γ s)) (γ s) (hc _)).trans (k s).symm)
    rw [transition, ← refClass_trans_mk x₀ hpc hV₀ hV (c (γ s)) (hc _) (hBV hs') _ hδ,
      ← hk s']
    simp only [symm_trans_eq, symm_symm_eq, Path.Homotopic.Quotient.trans_assoc, symm_trans_trans]
  have h1 := hψ.holonomy_eq γ (fun s => p (ν s)⁻¹) fun s => (hν' s).mono fun s' h => by
    rw [h, map_mul]
  rw [hφ.holonomy_eq γ (fun s => (ν s)⁻¹) hν', map_mul, map_inv, ← h1, hψ.holonomy_eq γ h hh]
  have key : ∀ (z : X) (hz : z = x₀) (q : Path x₀ z),
      (refClass x₀ hpc hV₀ (c z) z (hc z)).trans (Path.Homotopic.Quotient.mk q).symm =
        (refClass x₀ hpc hV₀ (c x₀) x₀ (hc x₀)).trans
          (Path.Homotopic.Quotient.mk (q.cast rfl hz.symm)).symm := by
    rintro _ rfl q
    rfl
  have h0 : h 0 = FundamentalGroup.fromPath (refClass x₀ hpc hV₀ (c x₀) x₀ (hc x₀)) := by
    refine (key _ γ.source _).trans ?_
    have : ((γ.subpath 0 0).cast γ.source.symm rfl).cast rfl γ.source.symm = Path.refl x₀ := by
      ext s
      simp [Path.subpath_self]
    rw [this, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
    exact Path.Homotopic.Quotient.trans_refl _
  have h1 : h 1 = (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ *
      FundamentalGroup.fromPath (refClass x₀ hpc hV₀ (c x₀) x₀ (hc x₀)) := by
    refine (key _ γ.target _).trans ?_
    have : ((γ.subpath 0 1).cast γ.source.symm rfl).cast rfl γ.target.symm = γ := by
      ext s
      simp [Path.subpath_zero_one]
    rw [this]
    rfl
  rw [h0, h1, mul_inv_rev, inv_inv]

end RelSimplyConnectedCover

/-- **The fundamental group of a compact, path-connected, locally path-connected, semilocally
simply connected space is finitely presented.** -/
theorem isFinitelyPresented_fundamentalGroup [TopologicalSpace X]
    [CompactSpace X] [R1Space X] [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) (x₀ : X) :
    Group.IsFinitelyPresented (FundamentalGroup X x₀) := by
  obtain ⟨t, V, hVo, hpc, hV₀, ht, hV⟩ := hX.exists_finite_cover
  have hc : ∀ x, ∃ c : t, x ∈ V c := fun x => by
    obtain ⟨c, hct, hcx⟩ := mem_iUnion₂.1 (ht.symm ▸ mem_univ x : x ∈ ⋃ c ∈ t, V c)
    exact ⟨⟨c, hct⟩, hcx⟩
  choose c hc using hc
  obtain ⟨p, hp⟩ := RelSimplyConnectedCover.exists_hom_eq_transition (t := t) x₀ hpc hV₀ hV
  have : Finite (RelSimplyConnectedCover.relations V t) :=
    ((toFinite _).image _).to_subtype
  refine SatakeTheory.IndCompletion.isFinitelyPresented_of_retract
    ((MulAut.conj (FundamentalGroup.fromPath (_root_.RelSimplyConnectedCover.refClass x₀ hpc hV₀
      (c x₀) x₀ (hc x₀)))).toMonoidHom.comp p)
    ((RelSimplyConnectedCover.isLocalCocycle_of hVo hc).holonomy x₀) fun g => ?_
  refine (congrArg (MulAut.conj _) (RelSimplyConnectedCover.map_holonomy_eq x₀ hpc hV₀ hV hVo hc p
    hp g)).trans ?_
  rw [MulAut.conj_apply, mul_assoc _ g, mul_inv_cancel_left, mul_inv_cancel_right]

/-- The fundamental group of a compact connected Hausdorff manifold, with boundary and corners
allowed, is finitely presented. -/
theorem isFinitelyPresented_fundamentalGroup_of_chartedSpace {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [LocallyPathConnectedSpace H]
    (J : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] (x : M) :
    Group.IsFinitelyPresented (FundamentalGroup M x) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact isFinitelyPresented_fundamentalGroup
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners J M) x

end FurtherProofs
