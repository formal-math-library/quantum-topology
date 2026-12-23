import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.FamilyMaps
import Canon.Lemmas.FurtherNotions.LinkBundle.Local
import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.MovedFibre

/-!
# The laws of a bundle do not depend on its placement

Where one placement of a family is a smooth family of collar maps after another, and conversely, the
laws of a bundle of links hold for both or for neither.

## Main results

* `FurtherNotions.LinkBundle.FibreFamily.IsMove.isBundleAt`: the laws pass from one placement to
  another.
-/

open Bundle CobordismSingularities CobordismSingularities.StrataSmoothing Filter HigherBord Set

open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkBundle

variable {n k : ℕ}

/-- Graphs stay graphs under continuous changes of the arguments and the values. -/
theorem IsGraphAt.of_eventually {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B'] {S : Set (A × B)} {S' : Set (A' × B')} {z : A × B}
    {z' : A' × B'} (h : IsGraphAt S z) {f : A' → A} {g : A' × B → B'} (hf : ContinuousAt f z'.1)
    (hfz : f z'.1 = z.1) (hg : ContinuousAt g (z'.1, z.2)) (hgz : g (z'.1, z.2) = z'.2)
    (hS : ∀ᶠ a in 𝓝 z'.1, ∀ b', (a, b') ∈ S' → ∃ b, (f a, b) ∈ S ∧ b' = g (a, b)) :
    IsGraphAt S' z' := by
  refine ⟨fun b' hb' => ?_, fun N hN => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := hS.self_of_nhds b' hb'
    rw [hfz] at hb
    rw [h.1 b hb, hgz]
  · rw [← hgz] at hN
    obtain ⟨M, hM, N', hN', hMN⟩ := mem_nhds_prod_iff.1 (hg.preimage_mem_nhds hN)
    have h1 : ∀ᶠ a in 𝓝 z'.1, ∀ b, (f a, b) ∈ S → b ∈ N' :=
      hf.eventually (p := fun a => ∀ b, (a, b) ∈ S → b ∈ N') (hfz ▸ h.2 N' hN')
    filter_upwards [hS, hM, h1] with a ha haM ha' b' hb'
    obtain ⟨b, hb, rfl⟩ := ha b' hb'
    exact hMN (show (a, b) ∈ M ×ˢ N' from ⟨haM, ha' b hb⟩)

namespace FibreFamily

variable {X : StructuredShape n (k + 1)} {E : FibreFamily X} {e e' : E.Placement (topBundle X).Base}

/-- The links of a placed family. -/
theorem mem_link_place {j : Fin (k + 1)} {q : PointVector} {r : ℝ × (topBundle X).Total}
    {y : (X.bundle (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))).Total} :
    ((q, r), y) ∈ (place e).link (Fin.last k) j ↔
      ∃ v, ((v, r), y) ∈ E.link j ∧ e j r.2.proj v = q := by
  refine (Set.ext_iff.1 (link_withTop X _ _ j) _).trans ⟨?_, ?_⟩
  · rintro ⟨⟨⟨v, r'⟩, y'⟩, hz, he⟩
    obtain ⟨h1, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨v, hz, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, hv, rfl⟩

/-- The identifications of the walls of a placed family. -/
theorem mem_linkWall_place {i : Fin k} {j : Fin ((i : ℕ) + 1)} {x : (topBundle X).Base}
    {q c p : PointVector} : (((x, q), c), p) ∈ (place e).linkWall (Fin.last k) i j ↔
      ∃ v v', (((x, v), c), v') ∈ E.linkWall i j ∧ e i.succ x v = q ∧
        e (j.castLE (Nat.succ_le_succ i.isLt.le)) x v' = p := by
  refine (Set.ext_iff.1 (linkWall_withTop X _ _ i j) _).trans ⟨?_, ?_⟩
  · rintro ⟨⟨⟨⟨x', v⟩, c'⟩, v'⟩, hz, he⟩
    obtain ⟨h1, rfl⟩ := Prod.mk.inj he
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact ⟨v, v', hz, rfl, rfl⟩
  · rintro ⟨v, v', hv, rfl, rfl⟩
    exact ⟨_, hv, rfl⟩

/-- The vectors of a link lie in the fibre. -/
theorem mem_vectors {j : Fin (k + 1)} {v : E.Vec j} {r : ℝ × (topBundle X).Total}
    {y : (X.bundle (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))).Total}
    (h : ((v, r), y) ∈ E.link j) : v ∈ E.vectors j r.2.proj :=
  ⟨_, h, rfl, rfl⟩

/-- The strata and the walls of an identification lie in the fibre. -/
theorem mem_vectors_of_linkWall {i : Fin k} {j : Fin ((i : ℕ) + 1)} {x : (topBundle X).Base}
    {v : E.Vec i.succ} {c : PointVector} {v' : E.Vec (j.castLE (Nat.succ_le_succ i.isLt.le))}
    (h : (((x, v), c), v') ∈ E.linkWall i j) :
    v ∈ E.vectors i.succ x ∧ v' ∈ E.vectors (j.castLE (Nat.succ_le_succ i.isLt.le)) x :=
  ⟨E.exists_fst i j _ h, E.exists_snd i j _ h⟩

/-- The strata of the fibres in two placements related by maps. -/
theorem frameCylinder_place {α : OrthonormalFrameB (n - ((Fin.last k : ℕ) + 1)) (topBundle X).Fiber}
    {T : PointVector → PointVector} {j : Fin (k + 1)}
    (h : ∀ v ∈ E.vectors j α.proj, e' j α.proj v = T (e j α.proj v)) :
    (place e').frameCylinder (Fin.last k) α j =
      (fun z => (familyMap T z.1, z.2)) '' (place e).frameCylinder (Fin.last k) α j := by
  ext z
  constructor
  · rintro ⟨h1, h2, b, w, h3, h4⟩
    obtain ⟨v, hv, he⟩ := mem_link_place.1 h4
    have he' : T (e j α.proj v) = (z.1.1.1, z.1.2.1) := (h v (mem_vectors hv)).symm.trans he
    refine ⟨((((e j α.proj v).1, z.1.1.2), ((e j α.proj v).2, z.1.2.2)), z.2),
      ⟨h1, h2, b, w, h3, mem_link_place.2 ⟨v, hv, rfl⟩⟩, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst he' :) rfl)
      (Prod.ext (congrArg Prod.snd he' :) rfl)) rfl
  · rintro ⟨z₀, ⟨h1, h2, b, w, h3, h4⟩, rfl⟩
    obtain ⟨v, hv, he⟩ := mem_link_place.1 h4
    refine ⟨h1, h2, b, w, h3, mem_link_place.2 ⟨v, hv, (h v (mem_vectors hv)).trans ?_⟩⟩
    exact congrArg T he

/-- The walls of the fibres in two placements related by maps. -/
theorem frameWalls_place {α : OrthonormalFrameB (n - ((Fin.last k : ℕ) + 1)) (topBundle X).Fiber}
    {S T : PointVector → PointVector} {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    (hS : ∀ v ∈ E.vectors i.succ α.proj, e' i.succ α.proj v = S (e i.succ α.proj v))
    (hT : ∀ v ∈ E.vectors (j.castLE (Nat.succ_le_succ i.isLt.le)) α.proj,
      e' (j.castLE (Nat.succ_le_succ i.isLt.le)) α.proj v =
        T (e (j.castLE (Nat.succ_le_succ i.isLt.le)) α.proj v)) :
    (place e').frameWalls (Fin.last k) α i j =
      wallMap S T '' (place e).frameWalls (Fin.last k) α i j := by
  ext w
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨v, v', hv, he, he'⟩ := mem_linkWall_place.1 h3
    obtain ⟨hv1, hv2⟩ := mem_vectors_of_linkWall hv
    rw [hS v hv1] at he
    rw [hT v' hv2] at he'
    refine ⟨(((((e i.succ α.proj v).1, w.1.1.1.2), ((e i.succ α.proj v).2, w.1.1.2.2)), w.1.2),
      e (j.castLE (Nat.succ_le_succ i.isLt.le)) α.proj v'),
      ⟨h1, h2, mem_linkWall_place.2 ⟨v, v', hv, rfl, rfl⟩⟩, ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst he :) rfl)
      (Prod.ext (congrArg Prod.snd he :) rfl)) rfl) he'
  · rintro ⟨w₀, ⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨v, v', hv, he, he'⟩ := mem_linkWall_place.1 h3
    obtain ⟨hv1, hv2⟩ := mem_vectors_of_linkWall hv
    exact ⟨h1, h2, mem_linkWall_place.2 ⟨v, v', hv, (hS v hv1).trans (congrArg S he),
      (hT v' hv2).trans (congrArg T he')⟩⟩

/-- The shorter shapes of two placements agree. -/
theorem truncate_place_snd (e e' : E.Placement (topBundle X).Base) :
    ((place e).truncate k (Nat.le_succ k)).2 = ((place e').truncate k (Nat.le_succ k)).2 :=
  eq_of_heq (Sigma.ext_iff.1 ((truncate_withTop X _ _).trans (truncate_withTop X _ _).symm)).2

section Move

variable {R : ℕ} {U : Set (topBundle X).Base} {ε : ℝ}
  {ψ ψ' : Fin (k + 1) → (topBundle X).Base → (Fin R → ℝ) → Fin R → ℝ}

/-- Two moves that are inverse to each other on the vectors of the fibres. -/
theorem IsMove.inv (h : IsMove id e e' U ε ψ) (h' : IsMove id e' e U ε ψ') {j : Fin (k + 1)}
    {x : (topBundle X).Base} (hx : x ∈ U) {v : E.Vec j} (hv : v ∈ E.vectors j x) :
    vectorMap (ψ' j x) (vectorMap (ψ j x) (e j x v)) = e j x v := by
  rw [h.map j x hx v hv]
  exact h'.map j x hx v hv

/-- **The moved fibre** is a closed manifold of the shorter shape. -/
theorem IsMove.isLinkFibre (h : IsMove id e e' U ε ψ) (h' : IsMove id e' e U ε ψ') (hR : k ≤ R)
    (hε : 0 < ε) {α : OrthonormalFrameB (n - ((Fin.last k : ℕ) + 1)) (topBundle X).Fiber}
    (hα : α.proj ∈ U) (hfit : FitsAt id e' α.proj) (hl : (place e).IsLinkFibre (Fin.last k) α) :
    (place e').IsLinkFibre (Fin.last k) α := by
  have hd : ∀ j, ContDiff ℝ ∞ (ψ j α.proj) := fun j => (h.smooth j).1 _ hα
  have hd' : ∀ j, ContDiff ℝ ∞ (ψ' j α.proj) := fun j => (h'.smooth j).1 _ hα
  have key := isStratified_image hl hε hR hd hd' (fun j => h.collar j _ hα)
    (fun j => h'.collar j _ hα) ?_ ?_ ?_ ?_
  · have h1 := (congrArg (fun s => StructuredShape.IsStratified
      (⟨((place e).truncate k (Nat.le_succ k)).1, s⟩ : StructuredShape n k) _ _ _)
      (truncate_place_snd e e')).mp key
    refine (congrArg₂ (StructuredShape.IsStratified
      ((place e').truncate k (Nat.le_succ k)) (linkIntervals n k)) ?_ ?_).mpr h1
    · funext j _
      exact frameCylinder_place fun v hv => (h.map j _ hα v hv).symm
    · funext i j _
      exact frameWalls_place (fun v hv => (h.map _ _ hα v hv).symm)
        fun v hv => (h.map _ _ hα v hv).symm
  · rintro j - z ⟨-, -, b, w, -, hz⟩
    obtain ⟨v, hv, he⟩ := mem_link_place.1 hz
    rw [← he]
    exact h.inv h' hα (mem_vectors hv)
  · rintro j - z ⟨-, -, b, w, -, hz⟩ c hc
    obtain ⟨v, hv, he⟩ := mem_link_place.1 hz
    rw [← he, h.map j α.proj hα v (mem_vectors hv)]
    exact hfit.coord j v (mem_vectors hv) c hc
  · rintro i j - w ⟨-, -, hw⟩
    obtain ⟨v, v', hv, -, he'⟩ := mem_linkWall_place.1 hw
    rw [← he']
    exact h.inv h' hα (mem_vectors_of_linkWall hv).2
  · rintro i j - w ⟨-, -, hw⟩
    obtain ⟨v, v', hv, he, he'⟩ := mem_linkWall_place.1 hw
    rw [← he', ← he, h.map _ α.proj hα v' (mem_vectors_of_linkWall hv).2,
      h.map _ α.proj hα v (mem_vectors_of_linkWall hv).1]
    exact hfit.wall i j _ hv rfl

/-- The maps of a move are jointly continuous at the vectors over `U`. -/
theorem IsMove.continuousAt (h : IsMove id e e' U ε ψ) (hU : IsOpen U) (j : Fin (k + 1))
    {p : (topBundle X).Base × PointVector} (hp : p.1 ∈ U) :
    ContinuousAt (fun p : (topBundle X).Base × PointVector => vectorMap (ψ j p.1) p.2) p :=
  (continuousOn_vectorMap (h.smooth j)).continuousAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)

/-- The structures of the moved fibres are continuous. -/
theorem IsMove.isGraphAt_link (h' : IsMove id e' e U ε ψ') (hU : IsOpen U) {j : Fin (k + 1)}
    (hl : ∀ z ∈ (place e).link (Fin.last k) j, z.1.2.2.proj ∈ U →
      IsGraphAt ((place e).link (Fin.last k) j) z)
    {z : (PointVector × (ℝ × (topBundle X).Total)) ×
      (X.bundle (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))).Total}
    (hz : z ∈ (place e').link (Fin.last k) j) (hx : z.1.2.2.proj ∈ U) :
    IsGraphAt ((place e').link (Fin.last k) j) z := by
  obtain ⟨⟨q, r⟩, y⟩ := z
  obtain ⟨v, hv, rfl⟩ := mem_link_place.1 hz
  change r.2.proj ∈ U at hx
  have hpr : Continuous fun a : PointVector × (ℝ × (topBundle X).Total) => a.2.2.proj :=
    (FiberBundle.continuous_proj _ _).comp (continuous_snd.comp continuous_snd)
  refine (hl ((e j r.2.proj v, r), y) (mem_link_place.2 ⟨v, hv, rfl⟩) hx).of_eventually
    (f := fun a => (vectorMap (ψ' j a.2.2.proj) a.1, a.2)) (g := fun p => p.2) ?_ ?_
    continuousAt_snd rfl ?_
  · exact ((h'.continuousAt hU j hx).comp (f := fun a : PointVector × (ℝ × (topBundle X).Total) =>
      (a.2.2.proj, a.1)) (hpr.prodMk continuous_fst).continuousAt).prodMk continuousAt_snd
  · exact Prod.ext (h'.map j _ hx v (mem_vectors hv)) rfl
  · filter_upwards [hpr.continuousAt.eventually (hU.mem_nhds hx)] with a ha b hb
    obtain ⟨v', hv', he⟩ := mem_link_place.1 hb
    refine ⟨b, mem_link_place.2 ⟨v', hv', ?_⟩, rfl⟩
    rw [← he]
    exact (h'.map j _ ha v' (mem_vectors hv')).symm

/-- The identifications of the walls of the moved fibres are continuous. -/
theorem IsMove.isGraphAt_linkWall (h : IsMove id e e' U ε ψ) (h' : IsMove id e' e U ε ψ')
    (hU : IsOpen U) {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    (hl : ∀ w ∈ (place e).linkWall (Fin.last k) i j, w.1.1.1 ∈ U →
      IsGraphAt ((place e).linkWall (Fin.last k) i j) w)
    {w : (((topBundle X).Base × PointVector) × PointVector) × PointVector}
    (hw : w ∈ (place e').linkWall (Fin.last k) i j) (hx : w.1.1.1 ∈ U) :
    IsGraphAt ((place e').linkWall (Fin.last k) i j) w := by
  obtain ⟨⟨⟨x, q⟩, c⟩, p⟩ := w
  obtain ⟨v, v', hv, rfl, rfl⟩ := mem_linkWall_place.1 hw
  obtain ⟨hv1, hv2⟩ := mem_vectors_of_linkWall hv
  change x ∈ U at hx
  refine (hl (((x, e i.succ x v), c), _) (mem_linkWall_place.2 ⟨v, v', hv, rfl, rfl⟩)
    hx).of_eventually (f := fun a => ((a.1.1, vectorMap (ψ' i.succ a.1.1) a.1.2), a.2))
    (g := fun p => vectorMap (ψ (j.castLE (Nat.succ_le_succ i.isLt.le)) p.1.1.1) p.2) ?_ ?_ ?_ ?_ ?_
  · exact ((continuous_fst.comp continuous_fst).continuousAt.prodMk
      ((h'.continuousAt hU i.succ (p := (x, e' i.succ x v)) hx).comp_of_eq
        (f := fun a : ((topBundle X).Base × PointVector) × PointVector => a.1)
        continuousAt_fst rfl)).prodMk continuousAt_snd
  · exact Prod.ext (Prod.ext rfl (h'.map _ x hx v hv1)) rfl
  · exact (h.continuousAt hU (j.castLE (Nat.succ_le_succ i.isLt.le))
      (p := (x, e (j.castLE (Nat.succ_le_succ i.isLt.le)) x v')) hx).comp_of_eq
        (f := fun a : (((topBundle X).Base × PointVector) × PointVector) × PointVector =>
          (a.1.1.1, a.2))
        (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
          continuous_snd).continuousAt rfl
  · exact h.map _ x hx v' hv2
  · filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually
      (hU.mem_nhds hx)] with a ha b hb
    obtain ⟨⟨x', q'⟩, c'⟩ := a
    obtain ⟨u, u', hu, rfl, rfl⟩ := mem_linkWall_place.1 hb
    obtain ⟨hu1, hu2⟩ := mem_vectors_of_linkWall hu
    exact ⟨_, mem_linkWall_place.2 ⟨u, u', hu, (h'.map _ x' ha u hu1).symm, rfl⟩,
      (h.map _ x' ha u' hu2).symm⟩

/-- The identifications of the walls of the moved fibres are smooth along the links. -/
theorem IsMove.isSmoothWallAt (h : IsMove id e e' U ε ψ) (h' : IsMove id e' e U ε ψ')
    (hU : IsOpen U) {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    (hl : ∀ w ∈ (place e).linkWall (Fin.last k) i j, w.1.1.1 ∈ U →
      IsSmoothWallAt ((place e).linkWall (Fin.last k) i j) w)
    {w : (((topBundle X).Base × PointVector) × PointVector) × PointVector}
    (hw : w ∈ (place e').linkWall (Fin.last k) i j) (hx : w.1.1.1 ∈ U) :
    IsSmoothWallAt ((place e').linkWall (Fin.last k) i j) w := by
  obtain ⟨⟨⟨x, q⟩, c⟩, p⟩ := w
  obtain ⟨v, v', hv, rfl, rfl⟩ := mem_linkWall_place.1 hw
  change x ∈ U at hx
  obtain ⟨V, hV, hxV, r, r', Ψ, hΨ, hr⟩ := hl (((x, e i.succ x v), c), _)
    (mem_linkWall_place.2 ⟨v, v', hv, rfl, rfl⟩) hx
  let f : (topBundle X).Base × (ℕ → ℝ) → (topBundle X).Base × (ℕ → ℝ) := fun a =>
    (a.1, (vectorMap (ψ' i.succ a.1) (a.2, 0)).1)
  have hf : ContinuousOn f (U ×ˢ univ) := continuousOn_fst.prodMk
    (continuous_fst.comp_continuousOn ((continuousOn_vectorMap (h'.smooth i.succ)).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      fun a ha => ⟨ha.1, mem_univ _⟩))
  have hfst : ∀ x' ∈ U, ∀ u ∈ E.vectors i.succ x',
      f (x', (e' i.succ x' u).1) = (x', (e i.succ x' u).1) := fun x' hx' u hu => by
    rw [← h'.map i.succ x' hx' u hu]
    exact Prod.ext rfl (vectorMap_fst_congr rfl)
  refine ⟨(U ×ˢ univ) ∩ f ⁻¹' V, hf.isOpen_inter_preimage (hU.prod isOpen_univ) hV,
    ⟨⟨hx, mem_univ _⟩, ?_⟩, r, R, fun a c =>
      ψ (j.castLE (Nat.succ_le_succ i.isLt.le)) a.1 (padTo r' R (Ψ (f a) c)), ?_, ?_⟩
  · show f (x, (e' i.succ x v).1) ∈ V
    rw [hfst x hx v (mem_vectors_of_linkWall hv).1]
    exact hxV
  · exact ((h.smooth _).comp_param continuousOn_fst fun a ha => ha.1.1).comp
      ((hΨ.comp_param (hf.mono inter_subset_left) fun a ha => ha.2).comp_left (padTo r' R))
  · rintro ⟨⟨⟨x', q'⟩, c'⟩, p'⟩ hw' ⟨⟨hx', -⟩, hfV⟩ h0
    obtain ⟨u, u', hu, rfl, rfl⟩ := mem_linkWall_place.1 hw'
    obtain ⟨hu1, hu2⟩ := mem_vectors_of_linkWall hu
    change x' ∈ U at hx'
    change (e' i.succ x' u).2 = 0 at h0
    change f (x', (e' i.succ x' u).1) ∈ V at hfV
    have hf' := hfst x' hx' u hu1
    rw [hf'] at hfV
    have h0' : (e i.succ x' u).2 = 0 := by
      rw [← h'.map i.succ x' hx' u hu1]
      have h1 : (fun c : Fin R => (e' i.succ x' u).2 c) = 0 := by
        rw [h0]
        rfl
      show extendZero R (fderiv ℝ _ _ fun c : Fin R => (e' i.succ x' u).2 c) = 0
      rw [h1, map_zero, extendZero_zero_vector]
    obtain ⟨a, b, hab, hp⟩ := hr (((x', e i.succ x' u), c'), _)
      (mem_linkWall_place.2 ⟨u, u', hu, rfl, rfl⟩) hfV h0'
    refine ⟨a, b, hab, ?_⟩
    change e (j.castLE (Nat.succ_le_succ i.isLt.le)) x' u' = _ at hp
    rw [← vectorMap_extendZero] at hp
    show e' (j.castLE (Nat.succ_le_succ i.isLt.le)) x' u' = _
    rw [← h.map _ x' hx' u' hu2, hp, vectorMap_comp, vectorMap_extendZero]
    · simp only [hf']
    · exact (hΨ.1 _ hfV).differentiable (by simp)
    · exact ((h.smooth _).1 _ hx').differentiable (by simp)

/-- The vectors of a placed family over their labels. -/
theorem mem_linkVectors_place {e : E.Placement (topBundle X).Base} {j : Fin (k + 1)}
    {x : (topBundle X).Base} {q : PointVector} :
    (x, q) ∈ (place e).linkVectors (Fin.last k) j ↔ ∃ v ∈ E.vectors j x, e j x v = q := by
  constructor
  · rintro ⟨⟨⟨q, r⟩, y⟩, hz, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨v, hv, rfl⟩ := mem_link_place.1 hz
    exact ⟨v, mem_vectors hv, rfl⟩
  · rintro ⟨v, ⟨⟨⟨v, r⟩, y⟩, hz, rfl, rfl⟩, rfl⟩
    exact ⟨_, mem_link_place.2 ⟨v, hz, rfl⟩, rfl⟩

/-- The strata of the moved fibres are trivial families. -/
theorem IsMove.isTrivialOver (h : IsMove id e e' U ε ψ) (h' : IsMove id e' e U ε ψ')
    {j : Fin (k + 1)} {x₀ : (topBundle X).Base} (hx₀ : x₀ ∈ U) {V : Set (topBundle X).Base}
    (hV : V ⊆ U) {r : ℕ} (ht : (place e).IsTrivialOver (Fin.last k) j x₀ V r) :
    (place e').IsTrivialOver (Fin.last k) j x₀ V R := by
  obtain ⟨f, g, hf, hg, hfg, θ, hθ, hθf⟩ := ht
  have hT : ∀ {x}, x ∈ U → ∀ v ∈ E.vectors j x, vectorMap (ψ j x) (e j x v) = e' j x v :=
    fun hx v hv => h.map j _ hx v hv
  have hT' : ∀ {x}, x ∈ U → ∀ v ∈ E.vectors j x, vectorMap (ψ' j x) (e' j x v) = e j x v :=
    fun hx v hv => h'.map j _ hx v hv
  have hc' : Continuous (vectorMap (ψ' j x₀)) := continuous_vectorMap ((h'.smooth j).1 _ hx₀)
  have hc : Continuous (vectorMap (ψ j x₀)) := continuous_vectorMap ((h.smooth j).1 _ hx₀)
  refine ⟨fun p => vectorMap (ψ j p.1) (f (p.1, vectorMap (ψ' j x₀) p.2)),
    fun p => vectorMap (ψ j x₀) (g (p.1, vectorMap (ψ' j p.1) p.2)), ?_, ?_, fun x hx => ⟨?_, ?_⟩,
    fun x c => ψ j x (padTo r R (θ x (padTo R r (ψ' j x₀ c)))), ?_, ?_⟩
  · refine (continuousOn_vectorMap (h.smooth j)).comp (continuousOn_fst.prodMk (hf.comp
      (continuous_fst.prodMk (hc'.comp continuous_snd)).continuousOn fun p hp => ⟨hp.1, ?_⟩))
      fun p hp => ⟨hV hp.1, mem_univ _⟩
    obtain ⟨v, hv, he⟩ := mem_linkVectors_place.1 hp.2
    refine mem_linkVectors_place.2 ⟨v, hv, ?_⟩
    show e j x₀ v = vectorMap (ψ' j x₀) p.2
    rw [← he, hT' hx₀ v hv]
  · refine hc.comp_continuousOn (hg.comp (continuousOn_fst.prodMk
      ((continuousOn_vectorMap (h'.smooth j)).mono fun p hp => ⟨hV hp.2, mem_univ _⟩))
      fun p hp => ⟨?_, hp.2⟩)
    obtain ⟨v, hv, he⟩ := mem_linkVectors_place.1 hp.1
    refine mem_linkVectors_place.2 ⟨v, hv, ?_⟩
    rw [← he, hT' (hV hp.2) v hv]
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := mem_linkVectors_place.1 hq
    obtain ⟨h1, h2⟩ := (hfg x hx).1 (e j x₀ v) (mem_linkVectors_place.2 ⟨v, hv, rfl⟩)
    obtain ⟨u, hu, hux⟩ := mem_linkVectors_place.1 h1
    dsimp only
    rw [hT' hx₀ v hv, ← hux, hT (hV hx) u hu, hT' (hV hx) u hu]
    refine ⟨mem_linkVectors_place.2 ⟨u, hu, rfl⟩, ?_⟩
    rw [hux, h2, hT hx₀ v hv]
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := mem_linkVectors_place.1 hq
    obtain ⟨h1, h2⟩ := (hfg x hx).2 (e j x v) (mem_linkVectors_place.2 ⟨v, hv, rfl⟩)
    obtain ⟨u, hu, hux⟩ := mem_linkVectors_place.1 h1
    dsimp only
    rw [hT' (hV hx) v hv, ← hux, hT hx₀ u hu, hT' hx₀ u hu]
    refine ⟨mem_linkVectors_place.2 ⟨u, hu, rfl⟩, ?_⟩
    rw [hux, h2, hT (hV hx) v hv]
  · exact ((h.smooth j).mono hV).comp ((hθ.comp ((IsSmoothFamily.of_contDiff
      ((h'.smooth j).1 _ hx₀)).comp_left (padTo R r))).comp_left (padTo r R))
  · intro x hx q hq
    obtain ⟨v, hv, rfl⟩ := mem_linkVectors_place.1 hq
    obtain ⟨a, b, hab, hfx⟩ := hθf x hx (e j x₀ v) (mem_linkVectors_place.2 ⟨v, hv, rfl⟩)
    have hd : Differentiable ℝ (ψ' j x₀) := ((h'.smooth j).1 _ hx₀).differentiable (by simp)
    have hd1 : Differentiable ℝ (θ x) := (hθ.1 _ hx).differentiable (by simp)
    have hd2 : Differentiable ℝ (ψ j x) := ((h.smooth j).1 _ (hV hx)).differentiable (by simp)
    rw [← vectorMap_extendZero, ← hab] at hfx
    obtain ⟨a', b', hab'⟩ : ∃ a b : Fin R → ℝ, e' j x₀ v = (extendZero R a, extendZero R b) :=
      ⟨_, _, (hT hx₀ v hv).symm⟩
    refine ⟨a', b', hab', ?_⟩
    refine Eq.trans ?_ (vectorMap_extendZero
      (fun c => ψ j x (padTo r R (θ x (padTo R r (ψ' j x₀ c))))) a' b')
    dsimp only
    rw [← hab', hT' hx₀ v hv, hfx, ← hT' hx₀ v hv, vectorMap_comp hd hd1, vectorMap_comp _ hd2]
    exact hd1.comp ((padTo R r).differentiable.comp hd)

/-- A trivial family is one over fewer labels. -/
theorem isTrivialOver_mono {Y : StructuredShape n k} {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {x₀ : (Y.bundle i.succ).Base} {U V : Set (Y.bundle i.succ).Base} {r : ℕ}
    (h : Y.IsTrivialOver i j x₀ U r) (hV : V ⊆ U) : Y.IsTrivialOver i j x₀ V r := by
  obtain ⟨f, g, hf, hg, hfg, θ, hθ, hθf⟩ := h
  exact ⟨f, g, hf.mono (prod_mono hV Subset.rfl),
    hg.mono (inter_subset_inter_right _ (preimage_mono hV)), fun x hx => hfg x (hV hx), θ,
    hθ.mono hV, fun x hx => hθf x (hV hx)⟩

/-- **The laws of a bundle of links pass from one placement to another.** -/
theorem IsMove.isBundleAt (h : IsMove id e e' U ε ψ) (h' : IsMove id e' e U ε ψ') (hU : IsOpen U)
    (hR : k ≤ R) (hε : 0 < ε) (hb : ∀ x ∈ U, IsBundleAt (place e) x)
    (hfit : ∀ x ∈ U, FitsAt id e' x) {x₀ : (topBundle X).Base} (hx₀ : x₀ ∈ U) :
    IsBundleAt (place e') x₀ := by
  refine ⟨fun α hα => ?_, fun j z hz hx => ?_, fun i j w hw hx => ?_, fun i j w hw hx => ?_, ?_⟩
  · subst hα
    exact h.isLinkFibre h' hR hε hx₀ (hfit _ hx₀) ((hb _ hx₀).isLinkFibre α rfl)
  · subst hx
    exact h'.isGraphAt_link hU (fun z hz hx => (hb _ hx).link_graph j z hz rfl) hz hx₀
  · subst hx
    exact h.isGraphAt_linkWall h' hU (fun w hw hx => (hb _ hx).wall_graph i j w hw rfl) hw hx₀
  · subst hx
    exact h.isSmoothWallAt h' hU (fun w hw hx => (hb _ hx).wall_smooth i j w hw rfl) hw hx₀
  · obtain ⟨V, r, δ, hV, hxV, hδ, ht, hc⟩ := (hb x₀ hx₀).trivial
    refine ⟨V ∩ U, R, min δ ε, hV.inter hU, ⟨hxV, hx₀⟩, lt_min hδ hε, fun j =>
      h.isTrivialOver h' hx₀ inter_subset_right (isTrivialOver_mono (ht j) inter_subset_left),
      fun α hα => ?_⟩
    obtain ⟨hc1, hc2⟩ := hc α hα.1
    have hw := ((hb _ hα.2).isLinkFibre α rfl).2.2.1
    have hd : ∀ j, Differentiable ℝ (ψ j α.proj) := fun j =>
      ((h.smooth j).1 _ hα.2).differentiable (by simp)
    have hd' : ∀ j, Differentiable ℝ (ψ' j α.proj) := fun j =>
      ((h'.smooth j).1 _ hα.2).differentiable (by simp)
    have hinv : ∀ j, ∀ z ∈ (place e).frameCylinder (Fin.last k) α j,
        vectorMap (ψ' j α.proj) (vectorMap (ψ j α.proj) (z.1.1.1, z.1.2.1)) =
          (z.1.1.1, z.1.2.1) := by
      rintro j z ⟨-, -, b, w, -, hz⟩
      obtain ⟨v, hv, he⟩ := mem_link_place.1 hz
      rw [← he]
      exact h.inv h' hα.2 (mem_vectors hv)
    have hinvS : ∀ i j, ∀ w ∈ (place e).frameWalls (Fin.last k) α i j,
        vectorMap (ψ' i.succ α.proj) (vectorMap (ψ i.succ α.proj) (w.1.1.1.1, w.1.1.2.1)) =
          (w.1.1.1.1, w.1.1.2.1) := by
      rintro i j w ⟨-, -, hw⟩
      obtain ⟨v, v', hv, he, -⟩ := mem_linkWall_place.1 hw
      rw [← he]
      exact h.inv h' hα.2 (mem_vectors_of_linkWall hv).1
    have hinvW : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
        ∀ w ∈ (place e).frameWalls (Fin.last k) α i j,
          vectorMap (ψ' (j.castLE (Nat.succ_le_succ i.isLt.le)) α.proj)
            (vectorMap (ψ (j.castLE (Nat.succ_le_succ i.isLt.le)) α.proj) w.2) = w.2 := by
      rintro i j w ⟨-, -, hw⟩
      obtain ⟨v, v', hv, -, he⟩ := mem_linkWall_place.1 hw
      rw [← he]
      exact h.inv h' hα.2 (mem_vectors_of_linkWall hv).2
    have hcyl := fun j => frameCylinder_place (e := e) (e' := e') (α := α)
      (T := vectorMap (ψ j α.proj)) fun v hv => (h.map j _ hα.2 v hv).symm
    have hwall := fun (i : Fin k) (j : Fin ((i : ℕ) + 1)) => frameWalls_place (e := e) (e' := e')
      (α := α) (j := j) (S := vectorMap (ψ i.succ α.proj))
      (T := vectorMap (ψ (j.castLE (Nat.succ_le_succ i.isLt.le)) α.proj))
      (fun v hv => (h.map _ _ hα.2 v hv).symm) fun v hv => (h.map _ _ hα.2 v hv).symm
    refine ⟨fun i j => ?_, fun i i' j => ?_⟩
    · have key := isCollared_image (hc1 i j) (η' := fun _ => min δ ε)
        (fun _ => ⟨min_le_left _ _, min_le_right _ _⟩) hε hR
        (hd (j.castLE (Nat.succ_le_succ i.isLt.le))) (h.collar _ _ hα.2)
        (hinv i.succ) (hinvS i j) fun w hw' => (coords_of_mem_wall (hw i j 0) hw').2.2.2
      rw [hcyl, hcyl, hwall]
      exact (congrArg (fun s => StructuredShape.IsCollared
        (⟨((place e).truncate k (Nat.le_succ k)).1, s⟩ : StructuredShape n k) i j _ _ _ _)
        (truncate_place_snd e e')).mp key
    · have key := isNested_image (hc2 i i' j) (η' := fun _ => min δ ε)
        (fun _ => ⟨min_le_left _ _, min_le_right _ _⟩) hR (hw i i'.succ 0)
        (hw (i'.castLE i.isLt.le) j 0) (hd _) (h.collar _ _ hα.2) (hd' _) (h'.collar _ _ hα.2)
        (hd (j.castLE (Nat.succ_le_succ (i'.isLt.le.trans i.isLt.le)))) (h.collar _ _ hα.2)
        (hinv i.succ) (hinvS i i'.succ) (hinvW i i'.succ) (hinvS (i'.castLE i.isLt.le) j)
      rw [hcyl, hwall, hwall, hwall]
      exact (congrArg (fun s => StructuredShape.IsNested
        (⟨((place e).truncate k (Nat.le_succ k)).1, s⟩ : StructuredShape n k) i i' j _ _ _ _ _)
        (truncate_place_snd e e')).mp key

end Move

end FibreFamily

end FurtherNotions.LinkBundle
