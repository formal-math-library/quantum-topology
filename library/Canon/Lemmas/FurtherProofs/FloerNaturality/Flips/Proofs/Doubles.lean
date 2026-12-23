/-
Doubles of based surfaces.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeDescent
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.DiscExtensions
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Faces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.FoldingGenus
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.SystemTowers
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# Doubles of based surfaces

A based surface without an open disc has two copies in its double, which is folded to the surface.
The half without the basepoint can be collapsed. Surgery on the copies there of a complete system of
a handlebody gives the surface back.

## Main definitions and results

* `FurtherProofs.FloerNaturality.IsDouble`: doubles;
* `FurtherProofs.FloerNaturality.IsDouble.exists_tower`: the tower of the surgeries.
-/

noncomputable section

open Set Function Metric Topology Canon FloerAnalysis FundamentalGroup
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F₀ F₁ D : BasedSurface} {G : Type} [Group G]

/-- A cocycle extends over a tower on top of a tower without handles when it extends over the
tower. -/
theorem Tower.extends_append_iff {t₀ : Tower F₀ F₁}
    (h₀ : ∀ φ : F₁ → F₁ → G, t₀.Extends φ) : ∀ {F : BasedSurface} (t : Tower F₁ F) (φ : F → F → G),
      (t₀.append t).Extends φ ↔ t.Extends φ
  | _, .refl, φ => iff_true_intro (h₀ φ)
  | _, .move _ t, _ => Tower.extends_append_iff h₀ t _
  | _, .handle _ _ t, _ => exists₂_congr fun φ' _ => and_congr_right fun _ =>
      and_congr_right fun _ => Tower.extends_append_iff h₀ t φ'

/-- The image of a loop. -/
theorem mapOfEq_eq_fromPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} {y : Y} (h : f x = y) {l : Path x x} {l' : Path y y} (hl : ∀ t, l' t = f (l t)) :
    mapOfEq f h (fromPath (.mk l)) = fromPath (.mk l') := by
  obtain rfl : (l.map f.continuous).cast h.symm h.symm = l' :=
    Path.ext (funext fun t => (hl t).symm)
  rw [mapOfEq_apply]
  rfl

/-- A loop that stays at one point dies. -/
theorem eq_one_of_loopRepresents_const {X : Type*} [TopologicalSpace X] {x z : X}
    {g : FundamentalGroup X x} (h : LoopRepresents (fun _ => z) g) : g = 1 := by
  obtain ⟨l, u, hl, rfl⟩ := h
  obtain rfl : l = .refl z := Path.ext (funext hl)
  refine congrArg fromPath ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- A copied circle dies in the double when it bounds in the handlebody and is collapsed. -/
theorem bounds_ker_foldHom {p q : C(D, F)} (hp : p D.point = F.point) (hq : q D.point = F.point)
    {X : Body F} [X.Normal] {γ : SimpleClosedCurve (𝓡 2) F} (hX : X.Bounds γ)
    {γ' : SimpleClosedCurve (𝓡 2) D} (hqγ : ∀ t, q (γ' t) = γ t) {z : F} (hpγ : ∀ t, p (γ' t) = z) :
    Body.Bounds (foldHom (mapOfEq p hp) (mapOfEq q hq) X).ker γ' := by
  obtain ⟨g, hg⟩ := Body.exists_loopRepresents γ'
  refine Body.bounds_iff.2 ⟨g, ?_, hg⟩
  have h1 := hg.mapOfEq p hp
  have h2 := hg.mapOfEq q hq
  rw [show p ∘ γ'.toFun = fun _ => z from funext hpγ] at h1
  rw [show q ∘ γ'.toFun = γ.toFun from funext hqγ] at h2
  exact Prod.ext (eq_one_of_loopRepresents_const h1)
    ((QuotientGroup.eq_one_iff _).2 (hX.mem inferInstance h2))

/-- The surface `D` is the double of `F` along a disc of the plane `d`: the map `q` folds it, and
`u` and `v` copy the surface `F` off the disc to its two halves. Off a larger disc the map `p` is
the same on the second half, which contains the basepoint, and constant on the first one. -/
structure IsDouble (p q : C(D, F)) (A B : Set D) (d : EuclideanSpace ℝ (Fin 2) → F) (r s : ℝ)
    (u v : F → D) : Prop extends IsFolding q A B d r where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d
  injective : Injective d
  pos : 0 < r
  lt : r < s
  left : IsHalf q A d r u
  right : IsHalf q B d r v
  point_notMem : F.point ∉ d '' closedBall 0 s
  apply_point : v F.point = D.point
  preserves : PreservesOrientationAt F.surface.orientation D.surface.orientation v F.point
  apply_right : ∀ x ∉ d '' ball 0 s, p (v x) = x
  exists_apply_left : ∃ z, ∀ x ∉ d '' ball 0 s, p (u x) = z

namespace IsDouble

variable {p q : C(D, F)} {A B : Set D} {d : EuclideanSpace ℝ (Fin 2) → F} {r s : ℝ} {u v : F → D}

/-- The planes. -/
theorem isOpenEmbedding (h : IsDouble p q A B d r s u v) : IsOpenEmbedding d :=
  h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective

/-- The basepoint is off the open disc. -/
theorem point_notMem_ball (h : IsDouble p q A B d r s u v) : F.point ∉ d '' ball 0 s := fun h' =>
  h.point_notMem (image_mono ball_subset_closedBall h')

/-- The smaller disc. -/
theorem notMem_ball (h : IsDouble p q A B d r s u v) {x : F} (hx : x ∉ d '' ball 0 s) :
    x ∉ d '' closedBall 0 r ∧ x ∉ d '' ball 0 r :=
  ⟨fun h' => hx (image_mono (closedBall_subset_ball h.lt) h'),
    fun h' => hx (image_mono (ball_subset_ball h.lt.le) h')⟩

/-- The basepoints. -/
theorem map_point (h : IsDouble p q A B d r s u v) : p D.point = F.point ∧ q D.point = F.point :=
  h.apply_point ▸ ⟨h.apply_right _ h.point_notMem_ball,
    h.right.apply_eq _ (h.notMem_ball h.point_notMem_ball).2⟩

/-- The copies are disjoint. -/
theorem ne (h : IsDouble p q A B d r s u v) {x y : F} (hx : x ∉ d '' ball 0 s)
    (hy : y ∉ d '' ball 0 r) : u x ≠ v y := fun hxy => by
  have h1 := h.inter_eq.le ⟨h.left.image_eq.le ⟨x, (h.notMem_ball hx).2, rfl⟩,
    h.right.image_eq.le ⟨y, hy, hxy.symm⟩⟩
  rw [mem_preimage, h.left.apply_eq x (h.notMem_ball hx).2] at h1
  exact (h.notMem_ball hx).1 (image_mono sphere_subset_closedBall h1)

/-- On the surface off the disc the first copy is injective. -/
theorem injOn (h : IsDouble p q A B d r s u v) : InjOn u (d '' ball 0 s)ᶜ := fun x hx y hy hxy => by
  rw [← h.left.apply_eq x (h.notMem_ball hx).2, hxy, h.left.apply_eq y (h.notMem_ball hy).2]

/-- **Copied systems.** -/
theorem isCircleSystem (h : IsDouble p q A B d r s u v) {X : Body F} {n : ℕ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : X.IsOfSystem a)
    (had : ∀ i, (a i).range ⊆ (d '' ball 0 s)ᶜ) :
    D.IsCircleSystem (range fun i => u '' (a i).range) where
  finite := finite_range _
  exists_curve := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨γ, hγ⟩ := exists_curve_image (γ := a i) (u := u) (fun x hx =>
      h.left.isLocalDiffeomorphAt x (h.notMem_ball (had i hx)).1) (h.injOn.mono (had i))
    exact ⟨γ, (congrArg range (funext hγ)).trans (range_comp u (a i).toFun)⟩
  disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact disjoint_left.1 (ha.1 fun h => hij (by rw [h])) hx
      (h.injOn (had j hy) (had i hx) hyx ▸ hy)
  notMem := by
    rintro _ ⟨i, rfl⟩ ⟨x, hx, hxw⟩
    exact h.ne (had i hx) (h.notMem_ball h.point_notMem_ball).2 (hxw.trans h.apply_point.symm)
  isConnected := by
    rw [sUnion_range, ← image_iUnion]
    refine h.isConnected_compl h.isOpenEmbedding h.pos h.left
      (isClosed_iUnion_of_finite fun i => (a i).isCompact_range.isClosed) ?_ ha.2.2.1
    exact disjoint_iUnion_left.2 fun i => disjoint_left.2 fun x hx => (h.notMem_ball (had i hx)).1

/-- **The tower of a double.** Surgery on the copies of a complete system gives the surface back. -/
theorem exists_tower (h : IsDouble p q A B d r s u v) {X : Body F} [X.Normal] {n : ℕ}
    {a : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : X.IsCompleteSystem a)
    (had : ∀ i, (a i).range ⊆ (d '' ball 0 s)ᶜ)
    (he : ∀ K : Cut D, K.curve.range ∈ range (fun i => u '' (a i).range) → ∃ e : K.Dual,
      (∀ i, u '' (a i).range ≠ K.curve.range → Disjoint e.curve.range (u '' (a i).range)) ∧
        Body.Bounds (mapOfEq q h.map_point.2).ker e.curve) :
    ∃ t : Tower F D, t.IsOver ((MonoidHom.id _).prod (QuotientGroup.mk' X)) (MonoidHom.snd _ _)
        (foldHom (mapOfEq p h.map_point.1) (mapOfEq q h.map_point.2) X) ∧
      ∀ {G : Type} [Group G] {ψ : D → D → G}, D.IsCocycle ψ →
        (t.Extends ψ ↔ ∀ i, Killed ψ (u '' (a i).range)) := by
  have hc := h.isCircleSystem ha.isOfSystem had
  set c : Set (Set D) := range fun i => u '' (a i).range
  obtain ⟨z, hz⟩ := h.exists_apply_left
  have hn : c.ncard = n := by
    have hinj : Injective fun i => u '' (a i).range := fun i j hij => by_contra fun hne =>
      disjoint_left.1 (ha.isOfSystem.1 hne) (mem_range_self 0)
        ((h.injOn.image_eq_image_iff (had i) (had j)).1 hij ▸ mem_range_self 0)
    rw [ncard_range_of_injective hinj, Nat.card_fin]
  obtain ⟨F₀, m, ρ₀, t, hm, ht, hl, hg, hk⟩ := hc.exists_tower
    (κ := MonoidHom.snd _ _) (ρ := foldHom (mapOfEq p h.map_point.1) (mapOfEq q h.map_point.2) X)
    (by
      rintro γ ⟨i, hi⟩
      obtain ⟨γ', hγ'⟩ := exists_curve_image (γ := a i) (u := u) (fun x hx =>
        h.left.isLocalDiffeomorphAt x (h.notMem_ball (had i hx)).1) (h.injOn.mono (had i))
      refine Body.Bounds.of_range_eq (bounds_ker_foldHom h.map_point.1 h.map_point.2
        (ha.isOfSystem.2.2.2.2.1 i) (γ' := γ') (fun t => ?_) (z := z) fun t => ?_)
        (((congrArg range (funext hγ')).trans (range_comp u (a i).toFun)).trans hi)
      · rw [hγ', h.left.apply_eq _ (h.notMem_ball (had i ⟨t, rfl⟩)).2]
      · rw [hγ', hz _ (had i ⟨t, rfl⟩)])
    (fun K hK => by
      obtain ⟨e, he, hb⟩ := he K hK
      refine ⟨e, ?_, hb.mono fun x hx => ?_⟩
      · rintro _ ⟨i, rfl⟩ hi
        exact he i hi
      · rw [MonoidHom.mem_ker] at hx ⊢
        show QuotientGroup.mk' X _ = 1
        rw [hx, map_one])
  -- the surface after surgery has the right genus
  obtain ⟨g, k, -⟩ := StandardSurface.exists_diffeomorph_standardSurface F₀.surface
  have hF₀ : Surface.IsOfType F₀ g 0 0 :=
    (StableMappingClass.isOfType_closedModel g).of_homeomorph k.toHomeomorph.symm
  obtain rfl : g = n := by
    have := (hg g hF₀).genus_unique (h.isOfType h.isOpenEmbedding h.pos ha.isOfType)
    omega
  -- the second copy leads there
  have hvc : ∀ x ∉ d '' ball 0 r, v x ∉ ⋃₀ c := by
    rintro x hx ⟨_, ⟨i, rfl⟩, y, hy, hyx⟩
    exact h.ne (had i hy) hx hyx
  have hball : ∀ {x}, x ∉ d '' closedBall 0 r → x ∉ d '' ball 0 r := fun hx h' =>
    hx (image_mono ball_subset_closedBall h')
  obtain ⟨β, hβ⟩ := exists_diffeomorph_extension (j := m ∘ v) ha.isOfType hF₀ h.isLocalDiffeomorph
    h.injective h.pos h.lt (fun x hx => (h.right.isLocalDiffeomorphAt x hx).comp _ _
      (hm.isLocalDiffeomorphAt _ (hvc x (hball hx)))) fun x hx y hy hxy => by
        rw [← h.right.apply_eq x (hball hx), ← h.right.apply_eq y (hball hy),
          hm.injOn (hvc x (hball hx)) (hvc y (hball hy)) hxy]
  have hw := h.point_notMem
  have hβ' : ∀ x ∉ d '' closedBall 0 s, β x = m (v x) := fun x hx =>
    hβ x fun h' => hx (image_mono ball_subset_closedBall h')
  have hwr := h.notMem_ball h.point_notMem_ball
  have hvw := h.right.isLocalDiffeomorphAt _ hwr.1
  obtain ⟨b, rfl⟩ := exists_diffeo β (by rw [hβ' _ hw, h.apply_point, hm.map_point])
    (x := F.point) (((hm.preserves _ (hvc _ hwr.2)).comp h.preserves
      ((hm.isLocalDiffeomorphAt _ (hvc _ hwr.2)).mdifferentiableAt (by simp))
      (hvw.mdifferentiableAt (by simp))).congr (by
        filter_upwards [((isCompact_closedBall _ _).image
          h.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds hw] with x hx
        exact hβ' x hx))
  refine ⟨(Tower.move b .refl).append t, Tower.IsOver.append ?_ ht, fun hψ => ?_⟩
  · show ρ₀.comp b.loops = _
    ext1 x
    obtain ⟨l₀, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
    have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨l, hl', h₀⟩ := Path.exists_homotopic_forall_notMem_image_closedBall
      (by simp [← Module.finrank_eq_rank]) h.isOpenEmbedding (h.pos.trans h.lt).le hw hw l₀
    rw [Path.Homotopic.Quotient.eq.2 h₀]
    have hr : ∀ t, l t ∉ d '' ball 0 r := fun t h' =>
      hl' t (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall h.lt.le)) h')
    let k : Path D.point D.point := (l.map' (h.right.continuousOn.mono
      (range_subset_iff.2 hr))).cast h.apply_point.symm h.apply_point.symm
    let k₀ : Path F₀.point F₀.point :=
      (l.map b.toDiffeomorph.continuous).cast b.map_point.symm b.map_point.symm
    have h1 := hl k k₀ (fun t => hvc _ (hr t)) fun t => hβ' _ (hl' t)
    have h2 : b.loops (fromPath (.mk l)) = fromPath (.mk k₀) :=
      mapOfEq_eq_fromPath _ b.map_point fun _ => rfl
    show ρ₀ (b.loops (fromPath (.mk l))) = _
    rw [h2, ← h1]
    refine Prod.ext (mapOfEq_eq_fromPath p h.map_point.1 fun t => ?_)
      (congrArg (QuotientGroup.mk' X) (mapOfEq_eq_fromPath q h.map_point.2 fun t => ?_))
    · exact (h.apply_right _ fun h' => hl' t (image_mono ball_subset_closedBall h')).symm
    · exact (h.right.apply_eq _ (hr t)).symm
  · rw [Tower.extends_append_iff (t₀ := .move b .refl) fun _ => trivial, hk hψ]
    exact forall_mem_range

end IsDouble

end FurtherProofs.FloerNaturality

end
