/-
The kernel of a map over an open set is finitely generated.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.DiscTube
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.HandleSheet
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Suspension

/-!
# The kernel over an open set is finitely generated

Let `f : M → N` be a map of a closed four-manifold and `W` an open set of `N`, with a system of
coefficients of rank one.  If `f` is one to one over the points off `W`, except at points near which
the part of `M` off `W` is a flat surface, then the classes over `W` that die in `W` form a finitely
generated module: they come from a neighbourhood of a compact set, which is covered by finitely many
charts.

## Main definitions

* `HandleCalculus.Gompf.finitePart`: the points near which the homology is finitely generated.

## Main results

* `HandleCalculus.Gompf.exists_isFiniteImage_of_subset`: a neighbourhood of a compact set.
* `HandleCalculus.Gompf.exists_isFiniteImage_of_tube`: the complement of a surface with a tube.
* `HandleCalculus.Gompf.finite_ker_pushHomology`: the kernel.
-/

open Canon Canon.EdgeTwist Set Function Topology Finsupp
open HandleCalculus.Wall (ClosedFour)

noncomputable section

namespace HandleCalculus.Gompf

section Images

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {θ : EdgeTwist X R}

/-- If the homology of a set is finitely generated, so are its cycles up to boundaries. -/
theorem isFiniteImage_self {A : Set X} {k : ℕ} (h : Module.Finite R (θ.Homology A k)) :
    θ.IsFiniteImage A A k := by
  obtain ⟨s, hs⟩ := h.fg_top
  choose z hz using fun a : θ.Homology A k => relClass_surjective a
  let F := Submodule.span R ((fun a => (z a : TwistedChains X R k)) '' s)
  refine ⟨F, Submodule.fg_span (s.finite_toSet.image _), fun c hc => ?_⟩
  let P : Submodule R (θ.cyclesIn A k) := (F ⊔ θ.boundariesIn A k).comap (Submodule.subtype _)
  have h1 : P.map (relClass θ.boundary (twistedWithin R A) (fun _ => ⊥) k) = ⊤ :=
    top_le_iff.1 (hs ▸ Submodule.span_le.2 fun a ha =>
      ⟨z a, Submodule.mem_sup_left (Submodule.subset_span ⟨a, ha, rfl⟩), hz a⟩)
  obtain ⟨y, hy, hyc⟩ := h1.ge (Submodule.mem_top
    (x := relClass θ.boundary (twistedWithin R A) (fun _ => ⊥) k ⟨c, hc⟩))
  obtain ⟨w, hw, h0⟩ := relClass_eq_zero.1 ((map_sub _ _ _).trans (sub_eq_zero.2 hyc.symm))
  rw [Submodule.mem_bot, sub_eq_zero] at h0
  have h2 : c - y ∈ θ.boundariesIn A k := ⟨w, hw, h0.symm⟩
  exact sub_add_cancel c (y : TwistedChains X R k) ▸ add_mem (Submodule.mem_sup_right h2) hy

/-- Classes that come from a set with finite image form a finitely generated module. -/
theorem fg_of_isFiniteImage [IsNoetherianRing R] {A : Set X} {k : ℕ} (h : θ.IsFiniteImage A univ k)
    {P : Submodule R (θ.Homology univ k)} (hP : ∀ a ∈ P, ∃ z : θ.cyclesIn univ k,
      (z : TwistedChains X R k) ∈ θ.cyclesIn A k ∧
        relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥) k z = a) : P.FG := by
  obtain ⟨F, hF, hle⟩ := h
  have := isNoetherian_of_fg_of_noetherian F hF
  let F' : Submodule R (θ.cyclesIn univ k) := F.comap (Submodule.subtype _)
  have hF' : F'.FG := Submodule.fg_of_fg_map_injective _ (Submodule.injective_subtype _)
    (.of_le_of_isNoetherian (Submodule.map_comap_le _ F))
  let q := relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥) k
  have := isNoetherian_of_fg_of_noetherian _ (hF'.map q)
  refine .of_le_of_isNoetherian (T := F'.map q) fun a ha => ?_
  obtain ⟨z, hz, rfl⟩ := hP a ha
  obtain ⟨y, hy, _, ⟨w, hw, rfl⟩, hz⟩ := Submodule.mem_sup.1 (hle hz)
  have hw' : θ.boundary k w ∈ θ.cyclesIn univ k := by
    cases k with
    | zero => exact θ.boundary_mem_within hw
    | succ k => exact ⟨θ.boundary_mem_within hw, (Submodule.mem_bot R).2 (θ.boundary_boundary w)⟩
  have hy' : y ∈ θ.cyclesIn univ k := (eq_sub_of_add_eq hz).symm ▸ sub_mem z.2 hw'
  refine ⟨⟨y, hy'⟩, hy, sub_eq_zero.1 ((map_sub _ _ _).symm.trans (relClass_eq_zero.2
    ⟨-w, neg_mem hw, ?_⟩))⟩
  rw [Submodule.mem_bot, map_neg, Submodule.coe_sub, ← hz]
  simp

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → M} {B : Set M}

/-- A convex set in the coordinates of a chart. -/
theorem isConvexPiece_preimage (hc : IsEmbedding c) {C : Set E} (hC : Convex ℝ C)
    (hB : c '' C ⊆ B) : IsConvexPiece (Subtype.val ⁻¹' (c '' C) : Set ↥B) := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := .ofFinrankEq (by simp)
  exact ⟨_, L '' C, hC.linear_image L.toLinearMap, ⟨(SingularHomology.subspaceHomeomorph _ hB
    fun _ => Iff.rfl).trans ((hc.homeomorphImage C).symm.trans (L.toHomeomorph.image C))⟩⟩

/-- The homology of a finite union of convex open sets in the coordinates of a chart is finitely
generated. -/
theorem isFiniteImage_iUnion [IsNoetherianRing R] (hc : IsOpenEmbedding c) (θ : EdgeTwist ↥B R)
    {ι : Type*} (s : Finset ι) : ∀ {C : ι → Set E}, (∀ i, IsOpen (C i)) → (∀ i, Convex ℝ (C i)) →
      (∀ i, c '' C i ⊆ B) → ∀ k, θ.IsFiniteImage (Subtype.val ⁻¹' (c '' ⋃ i ∈ s, C i))
        (Subtype.val ⁻¹' (c '' ⋃ i ∈ s, C i)) k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ k => by simpa using isFiniteImage_empty _
  | insert a s ha ih =>
    intro C ho hC hB k
    have h1 := fun k => isFiniteImage_self (θ.finite_homology_of_isConvexPiece
      (isConvexPiece_preimage hc.isEmbedding (hC a) (hB a)) k)
    have h2 := ih ho hC hB
    have h3 := ih (C := fun i => C a ∩ C i) (fun i => (ho a).inter (ho i))
      (fun i => (hC a).inter (hC i)) fun i => (image_mono inter_subset_left).trans (hB a)
    rw [Finset.set_biUnion_insert, image_union, preimage_union]
    cases k with
    | zero => exact (h1 0).union_zero (h2 0)
    | succ k =>
      refine .union ((hc.isOpenMap _ (ho a)).preimage continuous_subtype_val)
        ((hc.isOpenMap _ (isOpen_biUnion fun i _ => ho i)).preimage continuous_subtype_val)
        subset_rfl subset_rfl subset_rfl subset_rfl (h1 _) (h2 _) ?_
      rw [← preimage_inter, ← image_inter hc.injective, inter_iUnion₂]
      exact h3 k

/-- The points with small neighbourhoods whose parts in `B` have finitely generated homology. -/
def finitePart (θ : EdgeTwist ↥B R) : Set M :=
  interior {y | ∀ V, IsOpen V → y ∈ V → ∀ k, ∃ V', IsOpen V' ∧ y ∈ V' ∧ V' ⊆ V ∧
    θ.IsFiniteImage (Subtype.val ⁻¹' V') (Subtype.val ⁻¹' V) k}

/-- A chart in which a set is a finite union of convex open sets. -/
theorem range_subset_finitePart [IsNoetherianRing R] (hc : IsOpenEmbedding c) (θ : EdgeTwist ↥B R)
    {ι : Type*} [Fintype ι] {C : ι → Set E} (ho : ∀ i, IsOpen (C i)) (hC : ∀ i, Convex ℝ (C i))
    (hB : ∀ p, c p ∈ B ↔ ∃ i, p ∈ C i) : range c ⊆ finitePart θ := by
  refine interior_maximal ?_ hc.isOpen_range
  rintro _ ⟨p, rfl⟩ V hV hp k
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 (hV.preimage hc.continuous) p hp
  refine ⟨c '' Metric.ball p r, hc.isOpenMap _ Metric.isOpen_ball,
    mem_image_of_mem c (Metric.mem_ball_self hr), image_subset_iff.2 hrV, ?_⟩
  refine (isFiniteImage_iUnion hc θ Finset.univ (C := fun i => Metric.ball p r ∩ C i)
    (fun i => Metric.isOpen_ball.inter (ho i)) (fun i => (convex_ball p r).inter (hC i))
    (fun i => by rintro _ ⟨q, hq, rfl⟩; exact (hB q).2 ⟨i, hq.2⟩) k).mono ?_ ?_
  · rintro ⟨_, hx⟩ ⟨q, hq, rfl⟩
    obtain ⟨i, hi⟩ := (hB q).1 hx
    exact ⟨q, mem_iUnion₂.2 ⟨i, Finset.mem_univ i, hq, hi⟩, rfl⟩
  · rintro ⟨_, hx⟩ ⟨q, hq, rfl⟩
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hq
    exact hrV hi.1

/-- A compact set of such points has a neighbourhood of this kind. -/
theorem exists_isFiniteImage_of_subset [IsNoetherianRing R] [T2Space M] (θ : EdgeTwist ↥B R)
    (hB : B ⊆ finitePart θ) {K : Set M} (hK : IsCompact K) (hKθ : K ⊆ finitePart θ) (k : ℕ) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ θ.IsFiniteImage (Subtype.val ⁻¹' V) univ k := by
  obtain ⟨V, hV, hKV, -, h⟩ := exists_isFiniteImage_of_local (θ := θ)
    (i := fun x : B => (⟨x, hB x.2⟩ : finitePart θ)) (by fun_prop) (fun k y V hV hy => by
      obtain ⟨V', h1, h2, h3, h4⟩ := interior_subset y.2 (Subtype.val '' V)
        (isOpen_interior.isOpenMap_subtype_val _ hV) ⟨y, hy, rfl⟩ k
      refine ⟨Subtype.val ⁻¹' V', h1.preimage continuous_subtype_val, h2, fun z hz => ?_,
        h4.mono subset_rfl fun x hx => ?_⟩
      · obtain ⟨w, hw, he⟩ := h3 hz
        exact Subtype.ext he ▸ hw
      · obtain ⟨w, hw, he⟩ := hx
        obtain rfl : w = ⟨x, hB x.2⟩ := Subtype.ext he
        exact hw) k (Subtype.val ⁻¹' K) ((IsInducing.subtypeVal.isCompact_preimage_iff
          (by rwa [Subtype.range_coe])).2 hK) univ isOpen_univ (subset_univ _)
  refine ⟨Subtype.val '' V, isOpen_interior.isOpenMap_subtype_val _ hV, fun y hy =>
    ⟨⟨y, hKθ hy⟩, hKV hy, rfl⟩, h.mono (fun x hx => ?_) (subset_univ _)⟩
  obtain ⟨w, hw, he⟩ := hx
  obtain rfl : w = ⟨x, hB x.2⟩ := Subtype.ext he
  exact hw

end Images

section Tubes

variable {X Y L : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace L] {R : Type}
  [CommRing R] {k : ℕ} {A B : Set X}

/-- The homology of a set that moves within a larger one into a space with finitely generated
homology has finitely generated image. -/
theorem isFiniteImage_of_homotopy {θ : EdgeTwist X R} (K : C(unitInterval × Y, X))
    (h0 : IsEmbedding (K.curry 0)) (hA : A ⊆ range (K.curry 0)) (hK : ∀ t x, K (t, x) ∈ B)
    {l : C(L, X)} (hl : IsEmbedding l) (hlB : range l ⊆ B) (h1 : ∀ x, K (1, x) ∈ range l)
    (hL : (θ.comap l).IsFiniteImage univ univ k) : θ.IsFiniteImage A B k := by
  obtain ⟨F, hF, hle⟩ := hL
  refine ⟨F.map (pushTwisted R l k), hF.map _, fun z hz => ?_⟩
  obtain ⟨c, rfl⟩ := exists_pushTwisted_eq_of_range h0
    (twistedWithin_mono hA (mem_of_mem_relCycles hz))
  obtain ⟨d, hd⟩ := exists_pushTwisted_eq_of_range hl
    (pushEnd_mem_within θ K (A := univ) (fun x _ => h1 x) (c := c) (twistedWithin_univ.ge trivial))
  obtain ⟨hd', hP⟩ : d ∈ (θ.comap l).cyclesIn univ k ∧ θ.boundary k (θ.prism K k c) =
      θ.pushEnd K k c - pushTwisted R (K.curry 0) k c := by
    cases k with
    | zero => exact ⟨twistedWithin_univ.ge trivial, θ.boundary_prism_zero K c⟩
    | succ k =>
      have hc : (θ.comap (K.curry 0)).boundary k c = 0 := pushTwisted_injective h0.injective
        ((θ.boundary_pushTwisted (K.curry 0) c).trans (((Submodule.mem_bot R).1 hz.2).trans
          (map_zero (pushTwisted R (K.curry 0) k)).symm))
      refine ⟨⟨twistedWithin_univ.ge trivial, ?_⟩, θ.boundary_prism_of_boundary_eq_zero K hc⟩
      show (θ.comap l).boundary k d = 0
      refine pushTwisted_injective hl.injective ((θ.boundary_pushTwisted l d).trans ?_)
      rw [hd, boundary_pushEnd, hc, map_zero (θ.pushEnd K k), map_zero (pushTwisted R l k)]
  obtain ⟨y, hy, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hle hd')
  rw [map_add, θ.boundary_pushTwisted l] at hd
  refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, _, ⟨pushTwisted R l (k + 1) w - θ.prism K k c,
    sub_mem (twistedWithin_mono hlB (pushTwisted_mem_within l (mapsTo_range _ _) hw))
      (θ.prism_mem_within K (A := univ) (fun t x _ => hK t x) (twistedWithin_univ.ge trivial)),
    rfl⟩, ?_⟩
  rw [map_sub, hP, ← hd]
  abel

variable {S E P : Type} [TopologicalSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [Zero P] {t : S × P → X} {c : E → X}

/-- A factor of an open part of a manifold is locally contractible. -/
theorem exists_contraction (ht : IsOpenEmbedding t) (hc : IsOpenEmbedding c)
    (hct : range c ⊆ range t) {s : S} (hs : t (s, 0) ∈ range c) :
    ∃ G : C(unitInterval × {a : S // t (a, 0) ∈ range c}, S),
      (∀ a, G (0, a) = a) ∧ (∀ a, G (1, a) = s) ∧ ∀ q, ∃ v, t (G q, v) ∈ range c := by
  let e := ht.isEmbedding.toHomeomorph
  let e' := hc.isEmbedding.toHomeomorph
  have he : ∀ x, t (e.symm x) = x := fun x => congrArg Subtype.val (e.apply_symm_apply x)
  have he' : ∀ x, c (e'.symm x) = x := fun x => congrArg Subtype.val (e'.apply_symm_apply x)
  let G : C(unitInterval × {a : S // t (a, 0) ∈ range c}, range t) :=
    ⟨fun q => ⟨c ((1 - (q.1 : ℝ)) • e'.symm ⟨t (q.2, 0), q.2.2⟩ + (q.1 : ℝ) • e'.symm ⟨_, hs⟩),
      hct ⟨_, rfl⟩⟩, by
        have := ht.continuous
        have := hc.continuous
        fun_prop⟩
  refine ⟨⟨fun q => (e.symm (G q)).1, by fun_prop⟩, fun a => ?_, fun a => ?_, fun q =>
    ⟨(e.symm (G q)).2, ?_⟩⟩
  · have h : e.symm (G (0, a)) = (a.1, 0) := ht.injective ((he _).trans (by simp [G, he']))
    exact congrArg Prod.fst h
  · have h : e.symm (G (1, a)) = (s, 0) := ht.injective ((he _).trans (by simp [G, he']))
    exact congrArg Prod.fst h
  · exact (he (G q)).symm ▸ ⟨_, rfl⟩

/-- The punctured disc is a union of four convex open sets. -/
theorem isFiniteImage_puncturedDisc [IsNoetherianRing R] {r : ℝ}
    (θ : EdgeTwist ↥{v : EuclideanSpace ℝ (Fin 2) | v ∈ Metric.ball 0 r ∧ v ≠ 0} R) (k : ℕ) :
    θ.IsFiniteImage univ univ k := by
  let L : Fin 2 × Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i =>
    (cond i.2 1 (-1) : ℝ) • EuclideanSpace.proj i.1
  refine (isFiniteImage_iUnion .id θ Finset.univ (C := fun i => Metric.ball 0 r ∩ L i ⁻¹' Ioi 0)
    (fun i => Metric.isOpen_ball.inter (isOpen_Ioi.preimage (L i).continuous))
    (fun i => (convex_ball 0 r).inter ((convex_Ioi 0).linear_preimage (L i).toLinearMap))
    (fun i => ?_) k).mono (fun v _ => ?_) (subset_univ _)
  · rintro _ ⟨v, ⟨hv, h⟩, rfl⟩
    refine ⟨hv, fun h0 => ?_⟩
    have h1 : (0 : ℝ) < cond i.2 1 (-1) * v i.1 := h
    rw [show v = 0 from h0] at h1
    simp at h1
  · obtain ⟨j, hj⟩ := not_forall.1 fun h => v.2.2 (PiLp.ext h)
    refine ⟨v, mem_iUnion₂.2 ?_, rfl⟩
    rcases (show v.1 j ≠ 0 from hj).lt_or_gt with hj | hj
    · exact ⟨(j, false), Finset.mem_univ _, v.2.1, show 0 < (-1 : ℝ) * v.1 j by linarith⟩
    · exact ⟨(j, true), Finset.mem_univ _, v.2.1, show 0 < (1 : ℝ) * v.1 j by linarith⟩

/-- **Near a surface with a tube** the homology of its complement is finitely generated. -/
theorem exists_isFiniteImage_of_tube [IsNoetherianRing R] {B V : Set X} (θ : EdgeTwist ↥B R)
    {t : S × EuclideanSpace ℝ (Fin 2) → X} (ht : IsOpenEmbedding t) (hB : ∀ p, t p ∈ B ↔ p.2 ≠ 0)
    {A : Set S} {r : ℝ} (hr : 0 < r) (hAV : t '' (A ×ˢ Metric.ball 0 r) ⊆ V) {c : E → X}
    (hc : IsOpenEmbedding c) (hcA : range c ⊆ t '' (A ×ˢ univ)) {s : S} (hs : t (s, 0) ∈ range c)
    (k : ℕ) : ∃ V', IsOpen V' ∧ t (s, 0) ∈ V' ∧ V' ⊆ V ∧
      θ.IsFiniteImage (Subtype.val ⁻¹' V') (Subtype.val ⁻¹' V) k := by
  obtain ⟨G, hG0, hG1, hG⟩ := exists_contraction ht hc (hcA.trans (image_subset_range _ _)) hs
  have hGA : ∀ q, G q ∈ A := fun q => by
    obtain ⟨v, hv⟩ := hG q
    obtain ⟨⟨a, w⟩, ⟨ha, -⟩, h⟩ := hcA hv
    obtain rfl : a = G q := congrArg Prod.fst (ht.injective h)
    exact ha
  let A' : Set S := {a | t (a, 0) ∈ range c}
  have hA' : A' ⊆ A := fun a ha => by
    have h := hGA (0, ⟨a, ha⟩)
    rwa [hG0] at h
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {v | v ∈ Metric.ball 0 r ∧ v ≠ 0}
  have htc := ht.continuous
  let j : C(S × L, ↥B) := ⟨fun p => ⟨t (p.1, p.2), (hB _).2 p.2.2.2⟩, by fun_prop⟩
  let K : C(unitInterval × ({a : S // t (a, 0) ∈ range c} × L), ↥B) :=
    j.comp ⟨fun q => (G (q.1, q.2.1), q.2.2), by fun_prop⟩
  let l : C(L, ↥B) := j.comp ⟨fun v => (s, v), by fun_prop⟩
  have hjV : ∀ a ∈ A, ∀ v : L, (j (a, v) : X) ∈ V := fun a ha v => hAV ⟨(a, v), ⟨ha, v.2.1⟩, rfl⟩
  refine ⟨t '' (A' ×ˢ Metric.ball 0 r), ht.isOpenMap _ ((hc.isOpen_range.preimage
    (by fun_prop)).prod Metric.isOpen_ball), ⟨(s, 0), ⟨hs, Metric.mem_ball_self hr⟩, rfl⟩,
    (image_mono (prod_mono_left hA')).trans hAV, isFiniteImage_of_homotopy K ?_ ?_
      (fun τ q => hjV _ (hGA _) _) (l := l) ?_ ?_ (fun q => ⟨q.2, ?_⟩)
        (isFiniteImage_puncturedDisc _ k)⟩
  · refine .of_comp (K.curry 0).continuous continuous_subtype_val ?_
    rw [show Subtype.val ∘ K.curry 0 = t ∘ Prod.map Subtype.val Subtype.val from
      funext fun q => congrArg (fun a => t (a, (q.2 : EuclideanSpace ℝ (Fin 2)))) (hG0 q.1)]
    exact ht.isEmbedding.comp (.prodMap .subtypeVal .subtypeVal)
  · rintro ⟨_, hx⟩ ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨v, hv, (hB _).1 hx⟩),
      Subtype.ext (congrArg (fun a => t (a, v)) (hG0 ⟨a, ha⟩))⟩
  · refine .of_comp l.continuous continuous_subtype_val ?_
    exact ht.isEmbedding.comp ((isEmbedding_prodMkRight s).comp .subtypeVal)
  · rintro _ ⟨v, rfl⟩
    exact hjV s (hA' hs) v
  · exact Subtype.ext (congrArg (fun a => t (a, (q.2 : EuclideanSpace ℝ (Fin 2)))) (hG1 q.1).symm)

end Tubes

/-- A point of an open set of a closed four-manifold has a chart in the set. -/
theorem exists_isOpenEmbedding_mem_range {M : ClosedFour} {O : Set M.carrier} (hO : IsOpen O)
    {y : M.carrier} (hy : y ∈ O) :
    ∃ c : CellModel 0 4 → M.carrier, IsOpenEmbedding c ∧ range c ⊆ O ∧ y ∈ range c := by
  obtain ⟨_, φ, hφ, hφO, hφy⟩ := exists_isCellTube (k := 0) (l := 4) (c := fun _ => y) rfl
    contMDiff_const (injective_of_subsingleton _)
    (fun x u v _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) u v) one_pos hO fun _ _ => hy
  exact ⟨φ, hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hφ.injective, hφO,
    _, hφy 0⟩

/-- **The kernel over an open set is finitely generated.**  Let a map of a closed four-manifold be
one to one over a neighbourhood of each point off `W`, except at points where the preimage of the
complement of `W` is a flat surface.  Then the kernel of the map over `W` is finitely generated. -/
theorem finite_ker_pushHomology {M : ClosedFour} {N : Type} [TopologicalSpace N] [T2Space N]
    {f : C(M.carrier, N)} {W : Set N} (hW : IsOpen W)
    (h : ∀ y, f y ∉ W → (∀ᶠ q in 𝓝 (f y), ∃! x, f x = q) ∨
      ∃ (S : Type) (_ : TopologicalSpace S) (t : S × EuclideanSpace ℝ (Fin 2) → M.carrier),
        IsOpenEmbedding t ∧ y ∈ range t ∧ ∀ p, f (t p) ∈ W ↔ p.2 ≠ 0)
    {S : Type} [CommRing S] [IsNoetherianRing S] (θ : EdgeTwist W S) (k : ℕ) :
    Module.Finite S (LinearMap.ker (θ.pushHomology (f.restrictPreimage W) k)) := by
  set g := f.restrictPreimage W
  set η := θ.comap g
  -- the points near which the homology over `W` is finitely generated
  have hAW : ∀ y, f y ∈ W → y ∈ finitePart η := fun y hy => by
    obtain ⟨c, hc, hcW, hcy⟩ := exists_isOpenEmbedding_mem_range (hW.preimage f.continuous) hy
    exact range_subset_finitePart hc η (C := fun _ : Unit => univ) (fun _ => isOpen_univ)
      (fun _ => convex_univ) (fun p => iff_of_true (hcW (mem_range_self p)) ⟨(), trivial⟩) hcy
  have hAt : ∀ {S : Type} [TopologicalSpace S] {t : S × EuclideanSpace ℝ (Fin 2) → M.carrier},
      IsOpenEmbedding t → (∀ p, f (t p) ∈ W ↔ p.2 ≠ 0) → range t ⊆ finitePart η := fun ht htW => by
    refine interior_maximal ?_ ht.isOpen_range
    rintro _ ⟨⟨s, v⟩, rfl⟩
    by_cases hv : v = 0
    · subst hv
      intro V hV hs k
      obtain ⟨A, O, hA, hO, hsA, h0, hAO⟩ := isOpen_prod_iff.1 (hV.preimage ht.continuous) s 0 hs
      obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO 0 h0
      obtain ⟨c, hc, hcA, hcs⟩ := exists_isOpenEmbedding_mem_range
        (ht.isOpenMap _ (hA.prod isOpen_univ)) ⟨(s, 0), ⟨hsA, mem_univ _⟩, rfl⟩
      exact exists_isFiniteImage_of_tube η ht htW hr (image_subset_iff.2
        ((prod_mono_right hrO).trans hAO)) hc hcA hcs k
    · exact interior_subset (hAW _ ((htW (s, v)).2 hv))
  -- the points over which the map is one to one
  let O : Set N := {q | ∀ᶠ q' in 𝓝 q, ∃! x, f x = q'}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hOA : ∀ y, f y ∉ O → y ∈ finitePart η := fun y hy => by
    by_cases hyW : f y ∈ W
    · exact hAW y hyW
    · obtain ⟨S, _, t, h1, h2, h3⟩ := (h y hyW).resolve_left hy
      exact hAt h1 h3 h2
  obtain ⟨V, hV, hOV, hfin⟩ := exists_isFiniteImage_of_subset η (fun y hy => hAW y hy)
    (hO.isClosed_compl.preimage f.continuous).isCompact hOA k
  -- the map is a homeomorphism off a part of `W`
  let U : Set W := Subtype.val ⁻¹' (f '' Vᶜ)ᶜ
  have hU : IsOpen U := (f.continuous.isClosedMap _ hV.isClosed_compl).isOpen_compl.preimage
    continuous_subtype_val
  have hUV : g ⁻¹' U ⊆ Subtype.val ⁻¹' V := fun x hx => by_contra fun h => hx ⟨x, h, rfl⟩
  have hUO : U ∪ Subtype.val ⁻¹' O = univ := eq_univ_of_forall fun q => or_iff_not_imp_right.2 <| by
    rintro hq ⟨x, hx, hxq⟩
    exact hx (hOV (show f x ∉ O from hxq ▸ hq))
  have he : IsHomeomorph ((Subtype.val ⁻¹' O : Set W).restrictPreimage g) := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨g.continuous.restrictPreimage,
      (f.continuous.isClosedMap.restrictPreimage W).restrictPreimage _, fun x y hxy => ?_,
      fun q => ?_⟩
    · have h1 : ∃! z, f z = f x.1 := (show f x.1 ∈ O from x.2).self_of_nhds
      exact Subtype.ext (Subtype.ext (h1.unique rfl
        (congrArg (fun z => (z.1 : N)) hxy.symm)))
    · obtain ⟨x, hx, -⟩ := (show (q.1 : N) ∈ O from q.2).self_of_nhds
      have hxW : f x ∈ W := hx.symm ▸ q.1.2
      exact ⟨⟨⟨x, hxW⟩, show f x ∈ O from hx.symm ▸ q.2⟩, Subtype.ext (Subtype.ext hx)⟩
  have hb := pushPair_univ_bijective θ g hU (hO.preimage continuous_subtype_val) hUO he
  refine Module.Finite.iff_fg.2 (fg_of_isFiniteImage hfin fun a ha => ?_)
  obtain ⟨b, rfl, -⟩ := exists_relInclusion_eq (fun _ => EdgeTwist.boundary_boundary _)
    (fun _ => EdgeTwist.boundary_boundary _) (T := twistedWithin S univ)
    (T' := twistedWithin S univ) (U := twistedWithin S (g ⁻¹' U))
    (U' := twistedWithin S U) (S' := fun _ => ⊥) (fun _ => bot_le)
    (fun _ => twistedWithin_mono (subset_univ _)) (fun _ => bot_le)
    (fun _ => twistedWithin_mono (subset_univ _)) (pushTwisted S g)
    (fun _ _ hc => pushTwisted_mem_within g (mapsTo_univ _ _) hc)
    (fun _ _ hc => pushTwisted_mem_within g (mapsTo_preimage g U) hc)
    (fun _ c hc => by rw [(Submodule.mem_bot S).1 hc, map_zero]; exact zero_mem _)
    (fun _ => θ.boundary_pushTwisted g) (hb (k + 1)).2 (hb k).1 ha
  obtain ⟨z, rfl⟩ := relClass_surjective b
  exact ⟨_, η.cyclesIn_mono hUV z.2, rfl⟩

/-- **The kernel over the complement of sheets** is finitely generated. -/
theorem finite_ker_pushHomology_of_isHandleSheet {M : ClosedFour} {N ι : Type} [TopologicalSpace N]
    [T2Space N] {f : C(M.carrier, N)} {W : Set N} (hW : IsOpen W) {g : ι → ℕ}
    {φ : ι → CellModel 2 2 → N} {e : ∀ s, Fin (g s) → HandleModel → M.carrier}
    (h : ∀ s, IsHandleSheet f W (φ s) (e s))
    (hf : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! x, f x = q')
    {S : Type} [CommRing S] [IsNoetherianRing S] (θ : EdgeTwist W S) (k : ℕ) :
    Module.Finite S (LinearMap.ker (θ.pushHomology (f.restrictPreimage W) k)) := by
  refine finite_ker_pushHomology hW (fun y hy => (hf _ hy).symm.imp_right ?_) θ k
  rintro ⟨s, p, hp⟩
  obtain ⟨t, ht, ht0, htf⟩ := (h s).exists_tube
  have hp0 : p.2 = 0 := not_not.1 fun h0 => hy (hp ▸ ((h s).mem_iff p).2 h0)
  refine ⟨_, _, t, ht, ⟨(⟨y, p, hp0, hp⟩, 0), ht0 _⟩, fun q => ?_⟩
  obtain ⟨x, r, hr, hx⟩ := htf q.1 q.2
  rw [hx, (h s).mem_iff]
  exact smul_ne_zero_iff_right hr.ne'

end HandleCalculus.Gompf
