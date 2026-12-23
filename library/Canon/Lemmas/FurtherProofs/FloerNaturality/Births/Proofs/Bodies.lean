/-
Handlebodies with one more handle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedGroupoid
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ClassLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiffeoLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts

/-!
# Handlebodies with one more handle

For a circle `c` of a surface with a dual circle `e`, a handlebody of the capped surface gives two
of the old surface: one in which `c` bounds and one in which `e` bounds. The circle that bounds is
the rim of the handle. Loops off the handle die before surgery if and only if they do afterwards,
diffeomorphisms carry handles to handles, and disjoint handles may be added in any order.

Route: the handlebody with one more handle dies under a homomorphism of the fundamental group if and
only if the rim does and the homomorphism agrees off the handle with one of the capped surface under
which the old handlebody dies. Every class of loops comes from loops off the handles.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.rim`, `Cut.add`: handles of both kinds.

## Main results

* `FurtherProofs.FloerNaturality.Cut.adds_addCut`, `Cut.adds_addDual`: loops off a handle;
* `FurtherProofs.FloerNaturality.Cut.map_addCut`, `Cut.map_addDual`: images;
* `FurtherProofs.FloerNaturality.Cut.addCut_addCut`, `Cut.addDual_addCut`,
  `Cut.addDual_addDual`: two handles.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology unitInterval

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

variable {F F' : BasedSurface} {K : Cut F} {K' : Cut F'} {G : Type*} [Group G]

/-- The circle over which a handle is closed: that of the cut, or a dual one. -/
def rim (K : Cut F) (b : Option K.Dual) : SimpleClosedCurve (𝓡 2) F := b.elim K.curve Dual.curve

/-- The handlebody with one more handle, over which the given circle bounds. -/
def add (b : Option K.Dual) (V : Body K.base) : Body F :=
  Subgroup.normalClosure ({l | ∃ (p : Path F.point F.point) (q : Path K.base.point K.base.point),
    (∀ t, p t ∉ K.curve.range ∪ (K.rim b).range) ∧ (∀ t, q t = K.cap.toFun (p t)) ∧
      FundamentalGroup.fromPath (.mk q) ∈ V ∧ FundamentalGroup.fromPath (.mk p) = l} ∪
    {l | ∃ (u : Path F.point (K.rim b 0)) (p : Path (K.rim b 0) (K.rim b 0)),
      (∀ t, p t = K.rim b t) ∧ FundamentalGroup.fromPath (.mk ((u.trans p).trans u.symm)) = l})

instance normal_add (b : Option K.Dual) (V : Body K.base) : (add b V).Normal :=
  Subgroup.normalClosure_normal

/-- The circle bounds over the new handle. -/
theorem bounds_add (b : Option K.Dual) (V : Body K.base) : (add b V).Bounds (K.rim b) := by
  obtain ⟨g, p, u, hp, rfl⟩ := Body.exists_loopRepresents (K.rim b)
  exact ⟨u, p, hp, Subgroup.subset_normalClosure (.inr ⟨u, p, hp, rfl⟩)⟩

/-- The homomorphisms under which the handlebody with one more handle dies. -/
theorem add_le_ker {b : Option K.Dual} {V : Body K.base} {ρ : FundamentalGroup F F.point →* G}
    {ρ' : FundamentalGroup K.base K.base.point →* G} (hρ : Body.Bounds ρ.ker (K.rim b))
    (h : ∀ (p : Path F.point F.point) (q : Path K.base.point K.base.point),
      (∀ t, p t ∉ K.curve.range ∪ (K.rim b).range) → (∀ t, q t = K.cap.toFun (p t)) →
        ρ (FundamentalGroup.fromPath (.mk p)) = ρ' (FundamentalGroup.fromPath (.mk q)))
    (hV : V ≤ ρ'.ker) : add b V ≤ ρ.ker := by
  refine Subgroup.normalClosure_le_normal (union_subset ?_ ?_)
  · rintro _ ⟨p, q, hp, hq, hV', rfl⟩
    exact (h p q hp hq).trans (hV hV')
  · rintro _ ⟨u, p, hp, rfl⟩
    exact hρ.mem inferInstance ⟨p, u, hp, rfl⟩

/-- **One more handle**: for loops off the circles it does not matter if they are considered before
or after surgery. -/
theorem adds_add (b : Option K.Dual) {V : Body K.base} (hV : V.Normal) :
    K.Adds V (K.rim b) (K.curve.range ∪ (K.rim b).range) (add b V) := by
  refine ⟨bounds_add b V, fun p q hp hq => ⟨fun h => ?_, fun h =>
    Subgroup.subset_normalClosure (.inl ⟨p, q, hp, hq, h, rfl⟩)⟩⟩
  obtain ⟨e, he⟩ : ∃ e : K.Dual, K.rim b = K.curve ∨ K.rim b = e.curve := by
    obtain _ | e := b
    · exact ⟨K.nonempty_dual.some, .inl rfl⟩
    · exact ⟨e, .inr rfl⟩
  obtain ⟨ρ, h1, h2⟩ := e.exists_lifts (QuotientGroup.mk' V)
  have h3 : Body.Bounds ρ.ker (K.rim b) := by
    rcases he with he | he
    · exact he ▸ h1.bounds
    · exact he ▸ h2
  have h4 := add_le_ker h3 (fun p q hp => h1.apply_eq p q fun t h => hp t (.inl h))
    (QuotientGroup.ker_mk' V).ge h
  rw [MonoidHom.mem_ker, h1.apply_eq p q (fun t h => hp t (.inl h)) hq] at h4
  exact (QuotientGroup.eq_one_iff _).1 h4

/-- A parallel copy of the circle of a cut dies after surgery. -/
theorem bounds_addCut (V : Body K.base) : (K.addCut V).Bounds K.curve := by
  have hb : ∀ t : ℝ, K.cap.band (t, 1) ∉ K.curve.range := fun t => K.band_notMem one_ne_zero
  obtain ⟨u, hu⟩ := K.exists_path K.notMem (hb 0)
  have hc : Continuous K.cap.band := K.cap.isAnnularBand_band.contMDiff.continuous
  let l : Path (K.cap.band (0, 1)) (K.cap.band (0, 1)) :=
    { toFun := fun t => K.cap.band (t, 1)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := by simpa using K.cap.isAnnularBand_band.periodic 0 1 }
  have hp : ∀ t, ((u.trans l).trans u.symm) t ∉ K.curve.range :=
    Path.trans_mem (s := K.curve.rangeᶜ) (Path.trans_mem hu fun t => hb t) (Path.symm_mem hu)
  let H : C(ℝ × ℝ, F) := ⟨fun x => K.cap.band (x.2, 1 - x.1), by fun_prop⟩
  have h0 : LoopRepresents (fun t => K.cap.band (t, 1))
      (FundamentalGroup.fromPath (.mk ((u.trans l).trans u.symm))) := ⟨l, u, fun t => rfl, rfl⟩
  have h1 := LoopRepresents.of_homotopy (H := H) (fun s t => K.cap.isAnnularBand_band.periodic _ _)
    (by simpa [H] using h0)
  have hH : LoopRepresents K.curve.toFun
      (FundamentalGroup.fromPath (.mk ((u.trans l).trans u.symm))) := by
    simpa [H, K.cap.band_core] using h1
  have hd : IsSimplyConnected (range K.cap.disc₁) := by
    have h2 := (K.cap.isLocalDiffeomorph_disc₁.isLocalHomeomorph.isOpenEmbedding_of_injective
      K.cap.injective_disc₁).isEmbedding
    rw [← image_univ, h2.isSimplyConnected_image]
    have := (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).contractibleSpace ⟨0, trivial⟩
    exact inferInstanceAs (SimplyConnectedSpace (univ : Set (EuclideanSpace ℝ (Fin 2))))
  obtain ⟨u', hu'⟩ := K.exists_image u hu
  obtain ⟨l', hl'⟩ := K.exists_image l fun t => hb t
  have hl : l'.Homotopic (.refl _) :=
    .of_forall_mem_of_isSimplyConnected hd _ _
      (fun t => ⟨_, ((hl' t).trans (K.cap.toFun_band_pos (_, 1) one_pos)).symm⟩)
      fun t => ⟨_, (K.cap.toFun_band_pos (_, 1) one_pos).symm⟩
  let q : Path (K.cap.toFun F.point : K.base) (K.cap.toFun F.point) := (u'.trans l').trans u'.symm
  have hq : ∀ t, q t = K.cap.toFun (((u.trans l).trans u.symm) t) := fun t => by
    simp only [q, Path.trans_apply, Path.symm_apply, comp_apply, hu', hl']
    split_ifs <;> rfl
  have hq1 : Path.Homotopic.Quotient.mk q = .refl _ := by
    simp only [q, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hl,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  have hqV : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∈ V := hq1 ▸ V.one_mem
  exact Body.bounds_iff.2 ⟨_, Subgroup.subset_normalClosure ⟨_, q, hp, hq, hqV, rfl⟩, hH⟩

instance normal_addCut (V : Body K.base) : (K.addCut V).Normal :=
  Subgroup.normalClosure_normal

/-- The circle of the cut in its role of the rim. -/
theorem addCut_eq_add (V : Body K.base) : K.addCut V = add none V := by
  refine le_antisymm (Subgroup.normalClosure_mono ?_) (Subgroup.normalClosure_le_normal
    (union_subset (fun l ⟨p, q, hp, h⟩ => Subgroup.subset_normalClosure ⟨p, q, fun t ht =>
      hp t (.inl ht), h⟩) ?_))
  · rintro l ⟨p, q, hp, h⟩
    exact .inl ⟨p, q, fun t ht => hp t (ht.elim id id), h⟩
  · rintro _ ⟨u, p, hp, rfl⟩
    exact (K.bounds_addCut V).mem inferInstance ⟨p, u, hp, rfl⟩

/-- **One more handle, over which the circle of the cut bounds.** -/
theorem adds_addCut {V : Body K.base} (hV : V.Normal) :
    K.Adds V K.curve K.curve.range (K.addCut V) := by
  have h := adds_add (K := K) none hV
  rwa [← addCut_eq_add, show K.curve.range ∪ (K.rim none).range = K.curve.range from
    union_self _] at h

/-- **One more handle, over which a dual circle bounds.** -/
theorem adds_addDual (e : K.Dual) {V : Body K.base} (hV : V.Normal) :
    K.Adds V e.curve (K.curve.range ∪ e.curve.range) (K.addDual e V) :=
  adds_add (some e) hV

section Map

variable {g : Diffeo F F'} {h : Diffeo K.base K'.base} {b : Option K.Dual} {b' : Option K'.Dual}

private theorem map_add_le (hK : K.Induces K' g h)
    (hb : g '' (K.rim b).range = (K'.rim b').range) (V : Body K.base) :
    (add b V).map g.loops ≤ add b' (V.map h.loops) := by
  refine Subgroup.map_le_iff_le_comap.2 ?_
  have hn : ((add b' (V.map h.loops)).comap g.loops).Normal := inferInstance
  refine Subgroup.normalClosure_le_normal (union_subset ?_ ?_)
  · rintro _ ⟨p, q, hp, hq, hV, rfl⟩
    refine Subgroup.mem_comap.2 ?_
    rw [g.loops_mk]
    refine Subgroup.subset_normalClosure (.inl ⟨_, (q.map h.toDiffeomorph.continuous).cast
      h.map_point.symm h.map_point.symm, fun t ht => hp t ?_, fun t => ?_, ?_, rfl⟩)
    · rw [← hK.image_curve, ← hb, ← image_union] at ht
      obtain ⟨x, hx, hxt⟩ := ht
      exact g.toDiffeomorph.injective hxt ▸ hx
    · exact (congrArg h (hq t)).trans (hK.apply_toFun _ fun ht => hp t (.inl ht))
    · rw [← h.loops_mk]
      exact Subgroup.mem_map_of_mem _ hV
  · rintro _ ⟨u, p, hp, rfl⟩
    exact ((Body.bounds_comap_iff inferInstance g hb).2 (bounds_add b' _)).mem hn ⟨p, u, hp, rfl⟩

/-- **Images of handles.** -/
theorem map_add (hK : K.Induces K' g h) (hb : g '' (K.rim b).range = (K'.rim b').range)
    (V : Body K.base) : (add b V).map g.loops = add b' (V.map h.loops) := by
  refine le_antisymm (map_add_le hK hb V) ?_
  have hb' : g.symm '' (K'.rim b').range = (K.rim b).range := by
    rw [← hb, image_image]
    exact (image_congr fun x _ => g.toDiffeomorph.symm_apply_apply x).trans (image_id' _)
  have h1 := Subgroup.map_mono (f := g.loops) (map_add_le hK.symm hb' (V.map h.loops))
  rwa [Subgroup.map_map, Subgroup.map_map, g.loops_comp_symm, h.loops_symm_comp, Subgroup.map_id,
    Subgroup.map_id] at h1

/-- Images of handles over which the circle of a cut bounds. -/
theorem map_addCut (hK : K.Induces K' g h) (V : Body K.base) :
    (K.addCut V).map g.loops = K'.addCut (V.map h.loops) := by
  simp only [addCut_eq_add]
  exact map_add (b := none) (b' := none) hK hK.image_curve V

/-- Images of handles over which a dual circle bounds. -/
theorem map_addDual (hK : K.Induces K' g h) {e : K.Dual} {e' : K'.Dual}
    (he : g '' e.curve.range = e'.curve.range) (V : Body K.base) :
    (K.addDual e V).map g.loops = K'.addDual e' (V.map h.loops) :=
  map_add (b := some e) (b' := some e') hK he V

end Map

/-- **Descent.** A homomorphism under which the rim of a handle dies agrees on loops off the handle
with one of the capped surface, and the same circles off the handle die. -/
theorem exists_read {b : Option K.Dual} {ρ : FundamentalGroup F F.point →* G}
    (hρ : Body.Bounds ρ.ker (K.rim b)) :
    ∃ ρ' : FundamentalGroup K.base K.base.point →* G,
      (∀ (p : Path F.point F.point) (q : Path K.base.point K.base.point),
        (∀ t, p t ∉ K.curve.range ∪ (K.rim b).range) → (∀ t, q t = K.cap.toFun (p t)) →
          ρ (FundamentalGroup.fromPath (.mk p)) = ρ' (FundamentalGroup.fromPath (.mk q))) ∧
      ∀ {γ : SimpleClosedCurve (𝓡 2) F} {γ' : SimpleClosedCurve (𝓡 2) K.base},
        Disjoint γ.range (K.curve.range ∪ (K.rim b).range) → K.cap.toFun '' γ.range = γ'.range →
          (Body.Bounds ρ'.ker γ' ↔ Body.Bounds ρ.ker γ) := by
  obtain _ | e := b
  · obtain ⟨ρ', h⟩ := K.exists_lifts hρ
    exact ⟨ρ', fun p q hp => h.apply_eq p q fun t ht => hp t (.inl ht),
      fun hd => h.bounds_iff (disjoint_union_right.1 hd).1⟩
  obtain ⟨K₁, c, hK₁, hc⟩ := e.exists_cut
  obtain ⟨ρ₁, h1⟩ := K₁.exists_lifts (ρ := ρ) (hK₁ ▸ hρ)
  obtain ⟨ρ₂, h2, h2'⟩ := c.exists_lifts ρ₁
  obtain ⟨ρ', h3⟩ := K.exists_lifts (ρ := ρ₂) (hc ▸ h2')
  refine ⟨ρ', fun p q hp hq => ?_, fun {γ γ'} hd hγ => ?_⟩
  · have hpe : ∀ t, p t ∉ K₁.curve.range := fun t h =>
      hp t (.inr (show p t ∈ e.curve.range from hK₁ ▸ h))
    obtain ⟨r, hr⟩ := K₁.exists_image p hpe
    exact (h1.apply_eq p r hpe hr).trans ((h2.apply_eq p r hpe hr).symm.trans
      (h3.apply_eq p q (fun t h => hp t (.inl h)) hq))
  · have hd' : Disjoint γ.range K₁.curve.range := hK₁ ▸ (disjoint_union_right.1 hd).2
    obtain ⟨δ, -, hδ⟩ := K₁.cap.exists_curve_toFun γ fun x hx hx' => Set.disjoint_left.1 hd' hx hx'
    exact (h3.bounds_iff (disjoint_union_right.1 hd).1 hγ).trans
      ((h2.bounds_iff hd' hδ.symm).symm.trans (h1.bounds_iff hd' hδ.symm))

/-- A path with ends off a segment of an embedded plane moves off it. -/
private theorem exists_homotopic_off_segment {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℂ → X} (hf : Topology.IsOpenEmbedding f) {x y : X}
    (hx : x ∉ f '' (Complex.ofReal '' Icc 0 1)) (hy : y ∉ f '' (Complex.ofReal '' Icc 0 1))
    (p : Path x y) :
    ∃ q : Path x y, (∀ t, q t ∉ f '' (Complex.ofReal '' Icc 0 1)) ∧ p.Homotopic q := by
  set A : Set ℂ := Complex.ofReal '' Icc 0 1
  have hA : IsCompact A := isCompact_Icc.image Complex.continuous_ofReal
  have hAc : IsPathConnected Aᶜ := hA.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1
    ⟨⟨Complex.I, fun ⟨r, _, hr⟩ => by simpa using congrArg Complex.im hr⟩,
      Jordan.IsArc.isPreconnected_compl (p := 0) (q := 1) ⟨Complex.ofReal,
        Complex.continuous_ofReal.continuousOn, Complex.ofReal_injective.injOn, rfl, by simp,
        by simp⟩⟩
  refine FundamentalGroup.exists_homotopic_forall_mem (J := Unit) (A := (f '' A)ᶜ)
    (B := fun _ => range f) (hA.image hf.continuous).isClosed.isOpen_compl
    (fun _ => hf.isOpen_range) (fun i j h => absurd rfl h) (fun z => ?_) (fun _ => ?_) (fun _ => ?_)
    hx hy p
  · exact (em (z ∈ f '' A)).symm.imp_right fun h => ⟨(), image_subset_range f A h⟩
  · rw [← image_univ, hf.isEmbedding.isSimplyConnected_image]
    have := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace ⟨0, trivial⟩
    exact inferInstanceAs (SimplyConnectedSpace (univ : Set ℂ))
  · rw [inter_comm, ← Set.sdiff_eq, ← image_compl_eq_range_sdiff_image hf.injective]
    exact hAc.image hf.continuous

/-- The trace of a handle on the capped surface: the two new points, joined by an arc when the rim
is a dual circle. -/
def handleTrace (K : Cut F) (b : Option K.Dual) : Set K.base :=
  K.cap.centres ∪ K.cap.toFun '' ((K.rim b).range \ K.curve.range)

/-- The basepoint is off the trace of a handle. -/
theorem point_notMem_handleTrace (b : Option K.Dual) : K.base.point ∉ K.handleTrace b := by
  have hb : F.point ∉ (K.rim b).range := by
    obtain _ | e := b
    exacts [K.notMem, e.notMem]
  rintro (h | ⟨x, hx, h⟩)
  · exact K.cap.mapsTo_toFun K.notMem h
  · exact hb (K.cap.leftInvOn.injOn hx.2 K.notMem h ▸ hx.1)

/-- Loops off the trace of a handle come from loops off the handle. -/
theorem exists_lift_of_forall_notMem (b : Option K.Dual) {q : Path K.base.point K.base.point}
    (hq : ∀ t, q t ∉ K.handleTrace b) : ∃ p : Path F.point F.point,
      (∀ t, p t ∉ K.curve.range ∪ (K.rim b).range) ∧ ∀ t, q t = K.cap.toFun (p t) := by
  have hc : ∀ t, q t ∉ K.cap.centres := fun t h => hq t (.inl h)
  obtain ⟨p, hp⟩ := K.exists_preimage q hc
  have hw : F.point = K.cap.invFun K.base.point := (K.cap.leftInvOn K.notMem).symm
  have hpc : ∀ t, K.cap.invFun (q t) ∉ K.curve.range := fun t => K.cap.mapsTo_invFun (hc t)
  refine ⟨p.cast hw hw, fun t h => ?_, fun t => ?_⟩
  · rw [Path.cast_coe, hp] at h
    exact h.elim (hpc t) fun h => hq t (.inr ⟨_, ⟨h, hpc t⟩, K.cap.rightInvOn (hc t)⟩)
  · rw [Path.cast_coe, hp]
    exact (K.cap.rightInvOn (hc t)).symm

/-- **Loops off two handles** give every class of loops after both surgeries. -/
theorem exists_loop_twice {L : Cut K.base} (b : Option K.Dual) (d : Option L.Dual)
    (hd : Disjoint (K.handleTrace b) (L.curve.range ∪ (L.rim d).range))
    (x : FundamentalGroup L.base L.base.point) :
    ∃ (p : Path F.point F.point) (q : Path K.base.point K.base.point)
      (r : Path L.base.point L.base.point), (∀ t, p t ∉ K.curve.range ∪ (K.rim b).range) ∧
        (∀ t, q t = K.cap.toFun (p t)) ∧ (∀ t, q t ∉ L.curve.range ∪ (L.rim d).range) ∧
          (∀ t, r t = L.cap.toFun (q t)) ∧ FundamentalGroup.fromPath (.mk r) = x := by
  suffices h : ∃ (q : Path K.base.point K.base.point) (r : Path L.base.point L.base.point),
      (∀ t, q t ∉ K.handleTrace b) ∧ (∀ t, q t ∉ L.curve.range ∪ (L.rim d).range) ∧
        (∀ t, r t = L.cap.toFun (q t)) ∧ FundamentalGroup.fromPath (.mk r) = x by
    obtain ⟨q, r, hq, h⟩ := h
    obtain ⟨p, hp, hpq⟩ := exists_lift_of_forall_notMem b hq
    exact ⟨p, q, r, hp, hpq, h⟩
  have hcL : ∀ z ∈ K.cap.centres, z ∉ L.curve.range := fun z hz h =>
    Set.disjoint_left.1 hd (.inl hz) (.inl h)
  have hw : L.base.point ∉ L.cap.toFun '' K.cap.centres := by
    rintro ⟨z, hz, hzw⟩
    obtain rfl : z = K.base.point := L.cap.leftInvOn.injOn (hcL z hz) L.notMem hzw
    exact K.cap.mapsTo_toFun K.notMem hz
  obtain ⟨e, he⟩ : ∃ e : L.Dual,
      L.curve.range ∪ (L.rim d).range ⊆ L.curve.range ∪ e.curve.range := by
    obtain _ | e := d
    · exact ⟨L.nonempty_dual.some, union_subset subset_union_left subset_union_left⟩
    · exact ⟨e, subset_rfl⟩
  obtain ⟨q, r, hq, hr, hrS, hx⟩ := L.exists_loop_off e
    (S := L.cap.toFun '' K.cap.centres) (K.cap.finite_centres.image _) hw x
  have hqc : ∀ t, q t ∉ K.cap.centres := fun t h => hrS t (hr t ▸ mem_image_of_mem _ h)
  obtain _ | e' := b
  · refine ⟨q, r, fun t h => h.elim (hqc t) ?_, fun t h => hq t (he h), hr, hx⟩
    rintro ⟨y, ⟨hy, hy'⟩, -⟩
    exact hy' hy
  -- the arc of the dual circle
  set U : Set K.base := (L.curve.range ∪ (L.rim d).range)ᶜ
  have hU : IsOpen U :=
    (L.curve.isCompact_range.union (L.rim d).isCompact_range).isClosed.isOpen_compl
  have hqU : ∀ t, q t ∈ U := fun t h => hq t (he h)
  obtain ⟨s, γ, -, -, hc, hi, -, hγ⟩ := e'.exists_param
  have hX : ∀ x : K.base, ∃ φ : OpenPartialHomeomorph K.base ℂ, x ∈ φ.source := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  obtain ⟨f, hf, hfU, -, -, hfγ⟩ := Surface.exists_segmentChart hX hc hi hU fun t ht h =>
    Set.disjoint_left.1 hd (hγ.subset (mem_image_of_mem γ ht) : _ ∈ K.handleTrace (some e')) h
  have hftrace : f '' (Complex.ofReal '' Icc 0 1) = K.handleTrace (some e') := hfγ.trans hγ
  let f' : ℂ → U := fun z => ⟨f z, hfU ⟨z, rfl⟩⟩
  have hf' : Topology.IsOpenEmbedding f' := .of_comp _ hU.isOpenEmbedding_subtypeVal hf
  have hmem (y : U) :
      y ∈ f' '' (Complex.ofReal '' Icc 0 1) ↔ (y : K.base) ∈ K.handleTrace (some e') := by
    rw [← hftrace]
    exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, congrArg Subtype.val h⟩, fun ⟨z, hz, h⟩ =>
      ⟨z, hz, Subtype.ext h⟩⟩
  have hw' : ∀ h, (⟨K.base.point, h⟩ : U) ∉ f' '' (Complex.ofReal '' Icc 0 1) := fun h h' =>
    point_notMem_handleTrace _ ((hmem _).1 h')
  obtain ⟨q', hq', hqq⟩ := exists_homotopic_off_segment hf' (hw' _) (hw' _) (q.subtypeMk hqU)
  let g : C(U, L.base) := ⟨fun y => L.cap.toFun y,
    L.cap.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val fun y h =>
      y.2 (.inl h)⟩
  have hr' : r = (q.subtypeMk hqU).map g.continuous := Path.ext (funext hr)
  refine ⟨q'.map continuous_subtype_val, q'.map g.continuous, fun t ht => hq' t ((hmem _).2 ht),
    fun t => (q' t).2, fun t => rfl, ?_⟩
  rw [← hx, hr']
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 (hqq.map g).symm)

/-- The converse of `add_le_ker`. -/
theorem le_ker_of_add_le {b : Option K.Dual} {V : Body K.base} {ρ : FundamentalGroup F F.point →* G}
    {ρ' : FundamentalGroup K.base K.base.point →* G}
    (h : ∀ (p : Path F.point F.point) (q : Path K.base.point K.base.point),
      (∀ t, p t ∉ K.curve.range ∪ (K.rim b).range) → (∀ t, q t = K.cap.toFun (p t)) →
        ρ (FundamentalGroup.fromPath (.mk p)) = ρ' (FundamentalGroup.fromPath (.mk q)))
    (hV : add b V ≤ ρ.ker) : V ≤ ρ'.ker := fun x hx => by
  obtain ⟨e, he⟩ : ∃ e : K.Dual,
      K.curve.range ∪ (K.rim b).range ⊆ K.curve.range ∪ e.curve.range := by
    obtain _ | e := b
    · exact ⟨K.nonempty_dual.some, union_subset subset_union_left subset_union_left⟩
    · exact ⟨e, subset_rfl⟩
  obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off e finite_empty (notMem_empty _) x
  exact (h p q (fun t ht => hp t (he ht)) hq).symm.trans (hV (Subgroup.subset_normalClosure
    (.inl ⟨p, q, fun t ht => hp t (he ht), hq, hx, rfl⟩)))

section Square

variable {K' : Cut F} {L' : Cut K.base} {L : Cut K'.base} {h : Diffeo L'.base L.base}
  {b : Option K.Dual} {b' : Option K'.Dual} {d : Option L.Dual} {d' : Option L'.Dual}

/-- A square seen from the other side. -/
theorem IsSquare.symm (hK : K.IsSquare K' L' L h) : K'.IsSquare K L L' h.symm := by
  refine ⟨hK.disjoint.symm, hK.image_curve', hK.image_curve, fun x hx => ?_⟩
  rw [← hK.apply_toFun x (by rwa [union_comm])]
  exact h.toDiffeomorph.symm_apply_apply _

private theorem add_add_le (hK : K.IsSquare K' L' L h)
    (hA : Disjoint (K.curve.range ∪ (K.rim b).range) (K'.curve.range ∪ (K'.rim b').range))
    (hd : K'.cap.toFun '' (K.rim b).range = (L.rim d).range)
    (hd' : K.cap.toFun '' (K'.rim b').range = (L'.rim d').range) (V : Body L'.base) :
    add b (add d' V) ≤ add b' (add d (V.map h.loops)) := by
  set M := add b' (add d (V.map h.loops))
  let ρ := QuotientGroup.mk' M
  have hker : ρ.ker = M := QuotientGroup.ker_mk' M
  have hb' : Body.Bounds ρ.ker (K'.rim b') := by
    rw [hker]
    exact bounds_add b' _
  obtain ⟨ρ₁, h1, h1b⟩ := exists_read hb'
  have hW : add d (V.map h.loops) ≤ ρ₁.ker := le_ker_of_add_le h1 hker.ge
  have hd1 : Body.Bounds ρ₁.ker (L.rim d) := (bounds_add d _).mono hW
  have hb : Body.Bounds ρ.ker (K.rim b) :=
    (h1b (hA.mono_left subset_union_right) hd).1 hd1
  obtain ⟨ρ₂, h2, -⟩ := exists_read hd1
  obtain ⟨ρ₃, h3, h3b⟩ := exists_read hb
  have hd3 : Body.Bounds ρ₃.ker (L'.rim d') :=
    (h3b (hA.symm.mono_left subset_union_right) hd').2 hb'
  obtain ⟨ρ₄, h4, -⟩ := exists_read hd3
  refine (add_le_ker hb h3 (add_le_ker hd3 h4 fun x hx => ?_)).trans hker.le
  have hcd : L'.curve.range ∪ (L'.rim d').range =
      K.cap.toFun '' (K'.curve.range ∪ (K'.rim b').range) :=
    (congrArg₂ (· ∪ ·) hK.image_curve'.symm hd'.symm).trans (image_union _ _ _).symm
  have hcd' : L.curve.range ∪ (L.rim d).range =
      K'.cap.toFun '' (K.curve.range ∪ (K.rim b).range) :=
    (congrArg₂ (· ∪ ·) hK.image_curve.symm hd.symm).trans (image_union _ _ _).symm
  have hoff : ∀ y ∈ K'.curve.range ∪ (K'.rim b').range, y ∉ K.curve.range := fun y hy hy' =>
    Set.disjoint_left.1 hA (.inl hy') hy
  have hoff' : ∀ y ∈ K.curve.range ∪ (K.rim b).range, y ∉ K'.curve.range := fun y hy hy' =>
    Set.disjoint_left.1 hA hy (.inl hy')
  obtain ⟨p, q, r, hp, hpq, hq, hqr, rfl⟩ := exists_loop_twice b d' (by
    rw [hcd]
    refine Set.disjoint_left.2 ?_
    rintro _ (hy | ⟨y, ⟨hy, hyc⟩, rfl⟩) ⟨z, hz, hzy⟩
    · rw [← hzy] at hy
      exact K.cap.mapsTo_toFun (hoff z hz) hy
    · exact Set.disjoint_left.1 hA (.inr hy) (K.cap.leftInvOn.injOn (hoff z hz) hyc hzy ▸ hz)) x
  have hp' : ∀ t, p t ∉ K'.curve.range ∪ (K'.rim b').range := fun t ht => hq t (by
    rw [hcd, hpq]
    exact mem_image_of_mem _ ht)
  obtain ⟨q', hq'⟩ := K'.exists_image p fun t ht => hp' t (.inl ht)
  have hq'' : ∀ t, q' t ∉ L.curve.range ∪ (L.rim d).range := fun t ht => by
    rw [hcd', hq'] at ht
    obtain ⟨z, hz, hzp⟩ := ht
    exact hp t (K'.cap.leftInvOn.injOn (hoff' z hz) (fun ht => hp' t (.inl ht)) hzp ▸ hz)
  obtain ⟨r', hr'⟩ := L.exists_image (x := K'.base.point) (y := K'.base.point) q' fun t ht =>
    hq'' t (.inl ht)
  have hrr : h.loops (FundamentalGroup.fromPath (.mk r)) = FundamentalGroup.fromPath (.mk r') :=
    h.loops_eq fun t => (hr' t).trans ((congrArg L.cap.toFun (hq' t)).trans
      ((hK.apply_toFun _ fun ht => ht.elim (fun ht => hp t (.inl ht)) fun ht =>
        hp' t (.inl ht)).symm.trans (congrArg h
          ((congrArg L'.cap.toFun (hpq t)).symm.trans (hqr t).symm))))
  have hV : FundamentalGroup.fromPath (.mk r') ∈ V.map h.loops :=
    hrr ▸ Subgroup.mem_map_of_mem _ hx
  exact (h4 q r hq hqr).symm.trans ((h3 p q hp hpq).symm.trans ((h1 p q' hp' hq').trans
    ((h2 q' r' hq'' hr').trans (le_ker_of_add_le h2 hW hV))))

/-- **Two handles may be added in any order.** -/
theorem add_add (hK : K.IsSquare K' L' L h)
    (hA : Disjoint (K.curve.range ∪ (K.rim b).range) (K'.curve.range ∪ (K'.rim b').range))
    (hd : K'.cap.toFun '' (K.rim b).range = (L.rim d).range)
    (hd' : K.cap.toFun '' (K'.rim b').range = (L'.rim d').range) (V : Body L'.base) :
    add b (add d' V) = add b' (add d (V.map h.loops)) := by
  refine le_antisymm (add_add_le hK hA hd hd' V) ?_
  have h1 := add_add_le hK.symm hA.symm hd' hd (V.map h.loops)
  rwa [Subgroup.map_map, h.loops_symm_comp, Subgroup.map_id] at h1

/-- Two handles over which the circles of the cuts bound. -/
theorem addCut_addCut (hK : K.IsSquare K' L' L h) (V : Body L'.base) :
    K.addCut (L'.addCut V) = K'.addCut (L.addCut (V.map h.loops)) := by
  simp only [addCut_eq_add]
  exact add_add (b := none) (b' := none) (d := none) (d' := none) hK
    (by simpa [rim] using hK.disjoint) hK.image_curve hK.image_curve' V

/-- A handle over which the circle of a cut bounds and one over which a dual circle bounds. -/
theorem addDual_addCut (hK : K.IsSquare K' L' L h) {e : K.Dual} {d : L.Dual} (he : e.IsCarried d)
    (V : Body L'.base) : K.addDual e (L'.addCut V) = K'.addCut (L.addDual d (V.map h.loops)) := by
  simp only [addCut_eq_add]
  exact add_add (b := some e) (b' := none) (d := some d) (d' := none) hK
    (by simpa [rim] using ⟨hK.disjoint, he.disjoint⟩) he.image_curve hK.image_curve' V

/-- Two handles over which dual circles bound. -/
theorem addDual_addDual (hK : K.IsSquare K' L' L h) {e : K.Dual} {e' : K'.Dual} {d : L.Dual}
    {d' : L'.Dual} (he : e.IsCarried d) (he' : e'.IsCarried d')
    (hd : Disjoint e.curve.range e'.curve.range) (V : Body L'.base) :
    K.addDual e (L'.addDual d' V) = K'.addDual e' (L.addDual d (V.map h.loops)) :=
  add_add (b := some e) (b' := some e') (d := some d) (d' := some d') hK
    (by simpa [rim] using ⟨⟨hK.disjoint, he.disjoint⟩, he'.disjoint.symm, hd⟩) he.image_curve
    he'.image_curve V

end Square

end FurtherProofs.FloerNaturality.Cut

end
