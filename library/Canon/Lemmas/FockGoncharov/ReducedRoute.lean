/-
Every path between midpoints of edges is a route through the faces without turning steps.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.LiftedLoop
import Canon.Lemmas.Surface.IdealRealization.Atlas
import Mathlib.Topology.UnitInterval

/-!
# Paths as reduced routes

In a surface with an ideal triangulation a path that ends at the midpoint of an edge is cut into
pieces, each in the interior of a face or near one edge.  These sets are homeomorphic to convex
sets, so the path has the class of a product of segments inside faces, and a product of segments
between midpoints of sides can be shortened until no step returns to the side where it started.

## Main statement

* `Surface.IdealTriangulation.exists_reducedRoute`: a path between midpoints of edges has the
  class of a route without turning steps.
-/

open Set Topology unitInterval
open scoped Manifold

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- A class of paths is that of a route without turning steps. -/
def HasReducedRoute {x y : S} (φ : Path.Homotopic.Quotient x y) : Prop :=
  ∃ l, T.IsRoute x y l φ ∧ ∀ s ∈ l, s.2.1 ≠ s.2.2

variable {T}

/-- Two sides with one midpoint are equal or glued. -/
theorem eq_or_isMate_of_sideMid_eq {q q' : F × Fin 3} (h : T.sideMid q = T.sideMid q') :
    q = q' ∨ T.IsMate q q' := by
  rcases T.faceMap_eq_faceMap_iff.1 h with ⟨h1, h2⟩ | ⟨k, l, hne, hs, hk, hl, -, -⟩
  · left
    refine Prod.ext h1 (side_unique (triangleMid q.2).2 (sideAt_add_two _ _) ?_)
    rw [h2]
    exact sideAt_add_two _ _
  · right
    obtain rfl := side_unique (triangleMid q.2).2 hk (sideAt_add_two _ _)
    obtain rfl := side_unique (triangleMid q'.2).2 hl (sideAt_add_two _ _)
    exact ⟨hne, hs⟩

/-- A step put before a reduced route gives the class of a reduced route. -/
theorem HasReducedRoute.cons {f : F} {a b : Fin 3} {x y : S} {φ : Path.Homotopic.Quotient x y}
    (h : T.HasReducedRoute φ) (hx : T.sideMid (f, b) = x) :
    T.HasReducedRoute ((T.segClass f a b).trans (φ.cast hx rfl)) := by
  by_cases hab : a = b
  · subst hab hx
    rw [show T.segClass f a a = .refl _ from T.faceClass_self f _]
    simpa using h
  obtain ⟨l, hl, hr⟩ := h
  cases hl with
  | nil =>
    subst hx
    exact ⟨[(f, a, b)], .cons f a b (by simp) (by simpa using IsRoute.nil (lam := T) _),
      by simpa using hab⟩
  | cons g a' c hl' hφ =>
    rename_i l φ
    rcases eq_or_isMate_of_sideMid_eq hx with hq | hq
    · simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
      rw [← Path.Homotopic.Quotient.trans_assoc,
        show (T.segClass f a b).trans (T.segClass f b c) = T.segClass f a c from
          T.faceClass_trans f _ _ _]
      by_cases hac : a = c
      · subst hac
        rw [show T.segClass f a a = .refl _ from T.faceClass_self f _,
          Path.Homotopic.Quotient.refl_trans]
        exact ⟨l, hφ, fun s hs => hr s (List.mem_cons_of_mem _ hs)⟩
      · refine ⟨(f, a, c) :: l, .cons f a c hl' hφ, fun s hs => ?_⟩
        rcases List.mem_cons.1 hs with rfl | hs
        · exact hac
        · exact hr s (List.mem_cons_of_mem _ hs)
    · have key : ∀ w (hw : w = T.sideMid (g, a')),
          T.IsRoute w y ((g, a', c) :: l) (((T.segClass g a' c).trans φ).cast hw rfl) := by
        rintro w rfl
        simpa using IsRoute.cons g a' c hl' hφ
      refine ⟨(f, a, b) :: (g, a', c) :: l, .cons f a b ?_ (key _ hx), fun s hs => ?_⟩
      · rintro s hs
        obtain rfl : s = (g, a', c) := by simpa [eq_comm] using hs
        exact hq
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact hab
        · exact hr s hs

variable (T)

/-- A class of paths from `p` has the form: segment to a midpoint, then a reduced route. -/
def HasRouteFrom {p y : S} (c : Path.Homotopic.Quotient p y) (f : F) (x : idealTriangle)
    (k : Fin 3) : Prop :=
  ∃ (hp : p = T.faceMap f x) (φ : Path.Homotopic.Quotient (T.sideMid (f, k)) y),
    T.HasReducedRoute φ ∧ c = (T.pathIn f x (triangleMid k) hp rfl).trans φ

variable {T}

/-- The side at which a reduced route starts may be changed inside the face. -/
theorem HasRouteFrom.change_side {p y : S} {c : Path.Homotopic.Quotient p y} {f : F}
    {x : idealTriangle} {k : Fin 3} (h : T.HasRouteFrom c f x k) (k' : Fin 3) :
    T.HasRouteFrom c f x k' := by
  obtain ⟨hp, φ, hφ, hc⟩ := h
  refine ⟨hp, (T.segClass f k' k).trans φ, ?_, ?_⟩
  · simpa using hφ.cons (f := f) (a := k') (b := k) rfl
  · refine hc.trans ((congrArg (fun z => Path.Homotopic.Quotient.trans z φ)
      (T.pathIn_trans f (y := triangleMid k') hp rfl rfl).symm).trans ?_)
    refine (Path.Homotopic.Quotient.trans_assoc _ _ _).trans ?_
    exact congrArg (Path.Homotopic.Quotient.trans _)
      (congrArg (fun z => Path.Homotopic.Quotient.trans z φ) (T.pathIn_mid f k' k))

/-- The point of the faces at which a reduced route starts may be changed. -/
theorem HasRouteFrom.change {p y : S} {c : Path.Homotopic.Quotient p y} {f g : F}
    {x x' : idealTriangle} {k : Fin 3} (h : T.HasRouteFrom c f x k) (hp' : p = T.faceMap g x')
    (k' : Fin 3) : T.HasRouteFrom c g x' k' := by
  obtain ⟨hp, -⟩ := id h
  rcases T.faceMap_eq_faceMap_iff.1 (hp.symm.trans hp') with ⟨rfl, rfl⟩ | hglue
  · exact h.change_side k'
  obtain ⟨b, a, hne, hs, hb, ha, -, -⟩ := hglue
  refine HasRouteFrom.change_side ?_ (k := a) k'
  obtain ⟨_, φ, hφ, hc⟩ := h.change_side b
  have hm : T.IsMate (f, b) (g, a) := ⟨hne, hs⟩
  have hw : T.sideMid (g, a) = T.sideMid (f, b) := (T.sideMid_eq hm.1 hm.2).symm
  have key : ∀ w (hw : w = T.sideMid (f, b)),
      T.HasReducedRoute (φ.cast hw rfl) ∧
        c = (T.pathIn f x (triangleMid b) hp hw).trans (φ.cast hw rfl) := by
    rintro w rfl
    simpa using ⟨hφ, hc⟩
  obtain ⟨h1, h2⟩ := key _ hw
  refine ⟨hp', φ.cast hw rfl, h1, ?_⟩
  exact h2.trans (congrArg (fun z => Path.Homotopic.Quotient.trans z (φ.cast hw rfl))
    (T.pathIn_mate hm hb ha hp hp' hw rfl))

/-! ### The pieces of a path -/

/-- Two paths in the source of a chart whose target is convex are homotopic. -/
theorem homotopic_of_mem_source {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2))
    (he : Convex ℝ (Subtype.val '' e.target)) {p q : X} (γ δ : Path p q)
    (hγ : ∀ t, γ t ∈ e.source) (hδ : ∀ t, δ t ∈ e.source) : γ.Homotopic δ := by
  have hcγ : Continuous fun t => (e (γ t)).1 :=
    continuous_subtype_val.comp (e.continuousOn.comp_continuous γ.continuous hγ)
  have hcδ : Continuous fun t => (e (δ t)).1 :=
    continuous_subtype_val.comp (e.continuousOn.comp_continuous δ.continuous hδ)
  have hmem : ∀ z : I × I, (1 - (z.1 : ℝ)) • (e (γ z.2)).1 + (z.1 : ℝ) • (e (δ z.2)).1
      ∈ Subtype.val '' e.target := fun z =>
    he ⟨_, e.map_source (hγ z.2), rfl⟩ ⟨_, e.map_source (hδ z.2), rfl⟩ (sub_nonneg.2 z.1.2.2)
      z.1.2.1 (by ring)
  have hnn : ∀ z : I × I,
      0 ≤ ((1 - (z.1 : ℝ)) • (e (γ z.2)).1 + (z.1 : ℝ) • (e (δ z.2)).1) 0 := fun z => by
    obtain ⟨w, -, hw⟩ := hmem z
    rw [← hw]
    exact w.2
  let H : I × I → EuclideanHalfSpace 2 := fun z => ⟨_, hnn z⟩
  have hH : ∀ z, H z ∈ e.target := fun z => by
    obtain ⟨w, hwt, hw⟩ := hmem z
    rwa [show H z = w from Subtype.ext hw.symm]
  have hcH : Continuous H := Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hcγ.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hcδ.comp continuous_snd))) _
  refine ⟨⟨⟨⟨fun z => e.symm (H z), e.continuousOn_symm.comp_continuous hcH hH⟩,
    fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · show e.symm (H (0, t)) = γ t
    rw [show H (0, t) = e (γ t) from Subtype.ext (by simp [H]), e.left_inv (hγ t)]
  · show e.symm (H (1, t)) = δ t
    rw [show H (1, t) = e (δ t) from Subtype.ext (by simp [H]), e.left_inv (hδ t)]
  · have h1 : γ t = δ t := by rcases ht with rfl | rfl <;> simp
    show e.symm (H (s, t)) = γ t
    rw [show H (s, t) = e (γ t) from Subtype.ext (by simp [H, h1, ← add_smul]), e.left_inv (hγ t)]

theorem convex_edgeRegion : Convex ℝ edgeRegion := by
  intro v hv w hw a b ha hb hab
  obtain ⟨v1, v2, v3, v4⟩ := hv
  obtain ⟨w1, w2, w3, w4⟩ := hw
  simp only [edgeRegion, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

open IdealRealization in
theorem convex_edgeChart_target (f : F) (k : Fin 3) :
    Convex ℝ (Subtype.val '' (edgeChart T.sideLeTwo f k).target) := by
  have e : Subtype.val '' (edgeChart T.sideLeTwo f k).target =
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} ∩ {v | v - edgeShift T.side f k ∈ edgeRegion} := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨h0, hv⟩
      exact ⟨⟨v, h0⟩, hv, rfl⟩
  rw [e]
  refine Convex.inter ?_ ?_
  · intro v hv w hw a b ha hb _
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv hw ⊢
    positivity
  · intro v hv w hw a b ha hb hab
    show a • v + b • w - edgeShift T.side f k ∈ edgeRegion
    have h := convex_edgeRegion hv hw ha hb hab
    rwa [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul] at h

open IdealRealization in
theorem convex_faceChart_target (f : F) :
    Convex ℝ (Subtype.val '' (faceChart T.sideLeTwo f).target) := by
  have e : Subtype.val '' (faceChart T.sideLeTwo f).target = faceRegion := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hv
      exact ⟨⟨v, hv.1.le⟩, hv, rfl⟩
  rw [e]
  intro v hv w hw a b ha hb hab
  obtain ⟨v1, v2, v3⟩ := hv
  obtain ⟨w1, w2, w3⟩ := hw
  simp only [faceRegion, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The region of a point of a segment between points near one side is near that side. -/
theorem nearSide_trianglePath {x y : idealTriangle} {k : Fin 3}
    (hx : NearSide (x : Fin 3 → ℝ) k) (hy : NearSide (y : Fin 3 → ℝ) k) (t : I) :
    NearSide (trianglePath x y t : Fin 3 → ℝ) k := by
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨y1, y2⟩ := hy
  have h0 := t.2.1
  have h1 := t.2.2
  simp only [NearSide, trianglePath, Path.coe_mk', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousMap.coe_mk]
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    constructor <;> linarith
  · constructor <;> nlinarith

open IdealRealization in
/-- A path in the interior of one face or near one edge has the class of one or two segments,
through the midpoint of any side in the second case. -/
theorem exists_pieces_class {p q : S} (γ : Path p q)
    (h : (∃ f, ∀ t, T.toHomeomorph.symm (γ t) ∈ faceNhd T.side f) ∨
      ∃ e, ∀ t, T.toHomeomorph.symm (γ t) ∈ edgeNhd T.side e) :
    ∃ (f g : F) (k l : Fin 3) (x y : idealTriangle) (hx : p = T.faceMap f x)
      (hy : q = T.faceMap g y) (hm : T.sideMid (f, k) = T.sideMid (g, l)),
      Path.Homotopic.Quotient.mk γ = (T.pathIn f x (triangleMid k) hx rfl).trans
        (T.pathIn g (triangleMid l) y hm hy) := by
  have rep : ∀ {z : S} {f : F} {x : idealTriangle}, IdealRealization.mk T.side f x =
      T.toHomeomorph.symm z → z = T.faceMap f x := fun h => by simp [faceMap, h]
  rcases h with ⟨f, hf⟩ | ⟨e, he⟩
  · obtain ⟨x, hx, hxp⟩ := hf 0
    obtain ⟨y, hy, hyp⟩ := hf 1
    rw [γ.source] at hx
    rw [γ.target] at hy
    refine ⟨f, f, 0, 0, x, y, rep hx, rep hy, rfl, ?_⟩
    rw [T.pathIn_trans, pathIn]
    refine Path.Homotopic.Quotient.eq.2 (homotopic_of_mem_source
      (T.toHomeomorph.symm.toOpenPartialHomeomorph.trans (faceChart T.sideLeTwo f))
      (by simpa using convex_faceChart_target (T := T) f) γ _ (fun t => by
        simpa using ⟨_, (hf t).choose_spec⟩) fun t => ?_)
    suffices T.toHomeomorph.symm (T.faceMap f (trianglePath x y t)) ∈ faceNhd T.side f by
      simpa [faceChart] using this
    refine ⟨trianglePath x y t, by simp [faceMap], fun i => ?_⟩
    simp only [trianglePath, Path.coe_mk', ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h0 := t.2.1
    have h1 := t.2.2
    rcases h0.eq_or_lt with h | h
    · rw [← h]; linarith [hxp i]
    · nlinarith [hxp i, hyp i]
  · obtain ⟨f, x, k, hx, hxk, hek⟩ := he 0
    obtain ⟨g, y, l, hy, hyl, hel⟩ := he 1
    rw [γ.source] at hx
    rw [γ.target] at hy
    have hm : T.sideMid (f, k) = T.sideMid (g, l) := by
      by_cases hfg : (f, k) = (g, l)
      · rw [hfg]
      · exact T.sideMid_eq hfg (hek.trans hel.symm)
    refine ⟨f, g, k, l, x, y, rep hx, rep hy, hm, ?_⟩
    refine Eq.trans ?_ (Path.Homotopic.Quotient.mk_trans _ _)
    refine Path.Homotopic.Quotient.eq.2 (homotopic_of_mem_source
      (T.toHomeomorph.symm.toOpenPartialHomeomorph.trans (edgeChart T.sideLeTwo f k))
      (by simpa using convex_edgeChart_target (T := T) f k) γ _ (fun t => by
        simpa [edgeChart, hek] using he t) fun t => ?_)
    have hk0 : ∀ j : Fin 3, NearSide (triangleMid j : Fin 3 → ℝ) j := fun j =>
      nearSide_of_side (triangleMid j).2 (sideAt_add_two _ _)
    suffices ∀ (h' : F) (j : Fin 3) (a b : idealTriangle) (s : I), NearSide (a : Fin 3 → ℝ) j →
        NearSide (b : Fin 3 → ℝ) j → T.side h' j = e →
        T.toHomeomorph.symm (T.faceMap h' (trianglePath a b s)) ∈ edgeNhd T.side e by
      rw [Path.trans_apply]
      split_ifs
      · simpa [edgeChart, hek] using this f k x (triangleMid k) _ hxk (hk0 k) hek
      · simp only [OpenPartialHomeomorph.trans_source, edgeChart, hek,
          Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_univ, true_and,
          mem_preimage]
        exact this g l (triangleMid l) y _ (hk0 l) hyl hel
    intro h' j a b s ha hb hj
    exact ⟨h', trianglePath a b s, j, by simp [faceMap], nearSide_trianglePath ha hb s, hj⟩

open IdealRealization in
/-- **Paths are reduced routes.**  A path that ends at the midpoint of a side is the segment to
the midpoint of any side of a face at its start followed by a reduced route. -/
theorem exists_reducedRoute_from {p : S} {s₀ : F × Fin 3} (γ : Path p (T.sideMid s₀)) {f : F}
    {x : idealTriangle} (hp : p = T.faceMap f x) (k : Fin 3) :
    T.HasRouteFrom (Path.Homotopic.Quotient.mk γ) f x k := by
  set U : F ⊕ E → Set I := Sum.elim
    (fun f => {t | T.toHomeomorph.symm (γ t) ∈ faceNhd T.side f})
    (fun e => {t | T.toHomeomorph.symm (γ t) ∈ edgeNhd T.side e})
  have hcont : Continuous fun t => T.toHomeomorph.symm (γ t) :=
    T.toHomeomorph.symm.continuous.comp γ.continuous
  have hU : ∀ i, IsOpen (U i) := by
    rintro (f | e)
    · exact (isOpen_faceNhd T.sideLeTwo f).preimage hcont
    · exact (isOpen_edgeNhd T.sideLeTwo e).preimage hcont
  have hcov : univ ⊆ ⋃ i, U i := fun t _ => by
    obtain ⟨c, hc, htc⟩ := exists_chart T.sideLeTwo (T.toHomeomorph.symm (γ t))
    rcases hc with ⟨f, rfl⟩ | ⟨f, k, rfl⟩
    · exact mem_iUnion.2 ⟨.inl f, htc⟩
    · exact mem_iUnion.2 ⟨.inr (T.side f k), htc⟩
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hU hcov
  set δ := γ.extend
  have hδ := γ.continuous_extend
  have h1 : δ 1 = T.sideMid s₀ := γ.extend_one
  have main : ∀ j n, n + j = N → ∀ (g : F) (y : idealTriangle) (l : Fin 3),
      δ (t n) = T.faceMap g y →
        T.HasRouteFrom (((AddCircle.intervalClass δ hδ (t n) 1)).cast rfl h1.symm) g y l := by
    intro j
    induction j with
    | zero =>
      intro n hn g y l hg
      obtain rfl : n = N := by omega
      have hbase : ∀ (z : S) (hz : z = T.sideMid s₀) (c : Path.Homotopic.Quotient z (T.sideMid s₀)),
          c = Path.Homotopic.Quotient.cast (.refl (T.sideMid s₀)) hz rfl →
            T.HasRouteFrom c s₀.1 (triangleMid s₀.2) s₀.2 := by
        rintro z rfl c rfl
        refine ⟨rfl, .refl _, ⟨[], .nil _, by simp⟩, ?_⟩
        simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
        exact ((Path.Homotopic.Quotient.trans_refl _).trans ((T.pathIn_mid s₀.1 s₀.2 s₀.2).trans
          (T.faceClass_self _ _))).symm
      have hz : δ (t n) = T.sideMid s₀ := by rw [hN n le_rfl]; exact h1
      refine (hbase _ hz _ ?_).change hg l
      have : ∀ (r : ℝ) (hr : r = 1) (e : δ r = T.sideMid s₀),
          (AddCircle.intervalClass δ hδ r 1).cast rfl h1.symm =
            Path.Homotopic.Quotient.cast (.refl (T.sideMid s₀)) e rfl := by
        rintro r rfl e
        rw [AddCircle.intervalClass_self]
        rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_refl,
          ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast]
        exact congrArg _ (Path.ext (funext fun _ => e))
      exact this _ (congrArg Subtype.val (hN n le_rfl)) hz
    | succ j ih =>
      intro n hn g y l hg
      obtain ⟨i, hi⟩ := hsub n
      have hseg : ∀ s, Set.projIcc 0 1 zero_le_one
          (Path.segment (t n : ℝ) (t (n + 1)) s) ∈ Icc (t n) (t (n + 1)) := fun s => by
        have hs : (Path.segment (t n : ℝ) (t (n + 1)) s : ℝ) ∈ Icc (t n : ℝ) (t (n + 1)) := by
          rw [Path.segment_apply, AffineMap.lineMap_apply]
          have h1 : (t n : ℝ) ≤ t (n + 1) := htm (Nat.le_succ n)
          simp only [vsub_eq_sub, smul_eq_mul, vadd_eq_add]
          constructor <;> nlinarith [s.2.1, s.2.2]
        constructor
        · calc t n = Set.projIcc 0 1 zero_le_one (t n : ℝ) := (projIcc_val _ _).symm
            _ ≤ _ := monotone_projIcc _ hs.1
        · calc _ ≤ Set.projIcc 0 1 zero_le_one (t (n + 1) : ℝ) := monotone_projIcc _ hs.2
            _ = t (n + 1) := projIcc_val _ _
      obtain ⟨f₁, f₂, k₁, k₂, x₁, x₂, hx₁, hx₂, hm, hpiece⟩ :=
        exists_pieces_class (T := T) ((Path.segment (t n : ℝ) (t (n + 1))).map hδ) (by
          rcases i with f' | e'
          · exact Or.inl ⟨f', fun s => hi (hseg s)⟩
          · exact Or.inr ⟨e', fun s => hi (hseg s)⟩)
      obtain ⟨hx₂', φ, hφ, hc⟩ := ih (n + 1) (by omega) f₂ x₂ k₂ hx₂
      refine HasRouteFrom.change (f := f₁) (x := x₁) (k := k₁) ?_ hg l
      refine ⟨hx₁, φ.cast hm rfl, ?_, ?_⟩
      · have key : ∀ w (hw : w = T.sideMid (f₂, k₂)), T.HasReducedRoute (φ.cast hw rfl) := by
          rintro w rfl
          simpa using hφ
        exact key _ hm
      · have hsplit : (AddCircle.intervalClass δ hδ (t n) 1).cast rfl h1.symm =
            (AddCircle.intervalClass δ hδ (t n) (t (n + 1))).trans
              ((AddCircle.intervalClass δ hδ (t (n + 1)) 1).cast rfl h1.symm) := by
          have gen : ∀ (z : S) (hz : z = δ 1),
              (AddCircle.intervalClass δ hδ (t n) 1).cast rfl hz =
                (AddCircle.intervalClass δ hδ (t n) (t (n + 1))).trans
                  ((AddCircle.intervalClass δ hδ (t (n + 1)) 1).cast rfl hz) := by
            rintro z rfl
            simp [AddCircle.intervalClass_trans]
          exact gen _ h1.symm
        rw [hsplit, hc, show AddCircle.intervalClass δ hδ (t n) (t (n + 1)) = _ from hpiece]
        have fin : ∀ (m₁ m₂ : S) (e : m₁ = m₂) (A : Path.Homotopic.Quotient (δ (t n)) m₁)
            (B : Path.Homotopic.Quotient m₁ (δ (t (n + 1))))
            (B' : Path.Homotopic.Quotient (δ (t (n + 1))) m₂)
            (φ : Path.Homotopic.Quotient m₂ (T.sideMid s₀)),
            B.trans B' = Path.Homotopic.Quotient.cast (.refl m₂) e rfl →
              (A.trans B).trans (B'.trans φ) = A.trans (φ.cast e rfl) := by
          rintro m₁ m₂ rfl A B B' φ hB
          simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hB ⊢
          rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc B, hB,
            Path.Homotopic.Quotient.refl_trans]
        refine fin _ _ hm _ _ _ φ ?_
        have loop : ∀ (m : S) (e : m = T.sideMid (f₂, k₂)),
            (T.pathIn f₂ (triangleMid k₂) x₂ e hx₂).trans
              (T.pathIn f₂ x₂ (triangleMid k₂) hx₂' rfl) =
                Path.Homotopic.Quotient.cast (.refl _) e rfl := by
          rintro m rfl
          simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
          exact (T.pathIn_trans f₂ _ _ _).trans
            ((T.pathIn_mid f₂ k₂ k₂).trans (T.faceClass_self _ _))
        exact loop _ hm
  have h0 : δ (t 0) = T.faceMap f x := by
    rw [ht0, show ((0 : I) : ℝ) = 0 from rfl, γ.extend_zero, hp]
  have := main N 0 (by omega) f x k h0
  have hstart : ∀ (r : ℝ) (_ : r = 0) (e : δ r = p),
      Path.Homotopic.Quotient.mk γ =
        ((AddCircle.intervalClass δ hδ r 1).cast rfl h1.symm).cast e.symm rfl := by
    rintro r rfl e
    rw [AddCircle.intervalClass, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg _ (Path.ext (funext fun s => ?_))
    show γ s = δ (Path.segment (0 : ℝ) 1 s)
    rw [Path.segment_apply, AffineMap.lineMap_apply]
    simp [δ]
  have e : δ (t 0) = p := h0.trans hp.symm
  have fin : ∀ (z : S) (e : z = p) (c : Path.Homotopic.Quotient z (T.sideMid s₀)),
      T.HasRouteFrom c f x k → T.HasRouteFrom (c.cast e.symm rfl) f x k := by
    rintro z rfl c h
    simpa using h
  rw [hstart _ (by rw [ht0]; rfl) e]
  exact fin _ e _ this

/-- **Paths between midpoints of edges are reduced routes.** -/
theorem exists_reducedRoute {s s₀ : F × Fin 3}
    (φ : Path.Homotopic.Quotient (T.sideMid s) (T.sideMid s₀)) : T.HasReducedRoute φ := by
  induction φ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨hp, ψ, hψ, h⟩ := exists_reducedRoute_from γ (f := s.1) (x := triangleMid s.2) rfl s.2
  have h' : Path.Homotopic.Quotient.mk γ = ψ :=
    h.trans ((congrArg (fun z => Path.Homotopic.Quotient.trans z ψ)
      ((T.pathIn_mid s.1 s.2 s.2).trans (T.faceClass_self _ _))).trans
        (Path.Homotopic.Quotient.refl_trans ψ))
  exact h' ▸ hψ

end Surface.IdealTriangulation
