/-
The words of the discs of a link can be read along their boundary.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.TripleWords
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertFrame

/-!
# Words along the boundary

The boundary of a disc changes between the torus and the fibre sphere at the mixed chords alone, and
an arc on the fibre sphere has no class.

## Main results

* `KnotContact.LinkChoices.exists_isChoice`: enhanced data give the choices for counting discs.
* `KnotContact.LinkCoordinates.HasClasses.mem_or`: the ends of an arc.
* `KnotContact.CountData.IsGenericProduct.hasPathWords`,
  `KnotContact.Cobordism.IsGenericProduct.hasPathWords`: the words of discs of a link and of a
  cobordism.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

/-- Enhanced data give the choices with which discs are counted. -/
theorem LinkChoices.exists_isChoice {K : SpaceKnot} (D : LinkChoices K) :
    ∃ M, D.IsChoice M := by
  obtain ⟨R, hR⟩ := D.isSeifertNormal.exists_isTorusFrame
  let S : LinkCoordinates K D.point := ⟨D.normal, D.isSeifertNormal, R, hR, D.isRegular.notMem⟩
  obtain ⟨F, hF⟩ := S.exists_isChordFraming D.isEndCoordinates
  exact ⟨⟨S, F, 0, id, D.cap⟩, rfl, hF, rfl, rfl, {
    injective := Function.injective_id
    range_eq := .inr ⟨range_id, rfl⟩
    isAdmissible := ⟨D.isRegular.cylindrical, D.isRegular.standard_at_infinity⟩
    hasMorseLinkChords := D.isRegular.nondegenerate.hasMorseLinkChords
    framing := fun c => ⟨(hF c).1, (hF c).2.1⟩
    isCapping := D.isCapping
    isRegular := fun t => D.isRegular.regular _ (.inl fun i => (t.2.2.2 i).1)
    chord_eq := fun _ => rfl
    isCocapping := fun c hc => by
      rw [insertedCocap, dif_pos hc]
      exact D.isCocapping ⟨c, hc⟩
    isRegular_product := fun ⟨E, n, c, h, ⟨h1, h2, _⟩, ⟨h3, h4⟩, h5⟩ =>
      D.isRegular.regular _ (.inr (by
        have h0 : 0 < E.arity := h ▸ n.succ_pos
        have e : Fin.cast h (Fin.last n) = ⟨E.arity - 1, by omega⟩ := Fin.ext (by simp [← h])
        rw [e] at h3 h4
        refine ⟨h1, h0, h3, by rwa [h4], fun i (hi : (i : ℕ) < E.arity - 1) => ?_⟩
        exact (h5 ⟨i, by omega⟩).1)) }⟩

/-- The arcs between increasing points. -/
private theorem exists_arc {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x) (j : Fin (k + 1)) :
    ∃ I : Set ℝ, IsPreconnected I ∧ (∀ t ∈ I, ∀ i, t ≠ x i) ∧
      I ∈ (Fin.cons atBot fun i => 𝓝[>] x i : Fin (k + 1) → Filter ℝ) j ∧
        I ∈ (Fin.snoc (fun i => 𝓝[<] x i) atTop : Fin (k + 1) → Filter ℝ) j := by
  refine ⟨{t | ∀ i, (i.castSucc < j → x i < t) ∧ (j ≤ i.castSucc → t < x i)},
    OrdConnected.isPreconnected ⟨fun _ ha _ hb _ hc i => ⟨fun hi => ((ha i).1 hi).trans_le hc.1,
      fun hi => hc.2.trans_lt ((hb i).2 hi)⟩⟩, fun t ht i => ?_, ?_, ?_⟩
  · obtain h | h := lt_or_ge i.castSucc j
    exacts [((ht i).1 h).ne', ((ht i).2 h).ne]
  · cases j using Fin.cases with
    | zero =>
      refine eventually_all.2 fun i => (eventually_lt_atBot (x i)).mono fun t ht => ?_
      exact ⟨fun h => absurd h (by simp), fun _ => ht⟩
    | succ j =>
      refine eventually_all.2 fun i => ?_
      obtain h | h := le_or_gt i j
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨fun _ => (hx.monotone h).trans_lt ht,
          fun h' => absurd (Fin.succ_le_castSucc_iff.1 h') h.not_gt⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hx h))] with t ht
        exact ⟨fun h' => absurd (Fin.castSucc_lt_succ_iff.1 h') h.not_ge, fun _ => ht⟩
  · cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      refine eventually_all.2 fun i => (eventually_gt_atTop (x i)).mono fun t ht => ?_
      exact ⟨fun _ => ht, fun h => absurd h (by simp)⟩
    | cast j =>
      rw [Fin.snoc_castSucc]
      refine eventually_all.2 fun i => ?_
      obtain h | h := le_or_gt j i
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨fun h' => absurd h' (by simpa using h), fun _ => ht.trans_le (hx.monotone h)⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hx h))] with t ht
        exact ⟨fun _ => ht, fun h' => absurd h' (by simpa using h)⟩

/-- **The arcs of a disc**: the two ends of an arc are on the torus, or they are on the fibre and
its class is zero. -/
theorem LinkCoordinates.HasClasses.mem_or {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}
    {u : ℂ → Phase} {k : ℕ} {x : Fin k → ℝ} {e : Fin k → S.FramedChord} {c : S.FramedChord}
    {A : Fin (k + 1) → Fin 3 → ℤ} (hA : S.HasClasses u x e c A) (hu : S.IsFramedDisc u x e c)
    (hx : StrictMono x) (j : Fin (k + 1)) :
    let first : Fin (k + 1) → Phase := Fin.cons (c.curve Real.pi) fun i => (e i).curve 0
    let last : Fin (k + 1) → Phase := Fin.snoc (fun i => (e i).curve Real.pi) (c.curve 0)
    ((first j).1 ∈ range (K 0) ∧ (last j).1 ∈ range (K 0)) ∨
      ((first j).1 = p ∧ (last j).1 = p ∧ A j = 0) := by
  intro first last
  obtain ⟨I, hI, hne, hl, hr⟩ := exists_arc hx j
  obtain ⟨G, lift, -, -, -, -, hlift, -, htop, hpunc⟩ := hA
  have h1 : Tendsto (fun t : ℝ => unitCovector (u t))
      ((Fin.cons atBot fun i => 𝓝[>] x i : Fin (k + 1) → Filter ℝ) j) (𝓝 (first j)) := by
    cases j using Fin.cases with
    | zero => exact hu.tendsto_atBot_atTop.1
    | succ j => exact (hu.tendsto_left_right j).2
  have h2 : Tendsto (fun t : ℝ => unitCovector (u t))
      ((Fin.snoc (fun i => 𝓝[<] x i) atTop : Fin (k + 1) → Filter ℝ) j) (𝓝 (last j)) := by
    cases j using Fin.lastCases with
    | last => simpa [last] using hu.tendsto_atBot_atTop.2
    | cast j => simpa [last] using (hu.tendsto_left_right j).1
  have h3 : ((Fin.cons atBot fun i => 𝓝[>] x i : Fin (k + 1) → Filter ℝ) j).NeBot := by
    cases j using Fin.cases
    exacts [inferInstanceAs atBot.NeBot, inferInstanceAs (𝓝[>] _).NeBot]
  have h4 : ((Fin.snoc (fun i => 𝓝[<] x i) atTop : Fin (k + 1) → Filter ℝ) j).NeBot := by
    cases j using Fin.lastCases <;> simp <;> infer_instance
  have hK : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isClosed
  have h5 : (∀ t ∈ I, (u t).1 ∈ range (K 0)) ∨ ∀ t ∈ I, (u t).1 = p := by
    have hc : ContinuousOn (fun t : ℝ => (u t).1) I :=
      continuous_fst.comp_continuousOn (hu.continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun t ht => ⟨by simp [upperHalf], fun i h =>
          hne t ht i (Complex.ofReal_injective h)⟩)
    have h := isPreconnected_iff_subset_of_disjoint_closed.1 (hI.image _ hc) (range (K 0)) {p} hK
      isClosed_singleton ?_ ?_
    · exact h.imp (fun h t ht => h (mem_image_of_mem _ ht)) fun h t ht => h (mem_image_of_mem _ ht)
    · rintro _ ⟨t, ht, rfl⟩
      exact (hu.boundary t (hne t ht)).imp (fun h => h.2.imp fun s hs => hs.1) And.left
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨-, ⟨s, rfl⟩, h⟩
      exact S.ne s h
  have h6 {l : Filter ℝ} [l.NeBot] (hl : I ∈ l) {y : Phase}
      (h : Tendsto (fun t : ℝ => unitCovector (u t)) l (𝓝 y)) {s : Set Space} (hs : IsClosed s)
      (hj : ∀ t ∈ I, (u t).1 ∈ s) : y.1 ∈ s :=
    hs.mem_of_tendsto ((continuous_fst.tendsto y).comp h) (mem_of_superset hl hj)
  obtain h5 | h5 := h5
  · exact .inl ⟨h6 hl h1 hK h5, h6 hr h2 hK h5⟩
  have h7 := mem_singleton_iff.1 (h6 hr h2 isClosed_singleton h5)
  refine .inr ⟨h6 hl h1 isClosed_singleton h5, h7, ?_⟩
  have h8 : Tendsto lift ((Fin.snoc (fun i => 𝓝[<] x i) atTop : Fin (k + 1) → Filter ℝ) j)
      (𝓝 (turns (A j))) := by
    cases j using Fin.lastCases with
    | last => simpa [c.right_mem.eq_zero (by simpa [last] using h7)] using htop
    | cast j => simpa [(e j).left_mem.eq_zero (by simpa [last] using h7)] using (hpunc j).1
  have h9 := tendsto_nhds_unique (tendsto_const_nhds.congr' (mem_of_superset hr fun t ht =>
    ((hlift t (hne t ht)).2.eq_zero (h5 t ht)).symm)) h8
  ext l
  simpa [turns, Real.pi_ne_zero] using (congrFun h9 l).symm

/-- The ends of a framed chord are those of its cylinder. -/
theorem LinkCoordinates.FramedChord.IsOver.curve_fst {K : SpaceKnot} {p : Space}
    {S : LinkCoordinates K p} {e : S.FramedChord} {U : ℂ → Phase} (h : e.IsOver U) :
    (e.curve 0).1 = (U 0).1 ∧ (e.curve Real.pi).1 = (U (Real.pi * Complex.I)).1 := by
  have h0 := (h 0 (by simp [endStrip, Real.pi_pos.le])).2
  have h1 := (h (Real.pi * Complex.I) (by simp [endStrip, Real.pi_pos.le])).2
  rw [Complex.zero_im] at h0
  rw [show (Real.pi * Complex.I : ℂ).im = Real.pi by simp] at h1
  exact ⟨(congrArg Prod.fst h0).symm, (congrArg Prod.fst h1).symm⟩

/-- A covector of the link is on the torus if it stands over the knot. -/
private theorem fst_mem_range_iff {K : SpaceKnot} {p : Space} (hp : ∀ s, K 0 s ≠ p) {y : Phase}
    (hy : y ∈ unitConormal K ∪ unitFibre p) : y.1 ∈ range (K 0) ↔ y ∈ unitConormal K :=
  ⟨fun ⟨r, hr⟩ => hy.resolve_right fun h => hp r (hr.trans h.1), fun ⟨r, hr, _⟩ => ⟨r, hr⟩⟩

section Framed

variable {K : SpaceKnot} {p : Space} {s t : Prop}

/-- Words whose arcs have their ends on the torus or on the fibre can be read. -/
private theorem isComposable_of_forall {n : ℕ} {first last : Fin (n + 1) → Phase}
    {β : Fin (n + 1) → Multiplicative (ℤ × ℤ)} {b : Fin n → LinkChord K p} (hp : ∀ s, K 0 s ≠ p)
    (h : ∀ j, ((first j).1 ∈ range (K 0) ∧ (last j).1 ∈ range (K 0)) ∨
      ((first j).1 = p ∧ (last j).1 = p ∧ β j = 1))
    (h₀ : (first 0).1 ∈ range (K 0) ↔ s) (h₁ : ∀ i : Fin n, (first i.succ).1 = (b i).start.1)
    (h₂ : ∀ i : Fin n, (last i.castSucc).1 = (b i).finish.1)
    (h₃ : (last (Fin.last n)).1 ∈ range (K 0) ↔ t) : IsComposable s t β b := by
  have h4 (j : Fin (n + 1)) : (first j).1 ∈ range (K 0) ↔
      (Fin.cons s fun i => (b i).start ∈ unitConormal K : Fin (n + 1) → Prop) j := by
    cases j using Fin.cases with
    | zero => exact h₀
    | succ i => rw [h₁]; exact fst_mem_range_iff hp (b i).start_mem
  have h5 (j : Fin (n + 1)) : (last j).1 ∈ range (K 0) ↔
      (Fin.snoc (fun i => (b i).finish ∈ unitConormal K) t : Fin (n + 1) → Prop) j := by
    cases j using Fin.lastCases with
    | last => rw [h₃, Fin.snoc_last]
    | cast i => rw [h₂, Fin.snoc_castSucc]; exact fst_mem_range_iff hp (b i).finish_mem
  have h6 {y : Phase} (hy : y.1 = p) : y.1 ∉ range (K 0) := fun ⟨r, hr⟩ => hp r (hr.trans hy)
  refine ⟨funext fun j => propext ?_, fun j => ?_⟩
  · rw [← h4, ← h5]
    exact (h j).elim (fun h => iff_of_true h.1 h.2) fun h => iff_of_false (h6 h.1) (h6 h.2.1)
  · rw [← h4]
    exact (h j).imp And.left fun h => h.2.2

variable {S : LinkCoordinates K p} {u : ℂ → Phase} {k : ℕ} {x : Fin k → ℝ}
  {e : Fin k → S.FramedChord} {c : S.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ}

/-- The word of a framed disc can be read. -/
private theorem isComposable (hA : S.HasClasses u x e c A) (hu : S.IsFramedDisc u x e c)
    (hx : StrictMono x) {b : Fin k → LinkChord K p} (hs : (c.curve Real.pi).1 ∈ range (K 0) ↔ s)
    (ht : (c.curve 0).1 ∈ range (K 0) ↔ t) (h₁ : ∀ i, ((e i).curve 0).1 = (b i).start.1)
    (h₂ : ∀ i, ((e i).curve Real.pi).1 = (b i).finish.1) :
    IsComposable s t (fun j => Multiplicative.ofAdd (A j 0, A j 1)) b :=
  isComposable_of_forall S.ne (fun j => (hA.mem_or hu hx j).imp_right fun h =>
    ⟨h.1, h.2.1, by simp [h.2.2]⟩) hs h₁ (fun i => by simpa using h₂ i) (by simpa using ht)

/-- The word of a framed disc up to the last puncture can be read. -/
private theorem isComposable_init (hA : S.HasClasses u x e c A) (hu : S.IsFramedDisc u x e c)
    (hx : StrictMono x) {n : ℕ} (h : n + 1 = k) {b : Fin n → LinkChord K p}
    (hs : (c.curve Real.pi).1 ∈ range (K 0) ↔ s)
    (ht : ((e (Fin.cast h (Fin.last n))).curve Real.pi).1 ∈ range (K 0) ↔ t)
    (h₁ : ∀ i : Fin n, ((e (Fin.cast h i.castSucc)).curve 0).1 = (b i).start.1)
    (h₂ : ∀ i : Fin n, ((e (Fin.cast h i.castSucc)).curve Real.pi).1 = (b i).finish.1) :
    IsComposable s t (fun j => (fun j => Multiplicative.ofAdd (A j 0, A j 1))
      (Fin.cast (congrArg (· + 1) h) j.castSucc)) b := by
  subst h
  refine isComposable_of_forall S.ne (fun j => (hA.mem_or hu hx j.castSucc).imp_right fun h =>
    ⟨h.1, h.2.1, by simp [h.2.2]⟩) hs (fun i => ?_) (fun i => by simpa using h₂ i)
      (by simpa using ht)
  rw [← Fin.succ_castSucc]
  exact h₁ i

end Framed

/-- The points over which a cylinder begins and ends. -/
private theorem cylinder_fst {K : SpaceKnot} {p : Space} (c : LinkChord K p) (b : Bool) :
    (c.cylinder b 0).1 = (c.endAt b).1 ∧
      (c.cylinder b (Real.pi * Complex.I)).1 = (c.endAt !b).1 := by
  cases b <;> simp [LinkChord.cylinder, flowCylinder, LinkChord.endAt, LinkChord.finish, reebFlow,
    Real.pi_ne_zero]

/-- The words of a count can be read if those of all discs can. -/
private theorem hasPathWords {K : SpaceKnot} {p : Space} {X : Type}
    {𝒟 : DiscKind X (LinkChord K p)} {s t : X → Prop} {deg : X → ℕ} {n : ℕ}
    (h : ∀ D β m, 𝒟.IsRigid D → 𝒟.HasArcs D β m → IsComposable (s (𝒟.top D)) (t (𝒟.top D)) β
      (𝒟.chord D) ∧ ∑ j, (𝒟.chord D j).degree + n = deg (𝒟.top D) ∧ m = 0) (C : 𝒟.Count) :
    C.HasPathWords s t deg n := fun a i => by
  have h := h _ _ _ (C.isRigid i) (C.hasArcs i)
  rwa [C.top_eq i] at h

section Link

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
  {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}

/-- The discs of a link are framed discs. -/
private theorem isFramedDisc (hM : M.IsGenericProduct cocap J) (D : LinkDisc K p J) :
    M.coordinates.IsFramedDisc D.toFun D.puncture (D.framedEnd M.framing) (M.framing D.top) :=
  D.isFramedDisc (coord := fun c b => bif b then ((M.framing c).left 0, (M.framing c).left 1) else
    ((M.framing c).right 0, (M.framing c).right 1)) fun c =>
      ⟨(hM.framing c).1, (hM.framing c).2, fun _ => rfl, fun _ => rfl⟩

/-- The frames of the chords have their ends. -/
private theorem framing_fst (hM : M.IsGenericProduct cocap J) (c : LinkChord K p) :
    ((M.framing c).curve 0).1 = c.start.1 ∧ ((M.framing c).curve Real.pi).1 = c.finish.1 :=
  ⟨(hM.framing c).2.curve_fst.1.trans (cylinder_fst c false).1,
    (hM.framing c).2.curve_fst.2.trans (cylinder_fst c false).2⟩

/-- The frames of the chords begin and end on the torus as the chords do. -/
private theorem framing_fst_mem (hM : M.IsGenericProduct cocap J) (c : LinkChord K p) :
    (((M.framing c).curve 0).1 ∈ range (K 0) ↔ c.start ∈ unitConormal K) ∧
      (((M.framing c).curve Real.pi).1 ∈ range (K 0) ↔ c.finish ∈ unitConormal K) := by
  rw [(framing_fst hM c).1, (framing_fst hM c).2]
  exact ⟨fst_mem_range_iff M.coordinates.ne c.start_mem,
    fst_mem_range_iff M.coordinates.ne c.finish_mem⟩

/-- **The words of discs of a link** can be read along their boundary. -/
theorem CountData.IsGenericProduct.hasPathWords (hM : M.IsGenericProduct cocap J)
    (h₀ : M.exponent = 0) (C : (M.kind J).Count) :
    C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
      LinkChord.degree 1 := by
  refine KnotContact.hasPathWords ?_ C
  rintro ⟨D, ⟨a, b⟩, ha : D.top = M.chord a, hb : ∀ i, _ ∧ D.chord i = M.chord (b i)⟩ β m
    (hr : (M.chord a).degree = ∑ i, (M.chord (b i)).degree + 1) ⟨A, hA, rfl, rfl⟩
  simp only [hM.chord_eq] at ha hb hr
  subst ha
  have he (i) : D.framedEnd M.framing i = M.framing (b i) := by
    rw [LinkDisc.framedEnd, (hb i).1, (hb i).2, cond_false]
  exact ⟨isComposable hA (isFramedDisc hM D) D.puncture_strictMono (framing_fst_mem hM _).2
    (framing_fst_mem hM _).1
    (fun i => (congrArg (fun e => (e.curve 0).1) (he i)).trans (framing_fst hM _).1)
    (fun i => (congrArg (fun e => (e.curve Real.pi).1) (he i)).trans (framing_fst hM _).2),
    hr.symm, by simp [h₀]⟩

/-- **The words of discs with two positive punctures** can be read between them. -/
theorem CountData.IsGenericProduct.hasPathWords_product (hM : M.IsGenericProduct cocap J)
    (h₀ : M.exponent = 0) (P : (M.productKind cocap J).Count) :
    P.HasPathWords (fun a => a.1.finish ∈ unitConormal K) (fun a => a.2.start ∈ unitConormal K)
      (fun a => a.1.degree + a.2.degree) 1 := by
  refine KnotContact.hasPathWords ?_ P
  rintro ⟨D, n, ⟨a, b⟩, h, _, ⟨ht, ha⟩, hb⟩ β m hr ⟨γ, ⟨A, hA, rfl, rfl⟩, rfl⟩
  have he (i) : D.framedEnd M.framing (Fin.cast h i.castSucc) = M.framing (b i) := by
    rw [LinkDisc.framedEnd, (hb i).1, (hb i).2, cond_false]
  have hl : D.framedEnd M.framing (Fin.cast h (Fin.last n)) = (M.framing a).reverse := by
    rw [LinkDisc.framedEnd, ht, ha, cond_true]
  have hl' : ((D.framedEnd M.framing (Fin.cast h (Fin.last n))).curve Real.pi).1 ∈ range (K 0) ↔
      a.start ∈ unitConormal K := by
    rw [hl, ← (framing_fst_mem hM a).1, ← sub_self Real.pi]
    rfl
  exact ⟨isComposable_init hA (isFramedDisc hM D) D.puncture_strictMono h (framing_fst_mem hM _).2
    hl' (fun i => (congrArg (fun e => (e.curve 0).1) (he i)).trans (framing_fst hM _).1)
    (fun i => (congrArg (fun e => (e.curve Real.pi).1) (he i)).trans (framing_fst hM _).2),
    hr.symm, by simp [h₀]⟩

end Link

section Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)}
  {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}

/-- The framed chords of a disc of a cobordism. -/
private def framedEnd (M₁ : CountData K₁ p₁ (LinkChord K₁ p₁))
    (M₀ : CountData K₀ p₀ (LinkChord K₀ p₀))
    (τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord)
    (c : LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁) : M₀.coordinates.FramedChord :=
  c.elim M₀.framing fun a => (τ (M₁.framing a)).reverse

/-- The frames of the upper chords are over their cylinders. -/
private theorem isOver_upper (hC : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (c : LinkChord K₁ p₁) : (τ (M₁.framing c)).IsOver (C.upperCylinder c false) ∧
      (τ (M₁.framing c)).reverse.IsOver (C.upperCylinder c true) := by
  have h := hC.upper.framing c
  have h' : (M₁.framing c).reverse.IsExact := fun t ht =>
    h.1 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨hC.isPullBack.isOver _ h.1 _ h.2, hC.isPullBack.reverse _ h.1 ▸
    hC.isPullBack.isOver _ h' _ h.2.reverse⟩

/-- The discs of a cobordism are framed discs. -/
private theorem isFramedDisc_cobordism (hC : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (D : C.Disc) : M₀.coordinates.IsFramedDisc D.toFun D.puncture
      (fun i => framedEnd M₁ M₀ τ (D.chord i)) (τ (M₁.framing D.top)) :=
  D.isDisc.isFramedDisc (isOver_upper hC _).1 fun i => by
    cases D.chord i
    exacts [(hC.lower.framing _).2, (isOver_upper hC _).2]

/-- The frames of the upper chords begin and end on the torus as the chords do. -/
private theorem upper_fst_mem (hC : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (c : LinkChord K₁ p₁) :
    (((τ (M₁.framing c)).curve 0).1 ∈ range (K₀ 0) ↔ c.start ∈ unitConormal K₁) ∧
      (((τ (M₁.framing c)).curve Real.pi).1 ∈ range (K₀ 0) ↔ c.finish ∈ unitConormal K₁) := by
  have h (q : Space) : C.map.symm q ∈ range (K₀ 0) ↔ q ∈ range (K₁ 0) := exists_congr fun s =>
    ⟨fun e => by rw [← C.map_knot, e, C.map.apply_symm_apply], fun e => by
      rw [← e, ← C.map_knot, C.map.symm_apply_apply]⟩
  have h1 := (isOver_upper hC c).1.curve_fst
  rw [h1.1, h1.2]
  have h2 := cylinder_fst c false
  have hp := M₁.coordinates.ne
  exact ⟨(h _).trans (h2.1 ▸ fst_mem_range_iff hp c.start_mem),
    (h _).trans (h2.2 ▸ fst_mem_range_iff hp c.finish_mem)⟩

/-- **The words of discs of a cobordism** can be read along their boundary. -/
theorem Cobordism.IsGenericProduct.hasPathWords (hC : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (h₀ : M₀.exponent = 0) (F : (C.countKind M₁ M₀ τ).Count) :
    F.HasPathWords (fun a => a.finish ∈ unitConormal K₁) (fun a => a.start ∈ unitConormal K₁)
      LinkChord.degree 0 := by
  refine KnotContact.hasPathWords ?_ F
  rintro ⟨D, ⟨a, b⟩, ha : D.top = M₁.chord a, hb : ∀ i, D.chord i = .inl (M₀.chord (b i))⟩ β m
    (hr : (M₁.chord a).degree = ∑ i, (M₀.chord (b i)).degree) ⟨A, hA, rfl, rfl⟩
  simp only [hC.upper_product.chord_eq, hC.lower_product.chord_eq] at ha hb hr
  subst ha
  have he (i) : framedEnd M₁ M₀ τ (D.chord i) = M₀.framing (b i) := by rw [hb]; rfl
  exact ⟨isComposable hA (isFramedDisc_cobordism hC D) D.isDisc.strictMono (upper_fst_mem hC _).2
    (upper_fst_mem hC _).1 (fun i => (congrArg (fun e => (e.curve 0).1) (he i)).trans
      (framing_fst hC.lower_product _).1)
    (fun i => (congrArg (fun e => (e.curve Real.pi).1) (he i)).trans
      (framing_fst hC.lower_product _).2), hr.symm, by simp [h₀]⟩

/-- **The words of discs of a cobordism with two positive punctures** can be read between them. -/
theorem Cobordism.IsGenericProduct.hasPathWords_product
    (hC : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀) (h₀ : M₀.exponent = 0)
    (G : (C.countProductKind M₁ M₀ τ cocap₁).Count) :
    G.HasPathWords (fun a => a.1.finish ∈ unitConormal K₁) (fun a => a.2.start ∈ unitConormal K₁)
      (fun a => a.1.degree + a.2.degree) 0 := by
  refine KnotContact.hasPathWords ?_ G
  rintro ⟨D, n, ⟨a, b⟩, h, _, ha, hb⟩ β m hr ⟨γ, ⟨A, hA, rfl, rfl⟩, rfl⟩
  have he (i) : framedEnd M₁ M₀ τ (D.chord (Fin.cast h (Fin.castSucc i))) = M₀.framing (b i) := by
    rw [hb]; rfl
  have hl : ((framedEnd M₁ M₀ τ (D.chord (Fin.cast h (Fin.last n)))).curve Real.pi).1 ∈
      range (K₀ 0) ↔ a.start ∈ unitConormal K₁ := by
    rw [ha, ← (upper_fst_mem hC a).1, ← sub_self Real.pi]
    rfl
  exact ⟨isComposable_init hA (isFramedDisc_cobordism hC D) D.isDisc.strictMono h
    (upper_fst_mem hC _).2 hl (fun i => (congrArg (fun e => (e.curve 0).1) (he i)).trans
      (framing_fst hC.lower_product _).1)
    (fun i => (congrArg (fun e => (e.curve Real.pi).1) (he i)).trans
      (framing_fst hC.lower_product _).2), hr.symm, by simp [h₀]⟩

end Cobordism

end KnotContact

end
