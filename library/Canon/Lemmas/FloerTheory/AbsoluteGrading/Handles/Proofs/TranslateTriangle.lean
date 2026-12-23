/-
The class of triangles that cancels a one-handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Position
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.RadialBands
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.TranslateClass
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.TranslateTop
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Transport
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.OnceSwap
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# The translates after a one-handle

After a one-handle let `c` be a circle across the band of the two new circles.  The upper circles
before the handle have radial translates near them; a push carries these to the upper circles and
keeps every lower circle, so the degree at the translated generator is the old one.  Carried, and
with `c` added, the translates are the third system of a triple of a two-handle, and a class of
triangles of index zero off the basepoint leads from the generator with the rise of the new band
through the top to the translated generator with the point on `c`.

## Main results

* `FloerTheory.AbsoluteGrading.IsPointedHandle.exists_translateTriangle`: the triple and the class.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.SmallTranslate
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsDiagramFamily bandCurve wave withCircles
  isDiagramFamily_lower isDiagramFamily_upper)

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The points of a tuple numbered by those of a carried one and one more. -/
theorem points_mk_numbering {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {d d' : ℕ}
    (κ : Option (Fin d) ≃ Fin d') (f : S → S') (p : Fin d → S) {X : Fin d' → S'} {x₀ : S'}
    (h₀ : X (κ none) = x₀) (hX : ∀ i, X (κ (some i)) = f (p i)) :
    SymmetricProductSpace.points (SymmetricProductSpace.mk X) =
      x₀ ::ₘ (SymmetricProductSpace.points (SymmetricProductSpace.mk p)).map f := by
  rw [SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk, ← Fin.univ_val_map X,
    ← Fin.univ_val_map p, ← Finset.univ_map_equiv_to_embedding κ, Finset.map_val, Multiset.map_map,
    show (Finset.univ : Finset (Option (Fin d))) = Finset.insertNone Finset.univ from rfl]
  simp [Finset.insertNone, h₀, hX, Function.comp_def]

/-- The corners of a class of triangles lie on the tori of their sides. -/
theorem corners_mem_of_triangleClass {S : Type} [TopologicalSpace S] {d : ℕ}
    {Ta Tb Tc : Set (SymmetricProductSpace S d)} {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass Ta Tb Tc x y v) : x ∈ Ta ∩ Tb ∧ y ∈ Tb ∩ Tc ∧ v ∈ Ta ∩ Tc := by
  obtain ⟨⟨w, hw⟩, -⟩ := Quot.exists_rep ψ
  let zx : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  let zy : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  let zv : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  rw [← hw.1 zx rfl, ← hw.2.1 zy rfl, ← hw.2.2.1 zv rfl]
  exact ⟨⟨hw.2.2.2.1 zx (by simp [zx]) (by simp [zx]),
      hw.2.2.2.2.1 zx (by simp [zx]) (by simp [zx]) (by simp [zx])⟩,
    ⟨hw.2.2.2.2.1 zy (by simp [zy]) (by simp [zy]) (by simp [zy]),
      hw.2.2.2.2.2 zy (by simp [zy]) (by simp [zy]) (by simp [zy])⟩,
    hw.2.2.2.1 zv (by simp [zv]) (by simp [zv]),
    hw.2.2.2.2.2 zv (by simp [zv]) (by simp [zv]) (by simp [zv])⟩

variable {E E' : PointedDiagram} {f : OpenPartialHomeomorph E.Surface E'.Surface}
  {P : Set E.Surface} {K : Set E'.Surface} {a b : Fin E'.d}

/-- **The translates after a one-handle.**  On `E` a system `g` off `W` with a generator `x'` of
the degree of `x`; on `E'` the system `c'` of `c` and the carried translates, with which the
circles of `E'` form a triple of a two-handle on one component, and a class of triangles of index
zero off the basepoint from `x` and the rise through the top to `x'` and the point on `c`, whose
number is `-1/2` at torsion. -/
theorem IsPointedHandle.exists_translateTriangle (h : IsPointedHandle E E' f P K a b)
    {G : ℝ × ℝ → E'.Surface} (hG : IsTranslateBand E' a b G) {c : Circle → E'.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hoff : Disjoint (range c)
      (range E'.w ∪ (otherCircles E'.lower ∅ a ∪ otherCircles E'.upper ∅ b)))
    (hcG : range c ∩ G '' {p | |p.2| ≤ 1 / 2} = G '' ({π / 2} ×ˢ Icc (-(1 / 2)) (1 / 2)))
    {W : Set E.Surface} (hW : IsClosed W) (hWC : Disjoint W (Manifold3.circleSet E.upper))
    (x : E.Generator) :
    ∃ (g : Fin E.d → Circle → E.Surface) (hg : IsDiagramFamily E g)
      (hgx : CurveFamily.Crosses E.lower g)
      (x' : (withCircles (isDiagramFamily_lower E) hg hgx).Generator)
      (c' : Fin E'.d → Circle → E'.Surface) (hc' : IsDiagramFamily E' c')
      (hx' : CurveFamily.Crosses E'.lower c') (x₁ : E'.Generator)
      (y : (withCircles (isDiagramFamily_lower E') hc' hx').Generator)
      (θ : SymmetricProductSpace E'.Surface E'.d)
      (ψ : TriangleClass (torus (range ∘ E'.lower)) (torus (range ∘ E'.upper))
        (torus (range ∘ c')) x₁.1 θ y.1),
      Disjoint (Manifold3.circleSet g) W ∧
      (IsTorsionAt E x → IsTorsionAt (withCircles (isDiagramFamily_lower E) hg hgx) x') ∧
      (∀ δ : PointedDegree, IsMoveDegree δ → IsTorsionAt E x →
        δ (withCircles (isDiagramFamily_lower E) hg hgx) x' = δ E x) ∧
      range (range ∘ c') = insert (range c) (range fun i => range (f ∘ g i)) ∧
      (∀ l, IsTwoHandleTriple E'.lower E'.upper c' (E'.w l) 1 ∧
        IsTopIntersectionPoint (range ∘ E'.upper) (range ∘ c') (E'.w l) θ ∧
        HasShiftedIndex (E'.w l) ψ 0 ∧
        (IsTorsionAt E' x₁ → HasTriangleShift (E'.w l) 1 ψ (-1 / 2))) ∧
      SymmetricProductSpace.points x₁.1 =
        HS.orientedBand G (0, 0) ::ₘ (SymmetricProductSpace.points x.1).map f ∧
      SymmetricProductSpace.points y.1 =
        G (π / 2, 0) ::ₘ (SymmetricProductSpace.points x'.1).map f := by
  classical
  have hcf := h.isCarrier
  have : Subsingleton (Fin E'.k) := by rw [h.k_eq']; infer_instance
  set m₀ : Fin E.k := Fin.cast h.k_eq.symm 0
  set m₁ : Fin E'.k := Fin.cast h.k_eq'.symm 0
  have := E.isOfType.compactSpace
  have := E'.isOfType.compactSpace
  have := E'.isOfType.connectedSpace
  have hlP : ∀ i u, E.lower i u ∉ P := fun i u hu =>
    connectedComponentIn_subset _ _ (h.mem_region _ hu m₀) (Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩))
  have huP : ∀ i u, E.upper i u ∉ P := fun i u hu =>
    connectedComponentIn_subset _ _ (h.mem_region _ hu m₀) (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩))
  obtain ⟨κ, hκ, hκr⟩ :=
    exists_numbering h.d_eq hcf E.lower_disjoint hlP h.lower_subset h.range_lower
  obtain ⟨ι, hι, hιr⟩ :=
    exists_numbering h.d_eq hcf E.upper_disjoint huP h.upper_subset h.range_upper
  have hιne : ∀ j, ι (some j) ≠ b := fun j e => by simpa using ι.injective (e.trans hι.symm)
  -- what the bands avoid
  set Q' : Set E'.Surface := G '' {p | |p.2| ≤ 1 / 2} ∪ range c ∪ range E'.w
  have hQ'c : IsClosed Q' :=
    ((isClosed_middle hG.isBand).union (isCompact_range hc.isEmbedding.continuous).isClosed).union
      (finite_range _).isClosed
  set Q : Set E.Surface := W ∪ range E.w ∪ (P ∪ {x | x ∉ P ∧ f x ∈ Q'})
  have hQc : IsClosed Q := by
    refine (hW.union (finite_range E.w).isClosed).union ?_
    rw [← isOpen_compl_iff]
    convert f.isOpen_inter_preimage hQ'c.isOpen_compl using 1
    ext x
    simp only [mem_compl_iff, mem_union, mem_inter_iff, mem_preimage, mem_ofPred_eq, hcf.source_eq]
    tauto
  have hQd : Disjoint (Manifold3.circleSet E.upper) Q := by
    refine disjoint_left.2 fun p hp hpQ => ?_
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hp
    rcases hpQ with (hq | ⟨l, hl⟩) | hq | ⟨-, hq⟩
    · exact disjoint_left.1 hWC hq hp
    · exact (isDiagramFamily_upper E).w_notMem l (mem_iUnion.2 ⟨j, u, hl.symm⟩)
    · exact huP j u hq
    have hmem : f (E.upper j u) ∈ range (E'.upper (ι (some j))) :=
      hιr j ▸ mem_image_of_mem f (mem_range_self u)
    have hoc : f (E.upper j u) ∈ otherCircles E'.upper ∅ b :=
      Or.inr (mem_iUnion₂.2 ⟨_, hιne j, hmem⟩)
    rcases hq with (⟨r, hr, he⟩ | hq) | ⟨l, hl⟩
    · exact hG.notMem r (lt_of_le_of_lt hr (by norm_num)) (he ▸ Or.inr (Or.inr hoc))
    · exact disjoint_left.1 hoff hq (Or.inr (Or.inr hoc))
    · exact (isDiagramFamily_upper E').w_notMem l (mem_iUnion.2 ⟨_, hl.symm ▸ hmem⟩)
  obtain ⟨B, L, φ, hS, hBQ⟩ := exists_radialBands E.lower_isSmoothEmbedding
    E.upper_isSmoothEmbedding E.lower_disjoint E.upper_disjoint (fun i j => E.transverse i j)
    (z := E.w m₀) (fun i hi => (isDiagramFamily_upper E).w_notMem m₀ (mem_iUnion.2 ⟨i, hi⟩))
    hQc hQd
  have hBf : IsBandFamily Q B :=
    ⟨hS.bands.isBand, hS.bands.eq_of_apply_eq, fun i p _ => hBQ i p⟩
  have hBP : ∀ j p, B j p ∉ P := fun j p hp => hBQ j p (Or.inr (Or.inl hp))
  have hB' : IsBandFamily Q' fun j => f ∘ B j :=
    ⟨fun j => hcf.isBand_comp (hS.bands.isBand j) (hBP j), fun i j p q hp hq e =>
      hS.bands.eq_of_apply_eq i j p q hp hq (hcf.injOn (hBP i p) (hBP j q) e),
      fun j p _ hp => hBQ j p (Or.inr (Or.inr ⟨hBP j p, hp⟩))⟩
  have hUr : ∀ j, range (E.upper j) = range fun s => B j (s, 0) := fun j => by
    rw [← hS.bands.range_bandCurve_zero, hS.core]
  have hrad : ∀ j i (p : ℝ × ℝ), |p.2| < 1 →
      (f (B j p) ∈ range (E'.lower (κ (some i))) ↔ p.1 ∈ L j i) := fun j i p hp => by
    rw [hκr,
      hcf.injOn.mem_image_iff (s₁ := range (E.lower i)) (range_subset_iff.2 (hlP i)) (hBP j p),
      (hS.radial j).mem_iff i p hp]
  -- the pushes
  obtain ⟨η, pf, hη0, hη16, hpf, hpf'⟩ := exists_push φ
  have hη : |η| ≤ 1 / 4 := by rw [abs_of_pos hη0]; linarith
  obtain ⟨e, hdet, hpush, hfix, hkeep⟩ := exists_translateDiffeomorph hBf hη hpf hpf'
  obtain ⟨e', -, hpush', hfix', -⟩ := exists_translateDiffeomorph hB' hη hpf hpf'
  -- the translates on the first surface
  set g := bandCurve B (shift η φ)
  have he : ∀ j u, e (g j u) = E.upper j u := fun j u => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [show g j = bandCurve B (shift η φ) j from rfl, hS.translate_exp hη0.le hη16, hpush,
      hS.upper_exp]
  have hgen : E.genus = E.d := by
    have := E.d_add_one
    rw [h.k_eq] at this
    omega
  obtain ⟨-, -, -, hgatt, -, hgac, -, -⟩ := (hS.isTwoHandleTriple (hgen ▸ E.isOfType)
    (isAttachingFamily_of_isDiagramFamily h.k_eq (isDiagramFamily_lower E) m₀)
    (isAttachingFamily_of_isDiagramFamily h.k_eq (isDiagramFamily_upper E) m₀)
    (fun i j u v huv => SmallTranslate.crossingSign_ne_zero (E.transverse i j u v huv))
    hη0 hη16 e he).1
  have hg : IsDiagramFamily E g := isDiagramFamily_of_isAttachingFamily h.k_eq hgatt
  have hgx : CurveFamily.Crosses E.lower g := crosses_of_isTransversePair hgac
  obtain ⟨q, hql, hxq⟩ := x.2.1
  obtain ⟨q', hqu, hxq'⟩ := x.2.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hxq'.trans hxq.symm)
  have hlev : ∀ k, ∃ t, B (σ k) (t, 0) = q k := fun k => by
    have : q k ∈ range (E.upper (σ k)) := (congrFun hσ k).symm ▸ hqu (σ k)
    rw [hUr] at this
    exact this
  choose t ht using hlev
  have htL : ∀ k, t k ∈ L (σ k) k := fun k =>
    ((hS.radial (σ k)).mem_iff k (t k, 0) (by simp)).1 ((ht k).symm ▸ hql k)
  have hlt : ∀ k, |η * Real.sin (t k - φ)| < 1 := fun k =>
    SmallTranslate.abs_height_lt hη0.le hη16 _
  set p : Fin E.d → E.Surface := fun k => B (σ k) (t k, η * Real.sin (t k - φ))
  let x' : (withCircles (isDiagramFamily_lower E) hg hgx).Generator :=
    ⟨SymmetricProductSpace.mk p,
      ⟨p, fun k => ((hS.radial (σ k)).mem_iff k (_, _) (hlt k)).2 (htL k), rfl⟩,
      ⟨p ∘ σ.symm, fun i => by
        show p (σ.symm i) ∈ range (bandCurve B (shift η φ) i)
        rw [hS.range_translate]
        exact ⟨t (σ.symm i), by simp [p]⟩,
        (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun k => by simp⟩⟩⟩
  have hpd : (withCircles (isDiagramFamily_lower E) hg hgx).IsPointedDiffeomorphism E e :=
    ⟨fun q _ => hdet q,
      congrArg range (funext fun i => (range_comp e (E.lower i)).trans
        (hkeep _ (fun j => L j i) fun j p hp => (hS.radial j).mem_iff i p hp)),
      congrArg range (funext fun i => congrArg range (funext (he i))), by
        refine (image_congr fun z hz => hfix z fun i q _ e0 => ?_).trans (image_id _)
        exact hBQ i q (e0 ▸ Or.inl (Or.inr hz))⟩
  have hxp : x.1 = SymmetricProductSpace.mk fun k => e (p (Fin.cast rfl k)) :=
    hxq.symm.trans (congrArg SymmetricProductSpace.mk (funext fun k => by
      show q k = e (B (σ k) (t k, η * Real.sin (t k - φ)))
      rw [hpush, ht]))
  have htor : IsTorsionAt E x → IsTorsionAt _ x' := fun htx =>
    isTorsionAt_of_isPointedDiffeomorphism hpd rfl (x := x') (y := x) (q := p) rfl hxp htx
  -- the third system after the handle
  set u := Function.update E'.upper b c with hu
  set c' : Fin E'.d → Circle → E'.Surface := fun i => e'.symm ∘ u i
  have huemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (u i) := fun i => by
    by_cases hi : i = b
    · subst hi; simpa [hu] using hc
    · simpa [hu, hi] using E'.upper_isSmoothEmbedding i
  have hfixQ : ∀ z ∈ Q', e' z = z := fun z hz =>
    hfix' z fun i r hr e0 => hB'.notMem i r hr (e0 ▸ hz)
  have hcb : c' b = c := funext fun z => by
    show e'.symm (u b z) = c z
    rw [hu, Function.update_self]
    conv_lhs => rw [← hfixQ (c z) (Or.inl (Or.inr (mem_range_self z))), e'.symm_apply_apply]
  have hgraph : ∀ j, range (c' (ι (some j))) =
      range fun s => f (B j (s, η * Real.sin (s - φ))) := fun j => by
    show range (e'.symm ∘ u (ι (some j))) = _
    rw [hu, Function.update_of_ne (hιne j), range_comp, hιr, hUr, ← range_comp f, ← range_comp]
    exact congrArg range (funext fun s =>
      (congrArg e'.symm (hpush' j s).symm).trans (e'.symm_apply_apply _))
  have h₀ : IsTranslateFrame E' a b G c κ ι (fun j => f ∘ B j) L φ η c' :=
    { k_eq := h.k_eq'
      band := hG
      lower_none := hκ
      upper_none := hι
      disjoint := hoff
      fibre := hcG
      bands := hB'
      core := fun j => by rw [hιr, hUr, ← range_comp]; rfl
      radial := hrad
      discrete := fun j i => (hS.radial j).discrete i
      phase := hS.phase
      amplitude := ⟨hη0, by linarith⟩
      isSmoothEmbedding_translate := fun i => (huemb i).diffeomorph_comp e'.symm
      range_last := by rw [hcb]
      graph := hgraph }
  -- it is an attaching family: exchange the new upper circle with `c`
  have hb' := isAttachingFamily_of_isDiagramFamily h.k_eq' (isDiagramFamily_upper E') m₁
  have hbc : range (E'.upper b) ∩ range c = {halfBand G (π / 2, 1 / 2)} :=
    Subset.antisymm (fun z hz => (h₀.upper_of_mem_circle hz.1 hz.2).2)
      (singleton_subset_iff.2 (hcb ▸ h₀.crest_mem))
  have htr : ∀ r v, E'.upper b r = c v →
      ((starRingEnd ℂ) (velocity (E'.upper b) r) * velocity c v).im ≠ 0 := fun r v e0 => by
    have := crosses_of_isTransversePair h₀.isTransversePair_upper b b r v (by rwa [hcb])
    rwa [hcb] at this
  have hW₀ : IsClosed (otherCircles E'.upper ∅ b ∪ range E'.w) :=
    (isClosed_empty.union ((toFinite {j | j ≠ b}).isClosed_biUnion fun j _ =>
      (isCompact_range (E'.upper_isSmoothEmbedding j).isEmbedding.continuous).isClosed)).union
      (finite_range _).isClosed
  obtain ⟨e₀, -, hfix₀, -, -, hswap⟩ := exists_onceSwap (E'.upper_isSmoothEmbedding b) hc hbc htr
    hW₀ ⟨_, Or.inr ⟨m₁, rfl⟩⟩ (disjoint_left.2 fun z hz hz' => by
      rcases hz' with (hz' | hz') | ⟨l, rfl⟩
      · exact hz'
      · obtain ⟨j, hj, hz'⟩ := mem_iUnion₂.1 hz'
        exact disjoint_left.1 (E'.upper_disjoint hj) hz' hz
      · exact (isDiagramFamily_upper E').w_notMem l (mem_iUnion.2 ⟨b, hz⟩))
    (hoff.mono_right (union_subset (subset_union_of_subset_right subset_union_right _)
      subset_union_left))
  have hr₀ : ∀ i, range (e₀ ∘ u i) = range (E'.upper i) := fun i => by
    rw [range_comp]
    by_cases hi : i = b
    · subst hi; rw [hu, Function.update_self, hswap]
    · rw [hu, Function.update_of_ne hi]
      exact (image_congr fun z hz => hfix₀ z
        (Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, hi, hz⟩)))).trans (image_id _)
  have hset : Manifold3.circleSet (fun i => e₀ ∘ u i) = Manifold3.circleSet E'.upper :=
    iUnion_congr hr₀
  have hu₀ : IsAttachingFamily (fun i => e₀ ∘ u i) (E'.w m₁) :=
    ⟨fun i => (huemb i).diffeomorph_comp e₀, fun i j hij => by
      simpa only [Function.onFun, comp_apply, hr₀] using hb'.2.1 hij,
      hset ▸ hb'.2.2.1, hset ▸ hb'.2.2.2⟩
  have hu₁ : IsAttachingFamily u (E'.w m₁) := isAttachingFamily_of_diffeomorph hu₀ huemb e₀
    (fun _ _ => rfl) (hfix₀ _ (Or.inr ⟨m₁, rfl⟩))
  have hs : IsDiagramFamily E' c' := isDiagramFamily_of_isAttachingFamily h.k_eq'
    (isAttachingFamily_of_diffeomorph hu₁ h₀.isSmoothEmbedding_translate e'
      (fun i z => e'.apply_symm_apply (u i z)) (hfixQ _ (Or.inr ⟨m₁, rfl⟩)))
  have hxc : CurveFamily.Crosses E'.lower c' :=
    crosses_of_isTransversePair h₀.isTransversePair_lower
  -- the class
  set X : Fin E'.d → E'.Surface := fun k =>
    (κ.symm k).elim (HS.orientedBand G (0, 0)) fun i => f (q i)
  set Y : Fin E'.d → E'.Surface := fun k =>
    (ι.symm k).elim (halfBand G (π / 2, 1 / 2)) fun j => HS.orientedBand (f ∘ B j) (φ, 0)
  set V : Fin E'.d → E'.Surface := fun k => (κ.symm k).elim (G (π / 2, 0)) fun i => f (p i)
  have hY0 : Y (ι none) = halfBand G (π / 2, 1 / 2) := by simp [Y]
  have hY : ∀ j, Y (ι (some j)) = HS.orientedBand (f ∘ B j) (φ, 0) := fun j => by simp [Y]
  obtain ⟨ψ, hψ⟩ := h₀.exists_class hs m₁ σ htL (X := X) (Y := Y) (V := V)
    (by simp [X, ← hκ]) (fun i => by simp [X, ht]) hY0 hY (by simp [V, ← hκ])
    (fun i => by simp [V, p])
  obtain ⟨hXm, hYm, hVm⟩ := corners_mem_of_triangleClass ψ
  refine ⟨g, hg, hgx, x', c', hs, hxc, ⟨_, hXm⟩, ⟨_, hVm⟩, _, ψ, disjoint_left.2 fun z hz hzW => ?_,
    htor, fun δ hδ htx => (hδ.diffeomorphism
      (withCircles (isDiagramFamily_lower E) hg hgx) E e h.k_eq hpd rfl x' x p rfl hxp
      (htor htx)).symm,
    Subset.antisymm (range_subset_iff.2 fun k => ?_)
      (insert_subset ⟨b, congrArg range hcb⟩ (range_subset_iff.2 fun j => ⟨ι (some j), ?_⟩)),
    fun l => ⟨h₀.isTwoHandleTriple hs l, h₀.isTopIntersectionPoint hs l hY0 hY,
      Subsingleton.elim m₁ l ▸ hψ, fun htx => h₀.hasTriangleShift_neg_half hs htx l hYm ψ⟩,
    ?_, points_mk_numbering κ f p (by simp [V]) fun i => by simp [V]⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    rw [hS.range_translate] at hj
    obtain ⟨s, rfl⟩ := hj
    exact hBQ j _ (Or.inl (Or.inl hzW))
  · obtain ⟨(- | j), rfl⟩ := ι.surjective k
    · exact Or.inl (by show range (c' _) = _; rw [hι, hcb])
    · refine Or.inr ⟨j, ?_⟩
      show range (f ∘ g j) = range (c' _)
      rw [hgraph, range_comp, hS.range_translate, ← range_comp]
      rfl
  · show range (c' _) = range (f ∘ g j)
    rw [hgraph, range_comp, hS.range_translate, ← range_comp]
    rfl
  · rw [← hxq]
    exact points_mk_numbering κ f q (by simp [X]) fun i => by simp [X]

end FloerTheory.AbsoluteGrading

end
