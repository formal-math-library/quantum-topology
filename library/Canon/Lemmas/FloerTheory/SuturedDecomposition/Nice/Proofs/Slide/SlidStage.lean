/-
A stage with one circle slid over another at a site.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Handleslide
import Canon.Bridge.Proofs.Sutured.Nice.Finger
import Canon.Bridge.Proofs.Sutured.Nice.MoveIsotopy
import Canon.Bridge.Proofs.Sutured.Nice.Swept.DiagramSlide
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.Proofs.Slide.Pullback

/-!
# A handleslide of a stage

At a site in the surface of a stage, off the completed edges of one family, one circle of that
family is slid over another by an isotopy and a handleslide, both carried out on the diagram
with the decomposing surface moved by preserving isotopies: there is a stage in the same frame
with the slid circles.

## Main results

* `FarFloer.Sutured.exists_slid_stage`.
-/

noncomputable section

open Set Function Topology
open Sutured Sutured.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open HeegaardFloer.CurveFamily (Crosses IsCurveFamily)
open scoped Manifold ContDiff

namespace FarFloer.Sutured

/-- A curve family with one curve replaced by an embedded circle that misses the others. -/
theorem isCurveFamily_update {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {d : ℕ} {a : Fin d → Circle → X} (ha : IsCurveFamily a) {k : Fin d} {f : Circle → X}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f)
    (hdisj : ∀ l, l ≠ k → Disjoint (range (a l)) (range f)) : IsCurveFamily (update a k f) := by
  have h1 : IsCurveFamily fun _ : Fin 1 => f :=
    FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hf)
      fun i j hij => absurd (Subsingleton.elim i j) hij
  refine ⟨fun l => ?_, fun i j hij => ?_, fun l => ?_, fun l => ?_⟩
  · rcases eq_or_ne l k with rfl | hl
    · rw [update_self]; exact h1.injective 0
    · rw [update_of_ne hl]; exact ha.injective l
  · show Disjoint (range (update a k f i)) (range (update a k f j))
    rcases eq_or_ne i k with rfl | hi
    · rw [update_self, update_of_ne hij.symm]; exact (hdisj j hij.symm).symm
    rcases eq_or_ne j k with rfl | hj
    · rw [update_self, update_of_ne hi]; exact hdisj i hi
    · rw [update_of_ne hi, update_of_ne hj]; exact ha.disjoint hij
  · rcases eq_or_ne l k with rfl | hl
    · rw [update_self]; exact h1.contMDiff 0
    · rw [update_of_ne hl]; exact ha.contMDiff l
  · rcases eq_or_ne l k with rfl | hl
    · rw [update_self]; exact h1.velocity_ne_zero 0
    · rw [update_of_ne hl]; exact ha.velocity_ne_zero l

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

variable {s : Stage F Q} {c : Bool} {k : ℕ}
  {H : CurveSystem F.Closed (s.diagram.size + F.num) k}
  {o' : Canon.ManifoldOrientation (𝓡 2) F.Closed}

/-- **A stage with one circle slid at a site.** -/
theorem exists_slid_stage (hQ : IsMoveInvariant Q) (hγ : γ.IsBalanced) (G : H.CurveFrame o')
    (hcirc : ∀ a i, H.circle a i = range (s.fine.curve (Bool.xor a c) i)) (site : H.SlideSite o')
    {i₀ j₀ : Fin s.diagram.size} (hsrc : site.src = Fin.castAdd F.num i₀)
    (hover : site.over = Fin.castAdd F.num j₀)
    (hsub : site.map '' bridgeDomain site.width ⊆ F.surface \ s.addedUnion c) :
    ∃ (s' : Stage F Q)
      (ρ : Bool → Fin (s.diagram.size + F.num) ≃ Fin (s'.diagram.size + F.num)),
      ∀ a i, site.slidSystem.circle a i = range (s'.fine.curve (Bool.xor a c) (ρ a i)) := by
  classical
  have hβ : ∀ l, H.beta l = range (s.fine.curve c l) := fun l => by
    have := hcirc false l
    rwa [Bool.false_xor] at this
  have hα : ∀ l, H.alpha l = range (s.fine.curve (!c) l) := fun l => by
    have := hcirc true l
    rwa [Bool.true_xor] at this
  have hd : Pairwise (Disjoint on H.beta) := G.disjoint false
  have hsrc' : ∀ l : Fin F.num, Fin.natAdd s.diagram.size l ≠ site.src := fun l e => by
    have := congrArg Fin.val (e.trans hsrc)
    simp at this
    omega
  -- the circle slid goes to its parallel
  obtain ⟨δ, hδ, -, L, Φ, hL, hLsite, -, himg, hT⟩ :=
    exists_parallelPush site G.isTransverse hd
  have hLO := hLsite.trans hsub
  have hLA : ∀ l, Disjoint L (range (F.added c l)) := fun l => Set.disjoint_left.2
    fun z hz hl => (hLO hz).2 (mem_iUnion.2 ⟨l, hl⟩)
  have hpush : ∀ l, range (Φ.map 1 ∘ s.fine.curve c l) = (site.parallelSystem δ).beta l :=
    fun l => by rw [range_comp, ← hβ, himg]
  have hcr : Crosses (fun l => Φ.map 1 ∘ s.fine.curve c l) (s.fine.curve (!c)) :=
    crosses_of_isTransverse hT (isCurveFamily_comp (s.fine.isCurveFamily c) (Φ.map 1))
      (s.fine.isCurveFamily (!c)) (fun l => by rw [hpush]; exact subset_iUnion _ l)
      (fun l => by
        rw [← hα]
        exact subset_iUnion (fun i => (site.parallelSystem δ).alpha i) l)
  obtain ⟨s₁, hsz, hother, hmoved⟩ :=
    s.exists_isotopy hQ c hL (hLO.trans sdiff_subset) hLA Φ hcr
  let e₁ : Fin (s₁.diagram.size + F.num) ≃ Fin (s.diagram.size + F.num) :=
    finCongr (by rw [hsz])
  have he₁ : ∀ l, e₁ (Fin.castAdd F.num l) = Fin.castAdd F.num (Fin.cast hsz l) :=
    fun l => Fin.ext rfl
  have he₁' : ∀ l, e₁ (Fin.natAdd s₁.diagram.size l) = Fin.natAdd s.diagram.size l :=
    fun l => Fin.ext (by simp [e₁])
  have hα₁ : ∀ l, range (s₁.fine.curve (!c) l) = H.alpha (e₁ l) := fun l => by
    induction l using Fin.addCases with
    | left l => rw [he₁, hother, hα]
    | right l => rw [he₁', s₁.range_natAdd, hα, s.range_natAdd]
  have hnat : ∀ l, range (F.added c l) = site.slidSystem.beta (Fin.natAdd s.diagram.size l) :=
    fun l => by
      simp only [SlideSite.slidSystem, beta_triple, update_of_ne (hsrc' l)]
      rw [hβ, s.range_natAdd]
  have hmoved' : ∀ l, range (s₁.fine.curve c (Fin.castAdd F.num l)) =
      (site.parallelSystem δ).beta (Fin.castAdd F.num (Fin.cast hsz l)) := fun l => by
    rw [hmoved, ← range_comp, hpush]
  -- the circles after the slide and the pants
  have hslid : ∀ l, ∃ f : Circle → F.Closed, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ f ∧
      range f = site.slidSystem.beta (Fin.castAdd F.num (Fin.cast hsz l)) := fun l => by
    rcases eq_or_ne (Fin.cast hsz l) i₀ with rfl | hl
    · obtain ⟨f, hf, hfγ⟩ := site.slidCurve.exists_isSmoothEmbedding_circle o'
      refine ⟨f, isSmoothEmbedding_complex hf, ?_⟩
      rw [← hsrc]
      simp only [SlideSite.slidSystem, beta_triple, update_self]
      refine Subset.antisymm ?_ (range_subset_iff.2 fun u => ⟨_, hfγ u⟩)
      rintro _ ⟨z, rfl⟩
      obtain ⟨u, rfl⟩ := Circle.exp_surjective z
      refine ⟨u / (2 * Real.pi), (hfγ _).symm.trans ?_⟩
      rw [mul_div_cancel₀ u Real.two_pi_pos.ne']
    · refine ⟨_, isSmoothEmbedding_fine s c (Fin.cast hsz l), ?_⟩
      rw [← hβ]
      simp only [SlideSite.slidSystem, beta_triple]
      rw [update_of_ne]
      exact fun e => hl ((Fin.castAdd_injective _ _) (e.trans hsrc))
  choose g hg hgr using hslid
  have hρ : Injective fun l : Fin s₁.diagram.size => Fin.castAdd F.num (Fin.cast hsz l) :=
    (Fin.castAdd_injective _ _).comp (Fin.cast_injective _)
  obtain ⟨σ, i, j, hij, heq, U, P, hU, hKU, hPinj, hPs, hPd, hPA, hPdis, hPbd⟩ :=
    isSmoothHandleslide_of_site site hd hδ (fun l => isSmoothEmbedding_fine s₁ c l) hg hρ
      (i := Fin.cast hsz.symm j₀) (j := Fin.cast hsz.symm i₀)
      (by rw [hover]; exact Fin.ext rfl) (by rw [hsrc]; exact Fin.ext rfl) hmoved' hgr
      (A := (F.surface \ s.addedUnion c)ᶜ)
      (disjoint_compl_right.mono_left ((image_mono site.pants_subset_bridgeDomain).trans hsub))
  rw [Set.disjoint_compl_right_iff_subset] at hPA
  have : Nonempty s₁.diagram.Surface := ⟨family s₁.diagram c j 1⟩
  obtain ⟨U', P', hU', hKU', hinj', hPs', hPd', himgP⟩ :=
    exists_pullback_map s₁ hU hKU hPinj hPs hPd (hPA.trans sdiff_subset)
  have hsphere : ∀ {z : ℂ} {r : ℝ}, (z = 0 ∧ r = 3 ∨ z = 0 ∧ r = 1 / 4 ∨ z = 1 ∧ r = 1 / 4) →
      Metric.sphere z r ⊆ Manifold3.discWithHoles 2 := by
    intro z r h x hx
    rw [mem_sphere_iff_norm] at hx
    refine FloerAnalysis.mem_discWithHoles_two.2 ?_
    have h1 := norm_sub_norm_le x 1
    have h2 := norm_sub_norm_le (1 : ℂ) x
    rw [norm_sub_rev] at h2
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hx h1 h2 <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨f, hf, hfι⟩ := exists_pullback_circle s₁ (hg (σ j)) (by
    have h1 : range (g (σ j)) ∈ ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4),
        P '' Metric.sphere 1 (1 / 4)} : Set (Set F.Closed)) := by rw [hPbd]; simp
    refine (?_ : range (g (σ j)) ⊆ P '' Manifold3.discWithHoles 2).trans
      (hPA.trans sdiff_subset)
    rcases h1 with h1 | h1 | (h1 : _ = _) <;> rw [h1] <;> refine image_mono (hsphere ?_)
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)])
  have hrf : s₁.inclusion '' range f = range (g (σ j)) := by
    rw [← range_comp]
    exact congrArg range (funext hfι)
  have hfam : ∀ b l, s₁.inclusion '' range (family s₁.diagram b l) =
      range (s₁.fine.curve b (Fin.castAdd F.num l)) := fun b l => by
    rw [← range_comp]
    exact congrArg range (funext fun u => (s₁.fine_family b l u).symm)
  -- the new family
  let new := update (s₁.fine.curve c) (Fin.castAdd F.num j) (g (σ j))
  let e : Fin (s₁.diagram.size + F.num) ≃ Fin (s.diagram.size + F.num) :=
    (finSumFinEquiv.symm.trans ((σ.trans (finCongr hsz)).sumCongr (Equiv.refl _))).trans
      finSumFinEquiv
  have hnewr : ∀ l, range (new l) = site.slidSystem.beta (e l) := fun l => by
    induction l using Fin.addCases with
    | left l =>
      have hel : e (Fin.castAdd F.num l) = Fin.castAdd F.num (Fin.cast hsz (σ l)) := by simp [e]
      rw [hel, ← hgr]
      rcases eq_or_ne l j with rfl | hl
      · simp [new]
      · simp only [new]
        rw [update_of_ne fun e => hl (Fin.castAdd_injective _ _ e), heq l hl]
    | right l =>
      have hel : e (Fin.natAdd s₁.diagram.size l) = Fin.natAdd s.diagram.size l := by simp [e]
      have hne : Fin.natAdd s₁.diagram.size l ≠ Fin.castAdd F.num j := fun h => by
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [new, update_of_ne hne]
      rw [hel, ← hnat, s₁.range_natAdd]
  have hslidd := site.pairwise_disjoint_slidSystem hd
  have hnew : IsCurveFamily new := isCurveFamily_update (s₁.fine.isCurveFamily c) (hg (σ j))
    fun l hl => by
      have h1 := hslidd (e.injective.ne hl)
      rwa [Function.onFun, ← hnewr, ← hnewr, show new l = _ from update_of_ne hl _ _,
        show new (Fin.castAdd F.num j) = _ from update_self ..] at h1
  have hT' := site.isTransverse_slidSystem G.isTransverse (G.isCompact_circle true)
    (G.isCompact_circle false) hd
  have hcrF : Crosses new (s₁.fine.curve (!c)) :=
    crosses_of_isTransverse hT' hnew (s₁.fine.isCurveFamily (!c))
      (fun l => by rw [hnewr]; exact subset_iUnion _ (e l))
      (fun l => by rw [hα₁]; exact subset_iUnion (fun i => site.slidSystem.alpha i) (e₁ l))
  have hnewι : ∀ l u, new (Fin.castAdd F.num l) u =
      s₁.inclusion (update (family s₁.diagram c) j f l u) := fun l u => by
    rcases eq_or_ne l j with rfl | hl
    · simp [new, hfι]
    · simp only [new, update_of_ne hl]
      rw [update_of_ne fun e => hl (Fin.castAdd_injective _ _ e), s₁.fine_family]
  have hcrD : Crosses (update (family s₁.diagram c) j f) (family s₁.diagram (!c)) := by
    refine crosses_of_crosses_comp (φ := s₁.inclusion) (fun l => ?_)
      (fun l => s₁.contMDiff_diagram_circle (!c) l)
      (s₁.contMDiff_inclusion.mdifferentiable (by simp)) ?_
    · rcases eq_or_ne l j with rfl | hl
      · rw [update_self]
        exact ContMDiff.of_le (hf.contMDiff.comp contMDiff_circleExp)
          (by simp : (1 : ℕ∞ω) ≤ ∞)
      · rw [update_of_ne hl]
        exact s₁.contMDiff_diagram_circle c l
    intro a b u v huv
    have h1 : (s₁.inclusion ∘ update (family s₁.diagram c) j f a) =
        new (Fin.castAdd F.num a) := funext fun x => (hnewι a x).symm
    have h2 : (s₁.inclusion ∘ family s₁.diagram (!c) b) =
        s₁.fine.curve (!c) (Fin.castAdd F.num b) := funext fun x => (s₁.fine_family _ _ _).symm
    simp only [h1, h2] at huv ⊢
    exact hcrF _ _ u v huv
  -- the slide on the diagram
  have hedge : s₁.inclusion '' avoidedEdge s₁.cut c = F.surface ∩ s.addedUnion c := by
    cases c
    exacts [s₁.image_edgeB, s₁.image_edgeA]
  obtain ⟨m, G₀, h, hG₀, hadapted, hmc, hmn⟩ := exists_slid_adapted hγ s₁.adapted c hij hf hU'
    hKU' hinj' hPs' hPd' (by
      refine Disjoint.of_image (f := s₁.inclusion) ?_
      rw [himgP _ hKU', hedge]
      exact Set.disjoint_left.2 fun z hz hz' => (hPA hz).2 hz'.2)
    (fun l hli hlj => by
      refine Disjoint.of_image (f := s₁.inclusion) ?_
      rw [himgP _ hKU', hfam]
      exact hPdis l hli hlj)
    (by
      refine (image_injective.2 s₁.injective).image_injective ?_
      simp only [image_insert_eq, image_singleton, hfam, hrf]
      rw [himgP _ ((hsphere (Or.inl ⟨rfl, rfl⟩)).trans hKU'),
        himgP _ ((hsphere (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans hKU'),
        himgP _ ((hsphere (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans hKU')]
      exact hPbd) hcrD
  let curve : Bool → Fin (s₁.diagram.size + F.num) → Circle → F.Closed := fun b =>
    if b = c then new else s₁.fine.curve b
  have hfam' : ∀ b l u, curve b (Fin.castAdd F.num l) u = s₁.inclusion (m.circles b l u) :=
    fun b l u => by
      by_cases hb : b = c
      · subst hb
        simp only [curve, if_pos rfl, hmc]
        exact hnewι l u
      · obtain rfl : b = !c := (Bool.eq_not_iff).2 hb
        simp only [curve, if_neg hb, hmn, s₁.fine_family]
  let s₂ : Stage F Q :=
    { diagram := m.diagram
      cut := s₁.cut
      decomposing := s₁.decomposing.withTube _ h
      adapted := hadapted
      keeps := hQ G₀ hG₀ _ _ h (fun p => rfl) s₁.keeps
      inclusion := s₁.inclusion
      injective := s₁.injective
      isLocalDiffeomorph := s₁.isLocalDiffeomorph
      range_inclusion := s₁.range_inclusion
      embedding_inclusion := s₁.embedding_inclusion
      closure_region := s₁.closure_region
      image_edgeA := s₁.image_edgeA
      image_edgeB := s₁.image_edgeB
      fine :=
        { curve := curve
          isCurveFamily := fun b => by
            by_cases hb : b = c
            · simp only [curve, if_pos hb]
              exact hnew
            · simp only [curve, if_neg hb]
              exact s₁.fine.isCurveFamily b
          crosses := by
            cases c
            · simpa [curve] using hcrF
            · simpa [curve] using crosses_symm hcrF }
      fine_lower := fun l u => hfam' false l u
      fine_upper := fun l u => hfam' true l u
      fine_added := fun b l => by
        show curve b (Fin.natAdd s₁.diagram.size l) = F.added b l
        by_cases hb : b = c
        · subst hb
          simp only [curve, if_pos rfl, new]
          rw [update_of_ne fun h => ?_, s₁.fine_added]
          have := congrArg Fin.val h
          simp at this
          omega
        · simp only [curve, if_neg hb, s₁.fine_added] }
  refine ⟨s₂, fun a => bif a then e₁.symm else e.symm, fun a l => ?_⟩
  cases a
  · show site.slidSystem.beta l = range (curve (Bool.xor false c) (e.symm l))
    simp only [curve, Bool.false_xor, if_pos rfl, hnewr, Equiv.apply_symm_apply]
  · show H.alpha l = range (curve (Bool.xor true c) (e₁.symm l))
    simp only [curve, Bool.true_xor, if_neg (Bool.not_ne_self c), hα₁, Equiv.apply_symm_apply]

end FarFloer.Sutured

end
