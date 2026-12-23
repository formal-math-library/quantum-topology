/-
Further laws of the relations between trisection diagrams.
-/
import Canon.Lemmas.HandleCalculus.DiagramMoves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# Further laws of the moves on trisection diagrams

* `isIsotopic_trans`: isotopy is transitive.
* `isIsotopic_of_ambient`: colourwise ambient isotopies give an isotopy of diagrams.
* `systemOn_eq_iff_of_isHandleSlide`, `not_isMove_self`: a handle slide changes the system of
  exactly one colour, and no move leads from a diagram to itself.
* `isStabilisation_congr`: stabilisation does not see diffeomorphisms.
* `blocks_meet`: the meetings of the three curves in a block of a stabilising diagram.
* `cycledTorus`, `not_isIsotopic_cycledTorus`: on one torus, permuting the three colours of the
  torus diagram gives a diagram that is not isotopic to it.
-/

open Set Metric Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.DiagramMoves

open Trisection

/-- A handle slide changes the system of exactly one colour. -/
theorem systemOn_eq_iff_of_isHandleSlide {T T' : Diagram} (h : IsHandleSlide T T') :
    ∃ (hs : T'.surface = T.surface) (c : Fin 3),
      ∀ c', T'.systemOn hs c' = T.system c' ↔ c' ≠ c := by
  obtain ⟨hs, c, i, j, P, hij, hoth, -, hinj, hPi, hPj, hdis, hsys⟩ := h
  refine ⟨hs, c, fun c' => ⟨?_, hoth c'⟩⟩
  rintro e rfl
  obtain ⟨h0, h1, h3⟩ := sphere_subset_discWithHoles_two
  have hz : (3 : ℂ) ∈ sphere (0 : ℂ) 3 := by simp
  have hmem : P 3 ∈ T.system c' := e ▸ hsys.symm.subset (Or.inr (mem_image_of_mem P hz))
  obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
  rcases eq_or_ne l i with rfl | hli
  · rw [← hPi] at hl
    have := (hinj.mem_image_iff h0 (h3 hz)).1 hl
    norm_num at this
  rcases eq_or_ne l j with rfl | hlj
  · rw [← hPj] at hl
    have := (hinj.mem_image_iff h1 (h3 hz)).1 hl
    rw [mem_sphere_iff_norm] at this
    norm_num at this
  exact disjoint_left.1 (hdis l hli hlj) (mem_image_of_mem P (h3 hz)) hl

/-- No diagram is a handle slide of itself. -/
theorem not_isHandleSlide_self (T : Diagram) : ¬ IsHandleSlide T T := fun h => by
  obtain ⟨hs, c, hc⟩ := systemOn_eq_iff_of_isHandleSlide h
  exact (hc c).1 rfl rfl

/-- No move leads from a diagram to itself. -/
theorem not_isMove_self (T : Diagram) : ¬ IsMove T T := by
  rintro (h | h | h)
  · exact not_isHandleSlide_self T h
  all_goals have := genus_eq_of_isStabilisation h; omega

/-- Two finite families of pairwise disjoint closed connected sets with the same union are the
same up to the numbering. -/
theorem exists_equiv_of_iUnion_eq {X ι κ : Type*} [TopologicalSpace X] [Finite ι] [Finite κ]
    {A : ι → Set X} {B : κ → Set X} (hA : ∀ i, IsClosed (A i) ∧ IsConnected (A i))
    (hB : ∀ j, IsClosed (B j) ∧ IsConnected (B j)) (hdA : Pairwise (Disjoint on A))
    (hdB : Pairwise (Disjoint on B)) (h : ⋃ i, A i = ⋃ j, B j) :
    ∃ σ : ι ≃ κ, ∀ i, B (σ i) = A i := by
  choose σ hσ using fun i => exists_subset_of_subset_iUnion (fun j => (hB j).1) hdB (hA i).2
    (h ▸ subset_iUnion A i)
  choose τ hτ using fun j => exists_subset_of_subset_iUnion (fun i => (hA i).1) hdA (hB j).2
    (h.symm ▸ subset_iUnion B j)
  have hl : ∀ i, τ (σ i) = i := fun i => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hA i).2.nonempty
    exact disjoint_left.1 (hdA hne) (hτ _ (hσ i hx)) hx
  have hr : ∀ j, σ (τ j) = j := fun j => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hB j).2.nonempty
    exact disjoint_left.1 (hdB hne) (hσ _ (hτ j hx)) hx
  refine ⟨⟨σ, τ, hl, hr⟩, fun i => Subset.antisymm ?_ (hσ i)⟩
  exact (hτ (σ i)).trans_eq (congrArg A (hl i))

/-- Two smooth embeddings of the circle with the same image differ by a diffeomorphism of it. -/
theorem exists_diffeomorph_comp_eq {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {e e' : Circle → S}
    (he : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ e)
    (he' : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ e') (h : range e = range e') :
    ∃ θ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle, ∀ u, e' (θ u) = e u := by
  let κ : Circle ≃ₜ Circle := he.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr h).trans he'.isEmbedding.toHomeomorph.symm)
  have hκ : ∀ u, e' (κ u) = e u := fun u =>
    congrArg Subtype.val (he'.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hκ' : ∀ u, e (κ.symm u) = e' u := fun u => by
    rw [← hκ (κ.symm u), Homeomorph.apply_symm_apply]
  refine ⟨⟨κ.toEquiv, ?_, ?_⟩, hκ⟩
  · refine (ContMDiff.iff_comp_isImmersion he'.isImmersion).2 ⟨κ.continuous, ?_⟩
    exact he.contMDiff.congr hκ
  · refine (ContMDiff.iff_comp_isImmersion he.isImmersion).2 ⟨κ.symm.continuous, ?_⟩
    exact he'.contMDiff.congr hκ'

/-- Two isotopies run one after the other give an isotopy. -/
theorem isIsotopic_trans {T T' T'' : Diagram} (h : IsIsotopic T T') (h' : IsIsotopic T' T'') :
    IsIsotopic T T'' := by
  obtain ⟨⟨S, g, _, k, γ, _, _, _, _⟩, _, _⟩ := T'
  obtain ⟨⟨S', g', _, k', γ', _, _, _, _⟩, _, _⟩ := T''
  obtain ⟨h, F, hFs, hFe, hFd, hF0, hF1⟩ := h
  change S = T.surface at h
  subst h
  obtain ⟨h', G, hGs, hGe, hGd, hG0, hG1⟩ := h'
  change S' = T.surface at h'
  subst h'
  have := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hcl : ∀ e : Circle → T.surface.carrier, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ e →
      IsClosed (range e) ∧ IsConnected (range e) := fun e he =>
    ⟨(isCompact_range he.isEmbedding.continuous).isClosed,
      isConnected_range he.isEmbedding.continuous⟩
  have hσ : ∀ c, ∃ σ : Fin T.genus ≃ Fin g, ∀ i, range (G c (σ i) 0) = range (F c i 1) :=
    fun c => exists_equiv_of_iUnion_eq (fun i => hcl _ (hFe c i 1 h01.2))
      (fun j => hcl _ (hGe c j 0 h01.1)) (hFd c 1 h01.2) (hGd c 0 h01.1)
      ((hF1 c).trans (hG0 c).symm)
  choose σ hσ using hσ
  choose θ hθ using fun c i => exists_diffeomorph_comp_eq (hFe c i 1 h01.2)
    (hGe c (σ c i) 0 h01.1) (hσ c i).symm
  let a : ℝ → ℝ := fun t => Real.smoothTransition (3 * t)
  let b : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2)
  have ha : ∀ t, a t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb : ∀ t, b t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let H : Fin 3 → Fin T.genus → ℝ → Circle → T.surface.carrier := fun c i t u =>
    if t ≤ 1 / 2 then F c i (a t) u else G c (σ c i) (b t) (θ c i u)
  have hleft : ∀ c i t u, t < 2 / 3 → H c i t u = F c i (a t) u := by
    intro c i t u ht
    by_cases h2 : t ≤ 1 / 2
    · exact if_pos h2
    · have ea : a t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have eb : b t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [H, if_neg h2, ea, eb]
      exact hθ c i u
  have hright : ∀ c i t u, 1 / 3 < t → H c i t u = G c (σ c i) (b t) (θ c i u) := by
    intro c i t u ht
    by_cases h2 : t ≤ 1 / 2
    · have ea : a t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have eb : b t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [H, if_pos h2, ea, eb]
      exact (hθ c i u).symm
    · exact if_neg h2
  have hrange : ∀ c i t, range (H c i t) =
      if t ≤ 1 / 2 then range (F c i (a t)) else range (G c (σ c i) (b t)) := by
    intro c i t
    by_cases h2 : t ≤ 1 / 2
    · simp only [H, if_pos h2]
    · simp only [H, if_neg h2]
      exact (θ c i).toEquiv.surjective.range_comp (G c (σ c i) (b t))
  have hline : ∀ p q : ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t => Real.smoothTransition (p * t - q) :=
    fun p q => (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
  refine ⟨rfl, H, fun c i p => ?_, fun c i t _ => ?_, fun c t _ i i' hne => ?_, fun c => ?_,
    fun c => ?_⟩
  · rcases lt_or_ge p.1 (2 / 3) with hp | hp
    · have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ a := by simpa [a] using hline 3 0
      refine (((hFs c i).comp (h1.prodMap contMDiff_id)) p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hp] with q hq
      exact hleft c i q.1 q.2 hq
    · refine (((hGs c (σ c i)).comp ((hline 3 2).prodMap (θ c i).contMDiff)) p
        ).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show (1 : ℝ) / 3 < p.1 by linarith)] with q hq
      exact hright c i q.1 q.2 hq
  · by_cases h2 : t ≤ 1 / 2
    · simpa only [H, if_pos h2] using hFe c i (a t) (ha t)
    · simp only [H, if_neg h2]
      exact (hGe c (σ c i) (b t) (hb t)).comp_diffeomorph (θ c i)
  · show Disjoint (range (H c i t)) (range (H c i' t))
    rw [hrange, hrange]
    split_ifs
    · exact hFd c (a t) (ha t) hne
    · exact hGd c (b t) (hb t) ((σ c).injective.ne hne)
  · simp only [hrange, a, mul_zero, Real.smoothTransition.zero,
      if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hF0 c
  · simp only [hrange, b, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3 * 1 - 2)]
    exact ((σ c).iSup_comp (g := fun j => range (G c j 1))).trans (hG1 c)

/-- Ambient isotopies, one for each colour, give an isotopy of diagrams. -/
theorem isIsotopic_of_ambient {T T' : Diagram} (h : T'.surface = T.surface)
    (Φ : Fin 3 → ℝ → (T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T.surface.carrier))
    (hΦ : ∀ c, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × T.surface.carrier => Φ c p.1 p.2)
    (h0 : ∀ c x, Φ c 0 x = x) (h1 : ∀ c, Φ c 1 '' T.system c = T'.systemOn h c) :
    IsIsotopic T T' := by
  have hs := T.isSmoothEmbedding
  refine ⟨h, fun c i t u => Φ c t (T.curve c i u), fun c i => ?_,
    fun c i t _ => (hs c i).diffeomorph_comp (Φ c t), fun c t _ i j hij => ?_, fun c => ?_,
    fun c => ?_⟩
  · exact (hΦ c).comp (contMDiff_fst.prodMk ((hs c i).contMDiff.comp contMDiff_snd))
  · show Disjoint (range fun u => Φ c t (T.curve c i u)) (range fun u => Φ c t (T.curve c j u))
    rw [range_comp' (Φ c t), range_comp' (Φ c t)]
    exact (disjoint_image_iff (Φ c t).injective).2 (T.disjoint c hij)
  · simp [Diagram.system, h0]
  · rw [← h1 c]
    simp only [Diagram.system, image_iUnion, ← range_comp']

/-- In a block of a stabilising diagram the two parallel curves do not meet, and the third curve
meets each of them in one point; curves of two blocks do not meet. -/
theorem blocks_meet {T : Diagram} (h : IsStandardStabilising T) :
    ∃ e : Fin 3 → (Fin 3 ≃ Fin T.genus),
      (∀ b b' c c', b ≠ b' →
        Disjoint (range (T.curve c (e c b))) (range (T.curve c' (e c' b')))) ∧
      ∀ b, Disjoint (range (T.curve (b + 1) (e (b + 1) b)))
          (range (T.curve (b + 2) (e (b + 2) b))) ∧
        ∀ d, d ≠ b → ∃! x, x ∈ range (T.curve b (e b b)) ∩ range (T.curve d (e d b)) := by
  obtain ⟨-, e, hd, hA⟩ := h
  refine ⟨e, hd, fun b => ?_⟩
  obtain ⟨A, -, hinj, h0, h1, hb, -⟩ := hA b
  have hmem : ∀ (u : Circle) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      (u, s) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun u s hs => ⟨trivial, hs⟩
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, fun d hdb => ?_⟩
  · rw [← h0, ← h1]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    simpa using congrArg Prod.snd (hinj (hmem v m1) (hmem u m0) hv)
  · have key : ∀ s ∈ Icc (0 : ℝ) 1,
        ∃! x, x ∈ range (T.curve b (e b b)) ∩ range fun u : Circle => A (u, s) := by
      intro s hs
      refine ⟨A (1, s), ⟨(hb.symm.subset (mem_image_of_mem A (mk_mem_prod rfl hs))).2,
        mem_range_self _⟩, ?_⟩
      rintro _ ⟨hx, u, rfl⟩
      obtain ⟨⟨v, r⟩, ⟨rfl : v = 1, hr⟩, hv⟩ :=
        hb.subset ⟨mem_image_of_mem A (hmem u hs), hx⟩
      have e := hinj (hmem 1 hr) (hmem u hs) hv
      simp only [Prod.mk.injEq] at e
      rw [← e.1]
    have hd' : d = b + 1 ∨ d = b + 2 :=
      (by decide : ∀ b d : Fin 3, d ≠ b → d = b + 1 ∨ d = b + 2) b d hdb
    rcases hd' with rfl | rfl
    · exact h0 ▸ key 0 m0
    · exact h1 ▸ key 1 m1

/-- Being a stabilisation is unchanged when either diagram is replaced by a diffeomorphic one. -/
theorem isStabilisation_congr {T T₁ T' T₁' : Diagram} (h : IsStabilisation T T')
    (hT : IsDiffeomorphic T T₁) (hT' : IsDiffeomorphic T' T₁') : IsStabilisation T₁ T₁' := by
  obtain ⟨φ, hφ, hφs⟩ := hT
  obtain ⟨ψ, hψ, hψs⟩ := hT'
  obtain ⟨T₀, e, e₀, f, f₀, hT₀, he, hel, he₀, hel₀, hde, hde₀, hf, hf₀, hp, hp₀, hi, hi₀, hcov,
    hg, hov, hsys⟩ := h
  have hU : ∀ {x}, x ∉ (φ ∘ e) '' closedBall 0 (1 / 2) ↔
      φ.symm x ∉ e '' closedBall 0 (1 / 2) := fun {x} => by
    rw [image_comp, not_iff_not]
    conv_lhs => rw [← φ.apply_symm_apply x]
    exact φ.injective.mem_set_image
  have hset : ((φ ∘ e) '' closedBall 0 (1 / 2))ᶜ = φ '' (e '' closedBall 0 (1 / 2))ᶜ := by
    rw [image_comp]
    exact (image_compl_eq (f := ⇑φ) φ.bijective).symm
  refine ⟨T₀, φ ∘ e, e₀, fun x => ψ (f (φ.symm x)), fun y => ψ (f₀ y), hT₀,
    φ.toHomeomorph.isOpenEmbedding.comp he,
    fun z => IsLocalDiffeomorphAt.comp (𝓡 2) _ (hel z) (φ.isLocalDiffeomorph _), he₀, hel₀,
    fun c => ?_, hde₀, ?_, ?_, fun x hx => ?_, fun y hy => ?_, fun x hx y hy hxy => ?_,
    fun x hx y hy hxy => hi₀ hx hy (ψ.injective hxy), ?_, fun z h1 h2 => ?_,
    fun x hx y hy hxy => ?_, fun c => ?_⟩
  · rw [← hφs c, image_comp]
    exact (disjoint_image_iff φ.injective).2 (hde c)
  · exact fun x => IsLocalDiffeomorphAt.comp (𝓡 2) _
      (IsLocalDiffeomorphAt.comp (𝓡 2) _ (φ.symm.isLocalDiffeomorph (x : T₁.surface.carrier))
        (hf ⟨_, hU.1 x.2⟩)) (ψ.isLocalDiffeomorph _)
  · exact fun y => IsLocalDiffeomorphAt.comp (𝓡 2) _ (hf₀ y) (ψ.isLocalDiffeomorph _)
  · have hd := (hf ⟨_, hU.1 hx⟩).contMDiffAt.mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.comp (hψ _)
      (Manifold.Orientation.PreservesAt.comp (hp _ (hU.1 hx)) (hφ.diffeomorph_symm x) hd
        (φ.symm.mdifferentiable (by simp) _))
      (ψ.mdifferentiable (by simp) _) (hd.comp x (φ.symm.mdifferentiable (by simp) _))
  · exact Manifold.Orientation.PreservesAt.comp (hψ _) (hp₀ y hy)
      (ψ.mdifferentiable (by simp) _) ((hf₀ ⟨y, hy⟩).contMDiffAt.mdifferentiableAt (by simp))
  · exact φ.symm.injective (hi (hU.1 hx) (hU.1 hy) (ψ.injective hxy))
  · have h' := congrArg (image ψ) hcov
    rw [image_univ_of_surjective (f := ⇑ψ) ψ.surjective, image_union] at h'
    simpa only [hset, image_image, Diffeomorph.symm_apply_apply] using h'
  · simp [hg z h1 h2]
  · obtain ⟨z, h1, h2, h3, h4⟩ := hov _ (hU.1 hx) y hy (ψ.injective hxy)
    exact ⟨z, h1, h2, by simp [h3], h4⟩
  · rw [← hψs c, hsys c, image_union, ← hφs c]
    simp only [image_image, Diffeomorph.symm_apply_apply]

/-- The colours of a diagram, renumbered cyclically, form a diagram. -/
def cycled (T : Diagram) : Diagram :=
  .ofCurves T.surface (k := fun c => T.k (c + 1)) (γ := fun c => T.curve (c + 1))
    { isSmoothEmbedding := fun c i => T.isSmoothEmbedding (c + 1) i
      transverse := fun c c' hc =>
        T.transverse (c + 1) (c' + 1) fun e => hc (add_right_cancel e)
      noTriple := fun i j l => disjoint_left.2 fun _ hx hl =>
        disjoint_left.1 (T.noTriple l i j)
          ⟨hl, hx.1⟩ hx.2
      heegaard := fun c => T.isTrisectionDiagram (c + 1) }

/-- The torus diagram with its colours renumbered cyclically. -/
def cycledTorus : Diagram :=
  cycled TorusDiagram.diagram

/-- A loop in the circle that moves continuously from a constant one is not injective. -/
theorem not_injective_of_homotopic_const {H : ℝ → Circle → Circle}
    (hH : Continuous fun p : ℝ × Circle => H p.1 p.2) (h0 : ∀ u v, H 0 u = H 0 v) :
    ¬ Injective (H 1) := by
  let G : C(ℝ × ℝ, Circle) := ⟨fun p => H p.1 (Circle.exp p.2),
    hH.comp (continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd))⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective (G (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G (0, 0) s hs
  replace hL : ∀ p, Circle.exp (L p) = G p := congrFun hL
  have hpi := Real.two_pi_pos
  have hdisc : ∀ {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (k : C(X, ℝ)) (x y : X),
      (∀ z, Circle.exp (k z) = Circle.exp (k x)) → k y = k x := by
    intro X _ _ k x y hk
    exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq k.continuous continuous_const
      (funext hk) x rfl) y
  have hconst : ∀ θ, L (0, θ) = L (0, 0) := fun θ =>
    hdisc ⟨fun θ => L (0, θ), by fun_prop⟩ 0 θ fun z => by
      show Circle.exp (L (0, z)) = Circle.exp (L (0, 0))
      rw [hL, hL]
      exact h0 _ _
  have hper : ∀ θ, L (1, θ + 2 * π) = L (1, θ) := by
    have hk := fun p => hdisc ⟨fun p : ℝ × ℝ => L (p.1, p.2 + 2 * π) - L p, by fun_prop⟩ (0, 0) p
      fun z => by
        show Circle.exp (L (z.1, z.2 + 2 * π) - L z) =
          Circle.exp (L (0, 0 + 2 * π) - L (0, 0))
        simp only [Circle.exp_sub, hL]
        simp [G, Circle.exp_add]
    intro θ
    have := hk (1, θ)
    simp only [ContinuousMap.coe_mk, hconst (0 + 2 * π), sub_self] at this
    exact sub_eq_zero.1 this
  intro hinj
  have hz : (0 : ℝ) ∈ (fun θ => L (1, θ + π) - L (1, θ)) '' uIcc 0 π := by
    refine intermediate_value_uIcc (by fun_prop) ?_
    have hp : L (1, π + π) = L (1, 0) := by
      rw [show π + π = 0 + 2 * π by ring, hper]
    simp only [zero_add, hp]
    rcases le_total (L (1, π) - L (1, 0)) 0 with h | h
    · exact mem_uIcc.2 (.inl ⟨h, sub_nonneg.2 (sub_nonpos.1 h)⟩)
    · exact mem_uIcc.2 (.inr ⟨sub_nonpos.2 (sub_nonneg.1 h), h⟩)
  obtain ⟨θ, -, hθ⟩ := hz
  have heq : Circle.exp (θ + π) = Circle.exp θ := hinj (by
    show G (1, θ + π) = G (1, θ)
    rw [← hL, ← hL, sub_eq_zero.1 hθ])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 heq
  have h2 : π * (1 - 2 * (m : ℝ)) = 0 := by linarith
  have h3 : (2 * m : ℤ) = 1 := by
    have := (mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero
    exact_mod_cast (by linarith : (2 * m : ℝ) = 1)
  omega

/-- On the torus, the diagram and its cyclic renumbering are not isotopic: the first curve would
turn from a parallel into a meridian. -/
theorem not_isIsotopic_cycledTorus :
    cycledTorus.surface = TorusDiagram.diagram.surface ∧
      ¬ IsIsotopic TorusDiagram.diagram cycledTorus := by
  refine ⟨rfl, ?_⟩
  rintro ⟨h, F, hs, he, -, h0, h1⟩
  change ∀ c, _ = cycledTorus.system c at h1
  let i : Fin TorusDiagram.diagram.genus := (0 : Fin 1)
  let p : ℝ → Circle → Circle := fun t u => (TorusCurves.coord (F 0 i t u)).2
  have hc : Continuous fun q : ℝ × Circle => p q.1 q.2 :=
    continuous_snd.comp (TorusCurves.continuous_coord.comp (hs 0 i).continuous)
  have hp0 : ∀ u, p 0 u = 1 := fun u => by
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 ((h0 0).subset (mem_iUnion.2 ⟨i, mem_range_self u⟩))
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    change TorusCurves.curves TorusCurves.Shear.id π 0 j (Circle.exp t) = _ at hv
    simp only [p, ← hv]
    erw [TorusCurves.curves_exp, TorusCurves.coord_proj]
    simp [TorusCurves.path, TorusCurves.angles, TorusCurves.Shear.id]
  refine not_injective_of_homotopic_const hc (fun u v => (hp0 u).trans (hp0 v).symm) ?_
  intro u v huv
  have hq : ∀ w, (TorusCurves.coord (F 0 i 1 w)).1 = 1 := fun w => by
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 ((h1 0).subset (mem_iUnion.2 ⟨i, mem_range_self w⟩))
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    change TorusCurves.curves TorusCurves.Shear.id π 1 j (Circle.exp t) = _ at hv
    rw [← hv]
    erw [TorusCurves.curves_exp, TorusCurves.coord_proj]
    simp [TorusCurves.path, TorusCurves.angles, TorusCurves.Shear.id]
  exact (he 0 i 1 ⟨zero_le_one, le_rfl⟩).isEmbedding.injective
    (TorusCurves.coord_bijective.1 (Prod.ext ((hq u).trans (hq v).symm) huv))

end HandleCalculus.DiagramMoves
