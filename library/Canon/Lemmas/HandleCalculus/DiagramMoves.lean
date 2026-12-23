/-
Laws and examples of the relations between trisection diagrams.
-/
import Canon.Lemmas.HandleCalculus.DiagramExamples
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.SphereNeg
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Trisection.Moves
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Laws and examples of the relations between trisection diagrams

* `isIsotopic_refl`, `isIsotopic_symm`: isotopy is reflexive and symmetric.
* `genus_eq_of_isIsotopic`, `genus_eq_of_isHandleSlide`, `genus_eq_of_isStabilisation`: the
  effect of the relations on the genus.
* `isDiffeomorphic_isIsotopic_shifted`, `isDiffeomorphic_sphereMirror`, `isIsotopic_movedTorus`:
  examples.
-/

open Set Metric Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.DiagramMoves

open Trisection

/-- In a family of pairwise disjoint closed sets a connected subset of the union lies in one
member. -/
theorem exists_subset_of_subset_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {B : ι → Set X} (hB : ∀ j, IsClosed (B j)) (hd : Pairwise (Disjoint on B)) {s : Set X}
    (hs : IsConnected s) (h : s ⊆ ⋃ j, B j) : ∃ j, s ⊆ B j := by
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h hx)
  refine ⟨j, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨k, hk⟩ := mem_iUnion.1 (h hy)
  have hcov : s ⊆ B j ∪ ⋃ (l) (_ : l ≠ j), B l := fun z hz => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h hz)
    by_cases hlj : l = j
    · exact .inl (hlj ▸ hl)
    · exact .inr (mem_iUnion₂.2 ⟨l, hlj, hl⟩)
  obtain ⟨z, -, hzj, hz⟩ := isPreconnected_closed_iff.1 hs.isPreconnected _ _ (hB j)
    (isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => hB l) hcov
    ⟨x, hx, hj⟩ ⟨y, hy, mem_iUnion₂.2 ⟨k, fun e => hne (e ▸ hk), hk⟩⟩
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz
  exact disjoint_left.1 (hd hl) hzl hzj

/-- Two finite families of pairwise disjoint closed connected sets with the same union have as
many members. -/
theorem card_eq_of_iUnion_eq {X ι κ : Type*} [TopologicalSpace X] [Fintype ι] [Fintype κ]
    {A : ι → Set X} {B : κ → Set X} (hA : ∀ i, IsClosed (A i) ∧ IsConnected (A i))
    (hB : ∀ j, IsClosed (B j) ∧ IsConnected (B j)) (hdA : Pairwise (Disjoint on A))
    (hdB : Pairwise (Disjoint on B)) (h : ⋃ i, A i = ⋃ j, B j) :
    Fintype.card ι = Fintype.card κ := by
  choose σ hσ using fun i => exists_subset_of_subset_iUnion (fun j => (hB j).1) hdB (hA i).2
    (h ▸ subset_iUnion A i)
  choose τ hτ using fun j => exists_subset_of_subset_iUnion (fun i => (hA i).1) hdA (hB j).2
    (h.symm ▸ subset_iUnion B j)
  refine Fintype.card_congr ⟨σ, τ, fun i => ?_, fun j => ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := (hA i).2.nonempty
    exact disjoint_left.1 (hdA hne) (hτ _ (hσ i hx)) hx
  · by_contra hne
    obtain ⟨x, hx⟩ := (hB j).2.nonempty
    exact disjoint_left.1 (hdB hne) (hσ _ (hτ j hx)) hx

variable (T : Diagram)

/-- The curves of a diagram are closed and connected. -/
theorem isClosed_isConnected_curve (c : Fin 3) (i : Fin T.genus) :
    IsClosed (range (T.curve c i)) ∧ IsConnected (range (T.curve c i)) :=
  have h := (T.isSmoothEmbedding c i).isEmbedding.continuous
  have := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  ⟨(isCompact_range h).isClosed, isConnected_range h⟩

/-- A diagram is diffeomorphic to itself. -/
theorem isDiffeomorphic_refl : IsDiffeomorphic T T :=
  ⟨Diffeomorph.refl (𝓡 2) T.surface.carrier ∞, Manifold.Orientation.Preserves.id _,
    fun c => by simp⟩

/-- The constant family at the curves of a diagram with the same systems is an isotopy. -/
theorem isIsotopic_of_system_eq {T T' : Diagram} (h : T'.surface = T.surface)
    (hs : ∀ c, T'.systemOn h c = T.system c) : IsIsotopic T T' :=
  ⟨h, fun c i _ u => T.curve c i u,
    fun c i => (T.isSmoothEmbedding c i).contMDiff.comp contMDiff_snd,
    fun c i _ _ => T.isSmoothEmbedding c i,
    fun c _ _ => T.disjoint c, fun _ => rfl, fun c => (hs c).symm⟩

/-- A diagram is isotopic to itself. -/
theorem isIsotopic_refl : IsIsotopic T T :=
  isIsotopic_of_system_eq rfl fun _ => rfl

/-- Diffeomorphic diagrams have one genus. -/
theorem genus_eq_of_isDiffeomorphic {T T' : Diagram} (h : IsDiffeomorphic T T') :
    T.genus = T'.genus := by
  obtain ⟨φ, -, hφ⟩ := h
  simpa using card_eq_of_iUnion_eq (A := fun i => φ '' range (T.curve 0 i))
    (fun i => ⟨φ.toHomeomorph.isClosedMap _ (isClosed_isConnected_curve T 0 i).1,
      (isClosed_isConnected_curve T 0 i).2.image φ φ.continuous.continuousOn⟩)
    (isClosed_isConnected_curve T' 0)
    (fun i j hij => (disjoint_image_iff φ.injective).2 (T.disjoint 0 hij))
    (T'.disjoint 0) (by rw [← image_iUnion]; exact hφ 0)

/-- Isotopic diagrams have one genus. -/
theorem genus_eq_of_isIsotopic {T T' : Diagram} (h : IsIsotopic T T') :
    T.genus = T'.genus := by
  have hc := isClosed_isConnected_curve T' 0
  obtain ⟨⟨S, g, _, k, γ, _, _, hγ, _⟩, _, _⟩ := T'
  obtain ⟨h, F, -, hF, hd, -, h1⟩ := h
  change S = T.surface at h
  subst h
  have := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  simpa using card_eq_of_iUnion_eq (A := fun i => range (F 0 i 1))
    (fun i => ⟨(isCompact_range (hF 0 i 1 ht).isEmbedding.continuous).isClosed,
      isConnected_range (hF 0 i 1 ht).isEmbedding.continuous⟩)
    hc (hd 0 1 ht) (hγ 0) (h1 0)

/-- Isotopy is symmetric. -/
theorem isIsotopic_symm {T T' : Diagram} (h : IsIsotopic T T') : IsIsotopic T' T := by
  have hg := genus_eq_of_isIsotopic h
  obtain ⟨⟨S, g, _, k, γ, _, _, _, _⟩, _, _⟩ := T'
  obtain ⟨h, F, hs, he, hd, h0, h1⟩ := h
  change S = T.surface at h
  subst h
  obtain rfl : T.genus = g := hg
  refine ⟨rfl, fun c i t => F c i (1 - t), fun c i => ?_, fun c i t ht => ?_, fun c t ht => ?_,
    fun c => ?_, fun c => ?_⟩
  · have hr : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => 1 - t := by
      exact (contDiff_const.sub contDiff_id).contMDiff
    exact (hs c i).comp (hr.prodMap contMDiff_id)
  · exact he c i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact hd c (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simp only [sub_zero]
    exact h1 c
  · simp only [sub_self]
    exact h0 c

/-- The circles of the boundary of the disc with two holes lie in it. -/
theorem sphere_subset_discWithHoles_two :
    sphere (0 : ℂ) (1 / 4) ⊆ Manifold3.discWithHoles 2 ∧
      sphere (1 : ℂ) (1 / 4) ⊆ Manifold3.discWithHoles 2 ∧
      sphere (0 : ℂ) 3 ⊆ Manifold3.discWithHoles 2 := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
    rw [mem_sphere_iff_norm] at hz <;> (try simp only [sub_zero] at hz) <;>
    refine ⟨?_, fun k hk => ?_⟩
  · norm_num [hz]
  · interval_cases k
    · norm_num [hz]
    · have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at this
      norm_num
      linarith
  · have := norm_sub_norm_le z (1 : ℂ)
    rw [norm_one] at this
    norm_num
    linarith
  · interval_cases k
    · have := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at this
      norm_num
      linarith
    · simp [hz]
  · norm_num [hz]
  · interval_cases k
    · norm_num [hz]
    · have := norm_sub_norm_le z (1 : ℂ)
      rw [norm_one] at this
      norm_num
      linarith

/-- A handle slide keeps the genus. -/
theorem genus_eq_of_isHandleSlide {T T' : Diagram} (h : IsHandleSlide T T') :
    T.genus = T'.genus := by
  have hcl := isClosed_isConnected_curve T'
  obtain ⟨⟨S, g, _, k, γ, _, _, hγ, _⟩, _, _⟩ := T'
  obtain ⟨h, c, i, j, P, hij, -, hP, hinj, -, hPj, hdis, hsys⟩ := h
  change S = T.surface at h
  subst h
  obtain ⟨-, hs1, hs3⟩ := sphere_subset_discWithHoles_two
  have hout : P '' sphere 0 3 ⊆ P '' Manifold3.discWithHoles 2 := image_mono hs3
  have hcon : ContinuousOn P (sphere (0 : ℂ) 3) := fun x hx =>
    (hP ⟨x, hs3 hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  classical
  let A : Fin T.genus → Set T.surface.carrier := fun l =>
    if l = i then P '' sphere 0 3 else range (T.curve c l)
  have hdj : Disjoint (P '' sphere 0 3) (range (T.curve c j)) := by
    rw [← hPj]
    refine Disjoint.image (disjoint_left.2 fun z hz hz' => ?_) hinj hs3 hs1
    rw [mem_sphere_iff_norm] at hz hz'
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    simp only [sub_zero] at hz
    linarith
  have hne : ∀ l, l ≠ i → Disjoint (P '' sphere 0 3) (range (T.curve c l)) := fun l hl => by
    by_cases hlj : l = j
    · exact hlj ▸ hdj
    · exact (hdis l hl hlj).mono_left hout
  have hA : ∀ l, IsClosed (A l) ∧ IsConnected (A l) := by
    intro l
    by_cases hl : l = i
    · simp only [A, if_pos hl]
      exact ⟨((isCompact_sphere _ _).image_of_continuousOn hcon).isClosed,
        (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0
          (by norm_num)).image P hcon⟩
    · simp only [A, if_neg hl]
      exact isClosed_isConnected_curve T c l
  have hdA : Pairwise (Disjoint on A) := fun l l' hll => by
    by_cases hl : l = i
    · have hl' : l' ≠ i := fun e => hll (hl.trans e.symm)
      simpa only [Function.onFun, A, if_pos hl, if_neg hl'] using hne l' hl'
    · by_cases hl' : l' = i
      · simpa only [Function.onFun, A, if_neg hl, if_pos hl'] using (hne l hl).symm
      · simp only [Function.onFun, A, if_neg hl, if_neg hl']
        exact T.disjoint c hll
  have hU : ⋃ l, A l = ⋃ l, range (γ c l) := by
    refine Eq.trans ?_ hsys.symm
    ext x
    simp only [mem_iUnion, mem_union, A]
    constructor
    · rintro ⟨l, hl⟩
      by_cases e : l = i
      · exact .inr (by simpa [e] using hl)
      · exact .inl ⟨l, e, by simpa [e] using hl⟩
    · rintro (⟨l, e, hl⟩ | hx)
      · exact ⟨l, by simpa [e] using hl⟩
      · exact ⟨i, by simpa using hx⟩
  simpa using card_eq_of_iUnion_eq hA (hcl c) hdA (hγ c) hU

/-- A stabilisation adds three to the genus. -/
theorem genus_eq_of_isStabilisation {T T' : Diagram} (h : IsStabilisation T T') :
    T'.genus = T.genus + 3 := by
  obtain ⟨T₀, e, e₀, f, f₀, hT₀, -, -, -, -, he, he₀, hf, hf₀, -, -, hi, hi₀, -, -, hov, hsys⟩ := h
  have hb : closedBall (0 : ℂ) (1 / 2) ⊆ closedBall 0 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hS : ∀ c, T.system c ⊆ (e '' closedBall 0 (1 / 2))ᶜ := fun c x hx hxe =>
    disjoint_left.1 (he c) (image_mono hb hxe) hx
  have hS₀ : ∀ c, T₀.system c ⊆ (e₀ '' closedBall 0 (1 / 2))ᶜ := fun c x hx hxe =>
    disjoint_left.1 (he₀ c) (image_mono hb hxe) hx
  have hfc : ContinuousOn f (e '' closedBall 0 (1 / 2))ᶜ := fun x hx =>
    (hf ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hf₀c : ContinuousOn f₀ (e₀ '' closedBall 0 (1 / 2))ᶜ := fun x hx =>
    (hf₀ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hr : ∀ i, range (T.curve 0 i) ⊆ (e '' closedBall 0 (1 / 2))ᶜ := fun i =>
    (subset_iUnion (fun i => range (T.curve 0 i)) i).trans (hS 0)
  have hr₀ : ∀ i, range (T₀.curve 0 i) ⊆ (e₀ '' closedBall 0 (1 / 2))ᶜ := fun i =>
    (subset_iUnion (fun i => range (T₀.curve 0 i)) i).trans (hS₀ 0)
  let A : Fin T.genus ⊕ Fin T₀.genus → Set T'.surface.carrier :=
    Sum.elim (fun i => f '' range (T.curve 0 i)) fun i => f₀ '' range (T₀.curve 0 i)
  have hA : ∀ l, IsClosed (A l) ∧ IsConnected (A l) := by
    rintro (i | i)
    · exact ⟨((isCompact_range (T.isSmoothEmbedding 0 i).isEmbedding.continuous)
        |>.image_of_continuousOn (hfc.mono (hr i))).isClosed,
        (isClosed_isConnected_curve T 0 i).2.image f (hfc.mono (hr i))⟩
    · exact ⟨((isCompact_range
          (T₀.isSmoothEmbedding 0 i).isEmbedding.continuous)
        |>.image_of_continuousOn (hf₀c.mono (hr₀ i))).isClosed,
        (isClosed_isConnected_curve T₀ 0 i).2.image f₀ (hf₀c.mono (hr₀ i))⟩
  have hmix : ∀ i i₀, Disjoint (f '' range (T.curve 0 i)) (f₀ '' range (T₀.curve 0 i₀)) := by
    refine fun i i₀ => disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨z, -, hz2, rfl, -⟩ := hov x (hr i hx) y (hr₀ i₀ hy) hxy.symm
    exact disjoint_left.1 (he 0) (mem_image_of_mem e (mem_closedBall_zero_iff.2 hz2.le))
      (mem_iUnion.2 ⟨i, hx⟩)
  have hdA : Pairwise (Disjoint on A) := by
    rintro (i | i) (i' | i') hne
    · exact Disjoint.image (T.disjoint 0 fun e => hne (by rw [e])) hi (hr i) (hr i')
    · exact hmix i i'
    · exact (hmix i' i).symm
    · exact Disjoint.image (T₀.disjoint 0 fun e => hne (by rw [e])) hi₀ (hr₀ i) (hr₀ i')
  have hU : ⋃ l, A l = ⋃ l, range (T'.curve 0 l) := by
    refine Eq.trans ?_ (hsys 0).symm
    simp only [iUnion_sum, A, Sum.elim_inl, Sum.elim_inr, Diagram.system, image_iUnion]
  have := card_eq_of_iUnion_eq hA (isClosed_isConnected_curve T' 0) hdA (T'.disjoint 0) hU
  simp [hT₀.1] at this
  omega

/-- A diagram run from other base points is diffeomorphic and isotopic to the diagram. -/
theorem isDiffeomorphic_isIsotopic_shifted (δ : Fin 3 → ℝ) :
    IsDiffeomorphic T (shifted T δ) ∧ IsIsotopic T (shifted T δ) := by
  have hs : ∀ c, (shifted T δ).system c = T.system c := fun c =>
    iUnion_congr fun i => range_comp_shift _ _
  exact ⟨⟨Diffeomorph.refl (𝓡 2) T.surface.carrier ∞, Manifold.Orientation.Preserves.id _,
    fun c => (image_id _).trans (hs c).symm⟩, isIsotopic_of_system_eq rfl hs⟩

/-- A reflection carries the diagram of genus zero to its mirror image, but they do not have the
same oriented surface, so they are not isotopic. -/
theorem isDiffeomorphic_sphereMirror :
    IsDiffeomorphic SphereDiagram.diagram sphereMirror ∧
      ¬ IsIsotopic SphereDiagram.diagram sphereMirror := by
  constructor
  · obtain ⟨φ, hφ⟩ := Manifold.Orientation.diffeomorphic_neg_sphere (n := 2) two_pos
      (Manifold.sphereOrientation 2)
    refine ⟨φ, hφ, fun c => ?_⟩
    have : IsEmpty (Fin SphereDiagram.diagram.genus) := Fin.isEmpty'
    have : IsEmpty (Fin sphereMirror.genus) := Fin.isEmpty'
    simp only [Diagram.system, iUnion_of_empty, image_empty]
  · rintro ⟨h, -⟩
    have hne : (-Manifold.sphereOrientation 2 : Manifold.Orientation (𝓡 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≠ Manifold.sphereOrientation 2 := by
      intro e
      have x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
      exact Module.Ray.ne_neg_self _ (congrArg (fun o => o.toFun x) e).symm
    apply hne
    simp only [sphereMirror, SphereDiagram.diagram, Diagram.ofCurves_surface,
      Manifold.OrientedManifold.mk.injEq, heq_eq_eq, true_and] at h
    exact h

/-- Diagrams on one surface whose curves are joined by an isotopy are isotopic. -/
theorem isIsotopic_ofCurves {S : Manifold.OrientedManifold.{0} (𝓡 2)} {g g' : ℕ} {k k' : Fin 3 → ℕ}
    {γ : Fin 3 → Fin g → Circle → S.carrier} {γ' : Fin 3 → Fin g' → Circle → S.carrier}
    (h : AreDiagramCurves g k γ) (h' : AreDiagramCurves g' k' γ')
    (F : Fin 3 → Fin g → ℝ → Circle → S.carrier)
    (hF : ∀ c i, ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ fun p : ℝ × Circle => F c i p.1 p.2)
    (he : ∀ c i, ∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (F c i t))
    (hd : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      Pairwise fun i j => Disjoint (range (F c i t)) (range (F c j t)))
    (h0 : ∀ c, ⋃ i, range (F c i 0) = ⋃ i, range (γ c i))
    (h1 : ∀ c, ⋃ i, range (F c i 1) = ⋃ i, range (γ' c i)) :
    IsIsotopic (.ofCurves S h) (.ofCurves S h') :=
  ⟨rfl, F, hF, he, hd, h0, h1⟩

/-- Moving the third geodesic in parallel is an isotopy of the torus diagram. -/
theorem isIsotopic_movedTorus : IsIsotopic TorusDiagram.diagram movedTorus := by
  let r : ℝ → ℝ := fun t => π - t * (π / 2)
  refine isIsotopic_ofCurves TorusDiagram.areDiagramCurves_curves areDiagramCurves_movedTorus
    (fun c i t => TorusCurves.curves TorusCurves.Shear.id (r t) c i) (fun c i => ?_)
    (fun c i t _ => ?_) (fun c t _ i j hij => ?_) (fun c => ?_) fun c => ?_
  · intro p
    set z : Circle := p.2
    have hpath : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓡 2) ∞ fun q : ℝ × ℝ =>
        Manifold.FlatTorus.proj (TorusCurves.path TorusCurves.Shear.id (r q.1) c q.2) := by
      have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          TorusCurves.path TorusCurves.Shear.id (r q.1) c q.2 := by
        simp only [TorusCurves.path, TorusCurves.Shear.id, r]
        refine ContDiff.const_smul _ (contDiff_euclidean.2 fun l => ?_)
        fin_cases c <;> fin_cases l <;> simp [TorusCurves.angles] <;> fun_prop
      have hm := (Manifold.FlatTorus.contMDiff_proj ∞).comp hc.contMDiff
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hm
      exact hm
    have hp : ContMDiffAt (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (fun q : ℝ × Circle => (q.1, Manifold.circleSection z q.2)) p :=
      contMDiffAt_fst.prodMk
        ((Manifold.contMDiffAt_circleSection z).comp p contMDiffAt_snd)
    refine (hpath.contMDiffAt.comp p hp).congr_of_eventuallyEq ?_
    refine Filter.Eventually.of_forall fun q => ?_
    simp only [Function.comp_apply]
    rw [← TorusCurves.curves_exp _ _ c i, Manifold.circleExp_circleSection]
  · refine TorusCurves.isSmoothEmbedding_curves _ _ c i fun s => ?_
    rw [TorusCurves.vel_id]
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    fin_cases c <;> simp [TorusCurves.dir, Real.pi_ne_zero] at h0 h1
  · exact absurd (Subsingleton.elim (α := Fin 1) i j) hij
  · simp [r]
  · simp [r, show π - π / 2 = π / 2 by ring]

end HandleCalculus.DiagramMoves
