/-
Images of framed links under families of embeddings: links go to links, isotopies to isotopies
and the local relations to local relations.
-/
import Canon.Homfly.SkeinPush
import Canon.Lemmas.Skein.BallCompress
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing framed links along disjoint embeddings: the invariances

* `Homfly.IsEmbeddingFamily.isSurfaceTangle_pushUnion`: the union of the images is a framed link.
* `Homfly.IsEmbeddingFamily.points_pushUnion`: its framed points are the images of those of the
  links.
* `Homfly.IsEmbeddingFamily.mk_pushUnion_eq`: isotopic links have isotopic images.
* `Homfly.IsEmbeddingFamily.single_sub_mem`: the crossing, curl and circle relators of one link
  go to relators.
-/

noncomputable section

namespace Homfly

open Set Manifold Filter
open scoped ContDiff Topology

/-- The thickened interior of a subset of the plane is open. -/
theorem isOpen_thickening (F : Set ℂ) : IsOpen (thickening F) := by
  refine isOpen_interior.preimage ?_
  have : shadow = fun p : EuclideanSpace ℝ (Fin 3) => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [shadow]
  rw [this]
  fun_prop

namespace IsEmbeddingFamily

variable {k : ℕ} {F : Fin k → Set ℂ} {F' : Set ℂ}
  {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

variable (hE : IsEmbeddingFamily F F' E)
include hE

/-- Each map is smooth at every point of the thickened interior. -/
theorem contDiffAt (i : Fin k) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickening (F i)) :
    ContDiffAt ℝ ∞ (E i) p :=
  (hE.contDiffOn i).contDiffAt ((isOpen_thickening (F i)).mem_nhds hp)

/-- Each map is differentiable at every point of the thickened interior. -/
theorem differentiableAt (i : Fin k) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickening (F i)) :
    DifferentiableAt ℝ (E i) p :=
  (hE.contDiffAt i hp).differentiableAt (by simp)

/-- Each differential is injective on the thickened interior. -/
theorem fderiv_injective (i : Fin k) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickening (F i)) :
    Function.Injective (fderiv ℝ (E i) p) := by
  obtain ⟨A, hA, -⟩ := hE.preservesAt i p hp
  intro u w h
  apply A.injective
  rw [hA u, hA w, mfderiv_eq_fderiv]
  exact h

/-- The derivative of the image of a curve. -/
theorem deriv_comp (i : Fin k) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (ht : γ t ∈ thickening (F i)) :
    deriv (fun s => E i (γ s)) t = fderiv ℝ (E i) (γ t) (deriv γ t) :=
  ((hE.differentiableAt i ht).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv

/-- The image of a smooth map into the thickened interior is smooth. -/
theorem contDiff_comp (i : Fin k) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {γ : G → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (hm : ∀ t, γ t ∈ thickening (F i)) :
    ContDiff ℝ ∞ fun t => E i (γ t) :=
  contDiff_iff_contDiffAt.2 fun t => (hE.contDiffAt i (hm t)).comp t hγ.contDiffAt

/-- The image of a smooth field along a smooth map into the thickened interior is smooth. -/
theorem contDiff_fderiv_comp (i : Fin k) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {γ f : G → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (hf : ContDiff ℝ ∞ f)
    (hm : ∀ t, γ t ∈ thickening (F i)) :
    ContDiff ℝ ∞ fun t => fderiv ℝ (E i) (γ t) (f t) :=
  contDiff_iff_contDiffAt.2 fun t =>
    ((((hE.contDiffAt i (hm t)).fderiv_right le_rfl).comp t hγ.contDiffAt).clm_apply
      hf.contDiffAt)

/-- The framed points of the image of a curve. -/
theorem framedPointsOn_comp (i : Fin k) {γ f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Differentiable ℝ γ) (hm : ∀ t, γ t ∈ thickening (F i)) (s : Set ℝ) :
    framedPointsOn (fun t => E i (γ t)) (fun t => fderiv ℝ (E i) (γ t) (f t)) s =
      pushPoints (E i) '' framedPointsOn γ f s := by
  ext q
  simp only [framedPointsOn, mem_image, mem_ofPred_eq, pushPoints]
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by simp [hE.deriv_comp i (hγ t) (hm t)]⟩
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, ht, a, e, b, ha, he, by simp [hE.deriv_comp i (hγ t) (hm t)]⟩

omit hE in
/-- A framed link over a surface without marked points has no arcs. -/
theorem arcs_eq_zero {G : Set ℂ} {L : FramedCurves} (hL : IsSurfaceTangle G ∅ ∅ L) : L.1 = 0 := by
  rcases Nat.eq_zero_or_pos L.1 with h | h
  · exact h
  · have h8 := hL.2.2.2.2.2.2.2.1
    rw [image_empty] at h8
    exact absurd h8 (Set.Nonempty.ne_empty ⟨_, ⟨⟨0, h⟩, rfl⟩⟩)

omit hE in
/-- The base points of the framed points of a framed link lie in the thickened interior. -/
theorem fst_mem_thickening {G : Set ℂ} {L : FramedCurves} (hL : IsSurfaceTangle G ∅ ∅ L)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ L.points) : q.1 ∈ thickening G := by
  rcases hq with hq | hq <;> simp only [mem_iUnion] at hq <;> obtain ⟨i, hi⟩ := hq
  · exact absurd i.isLt (by simp [arcs_eq_zero hL])
  · obtain ⟨t, -, a, e, b, -, -, rfl⟩ := hi
    exact hL.2.2.2.2.2.2.1 i t

/-- The union of the images of framed links is a framed link. -/
theorem isSurfaceTangle_pushUnion {D : Fin k → FramedCurves}
    (hD : ∀ i, IsSurfaceTangle (F i) ∅ ∅ (D i)) : IsSurfaceTangle F' ∅ ∅ (pushUnion E D) := by
  have hc := fun i => (hD i).2.1
  have hm := fun i => (hD i).2.2.2.2.2.2.1
  refine ⟨fun i => i.elim0, fun j => ?_, fun i => i.elim0, fun j j' => ?_, fun i => i.elim0,
    fun i => i.elim0, fun j t => ?_, ?_, ?_, fun i => i.elim0⟩
  · simp only [pushUnion]
    generalize finSigmaFinEquiv.symm j = p
    obtain ⟨i, c⟩ := p
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc i c
    refine ⟨hE.contDiff_comp i h1 (hm i c), hE.contDiff_fderiv_comp i h1 h2 (hm i c),
      fun t => congrArg (E i) (h3 t), fun t => by simp only [h3 t, h4 t], fun t => ?_⟩
    rw [hE.deriv_comp i (h1.differentiable (by simp) t) (hm i c t)]
    refine ⟨fun h => (h5 t).1 (hE.fderiv_injective i (hm i c t) (by rw [h, map_zero])),
      fun a h => (h5 t).2 a (hE.fderiv_injective i (hm i c t) (by rw [h, map_smul]))⟩
  · intro t ht t' ht'
    simp only [pushUnion]
    rcases hp : finSigmaFinEquiv.symm j with ⟨i, c⟩
    rcases hp' : finSigmaFinEquiv.symm j' with ⟨i', c'⟩
    simp only
    intro h
    obtain ⟨hi, he⟩ := hE.eq_imp i i' _ (hm i c t) _ (hm i' c' t') h
    subst hi
    obtain ⟨hcc, htt⟩ := (hD i).2.2.2.1 c c' t ht t' ht' he
    subst hcc
    exact ⟨finSigmaFinEquiv.symm.injective (hp.trans hp'.symm), htt⟩
  · simp only [pushUnion]
    exact hE.mapsTo _ (hm _ _ t)
  · simp [pushUnion]
  · simp [pushUnion]

/-- The framed points of the union of the images are the images of the framed points. -/
theorem points_pushUnion {D : Fin k → FramedCurves}
    (hD : ∀ i, IsSurfaceTangle (F i) ∅ ∅ (D i)) :
    (pushUnion E D).points = ⋃ i, pushPoints (E i) '' (D i).points := by
  have key : ∀ (i : Fin k) (c : Fin (D i).2.1),
      framedPointsOn (fun t => E i (((D i).2.2.2 c).1 t))
          (fun t => fderiv ℝ (E i) (((D i).2.2.2 c).1 t) (((D i).2.2.2 c).2 t)) univ =
        pushPoints (E i) '' framedPointsOn ((D i).2.2.2 c).1 ((D i).2.2.2 c).2 univ :=
    fun i c => hE.framedPointsOn_comp i (((hD i).2.1 c).1.differentiable (by simp))
      ((hD i).2.2.2.2.2.2.1 c) univ
  have harc : ∀ i, (⋃ a : Fin (D i).1,
      framedPointsOn ((D i).2.2.1 a).1 ((D i).2.2.1 a).2 (Icc 0 1)) = ∅ := fun i => by
    simp only [iUnion_eq_empty]
    exact fun a => absurd a.isLt (by simp [arcs_eq_zero (hD i)])
  simp only [FramedCurves.points, harc, empty_union, image_iUnion, ← key]
  ext q
  simp only [pushUnion, mem_union, mem_iUnion]
  constructor
  · rintro (⟨i, -⟩ | ⟨j, hj⟩)
    · exact i.elim0
    · exact ⟨_, _, hj⟩
  · rintro ⟨i, c, hc⟩
    refine Or.inr ⟨finSigmaFinEquiv ⟨i, c⟩, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hc

omit hE in
/-- Without arcs the framed points do not depend on the empty family of arcs. -/
theorem points_congr_arcs {n : ℕ}
    (a b : Fin 0 → (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3)))
    {g : Fin n → (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3))} :
    FramedCurves.points ⟨0, n, a, g⟩ = FramedCurves.points ⟨0, n, b, g⟩ := by
  rw [Subsingleton.elim a b]

/-- The union of the images of the entries that are set to the empty link in one place. -/
theorem points_pushUnion_update (D : ∀ i, ClosedLink (F i)) (i₀ : Fin k)
    (T : ClosedLink (F i₀)) :
    (pushUnion E fun i => (Function.update D i₀ T i).1).points =
      pushPoints (E i₀) '' T.1.points ∪
        (pushUnion E fun i => (Function.update D i₀ (ClosedLink.empty (F i₀)) i).1).points := by
  rw [hE.points_pushUnion fun i => (Function.update D i₀ T i).2,
    hE.points_pushUnion fun i => (Function.update D i₀ (ClosedLink.empty (F i₀)) i).2]
  have he : (ClosedLink.empty (F i₀)).1.points = ∅ := by
    simp [ClosedLink.empty, FramedCurves.points]
  ext q
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rcases eq_or_ne i i₀ with rfl | hne
    · rw [Function.update_self] at hi
      exact Or.inl hi
    · exact Or.inr ⟨i, by rwa [Function.update_of_ne hne] at hi ⊢⟩
  · rintro (h | ⟨i, hi⟩)
    · exact ⟨i₀, by rwa [Function.update_self]⟩
    · rcases eq_or_ne i i₀ with rfl | hne
      · rw [Function.update_self, he, image_empty] at hi
        exact hi.elim
      · exact ⟨i, by rwa [Function.update_of_ne hne] at hi ⊢⟩

/-- The curves that make up the image of one link with the images of the others, all of them
apart from this one, form a framed link. -/
theorem isSurfaceTangle_append (D : ∀ i, ClosedLink (F i)) (i₀ : Fin k) {n : ℕ}
    {g : Fin n → (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3))}
    (hg : IsSurfaceTangle (F i₀) ∅ ∅ ⟨0, n, Fin.elim0, g⟩) :
    IsSurfaceTangle F' ∅ ∅ ⟨0, n + (pushUnion E fun i =>
        (Function.update D i₀ (ClosedLink.empty (F i₀)) i).1).2.1, Fin.elim0,
      Fin.append (fun c => (fun t => E i₀ ((g c).1 t),
          fun t => fderiv ℝ (E i₀) ((g c).1 t) ((g c).2 t)))
        (pushUnion E fun i => (Function.update D i₀ (ClosedLink.empty (F i₀)) i).1).2.2.2⟩ := by
  have hR := hE.isSurfaceTangle_pushUnion fun i =>
    (Function.update D i₀ (ClosedLink.empty (F i₀)) i).2
  have hm := hg.2.2.2.2.2.2.1
  have hsep : ∀ c t (d : Fin (pushUnion E fun i =>
      (Function.update D i₀ (ClosedLink.empty (F i₀)) i).1).2.1) t',
      E i₀ ((g c).1 t) ≠ ((pushUnion E fun i =>
        (Function.update D i₀ (ClosedLink.empty (F i₀)) i).1).2.2.2 d).1 t' := by
    intro c t d t'
    simp only [pushUnion]
    generalize finSigmaFinEquiv.symm d = p
    obtain ⟨i, e⟩ := p
    intro h
    obtain ⟨hi, -⟩ := hE.eq_imp _ _ _ (hm c t) _
      ((Function.update D i₀ (ClosedLink.empty (F i₀)) i).2.2.2.2.2.2.2.1 e t') h
    subst hi
    exact Fin.elim0 (Fin.cast (congrArg (fun L : ClosedLink (F i₀) => L.1.2.1)
      (Function.update_self i₀ (ClosedLink.empty (F i₀)) D)) e)
  refine ⟨fun i => i.elim0, fun j => ?_, fun i => i.elim0, fun j j' => ?_, fun i => i.elim0,
    fun i => i.elim0, fun j t => ?_, ?_, ?_, fun i => i.elim0⟩
  · revert j
    refine Fin.addCases (fun c => ?_) (fun d => ?_)
    · simp only [Fin.append_left]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hg.2.1 c
      refine ⟨hE.contDiff_comp i₀ h1 (hm c), hE.contDiff_fderiv_comp i₀ h1 h2 (hm c),
        fun t => congrArg (E i₀) (h3 t), fun t => ?_, fun t => ?_⟩
      · exact congrArg₂ (fun p w => fderiv ℝ (E i₀) p w) (h3 t) (h4 t)
      rw [hE.deriv_comp i₀ (h1.differentiable (by simp) t) (hm c t)]
      exact ⟨fun h => (h5 t).1 (hE.fderiv_injective i₀ (hm c t) (by rw [h, map_zero])),
        fun a h => (h5 t).2 a (hE.fderiv_injective i₀ (hm c t) (by rw [h, map_smul]))⟩
    · simp only [Fin.append_right]
      exact hR.2.1 d
  · revert j j'
    refine Fin.addCases (fun c => Fin.addCases (fun c' => ?_) (fun d' => ?_))
      (fun d => Fin.addCases (fun c' => ?_) (fun d' => ?_))
    · simp only [Fin.append_left]
      intro t ht t' ht' h
      obtain ⟨rfl, rfl⟩ :=
        hg.2.2.2.1 c c' t ht t' ht' (hE.eq_imp _ _ _ (hm c t) _ (hm c' t') h).2
      exact ⟨rfl, rfl⟩
    · simp only [Fin.append_left, Fin.append_right]
      exact fun t _ t' _ h => absurd h (hsep c t d' t')
    · simp only [Fin.append_left, Fin.append_right]
      exact fun t _ t' _ h => absurd h.symm (hsep c' t' d t)
    · simp only [Fin.append_right]
      intro t ht t' ht' h
      obtain ⟨rfl, rfl⟩ := hR.2.2.2.1 d d' t ht t' ht' h
      exact ⟨rfl, rfl⟩
  · revert j
    refine Fin.addCases (fun c => ?_) (fun d => ?_)
    · simp only [Fin.append_left]
      exact hE.mapsTo i₀ (hm c t)
    · simp only [Fin.append_right]
      exact hR.2.2.2.2.2.2.1 d t
  · simp
  · simp

/-- Moving one entry of the tuple by an isotopy does not change the class of the union of the
images. -/
theorem mk_pushUnion_update (D : ∀ i, ClosedLink (F i)) (i₀ : Fin k) (S T : ClosedLink (F i₀))
    (h : FramedCurves.Isotopic _ S T) :
    (Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F' ∅ ∅))
        ⟨_, hE.isSurfaceTangle_pushUnion fun i => (Function.update D i₀ S i).2⟩) =
      Quot.mk _ ⟨_, hE.isSurfaceTangle_pushUnion fun i => (Function.update D i₀ T i).2⟩ := by
  obtain ⟨m, n, a, af, c, cf, -, hc, hadm, h0, h1⟩ := h
  obtain rfl : m = 0 := arcs_eq_zero (hadm 0 ⟨le_rfl, zero_le_one⟩)
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hg : ∀ u, IsSurfaceTangle (F i₀) ∅ ∅ ⟨0, n, Fin.elim0, fun j =>
     (c (Real.smoothTransition u) j,
      cf (Real.smoothTransition u) j)⟩ := fun u => by
    convert hadm _ (hσ u) using 5
  have hmem : ∀ j (p : ℝ × ℝ), c (Real.smoothTransition p.1) j p.2 ∈ thickening (F i₀) :=
    fun j p => (hg p.1).2.2.2.2.2.2.1 j p.2
  have hs1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  let R := pushUnion E fun i => (Function.update D i₀ (ClosedLink.empty (F i₀)) i).1
  have hR := hE.isSurfaceTangle_pushUnion fun i =>
    (Function.update D i₀ (ClosedLink.empty (F i₀)) i).2
  let C : ℝ → Fin (n + R.2.1) →
      (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3)) := fun u =>
    Fin.append (fun j => (fun t => E i₀ (c (Real.smoothTransition u) j t),
      fun t => fderiv ℝ (E i₀) (c (Real.smoothTransition u) j t)
        (cf (Real.smoothTransition u) j t))) R.2.2.2
  have hpts : ∀ u, FramedCurves.points ⟨0, n + R.2.1, Fin.elim0, C u⟩ =
      pushPoints (E i₀) '' FramedCurves.points ⟨0, n, Fin.elim0, fun j =>
        (c (Real.smoothTransition u) j, cf (Real.smoothTransition u) j)⟩ ∪ R.points := by
    intro u
    have hR0 : R.points = ⋃ d, framedPointsOn (R.2.2.2 d).1 (R.2.2.2 d).2 univ := by
      simp [R, pushUnion, FramedCurves.points]
    rw [hR0]
    simp only [FramedCurves.points, iUnion_of_empty, empty_union, image_iUnion]
    simp only [← hE.framedPointsOn_comp i₀ (((hg u).2.1 _).1.differentiable (by simp))
      ((hg u).2.2.2.2.2.2.1 _) univ]
    ext q
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      revert j
      refine Fin.addCases (fun j => ?_) (fun d => ?_)
      · exact fun hj => Or.inl ⟨j, by simpa [C] using hj⟩
      · exact fun hj => Or.inr ⟨d, by simpa [C] using hj⟩
    · rintro (⟨j, hj⟩ | ⟨d, hd⟩)
      · exact ⟨Fin.castAdd _ j, by simpa [C] using hj⟩
      · exact ⟨Fin.natAdd n d, by simpa [C] using hd⟩
  apply Quot.sound
  refine ⟨0, n + R.2.1, fun _ i => i.elim0, fun _ i => i.elim0, fun u j => (C u j).1,
    fun u j => (C u j).2, fun i => i.elim0, ?_, fun u _ => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun d => ?_)
    · simp only [C, Fin.append_left]
      have h1 := (hc j).1.comp (hs1.prodMk contDiff_snd)
      exact ⟨hE.contDiff_comp i₀ h1 (hmem j),
        hE.contDiff_fderiv_comp i₀ h1 ((hc j).2.comp (hs1.prodMk contDiff_snd)) (hmem j)⟩
    · simp only [C, Fin.append_right]
      exact ⟨(hR.2.1 d).1.comp contDiff_snd, (hR.2.1 d).2.1.comp contDiff_snd⟩
  · convert hE.isSurfaceTangle_append D i₀ (hg u) using 4
  · rw [hE.points_pushUnion_update D i₀ S, ← h0, points_congr_arcs _ Fin.elim0,
      points_congr_arcs (fun i => (a 0 i, af 0 i)) Fin.elim0]
    simpa only [Real.smoothTransition.zero] using hpts 0
  · rw [hE.points_pushUnion_update D i₀ T, ← h1, points_congr_arcs _ Fin.elim0,
      points_congr_arcs (fun i => (a 1 i, af 1 i)) Fin.elim0]
    simpa only [Real.smoothTransition.one] using hpts 1

/-- Isotopic tuples of links have isotopic unions of images. -/
theorem mk_pushUnion_eq {D D' : ∀ i, ClosedLink (F i)}
    (h : ∀ i, Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) (D i) = Quot.mk _ (D' i)) :
    (Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F' ∅ ∅))
        ⟨_, hE.isSurfaceTangle_pushUnion fun i => (D i).2⟩) =
      Quot.mk _ ⟨_, hE.isSurfaceTangle_pushUnion fun i => (D' i).2⟩ := by
  let cls : (∀ i, ClosedLink (F i)) → Quot (FramedCurves.Isotopic (IsSurfaceTangle F' ∅ ∅)) :=
    fun D => Quot.mk _ ⟨_, hE.isSurfaceTangle_pushUnion fun i => (D i).2⟩
  have step : ∀ (D : ∀ i, ClosedLink (F i)) (i : Fin k) (S T : ClosedLink (F i)),
      Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) S = Quot.mk _ T →
        cls (Function.update D i S) = cls (Function.update D i T) := by
    intro D i S T hST
    have hgen := Quot.eq.1 hST
    induction hgen with
    | rel a b hab => exact hE.mk_pushUnion_update D i a b hab
    | refl a => rfl
    | symm a b hab ih => exact (ih (Quot.eq.2 hab)).symm
    | trans a b c hab hbc ih ih' => exact (ih (Quot.eq.2 hab)).trans (ih' (Quot.eq.2 hbc))
  suffices ∀ s : Finset (Fin k), cls (s.piecewise D' D) = cls D by
    have hu := this Finset.univ
    rw [Finset.piecewise_univ] at hu
    exact hu.symm
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.piecewise_insert, ← ih]
    have e : Function.update (s.piecewise D' D) i (D i) = s.piecewise D' D := by
      rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hi]
    conv_rhs => rw [← e]
    exact step _ i _ _ (h i).symm

/-- A coordinate cube over `F` gives one over `F'`: inside it the union of the images shows what
the moved link shows, and outside it the unions of images agree where the moved links agree. -/
theorem exists_chart (i₀ : Fin k) {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsChartIn (thickening (F i₀)) φ) :
    ∃ φ', IsChartIn (thickening F') φ' ∧
      (∀ (D : ∀ i, ClosedLink (F i)) P, ShowsPicture φ P (D i₀).1 →
        ShowsPicture φ' P (pushUnion E fun i => (D i).1)) ∧
      ∀ D D' : ∀ i, ClosedLink (F i), (∀ j, j ≠ i₀ → D j = D' j) →
        AgreeOff φ (D i₀).1 (D' i₀).1 →
          AgreeOff φ' (pushUnion E fun i => (D i).1) (pushUnion E fun i => (D' i).1) := by
  have hcube : IsCompact Skein.standardBall := by
    have e : Skein.standardBall = WithLp.toLp 2 '' Icc (fun _ : Fin 3 => (-3 : ℝ)) fun _ => 3 := by
      ext p
      constructor
      · exact fun hp => ⟨WithLp.ofLp p, ⟨fun k => (abs_le.1 (hp k)).1,
          fun k => (abs_le.1 (hp k)).2⟩, rfl⟩
      · rintro ⟨f, hf, rfl⟩ k
        exact abs_le.2 ⟨hf.1 k, hf.2 k⟩
    exact e ▸ isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨δ, hδ, hδs⟩ := hcube.exists_thickening_subset_open
    ((isOpen_thickening (F i₀)).preimage hφ.1.1.continuous) fun p hp =>
      hφ.2 (mem_image_of_mem φ hp)
  -- the compressed cube
  have hC : ∀ p : EuclideanSpace ℝ (Fin 3), φ (Skein.ballCompress (δ / 2) p) ∈ thickening (F i₀) := by
    intro p
    refine hδs (Metric.mem_thickening_iff.2
      ⟨WithLp.toLp 2 fun k => max (-3) (min 3 (Skein.ballCompress (δ / 2) p k)), ?_, ?_⟩)
    · intro k
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · have b := Skein.abs_ballCompress_lt (by positivity : (0 : ℝ) < δ / 2) p
      have h1 : ∀ k : Fin 3, |Skein.ballCompress (δ / 2) p k -
          max (-3) (min 3 (Skein.ballCompress (δ / 2) p k))| ≤ δ / 2 := fun k => by
        obtain ⟨b1, b2⟩ := abs_lt.1 (b k)
        rw [abs_le, max_def, min_def]
        constructor <;> split_ifs <;> linarith
      rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ]
      have h2 : ∀ k : Fin 3, (dist (Skein.ballCompress (δ / 2) p k)
          (max (-3) (min 3 (Skein.ballCompress (δ / 2) p k)))) ^ 2 ≤ (δ / 2) ^ 2 := fun k => by
        rw [Real.dist_eq, sq_abs]
        exact sq_le_sq' (abs_le.1 (h1 k)).1 (abs_le.1 (h1 k)).2
      simp only [Fin.sum_univ_three]
      nlinarith [h2 0, h2 1, h2 2, sq_pos_of_pos hδ]
  let φ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => E i₀ (φ (Skein.ballCompress (δ / 2) p))
  have hφc : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hφ.1.1
  have hδ2 : (0 : ℝ) < δ / 2 := by positivity
  have hval : ∀ p ∈ Skein.standardBall, φ' p = E i₀ (φ p) := fun p hp => by
    simp only [φ', Skein.ballCompress_of_mem_standardBall hδ2 hp]
  have hd : ∀ p ∈ Skein.standardBall, ∀ u,
      fderiv ℝ φ' p u = fderiv ℝ (E i₀) (φ p) (fderiv ℝ φ p u) := by
    intro p hp u
    have e := Skein.ballCompress_of_mem_standardBall hδ2 hp
    have h1 : HasFDerivAt (Skein.ballCompress (δ / 2))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p := by
      have h0 := ((Skein.contDiff_ballCompress (δ / 2)).differentiable (by simp) p).hasFDerivAt
      refine h0.congr_fderiv ?_
      ext w k
      rw [Skein.fderiv_ballCompress_apply, (Skein.hasDerivAt_compressLine hδ2 (p k)).deriv,
        Skein.deriv_unitSquash_of_nonpos, Skein.deriv_unitSquash_of_nonpos]
      · simp
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.1 (hp k)).1]) hδ2.le
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.1 (hp k)).2]) hδ2.le
    have h2 : HasFDerivAt φ (fderiv ℝ φ p) (Skein.ballCompress (δ / 2) p) := by
      rw [e]; exact (hφc.differentiable (by simp) p).hasFDerivAt
    have h3 : HasFDerivAt (E i₀) (fderiv ℝ (E i₀) (φ p))
        (φ (Skein.ballCompress (δ / 2) p)) := by
      rw [e]; exact (hE.differentiableAt i₀ (hφ.2 (mem_image_of_mem φ hp))).hasFDerivAt
    have h4 : HasFDerivAt φ'
        ((fderiv ℝ (E i₀) (φ p)).comp ((fderiv ℝ φ p).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) p := h3.comp p (h2.comp p h1)
    rw [h4.fderiv]
    rfl
  have himg : φ' '' Skein.standardBall = E i₀ '' (φ '' Skein.standardBall) := by
    rw [image_image]
    exact image_congr hval
  refine ⟨φ', ⟨⟨?_, fun p => ?_, ?_⟩, ?_⟩, fun D P hP => ?_, fun D D' hDD hag => ?_⟩
  · exact contMDiff_iff_contDiff.2 (hE.contDiff_comp i₀
      (hφc.comp (Skein.contDiff_ballCompress _)) hC)
  · have hc1 : MDifferentiableAt (𝓡 3) (𝓡 3) (Skein.ballCompress (δ / 2)) p :=
      mdifferentiableAt_iff_differentiableAt.2
        ((Skein.contDiff_ballCompress _).differentiable (by simp) p)
    have hp2 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (φ ∘ Skein.ballCompress (δ / 2)) p :=
      Manifold.Orientation.PreservesAt.comp (g := φ) (f := Skein.ballCompress (δ / 2))
        (hφ.1.2.1 _) (Skein.preserves_ballCompress hδ2 p)
        (hφ.1.1.mdifferentiable (by simp) _) hc1
    exact Manifold.Orientation.PreservesAt.comp (g := E i₀)
      (f := φ ∘ Skein.ballCompress (δ / 2)) (hE.preservesAt i₀ _ (hC p)) hp2
      (mdifferentiableAt_iff_differentiableAt.2 (hE.differentiableAt i₀ (hC p)))
      (mdifferentiableAt_iff_differentiableAt.2
        ((hφc.comp (Skein.contDiff_ballCompress _)).differentiable (by simp) p))
  · intro p hp q hq h
    rw [hval p hp, hval q hq] at h
    exact hφ.1.2.2 hp hq
      (hE.eq_imp _ _ _ (hφ.2 (mem_image_of_mem φ hp)) _ (hφ.2 (mem_image_of_mem φ hq)) h).2
  · rw [himg]
    exact ((hE.mapsTo i₀).mono hφ.2 Subset.rfl).image_subset
  · rw [ShowsPicture, hE.points_pushUnion fun i => (D i).2, himg]
    ext q
    constructor
    · rintro ⟨hq, hqm⟩
      simp only [mem_iUnion] at hq
      obtain ⟨i, r, hr, rfl⟩ := hq
      obtain ⟨y, hy, hey⟩ := hqm
      obtain ⟨rfl, rfl⟩ := hE.eq_imp _ _ _ (hφ.2 hy) _ (fst_mem_thickening (D i).2 hr) hey
      have hr' : r ∈ (D i₀).1.points ∩ Prod.fst ⁻¹' (φ '' Skein.standardBall) := ⟨hr, hy⟩
      rw [hP] at hr'
      obtain ⟨s, hs, rfl⟩ := hr'
      exact ⟨s, hs, by simp [pushPoints, hval _ hs.2, hd _ hs.2]⟩
    · rintro ⟨s, hs, rfl⟩
      have hs' : (φ s.1, fderiv ℝ φ s.1 s.2.1, fderiv ℝ φ s.1 s.2.2) ∈
          (D i₀).1.points ∩ Prod.fst ⁻¹' (φ '' Skein.standardBall) := by
        rw [hP]
        exact ⟨s, hs, rfl⟩
      refine ⟨mem_iUnion.2 ⟨i₀, _, hs'.1, ?_⟩, φ s.1, hs'.2, (hval _ hs.2).symm⟩
      simp [pushPoints, hval _ hs.2, hd _ hs.2]
  · rw [AgreeOff, hE.points_pushUnion fun i => (D i).2, hE.points_pushUnion fun i => (D' i).2,
      himg]
    ext q
    simp only [Set.mem_sdiff, mem_iUnion, mem_preimage]
    refine and_congr_left fun hq => exists_congr fun i => ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · have h' : ∀ r, r.1 ∉ φ '' Skein.standardBall →
          (r ∈ (D i).1.points ↔ r ∈ (D' i).1.points) := fun r hr => by
        have := Set.ext_iff.1 hag r
        simp only [Set.mem_sdiff, mem_preimage, hr, not_false_iff, and_true] at this
        exact this
      constructor <;> rintro ⟨r, hr, rfl⟩
      · exact ⟨r, (h' r fun hm => hq ⟨r.1, hm, rfl⟩).1 hr, rfl⟩
      · exact ⟨r, (h' r fun hm => hq ⟨r.1, hm, rfl⟩).2 hr, rfl⟩
    · rw [hDD i hi]

/-- The relators are carried to relators: if the entry `i₀` of a tuple runs through the links of
a relator, the classes of the unions of images satisfy the same relation. -/
theorem mapDomain_mem {R : Type*} [CommRing R] (x v : Rˣ) (z : R) (D : ∀ i, ClosedLink (F i))
    (i₀ : Fin k)
    {g : Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i₀) ∅ ∅)) →
      Quot (FramedCurves.Isotopic (IsSurfaceTangle F' ∅ ∅))}
    (hg : ∀ T, g (Quot.mk _ T) =
      Quot.mk _ ⟨_, hE.isSurfaceTangle_pushUnion fun i => (Function.update D i₀ T i).2⟩)
    {w : Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i₀) ∅ ∅)) →₀ R}
    (hw : w ∈ skeinRelators (thickening (F i₀)) (IsSurfaceTangle (F i₀) ∅ ∅) x v z ∪
      circleRelators (F i₀) v z) :
    Finsupp.mapDomain g w ∈
      skeinRelators (thickening F') (IsSurfaceTangle F' ∅ ∅) x v z ∪ circleRelators F' v z := by
  let P : ClosedLink (F i₀) → ClosedLink F' := fun T =>
    ⟨_, hE.isSurfaceTangle_pushUnion fun i => (Function.update D i₀ T i).2⟩
  have hs : ∀ {φ φ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      (∀ (D : ∀ i, ClosedLink (F i)) Pic, ShowsPicture φ Pic (D i₀).1 →
        ShowsPicture φ' Pic (pushUnion E fun i => (D i).1)) →
      ∀ {T : ClosedLink (F i₀)} {Pic}, ShowsPicture φ Pic T.1 → ShowsPicture φ' Pic (P T).1 :=
    fun {_ _} h {T Pic} hT => h _ Pic (by rwa [Function.update_self])
  have ha : ∀ {φ φ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      (∀ D D' : ∀ i, ClosedLink (F i), (∀ j, j ≠ i₀ → D j = D' j) →
        AgreeOff φ (D i₀).1 (D' i₀).1 →
          AgreeOff φ' (pushUnion E fun i => (D i).1) (pushUnion E fun i => (D' i).1)) →
      ∀ {S T : ClosedLink (F i₀)}, AgreeOff φ S.1 T.1 → AgreeOff φ' (P S).1 (P T).1 :=
    fun {_ _} h {S T} hST => h _ _ (fun j hj => by simp [Function.update_of_ne hj])
      (by rwa [Function.update_self, Function.update_self])
  rcases hw with (⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, h1, h2, rfl⟩ | ⟨φ, T, T', hφ, hT, hT', h, rfl⟩) |
    ⟨φ, T, T', hφ, hT, hT', h, rfl⟩ <;>
    obtain ⟨φ', hφ', hS, hA⟩ := hE.exists_chart i₀ hφ
  · refine Or.inl (Or.inl ⟨φ', P Tp, P Tm, P Tz, hφ', hs hS hp, hs hS hm, hs hS hz, ha hA h1,
      ha hA h2, ?_⟩)
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, hg, P]
  · refine Or.inl (Or.inr ⟨φ', P T, P T', hφ', hs hS hT, hs hS hT', ha hA h, ?_⟩)
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, hg, P]
  · refine Or.inr ⟨φ', P T, P T', hφ', hs hS hT, hs hS hT', ha hA h, ?_⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, hg, P]

end IsEmbeddingFamily

end Homfly
