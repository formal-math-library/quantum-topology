/-
Classes of maps to the circle on a closure, off its surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass

/-!
# Classes of maps to the circle on a closure

Off the surface of a closure two maps to the circle have one class if they differ on the two pieces
by the exponentials of functions that agree on the annuli.  If a closed manifold is glued again
after a homeomorphism of a surface, and two maps to the circle correspond off the surface, then the
homeomorphism keeps the class of the map on the surface.

## Main results

* `InstantonKnot.sameClassOn_compl_surface`
* `InstantonKnot.IsReglued.sameClassOn_middle`
* `InstantonKnot.IsReglued.apply_of_mem_rMinus`: the gluing map of two closures on the lower side.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

/-- If two maps to the circle correspond by a regluing, off the middle of the collar, then the
gluing map keeps the class of the map on the middle. -/
theorem IsReglued.sameClassOn_middle {S Y Z : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Y] [TopologicalSpace Z] {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S}
    {Ψ : Y ≃ Z} (h : IsReglued u v φ Ψ) {θ : Y → ℂ} (hθ : Continuous θ) (hn : ∀ y, ‖θ y‖ = 1)
    {η : Z → ℂ} (hη : Continuous η) (hn' : ∀ z, ‖η z‖ = 1)
    (hc : SameClassOn (range fun p => u (p, 0))ᶜ θ (η ∘ Ψ)) :
    SameClassOn univ (fun p => η (v (p, 0))) fun p => η (v (φ p, 0)) := by
  have hu := h.isOpenEmbedding_source
  have hv := h.isOpenEmbedding_target
  have key (t : ℝ) (ht : t ≠ 0) :
      SameClassOn univ (fun p => θ (u (p, t))) fun p => η (Ψ (u (p, t))) :=
    hc.comp (hu.continuous.comp (by fun_prop : Continuous fun p : S => (p, t))).continuousOn
      fun p _ => by
        rintro ⟨q, hq⟩
        exact ht (Prod.mk.inj (hu.injective hq)).2.symm
  have h1 (p) : Ψ (u (p, -1)) = v (p, -1) := h.apply_of_nonpos p _ (by norm_num)
  have h2 (p) : Ψ (u (p, 1)) = v (φ p, 1) := h.apply_of_pos p _ one_pos
  have h3 := SameClassOn.of_continuous (F := fun (t : ℝ) (p : S) => η (v (p, t)))
    (hη.comp (hv.continuous.comp (by fun_prop))) (fun _ _ => hn' _)
  have h4 := SameClassOn.of_continuous (F := fun (t : ℝ) (p : S) => η (v (φ p, t)))
    (hη.comp (hv.continuous.comp (by fun_prop))) (fun _ _ => hn' _)
  have h5 := SameClassOn.of_continuous (F := fun (t : ℝ) (p : S) => θ (u (p, t)))
    (hθ.comp (hu.continuous.comp (by fun_prop))) (fun _ _ => hn _)
  have h6 := key (-1) (by norm_num)
  have h7 := key 1 one_ne_zero
  simp only [h1, h2] at h6 h7
  exact (((h3 0 (-1)).trans h6.symm).trans (h5 (-1) 1)).trans (h7.trans (h4 1 0))

/-- The limit of the gluing map at the middle, from the side of positive heights. -/
theorem IsReglued.tendsto_of_pos {ι S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace Z] {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S} {Ψ : Y ≃ Z}
    (h : IsReglued u v φ Ψ) {l : Filter ι} {y : ι → Y} {p : S} (hy : Tendsto y l (𝓝 (u (p, 0))))
    (hpos : ∀ᶠ i in l, ∃ w : S × ℝ, 0 < w.2 ∧ y i = u w) :
    Tendsto (fun i => Ψ (y i)) l (𝓝 (v (φ p, 0))) := by
  classical
  let w : ι → S × ℝ := fun i => if h : ∃ w : S × ℝ, 0 < w.2 ∧ y i = u w then h.choose else (p, 0)
  have hw : ∀ᶠ i in l, 0 < (w i).2 ∧ y i = u (w i) := by
    filter_upwards [hpos] with i hi
    simp only [w, dif_pos hi]
    exact hi.choose_spec
  have h1 : Tendsto w l (𝓝 (p, 0)) := h.isOpenEmbedding_source.isEmbedding.tendsto_nhds_iff.2
    (hy.congr' (hw.mono fun i hi => hi.2))
  have h2 : Continuous fun q : S × ℝ => v (φ q.1, q.2) :=
    h.isOpenEmbedding_target.continuous.comp (by fun_prop)
  refine ((h2.tendsto (p, 0)).comp h1).congr' (hw.mono fun i hi => ?_)
  show v (φ (w i).1, (w i).2) = Ψ (y i)
  rw [hi.2]
  exact (h.apply_of_pos _ _ hi.1).symm

section Closure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y] {oY : Manifold.Orientation I Y}

/-- Two maps to the circle have one class off the surface of a closure if they differ on the pieces
by exponentials of functions that agree on the annuli. -/
theorem sameClassOn_compl_surface (hT : γ.tori = ∅) (C : γ.Closure oY) {θ η : Y → ℂ} {a : M → ℝ}
    (ha : Continuous a) {b : Icc (-1 : ℝ) 1 × C.T → ℝ} (hb : Continuous b)
    (hab : ∀ i z (t : Icc (-1 : ℝ) 1), a (γ.collar i (z, (t : ℝ))) = b (t, C.edge i z))
    (hM : ∀ x ∉ γ.rMinus, η (C.inclM x) = θ (C.inclM x) * Complex.exp (a x * Complex.I))
    (hC : ∀ q : Icc (-1 : ℝ) 1 × C.T, (q.1 : ℝ) ≠ -1 →
      η (C.inclT q) = θ (C.inclT q) * Complex.exp (b q * Complex.I)) :
    SameClassOn C.surfaceᶜ θ η := by
  obtain ⟨f, g, h⟩ := exists_isHeight hT
  have : CompactSpace C.T := C.isOfType.compactSpace
  have hq := isFolding_pieces h C (.refl C.T)
  choose s hs hqs using hq.exists_ne
  let F : M ⊕ Icc (-1 : ℝ) 1 × C.T → ℝ := Sum.elim a b
  have hF : ∀ x, piecesHeight f g x ≠ -1 → F (s (pieces C (.refl C.T) x)) = F x := by
    intro x hx
    have hg := glued_of_ne_bottom h C _ (hs _) hx (hqs (pieces C (.refl C.T) x))
    generalize s (pieces C (.refl C.T) x) = x' at hg
    rcases x with x | p <;> rcases x' with x' | p'
    · exact congrArg a hg
    · obtain ⟨i, z, h1, rfl⟩ := hg
      exact (congrArg (fun w => b (p'.1, w)) h1).trans (hab i z p'.1).symm
    · obtain ⟨i, z, h1, rfl⟩ := hg
      exact (hab i z p.1).trans (congrArg (fun w => b (p.1, w)) h1).symm
    · exact congrArg b hg
  refine ⟨fun y => F (s y), fun y hy => (hq.continuousAt (continuous_piecesHeight h)
    (ha.sumElim hb) hF (by rwa [image_pieces_top h])).continuousWithinAt, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hq.surjective y
  have hx := (hq.ne_of_notMem (by rwa [image_pieces_top h])).2
  show _ = _ * Complex.exp ((F (s _) : ℝ) * Complex.I)
  rw [hF x hx]
  rcases x with x | p
  · exact hM x fun h' => hx ((h.eq_neg_one_iff x).2 h')
  · exact hC p fun h' => hx ((h.eq_neg_one_iff' _ p.1.2).2 h')

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]

/-- Near the lower side the sutured manifold is on the positive side of the surface. -/
theorem eventually_exists_pos (hT : γ.tori = ∅) (i : Fin γ.numAnnuli) (C : γ.Closure oY)
    {u : S × ℝ → Y} (hu : IsOpenEmbedding u) (hd : IsDual C.dual u) {x₀ : M} (hx₀ : x₀ ∈ γ.rMinus) :
    ∀ᶠ x in 𝓝 x₀, x ∉ γ.rMinus → ∃ w : S × ℝ, 0 < w.2 ∧ C.inclM x = u w := by
  obtain ⟨f, g, h⟩ := exists_isHeight hT
  obtain ⟨δ, hδ, hsign⟩ := hd.exists_band hu
  have hs : C.inclM x₀ ∈ C.surface := C.top_eq_bottom.superset (.inl ⟨_, hx₀, rfl⟩)
  obtain ⟨p₀, hp₀⟩ := (hd.eq_one_iff _).1 ((C.dual_eq_one _).2 hs)
  filter_upwards [h.continuous.continuousAt.eventually_lt_const (show f x₀ < 0 by
      rw [(h.eq_neg_one_iff _).2 hx₀]; norm_num), C.inclM.continuous.continuousAt.eventually
      (eventually_im_dual h i C (.refl C.T) hu hd hs), C.inclM.continuous.continuousAt.eventually
      ((hu.isOpenMap _ (isOpen_lt continuous_snd.abs (continuous_const (y := δ)))).mem_nhds
        ⟨(p₀, 0), by simpa using hδ, hp₀⟩)] with x h1 h2 ⟨⟨p, t⟩, ht, h3⟩ hx
  refine ⟨(p, t), (hsign p t ht).2.1 ?_, h3.symm⟩
  rw [h3]
  exact (h2 (.inl x) rfl).2 h1 fun h' => hx ((h.eq_neg_one_iff x).1 h')

/-- The gluing map of two closures on the lower side. -/
theorem IsReglued.apply_of_mem_rMinus (hT : γ.tori = ∅) (i : Fin γ.numAnnuli) (C : γ.Closure oY)
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S}
    {Ψ : Y ≃ Z} (h : IsReglued u v φ Ψ) (hd : IsDual C.dual u) {w : M → Z} (hw : Continuous w)
    (hΨ : ∀ x ∉ γ.rMinus, Ψ (C.inclM x) = w x) {x₀ : M} (hx₀ : x₀ ∈ γ.rMinus) {p : S}
    (hp : u (p, 0) = C.inclM x₀) : v (φ p, 0) = w x₀ := by
  have hne : (𝓝[γ.rMinusᶜ] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <|
    closure_mono (fun x hx hx' => ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1
      (γ.boundary_eq.superset (.inl (.inl (.inr hx')))) hx) ((𝓡∂ 3).dense_interior x₀)
  refine tendsto_nhds_unique (h.tendsto_of_pos (l := 𝓝[γ.rMinusᶜ] x₀) (y := C.inclM) ?_ ?_)
    ((hw.continuousAt.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (hΨ x hx).symm))
  · rw [hp]
    exact C.inclM.continuous.continuousAt.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_iff.2
      (eventually_exists_pos hT i C h.isOpenEmbedding_source hd hx₀)

end Closure

end FurtherProofs.InstantonKnot
