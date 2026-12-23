/-
Linking numbers after sliding a component of a link over another one.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.Kirby.BandSumLinking
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Linking numbers and handle slides

Let `L` be a link in the 3-sphere, reoriented by `ε`, let `T` be a tube of the reoriented link,
and let the component `e i` of a second link `L'` be a band sum of the component `i` of the
reoriented link and the parallel of the component `j` with respect to `T`, all other components
of `L` being kept in `L'`.  Then the linking number of the new component with a kept component
`k` is the sum of the linking numbers of the components `i` and `j` with `k`, for `k = j` the sum
of the linking number of `i` and `j` and the linking number of `j` with its parallel
(`Kirby.sphereLinkingNumber_slide`).  For framed links, with the framing `n_j` as the linking
number of the component `j` with its parallel and the framing `n_i + n_j + 2 lk(L_i, L_j)` of the
new component, the linking matrix changes by adding the row and the column `j` to the row and the
column `i`, up to signs, and its determinant does not change.

## Main results

* `Knot.Tube.sectionLink`: the link of the curves `t ↦ T k (t, w k)` of a tube; it is isotopic to
  the link of the tube (`Knot.Tube.isotopic_sectionLink`), so that replacing a component by its
  parallel does not change the linking numbers with the other components.
* `Kirby.sphereLinkingNumber_bandSum_of_ne`: linking numbers add under band sums, for components
  of links with any number of components.
* `Kirby.sphereLinkingNumber_slide`: the linking numbers of a slid component, the band sum
  following the two curves in the sense that it cannot run backwards along an arc of them.
* `Kirby.sphereLinkingNumber_slide_of_codirected`: the same when the velocities of the band sum
  are positive multiples of the velocities of the two curves wherever they meet.
* `Kirby.exists_sign_slide`: the framing and the linking numbers of the new component of a framed
  link after a handle slide, with the two signs of the reorientation.
* `Kirby.submatrix_linkingMatrix_of_sign_slide`: the linking matrix after the slide, in terms
  of the linking matrix before it and the two signs.
* `Kirby.det_linkingMatrix_slide`: the determinant of the linking matrix does not change.
* `Kirby.linkingFormValues_linkingMatrix_of_sign_slide`: the values of the linking form of the
  linking matrix do not change.

Nothing here depends on the definitions of band sums and handle slides, so that the results can
be used to test them.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The link whose `k`-th component is the curve `t ↦ T k (t, w k)` of the tube `T`: the `k`-th
component of the link of the tube pushed to the point `w k` of the disc. -/
def sectionLink (T : Tube L) (w : Fin n → ℂ) : Link (𝓡 3) M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun k t := T k (t, w k)
  contMDiff' k := contMDiff_comp_curve (T.contMDiff k) contDiff_id contDiff_const
  periodic' k t := T.periodic k t _
  mfderiv_ne_zero' k t :=
    mfderiv_comp_ne_zero (T.contMDiff k) (hasDerivAt_id t) (hasDerivAt_const t (w k))
      (Or.inl one_ne_zero) (T.mfderiv_injective k _)
  injective' _ _ _ _ h := ⟨(T.injective h).1, (T.injective h).2.2⟩

/-- The components of the link of the curves `t ↦ T k (t, w k)`. -/
theorem sectionLink_apply (T : Tube L) (w : Fin n → ℂ) (k : Fin n) (t : ℝ) :
    T.sectionLink w k t = T k (t, w k) := rfl

/-- Pushing the components of the link of a tube inside the tube is an isotopy: the link of the
curves `t ↦ T k (t, w k)` is isotopic to the link of the tube. -/
theorem isotopic_sectionLink (T : Tube L) (w : Fin n → ℂ) : L.IsotopicB (T.sectionLink w) := by
  have hF : Link.IsSmoothFamily fun u : ℝ => T.sectionLink fun k => (u : ℂ) * w k := by
    intro k
    show ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => T k (p.2, (p.1 : ℂ) * w k)
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact (T.contMDiff k).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 (h1.mul contDiff_const)))
  have h := Link.isotopic_of_isSmoothFamily hF 0 1
  have h0 : (T.sectionLink fun k => ((0 : ℝ) : ℂ) * w k) = L :=
    Link.ext fun k t => by simp [sectionLink_apply, T.core]
  have h1 : (T.sectionLink fun k => ((1 : ℝ) : ℂ) * w k) = T.sectionLink w :=
    Link.ext fun k t => by simp [sectionLink_apply]
  rwa [h0, h1] at h

end Tube

end Knot

namespace Kirby

/-- The embedding of `Fin 2` into `Fin n` with the two different values `a` and `c`. -/
def pairEmbedding {n : ℕ} (a c : Fin n) (h : a ≠ c) : Fin 2 ↪ Fin n where
  toFun := ![a, c]
  inj' := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all

/-- **Linking numbers add under band sums**, for components of links of the 3-sphere with any
number of components.  Let the component `c` of `L`, the component `c₁` of `L₁` and the component
`c₂` of `L₂` be the same curve `C`, and let the component `a` of `L` be a band sum of the
components `a₁` of `L₁` and `a₂` of `L₂` along a band that `C` misses, running along both in their
directions.  Then the linking number of the components `a` and `c` of `L` is the sum of the
linking numbers of `a₁` and `c₁` in `L₁` and of `a₂` and `c₂` in `L₂`. -/
theorem sphereLinkingNumber_bandSum_of_ne {n n₁ n₂ : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {L₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₂} {a c : Fin n}
    {a₁ c₁ : Fin n₁} {a₂ c₂ : Fin n₂} (hac : a ≠ c) (hac₁ : a₁ ≠ c₁) (hac₂ : a₂ ≠ c₂)
    {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hC₁ : L₁ c₁ = L c)
    (hC₂ : L₂ c₂ = L c) (hb : ContDiff ℝ 1 fun q => (b q : EuclideanSpace ℝ (Fin 4)))
    (hbi : InjOn b (Icc 0 1)) (hb₁ : ∀ t ∈ Icc (0 : ℝ) 1, b (0, t) ∈ range (L₁ a₁))
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) ∈ range (L₂ a₂))
    (hdisj : Disjoint (range (L₁ a₁)) (range (L₂ a₂)))
    (hsub : range (L a) ⊆ range (L₁ a₁) ∪ b '' Icc 0 1 ∪ range (L₂ a₂))
    (h₁ : range (L₁ a₁) \ b '' {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L a))
    (h₂ : range (L₂ a₂) \ b '' {q | q.1 = 1 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L a))
    (hd₁ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, L a (μ t) = L₁ a₁ (ν t)) → μ 0 ≤ μ 1)
    (hd₂ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, L a (μ t) = L₂ a₂ (ν t)) → μ 0 ≤ μ 1)
    (hCb : ∀ u, L c u ∉ b '' Icc 0 1) :
    L.sphereLinkingNumber a c = L₁.sphereLinkingNumber a₁ c₁ + L₂.sphereLinkingNumber a₂ c₂ := by
  have h := sphereLinkingNumber_bandSum (L := L.sublink (pairEmbedding a c hac))
    (L₁ := L₁.sublink (pairEmbedding a₁ c₁ hac₁)) (L₂ := L₂.sublink (pairEmbedding a₂ c₂ hac₂))
    (b := b) hC₁ hC₂ hb hbi hb₁ hb₂ hdisj hsub h₁ h₂ hd₁ hd₂ hCb
  rw [Knot.Link.sphereLinkingNumber_sublink, Knot.Link.sphereLinkingNumber_sublink,
    Knot.Link.sphereLinkingNumber_sublink] at h
  exact h

/-- **Linking numbers of a slid component.** Let `L` and `L'` be links of the 3-sphere whose
components are matched by `e`, all components of `L` other than `i` being kept in `L'`.  Let `ε`
reorient `L`, let `T` be a tube of the reoriented link, and let the component `e i` of `L'` be a
band sum of the reoriented component `i` and the parallel of the component `j` with respect to
`T`, along a band `b` that misses the other components and running along both in their
directions.  Then for every `k ≠ i` the linking number of the components `e i` and `e k` of `L'`
is, up to the sign of the reorientation of `k`, the sum of the linking number of the reoriented
components `i` and `k` and of the linking number of the reoriented components `j` and `k`; for
`k = j` the latter is replaced by the linking number of the component `j` and its parallel. -/
theorem sphereLinkingNumber_slide {m n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (e : Fin m ≃ Fin n)
    {i j : Fin m} (hkeep : ∀ k, k ≠ i → L' (e k) = L k) (ε : Fin m → Bool)
    (T : Knot.Tube (L.reorient ε)) {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hbk : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ range (L k))
    (hb : ContDiff ℝ 1 fun q => (b q : EuclideanSpace ℝ (Fin 4))) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ t ∈ Icc (0 : ℝ) 1, b (0, t) ∈ range (L.reorient ε i))
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) ∈ range (T.parallel j 0))
    (hsub : range (L' (e i)) ⊆ range (L.reorient ε i) ∪ b '' Icc 0 1 ∪ range (T.parallel j 0))
    (h₁ : range (L.reorient ε i) \ b '' {q | q.1 = 0 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L' (e i)))
    (h₂ : range (T.parallel j 0) \ b '' {q | q.1 = 1 ∧ q.2 ∈ Ioo 0 1} ⊆ range (L' (e i)))
    (hd₁ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, L' (e i) (μ t) = L.reorient ε i (ν t)) → μ 0 ≤ μ 1)
    (hd₂ : ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
      StrictMonoOn ν (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, L' (e i) (μ t) = T.parallel j 0 (ν t)) → μ 0 ≤ μ 1)
    {k : Fin m} (hk : k ≠ i) :
    L'.sphereLinkingNumber (e i) (e k) =
      (bif ε k then (-1 : ℤ) else 1) * ((L.reorient ε).sphereLinkingNumber i k +
        if k = j then (T.corePair j).sphereLinkingNumber 0 1
        else (L.reorient ε).sphereLinkingNumber j k) := by
  have hek : e i ≠ e k := fun h => hk (e.injective h).symm
  -- the reoriented component `i` together with the component `k` in its own direction
  set ε₁ : Fin m → Bool := Function.update ε k false with hε₁
  have hA₁i : L.reorient ε₁ i = L.reorient ε i := by
    funext t
    rw [Knot.Link.reorient_apply, Knot.Link.reorient_apply, hε₁,
      Function.update_of_ne (Ne.symm hk)]
  have hA₁k : L.reorient ε₁ k = L' (e k) := by
    funext t
    rw [Knot.Link.reorient_apply, hε₁, Function.update_self, Knot.Link.flip_false, hkeep k hk]
  have hsum₁ : (L.reorient ε₁).sphereLinkingNumber i k =
      (bif ε k then (-1 : ℤ) else 1) * (L.reorient ε).sphereLinkingNumber i k := by
    rw [Knot.Link.sphereLinkingNumber_reorient, Knot.Link.sphereLinkingNumber_reorient, hε₁,
      Function.update_of_ne (Ne.symm hk), Function.update_self]
    cases ε k <;> cases ε i <;> simp
  have hdisj : Disjoint (range (L.reorient ε i)) (range (T.parallel j 0)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have h : T j (t, 1) = T i (s, 0) := by
      rw [T.core]
      exact ht
    exact one_ne_zero (T.injective h).2.1
  have hCb : ∀ u, L' (e k) u ∉ b '' Icc 0 1 := by
    rintro u ⟨p, hp, hpu⟩
    exact hbk p hp k hk ⟨u, (congrFun (hkeep k hk) u).symm.trans hpu.symm⟩
  by_cases hkj : k = j
  · subst hkj
    -- the parallel together with the component `k` in its own direction
    have hA₂1 : (T.corePair k).reorient ![ε k, false] 1 = T.parallel k 0 := by
      funext t
      rw [Knot.Link.reorient_apply]
      simp [Knot.Link.flip_false]
    have hA₂0 : (T.corePair k).reorient ![ε k, false] 0 = L' (e k) := by
      funext t
      rw [Knot.Link.reorient_apply, Knot.Tube.corePair_zero, Knot.Link.reorient_apply]
      simp [Knot.Link.flip_flip, hkeep k hk]
    have hlk : ((T.corePair k).reorient ![ε k, false]).sphereLinkingNumber 1 0 =
        (bif ε k then (-1 : ℤ) else 1) * (T.corePair k).sphereLinkingNumber 0 1 := by
      rw [Knot.Link.sphereLinkingNumber_reorient, (T.corePair k).sphereLinkingNumber_symm 1 0]
      simp
    have h := sphereLinkingNumber_bandSum_of_ne (L := L') (L₁ := L.reorient ε₁)
      (L₂ := (T.corePair k).reorient ![ε k, false]) (a := e i) (c := e k) (a₁ := i) (c₁ := k)
      (a₂ := 1) (c₂ := 0) hek (Ne.symm hk) (by decide) hA₁k hA₂0 hb hbi
      (by rw [hA₁i]; exact hb₁) (by rw [hA₂1]; exact hb₂) (by rw [hA₁i, hA₂1]; exact hdisj)
      (by rw [hA₁i, hA₂1]; exact hsub) (by rw [hA₁i]; exact h₁) (by rw [hA₂1]; exact h₂)
      (by rw [hA₁i]; exact hd₁) (by rw [hA₂1]; exact hd₂) hCb
    rw [h, hsum₁, hlk, if_pos rfl, mul_add]
  · -- the link of the tube with the component `j` replaced by its parallel and the component
    -- `k` in its own direction
    set w : Fin m → ℂ := fun a => if a = j then 1 else 0 with hw
    set δ : Fin m → Bool := Function.update (fun _ => false) k (ε k) with hδ
    have hδj : δ j = false := by
      rw [hδ, Function.update_of_ne (Ne.symm hkj)]
    have hδk : δ k = ε k := by
      rw [hδ, Function.update_self]
    have hSj : (T.sectionLink w).reorient δ j = T.parallel j 0 := by
      funext t
      rw [Knot.Link.reorient_apply, hδj, Knot.Link.flip_false, Knot.Tube.sectionLink_apply, hw]
      simp [Knot.Tube.parallel]
    have hSk : (T.sectionLink w).reorient δ k = L' (e k) := by
      funext t
      have hwk : w k = 0 := if_neg hkj
      rw [Knot.Link.reorient_apply, hδk, Knot.Tube.sectionLink_apply, hwk, T.core,
        Knot.Link.reorient_apply, Knot.Link.flip_flip, hkeep k hk]
    have hSlk : ((T.sectionLink w).reorient δ).sphereLinkingNumber j k =
        (bif ε k then (-1 : ℤ) else 1) * (L.reorient ε).sphereLinkingNumber j k := by
      rw [Knot.Link.sphereLinkingNumber_reorient,
        ← (T.isotopic_sectionLink w).sphereLinkingNumber_eq, hδj, hδk]
      simp
    have h := sphereLinkingNumber_bandSum_of_ne (L := L') (L₁ := L.reorient ε₁)
      (L₂ := (T.sectionLink w).reorient δ) (a := e i) (c := e k) (a₁ := i) (c₁ := k) (a₂ := j)
      (c₂ := k) hek (Ne.symm hk) (Ne.symm hkj) hA₁k hSk hb hbi (by rw [hA₁i]; exact hb₁)
      (by rw [hSj]; exact hb₂) (by rw [hA₁i, hSj]; exact hdisj) (by rw [hA₁i, hSj]; exact hsub)
      (by rw [hA₁i]; exact h₁) (by rw [hSj]; exact h₂) (by rw [hA₁i]; exact hd₁)
      (by rw [hSj]; exact hd₂) hCb
    rw [h, hsum₁, hSlk, if_neg hkj, mul_add]


/-- The image of a knot, a link with one component, is the image of its curve. -/
theorem carrier_eq_range_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (K : Knot.Link I M 1) : K.carrier = range (K 0) := by
  ext x
  rw [Knot.Link.mem_carrier]
  constructor
  · rintro ⟨a, t, h⟩
    exact ⟨t, by rw [← h, Subsingleton.elim a 0]⟩
  · rintro ⟨t, h⟩
    exact ⟨0, t, h⟩

/-- Two components of a link of the 3-sphere that are also components of a second link have the
same linking number in both. -/
theorem sphereLinkingNumber_eq_of_eq {m n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {k l : Fin m}
    {k' l' : Fin n} (hkl : k ≠ l) (hk : L' k' = L k)
    (hl : L' l' = L l) : L'.sphereLinkingNumber k' l' = L.sphereLinkingNumber k l := by
  have hkl' : k' ≠ l' := by
    rintro rfl
    obtain ⟨h, -⟩ := L.injective (i := k) (j := l) (s := 0) (t := 0) (by rw [← hk, ← hl])
    exact hkl h
  have h : L'.sublink (pairEmbedding k' l' hkl') = L.sublink (pairEmbedding k l hkl) := by
    refine Knot.Link.ext (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
    · exact congrFun hk t
    · exact congrFun hl t
  have h2 := congrArg (fun P => P.sphereLinkingNumber 0 1) h
  simp only [Knot.Link.sphereLinkingNumber_sublink] at h2
  exact h2

/-- The velocity of a component of a link of the 3-sphere vanishes nowhere. -/
theorem mfderiv_apply_one_ne_zero {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) ≠ 0 := by
  intro h
  exact L.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h)

/-- **Linking numbers of a slid component**, for a band sum whose velocities point along the two
curves.  Let `L` and `L'` be links of the 3-sphere whose components are matched by `e`, all
components of `L` other than `i` being kept in `L'`.  Let `ε` reorient `L`, let `T` be a tube of
the reoriented link, and let `b` be a smooth map of the plane that is injective on the closed unit
square, misses the kept components there and meets the reoriented component `i` and the parallel
of the component `j` exactly in the edges `{0} × [0, 1]` and `{1} × [0, 1]`.  Let the component
`e i` of `L'` run inside the union of the two curves and the band, contain both curves except the
open edges of the band, and have at every common point with one of the two curves a velocity that
is a positive multiple of the velocity of that curve.  Then for every `k ≠ i` the linking number
of the components `e i` and `e k` of `L'` is, up to the sign of the reorientation of `k`, the sum
of the linking numbers of the reoriented components `i` and `k` and `j` and `k`; for `k = j` the
latter is replaced by the linking number of the component `j` and its parallel. -/
theorem sphereLinkingNumber_slide_of_codirected {m n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (e : Fin m ≃ Fin n)
    {i j : Fin m} (hkeep : ∀ k, k ≠ i → L' (e k) = L k) (ε : Fin m → Bool)
    (T : Knot.Tube (L.reorient ε)) {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hbk : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ range (L k))
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ ((L.reorient ε).component i).carrier ↔ p.1 = 0)
    (hb₂ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ (T.parallel j).carrier ↔ p.1 = 1)
    (hsub : (L'.component (e i)).carrier ⊆
      ((L.reorient ε).component i).carrier ∪ b '' Icc 0 1 ∪ (T.parallel j).carrier)
    (h₁ : ((L.reorient ε).component i).carrier \ b '' {p | p.1 = 0 ∧ p.2 ∈ Ioo 0 1} ⊆
      (L'.component (e i)).carrier)
    (h₂ : (T.parallel j).carrier \ b '' {p | p.1 = 1 ∧ p.2 ∈ Ioo 0 1} ⊆
      (L'.component (e i)).carrier)
    (hc₁ : ∀ s t : ℝ, L'.component (e i) 0 s = (L.reorient ε).component i 0 t →
      ∃ c : ℝ, 0 < c ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L'.component (e i) 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((L.reorient ε).component i 0) t (1 : ℝ))
    (hc₂ : ∀ s t : ℝ, L'.component (e i) 0 s = T.parallel j 0 t →
      ∃ c : ℝ, 0 < c ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L'.component (e i) 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.parallel j 0) t (1 : ℝ))
    {k : Fin m} (hk : k ≠ i) :
    L'.sphereLinkingNumber (e i) (e k) =
      (bif ε k then (-1 : ℤ) else 1) * ((L.reorient ε).sphereLinkingNumber i k +
        if k = j then (T.corePair j).sphereLinkingNumber 0 1
        else (L.reorient ε).sphereLinkingNumber j k) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  simp only [Knot.Link.carrier_component, carrier_eq_range_zero (T.parallel j)] at hsub h₁ h₂
  have hbC : ContDiff ℝ 1 fun q => (b q : EuclideanSpace ℝ (Fin 4)) :=
    (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hb)).of_le (by simp)
  have hb₁' : ∀ t ∈ Icc (0 : ℝ) 1, b (0, t) ∈ range ((L.reorient ε) i) := by
    intro t ht
    have h := (hb₁ (0, t) ⟨⟨le_rfl, ht.1⟩, ⟨zero_le_one, ht.2⟩⟩).2 rfl
    rwa [Knot.Link.carrier_component] at h
  have hb₂' : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) ∈ range (T.parallel j 0) := by
    intro t ht
    have h := (hb₂ (1, t) ⟨⟨zero_le_one, ht.1⟩, ⟨le_rfl, ht.2⟩⟩).2 rfl
    rwa [carrier_eq_range_zero] at h
  have hdir : ∀ {n' : ℕ} (P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (a : Fin n'),
      (∀ s t : ℝ, L' (e i) s = P a t →
        ∃ c : ℝ, 0 < c ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L' (e i)) s (1 : ℝ) =
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (P a) t (1 : ℝ)) →
      ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
        StrictMonoOn ν (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, L' (e i) (μ t) = P a (ν t)) →
        μ 0 ≤ μ 1 := by
    intro n' P a hco μ ν hμ hν hνm h
    exact le_of_comp_eq_of_mfderiv_eq_smul
      (f := ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)))
      (fun x => Manifold.mdifferentiableAt_coe_sphere (n := 3) x) Subtype.val_injective
      (fun x => injective_mvfderiv_subtypeVal_sphere x)
      (fun t => (L'.contMDiff (e i)).mdifferentiableAt (by simp))
      (fun t => (P.contMDiff a).mdifferentiableAt (by simp))
      (mfderiv_apply_one_ne_zero P a) hco hμ hν hνm h
  exact sphereLinkingNumber_slide e hkeep ε T hbk hbC hbi hb₁' hb₂' hsub h₁ h₂
    (hdir (L.reorient ε) i hc₁) (hdir (T.parallel j) 0 hc₂) hk

/-- **The framing and the linking numbers of a slid component.** Let `L` and `L'` be framed links
of the 3-sphere whose components are matched by `e`, all components of `L` other than `i` being
kept in `L'` with their framings.  Let `ε` reorient `L`, let `T` be a tube of the reoriented link
whose parallel of the component `j` has linking number `n_j` with it, and let the component `e i`
of `L'` be a band sum of the reoriented component `i` and this parallel as in
`Kirby.sphereLinkingNumber_slide_of_codirected`, with framing `n_i + n_j + 2 lk(L_i, L_j)` for the
reoriented components.  Then there are signs `s` and `t` such that, in terms of the linking
numbers of `L` itself, the new framing is `n_i + n_j + 2 s t lk(L_i, L_j)`, the linking number of
the new component with the component `j` is `s lk(L_i, L_j) + t n_j`, and its linking number with
any further component `k` is `s lk(L_i, L_k) + t lk(L_j, L_k)`. -/
theorem exists_sign_slide {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (e : Fin m ≃ Fin n) {i j : Fin m} (hij : i ≠ j)
    (hkeep : ∀ k, k ≠ i → L'.toLink (e k) = L.toLink k ∧ L'.framing (e k) = L.framing k)
    (ε : Fin m → Bool) (T : Knot.Tube (L.toLink.reorient ε))
    {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hfr : (T.corePair j).sphereLinkingNumber 0 1 = L.framing j)
    (hbk : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ range (L.toLink k))
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      b p ∈ ((L.toLink.reorient ε).component i).carrier ↔ p.1 = 0)
    (hb₂ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ (T.parallel j).carrier ↔ p.1 = 1)
    (hsub : (L'.toLink.component (e i)).carrier ⊆
      ((L.toLink.reorient ε).component i).carrier ∪ b '' Icc 0 1 ∪ (T.parallel j).carrier)
    (h₁ : ((L.toLink.reorient ε).component i).carrier \ b '' {p | p.1 = 0 ∧ p.2 ∈ Ioo 0 1} ⊆
      (L'.toLink.component (e i)).carrier)
    (h₂ : (T.parallel j).carrier \ b '' {p | p.1 = 1 ∧ p.2 ∈ Ioo 0 1} ⊆
      (L'.toLink.component (e i)).carrier)
    (hc₁ : ∀ s t : ℝ, L'.toLink.component (e i) 0 s = (L.toLink.reorient ε).component i 0 t →
      ∃ c : ℝ, 0 < c ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L'.toLink.component (e i) 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((L.toLink.reorient ε).component i 0) t (1 : ℝ))
    (hc₂ : ∀ s t : ℝ, L'.toLink.component (e i) 0 s = T.parallel j 0 t →
      ∃ c : ℝ, 0 < c ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L'.toLink.component (e i) 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.parallel j 0) t (1 : ℝ))
    (hfr' : L'.framing (e i) =
      L.framing i + L.framing j + 2 * (L.toLink.reorient ε).sphereLinkingNumber i j) :
    ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      L'.framing (e i) =
        L.framing i + L.framing j + 2 * (s * t * L.toLink.sphereLinkingNumber i j) ∧
      L'.toLink.sphereLinkingNumber (e i) (e j) =
        s * L.toLink.sphereLinkingNumber i j + t * L.framing j ∧
      ∀ k, k ≠ i → k ≠ j → L'.toLink.sphereLinkingNumber (e i) (e k) =
        s * L.toLink.sphereLinkingNumber i k + t * L.toLink.sphereLinkingNumber j k := by
  have hσ : ∀ a, (bif ε a then (-1 : ℤ) else 1) = 1 ∨ (bif ε a then (-1 : ℤ) else 1) = -1 := by
    intro a
    cases ε a <;> simp
  have hσσ : ∀ a, (bif ε a then (-1 : ℤ) else 1) * (bif ε a then (-1 : ℤ) else 1) = 1 := by
    intro a
    cases ε a <;> simp
  have hlk := fun k (hk : k ≠ i) => sphereLinkingNumber_slide_of_codirected e
    (fun k hk => (hkeep k hk).1) ε T hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hk
  refine ⟨bif ε i then -1 else 1, bif ε j then -1 else 1, hσ i, hσ j, ?_, ?_, ?_⟩
  · rw [hfr', Knot.Link.sphereLinkingNumber_reorient]
  · rw [hlk j (Ne.symm hij), if_pos rfl, hfr, Knot.Link.sphereLinkingNumber_reorient]
    linear_combination (bif ε i then (-1 : ℤ) else 1) * L.toLink.sphereLinkingNumber i j * hσσ j
  · intro k hki hkj
    rw [hlk k hki, if_neg hkj, Knot.Link.sphereLinkingNumber_reorient,
      Knot.Link.sphereLinkingNumber_reorient]
    linear_combination ((bif ε i then (-1 : ℤ) else 1) * L.toLink.sphereLinkingNumber i k +
      (bif ε j then (-1 : ℤ) else 1) * L.toLink.sphereLinkingNumber j k) * hσσ k

/-- **The linking matrix after a handle slide.**  Let `L` and `L'` be framed links of the
3-sphere whose components are matched by `e`, all components of `L` other than `i` being kept in
`L'` with their framings, and let `s` and `t` be integers for which the framing and the linking
numbers of the component `e i` of `L'` are as in the conclusion of `Kirby.exists_sign_slide`.
Then the linking matrix of `L'`, relabelled by `e`, agrees with the linking matrix of `L` off the
row and the column `i`, its row `i` is `s` times the row `i` plus `t` times the row `j` of the
linking matrix of `L`, and its entry at `(i, i)` is `n_i + n_j + 2 s t lk(L_i, L_j)`: the
hypotheses of `Matrix.eq_mul_mul_transpose_of_slide`. -/
theorem submatrix_linkingMatrix_of_sign_slide {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (e : Fin m ≃ Fin n) {i j : Fin m} (hij : i ≠ j)
    (hkeep : ∀ k, k ≠ i → L'.toLink (e k) = L.toLink k ∧ L'.framing (e k) = L.framing k)
    {s t : ℤ}
    (hii : L'.framing (e i) =
      L.framing i + L.framing j + 2 * (s * t * L.toLink.sphereLinkingNumber i j))
    (hij' : L'.toLink.sphereLinkingNumber (e i) (e j) =
      s * L.toLink.sphereLinkingNumber i j + t * L.framing j)
    (hik : ∀ k, k ≠ i → k ≠ j → L'.toLink.sphereLinkingNumber (e i) (e k) =
      s * L.toLink.sphereLinkingNumber i k + t * L.toLink.sphereLinkingNumber j k) :
    (∀ k l, k ≠ i → l ≠ i → (L'.toLink.linkingMatrix L'.framing).submatrix e e k l =
      L.toLink.linkingMatrix L.framing k l) ∧
    (∀ k, k ≠ i → (L'.toLink.linkingMatrix L'.framing).submatrix e e i k =
      s * L.toLink.linkingMatrix L.framing i k + t * L.toLink.linkingMatrix L.framing j k) ∧
    (L'.toLink.linkingMatrix L'.framing).submatrix e e i i =
      L.toLink.linkingMatrix L.framing i i + L.toLink.linkingMatrix L.framing j j +
        2 * (s * t * L.toLink.linkingMatrix L.framing i j) := by
  refine ⟨fun k l hk hl => ?_, fun k hk => ?_, ?_⟩
  · rw [Matrix.submatrix_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self, (hkeep k hk).2]
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (fun h => hkl (e.injective h)),
        Knot.Link.linkingMatrix_apply_of_ne _ _ hkl,
        sphereLinkingNumber_eq_of_eq hkl (hkeep k hk).1 (hkeep l hl).1]
  · rw [Matrix.submatrix_apply,
      Knot.Link.linkingMatrix_apply_of_ne _ _ (fun h => hk (e.injective h).symm),
      Knot.Link.linkingMatrix_apply_of_ne _ _ (Ne.symm hk)]
    by_cases hkj : k = j
    · subst hkj
      rw [hij', Knot.Link.linkingMatrix_apply_self]
    · rw [hik k hk hkj, Knot.Link.linkingMatrix_apply_of_ne _ _ (Ne.symm hkj)]
  · rw [Matrix.submatrix_apply, Knot.Link.linkingMatrix_apply_self,
      Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self,
      Knot.Link.linkingMatrix_apply_of_ne _ _ hij, hii]

/-- **The values of the linking form are unchanged by a handle slide.**  Under the hypotheses of
`Kirby.submatrix_linkingMatrix_of_sign_slide`, with signs `s` and `t`, the linking matrices of the
framed links `L` and `L'` have the same values of the linking form (`Matrix.linkingFormValues`):
up to the labelling of the components, the second is congruent to the first by a matrix that is
invertible over the integers. -/
theorem linkingFormValues_linkingMatrix_of_sign_slide {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (e : Fin m ≃ Fin n) {i j : Fin m} (hij : i ≠ j)
    (hkeep : ∀ k, k ≠ i → L'.toLink (e k) = L.toLink k ∧ L'.framing (e k) = L.framing k)
    {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hii : L'.framing (e i) =
      L.framing i + L.framing j + 2 * (s * t * L.toLink.sphereLinkingNumber i j))
    (hij' : L'.toLink.sphereLinkingNumber (e i) (e j) =
      s * L.toLink.sphereLinkingNumber i j + t * L.framing j)
    (hik : ∀ k, k ≠ i → k ≠ j → L'.toLink.sphereLinkingNumber (e i) (e k) =
      s * L.toLink.sphereLinkingNumber i k + t * L.toLink.sphereLinkingNumber j k) :
    (L'.toLink.linkingMatrix L'.framing).linkingFormValues =
      (L.toLink.linkingMatrix L.framing).linkingFormValues := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have htt : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨h0, h1, h2⟩ := submatrix_linkingMatrix_of_sign_slide e hij hkeep hii hij' hik
  rw [← Matrix.linkingFormValues_submatrix (L'.toLink.linkingMatrix L'.framing) e]
  exact Matrix.linkingFormValues_eq_of_slide (Knot.Link.linkingMatrix_isSymm _ _)
    (Matrix.IsSymm.submatrix (Knot.Link.linkingMatrix_isSymm _ _) e) hij hss htt h0 h1 h2

/-- **The determinant of the linking matrix is unchanged by a handle slide.** Under the
hypotheses of `Kirby.exists_sign_slide` the linking matrices of the framed links `L` and `L'` have
the same determinant: up to the labelling of the components, the second is obtained from the
first by multiplying the row and the column `i` by a sign and adding to them the row and the
column `j` times a sign. -/
theorem det_linkingMatrix_slide {m n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (e : Fin m ≃ Fin n) {i j : Fin m} (hij : i ≠ j)
    (hkeep : ∀ k, k ≠ i → L'.toLink (e k) = L.toLink k ∧ L'.framing (e k) = L.framing k)
    (ε : Fin m → Bool) (T : Knot.Tube (L.toLink.reorient ε))
    {b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hfr : (T.corePair j).sphereLinkingNumber 0 1 = L.framing j)
    (hbk : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ range (L.toLink k))
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b) (hbi : InjOn b (Icc 0 1))
    (hb₁ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      b p ∈ ((L.toLink.reorient ε).component i).carrier ↔ p.1 = 0)
    (hb₂ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ (T.parallel j).carrier ↔ p.1 = 1)
    (hsub : (L'.toLink.component (e i)).carrier ⊆
      ((L.toLink.reorient ε).component i).carrier ∪ b '' Icc 0 1 ∪ (T.parallel j).carrier)
    (h₁ : ((L.toLink.reorient ε).component i).carrier \ b '' {p | p.1 = 0 ∧ p.2 ∈ Ioo 0 1} ⊆
      (L'.toLink.component (e i)).carrier)
    (h₂ : (T.parallel j).carrier \ b '' {p | p.1 = 1 ∧ p.2 ∈ Ioo 0 1} ⊆
      (L'.toLink.component (e i)).carrier)
    (hc₁ : ∀ s t : ℝ, L'.toLink.component (e i) 0 s = (L.toLink.reorient ε).component i 0 t →
      ∃ c : ℝ, 0 < c ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L'.toLink.component (e i) 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((L.toLink.reorient ε).component i 0) t (1 : ℝ))
    (hc₂ : ∀ s t : ℝ, L'.toLink.component (e i) 0 s = T.parallel j 0 t →
      ∃ c : ℝ, 0 < c ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L'.toLink.component (e i) 0) s (1 : ℝ) =
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (T.parallel j 0) t (1 : ℝ))
    (hfr' : L'.framing (e i) =
      L.framing i + L.framing j + 2 * (L.toLink.reorient ε).sphereLinkingNumber i j) :
    (L'.toLink.linkingMatrix L'.framing).det = (L.toLink.linkingMatrix L.framing).det := by
  obtain ⟨s, t, hs, ht, hii, hij', hik⟩ := exists_sign_slide e hij hkeep ε T hfr hbk hb hbi hb₁
    hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have htt : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨h0, h1, h2⟩ := submatrix_linkingMatrix_of_sign_slide e hij hkeep hii hij' hik
  rw [← Matrix.det_submatrix_equiv_self e]
  exact Matrix.det_eq_of_slide (Knot.Link.linkingMatrix_isSymm _ _)
    (Matrix.IsSymm.submatrix (Knot.Link.linkingMatrix_isSymm _ _) e) hij hss htt h0 h1 h2

end Kirby
