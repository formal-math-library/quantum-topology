/-
The closed form of a cocycle of a triangulation, by a partition of unity.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.SimplexForm
import Canon.Lemmas.Gauge.TorsionExistence.Chase

/-!
# The closed form of a cocycle

A partition of unity subordinate to the open stars of the vertices of a triangulation carries a
cocycle with coefficients in the parallel sections through the complex of families of forms to a
closed form, which corresponds to the cocycle.  Near a closed simplex its coordinates in the
extended frame are the multiples of the form of the simplex by the coordinates of the cocycle.

## Main definitions and results

* `Gauge.IsReidemeisterTorsion.frameZigzag A ρ θ p`: the forms of degree `p`.
* `Gauge.IsReidemeisterTorsion.isDeRhamCocycle_frameZigzag`: they correspond to the cocycle.
* `Gauge.IsReidemeisterTorsion.frameCoord_frameZigzag`: the coordinates near a simplex.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace IsReidemeisterTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {N : ℕ}

/-- The forms of degree `p` of a family of forms of degree zero: each is the covariant derivative
of the homotopy of those of lower degree. -/
def frameZigzag (A : Connection I M G) (ρ : Fin N → M → ℝ)
    (θ : Finset (Fin N) → (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸) :
    (p : ℕ) → Finset (Fin N) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸
  | 0 => θ
  | p + 1 => fun s => A.covariantExtDeriv (formHomotopy ρ (frameZigzag A ρ θ p) s)

variable {r : ℕ} {A : Connection I M G}
  {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {ρ : Fin T.numVertices → M → ℝ} {c : Finset (Fin T.numVertices) → Fin r → ℝ} {p m : ℕ}

/-- The homotopy of a family of forms on the open stars is one. -/
theorem IsStarFamily.formHomotopy (hρ : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ w))
    (hsupp : ∀ w, tsupport (ρ w) ⊆ openStarB T {w})
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : IsStarFamily G T (m + 1) θ) : IsStarFamily G T m (formHomotopy ρ θ) := fun s hs => by
  rw [formHomotopy_eq_sum]
  refine isLieForm_sum _ fun w hw => IsLieForm.smul _ ((h _ ?_).funSMul (hρ w) fun y hy => ?_)
  · rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hw), hs]
  · by_cases hyw : y ∈ tsupport (ρ w)
    · exact Or.inl (openStarB_insert T w s ▸ ⟨hsupp w hyw, hy⟩)
    · exact Or.inr hyw

omit [IsManifold I ∞ M] in
/-- The alternating sums of the homotopy of a family whose alternating sums vanish are the forms
of the family. -/
theorem cechSum_formHomotopy (hsum : ∀ x, ∑ w, ρ w x = 1)
    (hsupp : ∀ w, tsupport (ρ w) ⊆ openStarB T {w})
    {θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    (h : ∀ s, s.card = m + 1 → ∀ x ∈ openStarB T s, cechSum θ s x = 0)
    {s : Finset (Fin T.numVertices)} (hs : s.card = m) {x : M} (hx : x ∈ openStarB T s) :
    cechSum (formHomotopy ρ θ) s x = θ s x := by
  rw [cechSum_apply]
  refine cechSum_cechHomotopy (hsum x) fun w hw hwx => ?_
  rw [← cechSum_apply]
  exact h _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hw), hs]) x
    (openStarB_insert T w s ▸ ⟨hsupp w (subset_tsupport _ hwx), hx⟩)

variable [FiniteDimensional ℝ 𝔸] [I.Boundaryless] (hA : HasLocalFrames A B r)
  (hFS : IsFrameSystem A B T e g) (hρ : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ w))
  (hsupp : ∀ w, tsupport (ρ w) ⊆ openStarB T {w})
include hA hFS hρ hsupp

/-- The forms of a cochain are smooth on the open stars. -/
theorem isStarFamily_frameZigzag (c : Finset (Fin T.numVertices) → Fin r → ℝ) :
    ∀ p m : ℕ, IsStarFamily G T (m + 1) (frameZigzag A ρ (frameForm e c) p)
  | 0, _ => fun _ hs x hx => (IsFrameSystem.isLieForm_frameForm_covariant hA hFS c
      (mem_faces_of_card hs hx)).1 x hx
  | p + 1, m => fun s hs => hA.isLieForm_covariantExtDeriv (isOpen_openStar T s)
      (((isStarFamily_frameZigzag c p (m + 1)).formHomotopy hρ hsupp) s hs)

/-- They are annihilated by the covariant derivative. -/
theorem covariantExtDeriv_frameZigzag (c : Finset (Fin T.numVertices) → Fin r → ℝ)
    {s : Finset (Fin T.numVertices)} (hs : s.card = m + 1) {x : M} (hx : x ∈ openStarB T s) :
    ∀ p : ℕ, A.covariantExtDeriv (frameZigzag A ρ (frameForm e c) p s) x = 0
  | 0 => (IsFrameSystem.isLieForm_frameForm_covariant hA hFS c (mem_faces_of_card hs hx)).2 x hx
  | p + 1 => hA.covariantExtDeriv_covariantExtDeriv (isOpen_openStar T s)
      ((isStarFamily_frameZigzag hA hFS hρ hsupp c p (m + 1)).formHomotopy hρ hsupp s hs) hx

section Cocycle

variable (hsum : ∀ x, ∑ w, ρ w x = 1)
include hsum

/-- The alternating sums of the forms of a cocycle vanish. -/
theorem cechSum_frameZigzag (hc : ∀ t ∈ faces T, t.card = p + m + 2 → frameCoboundary g c t = 0)
    {s : Finset (Fin T.numVertices)} (hs : s.card = m + 2) {x : M} (hx : x ∈ openStarB T s) :
    cechSum (frameZigzag A ρ (frameForm e c) p) s x = 0 := by
  induction p generalizing m s x with
  | zero =>
    have hsf := mem_faces_of_card (n := m + 1) hs hx
    rw [frameZigzag, hFS.cechSum_frameForm c hsf (by omega) hx]
    ext w
    simp [frameForm, hc s hsf (by omega)]
  | succ p ih =>
    have h := ((isStarFamily_frameZigzag hA hFS hρ hsupp c p (m + 1)).formHomotopy hρ
      hsupp).covariantExtDeriv_cechSum (A := A) hs hx
    rw [covariantExtDeriv_congr_of_eqOn (isOpen_openStar T s) (fun y hy =>
        cechSum_formHomotopy hsum hsupp (fun u hu z hz => ih (m := m + 1)
          (fun t ht htc => hc t ht (by omega)) hu hz) hs hy) hx,
      covariantExtDeriv_frameZigzag hA hFS hρ hsupp c (m := m + 1) hs hx] at h
    rw [cechSum_apply]
    exact h.symm

/-- **The forms of a cocycle correspond to it.** -/
theorem isDeRhamCocycle_frameZigzag
    (hc : ∀ t ∈ faces T, t.card = p + m + 2 → frameCoboundary g c t = 0) :
    IsDeRhamCocycle A T e p m (frameZigzag A ρ (frameForm e c) p) c := by
  induction p generalizing m with
  | zero => exact fun s _ _ x _ => rfl
  | succ p ih =>
    have hc' : ∀ t ∈ faces T, t.card = p + (m + 1) + 2 → frameCoboundary g c t = 0 :=
      fun t ht htc => hc t ht (by omega)
    refine ⟨formHomotopy ρ (frameZigzag A ρ (frameForm e c) p), fun s hs hsc x hx => ?_,
      (ih hc').congr (fun s hs x hx => ?_) fun _ _ _ => rfl⟩
    · have h := (isStarFamily_frameZigzag hA hFS hρ hsupp c p (m + 1)).formHomotopy hρ hsupp s hsc
        x hx
      exact ⟨h.1, h.2, rfl⟩
    · exact (cechSum_formHomotopy hsum hsupp (fun u hu z hz =>
        cechSum_frameZigzag hA hFS hρ hsupp hsum hc' hu hz) hs hx).symm

end Cocycle

omit [FiniteDimensional ℝ 𝔸] [I.Boundaryless] hA hρ hsupp in
/-- On the open star of a simplex the extended functions are the functions of the frame. -/
theorem IsFrameSystem.simplexFrame_self {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) {x : M}
    (hx : x ∈ openStarB T s) (i : Fin r) : simplexFrame e g s i x = e s i x := by
  have h : ∀ j, g s s i j = if i = j then 1 else 0 := fun j => by
    rw [← (hFS.1 s hs).2.2 x hx i j, hFS.2 s hs s hs Subset.rfl x hx j]
    exact (bilin_sum_smul ((hFS.1 s hs).2.2 x hx) (g s s · j) i).symm
  rw [hFS.simplexFrame_eq hs Subset.rfl (nonempty_of_mem_faces hs) hx]
  simp [h]

/-- **The coordinates near a simplex** of the forms of a cochain. -/
theorem frameCoord_frameZigzag {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) (i : Fin r) :
    ∀ (p : ℕ) (t : Finset (Fin T.numVertices)), t ⊆ s → t.Nonempty → t.card + p = s.card →
      ∀ x ∈ openStarB T t, (∀ w ∉ s, x ∉ tsupport (ρ w)) →
        frameCoord B (simplexFrame e g s i) (frameZigzag A ρ (frameForm e c) p t) x =
          c s i • simplexForm I ρ s p t x
  | 0, t, hts, _, htc, x, hx, _ => by
    obtain rfl := Finset.eq_of_subset_of_card_le hts (by omega)
    ext w
    rw [frameCoord_apply, hFS.simplexFrame_self hs hx]
    refine (bilin_sum_smul ((hFS.1 t hs).2.2 x hx) (c t) i).trans ?_
    simp [simplexForm]
  | p + 1, t, hts, ht, htc, x, hx, hxs => by
    have hU : IsOpen (openStarB T t ∩ ⋂ w ∈ sᶜ, (tsupport (ρ w))ᶜ) :=
      (isOpen_openStar T t).inter
        (isOpen_biInter_finset fun w _ => (isClosed_tsupport _).isOpen_compl)
    have h1 : ∀ y ∈ openStarB T t ∩ ⋂ w ∈ sᶜ, (tsupport (ρ w))ᶜ,
        frameCoord B (simplexFrame e g s i)
          (formHomotopy ρ (frameZigzag A ρ (frameForm e c) p) t) y =
            (c s i • formHomotopy ρ (simplexForm I ρ s p) t) y := by
      rintro y ⟨hy, hys⟩
      ext v
      simp only [formHomotopy, cechHomotopy, frameCoord_apply, Pi.smul_apply,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, map_sum, map_smul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      by_cases hwy : ρ w y = 0
      · simp [hwy]
      have hws : w ∈ s := by_contra fun h => mem_iInter₂.1 hys w (Finset.mem_compl.2 h)
        (subset_tsupport _ hwy)
      have h2 := congrArg (fun F : TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ => F v)
        (frameCoord_frameZigzag hs i p (insert w t) (Finset.insert_subset hws hts)
          (Finset.insert_nonempty w t) (by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hw)]
            omega) y (openStarB_insert T w t ▸ ⟨hsupp w (subset_tsupport _ hwy), hy⟩)
          (by simpa using hys))
      rw [← smul_comm]
      exact congrArg _ h2
    obtain ⟨m, hm⟩ : ∃ m, t.card = m + 1 := ⟨t.card - 1, by have := ht.card_pos; omega⟩
    rw [frameZigzag, ← hFS.extDeriv_frameCoord_simplexFrame hs hts ht Subset.rfl i hA
      (isOpen_openStar T t) ((isStarFamily_frameZigzag hA hFS hρ hsupp c p (m + 1)).formHomotopy hρ
        hsupp t hm) hx, Manifold.extDeriv_congr_of_eqOn hU h1 ⟨hx, by simpa using hxs⟩,
      Manifold.extDeriv_smul]
    rfl

end IsReidemeisterTorsion

end

end Gauge
