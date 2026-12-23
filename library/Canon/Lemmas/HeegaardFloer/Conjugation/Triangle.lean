/-
Holomorphic triangles under conjugation.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationIndex
import Canon.Lemmas.HeegaardFloer.Conjugation.Maslov
import Canon.Lemmas.HeegaardFloer.Conjugation.Multiplicity
import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer

/-!
# Conjugate triangles

The antiholomorphic automorphism of the disc that fixes `i` exchanges `-i` and `-1`, so it turns
the edge from `-i` to `i` into the one from `i` to `-1` and keeps the third.  Composed with it and
with an antiholomorphic identification of surfaces, a Whitney triangle for `(a, b, c)` connecting
`x`, `y`, `v` becomes one for the images of `(c, b, a)` connecting the images of `y`, `x`, `v`,
with the same index and multiplicities, and the triangles of a family become those of the
conjugate family.  So the counts of rigid triangles agree.

## Main definitions

* `HeegaardFloer.Conjugation.triangleFlip`, `HeegaardFloer.Conjugation.conjTriangle`: the
  automorphism and the conjugate triangle.
* `HeegaardFloer.Conjugation.conjTriangleFamily`: the conjugate family over the triangle.
* `HeegaardFloer.Conjugation.IsConjugateTriangleCurves`: three families and their conjugates.

## Main results

* `HeegaardFloer.Conjugation.hasTriangleIndex_conjTriangle`: the index.
* `HeegaardFloer.Conjugation.conjTriangle_mem_triangleModuli`: holomorphic triangles.
* `HeegaardFloer.Conjugation.triangleLevelCount_eq`: the counts of rigid triangles.
-/

open Complex Set Metric Filter FloerAnalysis
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace HeegaardFloer
namespace Conjugation

/-- The antiholomorphic automorphism of the disc that fixes `i` and exchanges `-i` and `-1`. -/
def triangleFlip (z : ℂ) : ℂ := vertexShiftFun (conj z)

/-- The automorphism is an involution of the closed disc. -/
theorem triangleFlip_triangleFlip {z : ℂ} (hz : ‖z‖ ≤ 1) :
    triangleFlip (triangleFlip z) = z := by
  have hcz : ‖conj z‖ ≤ 1 := by simpa using hz
  have h1 := vertexShift_den_ne_zero hcz
  have e1 : vertexShiftFun (conj z) * (1 - 2 * I - I * conj z) = I + (1 + 2 * I) * conj z :=
    div_mul_cancel₀ _ h1
  have hs : ‖conj (vertexShiftFun (conj z))‖ ≤ 1 := by
    simpa using norm_vertexShiftFun_le hcz
  have h2 := vertexShift_den_ne_zero hs
  have e1' := congrArg (starRingEnd ℂ) e1
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, conj_I, Complex.conj_conj] at e1'
  unfold triangleFlip
  generalize conj (vertexShiftFun (conj z)) = w at e1' h2
  rw [show vertexShiftFun w = (I + (1 + 2 * I) * w) / (1 - 2 * I - I * w) from rfl,
    div_eq_iff h2]
  linear_combination e1'

section Topology

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {Tα Tβ Tγ : Set X}
  {Tα' Tβ' Tγ' : Set X'} {x y v : X}

/-- The triangle `z ↦ f (u (σ z))` for the automorphism `σ` that fixes `i`. -/
def conjTriangle (f : C(X, X')) (u : C(closedBall (0 : ℂ) 1, X)) :
    C(closedBall (0 : ℂ) 1, X') :=
  conjDisk f (Duality.halfTurn (rotateTriangle u))

/-- The value of a conjugate triangle. -/
theorem conjTriangle_apply (f : C(X, X')) (u : C(closedBall (0 : ℂ) 1, X))
    (z : closedBall (0 : ℂ) 1) : ∀ w : closedBall (0 : ℂ) 1, (w : ℂ) = triangleFlip z →
      conjTriangle f u z = f (u w) := fun w hw => by
  refine congrArg (fun t => f (u t)) (Subtype.ext ?_)
  rw [hw]
  show vertexShiftFun (-(-conj (z : ℂ))) = _
  rw [neg_neg]
  rfl

/-- The extension of a conjugate triangle on the closed disc. -/
theorem diskExtension_conjTriangle (f : C(X, X')) (u : C(closedBall (0 : ℂ) 1, X)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (conjTriangle f u) z = f (diskExtension u (triangleFlip z)) := by
  rw [conjTriangle, diskExtension_conjDisk, Duality.diskExtension_halfTurn, neg_neg,
    diskExtension_rotateTriangle u (by simpa using hz)]
  rfl

/-- Conjugation by mutually inverse maps is undone by conjugation by the other map. -/
theorem conjTriangle_conjTriangle (e : X ≃ₜ X') (u : C(closedBall (0 : ℂ) 1, X)) :
    conjTriangle (e.symm : C(X', X)) (conjTriangle (e : C(X, X')) u) = u := by
  refine ContinuousMap.ext fun z => ?_
  have hz := mem_closedBall_zero_iff.1 z.2
  have hc : ‖triangleFlip (z : ℂ)‖ ≤ 1 := norm_vertexShiftFun_le (by simpa using hz)
  set w : closedBall (0 : ℂ) 1 := ⟨triangleFlip z, mem_closedBall_zero_iff.2 hc⟩ with hw
  have h1 := conjTriangle_apply (e.symm : C(X', X)) (conjTriangle (e : C(X, X')) u) z w rfl
  have h2 := conjTriangle_apply (e : C(X, X')) u w z (triangleFlip_triangleFlip hz).symm
  exact h1.trans ((congrArg e.symm h2).trans (e.symm_apply_apply (u z)))

/-- The conjugation of triangles by a homeomorphism, as a bijection. -/
def triangleEquiv (e : X ≃ₜ X') :
    C(closedBall (0 : ℂ) 1, X) ≃ C(closedBall (0 : ℂ) 1, X') where
  toFun := conjTriangle (e : C(X, X'))
  invFun := conjTriangle (e.symm : C(X', X))
  left_inv := conjTriangle_conjTriangle e
  right_inv u := conjTriangle_conjTriangle e.symm u

/-- The values of the bijection of triangles. -/
theorem triangleEquiv_apply (e : X ≃ₜ X') (u : C(closedBall (0 : ℂ) 1, X)) :
    triangleEquiv e u = conjTriangle (e : C(X, X')) u := rfl

/-- The conjugate of a Whitney triangle is one for the families in the opposite order. -/
theorem isWhitneyTriangle_conjTriangle (f : C(X, X')) (ha : MapsTo f Tγ Tα')
    (hb : MapsTo f Tβ Tβ') (hc : MapsTo f Tα Tγ') {x' y' v' : X'} (hx : f y = x') (hy : f x = y')
    (hv : f v = v') {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    IsWhitneyTriangle Tα' Tβ' Tγ' x' y' v' (conjTriangle f u) := by
  obtain ⟨hux, huy, huv, hua, hub, huc⟩ := hu
  obtain ⟨hI, hneg, hnegI⟩ := vertexShiftFun_vertices
  have hmem : ∀ z : closedBall (0 : ℂ) 1, triangleFlip z ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2
      (norm_vertexShiftFun_le (by simpa using mem_closedBall_zero_iff.1 z.2))
  have hval : ∀ z, conjTriangle f u z = f (u ⟨_, hmem z⟩) := fun z =>
    conjTriangle_apply f u z _ rfl
  have hn : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ‖triangleFlip z‖ = 1 := fun z hz =>
    (vertexShiftFun_circle (by simpa using hz)).1
  refine ⟨fun z h => ?_, fun z h => ?_, fun z h => ?_, fun z h h1 => ?_, fun z h h1 h2 => ?_,
    fun z h h1 h2 => ?_⟩ <;> rw [hval]
  · rw [huy _ (by simpa [triangleFlip, h] using hI), hx]
  · rw [hux _ (by simpa [triangleFlip, h] using hneg), hy]
  · rw [huv _ (by simpa [triangleFlip, h] using hnegI), hv]
  · have h' := (vertexShiftFun_arcs (z := conj (z : ℂ)) (by simpa using h)).1 (by simpa using h1)
    exact ha (huc _ (hn z h) h'.1 h'.2)
  · have h' := (vertexShiftFun_arcs (z := conj (z : ℂ)) (by simpa using h)).2.2
      (by simpa using h1) (by simpa using h2)
    exact hb (hub _ (hn z h) h'.1 h'.2)
  · exact hc (hua _ (hn z h) ((vertexShiftFun_arcs (z := conj (z : ℂ)) (by simpa using h)).2.1
      (by simpa using h1) (by simpa using h2)))

/-- A homotopy through Whitney triangles gives one through the conjugate triangles. -/
theorem homotopicWith_conjTriangle {P : C(closedBall (0 : ℂ) 1, X) → Prop}
    {P' : C(closedBall (0 : ℂ) 1, X') → Prop} (f : C(X, X'))
    (hP : ∀ w, P w → P' (conjTriangle f w)) {u u' : C(closedBall (0 : ℂ) 1, X)}
    (h : ContinuousMap.HomotopicWith u u' P) :
    ContinuousMap.HomotopicWith (conjTriangle f u) (conjTriangle f u') P' := by
  obtain ⟨H⟩ := h
  exact ⟨{ toHomotopy := ((ContinuousMap.Homotopy.refl f).comp
             (H.toHomotopy.comp (ContinuousMap.Homotopy.refl
               ((vertexShift.comp Duality.negDisk).comp reflect))))
           prop' := fun t => hP _ (H.prop t) }⟩

variable (e : X ≃ₜ X') {x' y' v' : X'}

/-- The bijection of classes of Whitney triangles given by a homeomorphism that carries the
three sets to those of a second triple in the opposite order. -/
def triangleClassEquiv (ha : e '' Tγ = Tα') (hb : e '' Tβ = Tβ') (hc : e '' Tα = Tγ')
    (hx : e y = x') (hy : e x = y') (hv : e v = v') :
    TriangleClass Tα Tβ Tγ x y v ≃ TriangleClass Tα' Tβ' Tγ' x' y' v' where
  toFun := Quot.map
    (fun u => ⟨conjTriangle (e : C(X, X')) u.1, isWhitneyTriangle_conjTriangle _
      (mapsTo_iff_image_subset.2 ha.le) (mapsTo_iff_image_subset.2 hb.le)
      (mapsTo_iff_image_subset.2 hc.le) hx hy hv u.2⟩)
    fun _ _ h => homotopicWith_conjTriangle _ (fun _ hw => isWhitneyTriangle_conjTriangle _
      (mapsTo_iff_image_subset.2 ha.le) (mapsTo_iff_image_subset.2 hb.le)
      (mapsTo_iff_image_subset.2 hc.le) hx hy hv hw) h
  invFun := Quot.map
    (fun u => ⟨conjTriangle (e.symm : C(X', X)) u.1, isWhitneyTriangle_conjTriangle _
      (mapsTo_symm e hc) (mapsTo_symm e hb) (mapsTo_symm e ha)
      (by simp [← hy]) (by simp [← hx]) (by simp [← hv]) u.2⟩)
    fun _ _ h => homotopicWith_conjTriangle _ (fun _ hw => isWhitneyTriangle_conjTriangle _
      (mapsTo_symm e hc) (mapsTo_symm e hb) (mapsTo_symm e ha)
      (by simp [← hy]) (by simp [← hx]) (by simp [← hv]) hw) h
  left_inv ψ := by
    induction ψ using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (Subtype.ext (conjTriangle_conjTriangle e u.1))
  right_inv ψ := by
    induction ψ using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (Subtype.ext (conjTriangle_conjTriangle e.symm u.1))

end Topology

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'}

/-- The families `a'`, `b'`, `c'` are the images, each in some order, of `c`, `b`, `a` under the
antiholomorphic homeomorphism `h`; the curves of each family are closed and disjoint. -/
structure IsConjugateTriangleCurves (h : S ≃ₜ S') (a b c : Fin d → Set S)
    (a' b' c' : Fin d → Set S') : Prop where
  /-- The homeomorphism is antiholomorphic with injective differentials. -/
  anti : IsAntiBiholomorphic h
  /-- The first new family consists of the images of the third family. -/
  first : ∃ σ : Equiv.Perm (Fin d), ∀ k, a' k = h '' c (σ k)
  /-- The second new family consists of the images of the second family. -/
  second : ∃ σ : Equiv.Perm (Fin d), ∀ k, b' k = h '' b (σ k)
  /-- The third new family consists of the images of the first family. -/
  third : ∃ σ : Equiv.Perm (Fin d), ∀ k, c' k = h '' a (σ k)
  /-- The curves of the first family are closed. -/
  isClosed_first : ∀ k, IsClosed (a k)
  /-- The curves of the second family are closed. -/
  isClosed_second : ∀ k, IsClosed (b k)
  /-- The curves of the third family are closed. -/
  isClosed_third : ∀ k, IsClosed (c k)
  /-- The curves of the first family are disjoint. -/
  disjoint_first : Pairwise fun i j => Disjoint (a i) (a j)
  /-- The curves of the second family are disjoint. -/
  disjoint_second : Pairwise fun i j => Disjoint (b i) (b j)
  /-- The curves of the third family are disjoint. -/
  disjoint_third : Pairwise fun i j => Disjoint (c i) (c j)

variable {a b c : Fin d → Set S} {a' b' c' : Fin d → Set S'}

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The tori of the conjugate families are the images of the tori. -/
theorem IsConjugateTriangleCurves.image_torus_eq (H : IsConjugateTriangleCurves h a b c a' b' c') :
    symHomeomorph h d '' torus c = torus a' ∧ symHomeomorph h d '' torus b = torus b' ∧
      symHomeomorph h d '' torus a = torus c' :=
  let ⟨_, ha⟩ := H.first
  let ⟨_, hb⟩ := H.second
  let ⟨_, hc⟩ := H.third
  ⟨image_torus h ha, image_torus h hb, image_torus h hc⟩

omit [Nonempty S] [Nonempty S'] in
/-- Conjugation of three families is symmetric. -/
theorem IsConjugateTriangleCurves.symm (H : IsConjugateTriangleCurves h a b c a' b' c') :
    IsConjugateTriangleCurves h.symm a' b' c' a b c := by
  obtain ⟨σ, hσ⟩ := H.first
  obtain ⟨τ, hτ⟩ := H.second
  obtain ⟨π', hπ⟩ := H.third
  have hsymm : ∀ A : Set S, h.symm '' (h '' A) = A := fun A => by
    rw [← image_comp]
    simp
  refine ⟨H.anti.symm, ⟨π'.symm, fun k => ?_⟩, ⟨τ.symm, fun k => ?_⟩, ⟨σ.symm, fun k => ?_⟩,
    fun k => ?_, fun k => ?_, fun k => ?_, fun i j hij => ?_, fun i j hij => ?_,
    fun i j hij => ?_⟩
  · rw [hπ, π'.apply_symm_apply, hsymm]
  · rw [hτ, τ.apply_symm_apply, hsymm]
  · rw [hσ, σ.apply_symm_apply, hsymm]
  · rw [hσ]
    exact h.isClosed_image.2 (H.isClosed_third _)
  · rw [hτ]
    exact h.isClosed_image.2 (H.isClosed_second _)
  · rw [hπ]
    exact h.isClosed_image.2 (H.isClosed_first _)
  · show Disjoint (a' i) (a' j)
    rw [hσ, hσ]
    exact (disjoint_image_iff h.injective).2 (H.disjoint_third (σ.injective.ne hij))
  · show Disjoint (b' i) (b' j)
    rw [hτ, hτ]
    exact (disjoint_image_iff h.injective).2 (H.disjoint_second (τ.injective.ne hij))
  · show Disjoint (c' i) (c' j)
    rw [hπ, hπ]
    exact (disjoint_image_iff h.injective).2 (H.disjoint_first (π'.injective.ne hij))

/-- **A triangle and its conjugate have the same index.** -/
theorem hasTriangleIndex_conjTriangle (H : IsConjugateTriangleCurves h a b c a' b' c')
    {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) {μ : ℤ}
    (hμ : HasTriangleIndex SymmetricProductSpace.mk a b c x y v u μ) :
    HasTriangleIndex SymmetricProductSpace.mk a' b' c' (symHomeomorph h d y)
      (symHomeomorph h d x) (symHomeomorph h d v) (conjTriangle (symMap h d) u) μ := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, hA, hC, hB, hx, hy, hv, heq⟩ := hμ
  obtain ⟨σ, hσ⟩ := H.first
  obtain ⟨τ, hτ⟩ := H.second
  obtain ⟨ρ, hρ⟩ := H.third
  have hyc : y ∈ torus c := hu.2.1 ⟨-1, by simp⟩ rfl ▸
    hu.2.2.2.2.2 ⟨-1, by simp⟩ (by simp) (by simp) (by simp)
  have hvc : v ∈ torus c := hu.2.2.1 ⟨Complex.I, by simp⟩ rfl ▸
    hu.2.2.2.2.2 ⟨Complex.I, by simp⟩ (by simp) (by simp) (by simp)
  have hxb : x ∈ torus b := hu.1 ⟨-Complex.I, by simp⟩ rfl ▸
    hu.2.2.2.2.1 ⟨-Complex.I, by simp⟩ (by simp) (by simp) (by simp)
  obtain ⟨⟨ϑ₁, h₁, e₁⟩, ⟨ϑ₂, h₂, e₂⟩, ⟨ϑ₃, h₃, e₃⟩⟩ :=
    exists_isBoundaryAngle_rotateTriangle hA hC hB
  have hneg : Complex.exp (((-π : ℝ) : ℂ) * Complex.I) = -1 := by
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have g₁ := isBoundaryAngle_conjDisk H.anti hσ
    (Duality.isBoundaryAngle_halfTurn Complex.exp_pi_mul_I h₁)
  have g₂ := isBoundaryAngle_conjDisk H.anti hτ (Duality.isBoundaryAngle_halfTurn hneg h₂)
  have g₃ := isBoundaryAngle_conjDisk H.anti hρ (Duality.isBoundaryAngle_halfTurn hneg h₃)
  rw [show π - (π / 2 + π) = -(π / 2) by ring, show π - (-(π / 2) + π) = π / 2 by ring] at g₁
  rw [show π - (π + -π) = π by ring, show π - (π / 2 + -π) = 3 * π / 2 by ring] at g₂
  rw [show π - (3 * π / 2 + -π) = π / 2 by ring, show π - (π + -π) = π by ring] at g₃
  refine ⟨_, _, _, _, Θy, Θx, Θv, isTrivialization_conjDisk H.anti
      (Duality.isTrivialization_halfTurn (isTrivialization_rotateTriangle hΨ)), g₁, g₃, g₂,
    isCornerAngle_symHomeomorph ⟨H.anti, ⟨σ, hσ⟩, ⟨τ, hτ⟩, H.isClosed_second, H.isClosed_third,
      H.disjoint_second, H.disjoint_third⟩ hyc hy,
    isCornerAngle_symHomeomorph ⟨H.anti, ⟨τ, hτ⟩, ⟨ρ, hρ⟩, H.isClosed_first, H.isClosed_second,
      H.disjoint_first, H.disjoint_second⟩ hxb hx,
    isCornerAngle_symHomeomorph ⟨H.anti, ⟨σ, hσ⟩, ⟨ρ, hρ⟩, H.isClosed_first, H.isClosed_third,
      H.disjoint_first, H.disjoint_third⟩ hvc hv, ?_⟩
  rw [show π - π / 2 - π = -(π / 2) by ring, show π - -(π / 2) - π = π / 2 by ring,
    show π - π - -π = π by ring, show π - π / 2 - -π = 3 * π / 2 by ring,
    show π - 3 * π / 2 - -π = π / 2 by ring]
  linarith

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- A triangle and its conjugate have the same intersection numbers at a point and its image. -/
theorem hasMultiplicity_conjTriangle (hh : IsAntiBiholomorphic h) {w : S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ}
    (hn : HasMultiplicity SymmetricProductSpace.mk w u n) :
    HasMultiplicity SymmetricProductSpace.mk (h w) (conjTriangle (symMap h d) u) n :=
  hasMultiplicity_conjDisk hh (Duality.hasMultiplicity_halfTurn (hasMultiplicity_rotateTriangle hn))

/-- The conjugate `z ↦ -dF ∘ K (σ z) ∘ dF⁻¹` of a family over the triangle. -/
def conjTriangleFamily (hh : IsAntiBiholomorphic h)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) :=
  fun z => conjField hh (K (triangleFlip z))

/-- The conjugate field at the image of a point and of a vector. -/
theorem conjField_symDeriv (hh : IsAntiBiholomorphic h)
    (G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x : SymmetricProductSpace S d) (v : Fin d → ℂ) :
    conjField hh G (symHomeomorph h d x) (symDeriv h x v) = -symDeriv h x (G x v) :=
  conjPath_symDeriv hh (fun _ => G) 1 x v

/-- The conjugate of the conjugate field is the field. -/
theorem conjField_symm_conjField (hh : IsAntiBiholomorphic h)
    (G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    conjField hh.symm (conjField hh G) = G :=
  congrFun (conjPath_symm_conjPath hh fun _ => G) 0

/-- The conjugate of a field of square `-1` has square `-1`. -/
theorem conjField_sq (hh : IsAntiBiholomorphic h)
    {G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hG : ∀ q w, G q (G q w) = -w) (q : SymmetricProductSpace S' d) (w : Fin d → ℂ) :
    conjField hh G q (conjField hh G q w) = -w := by
  obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective q
  obtain ⟨v, rfl⟩ := surjective_symDeriv hh x w
  have key : ∀ (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (G₀ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), (∀ v, L (M v) = -M (G₀ v)) →
      (∀ v, G₀ (G₀ v) = -v) → L (L (M v)) = -M v := fun L M G₀ hL h₀ => by
    rw [hL, map_neg, hL, neg_neg, h₀, map_neg]
  exact key _ (symDeriv h x) (G x) (conjField_symDeriv hh G x) (hG x)

/-- **The conjugate of a holomorphic triangle is holomorphic for the conjugate family.** -/
theorem conjTriangle_mem_triangleModuli (hh : IsAntiBiholomorphic h)
    {Tα Tβ Tγ : Set (SymmetricProductSpace S d)} {Tα' Tβ' Tγ' : Set (SymmetricProductSpace S' d)}
    {x y v : SymmetricProductSpace S d} {x' y' v' : SymmetricProductSpace S' d}
    (ha : symHomeomorph h d '' Tγ = Tα') (hb : symHomeomorph h d '' Tβ = Tβ')
    (hc : symHomeomorph h d '' Tα = Tγ') (hx : symHomeomorph h d y = x')
    (hy : symHomeomorph h d x = y') (hv : symHomeomorph h d v = v')
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, K z q (K z q w) = -w)
    {ψ : TriangleClass Tα Tβ Tγ x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ) :
    conjTriangle (symMap h d) u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (conjTriangleFamily hh K)
      (triangleClassEquiv (symHomeomorph h d) ha hb hc hx hy hv ψ) := by
  obtain ⟨hw, hψ, -, -⟩ := id hu
  obtain ⟨-, -, hs, he⟩ := rotateTriangle_mem_triangleModuli hK hu
  have hwh := isWhitneyTriangle_conjTriangle (symMap h d) (mapsTo_iff_image_subset.2 ha.le)
    (mapsTo_iff_image_subset.2 hb.le) (mapsTo_iff_image_subset.2 hc.le) hx hy hv hw
  set w := rotateTriangle u
  set g := diskExtension w
  set L : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hL
  set Φ := symDiffeomorph hh d
  have hext : diskExtension (conjTriangle (symMap h d) u) = Φ ∘ (g ∘ L) := funext fun z => by
    rw [conjTriangle, diskExtension_conjDisk, Duality.diskExtension_halfTurn, neg_neg]
    rfl
  have hmaps : MapsTo L (ball (0 : ℂ) 1) (ball 0 1) := fun z hz => by simpa [hL] using hz
  refine ⟨hwh, ?_, ?_, fun z hz => ?_⟩
  · subst hψ
    rfl
  · rw [hext]
    exact Φ.contMDiff.comp_contMDiffOn (hs.comp L.contMDiff.contMDiffOn hmaps)
  · rw [hext]
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g (L z) :=
      (hs.contMDiffAt (isOpen_ball.mem_nhds (hmaps hz))).mdifferentiableAt (by simp)
    have hcomp := (Φ.contMDiff.mdifferentiable (by simp) (g (L z))).hasMFDerivAt.comp z
      (hd.hasMFDerivAt.comp z L.hasMFDerivAt)
    rw [hcomp.mfderiv]
    set G : ℂ →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g (L z)
    set F : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := symDeriv h (g (L z))
    show F (G (L Complex.I)) =
      conjField hh (K (triangleFlip z)) (symHomeomorph h d (g (L z))) (F (G (L 1)))
    have hLI : L Complex.I = -Complex.I := by simp [hL]
    have hL1 : L 1 = 1 := by simp [hL]
    have hhol : G Complex.I = K (triangleFlip z) (g (L z)) (G 1) := he (L z) (hmaps hz)
    rw [hLI, hL1, map_neg, hhol]
    refine (map_neg F _).trans ?_
    exact (conjField_symDeriv hh (K (triangleFlip z)) (g (L z)) (G 1)).symm

/-- The bijection of classes carries index and multiplicities along, one direction. -/
theorem isTriangleIndex_conj (H : IsConjugateTriangleCurves h a b c a' b' c')
    {x y v : SymmetricProductSpace S d} {x' y' v' : SymmetricProductSpace S' d}
    (hx : symHomeomorph h d y = x') (hy : symHomeomorph h d x = y')
    (hv : symHomeomorph h d v = v') {ψ : TriangleClass (torus a) (torus b) (torus c) x y v}
    {μ : ℤ} (hμ : IsTriangleIndex a b c ψ μ) :
    IsTriangleIndex a' b' c' (triangleClassEquiv (symHomeomorph h d) H.image_torus_eq.1
      H.image_torus_eq.2.1 H.image_torus_eq.2.2 hx hy hv ψ) μ := by
  obtain ⟨u, hu, rfl, hi⟩ := hμ
  subst hx hy hv
  exact ⟨_, isWhitneyTriangle_conjTriangle _ (mapsTo_iff_image_subset.2 H.image_torus_eq.1.le)
    (mapsTo_iff_image_subset.2 H.image_torus_eq.2.1.le)
    (mapsTo_iff_image_subset.2 H.image_torus_eq.2.2.le) rfl rfl rfl hu, rfl,
    hasTriangleIndex_conjTriangle H hu hi⟩

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The bijection of classes carries multiplicities along, one direction. -/
theorem isTriangleMultiplicity_conj (hh : IsAntiBiholomorphic h)
    {Tα Tβ Tγ : Set (SymmetricProductSpace S d)} {Tα' Tβ' Tγ' : Set (SymmetricProductSpace S' d)}
    {x y v : SymmetricProductSpace S d} {x' y' v' : SymmetricProductSpace S' d}
    (ha : symHomeomorph h d '' Tγ = Tα') (hb : symHomeomorph h d '' Tβ = Tβ')
    (hc : symHomeomorph h d '' Tα = Tγ') (hx : symHomeomorph h d y = x')
    (hy : symHomeomorph h d x = y') (hv : symHomeomorph h d v = v') {w : S} {w' : S'}
    (hw : h w = w') {ψ : TriangleClass Tα Tβ Tγ x y v} {n : ℤ}
    (hn : IsTriangleMultiplicity w ψ n) :
    IsTriangleMultiplicity w' (triangleClassEquiv (symHomeomorph h d) ha hb hc hx hy hv ψ) n := by
  obtain ⟨u, hu, rfl, hi⟩ := hn
  subst hw
  exact ⟨_, isWhitneyTriangle_conjTriangle _ (mapsTo_iff_image_subset.2 ha.le)
    (mapsTo_iff_image_subset.2 hb.le) (mapsTo_iff_image_subset.2 hc.le) hx hy hv hu, rfl,
    hasMultiplicity_conjTriangle hh hi⟩

/-- **The counts of rigid triangles agree** at points and their images, for a family and its
conjugate. -/
theorem triangleLevelCount_eq (H : IsConjugateTriangleCurves h a b c a' b' c') (z : S)
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : ∀ w ∈ ball (0 : ℂ) 1, ∀ q e, K w q (K w q e) = -e)
    (x y v : SymmetricProductSpace S d) (n : ℤ) :
    triangleLevelCount a' b' c' (h z) (conjTriangleFamily H.anti K) (symHomeomorph h d y)
        (symHomeomorph h d x) (symHomeomorph h d v) n =
      triangleLevelCount a b c z K x y v n := by
  set e := symHomeomorph h d
  obtain ⟨hA, hB, hC⟩ := H.image_torus_eq
  obtain ⟨hA', hB', hC'⟩ := H.symm.image_torus_eq
  set E := triangleClassEquiv e hA hB hC (y := y) (x := x) (v := v) rfl rfl rfl
  have hEsymm : ∀ ψ', E.symm ψ' = triangleClassEquiv (symHomeomorph h.symm d) hA' hB' hC'
      (e.symm_apply_apply x) (e.symm_apply_apply y) (e.symm_apply_apply v) ψ' := fun ψ' => by
    induction ψ' using Quot.ind with
    | _ u => rfl
  have hI : ∀ ψ μ, IsTriangleIndex a' b' c' (E ψ) μ ↔ IsTriangleIndex a b c ψ μ := fun ψ μ => by
    refine ⟨fun hμ => ?_, isTriangleIndex_conj H rfl rfl rfl⟩
    have h2 := isTriangleIndex_conj H.symm (e.symm_apply_apply x) (e.symm_apply_apply y)
      (e.symm_apply_apply v) hμ
    rwa [← hEsymm, E.symm_apply_apply] at h2
  have hM : ∀ ψ m, IsTriangleMultiplicity (h z) (E ψ) m ↔ IsTriangleMultiplicity z ψ m :=
    fun ψ m => by
    refine ⟨fun hm => ?_, isTriangleMultiplicity_conj H.anti hA hB hC rfl rfl rfl rfl⟩
    have h2 := isTriangleMultiplicity_conj H.anti.symm hA' hB' hC' (e.symm_apply_apply x)
      (e.symm_apply_apply y) (e.symm_apply_apply v) (h.symm_apply_apply z) hm
    rwa [← hEsymm, E.symm_apply_apply] at h2
  have hK' : ∀ w ∈ ball (0 : ℂ) 1, ∀ q t, conjTriangleFamily H.anti K w q
      (conjTriangleFamily H.anti K w q t) = -t := fun w hw =>
    conjField_sq H.anti (hK _ (mem_ball_zero_iff.2
      (norm_vertexShiftFun_lt (by simpa using mem_ball_zero_iff.1 hw))))
  have hU : ∀ ψ u, conjTriangle (symMap h d) u ∈
      triangleModuli 𝓘(ℝ, Fin d → ℂ) (conjTriangleFamily H.anti K) (E ψ) ↔
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ := fun ψ u => by
    refine ⟨fun hu => ?_, conjTriangle_mem_triangleModuli H.anti hA hB hC rfl rfl rfl hK⟩
    have h2 := conjTriangle_mem_triangleModuli H.anti.symm hA' hB' hC' (e.symm_apply_apply x)
      (e.symm_apply_apply y) (e.symm_apply_apply v) hK' hu
    rw [← hEsymm, E.symm_apply_apply, triangleModuli_congr (J' := K) fun w hw => by
      show conjField H.anti.symm (conjField H.anti (K (triangleFlip (triangleFlip w)))) = K w
      rw [triangleFlip_triangleFlip (mem_ball_zero_iff.1 hw).le]
      exact conjField_symm_conjField H.anti (K w)] at h2
    rwa [show conjTriangle (symMap h.symm d) (conjTriangle (symMap h d) u) = u from
      conjTriangle_conjTriangle e u] at h2
  unfold triangleLevelCount
  refine congrArg (fun k : ℕ => (k : ZMod 2)) ?_
  refine Eq.trans ?_ (Set.ncard_image_of_injective _ (triangleEquiv e).injective)
  refine congrArg Set.ncard (Set.ext fun u' => ?_)
  constructor
  · rintro ⟨ψ', h1, h2, h3⟩
    obtain ⟨ψ, rfl⟩ := E.surjective ψ'
    obtain ⟨u, rfl⟩ := (triangleEquiv e).surjective u'
    exact ⟨u, ⟨ψ, fun μ => (hI ψ μ).symm.trans (h1 μ), fun m => (hM ψ m).symm.trans (h2 m),
      (hU ψ u).1 h3⟩, rfl⟩
  · rintro ⟨u, ⟨ψ, h1, h2, h3⟩, rfl⟩
    exact ⟨E ψ, fun μ => (hI ψ μ).trans (h1 μ), fun m => (hM ψ m).trans (h2 m), (hU ψ u).2 h3⟩

end Conjugation
end HeegaardFloer
