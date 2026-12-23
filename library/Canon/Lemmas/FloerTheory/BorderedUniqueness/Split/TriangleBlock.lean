/-
Triples that are a triple of a piece and thin triangles on a block.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.ProductPaths
import Canon.Lemmas.FloerAnalysis.Stab.SplitTriangleIndex

/-!
# Blocks of triangles

Let `e` identify an open set of a piece with one of `S'` and `U` be an open set outside its
image.  A triple of `S'` is split when on the tuples of `d` points of the image and `m` points of
`U` its tori are those of a triple of the piece times those of `m` circles with thin triangles in
`U`, its structures are triangular there and the product with the structures of the piece near the
thin triangles, and outside the block nothing is left for a triangle avoiding the test points.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsTorusBlock`: one torus on the block.
* `FloerTheory.BorderedUniqueness.thinPart`, `FloerTheory.BorderedUniqueness.glueTriangle`: the
  product of thin triangles and a triangle with it.
* `FloerTheory.BorderedUniqueness.IsThinTriangles`: the thin triangles.
* `FloerTheory.BorderedUniqueness.IsConfining`: the conditions outside an open set.
* `FloerTheory.BorderedUniqueness.IsTriangleBlock`: a split triple.

## Main results

* `FloerTheory.BorderedUniqueness.exists_pairSplit`: a connected family in the block splits.
* `FloerTheory.BorderedUniqueness.IsTorusBlock.gluePair_mem`: products lie on the torus.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {d m : ℕ}

/-- The tori `a` of the piece and `α` of further circles make the torus `A` on the block of the
domain of `e` and `U`, up to tuples with further points in the closed set `Z`, which misses the
torus of `α`; the sets `α` lie in sets of `A`. -/
structure IsTorusBlock (e : OpenPartialHomeomorph S S') (U : Set S') (a : Fin d → Set S)
    (α : Fin m → Set S') (A : Fin (d + m) → Set S') (Z : Set (SymmetricProductSpace S' m)) :
    Prop where
  exists_perm : ∃ π : Equiv.Perm (Fin (d + m)),
    (∀ k, e '' (a k ∩ e.source) ⊆ A (π (Fin.castAdd m k))) ∧
      ∀ k, α k ⊆ A (π (Fin.natAdd d k))
  isClosed : IsClosed Z
  disjoint : Disjoint Z (torus α)
  subset : ∀ q : SymmetricProductSpace S d × SymmetricProductSpace S' m,
    (∀ x ∈ points q.1, x ∈ e.source) → (∀ x ∈ points q.2, x ∈ U) → gluePair e q ∈ torus A →
      (q.1 ∈ torus a ∧ q.2 ∈ torus α) ∨ q.2 ∈ Z

/-- The product of maps of the disc into the surface. -/
def thinPart (Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' m) :=
  ⟨fun z => SymmetricProductSpace.mk fun k => Ψ k z,
    mk.continuous.comp (continuous_pi fun k => (Ψ k).continuous)⟩

/-- A triangle of the piece with the product of thin triangles. -/
def glueTriangle (e : OpenPartialHomeomorph S S') (Ψ : Fin m → C(closedBall (0 : ℂ) 1, S'))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + m)) :=
  open Classical in
  if h : Continuous fun z => gluePair e (u z, thinPart Ψ z) then ⟨_, h⟩
  else ContinuousMap.const _ (gluePair e (u ⟨0, mem_closedBall_self zero_le_one⟩,
    thinPart Ψ ⟨0, mem_closedBall_self zero_le_one⟩))

section Points

variable {e : OpenPartialHomeomorph S S'} {U : Set S'}
  {q : SymmetricProductSpace S d × SymmetricProductSpace S' m}

/-- The tuples of the domain and of `U`. -/
def blockPairs (e : OpenPartialHomeomorph S S') (U : Set S') :
    Set (SymmetricProductSpace S d × SymmetricProductSpace S' m) :=
  {q | (∀ x ∈ points q.1, x ∈ e.source) ∧ ∀ x ∈ points q.2, x ∈ U}

/-- The points of a tuple of the block lie in the two sets. -/
theorem mem_union_of_mem_points_gluePair (hq : q ∈ blockPairs e U) {r : S'}
    (hr : r ∈ points (gluePair e q)) : r ∈ e.target ∪ U := by
  rw [points_gluePair, Multiset.mem_add, Multiset.mem_map] at hr
  rcases hr with ⟨x, hx, rfl⟩ | hr
  exacts [Or.inl (e.map_source (hq.1 x hx)), Or.inr (hq.2 r hr)]

/-- A point of the image is a point of the union exactly when it comes from the first tuple. -/
theorem image_mem_points_gluePair_iff (hd : Disjoint e.target U) (hq : q ∈ blockPairs e U) {x : S}
    (hx : x ∈ e.source) : e x ∈ points (gluePair e q) ↔ x ∈ points q.1 := by
  rw [points_gluePair, Multiset.mem_add, Multiset.mem_map]
  refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨y, hy, hxy⟩ | h)
  exacts [e.injOn (hq.1 y hy) hx hxy ▸ hy,
    absurd (hq.2 _ h) (disjoint_left.1 hd (e.map_source hx))]

/-- A point of `U` is a point of the union exactly when it is one of the second tuple. -/
theorem mem_points_gluePair_iff (hd : Disjoint e.target U) (hq : q ∈ blockPairs e U) {r : S'}
    (hr : r ∈ U) : r ∈ points (gluePair e q) ↔ r ∈ points q.2 := by
  rw [points_gluePair, Multiset.mem_add, Multiset.mem_map]
  refine ⟨?_, Or.inr⟩
  rintro (⟨y, hy, rfl⟩ | h)
  exacts [absurd hr (disjoint_left.1 hd (e.map_source (hq.1 y hy))), h]

/-- Gluing is injective on the block. -/
theorem injOn_gluePair (hd : Disjoint e.target U) :
    InjOn (gluePair (d := d) (m := m) e) (blockPairs e U) := fun p hp q hq h => by
  have hP : ∀ r : SymmetricProductSpace S d × SymmetricProductSpace S' m, r ∈ blockPairs e U →
      (Stab.mapPoints d e r.1, r.2) ∈ {r : SymmetricProductSpace S' d × SymmetricProductSpace S' m |
        (∀ x ∈ points r.1, x ∈ e.target) ∧ ∀ x ∈ points r.2, x ∈ U} :=
    fun r hr => ⟨(Stab.mapPoints d e).map_source hr.1, hr.2⟩
  have h' := Stab.injOn_appendTuple hd (hP p hp) (hP q hq) h
  exact Prod.ext ((Stab.mapPoints d e).injOn hp.1 hq.1 (congrArg Prod.fst h'))
    (show p.2 = q.2 from (Prod.mk.injEq .. ▸ h').2)

/-- Gluing is continuous on the block. -/
theorem continuousOn_gluePair : ContinuousOn (gluePair (d := d) (m := m) e) (blockPairs e U) :=
  Stab.continuous_appendTuple.comp_continuousOn
    (((Stab.mapPoints d e).continuousOn.comp continuousOn_fst fun _ h => h.1).prodMk
      continuousOn_snd)

/-- **A connected family of tuples of points of the two sets** with the numbers of a block at one
parameter splits continuously. -/
theorem exists_pairSplit [Nonempty S'] (hU : IsOpen U) (hd : Disjoint e.target U) {K : Type*}
    [TopologicalSpace K] [PreconnectedSpace K] (u : C(K, SymmetricProductSpace S' (d + m)))
    (hu : ∀ z, ∀ r ∈ points (u z), r ∈ e.target ∪ U) {z₀ : K}
    (hq : q ∈ blockPairs e U) (h₀ : u z₀ = gluePair e q) :
    ∃ (u₁ : C(K, SymmetricProductSpace S d)) (u₂ : C(K, SymmetricProductSpace S' m)),
      ∀ z, (u₁ z, u₂ z) ∈ blockPairs e U ∧ gluePair e (u₁ z, u₂ z) = u z := by
  classical
  set Θ := Stab.blockChart (a := d) (b := m) e.open_target hU hd
  set M := Stab.mapPoints d e
  have hcount : (points (u z₀)).countP (· ∈ U) = m :=
    ((Stab.mem_blockChart_target e.open_target hU hd).1 (h₀.symm ▸ Θ.map_source
      (x := (M q.1, q.2)) ⟨M.map_source hq.1, hq.2⟩)).2
  have hloc : IsLocallyConstant fun z => (points (u z)).countP (· ∈ U) := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun n => ?_
    convert (isOpen_setOf_countP_eq e.open_target hU hd n).preimage u.continuous using 1
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨hu z, by rw [← h]⟩, fun h => by rw [← h.2]⟩
  have htgt : ∀ z, u z ∈ Θ.target := fun z => (Stab.mem_blockChart_target e.open_target hU hd).2
    ⟨hu z, (hloc.apply_eq_of_preconnectedSpace z z₀).trans hcount⟩
  have hsrc : ∀ z, (∀ x ∈ points (Θ.symm (u z)).1, x ∈ e.target) ∧
      ∀ x ∈ points (Θ.symm (u z)).2, x ∈ U := fun z => Θ.map_target (htgt z)
  have hcont : Continuous fun z => Θ.symm (u z) :=
    Θ.continuousOn_symm.comp_continuous u.continuous htgt
  refine ⟨⟨fun z => M.symm (Θ.symm (u z)).1, M.continuousOn_symm.comp_continuous
      (continuous_fst.comp hcont) fun z => (hsrc z).1⟩,
    ⟨fun z => (Θ.symm (u z)).2, continuous_snd.comp hcont⟩,
    fun z => ⟨⟨M.map_target (hsrc z).1, (hsrc z).2⟩, ?_⟩⟩
  show Stab.appendTuple (M (M.symm (Θ.symm (u z)).1), (Θ.symm (u z)).2) = u z
  rw [M.right_inv (hsrc z).1]
  exact Θ.right_inv (htgt z)

end Points

section Glue

variable {e : OpenPartialHomeomorph S S'} {U : Set S'}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The values of the product. -/
theorem thinPart_apply (z : closedBall (0 : ℂ) 1) :
    thinPart Ψ z = SymmetricProductSpace.mk fun k => Ψ k z :=
  rfl

/-- Its points lie where the triangles do. -/
theorem points_thinPart_subset (hΨ : ∀ k z, Ψ k z ∈ U) (z : closedBall (0 : ℂ) 1) :
    ∀ r ∈ points (thinPart Ψ z), r ∈ U := fun r hr => by
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hr
  exact hΨ k z

/-- The values of a glued triangle. -/
theorem glueTriangle_apply (hu : ∀ z, ∀ r ∈ points (u z), r ∈ e.source)
    (z : closedBall (0 : ℂ) 1) : glueTriangle e Ψ u z = gluePair e (u z, thinPart Ψ z) := by
  have hc : Continuous fun z => gluePair e (u z, thinPart Ψ z) :=
    (continuousOn_gluePair (U := univ)).comp_continuous
      (u.continuous.prodMk (thinPart Ψ).continuous) fun z => ⟨hu z, fun _ _ => mem_univ _⟩
  rw [glueTriangle, dif_pos hc]
  rfl

/-- Gluing the thin triangles is injective. -/
theorem glueTriangle_injOn (hd : Disjoint e.target U) (hΨ : ∀ k z, Ψ k z ∈ U) :
    InjOn (glueTriangle (d := d) e Ψ)
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) |
        ∀ z, ∀ r ∈ points (u z), r ∈ e.source} :=
  fun u hu v hv h => ContinuousMap.ext fun z => congrArg Prod.fst (injOn_gluePair hd
    (show (u z, thinPart Ψ z) ∈ blockPairs e U from ⟨hu z, points_thinPart_subset hΨ z⟩)
    (show (v z, thinPart Ψ z) ∈ blockPairs e U from ⟨hv z, points_thinPart_subset hΨ z⟩)
    ((glueTriangle_apply hu z).symm.trans
      ((congrArg (fun f => f z) h).trans (glueTriangle_apply hv z))))

variable {a : Fin d → Set S} {α : Fin m → Set S'} {A : Fin (d + m) → Set S'}
  {Z : Set (SymmetricProductSpace S' m)}

/-- Products lie on the torus. -/
theorem IsTorusBlock.gluePair_mem (h : IsTorusBlock e U a α A Z)
    {q : SymmetricProductSpace S d × SymmetricProductSpace S' m} (hq : q ∈ blockPairs e U)
    (h₁ : q.1 ∈ torus a) (h₂ : q.2 ∈ torus α) : gluePair e q ∈ torus A := by
  obtain ⟨π, hπ₁, hπ₂⟩ := h.exists_perm
  obtain ⟨⟨p, hp, he₁⟩, ⟨r, hr, he₂⟩⟩ := And.intro h₁ h₂
  obtain ⟨q₁, q₂⟩ := q
  obtain rfl : SymmetricProductSpace.mk p = q₁ := he₁
  obtain rfl : SymmetricProductSpace.mk r = q₂ := he₂
  rw [gluePair_mk]
  refine ⟨Fin.append (e ∘ p) r ∘ π.symm, fun i => ?_, (mk_eq_mk_iff _ _).2 ⟨π, funext fun i => ?_⟩⟩
  · obtain ⟨j, rfl⟩ := π.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa using hπ₁ k ⟨p k, ⟨hp k, hq.1 _ (mem_points_mk.2 ⟨k, rfl⟩)⟩, rfl⟩
    · simpa using hπ₂ k (hr k)
  · simp

/-- Where the further points avoid `Z`, the torus is the product. -/
theorem IsTorusBlock.gluePair_mem_iff (h : IsTorusBlock e U a α A Z)
    {q : SymmetricProductSpace S d × SymmetricProductSpace S' m} (hq : q ∈ blockPairs e U)
    (hZ : q.2 ∉ Z) : gluePair e q ∈ torus A ↔ q.1 ∈ torus a ∧ q.2 ∈ torus α :=
  ⟨fun hA => (h.subset q hq.1 hq.2 hA).resolve_right hZ, fun hT => h.gluePair_mem hq hT.1 hT.2⟩

end Glue

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S']

/-- Disjoint holomorphic triangles in `U`, straight in charts, and the only holomorphic triangle
in `Sym^m` of `U` on these circles from the same first two vertices that avoids `P`. -/
structure IsThinTriangles (U P : Set S') (α β γ : Fin m → Circle → S') (xL yL vL : Fin m → S')
    (Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')) : Prop where
  isCurveFamily : CurveFamily.IsCurveFamily α ∧ CurveFamily.IsCurveFamily β ∧
    CurveFamily.IsCurveFamily γ
  smooth : ∀ k, ∀ c ∈ ({α k, β k, γ k} : Set (Circle → S')),
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ)
  crosses : CurveFamily.Crosses α β ∧ CurveFamily.Crosses β γ ∧ CurveFamily.Crosses α γ
  mem : ∀ k z, Ψ k z ∈ U
  notMem : ∀ k z, Ψ k z ∉ P
  disjoint : Pairwise (Function.onFun Disjoint fun k => range (Ψ k))
  holomorphic : ∀ k, ∀ z ∈ ball (0 : ℂ) 1,
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension (Ψ k)) z
  triangle : ∀ k,
    IsWhitneyTriangle (range (α k)) (range (β k)) (range (γ k)) (xL k) (yL k) (vL k) (Ψ k)
  exists_straight : ∀ k, ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S',
    Stab.IsStraightTriangle (Ψ k) χ (α k) (β k) (γ k)
  eq_thinPart : ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' m))
    (v : SymmetricProductSpace S' m),
    IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) StandardDisk.smulI f →
      IsWhitneyTriangle (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        (SymmetricProductSpace.mk xL) (SymmetricProductSpace.mk yL) v f →
        (∀ z, ∀ p ∈ points (f z), p ∈ U ∧ p ∉ P) → f = thinPart Ψ

/-- Outside the open set `O` the structures are standard near every point, which misses a family
and near which every point off the curves lies in a region of some `w`. -/
structure IsConfining (a b c : Fin d → Set S) {k : ℕ} (w : Fin k → S) (O : Set S)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop where
  isOpen : IsOpen O
  standard : ∀ p ∉ O, Stab.IsFamilyStandardNear J p
  standard_w : ∀ i, Stab.IsFamilyStandardNear J (w i)
  w_off : ∀ i j, w i ∉ a j ∧ w i ∉ b j ∧ w i ∉ c j
  misses : ∀ p ∉ O, (∀ j, p ∉ a j) ∨ (∀ j, p ∉ b j) ∨ ∀ j, p ∉ c j
  region : ∀ p ∉ O, ∀ᶠ q in 𝓝 p, q ∈ (⋃ j, a j ∪ b j ∪ c j)ᶜ →
    ∃ i, q ∈ connectedComponentIn (⋃ j, a j ∪ b j ∪ c j)ᶜ (w i)

/-- A triple of `S'` split as a triple of the piece and thin triangles, with the structures. -/
structure IsTriangleBlock (e : OpenPartialHomeomorph S S') (U : Set S')
    (a b c : Fin d → Circle → S) {k' : ℕ} (wR : Fin k' → S)
    (A B C : Fin (d + m) → Circle → S') {k : ℕ} (w : Fin k → S')
    (α β γ : Fin m → Circle → S') (xL yL vL : Fin m → S')
    (Ψ : Fin m → C(closedBall (0 : ℂ) 1, S'))
    (KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  isOpen : IsOpen U
  disjointU : Disjoint e.target U
  familiesR : CurveFamily.IsCurveFamily a ∧ CurveFamily.IsCurveFamily b ∧
    CurveFamily.IsCurveFamily c ∧ CurveFamily.Crosses a b ∧ CurveFamily.Crosses b c ∧
      CurveFamily.Crosses a c
  families : CurveFamily.IsCurveFamily A ∧ CurveFamily.IsCurveFamily B ∧
    CurveFamily.IsCurveFamily C ∧ CurveFamily.Crosses A B ∧ CurveFamily.Crosses B C ∧
      CurveFamily.Crosses A C
  thin : IsThinTriangles U (range w) α β γ xL yL vL Ψ
  exists_lower : ∃ Z, IsTorusBlock e U (range ∘ a) (range ∘ α) (range ∘ A) Z
  exists_middle : ∃ Z, IsTorusBlock e U (range ∘ b) (range ∘ β) (range ∘ B) Z
  exists_upper : ∃ Z, IsTorusBlock e U (range ∘ c) (range ∘ γ) (range ∘ C) Z
  confining : IsConfining (range ∘ A) (range ∘ B) (range ∘ C) w (e.target ∪ U) J
  confiningR : IsConfining (range ∘ a) (range ∘ b) (range ∘ c) wR e.source KR
  w_source : ∀ i, wR i ∈ e.source → ∃ j, w j = e (wR i)
  w_target : ∀ j, w j ∈ e.target → ∃ i, wR i = e.symm (w j)
  triangular : ∀ z ∈ ball (0 : ℂ) 1, ∀ q : SymmetricProductSpace S' m, (∀ x ∈ points q, x ∈ U) →
    ∃ J₁, IsProductOn e {q} J₁ fun _ => J z
  product : ∃ O : Set (ℂ × SymmetricProductSpace S' m), IsOpen O ∧
    (∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), thinPart Ψ z) ∈ O) ∧
    ∀ z ∈ puncturedTriangle,
      IsProductOn e {q | (z, q) ∈ O ∧ ∀ x ∈ points q, x ∈ U} (fun _ => KR z) fun _ => J z

end FloerTheory.BorderedUniqueness

end
