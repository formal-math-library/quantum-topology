/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.HQFT.StateSum.Transfer
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.Purity
import Canon.Lemmas.Triangulation.RealizationSupport

/-!
# Gluing of fillings

Fillings of two X-cobordisms whose middle marks correspond under the gluing homeomorphism glue to
a filling of the glued cobordism, whose value is the product of their values
(`HQFT.StateSum.exists_filling_gluing`); more generally they amalgamate along two maps into a
cobordism whose characteristic map has the same holonomy
(`HQFT.StateSum.exists_filling_amalgam`).  The numberings of the middle vertices have to agree,
and no set of middle vertices may be a simplex of both triangulations without being one of the
middle mark: otherwise the union is no simplicial complex on a linearly ordered set.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Every ordered triangle of a `C¹` triangulation of a three-manifold is a face of a
tetrahedron. -/
theorem IsOfClass.exists_ordTetrahedron (hT : T.IsOfClass I 1) (hE : Module.finrank ℝ E = 3)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ∃ σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3 := by
  classical
  obtain ⟨r, hr, hrc, hsub⟩ := hT.exists_top_containing (s := {t.1.1, t.1.2.1, t.1.2.2}) t.2.2.2
  rw [hE] at hrc
  set o := r.orderEmbOfFin hrc
  have hro : ∀ a, a ∈ r ↔ a = o 0 ∨ a = o 1 ∨ a = o 2 ∨ a = o 3 := fun a => by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin r hrc]
    simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, eq_comm]
    rfl
  have hrs : ({o 0, o 1, o 2, o 3} : Finset _) = r := Finset.ext fun a => by simp [hro]
  refine ⟨⟨(o 0, o 1, o 2, o 3), o.strictMono (by decide), o.strictMono (by decide),
    o.strictMono (by decide), hrs ▸ hr⟩, ?_⟩
  have h1 := t.2.1
  have h2 := t.2.2.1
  have h01 : o 0 < o 1 := o.strictMono (by decide)
  have h12 : o 1 < o 2 := o.strictMono (by decide)
  have h23 : o 2 < o 3 := o.strictMono (by decide)
  rcases (hro _).1 (hsub (by simp : t.1.1 ∈ _)) with ha | ha | ha | ha <;>
    rcases (hro _).1 (hsub (by simp : t.1.2.1 ∈ _)) with hb | hb | hb | hb <;>
      rcases (hro _).1 (hsub (by simp : t.1.2.2 ∈ _)) with hc | hc | hc | hc <;>
        first
        | (exfalso; omega)
        | exact Or.inl (Subtype.ext (Prod.ext ha (Prod.ext hb hc)))
        | exact Or.inr (Or.inl (Subtype.ext (Prod.ext ha (Prod.ext hb hc))))
        | exact Or.inr (Or.inr (Or.inl (Subtype.ext (Prod.ext ha (Prod.ext hb hc)))))
        | exact Or.inr (Or.inr (Or.inr (Subtype.ext (Prod.ext ha (Prod.ext hb hc)))))

end TriangulationB

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- An orientation preserving map has injective differentials. -/
theorem injective_mfderiv_of_isPreserving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I 1 N]
    {o : ManifoldOrientation I M} {o' : ManifoldOrientation I N} {j : M → N}
    (hj : o.IsPreserving o' j) (p : M) : Function.Injective (mfderiv I I j p) :=
  fun v w h => (LinearMap.equivOfDetNeZero (show E →L[ℝ] E from mfderiv I I j p).toLinearMap
    fun h0 => (hj p).ne' (by rw [h0, mul_zero])).injective h

variable {W₀ W₁ W : XCobordism.{u} X x 2} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}
  {a : Mark x W₀.xBase₀} {b : Mark x W₀.xBase₁} {c : Mark x W₁.xBase₀} {d : Mark x W₁.xBase₁}
  {a' : Mark x W.xBase₀} {d' : Mark x W.xBase₁}

/-- Points with a common image in the gluing are those with equal coordinates at the middle
vertices. -/
theorem gluing_apply_eq_iff {j₀ : W₀.W → W.W} {j₁ : W₁.W → W.W} (hj₀ : Function.Injective j₀)
    (hj₁ : Function.Injective j₁) (hsub : Set.range j₀ ∩ Set.range j₁ ⊆ Set.range (j₀ ∘ W₀.incl₁))
    (hglue : ∀ m, j₀ (W₀.incl₁ m) = j₁ (W₁.incl₀ (f.toDiffeomorph m))) (i : Mark.Iso f b c)
    (F₀ : Filling W₀ a b) (F₁ : Filling W₁ c d)
    (hinter : ∀ s : Finset (Fin b.T.numVertices), s.image F₀.ι₁ ∈ F₀.T.faces →
      (s.image i.e).image F₁.ι₀ ∈ F₁.T.faces → s ∈ b.T.faces)
    (p : F₀.T.complex.stdRealization) (q : F₁.T.complex.stdRealization) :
    j₀ (F₀.T.toHomeomorph p) = j₁ (F₁.T.toHomeomorph q) ↔
      ∃ z : Fin b.T.numVertices → ℝ,
        (p : Fin F₀.T.numVertices → ℝ) = Function.extend F₀.ι₁ z 0 ∧
          (q : Fin F₁.T.numVertices → ℝ) = Function.extend (F₁.ι₀ ∘ i.e) z 0 := by
  classical
  have key : ∀ (y : b.T.complex.stdRealization), ∃ (p' : F₀.T.complex.stdRealization)
      (q' : F₁.T.complex.stdRealization),
      (p' : Fin F₀.T.numVertices → ℝ) = Function.extend F₀.ι₁ (y : _ → ℝ) 0 ∧
      (q' : Fin F₁.T.numVertices → ℝ) = Function.extend (F₁.ι₀ ∘ i.e) (y : _ → ℝ) 0 ∧
      F₀.T.toHomeomorph p' = W₀.incl₁ (b.T.toHomeomorph y) ∧
      F₁.T.toHomeomorph q' = W₁.incl₀ (f.toDiffeomorph (b.T.toHomeomorph y)) := fun y => by
    obtain ⟨p', hp'⟩ := exists_extend_mem_stdRealization F₀.injective₁ F₀.mem₁ y
    obtain ⟨yc, hyc⟩ := exists_extend_mem_stdRealization i.e.injective
      (fun s hs => (i.mem_iff s).2 hs) y
    obtain ⟨q', hq'⟩ := exists_extend_mem_stdRealization F₁.injective₀ F₁.mem₀ yc
    refine ⟨p', q', hp', ?_, F₀.apply₁ y p' fun v => by rw [hp', F₀.injective₁.extend_apply], ?_⟩
    · rw [hq', hyc]
      funext v
      by_cases hv : ∃ u, F₁.ι₀ (i.e u) = v
      · obtain ⟨u, rfl⟩ := hv
        rw [F₁.injective₀.extend_apply, i.e.injective.extend_apply]
        exact ((F₁.injective₀.comp i.e.injective).extend_apply _ _ u).symm
      · have hv' : ¬∃ u, F₁.ι₀ u = v := fun ⟨u, hu⟩ => hv ⟨i.e.symm u, by simpa using hu⟩
        rw [Function.extend_apply' _ _ _ hv', Function.extend_apply' _ _ _ (by simpa using hv)]
    · rw [F₁.apply₀ yc q' fun v => by rw [hq', F₁.injective₀.extend_apply],
        i.apply y yc fun v => by rw [hyc, i.e.injective.extend_apply]]
  constructor
  · intro h
    obtain ⟨m, hm⟩ : j₀ (F₀.T.toHomeomorph p) ∈ Set.range (j₀ ∘ W₀.incl₁) :=
      hsub ⟨⟨_, rfl⟩, ⟨_, h.symm⟩⟩
    obtain ⟨y, rfl⟩ := b.T.toHomeomorph.surjective m
    obtain ⟨p', q', hp', hq', h₀, h₁⟩ := key y
    have hm₀ := hj₀ hm
    have hp : p = p' := F₀.T.toHomeomorph.injective (hm₀.symm.trans h₀.symm)
    have hq : q = q' := by
      refine F₁.T.toHomeomorph.injective (hj₁ ?_)
      rw [← h, ← hm, h₁]
      exact hglue _
    exact ⟨y, hp ▸ hp', hq ▸ hq'⟩
  · rintro ⟨z, hp, hq⟩
    set S : Finset (Fin b.T.numVertices) := Finset.univ.filter fun u => z u ≠ 0
    have hi' : Function.Injective (F₁.ι₀ ∘ i.e) := F₁.injective₀.comp i.e.injective
    have hS₀ : S.image F₀.ι₁ = Finset.univ.filter fun v => (p : _ → ℝ) v ≠ 0 := by
      ext v
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hp]
      constructor
      · rintro ⟨u, hu, rfl⟩; rwa [F₀.injective₁.extend_apply]
      · intro hv
        by_cases hv' : ∃ u, F₀.ι₁ u = v
        · obtain ⟨u, rfl⟩ := hv'
          exact ⟨u, by rwa [F₀.injective₁.extend_apply] at hv, rfl⟩
        · exact absurd (Function.extend_apply' _ _ _ hv') hv
    have hS₁ : (S.image i.e).image F₁.ι₀ = Finset.univ.filter fun v => (q : _ → ℝ) v ≠ 0 := by
      rw [Finset.image_image]
      ext v
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hq]
      constructor
      · rintro ⟨u, hu, rfl⟩; rwa [hi'.extend_apply]
      · intro hv
        by_cases hv' : ∃ u, (F₁.ι₀ ∘ i.e) u = v
        · obtain ⟨u, rfl⟩ := hv'
          exact ⟨u, by rwa [hi'.extend_apply] at hv, rfl⟩
        · exact absurd (Function.extend_apply' _ _ _ hv') hv
    have hS : S ∈ b.T.faces := hinter S (hS₀ ▸ TriangulationB.support_mem_faces p)
      (hS₁ ▸ TriangulationB.support_mem_faces q)
    have hz : z ∈ AbstractSimplicialComplex.closedFace S := by
      have h := (TriangulationB.comp_mem_closedFace_image F₀.injective₁
        (hS₀.symm ▸ TriangulationB.mem_closedFace_support p)).1
      rwa [hp, show Function.extend F₀.ι₁ z 0 ∘ F₀.ι₁ = z from
        funext fun u => F₀.injective₁.extend_apply _ _ u] at h
    obtain ⟨p', q', hp', hq', h₀, h₁⟩ :=
      key ⟨z, AbstractSimplicialComplex.closedFace_subset_realization b.T.complex hS hz⟩
    rw [show p = p' from Subtype.ext (hp.trans hp'.symm),
      show q = q' from Subtype.ext (hq.trans hq'.symm), h₀, h₁]
    exact hglue _

/-- Composites with homotopic first paths and homotopic last paths are homotopic. -/
theorem trans_cast_congr {A A' B B' : X} (h : A = A') (h' : B = B') {δ : Path A B}
    {δ' : Path A' B'} (hδ : δ.Homotopic (δ'.cast h h')) {γ : Path B x} {γ' : Path B' x}
    (hγ : (γ'.cast h' rfl).Homotopic γ) : ((δ'.trans γ').cast h rfl).Homotopic (δ.trans γ) := by
  subst h h'
  exact hδ.symm.hcomp hγ

/-- Trivial paths between the values of two maps with equal values intertwine. -/
theorem refl_cast_intertwines {M : Type*} [TopologicalSpace M] {g g' : M → X}
    (h : ∀ m, g m = g' m) (hg : Continuous g) {hg' : Continuous g'} {p q : M} (l : Path p q) :
    ((l.map hg).trans ((Path.refl (g' q)).cast (h q) rfl)).Homotopic
      (((Path.refl (g' p)).cast (h p) rfl).trans (l.map hg')) := by
  obtain rfl : g = g' := funext h
  exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _).symm

/-- Trivial paths with any ends agree. -/
theorem refl_cast_homotopic {A A' B B' : X} (h₀ : A = B) (h₁ : A' = B') (h : A = A')
    (h' : B = B') :
    ((Path.refl B).cast h₀ rfl).Homotopic (((Path.refl B').cast h₁ rfl).cast h h') := by
  subst h₀ h h'
  exact .refl _

/-- A trivial path with moved ends is trivial. -/
theorem refl_cast_trivial {A B : X} (h : A = B) :
    (((Path.refl B).cast h rfl).cast rfl h).Homotopic (Path.refl A) := by
  subst h
  exact .refl _

/-- **Amalgamated fillings.**  Two cobordisms are mapped onto the halves of `W`, and paths from
the characteristic map of `W` to theirs intertwine the paths, are trivial on the outer bases and
agree in the middle.  Then two fillings amalgamate to one of `W`, and the value is the product. -/
theorem exists_filling_amalgam {j₀ : W₀.W → W.W} {j₁ : W₁.W → W.W}
    (hc₀ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 j₀) (hc₁ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 j₁)
    (hj₀ : Function.Injective j₀) (hj₁ : Function.Injective j₁)
    (hp₀ : W₀.orientation.IsPreserving W.orientation j₀)
    (hp₁ : W₁.orientation.IsPreserving W.orientation j₁)
    (hcov : ∀ y, y ∈ Set.range j₀ ∨ y ∈ Set.range j₁)
    (hsub : Set.range j₀ ∩ Set.range j₁ ⊆ Set.range (j₀ ∘ W₀.incl₁))
    (hglue : ∀ m, j₀ (W₀.incl₁ m) = j₁ (W₁.incl₀ (f.toDiffeomorph m)))
    (e₀ : W₀.xBase₀.XHomeomorph W.xBase₀)
    (he₀ : ∀ m, j₀ (W₀.incl₀ m) = W.incl₀ (e₀.toDiffeomorph m))
    (e₁ : W₁.xBase₁.XHomeomorph W.xBase₁)
    (he₁ : ∀ m, j₁ (W₁.incl₁ m) = W.incl₁ (e₁.toDiffeomorph m))
    (δ₀ : ∀ w, Path (W.charMap (j₀ w)) (W₀.charMap w))
    (δ₁ : ∀ w, Path (W.charMap (j₁ w)) (W₁.charMap w))
    (hδ₀ : ∀ (p q : W₀.W) (l : Path p q), ((l.map (W.charMap.continuous.comp
      hc₀.continuous)).trans (δ₀ q)).Homotopic ((δ₀ p).trans (l.map W₀.charMap.continuous)))
    (hδ₁ : ∀ (p q : W₁.W) (l : Path p q), ((l.map (W.charMap.continuous.comp
      hc₁.continuous)).trans (δ₁ q)).Homotopic ((δ₁ p).trans (l.map W₁.charMap.continuous)))
    (hA₀ : ∀ m, ∃ h : W₀.charMap (W₀.incl₀ m) = W.charMap (j₀ (W₀.incl₀ m)),
      ((δ₀ _).cast rfl h.symm).Homotopic (Path.refl _))
    (hA₁ : ∀ m, ∃ h : W₁.charMap (W₁.incl₁ m) = W.charMap (j₁ (W₁.incl₁ m)),
      ((δ₁ _).cast rfl h.symm).Homotopic (Path.refl _))
    (hmid : ∀ m, ∃ (h : W.charMap (j₀ (W₀.incl₁ m)) =
        W.charMap (j₁ (W₁.incl₀ (f.toDiffeomorph m))))
      (h' : W₀.charMap (W₀.incl₁ m) = W₁.charMap (W₁.incl₀ (f.toDiffeomorph m))),
      (δ₀ _).Homotopic ((δ₁ _).cast h h'))
    (i : Mark.Iso f b c) (i₀ : Mark.Iso e₀ a a') (i₁ : Mark.Iso e₁ d d')
    (F₀ : Filling W₀ a b) (F₁ : Filling W₁ c d)
    (hord : ∀ u v, F₀.ι₁ u < F₀.ι₁ v ↔ F₁.ι₀ (i.e u) < F₁.ι₀ (i.e v))
    (hinter : ∀ s : Finset (Fin b.T.numVertices), s.image F₀.ι₁ ∈ F₀.T.faces →
      (s.image i.e).image F₁.ι₀ ∈ F₁.T.faces → s ∈ b.T.faces) :
    ∃ (F : Filling W a' d') (g₀ : Fin F₀.T.numVertices → Fin F.T.numVertices)
      (g₁ : Fin F₁.T.numVertices → Fin F.T.numVertices),
      TriangulationB.IsAmalgam F.T j₀ j₁ F₀.ι₁ (F₁.ι₀ ∘ i.e) g₀ g₁ ∧
      (∀ v, F.ι₀ (i₀.e v) = g₀ (F₀.ι₀ v)) ∧ (∀ v, F.ι₁ (i₁.e v) = g₁ (F₁.ι₁ v)) ∧
      ∀ {k : Type w} [Field k] {Gr : Type w'} [Group Gr] {C : Type u₁}
      [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
      [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
      [IsAdditiveSpherical k C] {γ : Grading Gr C} (φ : FundamentalGroup.Concat X x ≃* Gr)
      (R : Reps k γ),
        (F.value φ R).submatrix (i₁.colEquiv φ R) (i₀.colEquiv φ R) =
          (F₁.value φ R).submatrix id (i.colEquiv φ R) * F₀.value φ R := by
  classical
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hinj₁ : Function.Injective (F₁.ι₀ ∘ i.e) := F₁.injective₀.comp i.e.injective
  have hpoint := gluing_apply_eq_iff hj₀ hj₁ hsub hglue i F₀ F₁ hinter
  obtain ⟨T, g₀, g₁, hA⟩ := TriangulationB.exists_isAmalgam hc₀.continuous hc₁.continuous
    hj₀ hj₁ hcov
    F₀.ι₁ (F₁.ι₀ ∘ i.e) F₀.injective₁ hinj₁ hord hpoint
  have hT : T.IsOfClass (𝓡∂ 3) 1 := hA.isOfClass F₀.isOfClass F₁.isOfClass hc₀
    (injective_mfderiv_of_isPreserving hp₀) hc₁
    (injective_mfderiv_of_isPreserving hp₁)
  obtain ⟨ε, hε⟩ :=
    hT.exists_signedChain_isFundamentalCycle (d := 2) W.orientation.toOrientation hfin
  let q₀ : ∀ u, Path (W.charMap (j₀ (F₀.T.vertex u))) x := fun u => (δ₀ _).trans (F₀.path u)
  let q₁ : ∀ u, Path (W.charMap (j₁ (F₁.T.vertex u))) x := fun u => (δ₁ _).trans (F₁.path u)
  have hv₀ : ∀ u, W.charMap (T.vertex (g₀ u)) = W.charMap (j₀ (F₀.T.vertex u)) := fun u =>
    congrArg W.charMap
      (vertex_eq_apply (f := ⟨j₀, hc₀.continuous⟩) hA.apply₀ hA.strictMono₀.injective u)
  have hv₁ : ∀ u, W.charMap (T.vertex (g₁ u)) = W.charMap (j₁ (F₁.T.vertex u)) := fun u =>
    congrArg W.charMap
      (vertex_eq_apply (f := ⟨j₁, hc₁.continuous⟩) hA.apply₁ hA.strictMono₁.injective u)
  have hqmid : ∀ w, ∃ h : W.charMap (j₀ (F₀.T.vertex (F₀.ι₁ w))) =
      W.charMap (j₁ (F₁.T.vertex (F₁.ι₀ (i.e w)))),
      ((q₁ (F₁.ι₀ (i.e w))).cast h rfl).Homotopic (q₀ (F₀.ι₁ w)) := fun w => by
    have hb : F₀.T.vertex (F₀.ι₁ w) = W₀.incl₁ (b.T.vertex w) :=
      vertex_eq_apply (f := ⟨W₀.incl₁, W₀.isClosedEmbedding₁.continuous⟩) F₀.apply₁
        F₀.injective₁ w
    have hc : F₁.T.vertex (F₁.ι₀ (i.e w)) = W₁.incl₀ (f.toDiffeomorph (b.T.vertex w)) := by
      refine (vertex_eq_apply (f := ⟨W₁.incl₀, W₁.isClosedEmbedding₀.continuous⟩) F₁.apply₀
        F₁.injective₀ (i.e w)).trans (congrArg W₁.incl₀ ?_)
      exact vertex_eq_apply (f := ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩) i.apply
        i.e.injective w
    have hm := hmid (b.T.vertex w)
    rw [← hb, ← hc] at hm
    obtain ⟨h, h', hδ⟩ := hm
    obtain ⟨l₁, p₁⟩ := F₀.path₁ w
    obtain ⟨l₂, p₂⟩ := i.path w
    obtain ⟨l₃, p₃⟩ := F₁.path₀ (i.e w)
    exact ⟨h, trans_cast_congr h h' hδ
      (homotopic_cast_trans (homotopic_cast_trans p₃ p₂) (homotopic_cast_symm p₁))⟩
  have key : ∀ v, ∃ p : Path (W.charMap (T.vertex v)) x,
      (∀ u, g₀ u = v → ∃ h : W.charMap (j₀ (F₀.T.vertex u)) = W.charMap (T.vertex v),
        (p.cast h rfl).Homotopic (q₀ u)) ∧
      ∀ u, g₁ u = v → ∃ h : W.charMap (j₁ (F₁.T.vertex u)) = W.charMap (T.vertex v),
        (p.cast h rfl).Homotopic (q₁ u) := by
    intro v
    by_cases hv : ∃ u, g₀ u = v
    · obtain ⟨u, rfl⟩ := hv
      have hp : ((((q₀ u).cast (hv₀ u) rfl)).cast (hv₀ u).symm rfl).Homotopic (q₀ u) := .refl _
      refine ⟨(q₀ u).cast (hv₀ u) rfl, fun u' hu' => ?_, fun u' hu' => ?_⟩
      · obtain rfl := hA.strictMono₀.injective hu'
        exact ⟨(hv₀ u').symm, hp⟩
      · obtain ⟨w, rfl, rfl⟩ := hA.inter u u' hu'.symm
        obtain ⟨h, hq⟩ := hqmid w
        exact ⟨_, homotopic_cast_trans hp (homotopic_cast_symm hq)⟩
    · obtain ⟨u, rfl⟩ := ((hA.cover v).resolve_left hv : v ∈ Set.range g₁)
      refine ⟨(q₁ u).cast (hv₁ u) rfl, fun u' hu' => absurd ⟨u', hu'⟩ hv,
        fun u' hu' => ?_⟩
      obtain rfl := hA.strictMono₁.injective hu'
      exact ⟨(hv₁ u').symm, .refl _⟩
  choose P hP₀ hP₁ using key
  let F : Filling W a' d' :=
    { T := T
      isOfClass := hT
      sign := ε
      isFundamentalCycle := hε
      ι₀ := fun v => g₀ (F₀.ι₀ (i₀.e.symm v))
      ι₁ := fun v => g₁ (F₁.ι₁ (i₁.e.symm v))
      injective₀ := hA.strictMono₀.injective.comp (F₀.injective₀.comp i₀.e.symm.injective)
      injective₁ := hA.strictMono₁.injective.comp (F₁.injective₁.comp i₁.e.symm.injective)
      lt₀ := fun u v huv h => hA.strictMono₀ (F₀.lt₀ _ _ (i₀.symm.lt u v huv h)
        (by simpa [Mark.Iso.symm] using (i₀.symm.mem_iff _).2 h))
      lt₁ := fun u v huv h => hA.strictMono₁ (F₁.lt₁ _ _ (i₁.symm.lt u v huv h)
        (by simpa [Mark.Iso.symm] using (i₁.symm.mem_iff _).2 h))
      mem₀ := fun s hs => by
        have := hA.mem₀ _ (F₀.mem₀ _ ((i₀.symm.mem_iff s).2 hs))
        rwa [Finset.image_image, Finset.image_image] at this
      mem₁ := fun s hs => by
        have := hA.mem₁ _ (F₁.mem₁ _ ((i₁.symm.mem_iff s).2 hs))
        rwa [Finset.image_image, Finset.image_image] at this
      apply₀ := fun y y' h => by
        obtain ⟨ya, hya⟩ := exists_extend_mem_stdRealization i₀.symm.e.injective
          (fun s hs => (i₀.symm.mem_iff s).2 hs) y
        obtain ⟨w, hw⟩ := exists_extend_mem_stdRealization F₀.injective₀ F₀.mem₀ ya
        have hval : ∀ v, (w : _ → ℝ) (F₀.ι₀ (i₀.e.symm v)) = (y : _ → ℝ) v := fun v => by
          rw [hw, F₀.injective₀.extend_apply, hya]
          exact i₀.symm.e.injective.extend_apply _ _ v
        rw [hA.apply₀ w y' (TriangulationB.apply_eq_of_comp_eq hA.strictMono₀.injective
            (F₀.injective₀.comp i₀.e.symm.injective) y w y' hval h),
          F₀.apply₀ ya w fun v => by rw [hw, F₀.injective₀.extend_apply],
          i₀.symm.apply y ya fun v => by
            rw [hya]; exact i₀.symm.e.injective.extend_apply _ _ v]
        exact (he₀ _).trans (congrArg W.incl₀ (e₀.toDiffeomorph.apply_symm_apply _))
      apply₁ := fun y y' h => by
        obtain ⟨ya, hya⟩ := exists_extend_mem_stdRealization i₁.symm.e.injective
          (fun s hs => (i₁.symm.mem_iff s).2 hs) y
        obtain ⟨w, hw⟩ := exists_extend_mem_stdRealization F₁.injective₁ F₁.mem₁ ya
        have hval : ∀ v, (w : _ → ℝ) (F₁.ι₁ (i₁.e.symm v)) = (y : _ → ℝ) v := fun v => by
          rw [hw, F₁.injective₁.extend_apply, hya]
          exact i₁.symm.e.injective.extend_apply _ _ v
        rw [hA.apply₁ w y' (TriangulationB.apply_eq_of_comp_eq hA.strictMono₁.injective
            (F₁.injective₁.comp i₁.e.symm.injective) y w y' hval h),
          F₁.apply₁ ya w fun v => by rw [hw, F₁.injective₁.extend_apply],
          i₁.symm.apply y ya fun v => by
            rw [hya]; exact i₁.symm.e.injective.extend_apply _ _ v]
        exact (he₁ _).trans (congrArg W.incl₁ (e₁.toDiffeomorph.apply_symm_apply _))
      path := P
      path₀ := fun v => by
        obtain ⟨h₁, l₁⟩ := hP₀ (g₀ (F₀.ι₀ (i₀.e.symm v))) _ rfl
        obtain ⟨h₂, l₂⟩ := F₀.path₀ (i₀.e.symm v)
        obtain ⟨h₃, l₃⟩ := i₀.symm.path v
        have hv : F₀.T.vertex (F₀.ι₀ (i₀.e.symm v)) = W₀.incl₀ (a.T.vertex (i₀.e.symm v)) :=
          vertex_eq_apply (f := ⟨W₀.incl₀, W₀.isClosedEmbedding₀.continuous⟩) F₀.apply₀
            F₀.injective₀ _
        have hd := hA₀ (a.T.vertex (i₀.e.symm v))
        rw [← hv] at hd
        obtain ⟨hw, hδ⟩ := hd
        exact ⟨_, homotopic_cast_trans (homotopic_cast_trans (homotopic_cast_trans l₁
          (homotopic_cast_symm (trans_homotopic_cast hw _ hδ (F₀.path _)).symm)) l₂) l₃⟩
      path₁ := fun v => by
        obtain ⟨h₁, l₁⟩ := hP₁ (g₁ (F₁.ι₁ (i₁.e.symm v))) _ rfl
        obtain ⟨h₂, l₂⟩ := F₁.path₁ (i₁.e.symm v)
        obtain ⟨h₃, l₃⟩ := i₁.symm.path v
        have hv : F₁.T.vertex (F₁.ι₁ (i₁.e.symm v)) = W₁.incl₁ (d.T.vertex (i₁.e.symm v)) :=
          vertex_eq_apply (f := ⟨W₁.incl₁, W₁.isClosedEmbedding₁.continuous⟩) F₁.apply₁
            F₁.injective₁ _
        have hd := hA₁ (d.T.vertex (i₁.e.symm v))
        rw [← hv] at hd
        obtain ⟨hw, hδ⟩ := hd
        exact ⟨_, homotopic_cast_trans (homotopic_cast_trans (homotopic_cast_trans l₁
          (homotopic_cast_symm (trans_homotopic_cast hw _ hδ (F₁.path _)).symm)) l₂) l₃⟩ }
  refine ⟨F, g₀, g₁, hA, fun v => by simp [F], fun v => by simp [F],
    @fun k _ Gr _ C _ _ _ _ _ _ _ _ _ γ φ R => Matrix.ext fun c₂ c₀ => ?_⟩
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  refine Filling.value_eq_sum φ R F₀ F₁ F i i₀ i₁ (f₀ := g₀) (f₁ := g₁)
    { left₀ := F₀.isOrdEmbedding₁
      right₀ := i.isOrdEmbedding.trans F₁.isOrdEmbedding₀
      left := ⟨hA.strictMono₀.injective, fun _ _ h _ => hA.strictMono₀ h, hA.mem₀⟩
      right := ⟨hA.strictMono₁.injective, fun _ _ h _ => hA.strictMono₁ h, hA.mem₁⟩
      comm := hA.comm
      exists_mem := hA.exists_mem
      inter := ?_
      card_le := ?_ }
    (fun v => by simp [F]) (fun v => by simp [F]) ?_ ?_ ?_ ?_
    (F₀.isOfClass.exists_ordTetrahedron hfin) (F₁.isOfClass.exists_ordTetrahedron hfin)
    (i.colEquiv φ R) (fun c => ⟨i.colEquiv_label c, i.colEquiv_triangle c⟩)
    ⟨i₀.colEquiv_label c₀, i₀.colEquiv_triangle c₀⟩ ⟨i₁.colEquiv_label c₂, i₁.colEquiv_triangle c₂⟩
  · intro t₀ ht₀ t₁ ht₁ heq
    set S : Finset (Fin b.T.numVertices) := Finset.univ.filter fun u => F₀.ι₁ u ∈ t₀
    have hS₀ : S.image F₀.ι₁ = t₀ := Finset.ext fun v => by
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨u, hu, huv⟩ => huv ▸ hu, fun hv => ?_⟩
      obtain ⟨v₁, -, hv₁⟩ := Finset.mem_image.1 (heq ▸ Finset.mem_image_of_mem g₀ hv)
      obtain ⟨w, rfl, -⟩ := hA.inter v v₁ hv₁.symm
      exact ⟨w, hv, rfl⟩
    have hS₁ : (S.image i.e).image F₁.ι₀ = t₁ := by
      refine Finset.image_injective hA.strictMono₁.injective ?_
      rw [← heq, ← hS₀, Finset.image_image, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun u _ => (hA.comm u).symm
    exact ⟨S, hinter S (hS₀ ▸ ht₀) (hS₁ ▸ ht₁), hS₀⟩
  · intro s hs
    have := b.isOfClass.card_le (fun _ => BoundarylessManifold.isInteriorPoint) hs
    rwa [finrank_euclideanSpace_fin] at this
  · intro u v h
    exact (edgeDegree_map φ (f := ⟨j₀, hc₀.continuous⟩) hA.strictMono₀.injective hA.mem₀ hA.apply₀
      W.charMap (W.charMap.comp ⟨j₀, hc₀.continuous⟩) (fun _ => rfl) q₀ P
      (fun w => hP₀ _ w rfl) h).trans
      (edgeDegree_trans_paths φ (g := W.charMap.comp ⟨j₀, hc₀.continuous⟩) δ₀ hδ₀ F₀.T F₀.path u v)
  · intro u v h
    exact (edgeDegree_map φ (f := ⟨j₁, hc₁.continuous⟩) hA.strictMono₁.injective hA.mem₁ hA.apply₁
      W.charMap (W.charMap.comp ⟨j₁, hc₁.continuous⟩) (fun _ => rfl) q₁ P
      (fun w => hP₁ _ w rfl) h).trans
      (edgeDegree_trans_paths φ (g := W.charMap.comp ⟨j₁, hc₁.continuous⟩) δ₁ hδ₁ F₁.T F₁.path u v)
  · intro s s' hs'
    exact F₀.isOfClass.sign_eq_of_injective hT F₀.isFundamentalCycle hε hc₀
      hj₀ (fun y _ => (W₀.orientation.preservesAt_toOrientation_iff W.orientation y).2 (hp₀ y))
      (TriangulationB.toSingular_eq_comp hA.strictMono₀ hA.apply₀ s s' hs')
  · intro s s' hs'
    exact F₁.isOfClass.sign_eq_of_injective hT F₁.isFundamentalCycle hε hc₁
      hj₁ (fun y _ => (W₁.orientation.preservesAt_toOrientation_iff W.orientation y).2 (hp₁ y))
      (TriangulationB.toSingular_eq_comp hA.strictMono₁ hA.apply₁ s s' hs')

/-- **Fillings glue, and the value is the product.** -/
theorem exists_filling_gluing (G : XCobordism.Gluing W₀ W₁ W f) (i : Mark.Iso f b c)
    (i₀ : Mark.Iso G.base₀ a a') (i₁ : Mark.Iso G.base₁ d d')
    (F₀ : Filling W₀ a b) (F₁ : Filling W₁ c d)
    (hord : ∀ u v, F₀.ι₁ u < F₀.ι₁ v ↔ F₁.ι₀ (i.e u) < F₁.ι₀ (i.e v))
    (hinter : ∀ s : Finset (Fin b.T.numVertices), s.image F₀.ι₁ ∈ F₀.T.faces →
      (s.image i.e).image F₁.ι₀ ∈ F₁.T.faces → s ∈ b.T.faces) :
    ∃ F : Filling W a' d', ∀ {k : Type w} [Field k] {Gr : Type w'} [Group Gr] {C : Type u₁}
      [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
      [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
      [IsAdditiveSpherical k C] {γ : Grading Gr C} (φ : FundamentalGroup.Concat X x ≃* Gr)
      (R : Reps k γ),
        (F.value φ R).submatrix (i₁.colEquiv φ R) (i₀.colEquiv φ R) =
          (F₁.value φ R).submatrix id (i.colEquiv φ R) * F₀.value φ R := by
  obtain ⟨F, g₀, g₁, -, -, -, hF⟩ := exists_filling_amalgam (G.contMDiff₀.of_le (by simp))
    (G.contMDiff₁.of_le (by simp)) G.isClosedEmbedding₀.injective G.isClosedEmbedding₁.injective
    G.isPreserving₀ G.isPreserving₁
    (fun y => (Set.mem_union _ _ _).1 (G.range_union.symm ▸ Set.mem_univ y))
    G.range_inter.subset G.glue G.base₀ G.incl₀_comp G.base₁ G.incl₁_comp
    (fun w => (Path.refl (W₀.charMap w)).cast (G.charMap₀ w) rfl)
    (fun w => (Path.refl (W₁.charMap w)).cast (G.charMap₁ w) rfl)
    (fun p q l => refl_cast_intertwines G.charMap₀ _ l)
    (fun p q l => refl_cast_intertwines G.charMap₁ _ l)
    (fun m => ⟨(G.charMap₀ _).symm, refl_cast_trivial (G.charMap₀ _)⟩)
    (fun m => ⟨(G.charMap₁ _).symm, refl_cast_trivial (G.charMap₁ _)⟩)
    (fun m => ⟨congrArg W.charMap (G.glue m), (G.charMap₀ _).symm.trans
      ((congrArg W.charMap (G.glue m)).trans (G.charMap₁ _)), refl_cast_homotopic _ _ _ _⟩)
    i i₀ i₁ F₀ F₁ hord hinter
  exact ⟨F, hF⟩

end HQFT.StateSum

end
