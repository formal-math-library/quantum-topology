/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.HQFT.StateSum.Reps

/-!
# The value of a glued filling

If the triangulation of a filling is glued from those of two fillings along the middle mark,
compatibly with signs, degrees and the outer marks, its value is the product of their values:
`HQFT.StateSum.Filling.value_eq_sum`.  A colour `c` of the middle mark weighs the edges with
their dimensions in the first factor and with one in the second, and the powers of the dimension
of the neutral component add up since the middle vertices are counted in the first factor only.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The increasing ordering of a tetrahedron is positive exactly when its sign is one. -/
theorem toFun_mem_signedOrderings_iff (ε : T.Simplex 3 → ℤˣ)
    (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (s : T.Simplex 3)
    (hs : s.1 = Finset.univ.image σ.toFun) : σ.toFun ∈ T.signedOrderings ε ↔ ε s = 1 := by
  have hmono : StrictMono σ.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1]
  have hv : σ.toFun = s.vertex :=
    Finset.orderEmbOfFin_unique s.2.2 (fun i => by simp [hs]) hmono
  constructor
  · rintro ⟨s', π, hp, hπ⟩
    obtain rfl : s' = s := by
      refine Subtype.ext ?_
      rw [hs, hp, ← Finset.image_image, Finset.image_univ_equiv]
      exact (Finset.image_orderEmbOfFin_univ _ _).symm
    have : π = 1 := Equiv.ext fun i => s'.vertex.injective (by
      rw [Equiv.Perm.one_apply, ← congrFun hv i, congrFun hp i, Function.comp_apply])
    rw [← hπ, this, Equiv.Perm.sign_one]
  · intro h
    exact ⟨s, 1, by simp [hv], by rw [h, Equiv.Perm.sign_one]⟩

/-- The simplex of an ordered tetrahedron. -/
theorem exists_simplex_toFun (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    ∃ s : T.Simplex 3, s.1 = Finset.univ.image σ.toFun := by
  have hmono : StrictMono σ.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1]
  have hv : Finset.univ.image σ.toFun = {σ.1.1, σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Finset.mem_insert, Finset.mem_singleton, IsEmpty.exists_iff, or_false]
    exact or_congr eq_comm (or_congr eq_comm (or_congr eq_comm eq_comm))
  exact ⟨⟨_, hv ▸ σ.2.2.2.2,
    (Finset.card_image_of_injective _ hmono.injective).trans (Finset.card_fin 4)⟩, rfl⟩

end TriangulationB

namespace StateSum.IsUnion

variable {A A₁ A₂ A₀ : Type*} {i₁ : A₀ → A₁} {i₂ : A₀ → A₂} {j₁ : A₁ → A} {j₂ : A₂ → A}

theorem card_add [Fintype A] [Fintype A₁] [Fintype A₂] [Fintype A₀]
    (h : IsUnion i₁ i₂ j₁ j₂) (hi : Function.Injective i₁) :
    Fintype.card A + Fintype.card A₀ = Fintype.card A₁ + Fintype.card A₂ := by
  classical
  have hu : Finset.univ.image j₁ ∪ Finset.univ.image j₂ = Finset.univ :=
    Finset.eq_univ_of_forall fun a => by simpa using h.cover a
  have hn : Finset.univ.image j₁ ∩ Finset.univ.image j₂ = Finset.univ.image (j₁ ∘ i₁) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply]
    refine ⟨?_, fun ⟨c, hc⟩ => ⟨⟨i₁ c, hc⟩, i₂ c, (h.comm c).symm.trans hc⟩⟩
    rintro ⟨⟨b, rfl⟩, b', hb'⟩
    obtain ⟨c, rfl⟩ := h.inter b b' hb'.symm
    exact ⟨c, rfl⟩
  have := Finset.card_union_add_card_inter (Finset.univ.image j₁) (Finset.univ.image j₂)
  rwa [hu, hn, Finset.card_image_of_injective _ (h.injective₁.comp hi),
    Finset.card_image_of_injective _ h.injective₁, Finset.card_image_of_injective _ h.injective₂,
    Finset.card_univ, Finset.card_univ, Finset.card_univ, Finset.card_univ] at this

end StateSum.IsUnion

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ)

/-- A nonzero weight of a tetrahedron bounds the states of its faces by their ranks. -/
theorem Reps.lt_rank_of_ne_zero {a b c d e f : R.Label} {i₀ i₁ i₂ i₃ : ℕ}
    (h : R.gp a b c d e f i₀ i₁ i₂ i₃ ≠ 0 ∨ R.gn a b c d e f i₀ i₁ i₂ i₃ ≠ 0) :
    i₀ < R.rank d e c ∧ i₁ < R.rank d f b ∧ i₂ < R.rank e f a ∧ i₃ < R.rank c b a := by
  by_contra hn
  simp only [not_and_or, not_lt] at hn
  rcases h with h | h
  · exact h (R.gp_eq_zero_of_rank_le hn)
  · exact h (R.gn_eq_zero_of_rank_le hn)

namespace Mark

variable {M N : XManifold.{u} X x 2} {g : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}

theorem Iso.exists_push_edge (i : Mark.Iso g m m')
    (e : m'.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ∃ e' : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge, e'.push i.isOrdEmbedding = e :=
  i.isOrdEmbedding.exists_push_edge e (s := ({e.1.1, e.1.2} : Finset _).image i.e.symm)
    ((i.mem_iff _).1 (by simpa [Finset.image_image] using e.2.2))
    (by simp)

theorem Iso.exists_push_triangle (i : Mark.Iso g m m')
    (t : m'.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ∃ t' : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      t'.push i.isOrdEmbedding = t :=
  i.isOrdEmbedding.exists_push_triangle t
    (s := ({t.1.1, t.1.2.1, t.1.2.2} : Finset _).image i.e.symm)
    ((i.mem_iff _).1 (by simpa [Finset.image_image] using t.2.2.2))
    (by simp)

/-- The colouring `c'` is `c` carried along the isomorphism `i`. -/
structure Iso.CarriesCol (i : Mark.Iso g m m') (c : m.Col φ R) (c' : m'.Col φ R) : Prop where
  label : ∀ e, m'.label φ R c'.1 (OrdEdge.push i.isOrdEmbedding e) = m.label φ R c.1 e
  state : ∀ t, (c'.2 (OrdTriangle.push i.isOrdEmbedding t) : ℕ) = c.2 t

/-- A colouring is determined by its labels and states. -/
theorem col_injective (m : Mark x M) : Function.Injective fun c : m.Col φ R =>
    (m.label φ R c.1, fun t => (c.2 t : ℕ)) := by
  rintro ⟨ℓ, s⟩ ⟨ℓ', s'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain rfl : ℓ = ℓ' := funext fun e =>
    eq_of_heq (Sigma.mk.inj_iff.1 (congrFun h.1 e)).2
  exact Sigma.ext rfl (heq_of_eq (funext fun t => Fin.ext (congrFun h.2 t)))

end Mark

namespace Filling

section Weights

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁)

theorem isOrdEmbedding₀ : IsOrdEmbedding F.ι₀ m₀.T.complex.toPreAbstractSimplicialComplex
    F.T.complex.toPreAbstractSimplicialComplex :=
  ⟨F.injective₀, F.lt₀, F.mem₀⟩

theorem isOrdEmbedding₁ : IsOrdEmbedding F.ι₁ m₁.T.complex.toPreAbstractSimplicialComplex
    F.T.complex.toPreAbstractSimplicialComplex :=
  ⟨F.injective₁, F.lt₁, F.mem₁⟩

variable (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R)

open Classical in
theorem edgeWeight_ι₀ (e : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge) (j : R.Label) :
    F.edgeWeight φ R c₀ c₁ (F.ι₀ e.1.1) (F.ι₀ e.1.2) j =
      if j = m₀.label φ R c₀.1 e then 1 else 0 := by
  exact congrFun ((Subtype.val_injective.comp
    (OrdEdge.push_injective F.isOrdEmbedding₀)).extend_apply _ _ e) j

open Classical in
theorem edgeWeight_ι₁ (e : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge) (j : R.Label) :
    F.edgeWeight φ R c₀ c₁ (F.ι₁ e.1.1) (F.ι₁ e.1.2) j =
      if j = m₁.label φ R c₁.1 e then R.weight j else 0 := by
  refine (congrFun (Function.extend_apply' _ _ _ fun ⟨e', he'⟩ =>
    F.ι₀_ne_ι₁ _ _ (congrArg Prod.fst he')) j).trans ?_
  exact congrFun ((Subtype.val_injective.comp
    (OrdEdge.push_injective F.isOrdEmbedding₁)).extend_apply _ _ e) j

open Classical in
theorem edgeWeight_of_notMem (e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (h₀ : e ∉ Set.range (OrdEdge.push F.isOrdEmbedding₀))
    (h₁ : e ∉ Set.range (OrdEdge.push F.isOrdEmbedding₁)) (j : R.Label) :
    F.edgeWeight φ R c₀ c₁ e.1.1 e.1.2 j =
      if j.1 = F.deg φ e.1.1 e.1.2 then R.weight j else 0 := by
  exact (congrFun (Function.extend_apply' _ _ _ fun ⟨e', he'⟩ => h₀ ⟨e', Subtype.ext he'⟩)
    j).trans (congrFun (Function.extend_apply' _ _ _ fun ⟨e', he'⟩ => h₁ ⟨e', Subtype.ext he'⟩) j)

open Classical in
theorem triangleWeight_ι₀ (t : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) (i : ℕ) :
    F.triangleWeight φ R c₀ c₁ (F.ι₀ t.1.1) (F.ι₀ t.1.2.1) (F.ι₀ t.1.2.2) i =
      if i = (c₀.2 t : ℕ) then 1 else 0 := by
  exact congrFun ((Subtype.val_injective.comp
    (OrdTriangle.push_injective F.isOrdEmbedding₀)).extend_apply _ _ t) i

open Classical in
theorem triangleWeight_ι₁ (t : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) (i : ℕ) :
    F.triangleWeight φ R c₀ c₁ (F.ι₁ t.1.1) (F.ι₁ t.1.2.1) (F.ι₁ t.1.2.2) i =
      if i = (c₁.2 t : ℕ) then 1 else 0 := by
  refine (congrFun (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ =>
    F.ι₀_ne_ι₁ _ _ (congrArg Prod.fst ht')) i).trans ?_
  exact congrFun ((Subtype.val_injective.comp
    (OrdTriangle.push_injective F.isOrdEmbedding₁)).extend_apply _ _ t) i

theorem triangleWeight_of_notMem (t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    (h₀ : t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₀))
    (h₁ : t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₁)) (i : ℕ) :
    F.triangleWeight φ R c₀ c₁ t.1.1 t.1.2.1 t.1.2.2 i = 1 := by
  exact (congrFun (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ => h₀ ⟨t', Subtype.ext ht'⟩)
    i).trans (congrFun (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ => h₁ ⟨t', Subtype.ext ht'⟩) i)

/-- A label with nonzero weight on an edge has the degree of the edge. -/
theorem fst_eq_deg_of_edgeWeight_ne_zero
    (e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge) {j : R.Label}
    (hj : F.edgeWeight φ R c₀ c₁ e.1.1 e.1.2 j ≠ 0) : j.1 = F.deg φ e.1.1 e.1.2 := by
  by_cases h₀ : e ∈ Set.range (OrdEdge.push F.isOrdEmbedding₀)
  · obtain ⟨e', rfl⟩ := h₀
    obtain rfl : j = m₀.label φ R c₀.1 e' := by
      by_contra h
      exact hj ((F.edgeWeight_ι₀ φ R c₀ c₁ e' j).trans (if_neg h))
    exact (F.deg_ι₀ φ e'.2.2).symm
  · by_cases h₁ : e ∈ Set.range (OrdEdge.push F.isOrdEmbedding₁)
    · obtain ⟨e', rfl⟩ := h₁
      obtain rfl : j = m₁.label φ R c₁.1 e' := by
        by_contra h
        exact hj ((F.edgeWeight_ι₁ φ R c₀ c₁ e' j).trans (if_neg h))
      exact (F.deg_ι₁ φ e'.2.2).symm
    · by_contra h
      exact hj ((F.edgeWeight_of_notMem φ R c₀ c₁ e h₀ h₁ j).trans (if_neg h))

/-- The terms of the value of a filling have finite support when every triangle lies in a
tetrahedron. -/
theorem finite_support_term
    (hpure : ∀ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ∃ σ : F.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    (P : Set (Fin 4 → Fin F.T.numVertices)) :
    (Function.support (_root_.StateSum.positionalTerm R.gp R.gn ∅ (F.edgeWeight φ R c₀ c₁)
      (F.triangleWeight φ R c₀ c₁) F.T.complex.toPreAbstractSimplicialComplex P)).Finite := by
  classical
  have hJ : (⋃ p : Fin F.T.numVertices × Fin F.T.numVertices,
      Set.range (Sigma.mk (β := fun g => Fin (R.n g)) (F.deg φ p.1 p.2))).Finite :=
    Set.finite_iUnion fun _ => Set.finite_range _
  refine _root_.StateSum.finite_support_positionalTerm (Set.toFinite _) hJ (Set.finite_Iio
      (Finset.sup (hJ.toFinset ×ˢ hJ.toFinset ×ˢ hJ.toFinset) fun p =>
        R.rank p.1 p.2.1 p.2.2))
    (fun e j hj => Set.mem_iUnion.2 ⟨(e.1.1, e.1.2), ?_⟩)
    (fun a b c d e f ha hb hc hd he hf i₀ i₁ i₂ i₃ hne => ?_) fun t => Or.inr ?_
  · obtain ⟨g, i⟩ := j
    obtain rfl : g = _ := F.fst_eq_deg_of_edgeWeight_ne_zero φ R c₀ c₁ e hj
    exact ⟨i, rfl⟩
  · have hle : ∀ {p q r}, p ∈ hJ.toFinset → q ∈ hJ.toFinset → r ∈ hJ.toFinset →
        R.rank p q r ≤ Finset.sup (hJ.toFinset ×ˢ hJ.toFinset ×ˢ hJ.toFinset) fun p =>
          R.rank p.1 p.2.1 p.2.2 := fun {p q r} hp hq hr =>
      Finset.le_sup (f := fun p : R.Label × R.Label × R.Label => R.rank p.1 p.2.1 p.2.2)
        (b := (p, q, r)) (by simp only [Finset.mem_product]; exact ⟨hp, hq, hr⟩)
    rw [← hJ.mem_toFinset] at ha hb hc hd he hf
    obtain ⟨h0, h1, h2, h3⟩ := R.lt_rank_of_ne_zero hne
    exact ⟨h0.trans_le (hle hd he hc), h1.trans_le (hle hd hf hb), h2.trans_le (hle he hf ha),
      h3.trans_le (hle hc hb ha)⟩
  · obtain ⟨σ, hσ⟩ := hpure t
    exact ⟨σ, fun i => Set.notMem_empty _, hσ⟩

/-- An embedding that keeps the signs keeps the orderings of the negated signs. -/
theorem comp_mem_signedOrderings {W' : XCobordism.{u} X x 2} {n₀ : Mark x W'.xBase₀}
    {n₁ : Mark x W'.xBase₁} (F' : Filling W' n₀ n₁)
    {f : Fin F.T.numVertices → Fin F'.T.numVertices}
    (hf : IsOrdEmbedding f F.T.complex.toPreAbstractSimplicialComplex
      F'.T.complex.toPreAbstractSimplicialComplex)
    (hsign : ∀ (s : F.T.Simplex 3) (s' : F'.T.Simplex 3), s'.1 = s.1.image f →
      F'.sign s' = F.sign s)
    (σ : F.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    f ∘ σ.toFun ∈ F'.T.signedOrderings (fun s => -F'.sign s) ↔
      σ.toFun ∈ F.T.signedOrderings (fun s => -F.sign s) := by
  obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun σ
  obtain ⟨s', hs'⟩ := TriangulationB.exists_simplex_toFun (σ.push hf)
  have hss' : s'.1 = s.1.image f := by
    rw [hs', hs, OrdTetrahedron.toFun_push, Finset.image_image]
  rw [← OrdTetrahedron.toFun_push hf,
    TriangulationB.toFun_mem_signedOrderings_iff _ _ s' hs',
    TriangulationB.toFun_mem_signedOrderings_iff _ _ s hs, hsign s s' hss']

end Weights

variable {W₀ W₁ W : XCobordism.{u} X x 2} {m₀ : Mark x W₀.xBase₀} {m : Mark x W₀.xBase₁}
  {m' : Mark x W₁.xBase₀} {m₂ : Mark x W₁.xBase₁} {n₀ : Mark x W.xBase₀}
  {n₂ : Mark x W.xBase₁} {g : W₀.xBase₁.XHomeomorph W₁.xBase₀}
  {g₀ : W₀.xBase₀.XHomeomorph W.xBase₀} {g₂ : W₁.xBase₁.XHomeomorph W.xBase₁}

/-- **The value of a glued filling is the product of the values.**  The triangulation of `F` is
glued from those of `F₀` and `F₁` along the middle mark, carrying their signs, degrees and outer
marks.  The colours of the outer marks are carried along their isomorphisms, and `cm` carries
those of the middle mark. -/
theorem value_eq_sum (F₀ : Filling W₀ m₀ m) (F₁ : Filling W₁ m' m₂) (F : Filling W n₀ n₂)
    (i : Mark.Iso g m m') (i₀ : Mark.Iso g₀ m₀ n₀) (i₂ : Mark.Iso g₂ m₂ n₂)
    {f₀ : Fin F₀.T.numVertices → Fin F.T.numVertices}
    {f₁ : Fin F₁.T.numVertices → Fin F.T.numVertices}
    (h : IsGluing m.T.complex.toPreAbstractSimplicialComplex
      F₀.T.complex.toPreAbstractSimplicialComplex F₁.T.complex.toPreAbstractSimplicialComplex
      F.T.complex.toPreAbstractSimplicialComplex F₀.ι₁ (F₁.ι₀ ∘ i.e) f₀ f₁)
    (h₀ : ∀ v, F.ι₀ (i₀.e v) = f₀ (F₀.ι₀ v)) (h₂ : ∀ v, F.ι₁ (i₂.e v) = f₁ (F₁.ι₁ v))
    (hdeg₀ : ∀ u v, {u, v} ∈ F₀.T.faces → F.deg φ (f₀ u) (f₀ v) = F₀.deg φ u v)
    (hdeg₁ : ∀ u v, {u, v} ∈ F₁.T.faces → F.deg φ (f₁ u) (f₁ v) = F₁.deg φ u v)
    (hsign₀ : ∀ (s : F₀.T.Simplex 3) (s' : F.T.Simplex 3), s'.1 = s.1.image f₀ →
      F.sign s' = F₀.sign s)
    (hsign₁ : ∀ (s : F₁.T.Simplex 3) (s' : F.T.Simplex 3), s'.1 = s.1.image f₁ →
      F.sign s' = F₁.sign s)
    (hpure₀ : ∀ t : F₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ∃ σ : F₀.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    (hpure₁ : ∀ t : F₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ∃ σ : F₁.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    [Fintype (m.Col φ R)] (cm : m.Col φ R ≃ m'.Col φ R) (hcm : ∀ c, i.CarriesCol φ R c (cm c))
    {c₀ : m₀.Col φ R} {d₀ : n₀.Col φ R} (hd₀ : i₀.CarriesCol φ R c₀ d₀)
    {c₂ : m₂.Col φ R} {d₂ : n₂.Col φ R} (hd₂ : i₂.CarriesCol φ R c₂ d₂) :
    F.value φ R d₂ d₀ = ∑ c, F₁.value φ R c₂ (cm c) * F₀.value φ R c c₀ := by
  classical
  have hvert : _root_.StateSum.IsUnion F₀.ι₁ (F₁.ι₀ ∘ i.e) f₀ f₁ :=
    { injective₁ := h.left.injective
      injective₂ := h.right.injective
      comm := h.comm
      cover := fun v => (h.exists_mem {v} (F.T.singleton_mem v)).imp
        (fun ⟨t, _, ht⟩ => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1
            (ht ▸ Finset.mem_singleton_self v : v ∈ t.image f₀)
          exact ⟨b, hb⟩)
        (fun ⟨t, _, ht⟩ => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1
            (ht ▸ Finset.mem_singleton_self v : v ∈ t.image f₁)
          exact ⟨b, hb⟩)
      inter := fun a b hab => by
        obtain ⟨s, -, hs⟩ := h.inter {a} (F₀.T.singleton_mem a) {b} (F₁.T.singleton_mem b)
          (by simp [hab])
        obtain ⟨c, -, hc⟩ := Finset.mem_image.1
          (hs ▸ Finset.mem_singleton_self a : a ∈ s.image F₀.ι₁)
        exact ⟨c, hc⟩ }
  have hexp : F.T.numVertices - n₀.T.numVertices =
      (F₁.T.numVertices - m'.T.numVertices) + (F₀.T.numVertices - m₀.T.numVertices) := by
    have e₁ := hvert.card_add F₀.injective₁
    have e₂ := Fintype.card_congr i.e
    have e₃ := Fintype.card_congr i₀.e
    have e₄ := Fintype.card_le_of_injective _ F₀.injective₀
    have e₅ := Fintype.card_le_of_injective _ F₁.injective₀
    simp only [Fintype.card_fin] at e₁ e₂ e₃ e₄ e₅
    omega
  -- vertices that the two parts cannot share
  have hne₀ : ∀ a b, f₀ (F₀.ι₀ a) ≠ f₁ b := fun a b hab => by
    obtain ⟨c, hc⟩ := hvert.inter _ _ hab
    exact F₀.ι₀_ne_ι₁ a c hc.symm
  have hne₁ : ∀ a b, f₀ a ≠ f₁ (F₁.ι₁ b) := fun a b hab => by
    obtain ⟨c, rfl⟩ := hvert.inter _ _ hab
    exact F₁.ι₀_ne_ι₁ _ b (h.right.injective ((h.comm c).symm.trans hab))
  have hmid : ∀ (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) (j : R.Label),
      F.edgeWeight φ R d₀ d₂ (f₀ (F₀.ι₁ e.1.1)) (f₀ (F₀.ι₁ e.1.2)) j =
        if j.1 = m.deg φ e.1.1 e.1.2 then R.weight j else 0 := fun e j => by
    refine (F.edgeWeight_of_notMem φ R d₀ d₂ ((e.push F₀.isOrdEmbedding₁).push h.left)
      ?_ ?_ j).trans ?_
    · rintro ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := i₀.exists_push_edge a
      exact F₀.ι₀_ne_ι₁ _ _ (h.left.injective ((h₀ _).symm.trans
        (congrArg (fun e => e.1.1) ha)))
    · rintro ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := i₂.exists_push_edge a
      exact hne₁ _ _ ((congrArg (fun e => e.1.1) ha).symm.trans (h₂ _))
    · refine if_congr (Iff.of_eq (congrArg (j.1 = ·) ?_)) rfl rfl
      exact (hdeg₀ _ _ (e.push F₀.isOrdEmbedding₁).2.2).trans (F₀.deg_ι₁ φ e.2.2)
  have hmid' : ∀ (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) (j : ℕ),
      F.triangleWeight φ R d₀ d₂ (f₀ (F₀.ι₁ t.1.1)) (f₀ (F₀.ι₁ t.1.2.1))
        (f₀ (F₀.ι₁ t.1.2.2)) j = 1 := fun t j => by
    refine F.triangleWeight_of_notMem φ R d₀ d₂ ((t.push F₀.isOrdEmbedding₁).push h.left)
      ?_ ?_ j
    · rintro ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := i₀.exists_push_triangle a
      exact F₀.ι₀_ne_ι₁ _ _ (h.left.injective ((h₀ _).symm.trans
        (congrArg (fun e => e.1.1) ha)))
    · rintro ⟨a, ha⟩
      obtain ⟨a, rfl⟩ := i₂.exists_push_triangle a
      exact hne₁ _ _ ((congrArg (fun e => e.1.1) ha).symm.trans (h₂ _))
  have hkey := _root_.StateSum.positionalSum_eq_sum_mul h
    (fun c : m.Col φ R => m.label φ R c.1) (fun c t => (c.2 t : ℕ)) (m.col_injective φ R)
    (gp := R.gp) (gn := R.gn) (Q := ∅) (Q₁ := ∅) (Q₂ := ∅)
    (P := F.T.signedOrderings fun s => -F.sign s)
    (P₁ := F₀.T.signedOrderings fun s => -F₀.sign s)
    (P₂ := F₁.T.signedOrderings fun s => -F₁.sign s)
    (de := F.edgeWeight φ R d₀ d₂) (de₁ := fun c => F₀.edgeWeight φ R c₀ c)
    (de₂ := fun c => F₁.edgeWeight φ R (cm c) c₂)
    (wt := F.triangleWeight φ R d₀ d₂) (wt₁ := fun c => F₀.triangleWeight φ R c₀ c)
    (wt₂ := fun c => F₁.triangleWeight φ R (cm c) c₂)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (F₀.comp_mem_signedOrderings F h.left hsign₀)
    (F₁.comp_mem_signedOrderings F h.right hsign₁)
    ?he₁ ?he₂ ?he₀₁ ?he₀₂ ?he₀ ?ht₁ ?ht₂ ?ht₀₁ ?ht₀₂ ?ht₀ ?hcol
    (fun c => F₀.finite_support_term φ R c₀ c hpure₀ _)
    (fun c => F₁.finite_support_term φ R (cm c) c₂ hpure₁ _)
  case he₁ =>
    refine fun c e he => funext fun j => ?_
    by_cases he₀ : e ∈ Set.range (OrdEdge.push F₀.isOrdEmbedding₀)
    · obtain ⟨a, rfl⟩ := he₀
      refine (F₀.edgeWeight_ι₀ φ R c₀ c a j).trans ?_
      rw [← hd₀.label a, ← F.edgeWeight_ι₀ φ R d₀ d₂]
      exact congrArg₂ (fun u v => F.edgeWeight φ R d₀ d₂ u v j) (h₀ _) (h₀ _)
    · refine (F₀.edgeWeight_of_notMem φ R c₀ c e he₀ he j).trans ?_
      rw [← hdeg₀ _ _ e.2.2]
      refine (F.edgeWeight_of_notMem φ R d₀ d₂ (e.push h.left) ?_ ?_ j).symm
      · rintro ⟨a, ha⟩
        obtain ⟨a, rfl⟩ := i₀.exists_push_edge a
        exact he₀ ⟨a, OrdEdge.push_injective h.left (ha ▸ Subtype.ext
          (Prod.ext (h₀ _).symm (h₀ _).symm))⟩
      · rintro ⟨a, ha⟩
        obtain ⟨a, rfl⟩ := i₂.exists_push_edge a
        exact hne₁ _ _ ((congrArg (fun e => e.1.1) ha).symm.trans (h₂ _))
  case he₂ =>
    refine fun c e he => funext fun j => ?_
    by_cases he₂ : e ∈ Set.range (OrdEdge.push F₁.isOrdEmbedding₁)
    · obtain ⟨a, rfl⟩ := he₂
      refine (F₁.edgeWeight_ι₁ φ R (cm c) c₂ a j).trans ?_
      rw [← hd₂.label a, ← F.edgeWeight_ι₁ φ R d₀ d₂]
      exact congrArg₂ (fun u v => F.edgeWeight φ R d₀ d₂ u v j) (h₂ _) (h₂ _)
    · have he₀ : e ∉ Set.range (OrdEdge.push F₁.isOrdEmbedding₀) := by
        rintro ⟨a, rfl⟩
        obtain ⟨a, rfl⟩ := i.exists_push_edge a
        exact he ⟨a, rfl⟩
      refine (F₁.edgeWeight_of_notMem φ R (cm c) c₂ e he₀ he₂ j).trans ?_
      rw [← hdeg₁ _ _ e.2.2]
      refine (F.edgeWeight_of_notMem φ R d₀ d₂ (e.push h.right) ?_ ?_ j).symm
      · rintro ⟨a, ha⟩
        obtain ⟨a, rfl⟩ := i₀.exists_push_edge a
        exact hne₀ _ _ ((h₀ _).symm.trans (congrArg (fun e => e.1.1) ha))
      · rintro ⟨a, ha⟩
        obtain ⟨a, rfl⟩ := i₂.exists_push_edge a
        exact he₂ ⟨a, OrdEdge.push_injective h.right (ha ▸ Subtype.ext
          (Prod.ext (h₂ _).symm (h₂ _).symm))⟩
  case he₀₁ =>
    intro c e j hj
    by_contra hne
    exact hj ((F₀.edgeWeight_ι₁ φ R c₀ c e j).trans (if_neg hne))
  case he₀₂ =>
    intro c e j hj
    by_contra hne
    refine hj ((F₁.edgeWeight_ι₀ φ R (cm c) c₂ (e.push i.isOrdEmbedding) j).trans (if_neg ?_))
    rwa [(hcm c).label]
  case he₀ =>
    intro c e
    rw [hmid, if_pos (by exact rfl), F₀.edgeWeight_ι₁, if_pos rfl]
    exact (congrArg _ ((F₁.edgeWeight_ι₀ φ R (cm c) c₂ (e.push i.isOrdEmbedding) _).trans
      (if_pos ((hcm c).label e).symm))).trans (mul_one _)
  case ht₁ =>
    refine fun c t ht => funext fun j => ?_
    by_cases ht₀ : t ∈ Set.range (OrdTriangle.push F₀.isOrdEmbedding₀)
    · obtain ⟨a, rfl⟩ := ht₀
      refine (F₀.triangleWeight_ι₀ φ R c₀ c a j).trans ?_
      rw [← hd₀.state a, ← F.triangleWeight_ι₀ φ R d₀ d₂]
      simp only [OrdTriangle.push, h₀]
    · refine (F₀.triangleWeight_of_notMem φ R c₀ c t ht₀ ht j).trans ?_
      refine (F.triangleWeight_of_notMem φ R d₀ d₂ (t.push h.left) ?_ ?_ j).symm
      · rintro ⟨a, ha⟩
        obtain ⟨a, rfl⟩ := i₀.exists_push_triangle a
        exact ht₀ ⟨a, OrdTriangle.push_injective h.left (ha ▸ Subtype.ext
          (Prod.ext (h₀ _).symm (Prod.ext (h₀ _).symm (h₀ _).symm)))⟩
      · rintro ⟨a, ha⟩
        obtain ⟨a, rfl⟩ := i₂.exists_push_triangle a
        exact hne₁ _ _ ((congrArg (fun e => e.1.1) ha).symm.trans (h₂ _))
  case ht₂ =>
    refine fun c t ht => funext fun j => ?_
    by_cases ht₂ : t ∈ Set.range (OrdTriangle.push F₁.isOrdEmbedding₁)
    · obtain ⟨a, rfl⟩ := ht₂
      refine (F₁.triangleWeight_ι₁ φ R (cm c) c₂ a j).trans ?_
      rw [← hd₂.state a, ← F.triangleWeight_ι₁ φ R d₀ d₂]
      simp only [OrdTriangle.push, h₂]
    · have ht₀ : t ∉ Set.range (OrdTriangle.push F₁.isOrdEmbedding₀) := by
        rintro ⟨a, rfl⟩
        obtain ⟨a, rfl⟩ := i.exists_push_triangle a
        exact ht ⟨a, rfl⟩
      refine (F₁.triangleWeight_of_notMem φ R (cm c) c₂ t ht₀ ht₂ j).trans ?_
      refine (F.triangleWeight_of_notMem φ R d₀ d₂ (t.push h.right) ?_ ?_ j).symm
      · rintro ⟨a, ha⟩
        obtain ⟨a, rfl⟩ := i₀.exists_push_triangle a
        exact hne₀ _ _ ((h₀ _).symm.trans (congrArg (fun e => e.1.1) ha))
      · rintro ⟨a, ha⟩
        obtain ⟨a, rfl⟩ := i₂.exists_push_triangle a
        exact ht₂ ⟨a, OrdTriangle.push_injective h.right (ha ▸ Subtype.ext
          (Prod.ext (h₂ _).symm (Prod.ext (h₂ _).symm (h₂ _).symm)))⟩
  case ht₀₁ =>
    intro c t j hj
    by_contra hne
    exact hj ((F₀.triangleWeight_ι₁ φ R c₀ c t j).trans (if_neg hne))
  case ht₀₂ =>
    intro c t j hj
    by_contra hne
    refine hj ((F₁.triangleWeight_ι₀ φ R (cm c) c₂ (t.push i.isOrdEmbedding) j).trans
      (if_neg ?_))
    rwa [(hcm c).state]
  case ht₀ =>
    intro c t
    rw [hmid', F₀.triangleWeight_ι₁, if_pos rfl, one_mul]
    exact (F₁.triangleWeight_ι₀ φ R (cm c) c₂ (t.push i.isOrdEmbedding) _).trans
      (if_pos ((hcm c).state t).symm)
  case hcol =>
    intro p hp
    obtain ⟨hσ, -, he⟩ := _root_.StateSum.apply_ne_zero_of_positionalTerm (Set.toFinite _) hp
    let ι := OrdEdge.push (F₀.isOrdEmbedding₁.trans h.left)
    have hl : ∀ e, ∃ q : Fin (R.n (m.deg φ e.1.1 e.1.2)),
        (⟨_, q⟩ : R.Label) = p.1 (ι e) := fun e => by
      have hne := he (ι e)
      change F.edgeWeight φ R d₀ d₂ (f₀ (F₀.ι₁ e.1.1)) (f₀ (F₀.ι₁ e.1.2)) _ ≠ 0 at hne
      rw [hmid] at hne
      obtain ⟨hg, -⟩ := ite_ne_right_iff.1 hne
      revert hg
      generalize p.1 (ι e) = j
      obtain ⟨g, q⟩ := j
      rintro rfl
      exact ⟨q, rfl⟩
    choose ℓ hℓ using hl
    have hs : ∀ t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        p.2 (t.push (F₀.isOrdEmbedding₁.trans h.left)) <
          R.rank (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1) (m.label φ R ℓ t.edge2) := by
      intro t
      obtain ⟨σ, hσt⟩ := hpure₀ (t.push F₀.isOrdEmbedding₁)
      have hb := R.lt_rank_of_ne_zero (a := p.1 (σ.push h.left).face3.edge2)
        (b := p.1 (σ.push h.left).face3.edge1) (c := p.1 (σ.push h.left).face3.edge0)
        (d := p.1 (σ.push h.left).face0.edge0) (e := p.1 (σ.push h.left).face0.edge1)
        (f := p.1 (σ.push h.left).face1.edge1) (i₀ := p.2 (σ.push h.left).face0)
        (i₁ := p.2 (σ.push h.left).face1) (i₂ := p.2 (σ.push h.left).face2)
        (i₃ := p.2 (σ.push h.left).face3) (by
          have := hσ (σ.push h.left) fun _ => Set.notMem_empty _
          unfold _root_.StateSum.tetScalar at this
          split_ifs at this
          exacts [Or.inl this, Or.inr this])
      have key : ∀ τ : F₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
          t.push F₀.isOrdEmbedding₁ = τ →
          p.2 (τ.push h.left) < R.rank (p.1 (τ.push h.left).edge0) (p.1 (τ.push h.left).edge1)
            (p.1 (τ.push h.left).edge2) →
          p.2 (t.push (F₀.isOrdEmbedding₁.trans h.left)) <
            R.rank (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1) (m.label φ R ℓ t.edge2) := by
        rintro _ rfl hlt
        have el : ∀ e, m.label φ R ℓ e = p.1 (ι e) := fun e => hℓ e
        rw [el, el, el]
        exact hlt
      rcases hσt with hσt | hσt | hσt | hσt
      exacts [key _ hσt hb.1, key _ hσt hb.2.1, key _ hσt hb.2.2.1, key _ hσt hb.2.2.2]
    exact ⟨⟨ℓ, fun t => ⟨_, hs t⟩⟩, funext hℓ, rfl⟩
  simp only [value, hkey, Finset.mul_sum, hexp, pow_add]
  exact Finset.sum_congr rfl fun c _ => by ring

end Filling

end HQFT.StateSum

end
