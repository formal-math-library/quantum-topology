/-
The state sum of a cylinder for graded lines has the gauge classes of flat colourings as its rank.
-/
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FurtherTheory.TuraevViro.FlatColourings

/-!
# The rank of a cylinder for graded lines

For the vector spaces graded by a finite group a colouring of a triangulated space consists of the
transports of a flat bundle along the edges.  So the colourings of a triangulated cylinder extend
every colouring of one end, and the colourings of the two ends are then gauge equivalent.  Hence
the rank of its state sum is the number of gauge classes of colourings of an end.

## Main results

* `FurtherNotions.TuraevViro.rank_eq_card_quotient`: the rank of a matrix supported on classes.
* `FurtherNotions.TuraevViro.exists_restricts`, `FurtherNotions.TuraevViro.exists_gauge_eq`: extensions.
* `FurtherNotions.TuraevViro.rank_relativeStateSum_cylinder`: the rank.
-/

open PreAbstractSimplicialComplex AlgebraicTopology FurtherTheory SingularSimplex
open FurtherTheory.GradedLines (flatColouringEquiv)
open DefectTQFT (Colouring Restricts relativeStateSum colourDim)
open DefectTQFT.Lines (family deg deg_gauge restricts_iff restricts_gauge_iff extensions)

universe w

noncomputable section

namespace FurtherNotions.TuraevViro

/-- A matrix that is supported on the pairs of equivalent indices, and there a product of factors
that are not zero, has the number of classes as its rank. -/
theorem rank_eq_card_quotient {k α : Type*} [Field k] [Fintype α] (s : Setoid α) (u w : α → k)
    (hu : ∀ a, u a ≠ 0) (hw : ∀ a, w a ≠ 0) (M : Matrix α α k)
    (hM : ∀ a b, s a b → M a b = u a * w b) (hM' : ∀ a b, ¬ s a b → M a b = 0) :
    M.rank = Nat.card (Quotient s) := by
  classical
  let _ : Fintype (Quotient s) := Fintype.ofFinite _
  let U : Matrix α (Quotient s) k := fun a q => if Quotient.mk s a = q then u a else 0
  let V : Matrix (Quotient s) α k := fun q b => if Quotient.mk s b = q then w b else 0
  let U' : Matrix (Quotient s) α k := fun q a => if a = q.out then (u a)⁻¹ else 0
  let V' : Matrix α (Quotient s) k := fun b q => if b = q.out then (w b)⁻¹ else 0
  have hUV : M = U * V := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (Quotient.mk s a) (fun q _ hq => by
      simp only [U, if_neg hq.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : s a b
    · simp only [U, V, if_true, if_pos (Quotient.sound (s.symm h)), hM a b h]
    · simp only [V, if_neg fun e => h (s.symm (Quotient.exact e)), mul_zero, hM' a b h]
  have hU : U' * U = 1 := by
    ext q q'
    rw [Matrix.mul_apply, Finset.sum_eq_single q.out (fun a _ ha => by
      simp only [U', if_neg ha, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : q = q'
    · subst h
      simp [U', U, hu]
    · simp [U', U, h]
  have hV : V * V' = 1 := by
    ext q q'
    rw [Matrix.mul_apply, Finset.sum_eq_single q'.out (fun a _ ha => by
      simp only [V', if_neg ha, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases h : q' = q
    · subst h
      simp [V', V, hw]
    · simp [V', V, h, Ne.symm h]
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · rw [hUV]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · have h1 : U' * M * V' = 1 := by
      rw [hUV, ← Matrix.mul_assoc, hU, Matrix.one_mul, hV]
    calc Fintype.card (Quotient s) = (1 : Matrix (Quotient s) (Quotient s) k).rank :=
          Matrix.rank_one.symm
      _ = (U' * M * V').rank := by rw [h1]
      _ ≤ (U' * M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_mul_le_right _ _

variable {G : Type} [Group G] {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
  {T : TriangulationB Z} {T₀ : TriangulationB Y} {j : C(Y, Z)}
  {ι : Fin T₀.numVertices → Fin T.numVertices}

/-- The vertices of the simplex of an ordered edge. -/
theorem vertex_ordEdgeEquiv (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    (T.ordEdgeEquiv e).vertex 0 = e.1.1 ∧ (T.ordEdgeEquiv e).vertex 1 = e.1.2 :=
  (T.ordEdgeEquiv e).vertex_eq_of_eq_pair e.2.1 rfl

/-- The transport along an edge of a triangulated subspace. -/
theorem edgeValue_ordEdgeEquiv (h : DefectTQFT.IsSubtriangulation j T₀ T ι)
    (ρ : PathTransport Z G) (e : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (d : T.complex.toPreAbstractSimplicialComplex.OrdEdge) (hd : d.1 = (ι e.1.1, ι e.1.2)) :
    ρ.edgeValue (T.ordEdgeEquiv d).toSSet 0 1 =
      (ρ.comap j).edgeValue (T₀.ordEdgeEquiv e).toSSet 0 1 := by
  classical
  have hv : ∀ i, (T.ordEdgeEquiv d).vertex i = ι ((T₀.ordEdgeEquiv e).vertex i) := fun i => by
    obtain ⟨h0, h1⟩ := vertex_ordEdgeEquiv d
    obtain ⟨e0, e1⟩ := vertex_ordEdgeEquiv e
    fin_cases i
    · exact h0.trans ((congrArg Prod.fst hd).trans (congrArg ι e0.symm))
    · exact h1.trans ((congrArg Prod.snd hd).trans (congrArg ι e1.symm))
  have hs : (T.ordEdgeEquiv d).toSSet = singularSimplexMap 1 j (T₀.ordEdgeEquiv e).toSSet := by
    refine SingularSimplex.ext_toMap fun q => ?_
    rw [toMap_singularSimplexMap, TriangulationB.Simplex.toMap_toSSet,
      TriangulationB.Simplex.toMap_toSSet]
    refine h.apply _ _ fun v => ?_
    show (stdSimplex.map (T.ordEdgeEquiv d).vertex q : Fin T.numVertices → ℝ) (ι v) =
      (stdSimplex.map (T₀.ordEdgeEquiv e).vertex q : Fin T₀.numVertices → ℝ) v
    rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_congr (Finset.filter_congr fun i _ => by
      rw [hv, h.injective.eq_iff]) fun _ _ => rfl
  rw [hs]
  rfl

section Colourings

variable {k : Type w} [Field k] [Finite G] {n : ℕ} (f : Fin n ≃ G)

variable (k T) in
/-- The colouring of a triangulated space by the transports of a flat bundle along the edges. -/
def transportColouring (ρ : PathTransport Z G) :
    Colouring k (family k f) T.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ :=
  (flatColouringEquiv 1 f T).symm (edgeColouring T ρ)

/-- The degree of the colour of an edge is the inverse of the transport along it. -/
theorem deg_transportColouring (ρ : PathTransport Z G)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    deg f (transportColouring T k f ρ) e = (ρ.edgeValue (T.ordEdgeEquiv e).toSSet 0 1)⁻¹ :=
  f.apply_symm_apply _

/-- Every colouring is that of a flat bundle. -/
theorem exists_transportColouring_eq
    (c : Colouring k (family k f) T.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ) :
    ∃ ρ, transportColouring T k f ρ = c := by
  obtain ⟨ρ, hρ⟩ := edgeColouring_surjective T (flatColouringEquiv 1 f T c)
  exact ⟨ρ, by rw [transportColouring, hρ, Equiv.symm_apply_apply]⟩

/-- The colouring of a gauge transform is a gauge transform of the colouring. -/
theorem transportColouring_gauge (ρ : PathTransport Z G) (g : Z → G) :
    transportColouring T k f (ρ.gauge g) =
      DefectTQFT.Lines.gauge f (fun v => (g (T.toHomeomorph (T.complex.vertex v)))⁻¹)
        (transportColouring T k f ρ) :=
  DefectTQFT.Lines.colouring_ext f fun e => by
    obtain ⟨h0, h1⟩ := vertex_ordEdgeEquiv e
    rw [deg_gauge, deg_transportColouring, deg_transportColouring, PathTransport.edgeValue_gauge,
      FiniteGauge.PrincipalBundleB.toMap_toSSet_vertex,
      FiniteGauge.PrincipalBundleB.toMap_toSSet_vertex, h0, h1]
    group

/-- The colouring of a subspace by the restriction of a flat bundle. -/
theorem restricts_transportColouring (h : DefectTQFT.IsSubtriangulation j T₀ T ι)
    (ρ : PathTransport Z G) :
    Restricts ι (transportColouring T k f ρ) (transportColouring T₀ k f (ρ.comap j)) :=
  (restricts_iff f ι _ _).2 fun e d hd => by
    rw [deg_transportColouring, deg_transportColouring, edgeValue_ordEdgeEquiv h ρ e d hd]

/-- A colouring has one restriction to a subspace. -/
theorem eq_of_restricts (h : DefectTQFT.IsSubtriangulation j T₀ T ι)
    {c : Colouring k (family k f) T.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ}
    {a b : Colouring k (family k f) T₀.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ}
    (ha : Restricts ι c a) (hb : Restricts ι c b) : a = b :=
  DefectTQFT.Lines.colouring_ext f fun e => by
    let d : T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
      ⟨(ι e.1.1, ι e.1.2), h.lt _ _ e.2.1 e.2.2, by
        simpa [Finset.image_insert, Finset.image_singleton] using h.mem _ e.2.2⟩
    exact ((restricts_iff f ι _ _).1 ha e d rfl).symm.trans ((restricts_iff f ι _ _).1 hb e d rfl)

variable (k) in
/-- Colourings are equivalent if a gauge transformation takes one to the other. -/
def gaugeClasses {V : Type} [LinearOrder V] (K : PreAbstractSimplicialComplex V) :
    Setoid (Colouring k (family k f) K fun _ => Finset.univ) where
  r c c' := ∃ g : V → G, DefectTQFT.Lines.gauge f g c = c'
  iseqv :=
    { refl := fun c => ⟨fun _ => 1, DefectTQFT.Lines.colouring_ext f fun e => by simp⟩
      symm := fun {c c'} ⟨g, h⟩ => ⟨fun v => (g v)⁻¹, by
        rw [← h]
        exact DefectTQFT.Lines.colouring_ext f fun e => by simp [mul_assoc]⟩
      trans := fun {a b c} ⟨g, h⟩ ⟨g', h'⟩ => ⟨fun v => g' v * g v, by
        rw [← h', ← h]
        exact DefectTQFT.Lines.colouring_ext f fun e => by simp [mul_assoc]⟩ }

variable {j₀ j₁ : C(Y, Z)} {ι₀ ι₁ : Fin T₀.numVertices → Fin T.numVertices}

/-- The colourings of one end of a cylinder extend to the cylinder. -/
theorem exists_restricts (h₀ : DefectTQFT.IsSubtriangulation j₀ T₀ T ι₀) {r : C(Z, Y)}
    (hr : r.comp j₀ = ContinuousMap.id Y)
    (c₀ : Colouring k (family k f) T₀.complex.toPreAbstractSimplicialComplex
      fun _ => Finset.univ) :
    ∃ c : Colouring k (family k f) T.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ,
      Restricts ι₀ c c₀ := by
  obtain ⟨ρ, rfl⟩ := exists_transportColouring_eq f c₀
  refine ⟨transportColouring T k f (ρ.comap r), ?_⟩
  have h := restricts_transportColouring (k := k) f h₀ (ρ.comap r)
  rwa [← PathTransport.comap_comp, hr] at h

/-- The restrictions of a colouring of a cylinder to the two ends are gauge equivalent. -/
theorem exists_gauge_eq (h₀ : DefectTQFT.IsSubtriangulation j₀ T₀ T ι₀)
    (h₁ : DefectTQFT.IsSubtriangulation j₁ T₀ T ι₁) (F : j₀.Homotopy j₁)
    {c : Colouring k (family k f) T.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ}
    {c₀ c₁ : Colouring k (family k f) T₀.complex.toPreAbstractSimplicialComplex
      fun _ => Finset.univ}
    (hc₀ : Restricts ι₀ c c₀) (hc₁ : Restricts ι₁ c c₁) :
    gaugeClasses k f T₀.complex.toPreAbstractSimplicialComplex c₀ c₁ := by
  obtain ⟨ρ, rfl⟩ := exists_transportColouring_eq f c
  obtain rfl := eq_of_restricts f h₀ hc₀ (restricts_transportColouring f h₀ ρ)
  obtain rfl := eq_of_restricts f h₁ hc₁ (restricts_transportColouring f h₁ ρ)
  rw [ρ.comap_eq_gauge_of_homotopy F, transportColouring_gauge]
  exact ⟨_, rfl⟩

/-- The numbers of extensions of equivalent colourings of one end are equal. -/
theorem extensions_eq_of_gauge {V U : Type} [LinearOrder V] [Fintype V] [LinearOrder U]
    {K : PreAbstractSimplicialComplex V} {K₀ : PreAbstractSimplicialComplex U} {ι₀ ι₁ : U → V}
    (h₁ : Function.Injective ι₁) (hι : ∀ a b, ι₀ a ≠ ι₁ b)
    {a b c : Colouring k (family k f) K₀ fun _ => Finset.univ} (hab : gaugeClasses k f K₀ a b) :
    extensions (K := K) f ι₀ ι₁ a c = extensions (K := K) f ι₀ ι₁ b c := by
  classical
  obtain ⟨g₁, rfl⟩ := hab
  let g : V → G := Function.extend ι₁ g₁ fun _ => 1
  have hg₁ : g ∘ ι₁ = g₁ := Function.extend_comp h₁ g₁ _
  have hg₀ : g ∘ ι₀ = fun _ => 1 := funext fun u =>
    Function.extend_apply' g₁ (fun _ => 1) (ι₀ u) fun ⟨v, hv⟩ => hι u v hv.symm
  have hc : DefectTQFT.Lines.gauge f (g ∘ ι₀) c = c := by
    rw [hg₀]
    exact DefectTQFT.Lines.colouring_ext f fun e => by simp
  rw [extensions, extensions, ← hg₁]
  refine Finset.card_equiv (DefectTQFT.Lines.gaugeEquiv f g) fun d => ?_
  have h0 := restricts_gauge_iff (k := k) f ι₀ g d c
  rw [hc] at h0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr h0.symm (restricts_gauge_iff f ι₁ g d a).symm

end Colourings

section Rank

variable {k : Type w} [Field k] [CharZero k] [Finite G] {n : ℕ} (f : Fin n ≃ G)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H Z] [IsManifold I 1 Z]
  {o : Manifold.Orientation I Z} {ε : T.Simplex 3 → ℤˣ}

/-- A triangle with barycentre in a triangulated subspace is a triangle of the subspace. -/
theorem exists_triangle_eq (h : DefectTQFT.IsSubtriangulation j T₀ T ι)
    (h' : DefectTQFT.Lines.IsEnd ι T.complex.toPreAbstractSimplicialComplex
      T₀.complex.toPreAbstractSimplicialComplex)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    (ht : T.barycentre t.verts t.verts_mem ∈ Set.range j) : ∃ t', t = h'.triangle t' := by
  classical
  obtain ⟨y, hy⟩ := ht
  obtain ⟨s, hs, hst⟩ :=
    DefectTQFT.exists_face_of_barycentre_eq h.injective h.mem h.apply t.verts_mem hy
  have hs3 : s.card = 3 := by
    rw [← Finset.card_image_of_injective s h.injective, hst, t.card_verts]
  obtain ⟨t', ht'⟩ := triangleSimplex_surjective (T := T₀) ⟨s, hs, hs3⟩
  refine ⟨t', OrdTriangle.verts_injective ?_⟩
  rw [← hst, ← show t'.verts = s from congrArg Subtype.val ht']
  simp [OrdTriangle.verts, DefectTQFT.Lines.IsEnd.triangle, Finset.image_insert,
    Finset.image_singleton]

/-- **The rank of a cylinder.**  For graded lines the state sum of a triangulated cylinder has the
number of gauge classes of colourings of an end as its rank. -/
theorem rank_relativeStateSum_cylinder {J₁ : Finset (Fin n)}
    (hD : colourDim k (family k f) J₁ ≠ 0)
    (hc : Manifold.IsFundamentalCycle o (T.signedChain ε)) {j₀ j₁ : C(Y, Z)}
    {ι₀ ι₁ : Fin T₀.numVertices → Fin T.numVertices}
    (hbd : I.boundary Z ⊆ Set.range j₀ ∪ Set.range j₁)
    (hdisj : Disjoint (Set.range j₀) (Set.range j₁))
    (h₀ : DefectTQFT.IsSubtriangulation j₀ T₀ T ι₀)
    (h₁ : DefectTQFT.IsSubtriangulation j₁ T₀ T ι₁) {r : C(Z, Y)}
    (hr : r.comp j₀ = ContinuousMap.id Y) (F : j₀.Homotopy j₁) :
    (relativeStateSum k (family k f) J₁ T.complex.toPreAbstractSimplicialComplex
      (fun _ => Finset.univ) (T.signedOrderings fun s => -ε s)
      T₀.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) ι₀
      T₀.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) ι₁).rank =
      Nat.card (Quotient (gaugeClasses k f T₀.complex.toPreAbstractSimplicialComplex)) := by
  classical
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite T₀.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  let := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  let := Fintype.ofFinite T₀.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have e₀ : DefectTQFT.Lines.IsEnd ι₀ T.complex.toPreAbstractSimplicialComplex
    T₀.complex.toPreAbstractSimplicialComplex := ⟨h₀.injective, h₀.lt, h₀.mem⟩
  have e₁ : DefectTQFT.Lines.IsEnd ι₁ T.complex.toPreAbstractSimplicialComplex
    T₀.complex.toPreAbstractSimplicialComplex := ⟨h₁.injective, h₁.lt, h₁.mem⟩
  have hvert : ∀ {j : C(Y, Z)} {ι : Fin T₀.numVertices → Fin T.numVertices},
      DefectTQFT.IsSubtriangulation j T₀ T ι → ∀ a, T.vertex (ι a) ∈ Set.range j := by
    intro j ι h a
    exact ⟨_, (h.apply (T₀.complex.vertex a) (T.complex.vertex (ι a)) fun c => by
      simp [AbstractSimplicialComplex.coe_vertex, Pi.single_apply, h.injective.eq_iff]).symm⟩
  have hι : ∀ a b, ι₀ a ≠ ι₁ b := fun a b hab =>
    Set.disjoint_left.1 hdisj (hvert h₀ a) (hab ▸ hvert h₁ b)
  have hbal : ∀ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      (∀ t₀, t ≠ e₀.triangle t₀) → (∀ t₁, t ≠ e₁.triangle t₁) →
        DefectTQFT.Lines.coefficient (T.signedOrderings fun s => -ε s) t = 0 := by
    intro t ht₀ ht₁
    refine DefectTQFT.Lines.coefficient_eq_zero hc t fun hb => ?_
    rcases hbd hb with hb | hb
    · obtain ⟨t', ht'⟩ := exists_triangle_eq h₀ e₀ t hb
      exact ht₀ t' ht'
    · obtain ⟨t', ht'⟩ := exists_triangle_eq h₁ e₁ t hb
      exact ht₁ t' ht'
  have hpos : ∀ c : Colouring k (family k f) T₀.complex.toPreAbstractSimplicialComplex
      fun _ => Finset.univ,
      extensions (K := T.complex.toPreAbstractSimplicialComplex) f ι₀ ι₁ c c ≠ 0 := by
    intro c
    obtain ⟨d, hd⟩ := exists_restricts f h₀ hr c
    obtain ⟨ρ, rfl⟩ := exists_transportColouring_eq f d
    have hd₁ := restricts_transportColouring (k := k) f h₁ ρ
    rw [extensions_eq_of_gauge f h₁.injective hι (exists_gauge_eq f h₀ h₁ F hd hd₁)]
    exact Finset.card_ne_zero.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, hd₁⟩⟩
  refine rank_eq_card_quotient _
    (fun c => (colourDim k (family k f) J₁)⁻¹ ^
      (Fintype.card (Fin T.numVertices) - Fintype.card (Fin T₀.numVertices)) *
        (DefectTQFT.Lines.endWeight f e₁ (T.signedOrderings fun s => -ε s) c : k))
    (fun c => (extensions (K := T.complex.toPreAbstractSimplicialComplex) f ι₀ ι₁ c c : k) *
      (DefectTQFT.Lines.endWeight f e₀ (T.signedOrderings fun s => -ε s) c : k))
    (fun c => mul_ne_zero (pow_ne_zero _ (inv_ne_zero hD)) (Units.ne_zero _))
    (fun c => mul_ne_zero (Nat.cast_ne_zero.2 (hpos c)) (Units.ne_zero _)) _
    (fun a b hab => ?_) fun a b hab => ?_
  · rw [DefectTQFT.Lines.relativeStateSum_apply f J₁ _ e₀ e₁ hι hbal,
      extensions_eq_of_gauge f h₁.injective hι hab]
    ring
  · have h0 : extensions (K := T.complex.toPreAbstractSimplicialComplex) f ι₀ ι₁ a b = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ hc' => hab ?_)
      exact (gaugeClasses k f _).symm (exists_gauge_eq f h₀ h₁ F hc'.1 hc'.2)
    rw [DefectTQFT.Lines.relativeStateSum_apply f J₁ _ e₀ e₁ hι hbal, h0, Nat.cast_zero, mul_zero,
      zero_mul, zero_mul]

end Rank

end FurtherNotions.TuraevViro

end
