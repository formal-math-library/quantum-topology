/-
Changes of bundles over orbifolds in two places.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedChange

/-!
# Changes of bundles in two places

A bundle of quaternion algebras over a four-orbifold is changed in two disjoint open sets.  Then the
two changes may be made one after the other.  If only small holes are changed, then this is so for
each of the two changes.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.exists_isReglued`: the theorem.
-/

open scoped Manifold Quaternion
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {T T' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {A A' : Set M}

/-- Bundles which are the same where two open sets meet. -/
private theorem exists_patched (hA : IsOpen A) (hA' : IsOpen A') (hAA' : A' ∪ A = univ)
    (hT : T'.IsIdentification T (.refl M)) (h : F'.toMetricBundle.IsIdentification F.toMetricBundle
      ((OpenPartialHomeomorph.ofSet A hA).trans (.ofSet A' hA'))) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁), T₁.IsIdentification T (.refl M) ∧
      F'.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet A hA) ∧
      F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet A' hA') := by
  have hT' : T'.IsIdentification T (.ofSet A hA) :=
    (hT.restrOpen hA).of_eqOnSource ⟨(univ_inter A).symm, fun _ _ => rfl⟩
  obtain ⟨_, F₀, -, h1, h2⟩ := F.exists_glued F' hA' (j := .ofSet A hA) hT'.isPositive hAA'
    ⟨h.toIsIdentification.isPositive, h.isCovered⟩
  obtain ⟨T₁, F₁, -, h3, h4⟩ := exists_isIdentification_pair h2.isPositive h2.isCovered
    h1.isPositive h1.isCovered (union_comm _ _ ▸ hAA') h
  refine ⟨T₁, F₁, fun y _ => ?_, h3, h4⟩
  rcases hAA'.ge (mem_univ y) with hy | hy
  · obtain ⟨e, he⟩ := h4.symm.toIsIdentification y hy
    exact ⟨e, he.toIsLift.congr fun z hz => ⟨mem_univ _, rfl⟩, he.mfderiv_frame⟩
  · obtain ⟨e, he⟩ := h3.symm.toIsIdentification.trans hT y ⟨hy, mem_univ _⟩
    exact ⟨e, he.toIsLift.congr fun z hz => ⟨mem_univ _, rfl⟩, he.mfderiv_frame⟩

/-- **Changes in two places** are made one after the other. -/
theorem IsRelative.exists_isReglued {C O O' Q Q' B B' : Set M} (hO : IsOpen O) (hO' : IsOpen O')
    (hOO' : Disjoint O O') (h : F'.IsRelative F (C ∪ (O ∪ O')ᶜ)) (hQ : IsOpen Q) (hQ' : IsOpen Q')
    (hQO : Q ⊆ O) (hQO' : Q' ⊆ O') (hB : B ⊆ Q) (hB' : B' ⊆ Q')
    (hF : F'.IsReglued F (Q ∪ Q') (B ∪ B')) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁), F₁.IsRelative F (C ∪ Oᶜ) ∧
      F'.IsRelative F₁ (C ∪ O'ᶜ) ∧ F₁.IsReglued F Q B ∧ F'.IsReglued F₁ Q' B' := by
  obtain ⟨K, hK, hKc, hKC, e⟩ := h.exists_isIdentification
  obtain ⟨P, w, U, b, b', hP, hw, hg⟩ := hF
  have hKO : K ⊆ O ∪ O' := fun x hx => by_contra fun h => disjoint_left.1 hKC hx (.inr h)
  have h₁ : IsOpen (K \ O')ᶜ := (hK.sdiff hO').isOpen_compl
  have h₂ : IsOpen (K \ O)ᶜ := (hK.sdiff hO).isOpen_compl
  have hcov (x : M) (hx : x ∈ K \ O') : x ∈ (K \ O)ᶜ := fun h => (hKO hx.1).elim h.2 hx.2
  obtain ⟨T₁, F₁, hT₁, e₁, e₂⟩ := exists_patched (F := F) (F' := F') h₂ h₁
    (eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => hcov x (not_not.1 hx))
    h.isIdentification_frame (e.of_eqOnSource ⟨ext fun x => ⟨fun hx hxK => disjoint_left.1 hOO'
      (by_contra fun h => hx.1 ⟨hxK, h⟩) (by_contra fun h => hx.2 ⟨hxK, h⟩), fun hx =>
        ⟨fun h => hx h.1, fun h => hx h.1⟩⟩, fun _ _ => rfl⟩)
  have hT' : T'.IsIdentification T₁ (.refl M) := by
    simpa using h.isIdentification_frame.trans hT₁.symm
  have a := isBundleMap_of_isIdentification e₁.symm
  have a' := isBundleMap_of_isIdentification e₁
  have c := isBundleMap_of_isIdentification e₂.symm
  have c' := isBundleMap_of_isIdentification e₂
  have hPQ {x : M} (hx : x ∈ P ∪ O') (hxQ : x ∈ Q) : x ∈ P :=
    hx.resolve_right fun h => disjoint_left.1 hOO' (hQO hxQ) h
  have hPQ' {x : M} (hx : x ∈ P ∪ O) (hxQ : x ∈ Q') : x ∈ P :=
    hx.resolve_right fun h => disjoint_left.1 hOO' h (hQO' hxQ)
  have hPO := hg.isOpen.union hO'
  have hPO' := hg.isOpen.union hO
  obtain ⟨b₁, hb₁⟩ := exists_isBundleMap_of_forall (F := F₁) (G := F) (j := .ofSet _ hPO)
    (U := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) fun y hy => by
      by_cases hyK : y ∈ K \ O'
      · exact ⟨_, _, _, _, a.trans hg.isBundleMap, ⟨hcov y hyK, hy.resolve_right hyK.2⟩, by simp,
          fun z hz => ⟨.inl hz.2, rfl, rfl⟩⟩
      · exact ⟨_, _, _, _, c.restrOpen hPO, ⟨hyK, hy⟩, rfl, fun z hz => ⟨hz.2, rfl, rfl⟩⟩
  obtain ⟨b₂, hb₂⟩ := exists_isBundleMap_of_forall (F := F₁) (G := F) (j := .ofSet _ hQ)
    hg.isBundleMap'.map_mul fun y hy => ⟨_, _, _, _, (a.trans hg.isBundleMap').restrOpen hQ,
      ⟨⟨fun h => h.2 (hQO hy), .inl hy⟩, hy⟩, by simp, fun z hz => ⟨hz.2, rfl, rfl⟩⟩
  obtain ⟨b₃, hb₃⟩ := exists_isBundleMap_of_forall (F := F') (G := F₁) (j := .ofSet _ hPO')
    (U := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) fun y hy => by
      by_cases hyK : y ∈ K \ O
      · exact ⟨_, _, _, _, hg.isBundleMap.trans c', ⟨hy.resolve_right hyK.2,
          fun h => hcov y h hyK⟩, by simp, fun z hz => ⟨.inl hz.1, rfl, rfl⟩⟩
      · exact ⟨_, _, _, _, a'.restrOpen hPO', ⟨hyK, hy⟩, rfl, fun z hz => ⟨hz.2, rfl, rfl⟩⟩
  obtain ⟨b₄, hb₄⟩ := exists_isBundleMap_of_forall (F := F') (G := F₁) (j := .ofSet _ hQ')
    hg.isBundleMap'.map_mul fun y hy => ⟨_, _, _, _, (hg.isBundleMap'.trans c').restrOpen hQ',
      ⟨⟨.inr hy, fun h => h.2 (hQO' hy)⟩, hy⟩, by simp, fun z hz => ⟨hz.2, rfl, rfl⟩⟩
  refine ⟨T₁, F₁, ⟨hT₁, ⟨K \ O', hK.sdiff hO', hKc.diff hO', ?_, e₂.symm⟩, fun x => ?_⟩,
    ⟨hT', ⟨K \ O, hK.sdiff hO, hKc.diff hO, ?_, e₁⟩, fun x => ?_⟩,
    ⟨P ∪ O', w, U, b₁, b₂, ?_, ?_, hPO, hQ, ?_, hb₁, hb₂, ?_⟩,
    ⟨P ∪ O, w, U, b₃, b₄, ?_, ?_, hPO', hQ', ?_, hb₃, hb₄, ?_⟩⟩
  · exact disjoint_left.2 fun x hx h => h.elim (fun hC => disjoint_left.1 hKC hx.1 (.inl hC))
      fun hO => (hKO hx.1).elim hO hx.2
  · by_cases hx : x ∈ K \ O'
    · obtain ⟨P', hP', V, b₀, hxP, hV⟩ := h.exists_isBundleMap x
      exact ⟨_, h₂.inter hP', V, _, ⟨hcov x hx, hxP⟩, by
        simpa [OpenPartialHomeomorph.ofSet_trans_ofSet] using a.trans hV⟩
    · exact ⟨_, h₁, _, _, hx, c⟩
  · exact disjoint_left.2 fun x hx h => h.elim (fun hC => disjoint_left.1 hKC hx.1 (.inl hC))
      fun hO' => (hKO hx.1).elim hx.2 hO'
  · by_cases hx : x ∈ K \ O
    · obtain ⟨P', hP', V, b₀, hxP, hV⟩ := h.exists_isBundleMap x
      exact ⟨_, hP'.inter h₁, V, _, ⟨hxP, fun h => hcov x h hx⟩, by
        simpa [OpenPartialHomeomorph.ofSet_trans_ofSet] using hV.trans c'⟩
    · exact ⟨_, h₂, _, _, hx, a'⟩
  · exact fun x hx => (hP fun h => hx (.inl h)).resolve_right fun h => hx (.inr (hQO' (hB' h)))
  · exact fun x hx => hw x ⟨hPQ hx.1 hx.2, .inl hx.2⟩
  · exact eq_univ_of_forall fun x => (hg.union_eq.ge (mem_univ x)).elim (fun h => .inl (.inl h))
      fun h => h.elim .inr fun h => .inl (.inr (hQO' h))
  · exact fun q hx hx' => hg.apply_eq q (hPQ hx hx') (.inl hx')
  · exact fun x hx => (hP fun h => hx (.inl h)).resolve_left fun h => hx (.inr (hQO (hB h)))
  · intro x hx
    obtain ⟨h3, h4⟩ := hw x ⟨hPQ' hx.1 hx.2, .inr hx.2⟩
    exact ⟨(e₂.isSmoothAt_comp_iff (fun h => h.2 (hQO' hx.2))).1 h3, h4⟩
  · exact eq_univ_of_forall fun x => (hg.union_eq.ge (mem_univ x)).elim (fun h => .inl (.inl h))
      fun h => h.elim (fun h => .inl (.inr (hQO h))) .inr
  · exact fun q hx hx' => hg.apply_eq q (hPQ' hx hx') (.inr hx')

end FurtherProofs.Orbifold.QuaternionBundle
