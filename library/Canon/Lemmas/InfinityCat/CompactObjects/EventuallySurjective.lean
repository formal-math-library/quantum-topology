import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices

/-!
# Descent along eventually surjective left fibrations

A left fibration is eventually surjective on vertices when it is eventually trivial in dimension
`0`.  Simplices then lift after transport, as the vertex `0` of a simplex is left anodyne, so
triviality in a given dimension descends along such maps.  A map that is eventually surjective
and eventually trivial in dimension `n`, with source trivial over the base in dimension `n + 1`,
has target trivial over the base in dimension `n + 1`: a sphere in the target lifts after
transport, face by face from a horn.

## Main results

* `SSet.EventuallyTrivialAt.of_isPullback`: descent along an eventually surjective map.
* `SSet.EventuallyTrivialAt.succ_of_source`: the step from dimension `n` to `n + 1`.
* `SSet.EventuallyTrivialAt.of_comp_left`: images of solutions.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {A A' B P K X : SSet.{u}} {n : ℕ}

/-- The vertex `0` of the horn `Λ[n + 1, 0]`. -/
def hornVertex (n : ℕ) : (Λ[n + 1, 0] : SSet.{u}) _⦋0⦌ :=
  ⟨(InfinityCat.boundaryVertex n 0).1, (mem_horn_iff _ _).2 fun h => by
    obtain ⟨i, hi⟩ | h' := (Set.eq_univ_iff_forall.1 h) (Fin.last (n + 1))
    · exact Fin.ne_of_gt (Fin.last_pos) hi.symm
    · exact Fin.ne_of_gt (Fin.last_pos) h'⟩

/-- The horn at the first vertex is left anodyne over that vertex. -/
theorem leftAnodyne_hornVertex (n : ℕ) :
    leftAnodyne (const (hornVertex n) : (Δ[0] : SSet.{u}) ⟶ (Λ[n + 1, 0] : SSet.{u})) := by
  have := stdSimplex.isTerminalObj₀.mono_from (const (hornVertex.{u} n))
  let HL : (Λ[n + 1, 0] : SSet.{u}) ⊗ Δ[1] ⟶ (Λ[n + 1, 0] : SSet.{u}) :=
    Subcomplex.lift ((Λ[n + 1, 0]).ι ▷ Δ[1] ≫ InfinityCat.contractToZero (n + 1)) (by
      rintro d _ ⟨⟨⟨y, hy⟩, t⟩, rfl⟩
      rw [mem_horn_iff] at hy ⊢
      refine fun h => hy (Set.eq_univ_iff_forall.2 fun i => ?_)
      obtain ⟨l, hl⟩ | h0 := (Set.eq_univ_iff_forall.1 h) i
      · change ite _ _ _ = _ at hl
        split_ifs at hl with ht
        · exact Or.inr hl.symm
        · exact Or.inl ⟨l, hl⟩
      · exact Or.inr h0)
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _) HL (fst _ _) ?_ ?_ ?_
  · rw [← cancel_mono (Λ[n + 1, 0]).ι]
    ext d y
    exact InfinityCat.contractToZero_app_zero (n + 1) d y.1
  · rw [← cancel_mono (Λ[n + 1, 0]).ι]
    ext d y
    exact InfinityCat.contractToZero_app_one (n + 1) d y.1
  · rw [← cancel_mono (Λ[n + 1, 0]).ι]
    ext d ⟨p, s⟩
    exact (InfinityCat.contractToZero_app_bot (n + 1) d _ (fun _ => rfl) s).symm

/-- The boundary of the face `0` in the horn at the vertex `0`. -/
def boundaryToHorn (n : ℕ) : (∂Δ[n] : SSet.{u}) ⟶ (Λ[n + 1, 0] : SSet.{u}) :=
  Subcomplex.lift (∂Δ[n].ι ≫ stdSimplex.δ 0) (by
    rintro m _ ⟨⟨s, hs⟩, rfl⟩
    rw [mem_horn_iff]
    obtain ⟨a, ha⟩ := not_forall.1 hs
    intro h
    obtain ⟨i, hi⟩ | h' := (Set.eq_univ_iff_forall.1 h) ((0 : Fin (n + 2)).succAbove a)
    · exact ha ⟨i, Fin.succAbove_right_injective (p := (0 : Fin (n + 2))) hi⟩
    · exact Fin.succAbove_ne 0 a h')

/-- The inclusion of the horn at the vertex `0` in the boundary. -/
def hornToBoundary (n : ℕ) : (Λ[n + 1, 0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  Subcomplex.homOfLE fun _ _ hx hs => hx (by rw [Set.range_eq_univ.2 hs]; simp)

@[reassoc]
theorem boundaryToHorn_hornToBoundary (n : ℕ) :
    boundaryToHorn.{u} n ≫ hornToBoundary n = ∂Δ[n].ι ≫ boundary.ι 0 :=
  rfl

/-- A horn at the vertex `0` and the remaining face with the same boundary give a boundary. -/
theorem exists_glue_horn_face (g : (Λ[n + 1, 0] : SSet.{u}) ⟶ X) (f : Δ[n] ⟶ X)
    (h : ∂Δ[n].ι ≫ f = boundaryToHorn n ≫ g) :
    ∃ s : (∂Δ[n + 1] : SSet.{u}) ⟶ X, hornToBoundary n ≫ s = g ∧ boundary.ι 0 ≫ s = f := by
  classical
  let σ : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n] := stdSimplex.σ 0
  have hδ : ∀ (m : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom x i ≠ 0) → (stdSimplex.δ 0).app m (σ.app m x) = x := fun m x hx =>
    stdSimplex.ext _ _ fun i => Fin.succAbove_predAbove (p := 0) (hx i)
  have hne : ∀ (m : SimplexCategoryᵒᵖ) (x : (∂Δ[n + 1] : SSet.{u}).obj m),
      x.1 ∉ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m →
        ∀ i, stdSimplex.asOrderHom x.1 i ≠ 0 := by
    rintro m ⟨x, hx⟩ hxΛ i hi
    rw [mem_horn_iff, not_not] at hxΛ
    refine hx fun j => ?_
    obtain hj | rfl := (Set.eq_univ_iff_forall.1 hxΛ) j
    · exact hj
    · exact ⟨i, hi⟩
  refine ⟨{ app := fun m => ↾fun x =>
              if hx : x.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m
              then g.app m ⟨x.1, hx⟩ else f.app m (σ.app m x.1)
            naturality := fun m m' φ => ?_ }, ?_, ?_⟩
  · ext x
    change dite ((Δ[n + 1] : SSet.{u}).map φ x.1 ∈ _) _ _ = X.map φ (dite (x.1 ∈ _) _ _)
    by_cases hx : x.1 ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m
    · refine ((dif_pos ((Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).map φ hx)).trans
        (NatTrans.naturality_apply g φ (⟨x.1, hx⟩ : (Λ[n + 1, 0] : SSet.{u}).obj m))).trans ?_
      rw [dif_pos hx]
    · rw [dif_neg hx]
      refine Eq.trans ?_ (NatTrans.naturality_apply f φ (σ.app m x.1))
      by_cases hx' : (Δ[n + 1] : SSet.{u}).map φ x.1 ∈
          (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m'
      · have h0 : ∀ i, stdSimplex.asOrderHom ((Δ[n + 1] : SSet.{u}).map φ x.1) i ≠ 0 :=
          fun i => hne m x hx _
        have hmem : (Δ[n] : SSet.{u}).map φ (σ.app m x.1) ∈
            (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m' := by
          intro hs
          refine ((mem_horn_iff _ _).1 hx') (Set.eq_univ_iff_forall.2 fun j => ?_)
          obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ j
          · exact Or.inr rfl
          · obtain ⟨i, hi⟩ := hs b
            refine Or.inl ⟨i, ?_⟩
            have := congrArg (fun q => stdSimplex.asOrderHom q i) (hδ m' _ h0)
            exact this.symm.trans ((congrArg (Fin.succAbove 0) hi).trans (Fin.succAbove_zero_apply _))
        refine (dif_pos hx').trans ?_
        refine Eq.trans ?_ (congrArg (fun q : (∂Δ[n] : SSet.{u}) ⟶ X => q.app m' ⟨_, hmem⟩) h).symm
        exact congrArg (g.app m') (Subtype.ext (hδ m' _ h0).symm)
      · exact (dif_neg hx').trans rfl
  · ext m x
    exact dif_pos x.2
  · ext m y
    change dite ((stdSimplex.δ 0).app m y ∈ _) _ _ = _
    have hσy : σ.app m ((stdSimplex.δ 0).app m y) = y :=
      stdSimplex.ext _ _ fun i => Fin.predAbove_succAbove (0 : Fin (n + 1)) _
    by_cases hy : (stdSimplex.δ 0).app m y ∈ (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m
    · refine (dif_pos hy).trans ?_
      have hmem : y ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m := fun hs =>
        (mem_horn_iff _ _).1 hy (Set.eq_univ_iff_forall.2 fun j => by
          obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ j
          · exact Or.inr rfl
          · obtain ⟨i, hi⟩ := hs b
            exact Or.inl ⟨i, (congrArg (Fin.succAbove 0) hi).trans (Fin.succAbove_zero_apply _)⟩)
      exact (congrArg (fun q : (∂Δ[n] : SSet.{u}) ⟶ X => q.app m ⟨y, hmem⟩) h).symm
    · exact (dif_neg hy).trans (congrArg (f.app m) hσy)

namespace EventuallyTrivialAt

/-- Two maps out of the empty boundary times any simplicial set are equal. -/
theorem boundary_zero_tensor_hom_ext (f g : (∂Δ[0] : SSet.{u}) ⊗ B ⟶ X) : f = g := by
  ext d ⟨⟨x, hx⟩, _⟩
  simp at hx

/-- An eventual lift of a vertex of a family, after transport of the whole family. -/
theorem exists_vertex_lift {q : A' ⟶ B} {π : B ⟶ K} (hq : leftFibrations q)
    (hπ : leftFibrations π) (hq₀ : EventuallyTrivialAt q π 0) {k : K _⦋0⦌} (v : X ⟶ B)
    (hv : v ≫ π = const k) (x : Δ[0] ⟶ X) :
    ∃ (k' : K _⦋0⦌) (e : Edge k k') (H : X ⊗ Δ[1] ⟶ B) (a : Δ[0] ⟶ A'),
      H ≫ π = snd _ _ ≫ e.toMap ∧ ι₀ ≫ H = v ∧ a ≫ q = x ≫ ι₁ ≫ H := by
  obtain ⟨a₀⟩ : Nonempty ((∂Δ[0] : SSet.{u}) ⟶ A') := ⟨{
    app := fun d => ↾fun y => absurd y.2 (by simp)
    naturality := fun d d' φ => by ext ⟨y, hy⟩; simp at hy }⟩
  obtain ⟨k', e, H₀, U, hH₀, hH₀v, hU, hU₀, hs⟩ :=
    hq₀ k a₀ (x ≫ v) boundary.hom_ext₀ (by rw [Category.assoc, hv, comp_const])
  obtain ⟨H, hH, hHv⟩ := hπ.exists_transport_along v hv e
  obtain ⟨a, -, ha⟩ := hs.transfer hq hπ (Edge.CompStruct.compId e) (H₂ := x ▷ _ ≫ H) (U₂ := U)
    hH₀ (by rw [Category.assoc, hH, whiskerRight_snd_assoc])
    (by rw [hH₀v, ι₀_comp_assoc, hHv]) hU (boundary_zero_tensor_hom_ext _ _) rfl
  exact ⟨k', e, H, a, hH, hHv, by rw [ha, ι₁_comp_assoc]⟩

/-- Triviality in a dimension descends along an eventually surjective left fibration. -/
theorem of_isPullback [Quasicategory K] {a : P ⟶ A'} {b : P ⟶ A} {q : A' ⟶ B} {p : A ⟶ B}
    {π : B ⟶ K} (sq : IsPullback a b q p) (hp : leftFibrations p) (hq : leftFibrations q)
    (hπ : leftFibrations π) (hq₀ : EventuallyTrivialAt q π 0)
    (h : EventuallyTrivialAt a (q ≫ π) n) : EventuallyTrivialAt p π n := by
  intro k u v hu hv
  obtain ⟨k', e, H, y, hH, hH₀, hy⟩ :=
    exists_vertex_lift hq hπ hq₀ v hv (const (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨U, hU, hU₀⟩ := hp.exists_homotopy_lift₀ (∂Δ[n].ι ▷ _ ≫ H) u
    (by rw [hu, ι₀_comp_assoc, hH₀])
  refine EventuallySolvable.step hp hπ hu hv e hH hH₀ hU hU₀ ?_
  have := InfinityCat.leftAnodyne_vertexZero.{u} n _ hq
  have sq' : CommSq y (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[n]) q (ι₁ ≫ H) := ⟨hy⟩
  obtain ⟨k'', e', H', U', hH', hH'₀, hU', hU'₀, w, hwi, hw⟩ :=
    h k' (sq.lift (∂Δ[n].ι ≫ sq'.lift) (ι₁ ≫ U)
      (by rw [Category.assoc, sq'.fac_right, Category.assoc, hU, ← ι₁_comp_assoc])) sq'.lift
      (sq.lift_fst _ _ _)
      (by rw [reassoc_of% sq'.fac_right, hH, Edge.ι₁_snd_toMap])
  refine ⟨k'', e', H' ≫ q, U' ≫ b, by rw [Category.assoc, hH'],
    by rw [reassoc_of% hH'₀, sq'.fac_right], ?_, ?_, w ≫ b, ?_, ?_⟩
  · rw [Category.assoc, ← sq.w, reassoc_of% hU']
  · rw [reassoc_of% hU'₀, sq.lift_snd]
  · rw [reassoc_of% hwi]
  · rw [Category.assoc, ← sq.w, reassoc_of% hw]

/-- The step in dimension: the target of an eventually surjective map that is eventually trivial
in dimension `n` is trivial over the base in dimension `n + 1` if the source is. -/
theorem succ_of_source [Quasicategory K] {p : A ⟶ B} {π : B ⟶ K} (hp : leftFibrations p)
    (hπ : leftFibrations π) (hp₀ : EventuallyTrivialAt p π 0) (hpn : EventuallyTrivialAt p π n)
    (hA : EventuallyTrivialAt (p ≫ π) (𝟙 K) (n + 1)) :
    EventuallyTrivialAt π (𝟙 K) (n + 1) := by
  intro k u v hu hv
  have hid : leftFibrations (𝟙 K) := (leftHornInclusions.{u}.rlp).id_mem K
  rw [Category.comp_id] at hv
  subst hv
  rw [comp_const] at hu
  obtain ⟨k₁, e₁, H₁, y, hH₁, hH₁₀, hy⟩ :=
    exists_vertex_lift hp hπ hp₀ u hu (const (InfinityCat.boundaryVertex n 0))
  refine EventuallySolvable.step hπ hid (by rw [hu, comp_const]) (Category.comp_id _) e₁
    (H := snd _ _ ≫ e₁.toMap) (U := H₁) (Category.comp_id _) (Edge.ι₀_snd_toMap _ _)
    (by rw [hH₁, whiskerRight_snd_assoc]) hH₁₀ ?_
  rw [Edge.ι₁_snd_toMap]
  -- the sphere over `k₁`, with a lift of its first vertex
  let u₁ := ι₁ ≫ H₁
  have hu₁ : u₁ ≫ π = const k₁ := by rw [Category.assoc, hH₁, Edge.ι₁_snd_toMap]
  have := leftAnodyne_hornVertex.{u} n _ hp
  have sqh : CommSq y (const (hornVertex n) : Δ[0] ⟶ (Λ[n + 1, 0] : SSet.{u})) p
      (hornToBoundary n ≫ u₁) :=
    ⟨hy.trans (congrArg (· ≫ ι₁ ≫ H₁) (show const (InfinityCat.boundaryVertex n 0) =
      (const (hornVertex n) : (Δ[0] : SSet.{u}) ⟶ _) ≫ hornToBoundary n from rfl))⟩
  obtain ⟨k₂, e₂, H, U, hH, hH₀, hU, hU₀, hs⟩ := hpn k₁ (boundaryToHorn n ≫ sqh.lift)
    (boundary.ι 0 ≫ u₁)
    (by rw [Category.assoc, sqh.fac_right, boundaryToHorn_hornToBoundary_assoc])
    (by rw [Category.assoc, hu₁, comp_const])
  obtain ⟨H₂, hH₂, hH₂₀⟩ := hπ.exists_transport_along u₁ hu₁ e₂
  obtain ⟨G, hG, hG₀⟩ := hp.exists_homotopy_lift₀ (hornToBoundary n ▷ _ ≫ H₂) sqh.lift
    (by rw [sqh.fac_right, ι₀_comp_assoc, hH₂₀])
  obtain ⟨f, hfi, hf⟩ := hs.transfer hp hπ (Edge.CompStruct.compId e₂)
    (H₂ := boundary.ι 0 ▷ _ ≫ H₂) (U₂ := boundaryToHorn n ▷ _ ≫ G) hH
    (by rw [Category.assoc, hH₂, whiskerRight_snd_assoc]) (by rw [hH₀, ι₀_comp_assoc, hH₂₀]) hU
    (by
      rw [Category.assoc, hG, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        boundaryToHorn_hornToBoundary])
    (by rw [hU₀, ι₀_comp_assoc, hG₀])
  obtain ⟨s, hsg, hsf⟩ := exists_glue_horn_face (ι₁ ≫ G) f (by rw [hfi, ι₁_comp_assoc])
  have hsp : s ≫ p = ι₁ ≫ H₂ := boundary.hom_ext fun j => by
    by_cases hj : j = 0
    · subst hj
      rw [reassoc_of% hsf, hf, ι₁_comp_assoc]
    · have hj' : boundary.ι.{u} j = horn.ι 0 j hj ≫ hornToBoundary n := by
        rw [← cancel_mono ∂Δ[n + 1].ι, boundary.ι_ι, Category.assoc]
        exact (horn.ι_ι 0 j hj).symm
      rw [hj', Category.assoc, Category.assoc, reassoc_of% hsg, hG, ← ι₁_comp_assoc]
      simp only [ι₁_comp_assoc]
  refine EventuallySolvable.step hπ hid (by rw [hu₁, comp_const]) (Category.comp_id _) e₂
    (H := snd _ _ ≫ e₂.toMap) (U := H₂) (Category.comp_id _) (Edge.ι₀_snd_toMap _ _)
    (by rw [hH₂, whiskerRight_snd_assoc]) hH₂₀ ?_
  rw [Edge.ι₁_snd_toMap]
  obtain ⟨k₃, e₃, H₃, U₃, hH₃, hH₃₀, hU₃, hU₃₀, w, hwi, hw⟩ := hA k₂ s (const k₂)
    (by rw [reassoc_of% hsp, hH₂, Edge.ι₁_snd_toMap, comp_const]) (Category.comp_id _)
  exact ⟨k₃, e₃, H₃, U₃ ≫ p, hH₃, hH₃₀, by rw [Category.assoc, hU₃],
    by rw [reassoc_of% hU₃₀, hsp], w ≫ p, by rw [reassoc_of% hwi], by rw [Category.assoc, hw]⟩

/-- If boundaries in the fibres lift along `p`, images of solutions solve. -/
theorem of_comp_left {p : A ⟶ B} {π : B ⟶ K}
    (hlift : ∀ (k : K _⦋0⦌) (v : (∂Δ[n] : SSet.{u}) ⟶ B), v ≫ π = const k →
      ∃ v' : (∂Δ[n] : SSet.{u}) ⟶ A, v' ≫ p = v)
    (h : EventuallyTrivialAt (p ≫ π) (𝟙 K) n) : EventuallyTrivialAt π (𝟙 K) n := by
  intro k u v hu hv
  obtain ⟨u', hu'⟩ := hlift k u (by
    rw [Category.comp_id] at hv
    rw [hu, hv, comp_const])
  obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, w, hwi, hw⟩ :=
    h k u' v (by rw [reassoc_of% hu', hu]) hv
  exact ⟨k', e, H, U ≫ p, hH, hH₀, by rw [Category.assoc, hU], by rw [reassoc_of% hU₀, hu'],
    w ≫ p, by rw [reassoc_of% hwi], by rw [Category.assoc, hw]⟩

end EventuallyTrivialAt

end SSet
