/-
Two triangulations oriented alike on one Farey set.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.AlikeChain

/-!
# A common lift of two triangulations oriented alike

Let the characteristic maps of the faces of two ideal triangulations of a marked surface all
preserve one orientation of a model triangle.  Then both lift to one Farey set: the homeomorphism
between the covers keeps the cyclic order of the cusps, as the lifted faces of both turn in one
sense.  No hypothesis on self-folded faces is needed.

## Main results

* `FurtherTheory.RotationImage.sbtw_image_iff`: the comparison of the two covers keeps the order.
* `FurtherTheory.RotationImage.exists_common_lift`: the common lift.
-/

open Filter Topology FareySet FareySet.IdealTriangulation Surface
open GarsideBaxter.DonaldsonThomas

namespace FurtherTheory.RotationImage

universe u

/-- In a circular order three points in a sense are three different points. -/
theorem ne_of_sbtw {C : Type*} [CircularOrder C] {a b c : C} (h : sbtw a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨fun e => sbtw_irrefl_left (e ▸ h), fun e => sbtw_irrefl_right (e ▸ h),
    fun e => sbtw_irrefl_left_right (e ▸ h)⟩

/-- The cyclic sense does not depend on the point read first. -/
theorem sbtw_add_iff {C : Type*} [CircularOrder C] (w : Fin 3 → C) (k : Fin 3) :
    sbtw (w 0) (w 1) (w 2) ↔ sbtw (w k) (w (k + 1)) (w (k + 2)) := by
  fin_cases k
  · rfl
  · exact ⟨SBtw.sbtw.cyclic_left, SBtw.sbtw.cyclic_right⟩
  · exact ⟨SBtw.sbtw.cyclic_right, SBtw.sbtw.cyclic_left⟩

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {g b : ℕ}

/-- **Lifts of faces oriented alike turn in one sense.**  A homeomorphism of the covers over the
surface, between the lifts of two triangulations oriented alike, carries the cusps in the cyclic
order. -/
theorem sbtw_image_iff (hM : Surface.IsOfType M g b 0) {o : TopManifold.Orientation 2 M}
    {D : Type u} [TopologicalSpace D] {τ : Surface.IdealTriangulation D Unit (Fin 3)}
    {o₀ : TopManifold.Orientation 2 D} {n n' : ℕ} {ι ι' : Type*}
    {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
    {μ' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n') ι'}
    {χ : Fin n → D → ↥((P : Set M)ᶜ)} {χ' : Fin n' → D → ↥((P : Set M)ᶜ)}
    (hχ : μ.IsFaceMapFamily τ χ) (hχ' : μ'.IsFaceMapFamily τ χ')
    (ho : ∀ f, o₀.PreservesOn o (fun x => (χ f x : M)) Set.univ)
    (ho' : ∀ f, o₀.PreservesOn o (fun x => (χ' f x : M)) Set.univ)
    {G C X G' C' X' : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace X]
    [MulAction G X] [SimplyConnectedSpace X] [Group G'] [CircularOrder C'] [MulAction G' C']
    [TopologicalSpace X'] [MulAction G' X'] [SimplyConnectedSpace X']
    {p : X → ↥((P : Set M)ᶜ)} {p' : X' → ↥((P : Set M)ᶜ)} {cusp : C → Filter X}
    {cusp' : C' → Filter X'} (T : FareySet.IdealTriangulation G p cusp ι)
    (T' : FareySet.IdealTriangulation G' p' cusp' ι') {π : C × C × C → Fin n × Fin 3}
    {π' : C' × C' × C' → Fin n' × Fin 3} (hπ : IsCornerMap G T.label μ.side π)
    (hL : HasFaceLifts p cusp T.label μ π) (hL' : HasFaceLifts p' cusp' T'.label μ' π')
    (Ψ : X ≃ₜ X') (φ : C ≃ C') (hΨ : ∀ z, p' (Ψ z) = p z)
    (hφ : ∀ c : C, map Ψ (cusp c) = cusp' (φ c)) (a b c : C) :
    sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c := by
  obtain ⟨d, θ, hd, hdi, hd1, hlim, hθ⟩ := T.exists_disc
  have hθi := angle_injective_of_sbtw_iff hθ T.exists_three
  have hp := T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph
  obtain ⟨e⟩ : Nonempty X := inferInstance
  obtain ⟨f₀, -⟩ := μ.exists_faceMap_eq (p e)
  obtain ⟨v₀, x₀, y₀, h₀, -⟩ := hπ.surj (f₀, 0)
  obtain ⟨L₀, hL₀c, hL₀p, hL₀v, hL₀x, hL₀y⟩ := hL _ _ _ h₀
  refine IsLabelling.sbtw_equiv_iff_of_forall_isCorner T'.isLabelling φ (fun v x y h => ?_) a b c
  obtain ⟨L, hLc, hLp, hLv, hLx, hLy⟩ := hL' _ _ _ h
  have hback : ∀ c' : C', Tendsto Ψ.symm (cusp' c') (cusp (φ.symm c')) := fun c' => by
    conv_lhs => rw [← φ.apply_symm_apply c']
    rw [← hφ, tendsto_map'_iff, Ψ.symm_comp_self]
    exact tendsto_id
  -- the cusps at the three vertices of a lifted face
  have vertices : ∀ (k : Fin 3) {l : idealTriangle → X} {a₀ a₁ a₂ : C},
      a₀ ≠ a₁ → a₁ ≠ a₂ → a₀ ≠ a₂ → Tendsto l (vertexFilter k) (cusp a₀) →
      Tendsto l (vertexFilter (k + 1)) (cusp a₁) → Tendsto l (vertexFilter (k + 2)) (cusp a₂) →
      ∃ w : Fin 3 → C, Function.Injective (fun j => θ (w j)) ∧
        (∀ j, Tendsto (fun z => d (l z)) (vertexFilter j) (𝓝 ((θ (w j)).toCircle : ℂ))) ∧
        w k = a₀ ∧ w (k + 1) = a₁ ∧ w (k + 2) = a₂ := by
    intro k l a₀ a₁ a₂ n1 n2 n3 h1 h2 h3
    have hinj : Function.Injective ![a₀, a₁, a₂] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij n1
        | exact absurd hij n2
        | exact absurd hij n3
        | exact absurd hij n1.symm
        | exact absurd hij n2.symm
        | exact absurd hij n3.symm
    refine ⟨fun j => ![a₀, a₁, a₂] (j - k), fun i j hij => sub_left_injective (hinj (hθi hij)),
      fun j => ?_, by simp, by simp, by simp⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by simp⟩
    refine (hlim _).comp ?_
    fin_cases i
    · simpa using h1
    · simpa [add_comm] using h2
    · simpa [add_comm] using h3
  obtain ⟨d1, d2, d3⟩ := ne_of_sbtw h₀.1
  obtain ⟨d1', d2', d3'⟩ := ne_of_sbtw h.1
  obtain ⟨w₀, hw₀i, hw₀t, e0, e1, e2⟩ := vertices _ d1 d2 d3 hL₀v hL₀x hL₀y
  obtain ⟨w, hwi, hwt, f0, f1, f2⟩ := vertices (π' (v, x, y)).2 (l := fun z => Ψ.symm (L z))
    (φ.symm.injective.ne d1') (φ.symm.injective.ne d2') (φ.symm.injective.ne d3')
    ((hback v).comp hLv) ((hback x).comp hLx) ((hback y).comp hLy)
  have hiff := sbtw_lift_iff hM hχ hχ' ho ho' hp hd hdi hd1 hL₀c
    (Ψ.symm.continuous.comp hLc) hL₀p
    (fun z => show p (Ψ.symm (L z)) = _ by rw [← hΨ, Ψ.apply_symm_apply]; exact hLp z)
    hw₀i hwi hw₀t hwt
  have h1 : sbtw (θ (w₀ 0)) (θ (w₀ 1)) (θ (w₀ 2)) := by
    rw [← hθ, sbtw_add_iff w₀ (π (v₀, x₀, y₀)).2, e0, e1, e2]
    exact h₀.1
  have h2 := hiff.1 h1
  rw [← hθ, sbtw_add_iff w (π' (v, x, y)).2, f0, f1, f2] at h2
  exact h2

/-- **A common lift of two triangulations oriented alike.**  There are a Farey set with a lift of
each of them, the edges of the second being named by those of the first through a bijection. -/
theorem exists_common_lift (hM : Surface.IsOfType M g b 0) {o : TopManifold.Orientation 2 M}
    {D : Type u} [TopologicalSpace D] {τ : Surface.IdealTriangulation D Unit (Fin 3)}
    {o₀ : TopManifold.Orientation 2 D} {n n' : ℕ} {ι ι' : Type*}
    {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
    {μ' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n') ι'}
    {χ : Fin n → D → ↥((P : Set M)ᶜ)} {χ' : Fin n' → D → ↥((P : Set M)ᶜ)}
    (hχ : μ.IsFaceMapFamily τ χ) (hχ' : μ'.IsFaceMapFamily τ χ')
    (ho : ∀ f, o₀.PreservesOn o (fun x => (χ f x : M)) Set.univ)
    (ho' : ∀ f, o₀.PreservesOn o (fun x => (χ' f x : M)) Set.univ) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (X : Type)
      (_ : TopologicalSpace X) (_ : MulAction G X) (_ : SimplyConnectedSpace X)
      (p : X → ↥((P : Set M)ᶜ)) (cusp : C → Filter X)
      (T U : FareySet.IdealTriangulation G p cusp ι) (ν : ι ≃ ι')
      (π : C × C × C → Fin n × Fin 3) (π' : C × C × C → Fin n' × Fin 3),
      IsCornerMap G T.label μ.side π ∧ HasFaceLifts p cusp T.label μ π ∧
      IsCornerMap G U.label (μ'.relabel ν.symm).side π' ∧
      HasFaceLifts p cusp U.label (μ'.relabel ν.symm) π' := by
  obtain ⟨G, C, _, _, _, X, _, _, _, p, cusp, T, π, hπ, hL⟩ := exists_markedLift hM μ
  obtain ⟨G', C', _, _, _, X', _, _, _, p', cusp', T', π', hπ', hL'⟩ := exists_markedLift hM μ'
  have := locallyPathConnectedSpace_cover T μ
  have := locallyPathConnectedSpace_cover T' μ'
  obtain ⟨Ψ, ρ, φ, hΨ, -, hφ, hφρ⟩ := T.exists_homeomorph_mulEquiv_equiv T'
  have hord := sbtw_image_iff hM hχ hχ' ho ho' T T' hπ hL hL' Ψ φ hΨ hφ
  obtain ⟨U, ν, hν⟩ := exists_equiv_label_eq T (T'.isLabelling.comp_equiv ρ φ hφρ hord)
    fun j => by
      obtain ⟨s, hs⟩ := T'.exists_label_eq j
      exact ⟨Sym2.map φ.symm s, by simpa [Sym2.map_map] using hs⟩
  have hπU := hπ'.comp_equiv ρ φ hφρ hord
  have hLU := hL'.comp_homeomorph Ψ φ hΨ hφ hord
  have hfun : (fun s => T'.label (Sym2.map φ s)) = fun s => (U.label s).map ν :=
    funext fun s => (hν s).symm
  rw [hfun] at hπU hLU
  have hc : ∀ v x y, IsCorner (fun s => (U.label s).map ν) v x y ↔ IsCorner U.label v x y :=
    fun v x y => by simp only [IdealTriangulation.IsCorner, Option.isSome_map]
  refine ⟨G, C, _, _, _, X, _, _, _, p, cusp, T, U, ν, π,
    fun t => π' (φ t.1, φ t.2.1, φ t.2.2), hπ, hL,
    ⟨fun v x y h => ?_, fun v x y h => hπU.rotate _ _ _ ((hc _ _ _).2 h), fun c => ?_,
      fun v x y v' x' y' h h' => hπU.eq_iff _ _ _ _ _ _ ((hc _ _ _).2 h) ((hc _ _ _).2 h')⟩,
    fun v x y h => ?_⟩
  · obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.1 (hπU.label_eq _ _ _ ((hc _ _ _).2 h))
    rw [hi, Surface.IdealTriangulation.relabel_side, ← he, Equiv.symm_apply_apply]
  · obtain ⟨v, x, y, h, e⟩ := hπU.surj c
    exact ⟨v, x, y, (hc _ _ _).1 h, e⟩
  · obtain ⟨L, hLc, hLp, hrest⟩ := hLU v x y ((hc _ _ _).2 h)
    exact ⟨L, hLc, fun z => (hLp z).trans (μ'.relabel_faceMap _ _ _).symm, hrest⟩

end FurtherTheory.RotationImage
