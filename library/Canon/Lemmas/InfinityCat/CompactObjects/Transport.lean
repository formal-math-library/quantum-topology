import Canon.Lemmas.InfinityCat.Filtered.Eventual
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Moving solved lifting problems along triangles of the base

For left fibrations `p : E ⟶ F` and `π : F ⟶ K`, a lifting problem in a fibre over a vertex of
`K` is solved along an edge of `K` when, after some transport along that edge, it has a solution.
Lifting a triangle of `K` relative to two of its edges shows that a solution along the first
edge gives one along the long edge, for every choice of transports along the latter.  So the
choice of transports does not matter, and solutions compose.

## Main results

* `SSet.leftFibrations.exists_triangle_lift`: lifting a triangle from two edges out of its
  vertex `0`.
* `SSet.exists_push`: a solution moves along a triangle, with a path to its new position.
* `SSet.SolvedAlong.transfer`: a solution along `e` gives one along `e ≫ l` for any transports.
* `SSet.EventuallySolvable.step`: solving after a transport is solving.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {X T A B E F K : SSet.{u}}

/-- The copy of `B` over the vertex `j` of `Δ[2]`. -/
noncomputable def triangleVertex (B : SSet.{u}) (j : Fin 3) : B ⟶ B ⊗ Δ[2] :=
  lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm j))

/-- The initial end of a face of `B ⊗ Δ[2]`. -/
@[reassoc]
lemma ι₀_whiskerLeft_δ_triangleVertex (B : SSet.{u}) (i : Fin 3) :
    ι₀ ≫ B ◁ stdSimplex.δ i = triangleVertex B (i.succAbove 0) := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, const_comp, triangleVertex, lift_snd]
  refine congrArg const (stdSimplex.obj₀Equiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The final end of a face of `B ⊗ Δ[2]`. -/
@[reassoc]
lemma ι₁_whiskerLeft_δ_triangleVertex (B : SSet.{u}) (i : Fin 3) :
    ι₁ ≫ B ◁ stdSimplex.δ i = triangleVertex B (i.succAbove 1) := by
  refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
  rw [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, const_comp, triangleVertex, lift_snd]
  refine congrArg const (stdSimplex.obj₀Equiv.injective ?_)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The faces of the triangle of a composition are its edges. -/
lemma Edge.CompStruct.δ_comp_simplex {x₀ x₁ x₂ : K _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂}
    {e₀₂ : Edge x₀ x₂} (c : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    stdSimplex.δ 2 ≫ yonedaEquiv.symm c.simplex = e₀₁.toMap ∧
      stdSimplex.δ 1 ≫ yonedaEquiv.symm c.simplex = e₀₂.toMap ∧
      stdSimplex.δ 0 ≫ yonedaEquiv.symm c.simplex = e₁₂.toMap := by
  simp only [δ_comp_yonedaEquiv_symm, c.d₂, c.d₁, c.d₀]
  exact ⟨rfl, rfl, rfl⟩

/-- The map of a degenerate edge is constant. -/
lemma Edge.toMap_id (x : K _⦋0⦌) : (Edge.id x).toMap = const x := by
  refine yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ K.map g.op x) (Subsingleton.elim _ _)

/-- A left fibration lifts a triangle, relative to a monomorphism, from lifts of the two edges
out of its vertex `0`. -/
theorem leftFibrations.exists_triangle_lift {q : X ⟶ T} (hq : leftFibrations q) (i : A ⟶ B)
    [Mono i] (G : B ⊗ Δ[2] ⟶ T) (H₁ H₂ : B ⊗ Δ[1] ⟶ X) (U : A ⊗ Δ[2] ⟶ X)
    (hH₁ : H₁ ≫ q = (B ◁ stdSimplex.δ 2) ≫ G) (hH₂ : H₂ ≫ q = (B ◁ stdSimplex.δ 1) ≫ G)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) (hU : U ≫ q = (i ▷ Δ[2]) ≫ G)
    (hU₁ : (A ◁ stdSimplex.δ 2) ≫ U = (i ▷ Δ[1]) ≫ H₁)
    (hU₂ : (A ◁ stdSimplex.δ 1) ≫ U = (i ▷ Δ[1]) ≫ H₂) :
    ∃ L : B ⊗ Δ[2] ⟶ X, L ≫ q = G ∧ (i ▷ Δ[2]) ≫ L = U ∧
      (B ◁ stdSimplex.δ 2) ≫ L = H₁ ∧ (B ◁ stdSimplex.δ 1) ≫ L = H₂ := by
  have sqB := horn₂₀.isPushout.{u}.map (tensorLeft B)
  have sqA := horn₂₀.isPushout.{u}.map (tensorLeft A)
  have hδ : (B ◁ stdSimplex.δ (1 : Fin 2)) = fst B Δ[0] ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const, stdSimplex.δ_one_eq_const,
      comp_const]
  let v : B ⊗ (Λ[2, (0 : Fin 3)] : SSet.{u}) ⟶ X := sqB.desc H₁ H₂ (by
    change (B ◁ _) ≫ H₁ = (B ◁ _) ≫ H₂
    rw [hδ, Category.assoc, Category.assoc, h₀])
  have hv₁ : (B ◁ horn₂₀.ι₀₁) ≫ v = H₁ := sqB.inl_desc _ _ _
  have hv₂ : (B ◁ horn₂₀.ι₀₂) ≫ v = H₂ := sqB.inr_desc _ _ _
  obtain ⟨L, hL, hLU, hLv⟩ := hq.exists_lift_unionProd i 1 G U v hU
    (by
      apply sqB.hom_ext
      · change (B ◁ horn₂₀.ι₀₁) ≫ v ≫ q = (B ◁ horn₂₀.ι₀₁) ≫ (B ◁ Λ[2, 0].ι) ≫ G
        rw [reassoc_of% hv₁, hH₁, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι]
      · change (B ◁ horn₂₀.ι₀₂) ≫ v ≫ q = (B ◁ horn₂₀.ι₀₂) ≫ (B ◁ Λ[2, 0].ι) ≫ G
        rw [reassoc_of% hv₂, hH₂, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι])
    (by
      apply sqA.hom_ext
      · change (A ◁ horn₂₀.ι₀₁) ≫ (i ▷ _) ≫ v = (A ◁ horn₂₀.ι₀₁) ≫ (A ◁ Λ[2, 0].ι) ≫ U
        rw [whisker_exchange_assoc, hv₁, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι,
          hU₁]
      · change (A ◁ horn₂₀.ι₀₂) ≫ (i ▷ _) ≫ v = (A ◁ horn₂₀.ι₀₂) ≫ (A ◁ Λ[2, 0].ι) ≫ U
        rw [whisker_exchange_assoc, hv₂, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι,
          hU₂])
  refine ⟨L, hL, hLU, ?_, ?_⟩
  · conv_rhs => rw [← hv₁, ← hLv, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι]
  · conv_rhs => rw [← hv₂, ← hLv, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι]

/-- A left fibration lifts a triangle from lifts of the two edges out of its vertex `0`. -/
theorem leftFibrations.exists_triangle_lift₀ {q : X ⟶ T} (hq : leftFibrations q)
    (G : B ⊗ Δ[2] ⟶ T) (H₁ H₂ : B ⊗ Δ[1] ⟶ X)
    (hH₁ : H₁ ≫ q = (B ◁ stdSimplex.δ 2) ≫ G) (hH₂ : H₂ ≫ q = (B ◁ stdSimplex.δ 1) ≫ G)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) :
    ∃ L : B ⊗ Δ[2] ⟶ X, L ≫ q = G ∧
      (B ◁ stdSimplex.δ 2) ≫ L = H₁ ∧ (B ◁ stdSimplex.δ 1) ≫ L = H₂ := by
  obtain ⟨L, h, -, h₁, h₂⟩ := hq.exists_triangle_lift (⊥ : B.Subcomplex).ι G H₁ H₂
    ((⊥ : B.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ ι₀ ≫ H₁) hH₁ hH₂ h₀
    (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim) (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim)
    (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim)
  exact ⟨L, h, h₁, h₂⟩

/-- Transport along an edge of the base, relative to a monomorphism. -/
theorem leftFibrations.exists_transport_along {π : F ⟶ K} (hπ : leftFibrations π)
    {k k' : K _⦋0⦌} (v : B ⟶ F) (hv : v ≫ π = const k) (e : Edge k k') :
    ∃ H : B ⊗ Δ[1] ⟶ F, H ≫ π = snd _ _ ≫ e.toMap ∧ ι₀ ≫ H = v := by
  obtain ⟨H, hH, -, h₀⟩ := hπ.exists_homotopy_lift (⊥ : B.Subcomplex).ι (snd B _ ≫ e.toMap)
    ((⊥ : B.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ v) v
    (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim) (by rw [hv, Edge.ι₀_snd_toMap])
    (by ext n ⟨_, hx⟩; exact hx.elim)
  exact ⟨H, hH, h₀⟩

variable (p : E ⟶ F) (π : F ⟶ K)

/-- A solution of a lifting problem for `i` at the ends of the transports `H` and `U`. -/
def SolvedAlong (i : A ⟶ B) (H : B ⊗ Δ[1] ⟶ F) (U : A ⊗ Δ[1] ⟶ E) : Prop :=
  ∃ w : B ⟶ E, i ≫ w = ι₁ ≫ U ∧ w ≫ p = ι₁ ≫ H

/-- The lifting problem `(u, v)` for `i`, in the fibres over `k`, is solved after some transport
along an edge of `K` out of `k`. -/
def EventuallySolvable (i : A ⟶ B) (k : K _⦋0⦌) (u : A ⟶ E) (v : B ⟶ F) : Prop :=
  ∃ (k' : K _⦋0⦌) (e : Edge k k') (H : B ⊗ Δ[1] ⟶ F) (U : A ⊗ Δ[1] ⟶ E),
    H ≫ π = snd _ _ ≫ e.toMap ∧ ι₀ ≫ H = v ∧ U ≫ p = (i ▷ _) ≫ H ∧ ι₀ ≫ U = u ∧
      SolvedAlong p i H U

variable {p π}

/-- The two transports of a lifting problem along an edge. -/
theorem exists_transports (hp : leftFibrations p) (hπ : leftFibrations π) {i : A ⟶ B}
    {k k' : K _⦋0⦌} {u : A ⟶ E} {v : B ⟶ F} (hu : u ≫ p = i ≫ v) (hv : v ≫ π = const k)
    (e : Edge k k') :
    ∃ (H : B ⊗ Δ[1] ⟶ F) (U : A ⊗ Δ[1] ⟶ E), H ≫ π = snd _ _ ≫ e.toMap ∧ ι₀ ≫ H = v ∧
      U ≫ p = (i ▷ _) ≫ H ∧ ι₀ ≫ U = u := by
  obtain ⟨H, hH, hH₀⟩ := hπ.exists_transport_along v hv e
  obtain ⟨U, hU, -, hU₀⟩ := hp.exists_homotopy_lift (⊥ : A.Subcomplex).ι ((i ▷ _) ≫ H)
    ((⊥ : A.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ u) u
    (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim) (by rw [hu, ι₀_comp_assoc, hH₀])
    (by ext n ⟨_, hx⟩; exact hx.elim)
  exact ⟨H, U, hH, hH₀, hU, hU₀⟩

/-- A solution moves along a triangle of `K`: given the transports over its two edges out of the
vertex `0` and the whole triangle of the boundary data, a path along the last edge from the
solution, ending over the long transport and restricting to the given one. -/
theorem exists_push (hp : leftFibrations p) (hπ : leftFibrations π) (i : A ⟶ B) [Mono i]
    {k k₁ k₂ : K _⦋0⦌} {e₁ : Edge k k₁} {l : Edge k₁ k₂} {e₂ : Edge k k₂}
    (c : Edge.CompStruct e₁ l e₂) (U : A ⊗ Δ[2] ⟶ E)
    (hU : U ≫ p ≫ π = snd _ _ ≫ yonedaEquiv.symm c.simplex) (H₁ H₂ : B ⊗ Δ[1] ⟶ F)
    (hH₁ : H₁ ≫ π = snd _ _ ≫ e₁.toMap) (hH₂ : H₂ ≫ π = snd _ _ ≫ e₂.toMap)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) (hU₁ : (A ◁ stdSimplex.δ 2) ≫ U ≫ p = (i ▷ _) ≫ H₁)
    (hU₂ : (A ◁ stdSimplex.δ 1) ≫ U ≫ p = (i ▷ _) ≫ H₂) (w : B ⟶ E)
    (hw : w ≫ p = ι₁ ≫ H₁) (hwi : i ≫ w = triangleVertex A 1 ≫ U) :
    ∃ T : B ⊗ Δ[1] ⟶ E, T ≫ p ≫ π = snd _ _ ≫ l.toMap ∧ ι₀ ≫ T = w ∧
      (i ▷ _) ≫ T = (A ◁ stdSimplex.δ 0) ≫ U ∧ ι₁ ≫ T ≫ p = ι₁ ≫ H₂ := by
  obtain ⟨c₂, c₁, c₀⟩ := c.δ_comp_simplex
  obtain ⟨L, hL, hLU, hL₁, hL₂⟩ := hπ.exists_triangle_lift i
    (snd B _ ≫ yonedaEquiv.symm c.simplex) H₁ H₂ (U ≫ p)
    (by rw [hH₁, whiskerLeft_snd_assoc, c₂]) (by rw [hH₂, whiskerLeft_snd_assoc, c₁]) h₀
    (by rw [Category.assoc, hU, whiskerRight_snd_assoc]) hU₁ hU₂
  obtain ⟨T, hT, hTi, hT₀⟩ := hp.exists_homotopy_lift i ((B ◁ stdSimplex.δ 0) ≫ L)
    ((A ◁ stdSimplex.δ 0) ≫ U) w
    (by rw [Category.assoc, ← hLU, whisker_exchange_assoc])
    (by
      rw [hw, ← hL₁, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₀_whiskerLeft_δ_triangleVertex_assoc]
      rfl)
    (by rw [hwi, ι₀_whiskerLeft_δ_triangleVertex_assoc]; rfl)
  refine ⟨T, ?_, hT₀, hTi, ?_⟩
  · rw [reassoc_of% hT, hL, whiskerLeft_snd_assoc, c₀]
  · rw [hT, ← hL₂, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl

/-- A solution along the first edge of a triangle gives one along the long edge, for all
transports along it. -/
theorem SolvedAlong.transfer (hp : leftFibrations p) (hπ : leftFibrations π) {i : A ⟶ B}
    [Mono i] {k k₁ k₂ : K _⦋0⦌} {e₁ : Edge k k₁} {l : Edge k₁ k₂} {e₂ : Edge k k₂}
    (c : Edge.CompStruct e₁ l e₂) {H₁ H₂ : B ⊗ Δ[1] ⟶ F} {U₁ U₂ : A ⊗ Δ[1] ⟶ E}
    (h : SolvedAlong p i H₁ U₁) (hH₁ : H₁ ≫ π = snd _ _ ≫ e₁.toMap)
    (hH₂ : H₂ ≫ π = snd _ _ ≫ e₂.toMap) (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂)
    (hU₁ : U₁ ≫ p = (i ▷ _) ≫ H₁) (hU₂ : U₂ ≫ p = (i ▷ _) ≫ H₂)
    (hU₀ : ι₀ ≫ U₁ = ι₀ ≫ U₂) : SolvedAlong p i H₂ U₂ := by
  obtain ⟨w, hwi, hw⟩ := h
  obtain ⟨c₂, c₁, c₀⟩ := c.δ_comp_simplex
  obtain ⟨L, hL, hL₁, hL₂⟩ := hπ.exists_triangle_lift₀ (snd B _ ≫ yonedaEquiv.symm c.simplex)
    H₁ H₂ (by rw [hH₁, whiskerLeft_snd_assoc, c₂]) (by rw [hH₂, whiskerLeft_snd_assoc, c₁]) h₀
  obtain ⟨U, hU, hU₁', hU₂'⟩ := hp.exists_triangle_lift₀ ((i ▷ _) ≫ L) U₁ U₂
    (by rw [hU₁, ← hL₁, whisker_exchange_assoc]) (by rw [hU₂, ← hL₂, whisker_exchange_assoc])
    hU₀
  obtain ⟨T, -, hT₀, hTi, hT₁⟩ := exists_push hp hπ i c U
    (by rw [reassoc_of% hU, hL, whiskerRight_snd_assoc]) H₁ H₂ hH₁ hH₂ h₀
    (by rw [reassoc_of% hU₁', hU₁]) (by rw [reassoc_of% hU₂', hU₂]) w hw
    (by rw [hwi, ← hU₁', ι₁_whiskerLeft_δ_triangleVertex_assoc]; rfl)
  refine ⟨ι₁ ≫ T, ?_, by rw [Category.assoc, hT₁]⟩
  rw [← Category.assoc, ← ι₁_comp, Category.assoc, hTi, ι₁_whiskerLeft_δ_triangleVertex_assoc, ← hU₂',
    ι₁_whiskerLeft_δ_triangleVertex_assoc]
  rfl

/-- A problem solved at once is solved along the degenerate edge. -/
theorem EventuallySolvable.of_lift {i : A ⟶ B} {k : K _⦋0⦌} {v : B ⟶ F}
    (hv : v ≫ π = const k) (w : B ⟶ E) (hw : w ≫ p = v) :
    EventuallySolvable p π i k (i ≫ w) v := by
  refine ⟨k, Edge.id k, fst _ _ ≫ v, fst _ _ ≫ i ≫ w, ?_, ι₀_fst_assoc _ _, ?_, ι₀_fst_assoc _ _,
    w, (ι₁_fst_assoc _ _).symm, by rw [hw, ι₁_fst_assoc]⟩
  · rw [Category.assoc, hv, comp_const, Edge.toMap_id, comp_const]
  · rw [Category.assoc, Category.assoc, hw, whiskerRight_fst_assoc]

/-- A problem that is solvable after transport along an edge is solvable. -/
theorem EventuallySolvable.step [Quasicategory K] (hp : leftFibrations p)
    (hπ : leftFibrations π) {i : A ⟶ B} [Mono i] {k k' : K _⦋0⦌} {u : A ⟶ E} {v : B ⟶ F}
    (hu : u ≫ p = i ≫ v) (hv : v ≫ π = const k) (e : Edge k k') {H : B ⊗ Δ[1] ⟶ F}
    {U : A ⊗ Δ[1] ⟶ E} (hH : H ≫ π = snd _ _ ≫ e.toMap) (hH₀ : ι₀ ≫ H = v)
    (hU : U ≫ p = (i ▷ _) ≫ H) (hU₀ : ι₀ ≫ U = u)
    (h : EventuallySolvable p π i k' (ι₁ ≫ U) (ι₁ ≫ H)) :
    EventuallySolvable p π i k u v := by
  obtain ⟨k'', e', H', U', hH', hH'₀, hU', hU'₀, hs⟩ := h
  have := quasicategory₂_truncation (E := K)
  let e'' : Edge k k'' := Edge.ofTruncated (e.toTruncated.comp e'.toTruncated)
  let c : Edge.CompStruct e e' e'' :=
    Edge.CompStruct.ofTruncated (Truncated.Edge.compStruct e.toTruncated e'.toTruncated)
  obtain ⟨c₂, c₁, c₀⟩ := c.δ_comp_simplex
  obtain ⟨H₃, U₃, hH₃, hH₃₀, hU₃, hU₃₀⟩ := exists_transports hp hπ hu hv e''
  obtain ⟨L, hL, hL₁, hL₂⟩ := hπ.exists_triangle_lift₀ (snd B _ ≫ yonedaEquiv.symm c.simplex)
    H H₃ (by rw [hH, whiskerLeft_snd_assoc, c₂]) (by rw [hH₃, whiskerLeft_snd_assoc, c₁])
    (by rw [hH₀, hH₃₀])
  obtain ⟨V, hV, hV₁, hV₂⟩ := hp.exists_triangle_lift₀ ((i ▷ _) ≫ L) U U₃
    (by rw [hU, ← hL₁, whisker_exchange_assoc]) (by rw [hU₃, ← hL₂, whisker_exchange_assoc])
    (by rw [hU₀, hU₃₀])
  obtain ⟨w, hwi, hw⟩ := hs.transfer hp hπ (Edge.CompStruct.compId e')
    (H₂ := (B ◁ stdSimplex.δ 0) ≫ L) (U₂ := (A ◁ stdSimplex.δ 0) ≫ V) hH'
    (by rw [Category.assoc, hL, whiskerLeft_snd_assoc, c₀])
    (by rw [hH'₀, ← hL₁, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₀_whiskerLeft_δ_triangleVertex_assoc]; rfl) hU'
    (by rw [Category.assoc, hV, whisker_exchange_assoc])
    (by rw [hU'₀, ← hV₁, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₀_whiskerLeft_δ_triangleVertex_assoc]; rfl)
  refine ⟨k'', e'', H₃, U₃, hH₃, hH₃₀, hU₃, hU₃₀, w, ?_, ?_⟩
  · rw [hwi, ← hV₂, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · rw [hw, ← hL₂, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl

end SSet
