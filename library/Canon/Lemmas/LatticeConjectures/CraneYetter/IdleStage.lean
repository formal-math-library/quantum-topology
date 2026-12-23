/-
The nets of the curves at a vertex, away from the vertex.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFamilies
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleTetrahedra
import Canon.Lemmas.LatticeConjectures.CraneYetter.IdleVertex
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageNets

/-!
# The nets at one vertex, away from it

The net of the curves of the edges at a vertex `v` of a triangulation has no strings on the
triangles and tetrahedra without `v`. So between two states it is zero unless they agree off `v`,
and then it is the sum over the junctions on the triangles at `v` of the product over the
tetrahedra at `v`.

## Main definitions

* `LatticeConjectures.DualCellulation.completeJunctions`: junctions at the triangles at a vertex
  with the ones of given labels at the others.

## Main results

* `LatticeConjectures.DualCellulation.netOperator_stateEquiv_idle`: the entry of the net.
* `LatticeConjectures.DualCellulation.labels_completeJunctions`,
  `LatticeConjectures.DualCellulation.exists_completeJunctions_eq`: the junctions at the other
  triangles.
-/

open PreAbstractSimplicialComplex TriangulationB CombinatorialMapB

universe u v w

namespace LatticeConjectures.DualCellulation

open FusionTheory LatticeConjectures.Modular Gluing CraneYetter

noncomputable section

namespace Gluing

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Fintype Tet] [DecidableEq Tet]
  [Fintype Tri] [DecidableEq Tri] {X : Tet ⊕ Tri → T.Obj}

open Classical in
/-- The entry of a network with strings at some triangles and tetrahedra alone, where the
junctions at the other triangles are unique. -/
theorem networkOperator_configEquiv_unique (K : BundleKernels G.dualMap G.dualBranching X)
    (p p' : Σ l, G.Coupons T l) (P : Tri → Prop) (R : Tet → Prop)
    (hkeep : ∀ t, ¬P t → ∀ j : Junction T (X (.inr t)), j.1 = j.2.1)
    (hone : ∀ t, ¬P t → ∀ j j' : Junction T (X (.inr t)), j.2.1 = j'.2.1 → j = j')
    (ext : (∀ t : {t // P t}, Junction T (X (.inr t.1))) → ∀ t, Junction T (X (.inr t)))
    (hext : ∀ J (t : {t // P t}), ext J t.1 = J t)
    (hidle_ext : ∀ J t, ¬P t → (ext J t).2.1 = p.1 t)
    (hface : ∀ σ, ¬R σ → ∀ i, ¬P (G.face σ i))
    (hinner : ∀ σ, ¬R σ → ∀ a, ∃! j : Junction T (X (.inl σ)), j.2.1 = a)
    (hidle : ∀ σ, ¬R σ → ∀ s y z, kernelEntry (G.vertexKernel K σ s) y z =
      if z.1 = y ∧ z.2.1.2.1 = y.2.2.1 ∧ z.2.2.1.2.1 = y.1 ∧ z.2.2.2.2.1 = y.2.1
        then 1 else 0)
    {c c'} (hc : configEquiv T G p = c) (hc' : configEquiv T G p' = c') :
    networkOperator G.dualMap G.dualBranching X K (EuclideanSpace.single c.1 1) c'.1 =
      if (∀ t, ¬P t → p'.1 t = p.1 t) ∧
          ∀ σ, ¬R σ → ∀ s, tetState p'.2 (σ, s) = tetState p.2 (σ, s) then
        ∑ J : ∀ t : {t // P t}, Junction T (X (.inr t.1)),
          ∏ σ : {σ // R σ}, G.tetEntry K p p' σ.1 (ext J)
      else 0 := by
  subst hc hc'
  by_cases hne : Nonempty (∀ t : {t // P t}, Junction T (X (.inr t.1)))
  · obtain ⟨J₁⟩ := hne
    have he : ∀ J, extendJunctions P (ext J₁) J = ext J := fun J => funext fun t => by
      by_cases ht : P t
      · exact (dif_pos ht).trans (hext J ⟨t, ht⟩).symm
      · exact (dif_neg ht).trans
          (hone t ht _ _ ((hidle_ext J₁ t ht).trans (hidle_ext J t ht).symm))
    refine (G.networkOperator_configEquiv_idle K p p' P R (ext J₁) hkeep hone (hidle_ext J₁)
      hface hinner hidle).trans ?_
    simp only [he]
  · rw [G.networkOperator_configEquiv]
    have : IsEmpty (∀ t, Junction T (X (.inr t))) := ⟨fun J => hne ⟨fun t => J t.1⟩⟩
    have := not_nonempty_iff.1 hne
    simp

end Gluing

variable {Y : Type w} [TopologicalSpace Y] {τ : TriangulationB Y}
  {G : Gluing (Tet.{u} τ) (Tri τ) (Edg τ)} [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)]
  {oτ : τ.Orientation 3} (hG : IsGluingOf τ oτ G) {v : Fin τ.numVertices}
  {act : G.Plaquette → Bool}
  (hact : ∀ p, act p = true ↔ (G.plaquetteEdge p).1.1 = v ∨ (G.plaquetteEdge p).1.2 = v)

include hG hact

/-- No curve of the edges at `v` has a point at a tetrahedron without `v`. -/
theorem act_localPoint_idle {σ : Tet.{u} τ} (hσ : ¬ HasVertex v σ.down) (s : Bool)
    (y : LocalPoint) : act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) = false := by
  obtain ⟨c, d, hcd, h1, h2, h3, h4, -⟩ := exists_offPair _ _ (facePair_lt (G.pos σ) s y)
  have hne : ∀ k, σ.down.toFun k ≠ v := fun k hk => hσ (by
    fin_cases k
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr (Or.inl hk)),
      Or.inr (Or.inr (Or.inr hk))])
  refine Bool.eq_false_iff.2 fun he => ?_
  rw [hact, G.plaquetteEdge_pointCurve, G.pointLabel_localPoint,
    hG.2.2 σ _ _ c d (facePair_lt _ _ _) hcd h1 h2 h3 h4] at he
  exact he.elim (hne c) (hne d)

/-- A tetrahedron without `v` has no strings on its inner edge, its legs and its corners. -/
theorem words_idle {σ : Tet.{u} τ} (hσ : ¬ HasVertex v σ.down) (s : Bool) :
    (∀ k : Fin 3, bundleWord (ofSystem G.dualSystem) act G.dualDir
        (G.dualMap.edge ((σ, s), k)) = fun _ => []) ∧
      ∀ out i, cornerWord (ofSystem G.dualSystem) act ((σ, s), 0) out i = [] := by
  have hsel : ∀ y, act (pointCurve (ofSystem G.dualSystem) (G.localPoint σ s y)) =
      (fun _ => false) y := act_localPoint_idle hG hact hσ s
  refine ⟨fun k => funext fun top => ?_, fun out i => ?_⟩
  · simp [G.bundleWord_dart hsel k top]
    rfl
  · have hk : ∃ k : Fin 3, wordCorner G.dualMap ((σ, s), 0) out i = ((σ, s), k) := by
      fin_cases i <;> cases out <;> exact ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := hk
    rw [cornerWord, hk, G.sideWord_eq]
    refine (G.selectPoints_map_localPoint hsel _).trans ?_
    simp
    rfl

/-- A triangle without `v` has no strings. -/
theorem bundleWord_triangle_idle {t : Tri τ} (ht : ¬ TriangleHasVertex v t) :
    bundleWord (ofSystem G.dualSystem) act G.dualDir (.inr t) = fun _ => [] := by
  simp only [TriangleHasVertex, not_or] at ht
  exact (bundleWord_triangle_off hG hact ht.1 ht.2.1 ht.2.2).trans
    (funext fun top => by cases top <;> rfl)

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  (lab : G.Plaquette → M)

open Classical in
/-- Junctions at the triangles at `v`, completed at the others by the junctions without strings of
the labels `a`. -/
def completeJunctions (a : Tri τ → M)
    (J : ∀ t : {t // TriangleHasVertex v t}, Junction T (G.strings T act lab (.inr t.1)))
    (t : Tri τ) : Junction T (G.strings T act lab (.inr t)) :=
  if h : TriangleHasVertex v t then J ⟨t, h⟩
  else (existsUnique_emptyJunction (bundleWord_triangle_idle hG hact h) (a t)).2.choose

/-- The completed junctions at a triangle at `v`. -/
theorem completeJunctions_of_hasVertex (a : Tri τ → M)
    (J : ∀ t : {t // TriangleHasVertex v t}, Junction T (G.strings T act lab (.inr t.1)))
    (t : {t // TriangleHasVertex v t}) : completeJunctions hG hact lab a J t.1 = J t :=
  dif_pos t.2

/-- At a triangle without `v` the completed junctions keep the given label. -/
theorem labels_completeJunctions (a : Tri τ → M)
    (J : ∀ t : {t // TriangleHasVertex v t}, Junction T (G.strings T act lab (.inr t.1)))
    {t : Tri τ} (ht : ¬ TriangleHasVertex v t) :
    (completeJunctions hG hact lab a J t).1 = a t ∧
      (completeJunctions hG hact lab a J t).2.1 = a t := by
  have h := existsUnique_emptyJunction (T := T) (pt := pointLabel (ofSystem G.dualSystem) lab)
    (bundleWord_triangle_idle hG hact ht) (a t)
  have h2 : (completeJunctions hG hact lab a J t).2.1 = a t :=
    (congrArg (fun j : Junction T (G.strings T act lab (.inr t)) => j.2.1) (dif_neg ht)).trans
      h.2.choose_spec.1
  exact ⟨(h.1 _).trans h2, h2⟩

/-- At a triangle without `v` with the same label in two states the completed junctions are a
junction between the two labels. -/
theorem exists_completeJunctions_eq {γ β : CraneYetter.State τ (splitIndex T)}
    (J : ∀ t : {t // TriangleHasVertex v t}, Junction T (G.strings T act lab (.inr t.1)))
    {t : Tri τ} (ht : ¬ TriangleHasVertex v t) (hl : γ.1 t = β.1 t) :
    ∃ x, completeJunctions hG hact lab γ.1 J t = ⟨β.1 t, γ.1 t, x⟩ := by
  obtain ⟨h₁, h₂⟩ := labels_completeJunctions hG hact lab γ.1 J ht
  generalize completeJunctions hG hact lab γ.1 J t = w at h₁ h₂
  obtain ⟨a', a, x⟩ := w
  subst h₂
  obtain rfl : a' = β.1 t := h₁.trans hl
  exact ⟨x, rfl⟩

open Classical in
/-- An entry of the kernel at a vertex of a tetrahedron without `v` keeps the state. -/
theorem kernelEntry_idle {σ : Tet.{u} τ} (hσ : ¬ HasVertex v σ.down) (s : Bool)
    (y : Σ a b c, T.V a b c) (z) :
    kernelEntry (G.vertexKernel (netKernels (ofSystem G.dualSystem) act lab B G.dualBranching)
        σ s) y z =
      if z.1 = y ∧ z.2.1.2.1 = y.2.2.1 ∧ z.2.2.1.2.1 = y.1 ∧ z.2.2.2.2.1 = y.2.1
        then 1 else 0 := by
  obtain ⟨hw, hc⟩ := words_idle hG hact hσ s
  obtain ⟨h1, h2⟩ := G.legs_root σ s
  have key : ∀ {e₀ e₁ e₂ f₀ f₁ f₂ : Tet.{u} τ ⊕ Tri τ}
      (K : VertexKernel T (G.strings T act lab e₀) (G.strings T act lab e₁)
        (G.strings T act lab e₂))
      (hK : VertexKernel T (G.strings T act lab e₀) (G.strings T act lab e₁)
        (G.strings T act lab e₂) = VertexKernel T (G.strings T act lab f₀)
          (G.strings T act lab f₁) (G.strings T act lab f₂)),
      e₀ = f₀ → e₁ = f₁ → e₂ = f₂ →
      (∀ y' j j₁ j₂, kernelEntry K y (y', j, j₁, j₂) =
        if y' = y ∧ j.2.1 = y.2.2.1 ∧ j₁.2.1 = y.1 ∧ j₂.2.1 = y.2.1 then 1 else 0) →
      ∀ z, kernelEntry (cast hK K) y z =
        if z.1 = y ∧ z.2.1.2.1 = y.2.2.1 ∧ z.2.2.1.2.1 = y.1 ∧ z.2.2.2.2.1 = y.2.1
          then 1 else 0 := by
    rintro e₀ e₁ e₂ f₀ f₁ f₂ K hK rfl rfl rfl h ⟨y', j, j₁, j₂⟩
    exact h y' j j₁ j₂
  have he₁ : bundleWord (ofSystem G.dualSystem) act G.dualDir
      (G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0))) = fun _ => [] := h1 ▸ hw _
  have he₂ : bundleWord (ofSystem G.dualSystem) act G.dualDir
      (G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0))) = fun _ => [] := h2 ▸ hw _
  have hk := kernelEntry_netKernels_idle (T := T) (L := ofSystem G.dualSystem) (act := act)
    (lab := lab) (B := B) (b := G.dualBranching) (r := ((σ, s), 0)) (hw 0) he₁ he₂ hc y
  exact key _ _ (G.edge_root σ s) (G.edge_legs σ s).1 (G.edge_legs σ s).2 hk z

variable [Fintype (Tri τ)] [DecidableEq (Tri τ)]

open Classical in
/-- **The net of the curves at a vertex, away from it.** Its entry between two states is zero
unless they agree off `v`, and then the sum over the junctions on the triangles at `v` of the
product over the tetrahedra at `v`. -/
theorem netOperator_stateEquiv_idle (γ β : CraneYetter.State τ (splitIndex T)) :
    netOperator (ofSystem G.dualSystem) act lab B G.dualBranching
        (EuclideanSpace.single (stateEquiv τ T G hG.1 γ).1 1) (stateEquiv τ T G hG.1 β).1 =
      if AgreeOff v γ β then
        ∑ J : ∀ t : {t // TriangleHasVertex v t}, Junction T (G.strings T act lab (.inr t.1)),
          ∏ σ : {σ : Tet.{u} τ // HasVertex v σ.down},
            G.tetEntry (netKernels (ofSystem G.dualSystem) act lab B G.dualBranching)
              (stateCoupons T G hG.1 γ) (stateCoupons T G hG.1 β) σ.1
              (completeJunctions hG hact lab γ.1 J)
      else 0 := by
  have hidle : ∀ t, ¬ TriangleHasVertex v t → ∀ a, (∀ j : Junction T (G.strings T act lab
      (.inr t)), j.1 = j.2.1) ∧ ∃! j : Junction T (G.strings T act lab (.inr t)), j.2.1 = a :=
    fun t ht => existsUnique_emptyJunction (bundleWord_triangle_idle hG hact ht)
  have key := G.networkOperator_configEquiv_unique
    (netKernels (ofSystem G.dualSystem) act lab B G.dualBranching)
    (stateCoupons T G hG.1 γ) (stateCoupons T G hG.1 β)
    (fun t => TriangleHasVertex v t) (fun σ => HasVertex v σ.down)
    (fun t ht j => (hidle t ht j.2.1).1 j)
    (fun t ht j j' he => (hidle t ht j.2.1).2.unique rfl he.symm)
    (completeJunctions hG hact lab γ.1) (completeJunctions_of_hasVertex hG hact lab γ.1)
    (fun J t ht => (labels_completeJunctions hG hact lab γ.1 J ht).2.trans
      (congrFun (stateCoupons_fst T G hG.1 γ) t).symm)
    (fun σ hσ i => by rw [hG.1]; exact not_triangleHasVertex_face hσ i)
    (fun σ hσ a => (existsUnique_emptyJunction (by
      rw [← G.edge_root σ false]
      exact (words_idle hG hact hσ false).1 0) a).2)
    (fun σ hσ s y z => kernelEntry_idle hG hact B lab hσ s y z)
    (configEquiv_stateCoupons T G hG.1 γ) (configEquiv_stateCoupons T G hG.1 β)
  refine key.trans ?_
  have hiff := agree_stateCoupons_iff T G hG.1 v γ β
  by_cases h : AgreeOff v γ β
  · refine (if_pos (hiff.2 h)).trans (Eq.trans ?_ (if_pos h).symm)
    convert rfl
  · exact (if_neg (mt hiff.1 h)).trans (if_neg h).symm

end

end LatticeConjectures.DualCellulation
