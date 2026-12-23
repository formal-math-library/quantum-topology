import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Filtered colimits of discrete left fibrations

A map with unique lifts from the first vertex takes a cocone on a filtered diagram to a colimit
as soon as each point over the apex comes from the diagram and finitely many of its origins over
one vertex become equal at a later one.

See more: Lurie, *Higher topos theory*, Proposition 5.3.3.3.

## Main results

* `SSet.Eventual.conePoints_hom_ext_of_discrete`: families of paths in a discrete left fibration
  are their starts and their vertices.
* `SSet.Eventual.isWeakEquivalence_start_of_discrete`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat

noncomputable section

namespace SSet.Eventual

variable {K Y S A : SSet.{u}} {p : Y ⟶ S} {h : K ⊗ Δ[1] ⟶ S} {y : Y _⦋0⦌}

variable (p h y) in
/-- The start of a path over a cocone. -/
def conePointsStart : conePoints p h y ⟶ Y :=
  ι₀ ≫ conePointsEval (𝟙 _)

/-- The start of a family of paths. -/
theorem comp_conePointsStart (f : A ⟶ conePoints p h y) :
    f ≫ conePointsStart p h y = ι₀ ≫ conePointsEval f := by
  rw [conePointsStart, ← ι₀_comp_assoc, conePointsEval_naturality, Category.comp_id]

/-- The start of a path lies over the diagram. -/
theorem conePointsStart_comp :
    conePointsStart p h y ≫ p = conePointsBase p h y ≫ ι₀ ≫ h := by
  rw [conePointsStart, Category.assoc, conePointsEval_comp, Category.id_comp, ι₀_comp_assoc]

/-- Families of paths in a discrete left fibration are determined by their vertices and their
starts. -/
theorem conePoints_hom_ext_of_discrete (hd : IsDiscreteLeftFibration p)
    {f g : A ⟶ conePoints p h y}
    (hb : f ≫ conePointsBase p h y = g ≫ conePointsBase p h y)
    (h₀ : f ≫ conePointsStart p h y = g ≫ conePointsStart p h y) : f = g := by
  rw [comp_conePointsStart, comp_conePointsStart] at h₀
  refine conePoints_hom_ext (hd.hom_ext (by rw [conePointsEval_comp, conePointsEval_comp, hb])
    fun v => ?_) hb
  obtain hv | hv := prod_stdSimplex_one_vertex v
  · rw [hv, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, h₀]
  · rw [hv, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ι₁_conePointsEval,
      ι₁_conePointsEval]

/-- A vertex of the paths starts with an edge to the end over its leg. -/
theorem exists_edge_conePoints (m : (conePoints p h y) _⦋0⦌) :
    ∃ E : Edge ((conePointsStart p h y).app _ m) y,
      p.app _ E.edge = (homotopyEdge h ((conePointsBase p h y).app _ m)).edge := by
  let f : (Δ[0] : SSet.{u}) ⟶ conePoints p h y := yonedaEquiv.symm m
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hf : f.app _ o = m := by
    refine Eq.trans ?_ (Equiv.apply_symm_apply yonedaEquiv m)
    exact congrArg (f.app _) (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
  refine ⟨Edge.mk (homotopyEdge (conePointsEval f) o).edge ?_ ?_, ?_⟩
  · rw [(homotopyEdge (conePointsEval f) o).src_eq, ← comp_conePointsStart,
      NatTrans.comp_app_apply, hf]
  · rw [(homotopyEdge (conePointsEval f) o).tgt_eq, ι₁_conePointsEval, const_app_zero]
  · change ((conePointsEval f ≫ p).app _ _) = _
    rw [conePointsEval_comp]
    change h.app _ (_, _) = h.app _ _
    refine congrArg (h.app _) (Prod.ext ?_ rfl)
    change (f ≫ conePointsBase p h y).app _ _ = _
    rw [← hf, ← NatTrans.comp_app_apply]
    exact NatTrans.naturality_apply (f ≫ conePointsBase p h y) _ o

/-- An edge to the end over a leg gives a vertex of the paths. -/
theorem exists_conePoints {k : K _⦋0⦌} {g : Y _⦋0⦌} (E : Edge g y)
    (hE : p.app _ E.edge = (homotopyEdge h k).edge) :
    ∃ m : (conePoints p h y) _⦋0⦌, (conePointsBase p h y).app _ m = k ∧
      (conePointsStart p h y).app _ m = g := by
  let H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Y := snd _ _ ≫ E.toMap
  have hH : H ≫ p = (const k : (Δ[0] : SSet.{u}) ⟶ K) ▷ Δ[1] ≫ h := by
    let r : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    have : Epi r := (SplitEpi.mk (snd _ _) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [r]))).epi
    rw [← cancel_epi r]
    apply yonedaEquiv.injective
    simp only [H, r, Category.assoc, lift_snd_assoc, lift_whiskerRight_assoc, comp_const]
    refine (yonedaEquiv_comp E.toMap p).trans
      ((congrArg (p.app _) (Equiv.apply_symm_apply _ _)).trans
      (hE.trans ?_))
    refine Eq.trans ?_ (yonedaEquiv_comp (lift (const k) (𝟙 _)) h).symm
    exact congrArg (h.app _) (Prod.ext
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => K.map g.op k) (Subsingleton.elim _ _)) rfl)
  let f : (Δ[0] : SSet.{u}) ⟶ conePoints p h y :=
    conePointsMk H (const k) hH (Edge.ι₁_snd_toMap E _)
  refine ⟨yonedaEquiv f, ?_, ?_⟩
  · rw [← yonedaEquiv_comp, conePointsMk_base]
    exact yonedaEquiv_const k
  · rw [← yonedaEquiv_comp, comp_conePointsStart, conePointsEval_mk, Edge.ι₀_snd_toMap]
    exact yonedaEquiv_const g

/-- **Filtered colimits of discrete left fibrations.**  A discrete left fibration takes a cocone
on a filtered diagram to a colimit if finitely many points over one vertex that have edges over
its leg to one point over the apex have edges, over one edge of the diagram, to one point with
such an edge. -/
theorem isWeakEquivalence_start_of_discrete [Quasicategory K] (hd : IsDiscreteLeftFibration p)
    (hp : leftFibrations p) {x : S _⦋0⦌} (hx : ι₁ ≫ h = const x)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hc : ∀ (y : Y _⦋0⦌), p.app _ y = x → ∀ (k : K _⦋0⦌) (M : Set (Y _⦋0⦌)), M.Finite →
      (∀ g ∈ M, ∃ E : Edge g y, p.app _ E.edge = (homotopyEdge h k).edge) →
      ∃ (k' : K _⦋0⦌) (e : Edge k k') (g' : Y _⦋0⦌),
        (∃ E : Edge g' y, p.app _ E.edge = (homotopyEdge h k').edge) ∧
          ∀ g ∈ M, ∃ F : Edge g g', p.app _ F.edge = (ι₀ ≫ h).app _ e.edge) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  refine isWeakEquivalence_start_of_eventuallyTrivial hp hx hK fun y hy n k u v hu hv => ?_
  rw [Category.comp_id] at hv
  subst hv
  rw [comp_const] at hu
  have hq := leftFibrations_conePointsBase (h := h) hp (y := y) (by rw [hy, hx])
  have hub : ∀ a, (conePointsBase p h y).app _ (u.app _ a) = k := fun a => by
    rw [← NatTrans.comp_app_apply, hu]
    exact const_app_zero k a
  obtain ⟨k', e, g', ⟨E', hE'⟩, hM⟩ := hc y hy k
    (Set.range fun a => (conePointsStart p h y).app _ (u.app _ a)) (Set.finite_range _) (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨E, hE⟩ := exists_edge_conePoints (u.app _ a)
      exact ⟨E, by rw [hE, hub]⟩)
  obtain ⟨m', hm', hm'g⟩ := exists_conePoints E' hE'
  obtain ⟨U, hU, hU₀⟩ := hq.exists_transport_along u hu e
  refine ⟨k', e, snd _ _ ≫ e.toMap, U, Category.comp_id _, Edge.ι₀_snd_toMap e _,
    by rw [hU, whiskerRight_snd_assoc], hU₀, const m', ?_, ?_⟩
  · rw [comp_const]
    refine (conePoints_hom_ext_of_discrete hd ?_ (hd.hom_ext ?_ fun a => ?_)).symm
    · rw [Category.assoc, hU, Edge.ι₁_snd_toMap, const_comp, hm']
    · rw [Category.assoc, Category.assoc, Category.assoc, conePointsStart_comp, reassoc_of% hU,
        Edge.ι₁_snd_toMap_assoc, const_comp, const_comp]
      exact congrArg const (congrArg ((ι₀ ≫ h).app _) hm').symm
    · obtain ⟨F, hF⟩ := hM _ ⟨a, rfl⟩
      have hst : (ι₀ ≫ U).app _ a = u.app _ a := by rw [hU₀]
      let G := (homotopyEdge U a).map (conePointsStart p h y)
      have key : G.edge = F.edge := by
        refine hd.simplex_ext ?_ ?_
        · rw [hF]
          change (conePointsStart p h y ≫ p).app _ _ = _
          rw [conePointsStart_comp]
          refine congrArg ((ι₀ ≫ h).app _) ?_
          change (U ≫ conePointsBase p h y).app _ _ = _
          rw [hU]
          change e.toMap.app _ (yonedaEquiv (𝟙 Δ[1])) = _
          rw [← yonedaEquiv_comp, Category.id_comp, Edge.toMap, Equiv.apply_symm_apply]
        · rw [vertexOf_zero_one, vertexOf_zero_one, G.src_eq, hst, F.src_eq]
      have h₁ := congrArg (Y.δ 0) key
      rw [G.tgt_eq, F.tgt_eq] at h₁
      refine h₁.trans ?_
      rw [NatTrans.comp_app_apply, const_app_zero, hm'g]
  · rw [const_comp, hm', Edge.ι₁_snd_toMap]

end SSet.Eventual

end
