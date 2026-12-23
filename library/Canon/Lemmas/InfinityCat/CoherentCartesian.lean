import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.InfinityCat.CoherentOpposite

/-!
# Cartesian edges of coherent nerves

Let `G` be a simplicial functor with Kan fibrations on mapping objects and `e : X ⟶ Y` a morphism
such that maps into the mapping objects out of `Y` lift, relative to simplicial subsets, along
composition with `e` over `G`.  Then a horn of the coherent nerve at its first vertex with first
edge `e` fills over the coherent nerve of the target of `G`; dually, when composition with `e`
from the left has this lifting property, the edge of `e` is Cartesian.

See more: Lurie, *Higher topos theory*, 2.4.1.10.

## Main results

* `CoherentNerve.IsLiftingCoCartesianRel`: the lifting property.
* `CoherentNerve.HornDiagram.exists_diagramOver_of_lifting`.
* `CoherentNerve.isCartesianEdge_mapOfEnriched`.
-/

universe w v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite SSet
  HomotopicalAlgebra SSet.modelCategoryQuillen OrderDual

namespace CoherentNerve

section Diagrams

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- Composition with `e : X ⟶ Y` *has the relative lifting property* over the simplicial functor
`G`: for every object `Z`, a map to the mapping object from `Y` to `Z` given on a simplicial
subset extends over a map `g` to the mapping object from `G Y` to `G Z` to one whose composite
with `e` is a given map `x` lying over the composite of `G e` and `g`. -/
def IsLiftingCoCartesianRel {X Y : C} (e : X ⟶ Y) : Prop :=
  ∀ (Z : C) (K : SSet.{v}) (S : K.Subcomplex) (y₀ : (S : SSet.{v}) ⟶ sHom Y Z)
    (x : K ⟶ sHom X Z) (g : K ⟶ sHom (G.obj Y) (G.obj Z)),
    y₀ ≫ G.map Y Z = S.ι ≫ g →
    (∀ (d : SimplexCategoryᵒᵖ) (s : (S : SSet.{v}).obj d),
      sComp (constSimplex e d) (y₀.app d s) = x.app d s.1) →
    (∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d),
      (G.map X Z).app d (x.app d k) =
        sComp (constSimplex ((underlying G).map e) d) (g.app d k)) →
    ∃ y : K ⟶ sHom Y Z, S.ι ≫ y = y₀ ∧ y ≫ G.map Y Z = g ∧
      ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d),
        sComp (constSimplex e d) (y.app d k) = x.app d k

variable {J : Type v} [LinearOrder J]

/-- Let `J` have least element `z`, covered by `o`, and greatest element `t > o`, and let a
partial diagram on the chains that avoid some element other than `z` lie over a coherent
diagram `T`.  If the map of mapping objects from `obj z` to `obj t` is a Kan fibration and
composition with the morphism from `z` to `o` has the relative lifting property, the partial
diagram extends over `T`. -/
theorem HornDiagram.exists_diagramOver_of_lifting {z o t : J} (hz : ∀ x, z ≤ x) (hzo : z < o)
    (hcov : ∀ x, z < x → o ≤ x) (hot : o < t) (ht : ∀ x, x ≤ t) {obj : J → C}
    (P : HornDiagram z obj) (T : Diagram fun a => G.obj (obj a))
    (hPT : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c a b).obj d),
      (G.map (obj a) (obj b)).app d (P.app a b d s c hc h) = T.app a b d s)
    [Fibration (G.map (obj z) (obj t))]
    (he : IsLiftingCoCartesianRel G ((homEquiv' (obj z) (obj o)).symm
      (P.app z o (op ⦋0⦌) (Chains.edge z o hzo.le _) t (hzo.trans hot).ne'
        (Chains.mem_avoid_of_lt hot _)))) :
    ∃ F : Diagram obj, F.Extends P ∧
      ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
        (G.map (obj a) (obj b)).app d (F.app a b d s) = T.app a b d s := by
  have htz : t ≠ z := (hzo.trans hot).ne'
  have hoz : o ≠ z := hzo.ne'
  obtain ⟨φ₀, hφ₀a', hφ₀c', hφ₀T⟩ := P.exists_mapOver G hoz htz hzo.le T hPT (Chains.box z o t)
    (fun d s hs => hs.imp (fun ⟨c, hc, _, h⟩ => ⟨c, hc.ne', h⟩) _root_.id)
    (fun g τ => Chains.exists_lift_of_box hzo hot _ g τ)
  have hφ₀a : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c z t).obj d), φ₀.app d s = P.app z t d s c hc h := fun d s c hc h =>
    hφ₀a' d s c hc h (Or.inl ⟨c, lt_of_le_of_ne (hz c) hc.symm,
      lt_of_le_of_ne (ht c) (Chains.ne_of_mem_avoid h).2.symm, h⟩)
  have hφ₀c : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t)
      (s : (Chains z e).obj d) (u : (Chains e t).obj d), φ₀.app d (Chains.comp s u) =
        sComp (P.app z e d s t htz (Chains.mem_avoid_of_lt het _))
          (P.app e t d u o hoz (Chains.mem_avoid_of_gt hoe _)) := fun d e hoe het s u =>
    hφ₀c' d e hoe het s u (Or.inr ⟨e, hoe, het, Chains.comp_mem_through s u⟩)
  set ε := (homEquiv' (obj z) (obj o)).symm (P.app z o (op ⦋0⦌) (Chains.edge z o hzo.le _) t htz
    (Chains.mem_avoid_of_lt hot _))
  have hE : ∀ d : SimplexCategoryᵒᵖ, constSimplex ε d =
      P.app z o d (Chains.edge z o hzo.le d) t htz (Chains.mem_avoid_of_lt hot _) := by
    intro d
    unfold constSimplex
    rw [Equiv.apply_symm_apply]
    exact (P.app_map z o _ _ t htz _).symm
  -- the values on the faces of the cube of chains from `o` to `t`
  let S := Chains.sideFaces o o o t
  obtain ⟨y₀, hy₀a, hy₀c⟩ := P.exists_boxMap (z := o) hoz htz le_rfl S fun d s hs =>
    hs.imp (fun ⟨c, hc, _, _, h⟩ => ⟨c, (hzo.trans hc).ne', h⟩)
      fun ⟨c, hc, hct, _, h⟩ => ⟨c, hc, hct, h⟩
  let x : Chains o t ⟶ sHom (obj z) (obj t) :=
    { app := fun d => ↾fun u => φ₀.app d (Chains.comp (Chains.edge z o hzo.le d) u)
      naturality := fun d d' θ => by
        ext u
        exact NatTrans.naturality_apply φ₀ θ (Chains.comp (Chains.edge z o hzo.le d) u) }
  let τ : Chains o t ⟶ sHom (G.obj (obj o)) (G.obj (obj t)) :=
    { app := fun d => ↾(T.app o t d)
      naturality := fun d d' θ => by
        ext u
        exact T.app_map o t θ u }
  obtain ⟨φ₁, hS, hφ₁T, hφ₁x⟩ := he (obj t) (Chains o t) S y₀ x τ (by
    ext d ⟨s, hs⟩
    change (G.map _ _).app d (y₀.app d ⟨s, hs⟩) = T.app o t d s
    rcases id hs with ⟨c, hc, _, _, h⟩ | ⟨e, hoe, het, _, he'⟩
    · rw [hy₀a d s hs c (hzo.trans hc).ne' h, hPT]
    · rw [hy₀c d s hs e hoe het he']
      unfold throughApp
      rw [map_app_sComp, hPT, hPT, ← T.app_comp, Chains.comp_cutLeft_cutRight _ _ s he'])
    (by
      rintro d ⟨s, hs⟩
      change sComp (constSimplex ε d) (y₀.app d ⟨s, hs⟩) = φ₀.app d (Chains.comp _ s)
      rcases id hs with ⟨c, hc, _, _, h⟩ | ⟨e, hoe, het, _, he'⟩
      · have hedge : Chains.edge z o hzo.le d ∈ (Chains.avoid c z o).obj d :=
          fun i hi => hi.elim (hzo.trans hc).ne' hc.ne'
        rw [hy₀a d s hs c (hzo.trans hc).ne' h, hE,
          hφ₀a d _ c (hzo.trans hc).ne' (Chains.comp_mem_avoid hedge h)]
        exact (P.app_comp' _ _ c t c _ htz _ _ _ _).symm
      · obtain ⟨s₁, s₂, rfl⟩ : ∃ (s₁ : (Chains o e).obj d) (s₂ : (Chains e t).obj d),
            Chains.comp s₁ s₂ = s :=
          ⟨_, _, Chains.comp_cutLeft_cutRight hoe.le het.le s he'⟩
        rw [hy₀c d _ hs e hoe het he', throughApp_comp, hE, ← sComp_assoc, ← Chains.comp_assoc,
          hφ₀c d e hoe het, ← P.app_comp' (Chains.edge z o hzo.le d) s₁ t t t htz htz htz
            (Chains.mem_avoid_of_lt het _) _ _])
    (fun d u => by
      change (G.map _ _).app d (φ₀.app d (Chains.comp _ u)) = sComp _ (T.app o t d u)
      rw [hφ₀T, T.app_comp, ← map_app_constSimplex, hE, hPT])
  have hS' : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains o t).obj d) (hs : s ∈ S.obj d),
      φ₁.app d s = y₀.app d ⟨s, hs⟩ := fun d s hs => by
    rw [← hS]
    rfl
  obtain ⟨F, hF, hF₀, hF₁⟩ := P.exists_diagram_with_maps hz hzo hcov hot ht φ₀ φ₁ hφ₀a hφ₀c
    (fun d u => by rw [← hE]; exact hφ₁x d u)
    (fun d s c hc h => by
      have hoc : o < c := lt_of_le_of_ne (hcov c (lt_of_le_of_ne (hz c) hc.symm))
        (Chains.ne_of_mem_avoid h).1
      have hs : s ∈ S.obj d := Or.inl ⟨c, hoc,
        lt_of_le_of_ne (ht c) (Chains.ne_of_mem_avoid h).2.symm, hoc.ne', h⟩
      rw [hS' d s hs, hy₀a d s hs c hc h])
    (fun d e hoe het s u => by
      have hs : Chains.comp s u ∈ S.obj d :=
        Or.inr ⟨e, hoe, het, hoe.ne', Chains.comp_mem_through s u⟩
      rw [hS' d _ hs, hy₀c d _ hs e hoe het (Chains.comp_mem_through s u), throughApp_comp])
  refine ⟨F, hF, fun a b d s => ?_⟩
  rcases eq_or_ne b t with hb | hb
  swap
  · rw [hF a b d s t htz (Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb) s), hPT]
  subst b
  rcases eq_or_lt_of_le (hz a) with rfl | ha
  · rw [hF₀, hφ₀T]
  rcases eq_or_lt_of_le (hcov a ha) with rfl | ha
  · rw [hF₁]
    exact congrArg (fun ψ => ψ.app d s) hφ₁T
  · rw [hF a t d s o hoz (Chains.mem_avoid_of_gt ha s), hPT]

end Diagrams

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

/-- The value of the partial diagram of a horn on the path from `i` to `j` is the edge from `i`
to `j` of the horn. -/
theorem HornDiagram.sigma_ofHorn_edge {n : ℕ} {k : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C) (i j : Fin (n + 3)) (hij : i ≤ j)
    (c : ULift.{v} (Fin (n + 3))) (hc : c ≠ ULift.up k)
    (h : Chains.edge (ULift.up i) (ULift.up j) hij (op ⦋0⦌) ∈
      (Chains.avoid c (ULift.up i) (ULift.up j)).obj (op ⦋0⦌))
    (e : (Λ[n + 2, k] : SSet.{max u v}) _⦋1⦌)
    (he : e.1 = stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j hij)) :
    (⟨hornObj σ₀ (ULift.up i), hornObj σ₀ (ULift.up j), (homEquiv' _ _).symm
        ((HornDiagram.ofHorn σ₀).app _ _ (op ⦋0⦌)
          (Chains.edge (ULift.up i) (ULift.up j) hij (op ⦋0⦌)) c hc h)⟩ : Σ X Y : C, X ⟶ Y) =
      ⟨_, _, (underlying (show EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin 2))) C from σ₀.app _ e)).map
          (edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))⟩ := by
  have hc' : c.down ≠ k := fun h0 => hc (ULift.ext _ _ h0)
  have hne : ∀ l, (SimplexCategory.mkOfLe i j hij).toOrderHom l ≠ c.down := fun l => by
    fin_cases l
    · exact fun hl => (Chains.ne_of_mem_avoid h).1 (ULift.ext _ _ hl)
    · exact fun hl => (Chains.ne_of_mem_avoid h).2 (ULift.ext _ _ hl)
  obtain rfl : e = hornSimplex k (SimplexCategory.mkOfLe i j hij) c.down hc' hne := Subtype.ext he
  rw [← map_hornCollapse σ₀ c.down hc' _ hne]
  refine Eq.trans ?_ (sigma_underlying_map_mkOfLe (hornCollapse σ₀ c.down hc') i j hij hij).symm
  exact congrArg (fun p : Σ X Y : C, (sHom X Y).obj (op ⦋0⦌) =>
    (⟨p.1, p.2.1, (homEquiv' p.1 p.2.1).symm p.2.2⟩ : Σ X Y : C, X ⟶ Y)) (mk_sCast _ _ _)

variable (G : EnrichedFunctor SSet.{v} C D)

/-- A morphism composition with which, from the left, has the relative lifting property gives a
Cartesian edge of the map of coherent nerves of a simplicial functor with Kan fibrations on
mapping objects. -/
theorem isCartesianEdge_mapOfEnriched (hG : ∀ X Y : C, Fibration (G.map X Y)) {X Y : C}
    (e : X ⟶ Y) (he : IsLiftingCoCartesianRel (oppositeFunctor G) e.op) :
    SSet.IsCartesianEdge (mapOfEnriched G)
      ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) := by
  intro n σ₀ τ hedge sq
  let P := HornDiagram.ofHorn σ₀
  let p : ULift.{v} (Fin (n + 3)) := ULift.up (Fin.last (n + 1)).castSucc
  let l : ULift.{v} (Fin (n + 3)) := ULift.up (Fin.last (n + 2))
  have hpl : p < l := Fin.castSucc_lt_last _
  have h0p : (ULift.up 0 : ULift.{v} (Fin (n + 3))) < p := by
    change (0 : Fin (n + 3)) < (Fin.last (n + 1)).castSucc
    rw [Fin.lt_def]
    simp
  have hmem : Chains.edge p l hpl.le (op ⦋0⦌) ∈
      (Chains.avoid (ULift.up 0) p l).obj (op ⦋0⦌) := Chains.mem_avoid_of_gt h0p _
  have key := HornDiagram.sigma_ofHorn_edge σ₀ p.down l.down hpl.le (ULift.up 0)
    (h0p.trans hpl).ne hmem (horn.edge (n + 2) (Fin.last (n + 2)) p.down l.down hpl.le (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      exact Finset.card_le_two.trans (by omega)))
    (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun l => by fin_cases l <;> rfl))))
  rw [hedge] at key
  have key' := key.trans (congrArg (fun f : X ⟶ Y => (⟨X, Y, f⟩ : Σ X Y : C, X ⟶ Y))
    (underlying_ofOrderFunctor_map_edgePath _ _ _ _))
  have hrel : ∀ t : Σ X Y : C, X ⟶ Y, t = ⟨X, Y, e⟩ →
      IsLiftingCoCartesianRel (oppositeFunctor G) t.2.2.op := by
    rintro t rfl
    exact he
  have hfib : Fibration ((oppositeFunctor G).map (op (hornObj σ₀ (ofDual (toDual l))))
      (op (hornObj σ₀ (ofDual (toDual (ULift.up 0)))))) := hG _ _
  obtain ⟨F, hF, hFT⟩ := P.opposite.exists_diagramOver_of_lifting (oppositeFunctor G)
    (z := toDual l) (o := toDual p) (t := toDual (ULift.up 0))
    (fun x => Fin.le_last (ofDual x).down) hpl
    (fun x hx => Fin.le_castSucc_iff.2 (by
      rw [Fin.succ_last]
      exact hx))
    h0p (fun x => Fin.zero_le (ofDual x).down) (Diagram.ofBase G σ₀ τ sq.w).opposite
    (fun a b d s c hc h => map_app_ofHorn G σ₀ τ sq.w _ _ d (Chains.unrev s) _ hc h)
    (by
      refine cast ?_ (hrel _ key')
      refine congrArg (IsLiftingCoCartesianRel (oppositeFunctor G)) (congrArg Quiver.Hom.op ?_)
      exact congrArg (homEquiv' _ _).symm
        (P.app_congr' (Chains.unrev_edge (a := toDual l) (b := toDual p) hpl.le _).symm (ULift.up 0) (ULift.up 0)
          (h0p.trans hpl).ne (h0p.trans hpl).ne hmem (Chains.mem_avoid_of_gt h0p _)))
  obtain ⟨σ, h₁, h₂⟩ := exists_fill_of_diagramOver G σ₀ τ sq.w F.unopposite hF.unopposite
    fun a b d s => (hFT _ _ d (Chains.rev s)).trans
      (congrArg ((Diagram.ofBase G σ₀ τ sq.w).app a b d) (Chains.unrev_rev s))
  exact ⟨⟨{ l := σ, fac_left := h₁, fac_right := h₂ }⟩⟩

end CoherentNerve
