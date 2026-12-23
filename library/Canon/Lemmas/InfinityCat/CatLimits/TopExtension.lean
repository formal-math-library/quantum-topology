import Canon.Lemmas.InfinityCat.CatLimits.BoundaryValue

/-!
# Extending cones from the boundary of a simplex

A cone over a diagram on `Δ[n]` is given by its values at the top simplex.  A cone on the
boundary with apex `B` and a cone on `Δ[n]` with apex `A`, that agree, extend to a cone on `Δ[n]`
with apex `B` as soon as the forced values at the last vertex extend to all chains of stages.

## Main definitions and results

* `InfinityCat.TopLegs`: the values of a cone at the top simplex.
* `InfinityCat.TopLegs.toCone`: the cone that they give.
* `InfinityCat.ConeData.exists_extension`: the extension.
* `InfinityCat.ConeData.properMap_eq_leg`: the forced values where the two cones agree.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {n : ℕ}

/-- The values of a cone over a diagram on `Δ[n]` at the top simplex. -/
structure TopLegs (p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u})
    (B : SSet.{u}) where
  /-- The value at a chain of stages. -/
  leg (j : Idx.{u} (op ⦋n⦌)) {d : SimplexCategoryᵒᵖ} (v : (BotStages (op ⦋n⦌) j).obj d)
    (t : B.obj d) : ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨j⟩).carrier.obj d
  leg_map (j : Idx.{u} (op ⦋n⦌)) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (v : (BotStages (op ⦋n⦌) j).obj d) (t : B.obj d) :
    leg j ((BotStages (op ⦋n⦌) j).map θ v) (B.map θ t) =
      ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨j⟩).carrier.map θ (leg j v t)
  leg_comp (i j : Idx.{u} (op ⦋n⦌)) {d : SimplexCategoryᵒᵖ}
    (v : (BotStages (op ⦋n⦌) i).obj d) (w : (Chains i j).obj d) (t : B.obj d) :
    leg j (BotStages.comp v w) t =
      CatObj.act (((simplexValue p (topSimplex (op ⦋n⦌))).map ⟨i⟩ ⟨j⟩).app d w) (leg i v t)
  leg_mem_core (j : Idx.{u} (op ⦋n⦌)) {d : SimplexCategoryᵒᵖ}
    (v : (BotStages (op ⦋n⦌) j).obj d) (t : B.obj (op ⦋0⦌)) :
    leg j v (B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op t) ∈
      (core ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨j⟩).carrier).obj d

variable {p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u}} {B : SSet.{u}}

/-- The operator that a simplex of `Δ[n]` is. -/
abbrev simplexOperator {e : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{u}).obj e) : op ⦋n⦌ ⟶ e :=
  (SSet.stdSimplex.objEquiv s).op

theorem map_topSimplex {e : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{u}).obj e) :
    (Δ[n] : SSet.{u}).map (simplexOperator s) (topSimplex (op ⦋n⦌)) = s := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  rfl

theorem simplexValue_obj_top {e : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{u}).obj e)
    (i : Idx.{u} e) :
    (simplexValue p s).obj ⟨i⟩ =
      (simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨idxMap (simplexOperator s) i⟩ := by
  conv_lhs => rw [← map_topSimplex s]
  rw [simplexValue_map]
  rfl

namespace TopLegs

variable (L : TopLegs p B)

theorem leg_congr {j j' : Idx.{u} (op ⦋n⦌)} {d : SimplexCategoryᵒᵖ}
    {v : (BotStages (op ⦋n⦌) j).obj d} {v' : (BotStages (op ⦋n⦌) j').obj d}
    (hv : (⟨j, v⟩ : Σ k : Idx.{u} (op ⦋n⦌), (BotStages (op ⦋n⦌) k).obj d) = ⟨j', v'⟩)
    (t : B.obj d) :
    (⟨_, L.leg j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) = ⟨_, L.leg j' v' t⟩ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hv
  obtain rfl := eq_of_heq h
  rfl

/-- The cone with the given values at the top simplex. -/
noncomputable def toCone : ConeData p B where
  leg {_} s i {_} v t :=
    CatObj.castPt (simplexValue_obj_top s i).symm
      (L.leg _ (BotStages.push (simplexOperator s) v) t)
  leg_map {_} s i {_ _} θ v t := by
    refine CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans ?_)
    rw [BotStages.push_map, L.leg_map]
    exact CatObj.map_congr θ (CatObj.mk_castPt _ _).symm
  leg_comp {_} s i j {d} v w t := by
    refine CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans ?_)
    rw [BotStages.push_comp, L.leg_comp]
    refine CatObj.act_congr ?_ (CatObj.mk_castPt _ _).symm
    refine Eq.trans ?_ (congrArg (fun x => chainValue (simplexValue p x) d ⟨i, j, w⟩)
      (map_topSimplex s))
    exact (simplexValue_sigma_push (simplexOperator s) (topSimplex (op ⦋n⦌)) w).symm
  leg_push {_ _} φ s i {_} v t := by
    refine (CatObj.mk_castPt _ _).trans (Eq.trans ?_ (CatObj.mk_castPt _ _).symm)
    have hop : simplexOperator ((Δ[n] : SSet.{u}).map φ s) = simplexOperator s ≫ φ := by
      apply Quiver.Hom.unop_inj
      ext a
      rfl
    rw [hop]
    exact L.leg_congr (BotStages.sigma_push_push _ φ v) t
  leg_mem_core {_} s i {_} v t :=
    CatObj.mem_core_congr (CatObj.mk_castPt _ _).symm (L.leg_mem_core _ _ t)

end TopLegs

namespace ConeData

open BotStages

/-- The value of a cone on a simplex at a small chain is the forced value of its restriction to
the boundary. -/
theorem bdLeg_shapeMap (N : ConeData p B) {j : Idx.{u} (op ⦋n⦌)} {d : SimplexCategoryᵒᵖ}
    (v : (BotStages (op ⦋n⦌) j).obj d) (hv : Small v) (t : B.obj d) :
    (N.shapeMap ∂Δ[n].ι).bdLeg v hv t = N.leg (topSimplex (op ⦋n⦌)) j v t :=
  CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans
    ((N.leg_congr (bdSimplex_val _ (not_surjective_supportRetraction hv)) rfl t).trans
      (N.leg_map_eq _ _ v (supportRetraction_fix v) t)))

variable {A : SSet.{u}} (f : A ⟶ B) (M : ConeData (bdDiagram p) B) (N : ConeData p A)
  (h : M.comap f = N.shapeMap ∂Δ[n].ι)

include h in
/-- Where a cone on the boundary agrees with a cone on the simplex, its forced values are the
values of the latter. -/
theorem properMap_eq_leg {d : SimplexCategoryᵒᵖ} (x : (proper n : SSet.{u}).obj d) (t : A.obj d) :
    M.properMap.app d (x, f.app d t) = N.leg (topSimplex (op ⦋n⦌)) (lastIdx n) x.1 t := by
  obtain ⟨v, hv⟩ := x
  have hbd : ∀ (j : Idx.{u} (op ⦋n⦌)) (a : (BotStages (op ⦋n⦌) j).obj d) (ha : Small a),
      M.bdLeg a ha (f.app d t) = N.leg (topSimplex (op ⦋n⦌)) j a t := by
    intro j a ha
    refine (M.bdLeg_comap f a ha t).symm.trans ?_
    rw [h]
    exact bdLeg_shapeMap N a ha t
  rcases hv with hs | ⟨c, hc, hcv⟩
  · exact (M.properMap_small _ hs _).trans (hbd _ _ hs)
  · refine (M.properValue_through (Or.inr ⟨c, hc, hcv⟩) hc hcv _).trans ?_
    unfold throughValue
    rw [hbd, ← N.leg_comp, comp_cutLeft_cutRight]

variable (g : BotStages (op ⦋n⦌) (lastIdx n) ⊗ B ⟶
    ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨lastIdx n⟩).carrier)

include h in
/-- A cone on the boundary and a cone on the simplex with a smaller apex that agree extend to
the simplex as soon as the forced values at the last vertex extend, with invertible edges at
every vertex of the apex. -/
theorem exists_extension (hg₁ : ((proper n).ι ▷ B) ≫ g = M.properMap)
    (hg₂ : ∀ (d : SimplexCategoryᵒᵖ) (v : (BotStages (op ⦋n⦌) (lastIdx n)).obj d) (t : A.obj d),
      g.app d (v, f.app d t) = N.leg (topSimplex (op ⦋n⦌)) (lastIdx n) v t)
    (hg₃ : ∀ (d : SimplexCategoryᵒᵖ) (v : (BotStages (op ⦋n⦌) (lastIdx n)).obj d)
      (t : B.obj (op ⦋0⦌)),
      g.app d (v, B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op t) ∈
        (core ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨lastIdx n⟩).carrier).obj d) :
    ∃ L : ConeData p B, L.shapeMap ∂Δ[n].ι = M ∧ L.comap f = N ∧
      ∀ (d : SimplexCategoryᵒᵖ) (v : (BotStages (op ⦋n⦌) (lastIdx n)).obj d) (t : B.obj d),
        L.leg (topSimplex (op ⦋n⦌)) (lastIdx n) v t = g.app d (v, t) := by
  classical
  have hproper : ∀ (d : SimplexCategoryᵒᵖ) (x : (proper n : SSet.{u}).obj d) (t : B.obj d),
      g.app d (x.1, t) = M.properMap.app d (x, t) := fun d x t =>
    congrArg (fun φ : (proper n : SSet.{u}) ⊗ B ⟶ _ => φ.app d (x, t)) hg₁
  let leg (j : Idx.{u} (op ⦋n⦌)) {d : SimplexCategoryᵒᵖ} (v : (BotStages (op ⦋n⦌) j).obj d)
      (t : B.obj d) : ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨j⟩).carrier.obj d :=
    if hj : j = lastIdx n then hj ▸ g.app d ((hj ▸ v : (BotStages _ (lastIdx n)).obj d), t)
    else M.bdLeg v (small_of_ne_last v hj) t
  have hlast : ∀ {d : SimplexCategoryᵒᵖ} (v : (BotStages (op ⦋n⦌) (lastIdx n)).obj d)
      (t : B.obj d), leg (lastIdx n) v t = g.app d (v, t) := fun v t => dif_pos rfl
  have hne : ∀ {j : Idx.{u} (op ⦋n⦌)} {d : SimplexCategoryᵒᵖ}
      (v : (BotStages (op ⦋n⦌) j).obj d) (t : B.obj d) (hj : j ≠ lastIdx n),
      leg j v t = M.bdLeg v (small_of_ne_last v hj) t := fun v t hj => dif_neg hj
  have hsmall : ∀ {j : Idx.{u} (op ⦋n⦌)} {d : SimplexCategoryᵒᵖ}
      (v : (BotStages (op ⦋n⦌) j).obj d) (t : B.obj d) (hv : Small v),
      leg j v t = M.bdLeg v hv t := fun {j} {d} v t hv => by
    by_cases hj : j = lastIdx n
    · subst hj
      rw [hlast, hproper d ⟨v, Or.inl hv⟩ t]
      exact M.properMap_small _ hv t
    · exact hne v t hj
  let T : TopLegs p B :=
    { leg := leg
      leg_map := fun j d d' θ v t => by
        by_cases hj : j = lastIdx n
        · subst hj
          rw [hlast, hlast]
          exact NatTrans.naturality_apply g θ
            (show (BotStages (op ⦋n⦌) (lastIdx n) ⊗ B : SSet.{u}).obj d from (v, t))
        · rw [hne _ _ hj, hne _ _ hj, M.bdLeg_map θ v]
      leg_comp := fun i j d v w t => by
        by_cases hj : j = lastIdx n
        · subst hj
          by_cases hi : i = lastIdx n
          · subst hi
            rw [Chains.eq_id w, map_app_chainsId, CatObj.act_sId]
            congr 1
            refine BotStages.ext (fun _ => rfl) fun k => ?_
            refine Set.union_eq_self_of_subset_right ?_
            rintro _ ⟨x, rfl, rfl⟩
            exact (v.obj k).path.right
          · rw [hlast, hne v t hi, hproper d ⟨comp v w, comp_mem_proper hi v w⟩ t]
            exact M.properMap_comp hi v w t
        · have hi : i ≠ lastIdx n := fun hi => hj (le_antisymm (ULift.up_le.2 (Fin.le_last _))
            (hi ▸ Chains.le_of_chain w))
          rw [hne _ _ hj, hne v t hi]
          exact M.bdLeg_comp v w _ _ t
      leg_mem_core := fun j d v t => by
        by_cases hj : j = lastIdx n
        · subst hj
          rw [hlast]
          exact hg₃ d v t
        · rw [hne _ _ hj]
          exact M.bdLeg_mem_core _ _ t }
  refine ⟨T.toCone, ConeData.ext ?_, ConeData.ext ?_, fun d v t => ?_⟩
  · funext e s i d v t
    refine CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans ?_)
    have hφ : ¬Function.Surjective (idxMap.{u} (simplexOperator s.1)) := fun hs =>
      s.2 fun x => let ⟨a, ha⟩ := hs ⟨x⟩; ⟨a.down, congrArg ULift.down ha⟩
    have hv : Small (BotStages.push (simplexOperator s.1) v) := by
      rw [Function.Surjective, not_forall] at hφ
      obtain ⟨c, hc⟩ := hφ
      exact ⟨c, fun hc' => hc (let ⟨x, _, hx⟩ := support_push_subset _ v hc'; ⟨x, hx⟩)⟩
    refine (congrArg (fun x => (⟨_, x⟩ : Σ X : CatObj.{u}, X.carrier.obj d))
      (hsmall _ t hv)).trans
      ((M.sigma_leg_eq_bdLeg _ hφ v hv t).symm.trans ?_)
    exact M.leg_congr (Subtype.ext (bdSimplex_val _ hφ |>.trans (map_topSimplex s.1))) rfl t
  · funext e s i d v t
    refine CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans ?_)
    refine Eq.trans ?_ (((N.leg_push (simplexOperator s) (topSimplex (op ⦋n⦌)) i v t).symm).trans
      (N.leg_congr (map_topSimplex s) rfl t))
    refine congrArg (fun x => (⟨_, x⟩ : Σ X : CatObj.{u}, X.carrier.obj d)) ?_
    by_cases hj : idxMap (simplexOperator s) i = lastIdx n
    · have key : ∀ (j : Idx.{u} (op ⦋n⦌)) (v' : (BotStages (op ⦋n⦌) j).obj d),
          j = lastIdx n → leg j v' (f.app d t) = N.leg (topSimplex (op ⦋n⦌)) j v' t := by
        rintro j v' rfl
        rw [hlast]
        exact hg₂ d v' t
      exact key _ _ hj
    · refine (hne _ _ hj).trans ?_
      rw [← M.bdLeg_comap f, h]
      exact bdLeg_shapeMap N _ _ t
  · refine CatObj.eq_of_sigma_eq (Eq.trans ?_
      (congrArg (fun x => (⟨_, x⟩ : Σ X : CatObj.{u}, X.carrier.obj d)) (hlast v t)))
    exact (CatObj.mk_castPt
      (simplexValue_obj_top (topSimplex (op ⦋n⦌)) (lastIdx n)).symm _).trans
      (T.leg_congr (sigma_push_eq (simplexOperator (topSimplex (op ⦋n⦌))) v fun x _ => rfl) t)

end ConeData

end InfinityCat
