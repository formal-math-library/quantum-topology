import Canon.Lemmas.InfinityCat.CatLimits.LegCongr
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# The values on a simplex forced by a cone on its boundary

A cone over the restriction of a diagram on `Δ[n]` to the boundary determines the value at
every chain of stages of the simplex that does not meet all of its vertices.

## Main definitions and results

* `InfinityCat.supportRetraction`: the operator that retracts a simplex to the support of a
  chain of stages.
* `InfinityCat.ConeData.bdLeg`: the forced value.
* `InfinityCat.ConeData.bdLeg_map`, `InfinityCat.ConeData.bdLeg_comp`,
  `InfinityCat.ConeData.bdLeg_mem_core`: it has the properties of a cone.
* `InfinityCat.ConeData.sigma_leg_eq_bdLeg`: all values of the cone on the boundary are forced
  values.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

section Retraction

variable {e : SimplexCategoryᵒᵖ} {j : Idx.{u} e} {d : SimplexCategoryᵒᵖ}

open scoped Classical in
/-- The elements of `Fin` outside the support of a chain of stages. -/
noncomputable def outside (v : (BotStages e j).obj d) : Finset (Fin (e.unop.len + 1)) :=
  Finset.univ.filter fun x => (⟨x⟩ : Idx.{u} e) ∉ BotStages.support v

theorem notMem_outside (v : (BotStages e j).obj d) : j.down ∉ outside v := by
  simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  exact BotStages.mem_support_self v

/-- The operator that retracts a simplex to the support of a chain of stages. -/
noncomputable def supportRetraction (v : (BotStages e j).obj d) : e ⟶ e :=
  Quiver.Hom.op (X := e.unop) (Y := e.unop)
    (SimplexCategory.Hom.mk (skipTo j.down (outside v) (notMem_outside v)))

theorem supportRetraction_fix (v : (BotStages e j).obj d) :
    ∀ x ∈ BotStages.support v, idxMap (supportRetraction v) x = x := fun x hx =>
  ULift.ext _ _ (skipTo_of_notMem j.down (outside v) (notMem_outside v) (by
    simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact hx))

theorem supportRetraction_mem (v : (BotStages e j).obj d) (x : Idx.{u} e) :
    idxMap (supportRetraction v) x ∈ BotStages.support v := by
  have h := skipTo_notMem j.down (outside v) (notMem_outside v) x.down
  simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
  exact h

end Retraction

/-- A chain of stages is small when it does not meet all vertices. -/
def BotStages.Small {e : SimplexCategoryᵒᵖ} {j : Idx.{u} e} {d : SimplexCategoryᵒᵖ}
    (v : (BotStages e j).obj d) : Prop :=
  ∃ c : Idx.{u} e, c ∉ BotStages.support v

variable {n : ℕ} {p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u}}

/-- The restriction of a diagram on a simplex to the boundary. -/
noncomputable abbrev bdDiagram (p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj (∂Δ[n] : SSet.{u}) ⟶ CatInfty.{u} :=
  SSet.uliftFunctor.{u + 1, u}.map ∂Δ[n].ι ≫ p

/-- The simplex of the boundary given by an operator that omits a vertex. -/
def bdSimplex {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) : (∂Δ[n] : SSet.{u}).obj m :=
  ⟨SSet.stdSimplex.objEquiv.symm φ.unop,
    fun hs => h fun x => let ⟨a, ha⟩ := hs x.down; ⟨⟨a⟩, ULift.ext _ _ ha⟩⟩

theorem bdSimplex_val {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) :
    (bdSimplex φ h).1 = (Δ[n] : SSet.{u}).map φ (topSimplex (op ⦋n⦌)) := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  rfl

theorem bdSimplex_fix {φ ρ : op ⦋n⦌ ⟶ op ⦋n⦌} (h : ¬Function.Surjective (idxMap.{u} φ))
    (h' : ¬Function.Surjective (idxMap.{u} ρ)) (hφ : ∀ x, idxMap.{u} φ (idxMap ρ x) = idxMap ρ x) :
    (∂Δ[n] : SSet.{u}).map ρ (bdSimplex φ h) = bdSimplex ρ h' := by
  refine Subtype.ext ?_
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  exact congrArg (fun z : Idx.{u} (op ⦋n⦌) => (z.down : ℕ)) (hφ ⟨i⟩)

variable {B : SSet.{u}} {j : Idx.{u} (op ⦋n⦌)} {d : SimplexCategoryᵒᵖ}

theorem not_surjective_supportRetraction {v : (BotStages (op ⦋n⦌) j).obj d}
    (hv : BotStages.Small v) : ¬Function.Surjective (idxMap.{u} (supportRetraction v)) := fun hs => by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨x, hx⟩ := hs c
  exact hc (hx ▸ supportRetraction_mem v x)

/-- The diagram at a simplex of the boundary has at a vertex the value at the image vertex of
the top simplex. -/
theorem bdDiagram_obj {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) (i : Idx.{u} m) :
    (simplexValue (bdDiagram p) (bdSimplex φ h)).obj ⟨i⟩ =
      (simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨idxMap φ i⟩ := by
  change (simplexValue p (bdSimplex φ h).1).obj ⟨i⟩ = _
  rw [bdSimplex_val, simplexValue_map]
  rfl

/-- The diagram at a simplex of the boundary has the values of the top simplex at the image
chains. -/
theorem bdDiagram_chainValue {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) {i k : Idx.{u} m} (w : (Chains i k).obj d) :
    chainValue (simplexValue (bdDiagram p) (bdSimplex φ h)) d ⟨i, k, w⟩ =
      chainValue (simplexValue p (topSimplex (op ⦋n⦌))) d
        ⟨idxMap φ i, idxMap φ k, Chains.push (idxMap φ) w⟩ := by
  refine Eq.trans ?_ (simplexValue_sigma_push φ (topSimplex (op ⦋n⦌)) w)
  rw [← bdSimplex_val φ h]
  rfl

namespace ConeData

variable (M : ConeData (bdDiagram p) B)

/-- The value at a small chain of stages forced by a cone on the boundary. -/
noncomputable def bdLeg (v : (BotStages (op ⦋n⦌) j).obj d) (hv : BotStages.Small v)
    (t : B.obj d) : ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨j⟩).carrier.obj d :=
  CatObj.castPt
    ((bdDiagram_obj _ (not_surjective_supportRetraction hv) j).trans
      (congrArg (fun x => (simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨x⟩)
        (supportRetraction_fix v j (BotStages.mem_support_self v))))
    (M.leg (bdSimplex (supportRetraction v) (not_surjective_supportRetraction hv)) j v t)

/-- The forced value is the value at every simplex of the boundary given by an operator that
fixes the support. -/
theorem sigma_bdLeg (v : (BotStages (op ⦋n⦌) j).obj d) (hv : BotStages.Small v) (t : B.obj d)
    (φ : op ⦋n⦌ ⟶ op ⦋n⦌) (h : ¬Function.Surjective (idxMap.{u} φ))
    (hφ : ∀ x ∈ BotStages.support v, idxMap φ x = x) :
    (⟨_, M.leg (bdSimplex φ h) j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, M.bdLeg v hv t⟩ := by
  have hρ := not_surjective_supportRetraction hv
  refine Eq.trans (M.leg_eq_of_map_eq (supportRetraction v) ?_ v (supportRetraction_fix v) t)
    (CatObj.mk_castPt _ _).symm
  exact (bdSimplex_fix h hρ fun x => hφ _ (supportRetraction_mem v x)).trans
    (bdSimplex_fix hρ hρ fun x => supportRetraction_fix v _ (supportRetraction_mem v x)).symm

/-- The forced values commute with the simplicial operators. -/
theorem bdLeg_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (v : (BotStages (op ⦋n⦌) j).obj d)
    (hv : BotStages.Small v) (hv' : BotStages.Small ((BotStages (op ⦋n⦌) j).map θ v))
    (t : B.obj d) :
    M.bdLeg ((BotStages (op ⦋n⦌) j).map θ v) hv' (B.map θ t) =
      ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨j⟩).carrier.map θ (M.bdLeg v hv t) := by
  refine CatObj.eq_of_sigma_eq ((M.sigma_bdLeg _ hv' _ (supportRetraction v)
    (not_surjective_supportRetraction hv)
    fun x hx => supportRetraction_fix v x (BotStages.support_map_subset θ v hx)).symm.trans ?_)
  rw [M.leg_map]
  exact CatObj.map_congr θ (M.sigma_bdLeg v hv t _ _ (supportRetraction_fix v))

/-- The forced values are compatible with extension by chains of paths. -/
theorem bdLeg_comp {i : Idx.{u} (op ⦋n⦌)} (v : (BotStages (op ⦋n⦌) i).obj d)
    (w : (Chains i j).obj d) (hv : BotStages.Small v)
    (hvw : BotStages.Small (BotStages.comp v w)) (t : B.obj d) :
    M.bdLeg (BotStages.comp v w) hvw t =
      CatObj.act (((simplexValue p (topSimplex (op ⦋n⦌))).map ⟨i⟩ ⟨j⟩).app d w)
        (M.bdLeg v hv t) := by
  refine CatObj.eq_of_sigma_eq ((M.sigma_bdLeg _ hvw t _ (not_surjective_supportRetraction hvw)
    (supportRetraction_fix _)).symm.trans ?_)
  rw [M.leg_comp]
  refine CatObj.act_congr ?_ (M.sigma_bdLeg v hv t _ _ fun x hx =>
    supportRetraction_fix _ x (BotStages.support_subset_support_comp v w hx))
  refine (bdDiagram_chainValue _ (not_surjective_supportRetraction hvw) w).trans ?_
  exact congrArg (chainValue (simplexValue p (topSimplex (op ⦋n⦌))) d)
    (Chains.sigma_push_eq (idxMap (supportRetraction (BotStages.comp v w))) w fun _ x hx =>
      supportRetraction_fix _ x (BotStages.mem_support_comp_right v w hx))

/-- The forced values at a vertex of the apex are invertible. -/
theorem bdLeg_mem_core (v : (BotStages (op ⦋n⦌) j).obj d) (hv : BotStages.Small v)
    (t : B.obj (op ⦋0⦌)) :
    M.bdLeg v hv (B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op t) ∈
      (core ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨j⟩).carrier).obj d :=
  CatObj.mem_core_congr (CatObj.mk_castPt _ _).symm (M.leg_mem_core _ _ _ _)

/-- The forced values commute with composition of cones. -/
theorem bdLeg_comap {B' : SSet.{u}} (f : B' ⟶ B) (v : (BotStages (op ⦋n⦌) j).obj d)
    (hv : BotStages.Small v) (t : B'.obj d) :
    (M.comap f).bdLeg v hv t = M.bdLeg v hv (f.app d t) :=
  rfl

/-- Every value of a cone on the boundary is the forced value at the image chain. -/
theorem sigma_leg_eq_bdLeg {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) {i : Idx.{u} m} (v : (BotStages m i).obj d)
    (hv : BotStages.Small (BotStages.push φ v)) (t : B.obj d) :
    (⟨_, M.leg (bdSimplex φ h) i v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, M.bdLeg (BotStages.push φ v) hv t⟩ := by
  let ρ := supportRetraction (BotStages.push φ v)
  have hρ := not_surjective_supportRetraction hv
  have hθ : (∂Δ[n] : SSet.{u}).map (supportRetraction v)
      ((∂Δ[n] : SSet.{u}).map φ (bdSimplex ρ hρ)) =
      (∂Δ[n] : SSet.{u}).map (supportRetraction v) (bdSimplex φ h) := by
    refine Subtype.ext ?_
    apply SSet.stdSimplex.objEquiv.injective
    ext a
    exact congrArg (fun z : Idx.{u} (op ⦋n⦌) => (z.down : ℕ))
      (supportRetraction_fix (BotStages.push φ v) _
        (BotStages.image_support_subset φ v ⟨_, supportRetraction_mem v ⟨a⟩, rfl⟩))
  refine ((M.leg_eq_of_map_eq (supportRetraction v) hθ v (supportRetraction_fix v) t).symm.trans
    (M.leg_push φ _ i v t)).trans ?_
  exact M.sigma_bdLeg _ hv t ρ hρ (supportRetraction_fix _)

end ConeData

end InfinityCat
