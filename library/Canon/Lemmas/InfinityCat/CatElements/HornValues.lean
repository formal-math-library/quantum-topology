import Canon.Lemmas.InfinityCat.CatElements.ElementValues
import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# The values forced by a horn of elements

A horn `Λ[n, k]` of elements over a simplex of the shape determines the values at every chain
of stages that omits a vertex other than `k`.

## Main definitions and results

* `InfinityCat.HornSmall`: such chains, with the operator `InfinityCat.retraction` to their
  support.
* `InfinityCat.ElementHorn`: a horn of elements over a simplex.
* `InfinityCat.ElementHorn.value`: the forced values, with
  `InfinityCat.ElementHorn.sigma_catValue`: all values of the horn are forced values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

section Retraction

variable {n : ℕ} {k : Fin (n + 1)} {e : SimplexCategoryᵒᵖ} {d d' : SimplexCategoryᵒᵖ}

section

variable {j : Idx.{u} e}

open scoped Classical in
/-- The vertices outside the support of a chain of stages. -/
noncomputable def outsideSupport (v : (StageChains j).obj d) : Finset (Fin (e.unop.len + 1)) :=
  Finset.univ.filter fun x => (⟨x⟩ : Idx.{u} e) ∉ StageChains.support v

theorem mem_outsideSupport {v : (StageChains j).obj d} {x : Fin (e.unop.len + 1)} :
    x ∈ outsideSupport v ↔ (⟨x⟩ : Idx.{u} e) ∉ StageChains.support v := by
  simp [outsideSupport]

theorem notMem_outsideSupport (v : (StageChains j).obj d) : j.down ∉ outsideSupport v := by
  rw [mem_outsideSupport, not_not]
  exact StageChains.mem_support_self v

/-- The operator that retracts a simplex to the support of a chain of stages. -/
noncomputable def retraction (v : (StageChains j).obj d) : e ⟶ e :=
  Quiver.Hom.op (X := e.unop) (Y := e.unop)
    (SimplexCategory.Hom.mk (skipTo j.down (outsideSupport v) (notMem_outsideSupport v)))

theorem retraction_fix (v : (StageChains j).obj d) :
    ∀ x ∈ StageChains.support v, idxMap (retraction v) x = x := fun x hx =>
  ULift.ext _ _ (skipTo_of_notMem j.down (outsideSupport v) (notMem_outsideSupport v) (by
    rw [mem_outsideSupport, not_not]
    exact hx))

theorem retraction_mem (v : (StageChains j).obj d) (x : Idx.{u} e) :
    idxMap (retraction v) x ∈ StageChains.support v := by
  have h := skipTo_notMem j.down (outsideSupport v) (notMem_outsideSupport v) x.down
  rw [mem_outsideSupport, not_not] at h
  exact h

end

variable {j : Idx.{u} (op ⦋n⦌)}

/-- A chain of stages of a simplex is small for `k` when it omits a vertex other than `k`. -/
def HornSmall (k : Fin (n + 1)) (v : (StageChains j).obj d) : Prop :=
  ∃ c : Idx.{u} (op ⦋n⦌), c.down ≠ k ∧ c ∉ StageChains.support v

/-- An operator of a simplex is small for `k` when its image omits a vertex other than `k`. -/
def OperatorSmall {m : SimplexCategoryᵒᵖ} (k : Fin (n + 1)) (φ : op ⦋n⦌ ⟶ m) : Prop :=
  ∃ c : Idx.{u} (op ⦋n⦌), c.down ≠ k ∧ ∀ x, idxMap.{u} φ x ≠ c

theorem operatorSmall_retraction {v : (StageChains j).obj d} (hv : HornSmall k v) :
    OperatorSmall.{u} k (retraction v) :=
  let ⟨c, hc, hcv⟩ := hv
  ⟨c, hc, fun x e => hcv (e ▸ retraction_mem v x)⟩

theorem HornSmall.map {v : (StageChains j).obj d} (h : HornSmall k v) (θ : d ⟶ d') :
    HornSmall k ((StageChains j).map θ v) :=
  let ⟨c, hc, hcv⟩ := h
  ⟨c, hc, fun hc' => hcv (StageChains.support_map_subset θ v hc')⟩

/-- Chains of stages at a vertex that is not the last omit the last vertex. -/
theorem hornSmall_of_ne_last (hk : k ≠ Fin.last n) (v : (StageChains j).obj d)
    (hj : j.down ≠ Fin.last n) : HornSmall k v :=
  ⟨⟨Fin.last n⟩, hk.symm, fun h => hj (le_antisymm (Fin.le_last _)
    (ULift.up_le.1 (StageChains.le_of_mem_support h)))⟩

theorem hornSmall_push {m : SimplexCategoryᵒᵖ} {φ : op ⦋n⦌ ⟶ m} (h : OperatorSmall.{u} k φ)
    {i : Idx.{u} m} (v : (StageChains i).obj d) :
    HornSmall k (StageChains.push (idxMap φ) v) :=
  let ⟨c, hc, hcφ⟩ := h
  ⟨c, hc, fun hmem => let ⟨x, _, hx⟩ := StageChains.support_push_subset _ v hmem; hcφ x hx⟩

/-- The simplex of a horn given by an operator that omits a vertex other than `k`. -/
def hornPoint {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h : OperatorSmall.{u} k φ) :
    (Λ[n, k] : SSet.{u}).obj m :=
  ⟨SSet.stdSimplex.objEquiv.symm φ.unop, by
    obtain ⟨c, hc, hcφ⟩ := h
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    exact ⟨c.down, fun hmem => hmem.elim
      (fun ⟨x, hx⟩ => hcφ ⟨x⟩ (ULift.ext _ _ hx)) fun e => hc e⟩⟩

theorem exists_hornPoint {m : SimplexCategoryᵒᵖ} (s : (Λ[n, k] : SSet.{u}).obj m) :
    ∃ (φ : op ⦋n⦌ ⟶ m) (h : OperatorSmall.{u} k φ), hornPoint φ h = s := by
  refine ⟨(SSet.stdSimplex.objEquiv s.1).op, ?_, Subtype.ext ?_⟩
  · obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).1 ((mem_horn_iff _ _).1 s.2)
    exact ⟨⟨c⟩, fun e => hc (Or.inr e),
      fun x e => hc (Or.inl ⟨x.down, congrArg ULift.down e⟩)⟩
  · exact SSet.stdSimplex.objEquiv.symm_apply_apply s.1

theorem hornPoint_fix {φ ρ : op ⦋n⦌ ⟶ op ⦋n⦌} (h : OperatorSmall.{u} k φ)
    (h' : OperatorSmall.{u} k ρ) (hφ : ∀ x, idxMap.{u} φ (idxMap ρ x) = idxMap ρ x) :
    (Λ[n, k] : SSet.{u}).map ρ (hornPoint φ h) = hornPoint ρ h' := by
  refine Subtype.ext ?_
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  exact congrArg (fun z : Idx.{u} (op ⦋n⦌) => (z.down : ℕ)) (hφ ⟨i⟩)

end Retraction

/-- A horn of elements over a simplex of the shape. -/
structure ElementHorn {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    (n : ℕ) (k : Fin (n + 1)) where
  /-- the horn -/
  horn : (Λ[n, k] : SSet.{u}) ⟶ catElements p
  /-- the simplex of the shape -/
  base : Δ[n] ⟶ K
  horn_proj : horn ≫ catElements.proj p = Λ[n, k].ι ≫ base

namespace ElementHorn

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {n : ℕ}
  {k : Fin (n + 1)} (H : ElementHorn p n k)

/-- The simplex of the shape. -/
abbrev top : K.obj (op ⦋n⦌) :=
  SSet.yonedaEquiv H.base

/-- The infinity-category at a vertex of the simplex of the shape. -/
noncomputable abbrev obj (j : Idx.{u} (op ⦋n⦌)) : CatObj.{u} :=
  (simplexValue p H.top).obj ⟨j⟩

/-- The base of an element of the horn. -/
theorem horn_base {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h : OperatorSmall.{u} k φ) :
    (H.horn.app m (hornPoint φ h)).1 = K.map φ H.top := by
  refine (congrArg (fun ψ : (Λ[n, k] : SSet.{u}) ⟶ K => ψ.app m (hornPoint φ h))
    H.horn_proj).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply H.base φ (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
  refine congrArg (H.base.app m) ?_
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  rfl

/-- The value of the diagram at the base of an element of the horn. -/
theorem horn_obj {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h : OperatorSmall.{u} k φ)
    (i : Idx.{u} m) :
    (simplexValue p (H.horn.app m (hornPoint φ h)).1).obj ⟨i⟩ = H.obj (idxMap φ i) := by
  rw [H.horn_base φ h, simplexValue_map]
  rfl

variable {j : Idx.{u} (op ⦋n⦌)} {d d' : SimplexCategoryᵒᵖ}

/-- The forced value at a small chain of stages. -/
noncomputable def value (v : (StageChains j).obj d) (hv : HornSmall k v) :
    (H.obj j).carrier.obj d :=
  CatObj.castPt ((H.horn_obj _ (operatorSmall_retraction hv) j).trans
    (congrArg H.obj (retraction_fix v j (StageChains.mem_support_self v))))
    (catValue (H.horn.app _ (hornPoint (retraction v) (operatorSmall_retraction hv))) j v)

theorem value_congr {v v' : (StageChains j).obj d} (h : v = v') (hv : HornSmall k v)
    (hv' : HornSmall k v') : H.value v hv = H.value v' hv' := by
  subst h
  rfl

/-- The forced value is the value at every element of the horn over an operator that fixes the
support. -/
theorem sigma_value (v : (StageChains j).obj d) (hv : HornSmall k v) (φ : op ⦋n⦌ ⟶ op ⦋n⦌)
    (h : OperatorSmall.{u} k φ) (hφ : ∀ x ∈ StageChains.support v, idxMap φ x = x) :
    (⟨_, catValue (H.horn.app _ (hornPoint φ h)) j v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, H.value v hv⟩ := by
  have hρ := operatorSmall_retraction hv
  refine Eq.trans (catValue_eq_of_map_eq (retraction v) ?_ v (retraction_fix v))
    (CatObj.mk_castPt _ _).symm
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  refine congrArg (H.horn.app _) ?_
  exact (hornPoint_fix h hρ fun x => hφ _ (retraction_mem v x)).trans
    (hornPoint_fix hρ hρ fun x => retraction_fix v _ (retraction_mem v x)).symm

/-- The forced values commute with the simplicial operators. -/
theorem value_map (θ : d ⟶ d') (v : (StageChains j).obj d) (hv : HornSmall k v) :
    H.value ((StageChains j).map θ v) (hv.map θ) =
      (H.obj j).carrier.map θ (H.value v hv) := by
  refine CatObj.eq_of_sigma_eq ((H.sigma_value _ (hv.map θ) (retraction v)
    (operatorSmall_retraction hv)
    fun x hx => retraction_fix v x (StageChains.support_map_subset θ v hx)).symm.trans ?_)
  rw [catValue_map]
  exact CatObj.map_congr θ (H.sigma_value v hv _ _ (retraction_fix v))

/-- The value of the diagram at the base of an element of the horn, on chains. -/
theorem horn_chainValue {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h : OperatorSmall.{u} k φ)
    {i l : Idx.{u} m} (w : (Chains i l).obj d) :
    chainValue (simplexValue p (H.horn.app m (hornPoint φ h)).1) d ⟨i, l, w⟩ =
      chainValue (simplexValue p H.top) d
        ⟨idxMap φ i, idxMap φ l, Chains.push (idxMap φ) w⟩ := by
  rw [H.horn_base φ h]
  exact simplexValue_sigma_push φ H.top w

/-- The forced values are compatible with extension by chains of paths. -/
theorem value_comp {i : Idx.{u} (op ⦋n⦌)} (v : (StageChains i).obj d)
    (w : (Chains i j).obj d) (hv : HornSmall k v) (hvw : HornSmall k (StageChains.comp v w)) :
    H.value (StageChains.comp v w) hvw =
      CatObj.act (((simplexValue p H.top).map ⟨i⟩ ⟨j⟩).app d w) (H.value v hv) := by
  refine CatObj.eq_of_sigma_eq ((H.sigma_value _ hvw _ (operatorSmall_retraction hvw)
    (retraction_fix _)).symm.trans ?_)
  rw [catValue_comp]
  refine CatObj.act_congr ?_ (H.sigma_value v hv _ _ fun x hx =>
    retraction_fix _ x (StageChains.support_subset_support_comp v w hx))
  refine (H.horn_chainValue _ (operatorSmall_retraction hvw) w).trans ?_
  exact congrArg (chainValue (simplexValue p H.top) d)
    (Chains.sigma_push_eq (idxMap (retraction (StageChains.comp v w))) w fun _ x hx =>
      retraction_fix _ x (StageChains.mem_support_comp_right v w hx))

/-- Every value of the horn is the forced value at the image chain. -/
theorem sigma_catValue {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h : OperatorSmall.{u} k φ)
    {i : Idx.{u} m} (v : (StageChains i).obj d) :
    (⟨_, catValue (H.horn.app m (hornPoint φ h)) i v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, H.value (StageChains.push (idxMap φ) v) (hornSmall_push h v)⟩ := by
  let ρ := retraction (StageChains.push (idxMap φ) v)
  have hρ : OperatorSmall.{u} k ρ := operatorSmall_retraction (hornSmall_push h v)
  have hθ : (catElements p).map (retraction v) (H.horn.app m (hornPoint φ h)) =
      (catElements p).map (retraction v)
        ((catElements p).map φ (H.horn.app _ (hornPoint ρ hρ))) := by
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    refine congrArg (H.horn.app _) (Subtype.ext ?_)
    apply SSet.stdSimplex.objEquiv.injective
    ext a
    exact congrArg (fun z : Idx.{u} (op ⦋n⦌) => (z.down : ℕ))
      (retraction_fix (StageChains.push (idxMap φ) v) _
        (StageChains.image_support_subset (idxMap φ) v ⟨_, retraction_mem v ⟨a⟩, rfl⟩)).symm
  exact ((catValue_eq_of_map_eq (retraction v) hθ v (retraction_fix v)).trans
    (catValue_push φ _ i v)).trans
      (H.sigma_value _ (hornSmall_push h v) ρ hρ (retraction_fix _))

end ElementHorn

end InfinityCat
