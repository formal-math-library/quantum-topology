import Canon.Lemmas.InfinityCat.CatElements.HornValues
import Canon.Lemmas.InfinityCat.CatElements.StageExtension
import Canon.Lemmas.InfinityCat.CatElements.TransportValues

/-!
# Horns of elements have fillers

An inner horn of elements of a diagram of infinity-categories over a simplex of the shape has a
filler over the simplex, and so does a horn `Λ[n, 0]` whose first edge is a transport edge.

## Main results

* `InfinityCat.ElementHorn.exists_lift`.
* `InfinityCat.innerFibration_catElementsProj`: the projection of the elements is an inner
  fibration.
* `InfinityCat.isCoCartesianEdge_of_isTransportEdge`: transport edges are coCartesian.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {m : ℕ}
  {k : Fin (m + 3)}

namespace ElementHorn

variable (H : ElementHorn p (m + 2) k) {d d' : SimplexCategoryᵒᵖ}

open StageChains

/-- The last vertex. -/
abbrev lastIdx' (m : ℕ) : Idx.{u} (op ⦋m + 2⦌) :=
  (lastVertex.{u} (m + 2)).as

theorem hornSmall_of_omit {v : (StageChains (lastIdx'.{u} m)).obj d}
    (h : ∃ c ∈ omittable.{u} k, ∀ a ∈ Set.range v.obj, c ∉ a.path.I) : HornSmall k v :=
  let ⟨c, hc, hc'⟩ := h
  ⟨c, hc.1, fun ⟨l, hl⟩ => hc' _ ⟨l, rfl⟩ hl⟩

theorem mem_properChains_of_hornSmall {v : (StageChains (lastIdx'.{u} m)).obj d}
    (h : HornSmall k v) : v ∈ (properChains.{u} k).obj d := by
  obtain ⟨c, hc, hcv⟩ := h
  refine Or.inl ⟨c, ⟨hc, fun e => hcv ?_⟩, ?_⟩
  · rw [show c = lastIdx' m from ULift.ext _ _ e]
    exact mem_support_self v
  · rintro _ ⟨l, rfl⟩ hl
    exact hcv ⟨l, hl⟩

/-- A proper chain that is not small passes through a vertex before the last. -/
theorem exists_through {v : (StageChains (lastIdx'.{u} m)).obj d}
    (hv : v ∈ (properChains.{u} k).obj d) (h : ¬HornSmall k v) :
    ∃ c : Idx.{u} (op ⦋m + 2⦌), c.down ≠ Fin.last (m + 2) ∧ Through c v := by
  rcases hv with hv | ⟨c, hc⟩
  · exact absurd (hornSmall_of_omit hv) h
  · exact ⟨c, fun e => (hc _ ⟨0, rfl⟩).1.ne (ULift.ext _ _ e), fun l => (hc _ ⟨l, rfl⟩).2⟩

variable (hk : k ≠ Fin.last (m + 2)) {c c' : Idx.{u} (op ⦋m + 2⦌)}
  {v : (StageChains (lastIdx'.{u} m)).obj d}

/-- The forced value at a chain of stages through an earlier vertex. -/
noncomputable def throughValue (hc : c.down ≠ Fin.last (m + 2)) (h : Through c v) :
    (H.obj (lastIdx' m)).carrier.obj d :=
  CatObj.act (((simplexValue p H.top).map ⟨c⟩ ⟨lastIdx' m⟩).app d (cutRight h))
    (H.value (cutLeft h) (hornSmall_of_ne_last hk _ hc))

theorem throughValue_eq_value (hc : c.down ≠ Fin.last (m + 2)) (h : Through c v)
    (hv : HornSmall k v) : H.throughValue hk hc h = H.value v hv :=
  (H.value_comp _ _ _ ((comp_cutLeft_cutRight h).symm ▸ hv)).symm.trans
    (H.value_congr (comp_cutLeft_cutRight h) _ hv)

theorem throughValue_congr_of_le (hc : c.down ≠ Fin.last (m + 2))
    (hc' : c'.down ≠ Fin.last (m + 2)) (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') :
    H.throughValue hk hc h = H.throughValue hk hc' h' := by
  have h₁ := H.value_comp (cutLeft (through_cutLeft h h' hcc))
    (cutRight (through_cutLeft h h' hcc)) (hornSmall_of_ne_last hk _ hc)
    (hornSmall_of_ne_last hk _ hc')
  rw [H.value_congr (comp_cutLeft_cutRight (through_cutLeft h h' hcc)) _
      (hornSmall_of_ne_last hk _ hc'),
    H.value_congr (cutLeft_cutLeft h h' hcc) _ (hornSmall_of_ne_last hk _ hc)] at h₁
  unfold throughValue
  rw [← comp_cutRight_cutRight h h' hcc, map_app_chainsComp, CatObj.act_sComp, ← h₁]

theorem throughValue_congr (hc : c.down ≠ Fin.last (m + 2)) (hc' : c'.down ≠ Fin.last (m + 2))
    (h : Through c v) (h' : Through c' v) :
    H.throughValue hk hc h = H.throughValue hk hc' h' :=
  (le_total c c').elim (H.throughValue_congr_of_le hk hc hc' h h')
    fun hcc => (H.throughValue_congr_of_le hk hc' hc h' h hcc).symm

theorem throughValue_map (θ : d ⟶ d') (hc : c.down ≠ Fin.last (m + 2)) (h : Through c v) :
    H.throughValue hk hc (h.map θ) =
      (H.obj (lastIdx' m)).carrier.map θ (H.throughValue hk hc h) := by
  unfold throughValue
  rw [H.value_congr (cutLeft_map h θ) _ ((hornSmall_of_ne_last hk _ hc).map θ),
    H.value_map θ _ (hornSmall_of_ne_last hk _ hc), cutRight_map,
    NatTrans.naturality_apply ((simplexValue p H.top).map ⟨c⟩ ⟨lastIdx' m⟩),
    CatObj.act_map]

open scoped Classical in
/-- The forced value at a proper chain of stages. -/
noncomputable def properValue (hv : v ∈ (properChains.{u} k).obj d) :
    (H.obj (lastIdx' m)).carrier.obj d :=
  if h : HornSmall k v then H.value v h
  else H.throughValue hk (exists_through hv h).choose_spec.1 (exists_through hv h).choose_spec.2

theorem properValue_small (hv : v ∈ (properChains.{u} k).obj d) (h : HornSmall k v) :
    H.properValue hk hv = H.value v h :=
  dif_pos h

theorem properValue_through (hv : v ∈ (properChains.{u} k).obj d)
    (hc : c.down ≠ Fin.last (m + 2)) (h : Through c v) :
    H.properValue hk hv = H.throughValue hk hc h := by
  by_cases hs : HornSmall k v
  · rw [H.properValue_small hk hv hs, H.throughValue_eq_value hk hc h hs]
  · rw [properValue, dif_neg hs]
    exact H.throughValue_congr hk _ _ _ _

/-- The forced values as a map. -/
noncomputable def properMap :
    (properChains.{u} k : SSet.{u}) ⟶ (H.obj (lastIdx' m)).carrier where
  app d := ↾fun x => H.properValue hk x.2
  naturality d d' θ := by
    ext ⟨v, hv⟩
    change H.properValue hk ((properChains.{u} k).map θ hv) = _
    by_cases hs : HornSmall k v
    · exact (H.properValue_small hk _ (hs.map θ)).trans ((H.value_map θ v hs).trans
        (congrArg _ (H.properValue_small hk hv hs).symm))
    · obtain ⟨c, hc, h⟩ := exists_through hv hs
      exact (H.properValue_through hk _ hc (h.map θ)).trans ((H.throughValue_map hk θ hc h).trans
        (congrArg _ (H.properValue_through hk hv hc h).symm))

theorem comp_mem_properChains {i : Idx.{u} (op ⦋m + 2⦌)} (hi : i.down ≠ Fin.last (m + 2))
    (a : (StageChains i).obj d) (w : (Chains i (lastIdx' m)).obj d) :
    comp a w ∈ (properChains.{u} k).obj d := by
  refine Or.inr ⟨i, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact ⟨lt_of_le_of_ne (ULift.up_le.2 (Fin.le_last _)) fun e => hi (congrArg ULift.down e),
    through_comp a w l⟩

theorem properValue_comp {i : Idx.{u} (op ⦋m + 2⦌)} (hi : i.down ≠ Fin.last (m + 2))
    (a : (StageChains i).obj d) (w : (Chains i (lastIdx' m)).obj d) :
    H.properValue hk (comp_mem_properChains hi a w) =
      CatObj.act (((simplexValue p H.top).map ⟨i⟩ ⟨lastIdx' m⟩).app d w)
        (H.value a (hornSmall_of_ne_last hk _ hi)) := by
  refine (H.properValue_through hk _ hi (through_comp a w)).trans ?_
  unfold throughValue
  rw [H.value_congr (cutLeft_comp a w) _ (hornSmall_of_ne_last hk a hi), cutRight_comp]

/-- The first vertices of a simplex, as those of an edge. -/
def collapseToEdge (m : ℕ) : Idx.{u} (op ⦋m + 2⦌) →o Idx.{u} (op ⦋1⦌) where
  toFun x := ⟨(⟨min x.down.val 1, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin 2)⟩
  monotone' _ _ h := show min _ 1 ≤ min _ 1 from min_le_min_right 1 h

/-- When the initial edge of a horn is a transport edge, the forced values at edges of stages at
the first two vertices are invertible. -/
theorem isInvertibleEdge_value {H : ElementHorn p (m + 2) (0 : Fin (m + 3))}
    (h₀ : ∀ s : (Λ[m + 2, 0] : SSet.{u}) _⦋1⦌,
      (∀ i : Fin 2, (stdSimplex.asOrderHom s.1 i).val = i.val) →
        IsTransportEdge CatObj.forget p (H.horn.app _ s))
    {c : Idx.{u} (op ⦋m + 2⦌)} (hc : c.down.val ≤ 1) (a : (StageChains c).obj (op ⦋1⦌))
    (ha : HornSmall (0 : Fin (m + 3)) a) :
    (H.obj c).carrier.IsInvertibleEdge (H.value a ha) := by
  obtain ⟨φ, hφ, hφe⟩ := exists_hornPoint (hornInitialEdge m)
  have hinit : ∀ i : Fin 2, (stdSimplex.asOrderHom (hornInitialEdge.{u} m).1 i).val = i.val :=
    fun i => by fin_cases i <;> rfl
  have hval : ∀ i : Fin 2, (idxMap.{u} φ ⟨i⟩).down.val = i.val := fun i => by
    have h := congrArg (fun z : (Λ[m + 2, 0] : SSet.{u}) _⦋1⦌ =>
      (stdSimplex.asOrderHom z.1 i).val) hφe
    exact h.trans (hinit i)
  have hfix : ∀ x : Idx.{u} (op ⦋m + 2⦌), x ≤ c →
      idxMap φ (collapseToEdge m x) = x := fun x hx => by
    refine ULift.ext _ _ (Fin.ext ((hval _).trans ?_))
    have : x.down.val ≤ c.down.val := hx
    exact min_eq_left (this.trans hc)
  have hsig : (⟨idxMap φ (collapseToEdge m c), StageChains.push (idxMap φ)
      (StageChains.push (collapseToEdge m) a)⟩ : Σ l, (StageChains l).obj (op ⦋1⦌)) = ⟨c, a⟩ :=
    (sigma_push_push (collapseToEdge m) (idxMap φ) a).symm.trans
      (sigma_push_eq ((idxMap φ).comp (collapseToEdge m)) a
        fun x hx => hfix x (le_of_mem_support hx))
  refine CatObj.isInvertibleEdge_congr ?_ (isInvertibleEdge_catValue_edge (p := p)
    (c := H.horn.app _ (hornPoint φ hφ)) (hφe ▸ h₀ _ hinit)
    (StageChains.push (collapseToEdge m) a))
  refine (H.sigma_catValue φ hφ (StageChains.push (collapseToEdge m) a)).trans ?_
  have key : ∀ (l : Idx.{u} (op ⦋m + 2⦌)) (b : (StageChains l).obj (op ⦋1⦌))
      (hb : HornSmall (0 : Fin (m + 3)) b),
      (⟨l, b⟩ : Σ l, (StageChains l).obj (op ⦋1⦌)) = ⟨c, a⟩ →
        (⟨_, H.value b hb⟩ : Σ X : CatObj.{u}, X.carrier.obj (op ⦋1⦌)) = ⟨_, H.value a ha⟩ := by
    rintro l b hb h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    rfl
  exact key _ _ _ hsig

include hk in
/-- A horn of elements has a filler over its simplex, if it is inner or its first edge is a
transport edge. -/
theorem exists_lift
    (h₀ : k = 0 → ∀ s : (Λ[m + 2, k] : SSet.{u}) _⦋1⦌,
      (∀ i : Fin 2, (stdSimplex.asOrderHom s.1 i).val = i.val) →
        IsTransportEdge CatObj.forget p (H.horn.app _ s)) :
    ∃ σ : Δ[m + 2] ⟶ catElements p,
      Λ[m + 2, k].ι ≫ σ = H.horn ∧ σ ≫ catElements.proj p = H.base := by
  classical
  obtain ⟨F, hF⟩ := exists_properChains_extension (W := (H.obj (lastIdx' m)).carrier) hk
    (H.properMap hk) (fun hk0 x hx => by
      subst hk0
      obtain ⟨c, hc, h⟩ : ∃ c : Idx.{u} (op ⦋m + 2⦌), c.down.val ≤ 1 ∧ Through c x.1 := by
        rcases hx with hx | hx
        · exact ⟨⟨0⟩, by simp, hx⟩
        · exact ⟨⟨1⟩, by simp, hx⟩
      have hcl : c.down ≠ Fin.last (m + 2) := fun e => by
        rw [e, Fin.val_last] at hc
        omega
      change CatObj.carrier _ |>.IsInvertibleEdge (H.properValue hk x.2)
      rw [H.properValue_through hk x.2 hcl h]
      exact CatObj.isInvertibleEdge_act _ (isInvertibleEdge_value (h₀ rfl) hc _ _))
  have hF' : ∀ (d : SimplexCategoryᵒᵖ) (v : (StageChains (lastIdx'.{u} m)).obj d)
      (hv : v ∈ (properChains.{u} k).obj d), F.app d v = H.properValue hk hv := fun d v hv =>
    congrArg (fun φ => φ.app d ⟨v, hv⟩) hF
  let val (j : Idx.{u} (op ⦋m + 2⦌)) {d : SimplexCategoryᵒᵖ} (v : (StageChains j).obj d) :
      (H.obj j).carrier.obj d :=
    if hj : j = lastIdx' m then hj ▸ F.app d (hj ▸ v : (StageChains (lastIdx' m)).obj d)
    else H.value v (hornSmall_of_ne_last hk v fun e => hj (ULift.ext _ _ e))
  have hlast : ∀ {d : SimplexCategoryᵒᵖ} (v : (StageChains (lastIdx'.{u} m)).obj d),
      val (lastIdx' m) v = F.app d v := fun v => dif_pos rfl
  have hne : ∀ {j : Idx.{u} (op ⦋m + 2⦌)} {d : SimplexCategoryᵒᵖ} (v : (StageChains j).obj d)
      (hj : j.down ≠ Fin.last (m + 2)), val j v = H.value v (hornSmall_of_ne_last hk v hj) :=
    fun v hj => dif_neg fun e => hj (congrArg ULift.down e)
  have hsmall : ∀ {j : Idx.{u} (op ⦋m + 2⦌)} {d : SimplexCategoryᵒᵖ}
      (v : (StageChains j).obj d) (hv : HornSmall k v), val j v = H.value v hv :=
    fun {j} {d} v hv => by
      by_cases hj : j = lastIdx' m
      · subst hj
        rw [hlast, hF' d v (mem_properChains_of_hornSmall hv), H.properValue_small hk _ hv]
      · exact hne v fun e => hj (ULift.ext _ _ e)
  let x : (catElements p).obj (op ⦋m + 2⦌) := catElement p H.top val
    (fun j d d' θ v => by
      by_cases hj : j = lastIdx' m
      · subst hj
        rw [hlast, hlast]
        exact NatTrans.naturality_apply F θ v
      · have hj' : j.down ≠ Fin.last (m + 2) := fun e => hj (ULift.ext _ _ e)
        rw [hne _ hj', hne _ hj']
        exact H.value_map θ v _)
    fun i j d v w => by
      by_cases hj : j = lastIdx' m
      · subst hj
        by_cases hi : i = lastIdx' m
        · subst hi
          rw [Chains.eq_id w, map_app_chainsId, CatObj.act_sId, comp_id]
        · have hi' : i.down ≠ Fin.last (m + 2) := fun e => hi (ULift.ext _ _ e)
          rw [hlast, hne v hi', hF' d _ (comp_mem_properChains hi' v w)]
          exact H.properValue_comp hk hi' v w
      · have hj' : j.down ≠ Fin.last (m + 2) := fun e => hj (ULift.ext _ _ e)
        have hi' : i.down ≠ Fin.last (m + 2) := fun e => hj' (le_antisymm (Fin.le_last _)
          (e ▸ (Chains.le_of_chain w : i ≤ j)))
        rw [hne _ hj', hne v hi']
        exact H.value_comp v w _ _
  refine ⟨SSet.yonedaEquiv.symm x, ?_, ?_⟩
  · ext e s
    obtain ⟨φ, hφ, rfl⟩ := exists_hornPoint s
    change (catElements p).map φ.unop.op x = _
    refine catElements_ext (H.horn_base φ hφ).symm fun d i v => ?_
    refine (catValue_push φ x i v).trans ((congrArg
      (fun z => (⟨_, z⟩ : Σ X : CatObj.{u}, X.carrier.obj d)) ?_).trans
        (H.sigma_catValue φ hφ v).symm)
    exact hsmall _ (hornSmall_push hφ v)
  · apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_comp _ _).trans
      (congrArg ((catElements.proj p).app _) (SSet.yonedaEquiv.apply_symm_apply x))

end ElementHorn

/-- The projection of the elements of a diagram of infinity-categories is an inner fibration. -/
theorem innerFibration_catElementsProj
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) :
    InnerFibration (catElements.proj p) where
  mem := by
    intro _ _ _ ⟨i, h0, hn⟩
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨σ, h₁, h₂⟩ := ElementHorn.exists_lift ⟨f, g, sq.w⟩ hn.ne
      fun h => absurd h h0.ne'
    exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩

/-- Transport edges of elements are coCartesian. -/
theorem isCoCartesianEdge_of_isTransportEdge
    (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) {c : (catElements p) _⦋1⦌}
    (hc : IsTransportEdge CatObj.forget p c) : IsCoCartesianEdge (catElements.proj p) c := by
  intro n σ₀ τ w hd
  refine ElementHorn.exists_lift ⟨σ₀, τ, w⟩ (Fin.last_pos').ne fun _ s hs => ?_
  obtain rfl : s = hornInitialEdge n := Subtype.ext (stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      Fin.ext ((hs i).trans (by fin_cases i <;> rfl))))))
  exact hd ▸ hc

end InfinityCat
