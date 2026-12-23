import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionMiddle
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionUnit
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitExtends

/-!
# Transports along a map that drops a unit

Let a value at the position inserted be given, with an arrow from the empty tuple with all edges
coCartesian to its pullback along the trivial modification.  A map with universal edges along the
map that keeps all positions, out of tuples with this value at the position, has a companion with
universal edges along the map that drops the position and the same ends, when pullback along the
trivial modification is bijective on the arrows, over active maps into one point, out of its values
into the pullbacks from the end.

## Main results

* `LanglandsTheory.InsertionData.SingleInsertion.exists_universalForgetTransport`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral

noncomputable section

namespace LanglandsTheory

/-- Equal chains have the same points. -/
theorem castChain_snd {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {W : SSet.{w}}
    {ω : W ⟶ nerve (Operation π)} {n : ℕ} {σ σ' : ComposableArrows O n} (e : σ = σ') :
    castChain e ≫ pullback.snd _ _ = (pullback.snd _ _ : partPoints ω σ ⟶ W) := by
  subst e
  exact Category.id_comp _

/-- The values of a point at a degeneracy of a vertex are coCartesian at all edges. -/
theorem isCoCartesianEdge_σ_vertex {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
    (y : CorrespondenceSimplex ω β p (op ⦋0⦌)) (e : (partPoints ω
      ((correspondenceFamily ω β p).σ 0 y : CorrespondenceSimplex ω β p (op ⦋1⦌)).1) _⦋1⦌) :
    IsCoCartesianEdge p
      (((correspondenceFamily ω β p).σ 0 y : CorrespondenceSimplex ω β p (op ⦋1⦌)).2.1.app _ e) :=
  y.2.2.2 _ (Subsingleton.elim (α := Fin 1) _ _)

/-- A point over a given chain is given by a section on it. -/
theorem exists_eq_mk {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
    {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {d : SimplexCategoryᵒᵖ}
    (y : CorrespondenceSimplex ω β p d) {τ : ComposableArrows O d.unop.len} (e : y.1 = τ) :
    ∃ v hv, y = ⟨τ, v, hv⟩ := by
  subst e
  exact ⟨_, y.2.2, rfl⟩

namespace InsertionStage

/-- In the category of tuples a constant chain of lower stages is that of the source. -/
theorem constMap_toBase {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} (D : InsertionData π)
    (T : SSet.{w}) (b : Bool) :
    constMap T (lower b) ≫ nerveMap D.toBase = constMap T (lower false) ≫ nerveMap D.toBase := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => ?_
  exact heq_of_eq (show D.toBase.map (𝟙 (lower b : InsertionStage.{w})) =
    D.toBase.map (𝟙 (lower false : InsertionStage.{w})) from
      (D.toBase.map_id _).trans (D.toBase.map_id _).symm)

end InsertionStage

namespace InsertionData

open InsertionStage

/-- Points pulled back from equal points are equal. -/
theorem toBasePoints_congr {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {D : InsertionData π} {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
    {p : E ⟶ B ⊗ NFin.{w}} {ω' : W' ⟶ nerve (Operation D.positions)} {κ : W' ⟶ W}
    (hκ : κ ≫ ω = ω' ≫ nerveMap D.toBaseOperation) {n : ℕ}
    {τ τ' : ComposableArrows InsertionStage.{w} n} (e : τ = τ')
    {v : partPoints ω (τ ⋙ D.toBase) ⟶ E} {hv}
    {v' : partPoints ω (τ' ⋙ D.toBase) ⟶ E} {hv'}
    (h : (⟨τ ⋙ D.toBase, v, hv⟩ : CorrespondenceSimplex ω β p (op ⦋n⦌)) =
      ⟨τ' ⋙ D.toBase, v', hv'⟩) {hs hs'} :
    (⟨τ, D.toBasePoints hκ τ ≫ v, hs⟩ : CorrespondenceSimplex ω' (κ ≫ β) p (op ⦋n⦌)) =
      ⟨τ', D.toBasePoints hκ τ' ≫ v', hs'⟩ := by
  subst e
  obtain rfl := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  rfl

namespace SingleInsertion

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {D : InsertionData π}
  (I : SingleInsertion D) {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (hW : leftFibrations (lift ω β)) (u : D.forgetPoints ω ⟶ W)
  (hu : u ≫ ω = pullback.fst _ _ ≫ nerveMap (D.AvoidsInsertion.ι ⋙ D.toBaseOperation))
  (hub : u ≫ β = pullback.snd _ _ ≫ β)
  (hu' : ∀ (d : SimplexCategoryᵒᵖ) (z : (D.forgetPoints ω).obj d),
    (∀ k, (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.src =
      (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.tgt) →
    u.app d z = (pullback.snd _ _ : D.forgetPoints ω ⟶ W).app d z)

include hu' in
/-- A point with equal stages goes to itself along the map to the stages and back. -/
theorem fromForget_toPoints_still (d : SimplexCategoryᵒᵖ) (z : (D.forgetPoints ω).obj d)
    (hz : ∀ k, (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.src =
      (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.tgt) :
    (I.toPoints hW u hu hub).app d ((I.fromForget hW u hu hub).app d z) =
      (pullback.snd _ _ : D.forgetPoints ω ⟶ W).app d z :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (I.fromForget_toPoints hW u hu hub) d) z).trans
    (hu' d z hz)

variable {V : I.colourPoints ω ⟶ E}
  (hV : V ≫ p = lift (pullback.snd _ _ ≫ β) (SSet.const onePoint))
  (hVc : ∀ e, IsCoCartesianEdge p (V.app (op ⦋1⦌) e))
  {Θ : Δ[1] ⊗ I.dropFibre ω ⟶ E}
  (hΘ : Θ ≫ p = lift (snd _ _ ≫ pullback.snd _ _ ≫ β) (fst _ _ ≫ emptyToOne))
  (hΘ₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ Θ =
    I.unitMap hW u hu hub ≫ V)
  (hΘc : ∀ e, IsCoCartesianEdge p (Θ.app (op ⦋1⦌) e))

include hu' hV hVc hΘ hΘ₁ hΘc in
/-- **Transports along a map that drops a unit.** -/
theorem exists_universalForgetTransport [Quasicategory B] [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFamily p) (hpart : HasPartitionExtensions p) {T : SSet.{w}}
    (i : T ⟶ correspondenceFamily ω β p)
    (hi : i ≫ correspondenceFamily.proj ω β p = constMap T (lower false) ≫ nerveMap D.toBase)
    (hcolour : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d) (Y : SSet.{w})
      (k : Y ⟶ partPoints ω (i.app d t : CorrespondenceSimplex ω β p d).1)
      (hk : (k ≫ pullback.snd _ _) ≫ ω = SSet.const (nerveEquiv.symm I.colourOperation)),
      k ≫ (i.app d t : CorrespondenceSimplex ω β p d).2.1 =
        pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (k ≫ pullback.snd _ _)
          ((SSet.comp_const _ _).trans hk.symm) ≫ V)
    (h : T ⊗ Δ[1] ⟶ correspondenceFamily ω β p)
    (hh : h ≫ correspondenceFamily.proj ω β p =
      (snd T Δ[1] ≫ chainMap upperPair) ≫ nerveMap D.toBase)
    (h₀ : ι₀ ≫ h = i)
    (huniv : ∀ x : T _⦋0⦌, IsUniversalEdge ω β p
      (h.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))))
    (hsupp : ∀ (x : T _⦋0⦌) (v : partPoints ω (lastFace.{w} ⋙ D.toBase) ⟶ E)
      (hv : IsCorrespondenceSection ω β p (lastFace.{w} ⋙ D.toBase) v),
      h.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)) =
        (⟨_, v, hv⟩ : CorrespondenceSimplex ω β p (op ⦋1⦌)) →
      let P := sectionsFunctor p (I.middleMap u hu) (I.middleMap_base u hu hub)
      ∀ (T' : PartTransport ω β ((D.toBaseParts triangle.{w}).map
          (finalPush (π := D.positions) (σ := triangle.{w}) I.output)))
        ⦃b' : PartSections ω β p ((D.toBaseParts triangle.{w}).obj I.triangleEnd)⦄,
        let b : SectionsHo p (operationPoints.base ω β
          (D.toBaseOperation.obj I.upperOperation)) := (T'.pullFunctor p).obj b'
        ∀ (g : P.obj (valueObj hv (startPart I.output)) ⟶ P.obj b) {c c' : FinPtd.{w}} (ψ : c ⟶ c'),
        (∀ j, ((ψ : Fin _ → Option _) j).isSome) → c' = FinPtd.of 1 →
        (sectionsIndex p _).IsHomLift ψ g →
        ∃! r : valueObj hv (startPart I.output) ⟶ b,
          (sectionsIndex p _).IsHomLift ψ r ∧ P.map r = g) :
    ∃ g : T ⊗ Δ[1] ⟶ correspondenceFamily ω β p,
      g ≫ correspondenceFamily.proj ω β p = (snd T Δ[1] ≫ chainMap longPair) ≫ nerveMap D.toForget ∧
      ι₀ ≫ g = i ∧ ι₁ ≫ g = ι₁ ≫ h ∧
      ∀ x : T _⦋0⦌, IsUniversalEdge ω β p
        (g.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))) := by
  have hW' := I.leftFibrations_insertionSpace hW u hu hub
  have hκ := I.toPoints_ω hW u hu hub
  obtain ⟨s₀, hs₀, hs₁, hsV⟩ := I.exists_unitSection hW u hu hub hV hVc hΘ hΘ₁ hΘc hp.1.1
  have hc : ∀ j : Fin 2, (SSet.const (stdSimplex.obj₀Equiv.symm j) : T ⟶ Δ[1]) ≫
      chainMap lowerPair = constMap T (lowerPair.obj j) := const_chainMap _
  have hi₀ : i ≫ correspondenceFamily.proj ω β p =
      (ι₀ ≫ snd T Δ[1] ≫ chainMap lowerPair) ≫ nerveMap D.toBase :=
    hi.trans (congrArg (· ≫ nerveMap D.toBase)
      ((lift_snd_assoc _ _ _).trans (hc 0)).symm)
  have hi' : ∀ j : Fin 2, i ≫ correspondenceFamily.proj ω β p =
      ((SSet.const (stdSimplex.obj₀Equiv.symm j) : T ⟶ Δ[1]) ≫ chainMap lowerPair) ≫
        nerveMap D.toBase := fun j =>
    hi.trans ((congrArg (· ≫ nerveMap D.toBase) (hc j)).trans
      (constMap_toBase D T (decide (j = 1)))).symm
  have hend : ∀ (j : Fin 2) d (t : T.obj d) d'
      (z : (D.droppedPoints (OrderHom.const (Fin (d.unop.len + 1)) j)
        (I.toStages hW u hu hub) : SSet.{w}).obj d'),
      (D.toDroppedPair (OrderHom.const (Fin (d.unop.len + 1)) j) _ ≫ s₀).app d' z =
        (D.toBasePoints hκ (lowerChain (OrderHom.const (Fin (d.unop.len + 1)) j)) ≫
          valueOver i (hi' j) t).app d' z.1 := fun j d t d' z => by
    let θ := OrderHom.const (Fin (d.unop.len + 1)) j
    let k := (D.droppedPoints θ (I.toStages hW u hu hub)).ι ≫ D.toBasePoints hκ (lowerChain θ) ≫
      castChain (chain_eq i (hi' j) t).symm
    have hk : k ≫ pullback.snd _ _ =
        (D.droppedPoints θ (I.toStages hW u hu hub)).ι ≫ pullback.snd _ _ ≫
          I.toPoints hW u hu hub := by
      rw [Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
        (castChain_snd (ω := ω) (chain_eq i (hi' j) t).symm)).trans (pullback.lift_snd _ _ _))
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app
      (hcolour d t _ k (by rw [hk]; exact I.dropped_comp_eq_const hκ)) d') z
    refine Eq.trans ?_ hv.symm
    refine (hsV d' _ fun m hm => ?_).trans ?_
    · obtain ⟨hl, hla⟩ := hm
      have el := congrArg SubOperation.level
        (partAt_restrict (I.toStages hW u hu hub) (lowerChain OrderHom.id) θ z.1 m)
      have ela := congrArg SubOperation.last
        (partAt_restrict (I.toStages hW u hu hub) (lowerChain OrderHom.id) θ z.1 m)
      exact absurd ((el.symm.trans hl).symm.trans (ela.symm.trans hla)) (by decide)
    · refine congrArg (V.app d') ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (I.toDroppedPair_toColour (θ := θ) hκ) d') z).trans ?_)
      have he : ∀ w', I.toColour (θ := θ) hκ =
          pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (k ≫ pullback.snd _ _) w' :=
        fun w' => pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          ((I.toColour_snd hκ).trans (hk.symm.trans (pullback.lift_snd _ _ w').symm))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (he _) d') z
  have := innerFibration_proj_of_leftFibration _ _ hW' hp.1 hpart
  obtain ⟨σ, hL, hσ, hσ₂, hσ₀, hg₀, hg₁⟩ := D.exists_forgetTransport hκ
    (I.fromForget hW u hu hub) (I.fromForget_toStages hW u hu hub)
    (by rw [← Category.assoc, I.fromForget_toPoints, hub])
    (I.fromForget_toPoints_still hW u hu hub hu') hs₀ (fun e _ => hs₁ e) i hi₀ hi' hend h hh h₀
  refine ⟨_, D.forgetStages_proj _ _ _ _ _ _ hL, hg₀, hg₁, fun x c => ?_⟩
  let one : (T ⊗ Δ[1] : SSet.{w}) _⦋1⦌ := (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))
  let two : (T ⊗ Δ[2] : SSet.{w}) _⦋2⦌ := (T.σ 0 (T.σ 0 x), stdSimplex.objEquiv.symm (𝟙 _))
  have hone : ∀ j : Fin 3, (T ⊗ Δ[2] : SSet.{w}).δ j two = (T ◁ stdSimplex.δ j).app _ one :=
    fun j => Prod.ext (by
      change T.δ j (T.σ 0 (T.σ 0 x)) = T.σ 0 x
      simp only [SimplicialObject.δ, SimplicialObject.σ, ← ConcreteCategory.comp_apply,
        ← T.map_comp, ← op_comp]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => T.map φ.op x) (Subsingleton.elim _ _)) rfl
  obtain ⟨hs, ht⟩ := app_eq_valueOver σ hσ two
  let s : partPoints (I.toStages hW u hu hub) triangle.{w} ⟶ E := valueOver σ hσ two
  let tri : CorrespondenceSimplex (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) p
    (op ⦋2⦌) := ⟨triangle.{w}, s, hs⟩
  have hr : ∀ j : Fin 3, (correspondenceFamily _ _ p).δ j tri =
      (T ◁ stdSimplex.δ j ≫ σ).app (op ⦋1⦌) one := fun j => by
    rw [NatTrans.comp_app_apply, ← hone, δ_naturality_apply, ht]
    rfl
  obtain ⟨v, hv, hx⟩ := exists_eq_mk (h.app (op ⦋1⦌) one) (τ := lastFace.{w} ⋙ D.toBase)
    ((chain_eq h hh one).trans (congrArg (· ⋙ D.toBase)
      (chain_ext fun k => by fin_cases k <;> rfl)))
  obtain ⟨hv', hx'⟩ := app_eq_valueOver h hh one
  have hl : ∀ z : SubOperation D.positions lastFace.{w}, D.IsLossless z := fun z =>
    D.isLossless_of_ne (by
      rcases z with ⟨_, l, _⟩
      fin_cases l <;> exact nofun)
  have e₀ : (correspondenceFamily _ _ p).δ 0 tri =
      (⟨lastFace.{w}, D.toBasePoints hκ lastFace.{w} ≫ v,
        D.isCorrespondenceSection_toBasePoints hκ hv hl⟩ : CorrespondenceSimplex _ _ p (op ⦋1⦌)) :=
    (hr 0).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) one).trans
      (toBasePoints_congr hκ (chain_ext fun k => by fin_cases k <;> rfl) (hx'.symm.trans hx)))
  have hfirst : ∀ e, IsCoCartesianEdge p
      ((facePoints (I.toStages hW u hu hub) 2 ≫ s).app (op ⦋1⦌) e) := by
    let Good := fun y : CorrespondenceSimplex (I.toStages hW u hu hub)
      (I.toPoints hW u hu hub ≫ β) p (op ⦋1⦌) => ∀ e, IsCoCartesianEdge p (y.2.1.app (op ⦋1⦌) e)
    refine (congrArg Good ((hr 2).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₂ _) one))).mpr fun e => ?_
    rcases D.mem_kept_or_dropped e with he | he
    · refine (congrArg (IsCoCartesianEdge p) (D.splitSection_kept he)).mpr ?_
      obtain ⟨_, hi₁⟩ := app_eq_valueOver i hi₀ (T.σ 0 x)
      exact (congrArg (fun y : CorrespondenceSimplex ω β p (op ⦋1⦌) =>
        ∀ e, IsCoCartesianEdge p (y.2.1.app (op ⦋1⦌) e))
          ((σ_naturality_apply i 0 x).symm.trans hi₁)).mp (isCoCartesianEdge_σ_vertex _) _
    · exact (congrArg (IsCoCartesianEdge p) (D.splitSection_dropped he)).mpr (hs₁ _)
  have hu₀ : IsUniversalEdge _ _ p ((correspondenceFamily _ _ p).δ 0 tri) := by
    refine (congrArg (IsUniversalEdge _ _ p) e₀).mpr fun r => ?_
    exact I.isUniversalValue_toBasePoints hW u hu hub hp.1 rfl rfl hl hv _ rfl r
      ((congrArg (IsUniversalEdge ω β p) hx).mp (huniv x) r)
  have hlong : IsUniversalEdge _ _ p ((correspondenceFamily _ _ p).δ 1 tri) := by
    intro r
    obtain rfl : r = I.output := I.eq_output r
    refine (isUniversalValue_restrict_iff (SimplexCategory.δ (n := 1) 1).toOrderHom hs _).2 ?_
    exact I.isUniversalValue_middle hW u hu hub hs hp hfirst hv
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 e₀).2).symm)
      ((isUniversalValue_restrict_iff (SimplexCategory.δ (n := 1) 0).toOrderHom hs _).1
        (hu₀ I.output)) (hsupp x v hv hx)
  exact I.isUniversalValue_fromForgetPoints hW u hu hub hp.1 rfl rfl
    (fun _ => longPair_obj_ne _) hu' _ _ rfl c ((congrArg (IsUniversalEdge _ _ p)
      ((hr 1).trans (app_eq_valueOver _ hL one).choose_spec)).mp hlong c)

end SingleInsertion

end InsertionData

end LanglandsTheory

end
