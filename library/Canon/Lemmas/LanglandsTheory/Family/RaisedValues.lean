import Canon.Lemmas.LanglandsTheory.Family.PartPointsGlue
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitExtension

/-!
# Values over an operator from values at its end and an arrow at each output

For one operator a lift of the move that raises levels to `1` leads from the parts with last level
`1` to those at the end.  Values on the spaces of the parts at the end, with values along the
interval on the spaces of the parts at the start that end at their pullbacks, extend to the
homotopy of all points over those parts.

## Main definitions and results

* `LanglandsTheory.startPart`, `LanglandsTheory.endPart`: the parts of an output at the two levels.
* `LanglandsTheory.exists_raisedValues`: the extension.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {σ : ComposableArrows O 1}

/-- The part of an output with its level at the start. -/
abbrev startPart (c : Fin (π.obj (σ.obj 1)).card) : SubOperation π σ :=
  ⟨0, 0, 1, le_rfl, Fin.zero_le _, c⟩

/-- The part of an output at the end. -/
abbrev endPart (c : Fin (π.obj (σ.obj 1)).card) : SubOperation π σ :=
  ⟨1, 1, 1, le_rfl, le_rfl, c⟩

/-- The map from the part at the start to the part at the end. -/
def pushHom (c : Fin (π.obj (σ.obj 1)).card) : startPart c ⟶ endPart c :=
  ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _ _⟩

/-- Parts at the start with a map between them have one output. -/
theorem eq_of_startPart_hom {c c' : Fin (π.obj (σ.obj 1)).card} (f : startPart c ⟶ startPart c') :
    c = c' :=
  (Option.some_injective _ ((positionMap_map_self f.last_le c').symm.trans f.map_root)).symm

/-- Parts at the end with a map between them have one output. -/
theorem eq_of_endPart_hom {c c' : Fin (π.obj (σ.obj 1)).card} (f : endPart c ⟶ endPart c') :
    c = c' :=
  (Option.some_injective _ ((positionMap_map_self f.last_le c').symm.trans f.map_root)).symm

/-- A part of level `1` raised to `1` is the part at the end. -/
theorem raiseMap_eq_endPart (x : (highParts 1 : Set (SubOperation π σ))) :
    ∃ c, raiseMap x = endPart c := by
  obtain ⟨⟨f, l, la, h₁, h₂, r⟩, hx⟩ := x
  obtain rfl : la = 1 := le_antisymm (Fin.le_last la) hx
  refine ⟨r, ?_⟩
  have e : ∀ i : Fin 2, max i 1 = 1 := by decide
  simp [raiseMap, e]

variable (ω σ) in
/-- The points over the parts with last level `1`. -/
abbrev endingPoints : (partPoints ω σ).Subcomplex :=
  (partsIn σ (highParts 1)).preimage (pullback.fst _ ω)

variable (ω) in
/-- The space of a part with last level `1` among those points. -/
def toEndingPoints {x : SubOperation π σ} (hx : (1 : Fin 2) ≤ x.last) :
    partSpace ω x ⟶ (endingPoints ω σ : SSet.{w}) :=
  Subcomplex.lift (toPoints ω σ x) (by
    rintro d _ ⟨v, rfl⟩ i
    rw [fst_toPoints_obj]
    exact hx)

variable {H : (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⊗ Δ[1] ⟶ partPoints ω σ}
  (hH : IsMoveLift (partsToBase ω β σ) (isMove_raiseMap (k := 1)) H)

variable (β) in
/-- The points over the parts with last level `1`, as those the move is defined on. -/
def toHighPoints : (endingPoints ω σ : SSet.{w}) ⟶
    (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) :=
  Subcomplex.lift (endingPoints ω σ).ι (by rintro d _ ⟨z, rfl⟩; exact z.2)

/-- The moved points of the space of a part. -/
abbrev movedSpace (H : (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⊗ Δ[1] ⟶
    partPoints ω σ) {x : SubOperation π σ} (hx : (1 : Fin 2) ≤ x.last) :
    partSpace ω x ⊗ Δ[1] ⟶ partPoints ω σ :=
  (toEndingPoints ω hx ≫ toHighPoints β) ▷ Δ[1] ≫ H

include hH in
/-- The moved points stay over parts with last level `1`. -/
theorem mem_endingPoints {d : SimplexCategoryᵒᵖ}
    (z : ((pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⊗ Δ[1]).obj d) :
    H.app d z ∈ (endingPoints ω σ).obj d :=
  hH.mem_pointsOverParts z (fun _ h => h) z.1.2

include hH in
/-- At the end of the interval the moved points lie over parts at the end. -/
theorem raised_mem_endParts {d : SimplexCategoryᵒᵖ}
    (z : ((pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⊗ Δ[1]).obj d)
    (hz : ∀ i, stdSimplex.asOrderHom z.2 i = 1) :
    H.app d z ∈ ((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)).obj d := fun i => by
  obtain ⟨c, hc⟩ := raiseMap_eq_endPart (π := π) ⟨_, z.1.2 i⟩
  refine ⟨c, (Eq.trans ?_ hc).symm⟩
  refine (hH.obj_app z i).trans ?_
  rw [hz i, moveObj_one]
  rfl

include hH in
/-- **Extension along the raising.** Values at the end and along the interval at the start extend
to the homotopy, ending at the values of the raised points. -/
theorem exists_raisedValues [Quasicategory B] (hp : InnerFibration p)
    (F : (((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω) :
      (partPoints ω σ).Subcomplex) : SSet.{w}) ⟶ E)
    (hF : F ≫ p = Subfunctor.ι _ ≫ partPoints.base ω β σ)
    (hFe : ∀ e, IsCoCartesianEdge p (F.app (op ⦋1⦌) e))
    (Φ : ∀ c : Fin (π.obj (σ.obj 1)).card, partSpace ω (startPart c) ⊗ Δ[1] ⟶ E)
    (hΦ : ∀ c, Φ c ≫ p = movedSpace H (x := startPart c) le_rfl ≫ partPoints.base ω β σ)
    (hΦ₁ : ∀ c (d : SimplexCategoryᵒᵖ) (v : (partSpace ω (startPart c)).obj d) (hm : _),
      (ι₁ ≫ Φ c).app d v =
        F.app d ⟨(ι₁ ≫ movedSpace H (x := startPart c) le_rfl).app d v, hm⟩) :
    ∃ l : Δ[1] ⊗ (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⟶ E,
      l ≫ p = lift (snd _ _) (fst _ _) ≫ H ≫ partPoints.base ω β σ ∧
      (∀ (c : _) (d : SimplexCategoryᵒᵖ) (v : (partSpace ω (startPart c)).obj d)
        (t : (Δ[1] : SSet.{w}).obj d),
          l.app d (t, (toEndingPoints ω (x := startPart c) le_rfl ≫ toHighPoints β).app d v) =
            (Φ c).app d (v, t)) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (z : _) (t : (Δ[1] : SSet.{w}).obj d)
        (_ : z.1 ∈ ((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)).obj d)
        (hm : H.app d (z, t) ∈
          ((partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)).obj d),
        l.app d (t, z) = F.app d ⟨H.app d (z, t), hm⟩) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (z : _) (t : (Δ[1] : SSet.{w}).obj d)
        (ht : ∀ i, stdSimplex.asOrderHom t i = 1),
        l.app d (t, z) = F.app d ⟨H.app d (z, t), raised_mem_endParts hH (z, t) ht⟩) ∧
      ∀ u : (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) _⦋0⦌,
        (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ u.1).obj 0).level = 1 →
        IsCoCartesianEdge p (l.app _ (stdSimplex.objEquiv.symm (𝟙 _),
          (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}).σ 0 u)) ∧
        E.IsInvertibleEdge (l.app _ (stdSimplex.objEquiv.symm (𝟙 _),
          (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}).σ 0 u)) := by
  have := quasicategory_tensor_NFin B
  have := hp
  have : Quasicategory E := quasicategory_of_innerFibration p
  let q := partsToBase ω β σ
  let P : SSet.{w} := (pointsOverParts q (highParts 1) : SSet.{w})
  let ZP : (partPoints ω σ).Subcomplex :=
    (partsIn σ (Set.range endPart)).preimage (pullback.fst _ ω)
  let t₁ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let Hm : Δ[1] ⊗ P ⟶ partPoints ω σ := lift (snd _ _) (fst _ _) ≫ H
  let v := Hm ≫ partPoints.base ω β σ
  have hbase : ∀ {d : SimplexCategoryᵒᵖ} (z : (P ⊗ Δ[1]).obj d),
      (∀ i, (1 : Fin 2) ≤ ((q.app d z.1.1).1.obj i).level) →
      (partPoints.base ω β σ).app d (H.app d z) =
        (partPoints.base ω β σ).app d (H.app d (z.1, (SSet.const t₁ : P ⟶ Δ[1]).app d z.1)) := by
    intro d z hz
    rw [← partsBase_partsToBase]
    exact partsBase_raise_eq hH z.1 z.2 _ (fun _ => rfl) hz
  let w : P ⟶ E := Subcomplex.lift (lift (SSet.const t₁) (𝟙 P) ≫ Hm)
    (by rintro d _ ⟨z, rfl⟩; exact raised_mem_endParts hH _ fun _ => rfl) ≫ F
  have hw : ∀ {d : SimplexCategoryᵒᵖ} (z : P.obj d), p.app d (w.app d z) =
      v.app d ((SSet.const t₁ : P ⟶ Δ[1]).app d z, z) := fun {d} z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hF d) _
  -- the values at the start and at the end
  obtain ⟨gL, hgL⟩ := exists_desc_parts (ω := ω) (x := fun c : ULift.{w} _ => startPart (π := π) c.down)
    (fun i j f => ULift.ext _ _ (eq_of_startPart_hom f)) fun c => Φ c.down
  let LQ : (partPoints ω σ).Subcomplex := (partsIn σ (Set.range
    fun c : ULift.{w} _ => startPart (π := π) (σ := σ) c.down)).preimage (pullback.fst _ ω)
  let U₀ : P.Subcomplex := LQ.preimage (pointsOverParts q (highParts 1)).ι
  let U₁ : P.Subcomplex := ZP.preimage (pointsOverParts q (highParts 1)).ι
  let toLQ : ((U₀.preimage (snd (Δ[1] : SSet.{w}) P) : (Δ[1] ⊗ P).Subcomplex) : SSet.{w}) ⟶
      (LQ : SSet.{w}) ⊗ Δ[1] :=
    lift (Subcomplex.lift (Subfunctor.ι _ ≫ snd _ _ ≫ (pointsOverParts q (highParts 1)).ι)
      (by rintro d _ ⟨z, rfl⟩; exact z.2)) (Subfunctor.ι _ ≫ fst _ _)
  obtain ⟨K', hKL, hKZ⟩ := exists_desc_sup (U₀.preimage (snd (Δ[1] : SSet.{w}) P))
    (U₁.preimage (snd (Δ[1] : SSet.{w}) P)) (toLQ ≫ gL)
    (Subcomplex.lift (Subfunctor.ι _ ≫ Hm) (by
      rintro d _ ⟨z, rfl⟩ i
      obtain ⟨c, hc⟩ := z.2 i
      have hfix : raiseMap (⟨endPart c, show (1 : Fin 2) ≤ _ from le_rfl⟩ :
          (highParts 1 : Set (SubOperation π σ))) =
          endPart c := rfl
      refine ⟨c, Eq.symm ((hH.obj_app (z.1.2, z.1.1) i).trans ?_)⟩
      rw [moveObj]
      split_ifs
      · exact hc.symm
      · exact (congrArg raiseMap (Subtype.ext hc.symm)).trans hfix) ≫ F)
    fun d z h h' => by
      obtain ⟨c, hc⟩ := h 0
      obtain ⟨c', hc'⟩ := h' 0
      exact absurd (congrArg SubOperation.level (hc'.trans hc.symm)) Fin.zero_lt_one.ne'
  let V : P.Subcomplex := ⨆ u : {u : P _⦋0⦌ // u ∉ (U₀ ⊔ U₁).obj _}, Subcomplex.ofSimplex u.1
  have hnot : ∀ {d : SimplexCategoryᵒᵖ} (z : P.obj d), z ∉ (U₀ ⊔ U₁).obj d →
      ((q.app d z.1).1.obj (Fin.last _)).level = 1 := fun {d} z hz => by
    refine (Fin.eq_one_of_ne_zero _) fun h => hz (Or.inl fun i => ?_)
    have hlev := le_antisymm
      ((((q.app d z.1).1.map (homOfLE (Fin.le_last i))).level_le).trans h.le) (Fin.zero_le _)
    obtain ⟨⟨f, l, la, h₁, h₂, r⟩, hx⟩ :
        ∃ x, ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z.1).obj i = x :=
      ⟨_, rfl⟩
    obtain rfl : l = 0 := (congrArg SubOperation.level hx).symm.trans hlev
    obtain rfl : f = 0 := le_antisymm h₁ (Fin.zero_le _)
    obtain rfl : la = 1 := le_antisymm (Fin.le_last _)
      ((z.2 i).trans (congrArg SubOperation.last hx).le)
    exact ⟨⟨r⟩, hx.symm⟩
  have hV : ∀ {d : SimplexCategoryᵒᵖ} {z : P.obj d}, z ∈ V.obj d → ∀ i : Fin (d.unop.len + 1),
      ((q.app d z.1).1.obj i).level = 1 ∧
        P.map (SimplexCategory.const ⦋0⦌ d.unop i).op z ∉ (U₀ ⊔ U₁).obj _ := fun {d z} hz i => by
    simp only [V, Subfunctor.iSup_obj, Set.mem_iUnion] at hz
    obtain ⟨⟨u, hu⟩, hz⟩ := hz
    obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
    refine ⟨(congrArg SubOperation.level ((obj_map q θ.op u.1 i).trans
      (congrArg (q.app _ u.1).1.obj (Subsingleton.elim (α := Fin 1) _ _)))).trans (hnot u hu), ?_⟩
    rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim
      (SimplexCategory.const ⦋0⦌ d.unop i ≫ θ) (𝟙 _), op_id, Functor.map_id_apply]
    exact hu
  let RU : (Δ[1] ⊗ P).Subcomplex :=
    U₀.preimage (snd (Δ[1] : SSet.{w}) P) ⊔ U₁.preimage (snd (Δ[1] : SSet.{w}) P)
  let RV : (Δ[1] ⊗ P).Subcomplex := V.preimage (snd _ _)
  obtain ⟨K, hKU, hKV⟩ := exists_desc_sup RU RV K' (RV.ι ≫ snd _ _ ≫ w) fun d z h h' =>
    absurd (h.elim (fun h => Or.inl (U₀.map _ h)) fun h => Or.inr (U₁.map _ h))
      (hV h' 0).2
  let A : P.Subcomplex := (U₀ ⊔ U₁) ⊔ V
  let g : Δ[1] ⊗ (A : SSet.{w}) ⟶ E :=
    Subcomplex.lift (Δ[1] ◁ A.ι) (B := RU ⊔ RV)
      (by rintro d _ ⟨x, rfl⟩; exact x.2.2) ≫ K
  have hA : ∀ u : P _⦋0⦌, u ∈ A.obj (op ⦋0⦌) := fun u => by
    by_cases hu : u ∈ (U₀ ⊔ U₁).obj _
    · exact Or.inl hu
    · refine Or.inr ?_
      simp only [V, Subfunctor.iSup_obj, Set.mem_iUnion]
      exact ⟨⟨u, hu⟩, Subcomplex.mem_ofSimplex_obj _⟩
  -- the start at a point from the space of a part at the start
  have hstart : ∀ {d : SimplexCategoryᵒᵖ} (z : P.obj d), z ∈ U₀.obj d →
      ∃ (c : _) (v : (partSpace ω (startPart (π := π) c)).obj d),
        (toEndingPoints ω (x := startPart c) le_rfl ≫ toHighPoints β).app d v = z := by
    intro d z hz
    obtain ⟨c, hc⟩ := hz 0
    obtain ⟨v, hv⟩ := exists_toPoints_eq z.1 (x := startPart c.down) fun k => by
      obtain ⟨c', hc'⟩ := hz k
      exact hc'.symm.trans (congrArg startPart (eq_of_startPart_hom (eqToHom hc ≫
        ((pullback.fst _ ω).app d z.1).map (homOfLE (Fin.zero_le k)) ≫ eqToHom hc'.symm)).symm)
    exact ⟨c.down, v, Subtype.ext hv⟩
  have hgA : ∀ (c : _) (d : SimplexCategoryᵒᵖ) (v : (partSpace ω (startPart c)).obj d)
      (t : (Δ[1] : SSet.{w}).obj d) (hm : _),
      g.app d (t, ⟨(toEndingPoints ω (x := startPart c) le_rfl ≫ toHighPoints β).app d v, hm⟩) =
        (Φ c).app d (v, t) := by
    intro c d v t hm
    have hmem : (toEndingPoints ω (x := startPart c) le_rfl ≫ toHighPoints β).app d v ∈
        U₀.obj d := fun i => ⟨⟨c⟩, (fst_toPoints_obj _ v i).symm⟩
    exact ((hKU d (t, _) (Or.inl hmem)).trans (hKL d (t, _) hmem)).trans (hgL ⟨c⟩ d v t _)
  have hgp : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj d) (z : (A : SSet.{w}).obj d),
      p.app d (g.app d (t, z)) = v.app d (t, z.1) := by
    intro d t ⟨z, hz⟩
    rcases hz with (hz | hz) | hz
    · obtain ⟨c, y, rfl⟩ := hstart z hz
      refine (congrArg (p.app d) (hgA c d y t _)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hΦ c) d)
        ((y, t) : (partSpace ω (startPart c) ⊗ Δ[1]).obj d)
    · refine (congrArg (p.app d) ((hKU d (t, z) (Or.inr hz)).trans (hKZ d (t, z) hz))).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hF d) _
    · refine (congrArg (p.app d) (hKV d (t, z) hz)).trans ((hw z).trans ?_)
      exact (hbase (z, t) fun i => (hV hz i).1.ge).symm
  -- the components at points of level `1`
  let s₀₁ : (Δ[1] : SSet.{w}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hcomp : ∀ u : P _⦋0⦌, ((q.app _ u.1).1.obj 0).level = 1 →
      IsCoCartesianEdge p (g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩)) ∧
      E.IsInvertibleEdge (g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩)) := by
    intro u hu
    have hzl : ∀ i, (1 : Fin 2) ≤ ((q.app _ (P.σ 0 u).1).1.obj i).level := fun i => by
      change (1 : Fin 2) ≤ ((q.app _ ((partPoints ω σ).map (SimplexCategory.σ 0).op u.1)).1.obj i).level
      rw [obj_map]
      exact hu.ge.trans (le_of_eq (congrArg (fun i => ((q.app _ u.1).1.obj i).level)
        (Subsingleton.elim (α := Fin 1) _ _)))
    have hco : IsCoCartesianEdge p (g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩)) := by
      rcases hA u with (huU | huU) | huV
      · obtain ⟨c, hc⟩ := huU 0
        exact absurd ((congrArg SubOperation.level hc).trans hu) Fin.zero_lt_one.ne
      · have hm : P.σ 0 u ∈ U₁.obj _ := U₁.map _ huU
        rw [show g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩) = _ from
          (hKU _ (s₀₁, P.σ 0 u) (Or.inr hm)).trans (hKZ _ (s₀₁, P.σ 0 u) hm)]
        exact hFe _
      · rw [show g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩) = _ from
          hKV _ (s₀₁, P.σ 0 u) (V.map _ huV)]
        exact isCoCartesianEdge_app_σ hp w u
    refine ⟨hco, IsCoCartesianEdge.isInvertibleEdge_of_base hp (Edge.mk' _) hco ?_⟩
    refine (congrArg (fun b => (B ⊗ NFin.{w}).IsInvertibleEdge b) (((hgp s₀₁
      ((A : SSet.{w}).σ 0 ⟨u, hA u⟩)).trans
      (hbase (P.σ 0 u, s₀₁) hzl)).trans
      (σ_naturality_apply v 0 ((t₁, u) : (Δ[1] ⊗ P) _⦋0⦌)))).mpr ?_
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨l, hlA, hl₁, hlv⟩ := exists_lift_homotopy_one (p := p) A hA g w v (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨z, (hz | hz) | hz⟩
      · obtain ⟨c, y, rfl⟩ := hstart z hz
        exact (hgA c d y _ _).trans (hΦ₁ c d y _)
      · exact (hKU d ((SSet.const t₁ : P ⟶ Δ[1]).app d z, z) (Or.inr hz)).trans (hKZ d _ hz)
      · exact hKV d ((SSet.const t₁ : P ⟶ Δ[1]).app d z, z) hz)
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => hgp z.1 z.2))
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => hw z))
    (fun m b _ hbA => by
      let u : P _⦋0⦌ := P.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b
      have hu : ((q.app _ u.1).1.obj 0).level = 1 :=
        (congrArg SubOperation.level
          (obj_map q (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1 0)).trans
          (hnot b fun h => hbA (Or.inl h))
      obtain ⟨I⟩ := (hcomp u hu).2
      exact ⟨I.ofEq ((SSet.yonedaEquiv_comp _ g).trans
        (congrArg (fun z => g.app _ z) (yonedaEquiv_lift_id_const _))).symm⟩)
  have hlA' : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{w}).obj d) (z : P.obj d)
      (h : z ∈ A.obj d), l.app d (t, z) = g.app d (t, ⟨z, h⟩) := fun {d} t z h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hlA d)
      ((t, ⟨z, h⟩) : (Δ[1] ⊗ (A : SSet.{w})).obj d)
  refine ⟨l, hlv.trans (Category.assoc _ _ _), fun c d y t => ?_, fun d z t hz hm => ?_,
    fun d z t ht => ?_, fun u hu => ?_⟩
  · have hm : (toEndingPoints ω (x := startPart c) le_rfl ≫ toHighPoints β).app d y ∈ A.obj d :=
      Or.inl (Or.inl fun i => ⟨⟨c⟩, (fst_toPoints_obj _ y i).symm⟩)
    exact (hlA' t _ hm).trans (hgA c d y t hm)
  · exact (hlA' t z (Or.inl (Or.inr hz))).trans
      ((hKU d (t, z) (Or.inr hz)).trans (hKZ d (t, z) hz))
  · obtain rfl : t = (SSet.const t₁ : P ⟶ Δ[1]).app d z :=
      SSet.stdSimplex.ext _ _ fun i => ht i
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ d) z
  · rw [show l.app _ (s₀₁, P.σ 0 u) = g.app _ (s₀₁, (A : SSet.{w}).σ 0 ⟨u, hA u⟩) from
      hlA' s₀₁ _ _]
    exact hcomp u hu

end LanglandsTheory
