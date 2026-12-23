/-
Diagrams of the shape of a preorder in the ordered set `false ≤ true`.
-/
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.EmptySource
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherFusion.GappedBoundary.OrderColimit

/-!
# Monotone diagrams in `false ≤ true`

A diagram of the shape of a preorder `P` in `false ≤ true` is given by its values at the elements
of `P`. There is one transformation from one to another if the values go up, and none otherwise.
So for a pair of elements with a common bound, the bound with value the larger one is the colimit.

## Main results

* `HigherFusion.OrderJoin.nonempty_isTerminal_homSpace`: values going up.
* `HigherFusion.OrderJoin.isEmpty_homSpace`: a value going down.
-/

noncomputable section

namespace HigherFusion.OrderJoin

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace Limits BoolOrder

variable (P : Type) [Preorder P]

/-- The chains of `P`. -/
abbrev cells : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ Type :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve P

/-- A preorder as a shape. -/
abbrev shape : NUpleSimplicialSpace.{0} 1 := cells P ⋙ discrete

/-- The diagrams of that shape in `false ≤ true`. -/
abbrev diagrams : NUpleSimplicialSpace.{0} 1 := coherentHom (𝟭 _) (shape P) orderSpace

variable {P}

/-- The constant chain at an element. -/
def constChain (p : P) (K : (Fin 1 → SimplexCategory)ᵒᵖ) : (cells P).obj K :=
  (Functor.const _).obj p

/-- The element of a diagram index at which values are read. -/
def topCell (p : P) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    ((shape P ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj K.unop)).obj K) _⦋0⦌ :=
  (constChain p K, ULift.up (Quot.mk _ (𝟙 K.unop)))

/-- The value of a diagram at an element. -/
def value (p : P) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (diagrams P).obj K ⟶ orderSpace.obj K :=
  coherentNat.evalAt (F := shape P ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj K.unop))
    (G := orderSpace) K (topCell p K)

/-- Values are natural. -/
theorem map_value (p : P) {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} (v : K ⟶ K') :
    (diagrams P).map v ≫ value p K' = value p K ≫ orderSpace.map v := by
  refine Eq.trans ?_ (coherentNat.evalAt_map
    (F := shape P ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj K.unop)) (G := orderSpace)
    v (hasConstantPaths_discrete _) (topCell p K))
  change coherentNat.precomp _ _ ≫ coherentNat.evalAt _ _ = _
  refine (coherentNat.precomp_evalAt _ K' _).trans (congrArg (coherentNat.evalAt K') ?_)
  exact Prod.ext rfl (congrArg ULift.up (congrArg (Quot.mk _)
    ((Category.id_comp v.unop).trans (Category.comp_id v.unop).symm)))

/-- A vertex of a multi-index. -/
def vertex (K : (Fin 1 → SimplexCategory)ᵒᵖ) (i : Fin ((K.unop 0).len + 1)) :
    K ⟶ op (zeroIndex 1) :=
  Quiver.Hom.op (show zeroIndex 1 ⟶ K.unop from fun j =>
    SimplexCategory.const ⦋0⦌ (K.unop j) ((Subsingleton.elim 0 j) ▸ i))

/-- A diagram is determined by its values. -/
theorem eq_of_value (K : (Fin 1 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (φ ψ : ((diagrams P).obj K).obj Δ) (e : ∀ p, (value p K).app Δ φ = (value p K).app Δ ψ) :
    φ = ψ := by
  let F := shape P ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj K.unop)
  refine Subtype.ext (funext fun n => funext fun σ => discrete_hom_ext ?_)
  rintro ⟨x, t, κ⟩
  rw [discrete_app (Q := orderCells) φ.2 σ x t κ, discrete_app (Q := orderCells) ψ.2 σ x t κ]
  refine congrArg (orderCells.map σ.hom) ?_
  let at' (ω : ((diagrams P).obj K).obj Δ) (d : (Fin 1 → SimplexCategory)ᵒᵖ)
      (y : F.obj d _⦋0⦌) : ComposableArrows Bool (d.unop 0).len :=
    (ω.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌) (y, SSet.stdSimplex.obj₀Equiv.symm 0, κ)
  have hk : ∀ p, at' φ K (topCell p K) = at' ψ K (topCell p K) := fun p => by
    have k := congrArg (fun θ => θ.app (op ⦋0⦌) κ)
      (SSet.yonedaEquiv.injective (e p) : φ.1.evalAt K (topCell p K) = ψ.1.evalAt K (topCell p K))
    have hl : ∀ ω : ((diagrams P).obj K).obj Δ,
        (ω.1.evalAt K (topCell p K)).app (op ⦋0⦌) κ = at' ω K (topCell p K) := fun ω =>
      congrArg ((ω.1 0 (ComposableArrows.mk₀ K)).app (op ⦋0⦌))
        (Prod.ext (const_app_zero_eq (X := SSet.stdSimplex.obj Δ.unop) (topCell p K) κ) (Prod.ext
          (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)) rfl))
    rwa [hl, hl] at k
  change at' φ σ.left x = at' ψ σ.left x
  generalize σ.left = d at x ⊢
  obtain ⟨u, ⟨f⟩⟩ := x
  induction f using Quot.ind with | _ f
  refine CategoryTheory.ComposableArrows.ext (fun i => ?_) fun _ _ => Subsingleton.elim _ _
  let p : P := (show ComposableArrows P (d.unop 0).len from u).obj i
  have hg : (F.map (f.op ≫ vertex d i)).app (op ⦋0⦌) (topCell p K) =
      (F.map (vertex d i)).app (op ⦋0⦌) ((u, ULift.up (Quot.mk _ f)) : F.obj d _⦋0⦌) := by
    refine Prod.ext ?_ (congrArg ULift.up (congrArg (Quot.mk _) ?_))
    · exact ComposableArrows.ext₀ rfl
    · exact (Category.comp_id _).trans rfl
  have hm : ∀ ω : ((diagrams P).obj K).obj Δ,
      orderCells.map (vertex d i) (at' ω d (u, ULift.up (Quot.mk _ f))) =
        orderCells.map (f.op ≫ vertex d i) (at' ω K (topCell p K)) := fun ω => by
    refine (discrete_app_map (Q := orderCells) ω.2 (vertex d i) _ κ).symm.trans ?_
    rw [← hg]
    exact discrete_app_map (Q := orderCells) ω.2 (f.op ≫ vertex d i) _ κ
  exact congrArg (fun c : ComposableArrows Bool 0 => c.obj 0)
    ((hm φ).trans ((congrArg (orderCells.map _) (hk p)).trans (hm ψ).symm))

/-- The spaces of diagrams have only constant paths. -/
theorem hasConstantPaths_diagrams (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((diagrams P).obj K) := by
  intro W Φ
  ext Δ w
  exact eq_of_value K Δ _ _ fun p =>
    congrArg (fun θ => θ.app Δ w) (hasConstantPaths_discrete _ W (Φ ≫ value p K))

/-- The number of a value at one object. -/
def bit (p : P) (c : (diagrams P).Obj) : Bool :=
  (show ComposableArrows Bool 0 from (value p (op (zeroIndex 1))).app (op ⦋0⦌) c).obj 0

/-- The strict diagram of a monotone map. -/
def ofMonotone (g : P →o Bool) : shape P ⟶ orderSpace :=
  Functor.whiskerLeft (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op
    (Functor.whiskerRight (nerveMap g.monotone.functor) discrete)

/-- The value at an object is evaluation on the spaces of objects. -/
theorem value_zero (p : P) :
    value p (op (zeroIndex 1)) = coherentHom.evalAt (𝟭 _) (F := shape P) (G := orderSpace)
      (op (zeroIndex 1)) (constChain p (op (zeroIndex 1))) :=
  congrArg (coherentNat.evalAt (op (zeroIndex 1)))
    (Prod.ext rfl (congrArg ULift.up (congrArg (Quot.mk _) (hom_zeroIndex_ext _ _))))

/-- The values of the diagram of a monotone map. -/
theorem bit_ofMonotone (g : P →o Bool) (p : P) :
    bit p ((coherentNat.precomp (fst (shape P) _) orderSpace).app (op ⦋0⦌)
      (coherentNat.ofNatTrans (ofMonotone g))) = g p := by
  refine (congrArg (fun c : ComposableArrows Bool 0 => c.obj 0) ((congrArg (fun θ => θ.app (op ⦋0⦌)
    (coherentNat.ofNatTrans (ofMonotone g))) (coherentNat.precomp_evalAt
      (fst (shape P) (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj (zeroIndex 1)))
        (G := orderSpace) (op (zeroIndex 1)) (topCell p (op (zeroIndex 1))))).trans
    (coherentNat.evalAt_ofNatTrans _ _ _))).trans ?_
  rfl

/-- A map of preorders, as a map of shapes. -/
def shapeMap {Q : Type} [Preorder Q] (g : Q →o P) : shape Q ⟶ shape P :=
  Functor.whiskerLeft (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op
    (Functor.whiskerRight (nerveMap g.monotone.functor) discrete)

/-- Restriction along a map of preorders reads the values at the images. -/
theorem bit_restrict {Q : Type} [Preorder Q] (g : Q →o P) (q : Q) (c : (diagrams P).Obj) :
    bit q (objMap (coherentHom.map (𝟭 _) rfl (shapeMap g) (𝟙 orderSpace) :
      diagrams P ⟶ diagrams Q) c) = bit (g q) c := by
  have h := congrArg (fun θ => θ.app (op ⦋0⦌) c) (coherentHom.map_evalAt
    (P := 𝟭 _) (P' := 𝟭 _) (F := shape P) (G := orderSpace) (F' := shape Q) (G' := orderSpace)
    (𝟭 _) rfl (shapeMap g) (𝟙 orderSpace) (op (zeroIndex 1)) (constChain q (op (zeroIndex 1))))
  refine congrArg (fun v : ComposableArrows Bool 0 => v.obj 0) (?_ : _ = _)
  rw [value_zero, value_zero]
  exact h.trans (congrArg (fun x => (coherentHom.evalAt (𝟭 _) (F := shape P) (G := orderSpace)
    (op (zeroIndex 1)) x).app (op ⦋0⦌) c) (ComposableArrows.ext₀ rfl))

/-- The transformation given by two monotone families, one below the other. -/
def arrowTrans (g g' : P →o Bool) (h : ∀ p, g p ≤ g' p) :
    shape P ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj oneIndex) ⟶ orderSpace where
  app d := (discrete.map (↾fun (z : (cells P).obj d ×
      ULift.{0} (Quot (CellRel (l := d.unop) (k := oneIndex)))) =>
    Quot.lift (fun f => (Monotone.functor (f := fun i : Fin ((d.unop 0).len + 1) =>
        if (f 0).toOrderHom i = 0 then g ((show ComposableArrows P (d.unop 0).len from z.1).obj i)
        else g' ((show ComposableArrows P (d.unop 0).len from z.1).obj i))
      (fun i j hij => by
        have hz := leOfHom ((show ComposableArrows P (d.unop 0).len from z.1).map (homOfLE hij))
        have hf := (f 0).toOrderHom.monotone hij
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact g.monotone hz
        · exact (g.monotone hz).trans (h _)
        · rw [h₂] at hf
          exact absurd (le_antisymm hf (Fin.zero_le _)) h₁
        · exact g'.monotone hz) : orderCells.obj d))
      (fun f f' hh => by
        obtain ⟨k, hk, -⟩ := hh
        have : f = f' := funext fun j => hk j (by omega)
        rw [this]) z.2.down) :
      (shape P ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj oneIndex)).obj d ⟶
        orderSpace.obj d)
  naturality d d' v := by
    ext Δ ⟨u, ⟨c⟩⟩
    induction c using Quot.ind with | _ f
    exact ComposableArrows.ext (fun i => rfl) fun _ _ => Subsingleton.elim _ _

/-- Values of a degenerate object. -/
theorem value_objPoint (p : P) (c : (diagrams P).Obj) :
    (value p (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).app (op ⦋0⦌)
      ((((diagrams P).objPoint c).app (op (zeroIndex 0))).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      orderCells.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
        (ComposableArrows.mk₀ (bit p c)) := by
  let v := (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  have h₁ : (((diagrams P).objPoint c).app (op (zeroIndex 0))).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = ((diagrams P).map v).app (op ⦋0⦌) c :=
    const_app_zero_eq _ _
  refine (congrArg ((value p _).app (op ⦋0⦌)) h₁).trans
    ((congrArg (fun θ => θ.app (op ⦋0⦌) c) (map_value p v)).trans (congrArg (orderCells.map v) ?_))
  exact ComposableArrows.ext₀ rfl

/-- The ends of an arrow of diagrams. -/
theorem value_end (p : P) (y : (diagrams P).obj (op oneIndex) _⦋0⦌) (i : Fin 2) :
    (value p (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).app (op ⦋0⦌)
      ((((diagrams P).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op (zeroIndex 0))).app
        (op ⦋0⦌) y) =
    orderCells.map (((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
      (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0))).op) ((value p (op oneIndex)).app (op ⦋0⦌) y) :=
  congrArg (fun θ => θ.app (op ⦋0⦌) y) (map_value p
    (K := op oneIndex) (K' := op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))
    (((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
      (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0))).op))

/-- If the values go up there is exactly one transformation. -/
theorem nonempty_isTerminal_homSpace (c c' : (diagrams P).Obj) (g g' : P →o Bool)
    (hc : ∀ p, bit p c = g p) (hc' : ∀ p, bit p c' = g' p) (h : ∀ p, g p ≤ g' p) :
    Nonempty (IsTerminal (((diagrams P).homSpace c c').obj (op (zeroIndex 0)))) := by
  let Y := diagrams P
  let f := (lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0))
  let z := (lift (Y.objPoint c) (Y.objPoint c')).app (op (zeroIndex 0))
  have hZ := (hasConstantPaths_diagrams (P := P)
      (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).tensor
    (hasConstantPaths_diagrams (P := P) (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))
  let a : Y.obj (op oneIndex) _⦋0⦌ := coherentNat.ofNatTrans (arrowTrans g g' h)
  let s₀ := SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 1)
  have ha : SSet.const a ≫ f = (z : Δ[0] ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    change ((SSet.const a ≫ f : Δ[0] ⟶ _).app (op ⦋0⦌) s₀) = z.app (op ⦋0⦌) s₀
    have hx : ∀ i : Fin 2,
        ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op (zeroIndex 0))).app
          (op ⦋0⦌) a = ((Y.objPoint (if i = 0 then c else c')).app (op (zeroIndex 0))).app
            (op ⦋0⦌) s₀ := fun i => by
      refine eq_of_value _ _ _ _ fun p => (value_end p a i).trans ?_
      rw [show (value p (op oneIndex)).app (op ⦋0⦌) a = _ from
        coherentNat.evalAt_ofNatTrans (arrowTrans g g' h) _ _]
      refine Eq.trans ?_ (value_objPoint p (if i = 0 then c else c')).symm
      refine ComposableArrows.ext₀ ?_
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, if_true]
      · exact (congrArg g rfl).trans (hc p).symm
      · exact (congrArg g' rfl).trans (hc' p).symm
    refine (congrArg (f.app (op ⦋0⦌)) (const_app_zero_eq a s₀)).trans ?_
    exact Prod.ext (hx 0) (hx 1)
  refine ⟨IsTerminal.ofUniqueHom
    (fun W => SSet.stdSimplex.isTerminalObj₀.from W ≫ hoPullback.lift (f := f) (g := z)
      (a := SSet.const a) (b := 𝟙 _) (ha.trans (Category.id_comp z).symm)) fun W m => ?_⟩
  have key : ∀ m' : W ⟶ hoPullback f z,
      (m' ≫ hoPullback.fst f z) ≫ f = SSet.stdSimplex.isTerminalObj₀.from W ≫ z := fun m' => by
    refine (Category.assoc _ _ _).trans ((congrArg (m' ≫ ·)
      (HasConstantPaths.hoPullback_condition hZ f z)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ z) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  let m₀ : W ⟶ hoPullback f z := SSet.stdSimplex.isTerminalObj₀.from W ≫
    hoPullback.lift (a := SSet.const a) (b := 𝟙 _) (ha.trans (Category.id_comp z).symm)
  have hfst : m ≫ hoPullback.fst f z = m₀ ≫ hoPullback.fst f z := by
    ext Δ w
    refine eq_of_value (op oneIndex) Δ _ _ fun p => ?_
    refine congrArg (fun θ : W ⟶ discrete.obj _ => θ.app Δ w) (discrete_hom_ext (φ :=
      (m ≫ hoPullback.fst f z) ≫ value p (op oneIndex)) (ψ := (m₀ ≫
          hoPullback.fst f z) ≫ value p (op oneIndex)) fun v => ?_)
    refine arrow_ext _ _ fun i => ?_
    refine (value_end p _ i).symm.trans
      (Eq.trans (congrArg ((value p _).app (op ⦋0⦌)) ?_) (value_end p _ i))
    have h₁ := congrArg (fun θ => θ.app (op ⦋0⦌) v) ((key m).trans (key m₀).symm)
    fin_cases i
    · exact congrArg Prod.fst h₁
    · exact congrArg Prod.snd h₁
  refine hoPullback.hom_ext hfst (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  have hp : ∀ m' : W ⟶ hoPullback f z, m' ≫ hoPullback.path f z =
      ((m' ≫ hoPullback.fst f z) ≫ f) ≫ pathSpace.const _ := fun m' => by
    refine ((congrArg (m' ≫ ·) ((Category.comp_id (hoPullback.path f z)).symm.trans
      (congrArg (hoPullback.path f z ≫ ·) (HasConstantPaths.ev_comp_const hZ 0).symm))).trans ?_)
    refine (congrArg (m' ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pathSpace.const _) (hoPullback.condition₀ f z).symm))).trans ?_
    simp only [Category.assoc]
  exact (hp m).trans ((congrArg (fun t => (t ≫ f) ≫ pathSpace.const _) hfst).trans (hp _).symm)

/-- If a value goes down there is no transformation. -/
theorem isEmpty_homSpace (c c' : (diagrams P).Obj) (p : P) (hc : bit p c = true)
    (hc' : bit p c' = false) : IsEmpty ((diagrams P).homSpace c c').Obj := by
  let Y := diagrams P
  let f := (lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0))
  let z := (lift (Y.objPoint c) (Y.objPoint c')).app (op (zeroIndex 0))
  have hZ := (hasConstantPaths_diagrams (P := P)
      (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).tensor
    (hasConstantPaths_diagrams (P := P) (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))
  refine ⟨fun t => ?_⟩
  let y : Y.obj (op oneIndex) _⦋0⦌ := (hoPullback.fst f z).app (op ⦋0⦌) t
  have hs : (hoPullback.snd f z).app (op ⦋0⦌) t = SSet.stdSimplex.obj₀Equiv.symm 0 :=
    SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have h₁ : f.app (op ⦋0⦌) y = z.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    (congrArg (fun θ => θ.app (op ⦋0⦌) t) (HasConstantPaths.hoPullback_condition hZ f z)).trans
      (congrArg (z.app (op ⦋0⦌)) hs)
  let v : ComposableArrows Bool 1 := (value p (op oneIndex)).app (op ⦋0⦌) y
  have e₀ : v.obj 0 = bit p c := congrArg (fun u : ComposableArrows Bool 0 => u.obj 0)
    ((value_end p y 0).symm.trans ((congrArg ((value p _).app (op ⦋0⦌))
      (congrArg Prod.fst h₁)).trans (value_objPoint p c)))
  have e₁ : v.obj 1 = bit p c' := congrArg (fun u : ComposableArrows Bool 0 => u.obj 0)
    ((value_end p y 1).symm.trans ((congrArg ((value p _).app (op ⦋0⦌))
      (congrArg Prod.snd h₁)).trans (value_objPoint p c')))
  have h₂ := leOfHom (v.map (homOfLE (Fin.zero_le 1)))
  rw [e₀, e₁, hc, hc'] at h₂
  exact absurd h₂ (by decide)

/-- Transformations between two diagrams are one or none, so a map between two such spaces is an
equivalence as soon as both are inhabited or neither is. -/
theorem isDwyerKanEquivalence_homSpace {Q : Type} [Preorder Q] (g : Q →o P)
    (c c' : (diagrams P).Obj) (u u' : P →o Bool) (hc : ∀ p, bit p c = u p)
    (hc' : ∀ p, bit p c' = u' p) (hup : (∀ p, u (g p) ≤ u' (g p)) → ∀ p, u p ≤ u' p) :
    IsDwyerKanEquivalence (homSpaceMap (coherentHom.map (𝟭 _) rfl (shapeMap g) (𝟙 orderSpace) :
      diagrams P ⟶ diagrams Q) c c') := by
  set R : diagrams P ⟶ diagrams Q :=
    coherentHom.map (𝟭 _) rfl (shapeMap g) (𝟙 orderSpace) with hR
  by_cases h : ∀ p, u p ≤ u' p
  · refine isDwyerKanEquivalence_of_forall_isTerminal _ (fun K => ?_) fun K => ?_ <;>
      obtain rfl : K = op (zeroIndex 0) := Opposite.unop_injective (funext fun i => i.elim0)
    · exact nonempty_isTerminal_homSpace c c' u u' hc hc' h
    · exact nonempty_isTerminal_homSpace _ _ (u.comp g) (u'.comp g)
        (fun q => (bit_restrict g q c).trans (hc _)) (fun q => (bit_restrict g q c').trans (hc' _))
        fun q => h _
  · obtain ⟨q, hq⟩ := not_forall.1 fun hh => h (hup hh)
    obtain ⟨-, hq₁, hq₂⟩ : ¬ u (g q) ≤ u' (g q) ∧ u (g q) = true ∧ u' (g q) = false :=
      ⟨hq, by revert hq; cases u (g q) <;> cases u' (g q) <;> simp⟩
    rw [IsDwyerKanEquivalence]
    have : IsEmpty (((diagrams Q).homSpace (objMap R c) (objMap R c')).obj
        (op (zeroIndex 0)) _⦋0⦌) :=
      isEmpty_homSpace _ _ q ((bit_restrict g q c).trans ((hc _).trans hq₁))
        ((bit_restrict g q c').trans ((hc' _).trans hq₂))
    have := isIso_of_isEmpty_vertices ((homSpaceMap R c c').app (op (zeroIndex 0)))
    exact isWeakEquivalence_of_isIso _

/-- The pairs of truth values other than `(false, false)`: two elements with a common bound. -/
abbrev Cone : Type :=
  {x : Bool × Bool // x ≠ (false, false)}

/-- The two elements under the bound. -/
abbrev TwoPoints : Type :=
  {x : Cone // x.1 ≠ (true, true)}

/-- The inclusion of the two elements. -/
def twoPointsIncl : TwoPoints →o Cone :=
  ⟨Subtype.val, fun _ _ h => h⟩

/-- The bound is larger. -/
theorem le_top : ∀ p : Cone, p ≤ ⟨(true, true), by decide⟩ := by decide

/-- The family with value `a` and `b` at the two elements and their join at the bound. -/
def join (a b : Bool) : Cone →o Bool :=
  ⟨fun p => (p.1.1 && a) || (p.1.2 && b), by
    revert a b
    decide⟩

end HigherFusion.OrderJoin
