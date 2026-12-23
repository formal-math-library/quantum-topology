import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ChangedChain
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.UnitInsertion

/-!
# Trivial modifications of chains along the projection

A chain of the automorphic spaces over an operation along which the colour is forgotten gives one
over the operation in which it acts with the trivial modification, with the same root on both
sides; over parts of the colour and of the identities nothing changes.

## Main definitions and results

* `LanglandsTheory.ForgetChain`: chains over operations along the map that drops the colour.
* `LanglandsTheory.trivialModification`: the functor to chains.
* `LanglandsTheory.trivialModification_toBase_fst`: it is over the operations in which the colour
  acts.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

section Operations

variable {O : Type*} [Category* O]

/-- Between equal pairs of objects a morphism is carried by identifications. -/
theorem eqToHom_comp_comp {a b a' b' : O} (pa : a = a') (pb : b = b') (g : a' ⟶ b') :
    HEq (eqToHom pa ≫ g ≫ eqToHom pb.symm) g := by
  subst pa pb
  simp

end Operations

/-- Between equal stages both maps are identities. -/
theorem toBase_eq_toForget {n : ℕ} {x y : InsertionStage.{u}} (f : x ⟶ y) (h : x = y) :
    (unitInsertion.{u} n).toBase.map f = (unitInsertion.{u} n).toForget.map f := by
  subst h
  rcases x with _ | _ <;> rfl

/-- An operation of stages with a root other than the module is between equal stages. -/
theorem src_eq_tgt_of_root {n : ℕ}
    {a : (unitInsertion.{u} n).AvoidsInsertion.FullSubcategory}
    (h : (a.obj.root : Fin ((unitInsertion.{u} n).baseObj a.obj.tgt).positions) ≠
      ModuleOperation.modulePosition _) :
    a.obj.src = a.obj.tgt := by
  obtain ⟨⟨s, t, m, r⟩, hs, ht⟩ := a
  rcases t with ⟨_ | _⟩ | _
  · rcases s with ⟨_ | _⟩ | _
    · rfl
    · exact absurd rfl hs
    · exact absurd m.down (by simp [InsertionStage.rank])
  · exact absurd rfl ht
  · exact absurd (Subsingleton.elim (α := Fin 1) r (ModuleOperation.modulePosition
      (moduleObject.{u} (n + 1)))) h

/-- Such operations are kept when the colour is dropped. -/
theorem toBaseOperation_eq_toForget {n : ℕ}
    {a : (unitInsertion.{u} n).AvoidsInsertion.FullSubcategory}
    (h : a.obj.src = a.obj.tgt) :
    (unitInsertion.{u} n).toBaseOperation.obj a.obj =
      (unitInsertion.{u} n).toForgetOperation.obj a := by
  refine congrArg (fun g => (⟨_, _, g, _⟩ : Operation HeckeActionOperad.toFinPtd.{u})) ?_
  exact toBase_eq_toForget a.obj.hom h

/-- An operation with the module as output equal to one along which no colour acts has no acting
colour. -/
theorem actingInputs_eq_empty {ρ : ModuleOperation.{u + 1}}
    {o : Operation HeckeActionOperad.toFinPtd.{u + 1}} (e : ρ.toOperationObj = o)
    (h : ∀ a, ¬ (HeckeActionOperad.Hom.act o.hom a).isSome) :
    ModuleOperation.actingInputs ρ = ∅ := by
  subst e
  exact Set.eq_empty_of_forall_notMem fun a ha => h a ha.1

/-- An operation with the module as output with another morphism of the same tuples, when both
are read through equalities of operations. -/
theorem toOperationObj_changed {ρ : ModuleOperation.{u + 1}}
    {s t : HeckeActionOperad.{u + 1}} {h₀ h₁ : s ⟶ t} {r : Fin t.positions}
    (e : ρ.toOperationObj = ⟨s, t, h₀, r⟩) :
    (⟨ρ.src, ρ.tgt, eqToHom (congrArg Operation.src e) ≫ h₁ ≫
        eqToHom (congrArg Operation.tgt e).symm⟩ : ModuleOperation.{u + 1}).toOperationObj =
      ⟨s, t, h₁, r⟩ := by
  obtain ⟨src, tgt, hom⟩ := ρ
  cases e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Maps of operations that agree through identifications move labels equally. -/
theorem label_heq {o₁ o₂ p₁ p₂ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (e₁ : o₁ = p₁)
    (e₂ : o₂ = p₂) (g : o₁ ⟶ o₂) (g' : p₁ ⟶ p₂) (h : g = eqToHom e₁ ≫ g' ≫ eqToHom e₂.symm) :
    HEq (HeckeActionOperad.Hom.label g.post) (HeckeActionOperad.Hom.label g'.post) := by
  subst e₁ e₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)

/-- A chain of the automorphic spaces over an operation of stages along the map that drops the
colour. -/
structure ForgetChain where
  /-- The operation of stages. -/
  stages : (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory
  /-- The chain. -/
  chain : HeckeChain χ hχ
  operation_eq : ((HeckeChain.toBase χ hχ).obj chain).1 =
    (unitInsertion.{u + 1} n).toForgetOperation.obj stages

namespace ForgetChain

variable {χ hχ n}

/-- A map of such chains. -/
@[ext]
structure Hom (x y : ForgetChain χ hχ n) where
  /-- The map of operations of stages. -/
  stages : x.stages ⟶ y.stages
  /-- The map of chains. -/
  chain : x.chain ⟶ y.chain
  operation_eq : ((HeckeChain.toBase χ hχ).map chain).1 = eqToHom x.operation_eq ≫
    (unitInsertion.{u + 1} n).toForgetOperation.map stages ≫ eqToHom y.operation_eq.symm

instance category : Category (ForgetChain χ hχ n) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.stages ≫ g.stages, f.chain ≫ g.chain, by
    rw [Functor.map_comp, prod_comp_fst, f.operation_eq, g.operation_eq]
    simp⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

omit [Algebra.FiniteType k H] in
theorem idle_of_eq {a : (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory}
    {A : RootedGlobalChain.{u, u + 1} L}
    (eA : A.chain.operation.toOperationObj = (unitInsertion.{u + 1} n).toForgetOperation.obj a) :
    ModuleOperation.actingInputs A.chain.operation = ∅ :=
  actingInputs_eq_empty eA fun i => actingInputs_toForget n a.obj.hom i

section Left

variable {a b c : (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory}
  {A B C : RootedGlobalChain.{u, u + 1} L}
  (eA : A.chain.operation.toOperationObj = (unitInsertion.{u + 1} n).toForgetOperation.obj a)
  (eB : B.chain.operation.toOperationObj = (unitInsertion.{u + 1} n).toForgetOperation.obj b)
  (eC : C.chain.operation.toOperationObj = (unitInsertion.{u + 1} n).toForgetOperation.obj c)

/-- The morphism in which the colour acts, between the tuples of a chain. -/
abbrev actionHom : A.chain.operation.src ⟶ A.chain.operation.tgt :=
  eqToHom (congrArg Operation.src eA) ≫ (unitInsertion.{u + 1} n).toBase.map a.obj.hom ≫
    eqToHom (congrArg Operation.tgt eA).symm

/-- The reading of its nodes as nodes without colours. -/
abbrev actionReading : NodeReading A.chain.operation (actionHom eA) :=
  NodeReading.idle (idle_of_eq eA) _

/-- **The chain with the trivial modification.** -/
abbrev modified : RootedGlobalChain.{u, u + 1} L :=
  changedChain A (actionReading eA)

omit [Algebra.FiniteType k H] in
/-- It is over the operation in which the colour acts. -/
theorem modified_operation : (modified eA).chain.operation.toOperationObj =
    (unitInsertion.{u + 1} n).toBaseOperation.obj a.obj :=
  toOperationObj_changed eA

/-- The map of operations of a map of modified chains. -/
abbrev modifiedOperation (f : a ⟶ b) :
    (modified eA).chain.operation ⟶ (modified eB).chain.operation :=
  (eqToHom (modified_operation eA) ≫ (unitInsertion.{u + 1} n).toBaseOperation.map f.hom ≫
    eqToHom (modified_operation eB).symm :
    (modified eA).chain.operation.toOperationObj ⟶ (modified eB).chain.operation.toOperationObj)

variable (f : a ⟶ b) (g : A ⟶ B)
  (hg : (g.chain.operation : A.chain.operation.toOperationObj ⟶ B.chain.operation.toOperationObj) =
    eqToHom eA ≫ (unitInsertion.{u + 1} n).toForgetOperation.map f ≫ eqToHom eB.symm)

omit [Algebra.FiniteType k H] in
include hg in
theorem modified_label (j : Fin B.chain.operation.tgt.size) :
    ModuleOperation.labelMap (modifiedOperation eA eB f) j =
      ModuleOperation.labelMap g.chain.operation j := by
  refine congrFun (eq_of_heq ?_) j
  refine (label_heq (modified_operation eA) (modified_operation eB) _ _ rfl).trans ?_
  refine HEq.trans ?_ (label_heq eA eB _ _ hg).symm
  exact heq_of_eq (label_toForget n f.hom.post).symm

/-- The map of modified chains of a map. -/
def modifiedMap : modified eA ⟶ modified eB :=
  changedMap g (modifiedOperation eA eB f) (modified_label eA eB f g hg)
    (NodeReading.idle_lift _ _ _ _ (modified_label eA eB f g hg))

end Left

/-- The chain with the trivial modification of such a chain. -/
def modifiedObj : ForgetChain χ hχ n → HeckeChain χ hχ
  | ⟨_, .left _, e⟩ => .left (modified e)
  | ⟨_, .right P, _⟩ => .right P

/-- A part with the module as output lies under none with a colour as output. -/
theorem root_eq_module {a : (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory}
    {ρ : ModuleOperation.{u + 1}}
    (e : ρ.toOperationObj = (unitInsertion.{u + 1} n).toForgetOperation.obj a) :
    (a.obj.root : Fin ((unitInsertion.{u + 1} n).baseObj a.obj.tgt).positions) =
      ModuleOperation.modulePosition _ := by
  have key : ∀ (o : Operation HeckeActionOperad.toFinPtd.{u + 1}), ρ.toOperationObj = o →
      o.root = ModuleOperation.modulePosition o.tgt := fun o h => by subst h; rfl
  exact key _ e

/-- Chains over other outputs have roots other than the module. -/
theorem root_ne_module {a : (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory}
    {P : PartChain k H X}
    (e : ((HeckeChain.toBase χ hχ).obj (.right P)).1 =
      (unitInsertion.{u + 1} n).toForgetOperation.obj a) :
    (a.obj.root : Fin ((unitInsertion.{u + 1} n).baseObj a.obj.tgt).positions) ≠
      ModuleOperation.modulePosition _ := by
  have key : ∀ (o o' : Operation HeckeActionOperad.toFinPtd.{u + 1}), o' = o →
      o'.root ≠ ModuleOperation.modulePosition o'.tgt →
        o.root ≠ ModuleOperation.modulePosition o.tgt := fun o o' h h' => by subst h; exact h'
  refine key _ _ e ?_
  rcases P with B | ⟨s, R⟩
  · intro h
    have := congrArg Fin.val h
    have hlt : (B.operation.root : ℕ) < B.operation.tgt.points.index.card :=
      B.operation.root.isLt
    change (B.operation.root : ℕ) =
      B.operation.tgt.points.index.card + B.operation.tgt.scalars.card at this
    omega
  · intro h
    have := congrArg Fin.val h
    have hlt : (s.root : ℕ) < s.tgt.scalars.card := s.root.isLt
    change s.tgt.points.index.card + (s.root : ℕ) =
      s.tgt.points.index.card + s.tgt.scalars.card at this
    omega

/-- The map of chains with trivial modifications of a map. -/
def modifiedHom : ∀ {x y : ForgetChain χ hχ n}, (x ⟶ y) → (modifiedObj x ⟶ modifiedObj y)
  | ⟨_, .left _, eA⟩, ⟨_, .left _, eB⟩, f => modifiedMap eA eB f.stages f.chain f.operation_eq
  | ⟨_, .left _, eA⟩, ⟨_, .right _, eB⟩, f =>
    (false_of_hom_colour n f.stages (root_eq_module eA) (root_ne_module eB)).elim
  | ⟨_, .right _, _⟩, ⟨_, .right _, _⟩, f => f.chain
  | ⟨_, .right _, _⟩, ⟨_, .left _, _⟩, f => PEmpty.elim f.chain

end ForgetChain

open ForgetChain in
/-- **Trivial modifications**: chains along the map that drops the colour go to chains along the
map that keeps it. -/
def trivialModification : ForgetChain χ hχ n ⥤ HeckeChain χ hχ where
  obj := modifiedObj
  map := modifiedHom
  map_id x := by
    obtain ⟨a, A | P, e⟩ := x
    · refine changedMap_id _ ?_ _ _
      change eqToHom _ ≫ (unitInsertion.{u + 1} n).toBaseOperation.map (𝟙 a.obj) ≫ eqToHom _ = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
      rfl
    · rfl
  map_comp {x y z} f g := by
    obtain ⟨a, A | P, eA⟩ := x <;> obtain ⟨b, B | Q, eB⟩ := y <;>
      obtain ⟨c, C | R, eC⟩ := z
    all_goals first
      | exact (false_of_hom_colour n f.stages (root_eq_module eA) (root_ne_module eB)).elim
      | exact (false_of_hom_colour n g.stages (root_eq_module eB) (root_ne_module eC)).elim
      | exact PEmpty.elim f.chain
      | exact PEmpty.elim g.chain
      | rfl
      | skip
    refine changedMap_comp f.chain g.chain _ _ _ ?_ _ _ _ _ _ _
    change eqToHom _ ≫ (unitInsertion.{u + 1} n).toBaseOperation.map
        (f.stages.hom ≫ g.stages.hom) ≫ eqToHom _ =
      CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1})
        (eqToHom _ ≫ _ ≫ eqToHom _) (eqToHom _ ≫ _ ≫ eqToHom _)
    simp

namespace ForgetChain

/-- The operations of stages of such chains. -/
@[simps]
def toStages : ForgetChain χ hχ n ⥤ (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory where
  obj := stages
  map := Hom.stages

/-- Such chains as chains. -/
@[simps]
def toChain : ForgetChain χ hχ n ⥤ HeckeChain χ hχ where
  obj := chain
  map := Hom.chain

/-- Where the tuples are the same the maps of operations are kept. -/
theorem toBaseOperation_map_eq {a b : (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory}
    (ha : a.obj.src = a.obj.tgt) (hb : b.obj.src = b.obj.tgt) (f : a ⟶ b)
    (hpre : a.obj.src = b.obj.src) :
    (unitInsertion.{u + 1} n).toBaseOperation.map f.hom =
      eqToHom (toBaseOperation_eq_toForget ha) ≫
        (unitInsertion.{u + 1} n).toForgetOperation.map f ≫
          eqToHom (toBaseOperation_eq_toForget hb).symm := by
  have key : ∀ {o o' q q' : Operation HeckeActionOperad.toFinPtd.{u + 1}} (e : o = o')
      (e' : q = q') (g : o ⟶ q) (g' : o' ⟶ q'), HEq g.pre g'.pre → HEq g.post g'.post →
        g = eqToHom e ≫ g' ≫ eqToHom e'.symm := by
    intro o o' q q' e e' g g' h₁ h₂
    subst e e'
    simpa using Operation.Hom.ext (eq_of_heq h₁) (eq_of_heq h₂)
  exact key (toBaseOperation_eq_toForget ha) (toBaseOperation_eq_toForget hb) _ _ (heq_of_eq (toBase_eq_toForget _ hpre))
    (heq_of_eq (toBase_eq_toForget _ (hb.symm.trans (hpre.symm.trans ha))))

end ForgetChain

open ForgetChain in
/-- **Trivial modifications are over the operations in which the colour acts.** -/
theorem trivialModification_toBase_fst :
    trivialModification χ hχ n ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _ =
      toStages χ hχ n ⋙ (unitInsertion.{u + 1} n).AvoidsInsertion.ι ⋙
        (unitInsertion.{u + 1} n).toBaseOperation := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
  · obtain ⟨a, A | P, e⟩ := x
    · exact modified_operation e
    · exact e.trans (toBaseOperation_eq_toForget
        (src_eq_tgt_of_root (root_ne_module e))).symm
  · obtain ⟨a, A | P, eA⟩ := x <;> obtain ⟨b, B | Q, eB⟩ := y
    · rfl
    · exact (false_of_hom_colour n f.stages (root_eq_module eA) (root_ne_module eB)).elim
    · exact PEmpty.elim f.chain
    · refine (conj_eqToHom_iff_heq' _ _ _ _).2 ?_
      refine ((conj_eqToHom_iff_heq' _ _ _ _).1 f.operation_eq).trans ?_
      have hb := src_eq_tgt_of_root (root_ne_module eB)
      have ha := src_eq_tgt_of_root (root_ne_module eA)
      have hpre : a.obj.src = b.obj.src := by
        obtain ⟨⟨h₁⟩, ⟨h₂⟩, -, -⟩ := f.stages.hom
        obtain ⟨⟨sa, ta, ma, ra⟩, hsa, hta⟩ := a
        obtain ⟨⟨sb, tb, mb, rb⟩, hsb, htb⟩ := b
        have hA := root_ne_module eA
        have hB := root_ne_module eB
        rcases ta with ⟨_ | _⟩ | _
        · rcases tb with ⟨_ | _⟩ | _
          · exact ha.trans hb.symm
          · exact absurd rfl htb
          · exact absurd (Subsingleton.elim (α := Fin 1) rb (ModuleOperation.modulePosition
              (moduleObject.{u + 1} (n + 1)))) hB
        · exact absurd rfl hta
        · exact absurd (Subsingleton.elim (α := Fin 1) ra (ModuleOperation.modulePosition
            (moduleObject.{u + 1} (n + 1)))) hA
      exact ((conj_eqToHom_iff_heq' _ _ _ _).1
        (toBaseOperation_map_eq n ha hb f.stages hpre)).symm

open ForgetChain in
/-- Trivial modifications keep the algebras. -/
theorem trivialModification_toBase_snd :
    trivialModification χ hχ n ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _ =
      toChain χ hχ n ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
  · obtain ⟨a, A | P, e⟩ := x <;> rfl
  · obtain ⟨a, A | P, eA⟩ := x <;> obtain ⟨b, B | Q, eB⟩ := y
    · exact (conj_eqToHom_iff_heq' _ _ _ _).2 HEq.rfl
    · exact (false_of_hom_colour n f.stages (root_eq_module eA) (root_ne_module eB)).elim
    · exact PEmpty.elim f.chain
    · exact (conj_eqToHom_iff_heq' _ _ _ _).2 HEq.rfl

namespace ForgetChain

omit [Algebra.FiniteType k H] in
/-- A morphism read through an equality of operations is that of the operation. -/
theorem eqToHom_hom {ρ : ModuleOperation.{u + 1}} {s t : HeckeActionOperad.{u + 1}} {h : s ⟶ t}
    {r : Fin t.positions} (e : ρ.toOperationObj = ⟨s, t, h, r⟩) {h' : s ⟶ t} (hh : h' = h) :
    eqToHom (congrArg Operation.src e) ≫ h' ≫ eqToHom (congrArg Operation.tgt e).symm = ρ.hom := by
  subst hh
  obtain ⟨src, tgt, hom⟩ := ρ
  cases e
  simp

variable {χ hχ n}

/-- Over operations between equal stages nothing is modified. -/
theorem modifiedObj_eq {x : ForgetChain χ hχ n} (hx : x.stages.obj.src = x.stages.obj.tgt) :
    modifiedObj x = x.chain := by
  obtain ⟨a, A | P, e⟩ := x
  · refine congrArg Collage.left ?_
    have key : ∀ {h : A.chain.operation.src ⟶ A.chain.operation.tgt}
        (_ : h = A.chain.operation.hom),
        changedChain A (NodeReading.idle (idle_of_eq e) h) = A := by
      rintro _ rfl
      exact changedChain_eq_self _ (NodeReading.idle_eq_self _)
    exact key (eqToHom_hom e (toBase_eq_toForget _ hx))
  · rfl

/-- Over operations between equal stages maps are not modified. -/
theorem modifiedHom_heq {x y : ForgetChain χ hχ n} (f : x ⟶ y)
    (hx : x.stages.obj.src = x.stages.obj.tgt) (hy : y.stages.obj.src = y.stages.obj.tgt)
    (hpre : x.stages.obj.src = y.stages.obj.src) : HEq (modifiedHom f) f.chain := by
  obtain ⟨a, A | P, eA⟩ := x <;> obtain ⟨b, B | Q, eB⟩ := y
  · have key : ∀ {hA : A.chain.operation.src ⟶ A.chain.operation.tgt}
        {hB : B.chain.operation.src ⟶ B.chain.operation.tgt}
        (_ : hA = A.chain.operation.hom) (_ : hB = B.chain.operation.hom)
        {g : A ⟶ B}
        {o : (changedChain A (NodeReading.idle (idle_of_eq eA) hA)).chain.operation ⟶
          (changedChain B (NodeReading.idle (idle_of_eq eB) hB)).chain.operation}
        (_ : HEq o g.chain.operation) (hl hn),
        HEq (changedMap g o hl hn) g := by
      rintro _ _ rfl rfl g o ho hl hn
      exact changedMap_heq (NodeReading.idle_eq_self _) (NodeReading.idle_eq_self _) g o
        (eq_of_heq ho) hl hn
    refine key (eqToHom_hom eA (toBase_eq_toForget _ hx))
      (eqToHom_hom eB (toBase_eq_toForget _ hy)) ?_ _ _
    refine HEq.trans ?_ ((conj_eqToHom_iff_heq' _ _ _ _).1 f.operation_eq).symm
    exact ((conj_eqToHom_iff_heq' _ _ _ _).1 rfl).trans
      ((conj_eqToHom_iff_heq' _ _ _ _).1 (toBaseOperation_map_eq n hx hy f.stages hpre))
  · exact (false_of_hom_colour n f.stages (root_eq_module eA) (root_ne_module eB)).elim
  · exact PEmpty.elim f.chain
  · rfl

end ForgetChain

end LanglandsTheory

end
