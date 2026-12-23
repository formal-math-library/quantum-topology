import Canon.LanglandsStatement.CrossNode
import Canon.LanglandsStatement.GlobalChain
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures

/-!
# One colour that acts, and trivial bundles on the curve, for tests

The operation of one colour in one cluster that acts on a module without labels, the colour as its
part, the exchange of two of its labels, and the chains of trivial bundles on the curve.
-/

noncomputable section

namespace LanglandsStatement.CrossChainSanity

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands InfinityCat

/-- One colour of the factorisation part and a module without labels. -/
def colourObj (c : FactorisationColour.{w}) : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 1, fun _ => c⟩
  scalars := MarkedFin.of 0
  size := 0

/-- A module with `m` labels and nothing else. -/
def moduleObj (m : ℕ) : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 0, fun a => Fin.elim0 a⟩
  scalars := MarkedFin.of 0
  size := m

/-- A colour with `n + 1` labels in one cluster acts. -/
def acts (n : ℕ) (h : Bool) : colourObj.{w} (.whole n h) ⟶ moduleObj (n + 1) where
  points :=
    { index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun b => Fin.elim0 b
      before := fun b => Fin.elim0 b
      before_congr := fun b => Fin.elim0 b
      meets_of_before := fun b => Fin.elim0 b
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
      before_trans := fun b => Fin.elim0 b
      before_total := fun b => Fin.elim0 b }
  scalars := fun i => Fin.elim0 i
  act _ := some id
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- The action, with the module as output. -/
abbrev actionOperation (n : ℕ) (h : Bool) : ModuleOperation.{w} :=
  ⟨colourObj (.whole n h), moduleObj (n + 1), acts n h⟩

/-- The identity with the colour as output. -/
abbrev colourOperation (n : ℕ) (h : Bool) : ColourOperation.{w} :=
  ⟨colourObj (.whole n h), colourObj (.whole n h), 𝟙 _, (0 : Fin 1)⟩

/-- The colour is a part of its action. -/
def colourPart (n : ℕ) (h : Bool) :
    CrossMap (actionOperation.{w} n h) (colourOperation n h) where
  pre := 𝟙 _
  post := acts n h
  fac := by simp
  map_root := rfl

/-- The two labels of a colour are exchanged. -/
def exchange (h : Bool) : colourObj.{w} (.whole 1 h) ⟶ colourObj (.whole 1 h) where
  points :=
    { index := 𝟙 _
      label := fun _ _ _ i => Fin.rev (n := 2) i
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ h => h
      exists_eq_label := fun b hb j => ⟨b, rfl, Fin.rev (n := 2) j, hb, Fin.rev_rev (n := 2) j⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ a a' _ _ h => absurd (Subsingleton.elim (α := Fin 1) a a') h }
  scalars := 𝟙 _
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := fun i => i
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- Exchanging them twice changes nothing. -/
theorem exchange_exchange (h : Bool) : exchange.{w} h ≫ exchange h = 𝟙 _ := by
  refine HeckeActionOperad.Hom.ext_of (FactorisationOperad.Hom.ext_of (Category.comp_id _)
    (fun a b hb _ i => ?_) fun b j a a' => ?_) (Category.comp_id _) (fun a => ?_) rfl fun a a' => ?_
  · obtain rfl : a = b := Option.some_injective _ hb
    exact (FactorisationOperad.compLabel_eq (exchange h).points (exchange h).points rfl rfl i).trans
      (Fin.rev_rev (n := 2) i)
  · refine iff_of_false ?_ id
    rintro ⟨-, -, ⟨_, _, _, _, _, _, hb⟩ | ⟨_, _, _, _, hb⟩⟩ <;> exact hb
  · exact HeckeActionOperad.compAct_of_index (exchange h) (exchange h) (a := a) (b := a) rfl
  · refine iff_of_false ?_ id
    rintro ⟨⟨h₁, -⟩, -⟩
    have e := HeckeActionOperad.compAct_of_index (exchange h) (exchange h) (a := a) (b := a) rfl
    rw [e] at h₁
    exact nomatch h₁

/-- The exchange as a map of the identity with the colour as output to itself. -/
def exchangeHom (h : Bool) : colourOperation.{w} 1 h ⟶ colourOperation 1 h where
  pre := exchange h
  post := exchange h
  fac := by simp [exchange_exchange]
  map_root := rfl

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {R : CommAlgCat.{u} k}

/-- The part of the curve of a node in the curve. -/
abbrev nodeInclusion {ρ : ModuleOperation.{w}} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    (m : GlobalNode ρ) : m.domain x ⟶ X ⊗ testScheme R :=
  graphsComplementι _

/-- A restriction is an inclusion in the curve. -/
theorem restrictDomain_inclusion {ρ : ModuleOperation.{w}}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' : GlobalNode ρ} (h : n ≤ n') :
    GlobalNode.restrictDomain x h ≫ nodeInclusion x n = nodeInclusion x n' := by
  rw [GlobalNode.restrictDomain, GlobalNode.domainHom_ι, PuncturedDiscData.testHom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- Restriction from a node to itself is the identity. -/
theorem restrictDomain_self {ρ : ModuleOperation.{w}} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    (n : GlobalNode ρ) (h : n ≤ n) : GlobalNode.restrictDomain x h = 𝟙 _ :=
  graphsComplement.hom_ext ((restrictDomain_inclusion x h).trans (Category.id_comp _).symm)

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- Trivial bundles at all nodes over any tuple form a chain on the curve. -/
def trivialGlobal (ρ : ModuleOperation.{w}) (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    GlobalChain.{u, w} X G where
  operation := ρ
  algebra := R
  points := x
  torsor _ := SchemeTorsor.trivial G _
  restrict h := ChainPoint.Sanity.trivialMap (GlobalNode.restrictDomain x h)
  restrict_refl n := ChainPoint.Sanity.trivialMap_self (restrictDomain_self x n le_rfl)
  restrict_trans h h' := ChainPoint.Sanity.trivialMap_comp (graphsComplement.hom_ext (by
    rw [Category.assoc, restrictDomain_inclusion, restrictDomain_inclusion,
      restrictDomain_inclusion]))

/-- Two rational points as a curve stand-in: finite, so proper. -/
abbrev twoPoints (K : Type u) [Field K] : Over (Spec (CommRingCat.of K)) :=
  testScheme (CommAlgCat.of K (K × K))

instance isProper_twoPoints (K : Type u) [Field K] : IsProper (twoPoints K).hom :=
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (K × K)))) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  inferInstanceAs (IsProper (Spec.map (CommRingCat.ofHom (algebraMap K (K × K)))))

end LanglandsStatement.CrossChainSanity

end
