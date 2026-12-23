import Canon.Lemmas.InfinityCat.CommutativeModules.PairFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.SemiInertFrom

/-!
# Families of modules over one algebra and one pointed finite set

A map to modules over the constant algebra `A` and the constant set `{*, 1, …, n}` is a family
of maps on the semi-inert maps out of this set: each is given by `A` on null maps and sends inert
arrows to coCartesian edges (Lurie, *Higher algebra*, Construction 3.3.3.1).

## Main definitions and results

* `InfinityCat.SemiInertFrom.familyOf`, `InfinityCat.SemiInertFrom.IsModuleFamily`
* `InfinityCat.SemiInertFrom.exists_of_family`, `InfinityCat.SemiInertFrom.hom_ext_family`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SemiInertFrom

open commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {K : SSet.{u}} {n : ℕ}

/-- The semi-inert maps out of the set. -/
abbrev arrows (n : ℕ) : nerve (SemiInertFrom.{u} n) ⟶ semiInertArrows.{u} :=
  nerveMap (SemiInertOver.toArrows _)

/-- The chains of null maps out of the set. -/
abbrev null (n : ℕ) : (nerve (SemiInertFrom.{u} n)).Subcomplex :=
  semiInertArrows.null.preimage (arrows n)

/-- The values of a map to modules over a constant set. -/
noncomputable def familyOf (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n)) :
    nerve (SemiInertFrom.{u} n) ⊗ K ⟶ C :=
  valueMap q (snd _ _ ≫ φ) (fst _ _ ≫ arrows n) (SSet.hom_ext fun d ↦
    ConcreteCategory.hom_ext _ _ fun z ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ d) z.2).trans
        ((toPairs n K).app d z).2)

/-- The values lie over the targets. -/
theorem familyOf_comp (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n)) :
    familyOf φ hφ ≫ q = fst _ _ ≫ SemiInertOver.target _ :=
  (valueMap_comp _ _ _).trans (Category.assoc _ _ _)

/-- The value at a semi-inert map with a parameter. -/
theorem familyOf_app (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n)) {d : SimplexCategoryᵒᵖ}
    (z : (nerve (SemiInertFrom.{u} n)).obj d) (k : K.obj d)
    (h : (toFinPointed q).app d (φ.app d k) =
      semiInertArrows.source.app d ((arrows n).app d z)) :
    (familyOf φ hφ).app d (z, k) = value (φ.app d k) ((arrows n).app d z) h :=
  rfl

/-- The values of a map precomposed with a map of parameters. -/
theorem familyOf_precomp {L : SSet.{u}} (g : L ⟶ K) (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n)) :
    familyOf (g ≫ φ) (by rw [Category.assoc, hφ, comp_const]) =
      nerve (SemiInertFrom.{u} n) ◁ g ≫ familyOf φ hφ :=
  rfl

variable (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- The evaluation of a constant algebra. -/
theorem algebraEval_const {d : SimplexCategoryᵒᵖ} (k : K.obj d) (y : NFin.{u}.obj d) :
    (algebraEval q).app d ((SSet.const A : K ⟶ _).app d k, y) = (algebraSection q A).app d y :=
  rfl

/-- A map on semi-inert maps out of the set that is a module over `A`. -/
def IsModuleFamily (G : nerve (SemiInertFrom.{u} n) ⟶ C) : Prop :=
  SemiInertOver.IsInertPreserving _ q G ∧
    ∀ d z, z ∈ (null n).obj d →
      G.app d z = (algebraSection q A).app d ((SemiInertOver.target _).app d z)

/-- On null maps the values are the algebra. -/
theorem familyOf_null (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n))
    (hA : φ ≫ toAlgebras q = SSet.const A) {d : SimplexCategoryᵒᵖ}
    (z : (nerve (SemiInertFrom.{u} n)).obj d) (k : K.obj d) (hz : z ∈ (null n).obj d) :
    (familyOf φ hφ).app d (z, k) =
      (algebraSection q A).app d ((SemiInertOver.target _).app d z) := by
  have hk : (toFinPointed q).app d (φ.app d k) =
      semiInertArrows.source.app d ((arrows n).app d z) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ d) k).trans ((toPairs n K).app d (z, k)).2
  rw [familyOf_app φ hφ z k hk, value_of_mem_null (φ.app d k) ((arrows n).app d z) hz hk]
  have hk' : (toAlgebras q).app d (φ.app d k) =
      (SSet.const A : K ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})).app d k :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hA d) k
  rw [hk', algebraEval_const]
  rfl

/-- Each value of the parameters gives a module over `A`. -/
theorem isModuleFamily_familyOf (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n))
    (hA : φ ≫ toAlgebras q = SSet.const A) (t : K _⦋0⦌) :
    IsModuleFamily A (lift (𝟙 _) (SSet.const t) ≫ familyOf φ hφ) := by
  refine ⟨⟨?_, fun a b g _ hg ↦ ?_⟩, fun d z hz ↦ familyOf_null A φ hφ hA z _ hz⟩
  · rw [Category.assoc, familyOf_comp, lift_fst_assoc, Category.id_comp]
  · let z : (nerve (SemiInertFrom.{u} n)) _⦋1⦌ := (nerve.edgeMk g).edge
    have hk : (SSet.const t : nerve (SemiInertFrom.{u} n) ⟶ K).app _ z = K.σ 0 t :=
      congrArg (fun r ↦ K.map (Quiver.Hom.op r) t) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
    change IsCoCartesianEdge q ((familyOf φ hφ).app _
      (z, (SSet.const t : nerve (SemiInertFrom.{u} n) ⟶ K).app _ z))
    rw [hk]
    have hσ : φ.app _ (K.σ 0 t) = (commutativeModules q).σ 0 (φ.app _ t) :=
      SSet.σ_naturality_apply φ 0 t
    have h₀ : (toFinPointed q).app _ (φ.app _ (K.σ 0 t)) =
        semiInertArrows.source.app _ ((arrows n).app _ z) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) _).trans
        ((toPairs n K).app _ (z, K.σ 0 t)).2
    rw [familyOf_app φ hφ z _ h₀, value_congr hσ rfl h₀]
    refine isCoCartesianEdge_value _ _ ?_ _
    exact hg

/-- **Families of modules over `A` give maps to modules.** -/
theorem exists_of_family (H : nerve (SemiInertFrom.{u} n) ⊗ K ⟶ C)
    (hH : H ≫ q = fst _ _ ≫ SemiInertOver.target _)
    (hnull : ∀ d z k, z ∈ (null n).obj d →
      H.app d (z, k) = (algebraSection q A).app d ((SemiInertOver.target _).app d z))
    (hinert : ∀ t, SemiInertOver.IsInertPreserving _ q (lift (𝟙 _) (SSet.const t) ≫ H)) :
    ∃ (φ : K ⟶ commutativeModules q) (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n)),
      φ ≫ toAlgebras q = SSet.const A ∧ familyOf φ hφ = H := by
  let D := matchedPairs (SSet.const (NFin.pt.{u} n) : K ⟶ NFin.{u}) semiInertArrows.source
  let back : (D : SSet.{u}) ⟶ nerve (SemiInertFrom.{u} n) ⊗ K :=
    lift fromPairs (D.ι ≫ fst _ _)
  have harr : ∀ d (p : (D : SSet.{u}).obj d), (arrows n).app d (fromPairs.app d p) = p.1.2 :=
    fun d p ↦ arrows_fromPairs p
  have hproj : (back ≫ H) ≫ q = D.ι ≫ snd _ _ ≫ semiInertArrows.target := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    have e : q.app d (H.app d (back.app d p)) =
        semiInertArrows.target.app d ((arrows n).app d (fromPairs.app d p)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH d) (back.app d p)
    rw [harr d p] at e
    exact e
  have hnull' : ∀ d (p : (D : SSet.{u}).obj d), p.1.2 ∈ semiInertArrows.null.obj d →
      (back ≫ H).app d p = (algebraEval q).app d
        ((SSet.const A : K ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})).app d p.1.1,
          semiInertArrows.target.app d p.1.2) := fun d p hp ↦ by
    have hz : fromPairs.app d p ∈ (null n).obj d :=
      (congrArg (· ∈ semiInertArrows.null.obj d) (harr d p)).mpr hp
    have e : H.app d (fromPairs.app d p, p.1.1) = (algebraSection q A).app d
        (semiInertArrows.target.app d ((arrows n).app d (fromPairs.app d p))) :=
      hnull d (fromPairs.app d p) p.1.1 hz
    rw [harr d p] at e
    rw [algebraEval_const]
    exact e
  have hinert' : ∀ (t : K _⦋0⦌) (p : (D : SSet.{u}) _⦋1⦌), p.1.1 = K.σ 0 t →
      NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge q ((back ≫ H).app _ p) := fun t p ht hp ↦ by
    have h' := (congrArg (fun s ↦ NFin.IsInertEdge (semiInertArrows.target.app _ s))
      (harr _ p)).mpr hp
    obtain ⟨a, b, g, hg⟩ := ComposableArrows.mk₁_surjective (fromPairs.app _ p)
    rw [hg] at h'
    have hkey := (hinert t).2 a b g (Subsingleton.elim (α := Fin 1) _ _) h'
    have e : back.app _ p = (lift (𝟙 _) (SSet.const t) : nerve (SemiInertFrom.{u} n) ⟶
        nerve (SemiInertFrom.{u} n) ⊗ K).app _ (nerve.edgeMk g).edge := by
      refine Prod.ext hg ?_
      refine ht.trans ?_
      exact congrArg (fun r ↦ K.map (Quiver.Hom.op r) t)
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
    exact (congrArg (fun z ↦ IsCoCartesianEdge q (H.app _ z)) e).mpr hkey
  obtain ⟨φ, hφ, hA, hv⟩ := exists_ofPairs (SSet.const (NFin.pt.{u} n))
    (SSet.const A : K ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) (back ≫ H) hproj hnull' hinert'
  refine ⟨φ, hφ, hA, SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, k⟩ ↦ ?_⟩
  let p : (D : SSet.{u}).obj d := (toPairs n K).app d (z, k)
  have hp : (toFinPointed q).app d (φ.app d k) =
      semiInertArrows.source.app d ((arrows n).app d z) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ d) k).trans p.2
  refine (familyOf_app φ hφ z k hp).trans ((hv d k _ hp p.2).trans ?_)
  exact congrArg (H.app d) (Prod.ext
    (congrArg (fun ψ : nerve (SemiInertFrom.{u} n) ⊗ K ⟶ nerve (SemiInertFrom.{u} n) ↦
      ψ.app d (z, k)) toPairs_fromPairs) rfl)

/-- **Maps to modules over `A` are determined by their families.** -/
theorem hom_ext_family {φ ψ : K ⟶ commutativeModules q}
    (hφ : φ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n))
    (hψ : ψ ≫ toFinPointed q = SSet.const (NFin.pt.{u} n))
    (hA : φ ≫ toAlgebras q = ψ ≫ toAlgebras q) (h : familyOf φ hφ = familyOf ψ hψ) : φ = ψ := by
  refine hom_ext_value (hφ.trans hψ.symm) hA fun d k s hx hy ↦ ?_
  let p : (matchedPairs (SSet.const (NFin.pt.{u} n) : K ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}).obj d :=
    ⟨(k, s), (ConcreteCategory.congr_hom (NatTrans.congr_app hφ d) k).symm.trans hx⟩
  have hs : (arrows n).app d (fromPairs.app d p) = s := arrows_fromPairs p
  have hx' := hx.trans (congrArg (semiInertArrows.source.app d) hs.symm)
  have hy' := hy.trans (congrArg (semiInertArrows.source.app d) hs.symm)
  have e := congrArg (fun ψ : nerve (SemiInertFrom.{u} n) ⊗ K ⟶ C ↦
    ψ.app d (fromPairs.app d p, k)) h
  rw [familyOf_app φ hφ _ k hx', familyOf_app ψ hψ _ k hy'] at e
  rw [value_congr (x := φ.app d k) rfl hs.symm hx, value_congr (x := ψ.app d k) rfl hs.symm hy]
  exact e

end InfinityCat.SemiInertFrom
