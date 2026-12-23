import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Homotopy coherent natural transformations from strictly natural families

A family of maps from one simplicial set to the values of a diagram, indexed by the elements of a
diagram of sets and strictly natural, gives a map to the simplicial set of homotopy coherent
natural transformations out of that diagram of sets.

## Main definitions

* `HigherCat.NaturalFamily P A G`: the strictly natural families.
* `HigherCat.NaturalFamily.toCoherentNat`: the map of a family.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D] {P P' : D ⥤ Type u} {G G' : D ⥤ SSet.{u}}
  {A K K' : SSet.{u}}

/-- A strictly natural family of maps from `A` to the values of `G`, one for each element of a
value of `P`. -/
structure NaturalFamily (P : D ⥤ Type u) (A : SSet.{u}) (G : D ⥤ SSet.{u}) where
  /-- The map of an element. -/
  map {d : D} (p : P.obj d) : A ⟶ G.obj d
  /-- The maps are natural. -/
  map_map {d d' : D} (a : d ⟶ d') (p : P.obj d) : map (P.map a p) = map p ≫ G.map a

namespace NaturalFamily

/-- The coherent family of a strictly natural one, along a map of parameters. -/
def family (τ : NaturalFamily P A G) (g : K ⟶ A) : CoherentFamily (P ⋙ discrete) G K :=
  fun _ σ => discreteDesc fun p => snd _ _ ≫ g ≫ τ.map p ≫ G.map σ.hom

/-- The map of a chain at an element. -/
theorem lift_const_family (τ : NaturalFamily P A G) (g : K ⟶ A) (n : ℕ) (σ : ComposableArrows D n)
    (p : P.obj σ.left) :
    lift (SSet.const (Y := discrete.obj (P.obj σ.left)) p) (𝟙 (Δ[n] ⊗ K)) ≫ τ.family g n σ =
      snd Δ[n] K ≫ g ≫ τ.map p ≫ G.map σ.hom :=
  lift_const_discreteDesc _ p

/-- The family is coherent. -/
theorem family_isCoherent (τ : NaturalFamily P A G) (g : K ⟶ A) : (τ.family g).IsCoherent := by
  refine CoherentFamily.isCoherent_of_fibres fun k n θ σ p => ?_
  refine (congrArg (· ≫ G.map _) (τ.lift_const_family g k ((nerve D).map θ.op σ) _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (τ.lift_const_family g n σ p)).symm)
  have e : G.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ≫
      G.map ((nerve D).map θ.op σ).hom ≫
        G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) = G.map σ.hom :=
    (congrArg (G.map _ ≫ ·) (G.map_comp _ _).symm).trans ((G.map_comp _ _).symm.trans
      (congrArg G.map (map_comp_map_comp_map σ (Fin.zero_le _)
        (θ.toOrderHom.monotone (Fin.zero_le (Fin.last k))) (Fin.le_last _))))
  refine (congrArg (fun t => (snd Δ[k] K ≫ g ≫ t ≫ G.map ((nerve D).map θ.op σ).hom) ≫ G.map _)
    (τ.map_map _ p)).trans ?_
  simp only [Category.assoc, whiskerRight_snd_assoc]
  exact congrArg (fun t => snd Δ[k] K ≫ g ≫ τ.map p ≫ t) e

/-- The family is natural in the parameters. -/
theorem family_comap (τ : NaturalFamily P A G) (κ : K' ⟶ K) (g : K ⟶ A) :
    (τ.family g).comap κ = τ.family (κ ≫ g) := by
  funext n σ
  refine discrete_tensor_hom_ext fun p => ?_
  refine (lift_const_whiskerLeft (A := discrete.obj (P.obj σ.left)) p (𝟙 (Δ[n] ⊗ K'))
    (Δ[n] ◁ κ) (τ.family g n σ)).trans ?_
  refine (lift_const_lift (A := discrete.obj (P.obj σ.left)) p _ _).trans ?_
  refine (congrArg (_ ≫ ·) (τ.lift_const_family g n σ p)).trans ?_
  refine Eq.trans ?_ (τ.lift_const_family (κ ≫ g) n σ p).symm
  rw [Category.id_comp, whiskerLeft_snd_assoc, Category.assoc]

/-- The map to homotopy coherent natural transformations given by a strictly natural family. -/
def toCoherentNat (τ : NaturalFamily P A G) : A ⟶ coherentNat (P ⋙ discrete) G where
  app Δ := ↾fun y => ⟨τ.family (SSet.yonedaEquiv.symm y), τ.family_isCoherent _⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun y => Subtype.ext ?_
    change τ.family (SSet.yonedaEquiv.symm (A.map f y)) =
      (τ.family (SSet.yonedaEquiv.symm y)).comap (SSet.stdSimplex.map f.unop)
    rw [τ.family_comap, SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- The family after a map of the parameters. -/
def comp (τ : NaturalFamily P A G) (h : K ⟶ A) : NaturalFamily P K G where
  map p := h ≫ τ.map p
  map_map a p := by rw [τ.map_map, Category.assoc]

/-- The family restricted along a map of diagrams of sets. -/
def restrict (τ : NaturalFamily P A G) (α : P' ⟶ P) : NaturalFamily P' A G where
  map {d} p := τ.map (α.app d p)
  map_map a p := by rw [NatTrans.naturality_apply, τ.map_map]

/-- The family followed by a natural transformation. -/
def postcomp (τ : NaturalFamily P A G) (β : G ⟶ G') : NaturalFamily P A G' where
  map {d} p := τ.map p ≫ β.app d
  map_map a p := by rw [τ.map_map, Category.assoc, Category.assoc, β.naturality]

/-- Families with the same maps are equal. -/
@[ext]
theorem ext {τ τ' : NaturalFamily P A G} (h : ∀ {d : D} (p : P.obj d), τ.map p = τ'.map p) :
    τ = τ' := by
  obtain ⟨m, _⟩ := τ
  obtain ⟨m', _⟩ := τ'
  obtain rfl : @m = @m' := funext fun _ => funext fun p => h p
  rfl

/-- The map of a family after a map of the parameters. -/
theorem comp_toCoherentNat (τ : NaturalFamily P A G) (h : K ⟶ A) :
    h ≫ τ.toCoherentNat = (τ.comp h).toCoherentNat := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext
    (funext fun n => funext fun σ => discrete_tensor_hom_ext fun p => ?_)
  refine (τ.lift_const_family _ n σ p).trans
    (Eq.trans ?_ ((τ.comp h).lift_const_family _ n σ p).symm)
  refine congrArg (snd Δ[n] _ ≫ ·) ?_
  change SSet.yonedaEquiv.symm (h.app Δ y) ≫ _ = SSet.yonedaEquiv.symm y ≫ (h ≫ τ.map p) ≫ _
  rw [← SSet.yonedaEquiv_symm_comp]
  simp only [Category.assoc]

/-- The map of a restricted family. -/
theorem toCoherentNat_res (τ : NaturalFamily P A G) (α : P' ⟶ P) :
    τ.toCoherentNat ≫ coherentNat.res α G = (τ.restrict α).toCoherentNat := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext
    (funext fun n => funext fun σ => ?_)
  ext q ⟨p, r⟩
  rfl

/-- The map of a family followed by a natural transformation. -/
theorem toCoherentNat_postcomp (τ : NaturalFamily P A G) (β : G ⟶ G') :
    τ.toCoherentNat ≫ coherentNat.postcomp _ β = (τ.postcomp β).toCoherentNat := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => Subtype.ext
    (funext fun n => funext fun σ => ?_)
  ext q ⟨p, r⟩
  exact congrArg (fun f : G.obj σ.left ⟶ G'.obj σ.right => f.app q
    ((τ.map p).app q ((SSet.yonedaEquiv.symm y).app q r.2))) (β.naturality σ.hom)

/-- The value of the map of a family at an element. -/
theorem toCoherentNat_evalAt (τ : NaturalFamily P A G) (d : D) (p : P.obj d) :
    τ.toCoherentNat ≫ coherentNat.evalAt (F := P ⋙ discrete) d p = τ.map p := by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => ?_
  change SSet.yonedaEquiv ((τ.family (SSet.yonedaEquiv.symm y)).evalAt d p) = _
  have h : (τ.family (SSet.yonedaEquiv.symm y)).evalAt d p = SSet.yonedaEquiv.symm y ≫ τ.map p := by
    refine (lift_const_lift (A := discrete.obj (P.obj d)) p _ _).trans ?_
    refine (congrArg (_ ≫ ·) (τ.lift_const_family _ 0 (ComposableArrows.mk₀ d) p)).trans ?_
    refine (lift_snd_assoc _ _ _).trans ((Category.id_comp _).trans ?_)
    exact (congrArg (fun t => SSet.yonedaEquiv.symm y ≫ τ.map p ≫ t) (G.map_id d)).trans
      (congrArg (SSet.yonedaEquiv.symm y ≫ ·) (Category.comp_id _))
  rw [h]
  exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

/-- At a vertex the map of a family is the natural transformation with the same values. -/
theorem toCoherentNat_app_zero (τ : NaturalFamily P A G) (y : A _⦋0⦌) (β : P ⋙ discrete ⟶ G)
    (h : ∀ d (p : P.obj d), (τ.map p).app (op ⦋0⦌) y = (β.app d).app (op ⦋0⦌) p) :
    τ.toCoherentNat.app (op ⦋0⦌) y = coherentNat.ofNatTrans β := by
  refine Subtype.ext (funext fun n => funext fun σ => discrete_tensor_hom_ext fun p => ?_)
  refine (τ.lift_const_family _ n σ p).trans ?_
  have e : (G.map σ.hom).app (op ⦋0⦌) ((τ.map p).app (op ⦋0⦌) y) =
      (β.app σ.right).app (op ⦋0⦌) (P.map σ.hom p) := by
    rw [h]
    exact (congrArg (fun f => f.app (op ⦋0⦌) p) (β.naturality σ.hom)).symm
  rw [SSet.yonedaEquiv_symm_zero, ← Category.assoc (SSet.const y), SSet.const_comp, SSet.const_comp,
    SSet.comp_const, e]
  refine Eq.symm ?_
  change lift (SSet.const p) (𝟙 _) ≫ fst _ _ ≫ (P ⋙ discrete).map σ.hom ≫ β.app σ.right = _
  rw [lift_fst_assoc, ← Category.assoc, SSet.const_comp, SSet.const_comp]
  rfl

end NaturalFamily

/-- Transformations out of an empty diagram form a point. -/
theorem coherentNat.isIso_of_isEmpty (G : D ⥤ SSet.{u}) (hP : ∀ d, IsEmpty (P.obj d)) :
    IsIso (SSet.stdSimplex.isTerminalObj₀.from (coherentNat (P ⋙ discrete) G)) := by
  let τ : NaturalFamily P Δ[0] G :=
    ⟨fun {d} p => ((hP d).false p).elim, fun {d} _ _ p => ((hP d).false p).elim⟩
  refine ⟨τ.toCoherentNat, SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun y => ?_,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  ext q ⟨p, r⟩
  exact ((hP _).false p).elim

end HigherCat
