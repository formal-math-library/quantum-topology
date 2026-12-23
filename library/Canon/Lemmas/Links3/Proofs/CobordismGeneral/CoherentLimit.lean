/-
Limits of coherent diagrams of diagrams of simplicial sets.
-/
import Canon.Lemmas.Links3.Proofs.CobordismGeneral.CoherentFunctor
import Canon.Published3.HomotopyCoherent.CoherentLimit

/-!
# Limits of coherent functors

The limit of a coherent functor of the proofs consists of the families of maps out of the chains of
paths to the last vertices of the chains of arrows.  The official homotopy coherent limit has a map
for every vertex.  The paths to a vertex stay among the vertices before it, so that the values at
the last vertices determine the others, and the limits are isomorphic.

## Main results

* `Published3.Links.CoherentLimit.coneFamilyEquiv`: the compatible families are the official cones.
* `Published3.Links.CoherentLimit.limObjIso`, `Published3.Links.CoherentLimit.limIso`: the limits
  agree.
* `Published3.Links.CoherentLimit.limIso_hom_limRestrict`: so do their restriction maps.
-/

open CategoryTheory MonoidalCategory

universe v

namespace Published3.Links.CoherentLimit

open CobordismGeneral.CoherentLimits (Paths ConePaths chains constChain coneCompChain coneMapChain
  mapChain)
open Links.CoherentFunctor (equiv chainEquiv)

variable {m n : ℕ}

/-- The simplices of the paths from an added least element are the chains of such paths of the
proofs. -/
def coneEquiv (i : Fin (n + 1)) (q : SimplexCategoryᵒᵖ) :
    (conePaths (ULift.up.{0} i)).obj q ≃ (Fin (q.unop.len + 1) →o ConePaths.{0} i) where
  toFun c :=
    let c : ComposableArrows (SimplicialThickening.Path (⊥ : WithBot (ULift.{0} (Fin (n + 1))))
      (ULift.up.{0} i)) q.unop.len := c
    ⟨fun l => ⟨{x | (ULift.up.{0} x : WithBot (ULift.{0} (Fin (n + 1)))) ∈ (c.obj l).I},
      (c.obj l).right, fun _ hx => WithBot.coe_le_coe.1 ((c.obj l).le_right _ hx)⟩,
      fun _ _ h _ hx => (c.map (homOfLE h)).1.1.1 hx⟩
  invFun x :=
    { obj l := { I := {y | WithBot.recBotCoe (C := fun _ => Prop) True
                    (fun z => z.down ∈ (x l).1) y}
                 left := trivial
                 right := (x l).2.1
                 left_le := fun _ _ => bot_le
                 le_right := fun y hy => by
                  cases y with
                  | bot => exact bot_le
                  | coe y => exact WithBot.coe_le_coe.2 ((x l).2.2 hy) }
      map h := ⟨⟨⟨fun y hy => by
        cases y with
        | bot => trivial
        | coe y => exact x.monotone (leOfHom h) hy⟩⟩⟩ }
  left_inv c := by
    let c' : Fin (q.unop.len + 1) ⥤ SimplicialThickening.Path
      (⊥ : WithBot (ULift.{0} (Fin (n + 1)))) (ULift.up.{0} i) := c
    refine CategoryTheory.Functor.ext (G := c')
      (fun l => SimplicialThickening.Path.ext (Set.ext fun y => ?_))
      fun _ _ _ => InducedCategory.homEquiv.injective (Subsingleton.elim _ _)
    cases y with
    | bot => exact iff_of_true trivial (c'.obj l).left
    | coe y => exact Iff.rfl
  right_inv _ := rfl

/-- The image of a path under a monotone map. -/
theorem coneEquiv_map (θ : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) (q : SimplexCategoryᵒᵖ)
    (c : (conePaths (ULift.up.{0} i)).obj q) :
    coneEquiv (θ i) q ((conePaths.map θ.uliftMap (ULift.up i)).app q c) =
      coneMapChain θ (coneEquiv i q c) := by
  refine OrderHom.ext _ _ (funext fun l => ConePaths.ext (Set.ext fun y => ?_))
  constructor
  · rintro ⟨z, hz, hy⟩
    cases z with
    | bot => cases hy
    | coe z => exact ⟨z.down, hz, congrArg ULift.down (WithBot.coe_injective hy)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩

/-- The composition of paths. -/
theorem coneEquiv_comp (i j : Fin (n + 1)) (q : SimplexCategoryᵒᵖ)
    (c : (conePaths (ULift.up.{0} i)).obj q)
    (e : (thickeningPaths (ULift.up.{0} i) (ULift.up j)).obj q) :
    coneEquiv j q ((conePaths.comp (ULift.up i) (ULift.up j)).app q (c, e)) =
      coneCompChain (coneEquiv i q c) (chainEquiv i j q e) := by
  refine OrderHom.ext _ _ (funext fun l => ConePaths.ext (Set.ext fun y => or_congr_right ?_))
  constructor
  · rintro ⟨z, hz, hy⟩
    rwa [WithBot.coe_injective hy] at hz
  · exact fun h => ⟨_, h, rfl⟩

/-- The paths from an added least element as a simplicial set. -/
def coneIso (i : Fin (n + 1)) : conePaths (ULift.up.{0} i) ≅ chains (ConePaths i) :=
  NatIso.ofComponents (fun q => (coneEquiv i q).toIso) fun _ => rfl

/-- The elements up to `i`. -/
def initial (i : Fin (n + 1)) : Fin (i.val + 1) →o Fin (n + 1) :=
  ⟨Fin.castLE i.2, fun _ _ h => h⟩

/-- The paths to `i` stay among the elements up to `i`. -/
def cutChain (i : Fin (n + 1)) {k : ℕ} (x : Fin k →o ConePaths i) :
    Fin k →o ConePaths (Fin.last i.val) :=
  ⟨fun l => ⟨initial i ⁻¹' (x l).1, (x l).2.1, fun y _ => Fin.le_last y⟩,
    fun _ _ h _ hy => x.monotone h hy⟩

/-- Cutting a path undoes the inclusion. -/
theorem coneMapChain_cutChain (i : Fin (n + 1)) {k : ℕ} (x : Fin k →o ConePaths i) :
    coneMapChain (initial i) (cutChain i x) = x :=
  OrderHom.ext _ _ (funext fun l => ConePaths.ext (Set.image_preimage_eq_of_subset fun y hy =>
    ⟨⟨y.val, Nat.lt_succ_of_le ((x l).2.2 hy)⟩, rfl⟩))

/-- Cutting as a map of simplicial sets. -/
def cut (i : Fin (n + 1)) : chains (ConePaths i) ⟶ chains (ConePaths (Fin.last i.val)) where
  app _ := ↾fun x => cutChain i x

variable {P I : Type} [SmallCategory P] [Category.{v} I]
  {D : CobordismGeneral.CoherentLimits.CoherentFunctor P I} {d : I} {K : SSet.{0}}

/-- The values of an official cone at the last vertices of the chains. -/
def toFamily (y : CoherentFunctor.ConeFamily (equiv D) d K) : D.Family d K := fun _ c =>
  (coneIso (Fin.last _)).inv ▷ K ≫ y c ⟨Fin.last _⟩

/-- The official cone that a family gives. -/
def ofFamily (φ : D.Family d K) : CoherentFunctor.ConeFamily (equiv D) d K := fun _ σ i =>
  ((coneIso i.down).hom ≫ cut i.down) ▷ K ≫ φ i.down.val ((initial i.down).monotone.functor ⋙ σ)

/-- The values of an official cone are a compatible family. -/
theorem isCompatible_toFamily {y : CoherentFunctor.ConeFamily (equiv D) d K} (hy : y.IsCoherent) :
    D.IsCompatible (toFamily y) := by
  intro m' m θ c q x p u
  obtain ⟨x, rfl⟩ := (coneEquiv _ q).surjective x
  obtain ⟨p, rfl⟩ := (chainEquiv _ _ q).surjective p
  have h1 : (coneEquiv (Fin.last m) q).symm
      (coneCompChain (coneMapChain θ (coneEquiv _ q x)) (chainEquiv _ _ q p)) =
        (conePaths.comp (ULift.up (θ (Fin.last m'))) (ULift.up (Fin.last m))).app q
          ((conePaths.map θ.uliftMap (ULift.up (Fin.last m'))).app q x, p) :=
    (Equiv.symm_apply_eq _).2 ((congrArg (coneCompChain · _) (coneEquiv_map θ _ q x)).symm.trans
      (coneEquiv_comp _ _ q _ p).symm)
  refine (congrArg (fun z => (y c ⟨Fin.last m⟩).app q (z, u)) h1).trans
    ((hy.2 c ⟨θ (Fin.last m')⟩ ⟨Fin.last m⟩ _ p u).trans ?_)
  refine congrArg (fun z => (D.act c (θ (Fin.last m')) (Fin.last m) d).app q
    (chainEquiv _ _ q p, z)) ?_
  refine Eq.trans ?_ (congrArg (fun z => (y (θ.monotone.functor ⋙ c) ⟨Fin.last m'⟩).app q (z, u))
    ((coneEquiv _ q).symm_apply_apply x)).symm
  exact (congrArg (fun g : conePaths _ ⊗ K ⟶ _ => g.app q (x, u)) (hy.1 θ c ⟨Fin.last m'⟩)).symm

/-- The restriction of a monotone map to the elements up to `i`. -/
def restrictMap (θ : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    Fin (i.val + 1) →o Fin ((θ i).val + 1) :=
  ⟨fun j => ⟨θ (initial i j), Nat.lt_succ_of_le (θ.monotone (Fin.le_last j))⟩,
    fun _ _ h => θ.monotone h⟩

/-- Cutting commutes with monotone maps. -/
theorem cutChain_coneMapChain (θ : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) {k : ℕ}
    (x : Fin k →o ConePaths i) : cutChain (θ i) (coneMapChain θ x) =
      coneCompChain (coneMapChain (restrictMap θ i) (cutChain i x))
        (constChain (Paths.refl (Fin.last _))) := by
  refine OrderHom.ext _ _ (funext fun l => ConePaths.ext (Set.ext fun y => ?_))
  constructor
  · rintro ⟨z, hz, hy⟩
    have h := congrArg Fin.val hy
    exact Or.inl ⟨⟨z, Nat.lt_succ_of_le ((x l).2.2 hz)⟩, hz, Fin.ext h⟩
  · rintro (⟨z, hz, rfl⟩ | rfl)
    · exact ⟨_, hz, rfl⟩
    · exact ⟨i, (x l).2.1, rfl⟩

section Compose

variable {i j : Fin (n + 1)} (h : i ≤ j) {k : ℕ}

/-- The elements up to `i` are elements up to `j`. -/
def initialLE : Fin (i.val + 1) →o Fin (j.val + 1) :=
  ⟨Fin.castLE (Nat.succ_le_succ h), fun _ _ h => h⟩

/-- A path from `i` to `j` stays among the elements up to `j`. -/
def cutPath (p : Fin k →o Paths i j) :
    Fin k →o Paths (initialLE h (Fin.last i.val)) (Fin.last j.val) :=
  ⟨fun l => ⟨initial j ⁻¹' (p l).1, (p l).2.1, (p l).2.2.1, fun _ hy => (p l).2.2.2 hy⟩,
    fun _ _ h _ hy => p.monotone h hy⟩

/-- Cutting a path undoes the inclusion. -/
theorem mapChain_cutPath (p : Fin k →o Paths i j) : mapChain (initial j) (cutPath h p) = p :=
  OrderHom.ext _ _ (funext fun l => Paths.ext (Set.image_preimage_eq_of_subset fun y hy =>
    ⟨⟨y.val, Nat.lt_succ_of_le ((p l).2.2.2 hy).2⟩, rfl⟩))

/-- Cutting commutes with the composition of paths. -/
theorem cutChain_coneCompChain (x : Fin k →o ConePaths i) (p : Fin k →o Paths i j) :
    cutChain j (coneCompChain x p) =
      coneCompChain (coneMapChain (initialLE h) (cutChain i x)) (cutPath h p) := by
  refine OrderHom.ext _ _ (funext fun l => ConePaths.ext (Set.ext fun y => or_congr_left ?_))
  constructor
  · exact fun hy => ⟨⟨y.val, Nat.lt_succ_of_le ((x l).2.2 hy)⟩, hy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz

end Compose

/-- A compatible family gives an official cone. -/
theorem isCoherent_ofFamily {φ : D.Family d K} (hφ : D.IsCompatible φ) :
    (ofFamily φ).IsCoherent := by
  constructor
  · intro m n θ σ i
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun ⟨c, s⟩ => ?_
    exact ((congrArg (fun z => (φ _ ((initial (θ i.down)).monotone.functor ⋙ σ)).app q (z, s))
      ((congrArg (cutChain _) (coneEquiv_map θ i.down q c)).trans
        (cutChain_coneMapChain θ i.down _))).trans ((hφ _ _ (restrictMap θ i.down) _ q _ _ s).trans
          (D.act_refl _ _ d q _))).symm
  · intro n σ i j q c e s
    have h : i.down ≤ j.down := (chainEquiv i.down j.down q e 0).le
    refine (congrArg (fun z => (φ _ ((initial j.down).monotone.functor ⋙ σ)).app q (z, s))
      ((congrArg (cutChain _) (coneEquiv_comp i.down j.down q c e)).trans
        (cutChain_coneCompChain h _ _))).trans ((hφ _ _ (initialLE h) _ q _ _ s).trans
          ((D.act_map (initial j.down) σ _ _ d q _ _).trans ?_))
    exact congrArg (fun p => (D.act σ i.down j.down d).app q (p, _)) (mapChain_cutPath h _)

/-- **Cones.** The compatible families of the proofs are the official homotopy coherent cones. -/
def coneFamilyEquiv : {y : CoherentFunctor.ConeFamily (equiv D) d K // y.IsCoherent} ≃
    {φ : D.Family d K // D.IsCompatible φ} where
  toFun y := ⟨toFamily y.1, isCompatible_toFamily y.2⟩
  invFun φ := ⟨ofFamily φ.1, isCoherent_ofFamily φ.2⟩
  left_inv y := by
    refine Subtype.ext (funext fun n => funext fun σ => funext fun i =>
      SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun ⟨c, s⟩ => ?_)
    have h : (conePaths.map (initial i.down).uliftMap ⟨Fin.last _⟩).app q
        ((coneEquiv _ q).symm (cutChain i.down (coneEquiv i.down q c))) = c :=
      (coneEquiv i.down q).injective ((coneEquiv_map (initial i.down) _ q _).trans
        (coneMapChain_cutChain i.down (coneEquiv i.down q c)))
    exact (congrArg (fun g : conePaths _ ⊗ K ⟶ _ => g.app q (_, s))
      (y.2.1 (initial i.down) σ ⟨Fin.last _⟩)).trans
        (congrArg (fun c => (y.1 σ i).app q (c, s)) h)
  right_inv φ := rfl

variable (D d)

/-- **The limits agree** at every object of `I`. -/
def limObjIso : (equiv D).limObj d ≅ D.limObj d :=
  NatIso.ofComponents (fun _ => coneFamilyEquiv.toIso) fun _ => rfl

/-- **The limits agree** as diagrams on `I`. -/
def limIso : (equiv D).lim ≅ D.lim :=
  NatIso.ofComponents (limObjIso D) fun _ => rfl

/-- The isomorphism is compatible with the restriction along functors. -/
theorem limIso_hom_limRestrict {Q : Type} [SmallCategory Q] (g : Q ⥤ P) :
    (limIso D).hom ≫ D.limRestrict g = (equiv D).limRestrict g ≫ (limIso (D.restrict g)).hom :=
  rfl

end Published3.Links.CoherentLimit
