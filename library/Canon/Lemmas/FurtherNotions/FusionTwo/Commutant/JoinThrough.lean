/-
Absorbing the action of an object inverts joining it with a module 2-functor.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AbsorptionAssociative
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PairPassNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassBraid

/-!
# Absorption inverts joining

Let `M` be a linear module 2-category over `C` and `G` a linear module 2-functor from `M` to `C`.
The endofunctors `c ▷ -` of `M` absorb the values of `G`: there are equivalences
`G (c ▷ n) ▷ m ⟶ c ▷ G n ▷ m`. They invert the 1-morphisms that join `c` with `G n`, as module
transformations over the endofunctors of `M`.

* `FurtherNotions.FusionTwo.joinThrough`: joining an object with a value of `G`.
* `FurtherNotions.FusionTwo.isInverseSquare_joinThrough`: the two exchange with endofunctors inversely.
* `FurtherNotions.FusionTwo.joinThroughUnit`: absorption inverts joining.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open HigherFusion.ModuleTwoFunctor (preTransformation)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A comparison pasted from an associativity cell and a naturality square, without its units. -/
theorem core_throughPass {R : Type u₁} [Bicategory.{w₁, v₁} R] (F : R ⥤ᵖ Q) {o₀ o₁ o₂ s₀ : Q}
    {r₀ r₁ r₂ : R} {θ₁ : o₀ ⟶ o₁} {θ₂ : o₁ ⟶ o₂} {χ₁ : o₁ ⟶ F.obj r₁} {χ₂ : o₂ ⟶ F.obj r₂}
    {w₁ : o₀ ⟶ s₀} {q : s₀ ⟶ F.obj r₀} {a : r₀ ⟶ r₁} {b : r₁ ⟶ r₂}
    (lc : θ₁ ≫ χ₁ ≅ (w₁ ≫ q) ≫ F.map a) (pn : θ₂ ≫ χ₂ ≅ χ₁ ≫ F.map b)
    {ec : θ₁ ≫ χ₁ ≅ w₁ ≫ q ≫ F.map a} (hec : ec = lc ≪≫ α_ _ _ _) {w₂ : s₀ ⟶ s₀} (i : w₂ ≅ 𝟙 s₀)
    {w : o₀ ⟶ s₀} {μ : w₁ ≫ w₂ ⟶ w} {σ : w ⟶ w₁} (hμ : μ ≫ σ = w₁ ◁ i.hom ≫ (ρ_ w₁).hom)
    {κ : (θ₁ ≫ θ₂) ≫ χ₂ ≫ 𝟙 _ ≅ w ≫ q ≫ F.map (a ≫ b)}
    (hκ : κ.hom = (pasteNat (α_ _ _ _ ≪≫ whiskerLeftIso θ₁ pn ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ec (F.map b) ≪≫ α_ _ _ _)
      (whiskerRightIso (whiskerLeftIso q (F.mapComp a b) ≪≫ (α_ _ _ _).symm).symm (𝟙 _) ≪≫
        ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso i.symm _)).hom ≫ μ ▷ (q ≫ F.map (a ≫ b))) :
    κ.hom ≫ σ ▷ _ = (θ₁ ≫ θ₂) ◁ (ρ_ χ₂).hom ≫ (F.compOver lc pn).hom ≫ (α_ w₁ q _).hom := by
  rw [hκ, Category.assoc, ← comp_whiskerRight, hμ, hec]
  simp [pasteNat, Pseudofunctor.compOver, sqVPaste]

/-- Inverting a square in one direction and then in the other is inverting it in the opposite
order. -/
theorem core_invertTwice {a a' a'' b b' : Q} {p : a' ⟶ a''} {p' : a'' ⟶ a'} {q : a'' ⟶ b'}
    {q' : b' ⟶ a''} {x : a ⟶ b} {x' : b ⟶ a} {θ : a' ⟶ a} {ψ : a ⟶ a'} {θF : b' ⟶ b} {ψF : b ⟶ b'}
    {bk : b ⟶ a''} {ηp : 𝟙 a' ≅ p ≫ p'} {ηq : 𝟙 a'' ≅ q ≫ q'} {ηx : 𝟙 a ≅ x ≫ x'}
    {u : 𝟙 a' ≅ θ ≫ ψ} {uF : 𝟙 b' ≅ θF ≫ ψF} {ζ : 𝟙 a'' ≅ (q ≫ θF) ≫ bk} {s : bk ≅ ψF ≫ q'}
    (hs : InverseCells ζ (pasteUnit ηq uF) (𝟙 _) s.hom) {N : θ ≫ x ≅ (p ≫ q) ≫ θF}
    {E : x ≫ bk ≅ ψ ≫ p} (hE : IsInverseSquare u ζ (N ≪≫ α_ p q θF).symm E)
    {K : θF ≫ x' ≅ (q' ≫ p') ≫ θ} (hK : IsInverseSquare (pasteUnit ηp ηq) ηx N K)
    {L : ψF ≫ q' ≫ p' ≅ x' ≫ ψ} {n : ψ ≫ p ≅ x ≫ ψF ≫ q'} (hn : n = E.symm ≪≫ whiskerLeftIso x s)
    (hL : IsInverseSquare ηx ηp n (α_ ψF q' p' ≪≫ L)) (hθ : IsEquivalence θF)
    (hpq : IsEquivalence (p ≫ q ≫ θF)) : IsInverseSquare uF u K.symm L.symm := by
  subst hn
  obtain ⟨W, hW⟩ := IsInverseSquare.exists_of_isEquivalence hθ uF u K.symm
  have h₁ := core_pairUnits (L := K.symm) hK hW
  have h₂ := core_pairUnits (ηP := ηp) (ηK := ηx) (L := E.symm)
    (W := whiskerRightIso s p' ≪≫ α_ ψF q' p' ≪≫ L) hE (by
      unfold IsInverseSquare SquareComm at hL ⊢
      simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom] at hL ⊢
      rw [← hL]
      simp)
  have h₃ := ((h₁.comp h₂).comp (hs.pasteSecond ηp)).comp
    (InverseCells.inv (φ := α_ _ _ _) (ψ := (α_ _ _ _).symm) (InverseCells.assoc ηp ηq uF))
  have h₄ := InverseCells.unique (φ := Iso.refl _) (hpq.of_iso (α_ p q θF).symm)
    (h₃.of_eq (by simp) rfl) (ψ₂ := 𝟙 _) (by simp [InverseCells])
  have h₅ : W = L.symm := by
    ext
    rw [← cancel_epi W.inv, Iso.inv_hom_id]
    refine h₄.symm.trans ?_
    simp
  exact h₅ ▸ hW

/-- The inverses of two cells commute with 2-morphisms between the legs if the cells do. -/
theorem core_legsSymm {a b a' b' : Q} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {κ : x ≫ v ≅ u ≫ x'} {n : x ≫ v₂ ≅ u₂ ≫ x'} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : κ.hom ≫ s ▷ x' = x ◁ t ≫ n.hom) : LegsComm κ.symm n.symm s t := by
  simp only [LegsComm, Iso.symm_hom]
  rw [Iso.eq_inv_comp, reassoc_of% h]
  simp

/-- A square commutes with isomorphisms of its legs if these are carried along. -/
theorem core_legsCarry {a b a' b' : Q} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) (s : u ≅ u₂) (t : v ≅ v₂) :
    LegsComm n (whiskerRightIso s.symm x' ≪≫ n ≪≫ whiskerLeftIso x t) s.hom t.hom := by
  simp [LegsComm]

/-- The inverse of a cell whose legs are read without units. -/
theorem core_readInverse {a b c d : Q} {x x₁ : a ⟶ b} {y y' : b ⟶ c} {z : a ⟶ d} {t t₁ : d ⟶ c}
    (r : x₁ ≅ x) (r' : t₁ ≅ t) (n : x₁ ≫ y ≅ z ≫ t₁) (s : y ≅ y') :
    whiskerLeftIso z r'.symm ≪≫ n.symm ≪≫ readComp r s =
      (whiskerRightIso r.symm y ≪≫ n ≪≫ whiskerLeftIso z r').symm ≪≫ whiskerLeftIso x s := by
  ext
  simp [readComp]

/-- Two inverse squares form a square that commutes with the units. -/
theorem core_unitLegs {a b c d : Q} {i l : a ⟶ a} {h : a ⟶ b} {f : a ⟶ c} {f' : c ⟶ a} {g : b ⟶ d}
    {g' : d ⟶ b} {y : c ⟶ d} {K₁ : f ≫ y ≅ h ≫ g} {K₂ : f' ≫ h ≅ y ≫ g'} {η : 𝟙 a ≅ f ≫ f'}
    {η' : 𝟙 b ≅ g ≫ g'} (H : IsInverseSquare η η' K₁.symm K₂.symm) (e : i ≅ 𝟙 a)
    {K₀ : i ≫ h ≅ h ≫ 𝟙 b} (h₀ : K₀ = whiskerRightIso e h ≪≫ λ_ h ≪≫ (ρ_ h).symm)
    {K₃ : l ≫ h ≅ h ≫ g ≫ g'} (μ : l ≅ f ≫ f') (h₃ : LegsComm K₃ (sqVPaste K₁ K₂) μ.hom (𝟙 _))
    {t : i ⟶ l} (ht : t = e.hom ≫ η.hom ≫ μ.inv) : LegsComm K₀ K₃ t η'.hom := by
  subst h₀ ht
  have h₄ : K₃.hom = μ.hom ▷ h ≫ (sqVPaste K₁ K₂).hom := by simpa [LegsComm] using h₃.symm
  have h₅ : h ◁ η'.hom = (idNat h).hom ≫ η.hom ▷ h ≫ (sqVPaste K₁ K₂).hom := by
    have h₆ : (pasteNat K₁.symm K₂.symm).hom ≫ (sqVPaste K₁ K₂).hom = 𝟙 _ := by
      simp [pasteNat, sqVPaste]
    rw [← reassoc_of% (show _ = _ from H), h₆, Category.comp_id]
  unfold LegsComm
  rw [h₄, h₅]
  simp [idNat]

/-- The image of a unit, from the image of its 2-morphism. -/
theorem core_mapUnit₂ {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {a b : P} {x : a ⟶ b}
    {y : b ⟶ a} (η : 𝟙 a ≅ x ≫ y) :
    F.map₂ η.hom = (F.mapId a).hom ≫ (F.mapUnitIso η).hom ≫ (F.mapComp x y).inv := by
  simp [Pseudofunctor.mapUnitIso]

/-- The inverse of the comparison of a restricted transformation is a pasting. -/
theorem core_preSymm {a b c d a' b' : Q} {f : a ⟶ b} {y : b ⟶ c} {x : a ⟶ d} {t : d ⟶ c}
    {z : c ⟶ a'} {z' : d ⟶ b'} {t' : b' ⟶ a'} (κ : x ≫ t ≅ f ≫ y) (N : z' ≫ t' ≅ t ≫ z) :
    (α_ x z' t' ≪≫ whiskerLeftIso x N ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso κ z ≪≫
      α_ _ _ _).symm = pasteNat κ.symm N.symm := by
  ext
  simp [pasteNat]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- Acting on a composite with an identity. -/
theorem mergeRight_id {A : ModuleTwoCategory MC M} (c : C) {m m' : M} (t : m ⟶ m') :
    (A.mergeRight c t (𝟙 m')).hom ≫ (A.actBy c).map₂ (ρ_ t).hom =
      A.actHom (𝟙 c) t ◁ (A.actIdIso c m').hom ≫ (ρ_ _).hom := by
  have h := (A.actBy c).map₂_right_unitor t
  rw [actBy_mapId] at h
  exact (Iso.eq_inv_comp _).1 (h.trans (congrArg (· ≫ _)
    (congrArg Iso.inv (A.actBy_mapComp c t (𝟙 m')))))

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {A : ModuleTwoCategory MC M} (F : LinearModuleEnd k A)

/-- The comparison of free module 2-functors is the associativity cell of the module 2-functor. -/
theorem evalComparison_eq (c d : C) (m : M) :
    F.1.evalComparison m c d = liftCell F.1 c d m ≪≫ α_ _ _ _ :=
  congrArg (fun e => e ≪≫ α_ _ _ _) (congrArg Iso.symm (IsInverseSquare.unique
    (A.isEquivalence_assocApp c d (F.1.obj m)) (F.1.evalSquare_spec m c d)
    (isInverseSquare_liftCell F c d m)))

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)}

section Join

variable (k G)

/-- The 1-morphisms `c ▷ G n ▷ m ⟶ G (c ▷ n) ▷ m`, as a module transformation. -/
def joinThrough (c : C) (n : M) : (OppEnd.monoidal k (evalModule k A)).tensorObj
    ((comm k A).obj c) ((comm k A).obj (G.obj n)) ⟶ (comm k A).obj (G.obj (A.actObj c n)) :=
  pairPass k A c (G.obj n) ≫ (comm k A).map (G.χApp c n)

end Join

variable (hG : G.toPseudofunctor.IsLinear k) (c : C) (n m : M)

/-- The comparison of `throughPass`, without units. -/
theorem throughPass_comparison :
    ((throughPass hG F m).hom.comparison c n).hom ≫
        (A.actBy c).map₂ (ρ_ (F.1.χApp (G.obj n) m)).hom ▷
          ((OppEnd.monoidal k A).tensorObj F (through hG m)).1.χApp c n =
      (through hG (F.1.obj m)).1.χApp c n ◁ (ρ_ (F.1.χApp (G.obj (A.actObj c n)) m)).hom ≫
        (F.1.toPseudofunctor.compOver (liftCell F.1 c (G.obj n) m)
          (FarTopology.Fusion.passNat F.1 (G.χApp c n) m)).hom ≫ (α_ _ _ _).hom :=
  core_throughPass (Q := M) F.1.toPseudofunctor (liftCell F.1 c (G.obj n) m)
    (FarTopology.Fusion.passNat F.1 (G.χApp c n) m) (ec := F.1.evalComparison m c (G.obj n))
    (evalComparison_eq F c (G.obj n) m) (A.actIdIso c _)
    (μ := (A.mergeRight c (F.1.χApp (G.obj n) m) (𝟙 _)).hom) (mergeRight_id c _)
    (ModuleTwoFunctor.comp_comparison_hom (preTransformation G (F.1.evalHom m))
      (ModuleTwoFunctor.assocTransformationInv G (A.freeFunctor m) F.1) c n)

/-- Joining exchanges with an endofunctor. -/
theorem isInverseSquare_joinSquare : IsInverseSquare
    (pasteUnit ((A.actBy c).mapUnitIso (backUnit F (G.obj n) m))
      (backUnit F c (A.actObj (G.obj n) m)))
    (backUnit F (G.obj (A.actObj c n)) m)
    (F.1.toPseudofunctor.compOver (liftCell F.1 c (G.obj n) m)
      (FarTopology.Fusion.passNat F.1 (G.χApp c n) m))
    (actionSquare (joinThrough k G c n).hom F m) :=
  isInverseSquare_compOver (θ := (pairPass k A c (G.obj n)).hom) (θ' := actPassMap (G.χApp c n))
    F (isInverseSquare_pairPass F c (G.obj n) m)
    (isInverseSquare_actPassComparison (G.χApp c n) F m)

/-- The exchange of an action with `throughPass`, without units. -/
def throughExchange : F.1.χApp (G.obj (A.actObj c n)) m ≫
      backApp ((OppEnd.monoidal k A).tensorObj F (through hG m)) c n ≅
    backApp (through hG (F.1.obj m)) c n ≫ A.actHom (𝟙 c) (F.1.χApp (G.obj n) m) :=
  whiskerRightIso (ρ_ (F.1.χApp (G.obj (A.actObj c n)) m)).symm _ ≪≫
    exchangeSquare (actPassFunctor k A c) (throughPass hG F m) n ≪≫
      whiskerLeftIso _ ((A.actBy c).map₂Iso (ρ_ (F.1.χApp (G.obj n) m)))

/-- It inverts the comparison. -/
theorem isInverseSquare_throughExchange :
    IsInverseSquare (backUnit (through hG (F.1.obj m)) c n)
      (backUnit ((OppEnd.monoidal k A).tensorObj F (through hG m)) c n)
      (F.1.toPseudofunctor.compOver (liftCell F.1 c (G.obj n) m)
        (FarTopology.Fusion.passNat F.1 (G.χApp c n) m) ≪≫ α_ _ _ _).symm
      (throughExchange F hG c n m) :=
  isInverseSquare_changeLegs (isInverseSquare_exchangeSquare (throughPass hG F m) c n)
    (σ := (A.actBy c).map₂Iso (ρ_ (F.1.χApp (G.obj n) m)))
    (τ := ρ_ (F.1.χApp (G.obj (A.actObj c n)) m))
    (core_legsSymm (Q := M) (throughPass_comparison F hG c n m)) (core_legsCarry (Q := M) _ _ _)

/-- **Joining and absorption exchange with the endofunctors inversely.** -/
theorem isInverseSquare_joinThrough :
    IsInverseSquare (F.1.toPseudofunctor.mapUnitIso (backUnit (through hG m) c n))
      (backUnit (through hG (F.1.obj m)) c n) (actionSquare (joinThrough k G c n).hom F m).symm
      (actionSquare (absorb hG ((comm k A).obj c) n).hom F m).symm :=
  core_invertTwice (Q := M) (ηp := (A.actBy c).mapUnitIso (backUnit F (G.obj n) m))
    (ηx := backUnit F (G.obj (A.actObj c n)) m)
    (inverseCells_exchangeSplit F (through hG m) c n)
    (isInverseSquare_throughExchange F hG c n m) (isInverseSquare_joinSquare F c n m)
    (core_readInverse (Q := M) (ρ_ (F.1.χApp (G.obj (A.actObj c n)) m))
      ((A.actBy c).map₂Iso (ρ_ (F.1.χApp (G.obj n) m)))
      (exchangeSquare (actPassFunctor k A c) (throughPass hG F m) n)
      (exchangeSplit (actPassFunctor k A c) F (through hG m) n))
    (isInverseSquare_absorb hG ((comm k A).obj c).1 n F m)
    (Bicategory.isEquivalence_map F.1.toPseudofunctor ((through hG m).1.isEquivalence_χApp c n))
    (IsEquivalence.comp
      (Bicategory.isEquivalence_map (A.actBy c) (F.1.isEquivalence_χApp (G.obj n) m))
      (((OppEnd.monoidal k A).tensorObj F (through hG m)).1.isEquivalence_χApp c n))

variable {m} in
/-- Joining is natural as the endofunctor `G - ▷ m` is in `m`. -/
theorem joinThrough_naturality {m' : M} (x : m ⟶ m') :
    (joinThrough k G c n).hom.trans.naturality x =
      ((throughMap hG x).hom.comparison c n).symm := by
  have h := core_preSymm (Q := M) ((A.freeMap x).comparison c (G.obj n))
    ((A.freeMap x).trans.naturality (G.χApp c n))
  have h' : ((A.freeMap x).trans.naturality (G.χApp c n)).symm =
      (actTrans A (G.χApp c n)).naturality x :=
    (A.actNat_symm _ _).trans (actTrans_naturality A (G.χApp c n) x).symm
  rw [h'] at h
  exact h.symm

/-- **Absorption inverts joining.** -/
def joinThroughUnit : 𝟙 ((OppEnd.monoidal k (evalModule k A)).tensorObj ((comm k A).obj c)
      ((comm k A).obj (G.obj n))) ≅
    joinThrough k G c n ≫ absorb hG ((comm k A).obj c) n :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ backUnit (through hG m) c n) fun x ↦ by
      have h := isInverseSquare_exchangeSquare (throughMap hG x) c n
      rw [← joinThrough_naturality hG c n x] at h
      exact h)
    ((isModuleModification_iff _).2 fun F m ↦
      core_unitLegs (Q := M) (isInverseSquare_joinThrough F hG c n m) (F.1.mapId _)
        (actionSquare_id _ F m) (F.1.mapComp _ _)
        (actionSquare_comp (joinThrough k G c n).hom (absorb hG ((comm k A).obj c) n).hom F m)
        (core_mapUnit₂ (P := M) (Q := M) F.1.toPseudofunctor _)))

end FurtherNotions.FusionTwo

end
