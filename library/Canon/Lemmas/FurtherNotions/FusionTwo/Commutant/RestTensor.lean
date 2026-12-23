/-
The exchange of a restored endofunctor next to composites.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.RestSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.MonoidalitySquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SplitSquare

/-!
# The exchange of a restored endofunctor next to composites

If two endofunctors over the endofunctors exchange with a restored endofunctor, so does their
composite. The exchange of endofunctors with the restored one next to the composite is pasted from
those next to the factors.

* `FurtherNotions.FusionTwo.restTensor`: the exchange with a composite.
* `FurtherNotions.FusionTwo.restPass_tensor`: the exchange next to a composite.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory (pasteNat)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open HigherFusion.ModuleTwoFunctor (postTransformation preTransformation assocχIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b a' b' : Q}

/-- A square with other legs, between isomorphic ends. -/
theorem core_legsBetween {x y : a ⟶ b} {x' y' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    (K : u₂ ≫ x' ≅ x ≫ v₂) (s : u ≅ u₂) (t : v ≅ v₂) (i : y' ≅ x') (j : x ≅ y) :
    LegsComm (whiskerLeftIso u i ≪≫ (whiskerRightIso s x' ≪≫ K ≪≫ whiskerLeftIso x t.symm) ≪≫
        whiskerRightIso j v)
      (whiskerLeftIso u₂ i ≪≫ K ≪≫ whiskerRightIso j v₂) s.hom t.hom := by
  simp only [LegsComm, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange, ← Bicategory.whiskerLeft_comp_assoc]
  simp

/-- A square with other legs. -/
theorem core_legsReplace {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    (K : u₂ ≫ x' ≅ x ≫ v₂) (s : u ≅ u₂) (t : v ≅ v₂) :
    LegsComm (whiskerRightIso s x' ≪≫ K ≪≫ whiskerLeftIso x t.symm) K s.hom t.hom := by
  simp [LegsComm]

/-- Commuting legs also commute with squares with another end. -/
theorem core_legsEnd {x y : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {K : u ≫ x' ≅ x ≫ v} {K₂ : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm K K₂ s t) (j : x ≅ y) :
    LegsComm (K ≪≫ whiskerRightIso j v) (K₂ ≪≫ whiskerRightIso j v₂) s t := by
  unfold LegsComm at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange, reassoc_of% h]

/-- Commuting legs also commute with squares with other legs. -/
theorem core_legsLeg {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ w w₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {K : u ≫ x' ≅ x ≫ v} {K₂ : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm K K₂ s t) (i : w ≅ u) (i₂ : w₂ ≅ u₂) {s' : w ⟶ w₂}
    (e : s' ≫ i₂.hom = i.hom ≫ s) :
    LegsComm (whiskerRightIso i x' ≪≫ K) (whiskerRightIso i₂ x' ≪≫ K₂) s' t := by
  unfold LegsComm at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← h, ← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc]

/-- A square is determined by one with other legs. -/
theorem core_legsSource {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {n n' : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂} {s' : u ≅ u₂}
    {t' : v ≅ v₂} (h : LegsComm n m s t) (h' : LegsComm n' m s'.hom t'.hom) (es : s = s'.hom)
    (et : t = t'.hom) : n = n' := by
  subst es et
  ext
  unfold LegsComm at h h'
  rw [← cancel_mono (x ◁ t'.hom), ← h, ← h']

/-- The image of a composite of 2-morphisms beside one another. -/
theorem core_mapReadComp {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : Q ⥤ᵖ P) {o p q : Q}
    {f f' : o ⟶ p} {g g' : p ⟶ q} (s : f ≅ f') (t : g ≅ g') :
    G.map₂ (readComp s t).hom ≫ (G.mapComp f' g').hom =
      (G.mapComp f g).hom ≫ G.map₂ s.hom ▷ G.map g ≫ G.map f' ◁ G.map₂ t.hom := by
  simp [readComp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right]

/-- An isomorphism followed by an inverse, and back. -/
theorem core_transSymm {f g h : a ⟶ b} (s : f ≅ g) (t : h ≅ g) :
    (s ≪≫ t.symm).hom ≫ t.hom = s.hom := by
  simp

/-- Exchanging a square twice. -/
theorem invertSquare_invertSquare {a b c d e f : Q} {v : a ⟶ b} {l' : b ⟶ c} {r' : c ⟶ d}
    {l : a ⟶ e} {r : e ⟶ f} {p : f ⟶ d} (K : v ≫ l' ≫ r' ≅ (l ≫ r) ≫ p) :
    invertSquare (invertSquare K) = K := by
  ext
  simp [invertSquare]

/-- Replacing the ends of a square and putting them back. -/
theorem conjSquare_back {x y : a ⟶ b} {x' y' : a' ⟶ b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (K : u ≫ x' ≅ x ≫ v) (e : y ≅ x) (e' : y' ≅ x') :
    Bicategory.conjSquare (Bicategory.conjSquare K e.symm e'.symm) e e' = K := by
  ext
  simp [Bicategory.conjSquare]

/-- A square is recovered from its exchanged square. -/
theorem core_recover {a b c d e f : Q} {v : a ⟶ b} {l' : b ⟶ c} {r' : c ⟶ d} {l : a ⟶ e}
    {r : e ⟶ f} {p : f ⟶ d} {x : a ⟶ c} {y : e ⟶ d} {N N₁ : l ≫ y ≅ x ≫ r'} {z : x ≅ v ≫ l'}
    {t : y ≅ r ≫ p} {K : v ≫ l' ≫ r' ≅ (l ≫ r) ≫ p} {g g' : a ⟶ d} {i : g ≅ v ≫ l' ≫ r'}
    {j : (l ≫ r) ≫ p ≅ g'} {L : g ≅ g'} (h : i ≪≫ K ≪≫ j = L)
    (h₁ : i ≪≫ invertSquare (Bicategory.conjSquare N z t) ≪≫ j = L)
    (h₂ : N₁ = Bicategory.conjSquare (invertSquare K) z.symm t.symm) : N₁ = N := by
  have e : K = invertSquare (Bicategory.conjSquare N z t) := by
    rw [← h₁] at h
    have h' := congrArg (fun q => i.symm ≪≫ q ≪≫ j.symm) h
    simpa using h'
  rw [h₂, e, invertSquare_invertSquare]
  ext
  simp [Bicategory.conjSquare]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {X : HalfBraided (OppEnd.monoidal k (evalModule k A))} {Y Z : LinearModuleEnd k (evalModule k A)}
  (r : RestExchange X Y) (s : RestExchange X Z)

/-- The exchange of the restored endofunctor with a composite. -/
def restTensor : RestExchange X ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Z) := fun m ↦
  readComp (r (Z.1.obj m)) (Y.1.map₂Iso (s m)) ≪≫
    (splitIso k (evalModule k A) (X.braiding.monoidality Y Z) m).symm

/-- The square is the inverse of the exchange with an endofunctor. -/
theorem invertSquare_restPass (G : LinearModuleEnd k A) (m : M) :
    invertSquare (Bicategory.conjSquare (restPass r G m) (exchangeSplit Y.1 G (restObj X) m)
      (exchangeSplit Y.1 (restObj X) G m)) = restSquare r G m :=
  (congrArg invertSquare (conjSquare_back (Q := M) (invertSquare (restSquare r G m))
    (exchangeSplit Y.1 G (restObj X) m) (exchangeSplit Y.1 (restObj X) G m))).trans
      (invertSquare_invertSquare (Q := M) (restSquare r G m))

/-- The square reads as that of the half-braiding. -/
theorem legsComm_restSquare (G : LinearModuleEnd k A) (m : M) :
    LegsComm (restSquare r G m) (actionSquare (X.braiding.app Y).hom G m) (G.1.map₂ (r m).hom)
      (r (G.1.obj m)).hom :=
  core_legsReplace (Q := M) _ (G.1.map₂Iso (r m)) (r (G.1.obj m))

variable {r} in
/-- The square at a composite is pasted from those at the factors. -/
theorem restSquare_tensor (hr : ∀ {m m' : M} (x : m ⟶ m'), SquareComm
      (exchangeNat Y.1 (restObj X) x) ((X.braiding.app Y).hom.trans.naturality x) (r m).hom
        (r m').hom) (G : LinearModuleEnd k A) (m : M) :
    whiskerLeftIso _ (assocχIso X.obj.1 Z.1 Y.1 G m) ≪≫ restSquare (restTensor r s) G m ≪≫
        whiskerRightIso (assocχIso Z.1 Y.1 X.obj.1 G m) _ =
      whiskerRightIso (G.1.mapComp (Y.1.χApp (restObj X) (Z.1.obj m))
          (Y.1.map (Z.1.χApp (restObj X) m))) _ ≪≫
        sqVPaste (pasteNat (restSquare r G (Z.1.obj m))
            (exchangeNat Y.1 (restObj X) (Z.1.χApp G m)).symm)
          (pasteNat (exchangeNat Y.1 G (Z.1.χApp (restObj X) m))
              (Y.1.toPseudofunctor.mapSquare (restSquare s G m)) ≪≫
            whiskerRightIso (assocχIso Z.1 X.obj.1 Y.1 G m) _) := by
  have h := actionSquare_splitIso (X.braiding.monoidality Y Z) G m
  rw [actionSquare_pre, actionSquare_post] at h
  have hl := core_legsBetween (Q := M)
    (actionSquare (X.braiding.app ((OppEnd.monoidal k (evalModule k A)).tensorObj Y Z)).hom G m)
    (G.1.map₂Iso (restTensor r s m)) (restTensor r s (G.1.obj m))
    (assocχIso X.obj.1 Z.1 Y.1 G m) (assocχIso Z.1 Y.1 X.obj.1 G m)
  have h₁ := (legsComm_restSquare r G (Z.1.obj m)).pasteNat
    (LegsComm.of_squareComm_symm (n := (exchangeNat Y.1 (restObj X) (Z.1.χApp G m)).symm)
      (m := ((X.braiding.app Y).hom.trans.naturality (Z.1.χApp G m)).symm) (hr (Z.1.χApp G m)))
  have h₂ := LegsComm.pasteNat (exchangeNat_map₂ Y.1 G (s m).hom)
    (Y.1.toPseudofunctor.mapSquare_legsComm (legsComm_restSquare s G m))
  have h₃ := h₁.sqVPaste (core_legsEnd (Q := M) h₂ (assocχIso Z.1 X.obj.1 Y.1 G m))
  have h₄ := core_legsLeg (Q := M) h₃ (G.1.mapComp _ _) (G.1.mapComp _ _)
    (core_mapReadComp (Q := M) (P := M) G.1.toPseudofunctor (r (Z.1.obj m)) (Y.1.map₂Iso (s m)))
  exact core_legsSource (Q := M) (hl.comp h) h₄
    (s' := G.1.map₂Iso (readComp (r (Z.1.obj m)) (Y.1.map₂Iso (s m))))
    (t' := readComp (r (Z.1.obj (G.1.obj m))) (Y.1.map₂Iso (s (G.1.obj m))))
    ((G.1.map₂_comp _ _).symm.trans (congrArg G.1.map₂ (core_transSymm (Q := M) _ _)))
    (core_transSymm (Q := M) _ _)

variable {r} in
/-- **The exchange with an endofunctor next to a composite is pasted from those next to the
factors.** -/
theorem restPass_tensor (hr : ∀ {m m' : M} (x : m ⟶ m'), SquareComm
      (exchangeNat Y.1 (restObj X) x) ((X.braiding.app Y).hom.trans.naturality x) (r m).hom
        (r m').hom) (G : LinearModuleEnd k A) (m : M) :
    restPass (restTensor r s) G m = pasteNat (restPass r G (Z.1.obj m))
      (Y.1.toPseudofunctor.mapSquare (restPass s G m)) := by
  let T := restObj X
  have h := invertSquare_splitComposite (D := M) (E := M) Y.1.toPseudofunctor
    (exchangeNat Y.1 T (Z.1.χApp G m)) (exchangeSplit Y.1 T G (Z.1.obj m))
    (exchangeSplit Z.1 T G m) (restPass r G (Z.1.obj m)) (restPass s G m)
    (exchangeSplit Y.1 G T (Z.1.obj m)) (exchangeSplit Z.1 G T m)
    (exchangeNat Y.1 G (Z.1.χApp T m)) (T.1.mapComp _ _) (G.1.mapComp _ _)
  exact core_recover (Q := M) (restSquare_tensor s hr G m) (h.trans (congrArg₂
    (fun K L => whiskerRightIso (G.1.mapComp (Y.1.χApp T (Z.1.obj m)) (Y.1.map (Z.1.χApp T m))) _ ≪≫
      sqVPaste (B := M) (pasteNat K (exchangeNat Y.1 T (Z.1.χApp G m)).symm)
        (pasteNat (exchangeNat Y.1 G (Z.1.χApp T m)) (Y.1.toPseudofunctor.mapSquare L) ≪≫
          whiskerRightIso (assocχIso Z.1 X.obj.1 Y.1 G m) _))
    (invertSquare_restPass r G (Z.1.obj m)) (invertSquare_restPass s G m)))
    (congrArg₂ (fun z t => Bicategory.conjSquare (B := M)
      (invertSquare (restSquare (restTensor r s) G m)) (Iso.symm z) (Iso.symm t))
        (exchangeSplit_composite Z.1 Y.1 G T m) (exchangeSplit_composite Z.1 Y.1 T G m))

end FurtherNotions.FusionTwo

end
