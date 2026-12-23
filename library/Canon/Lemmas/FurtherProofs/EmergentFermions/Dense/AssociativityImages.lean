/-
Associativity cells at the images of a monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.HomomorphismSides
import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorAlong

/-!
# Associativity cells at images

Let `H` and `K` be monoidal homomorphisms out of the same monoidal bicategory, with an equivalence
from `K` to `H` followed by a pseudofunctor `G`, and let the comparison of tensor products of `K`
lie over that of `H` along a comparison `χ` of `G`. Then `χ` has associativity cells at the images
of `H`, natural for the images of 1-morphisms, for which those of `K` lie over those of `H`.

* `FurtherProofs.EmergentFermions.exists_assocCell_images`: these cells.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Divide

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : M ⥤ᵖ D}

/-- If the second factor of a composite is an equivalence, there is a square over the first factor
for which given 2-morphisms lie over one another. -/
theorem exists_overCell_compOver_first {n₀ n₁ n₂ : D} {m₀ m₁ m₂ : M} {x₀ : n₀ ⟶ F.obj m₀}
    {x₁ : n₁ ⟶ F.obj m₁} {x₂ : n₂ ⟶ F.obj m₂} {p : n₀ ⟶ n₁} {q : n₁ ⟶ n₂} {r : n₀ ⟶ n₂}
    {y : m₀ ⟶ m₁} {z : m₁ ⟶ m₂} {w : m₀ ⟶ m₂} (hz : Bicategory.IsEquivalence z)
    (Q : q ≫ x₂ ≅ x₁ ≫ F.map z) (R : r ≫ x₂ ≅ x₀ ≫ F.map w) (s : p ≫ q ≅ r) (t : y ≫ z ≅ w) :
    ∃ P : p ≫ x₁ ≅ x₀ ≫ F.map y, F.OverCell (F.compOver P Q) R s.hom t.hom := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := SymBicatGeneral.isEquivalence_pseudofunctor_map F hz
  let E := (Bicategory.Equivalence.mkOfAdjointifyCounit η ε).postcompEquivalence n₀
  let i : (p ≫ x₁) ≫ F.map z ≅ (x₀ ≫ F.map y) ≫ F.map z := α_ _ _ _ ≪≫ whiskerLeftIso p Q.symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso s x₂ ≪≫ R ≪≫
      whiskerLeftIso x₀ ((F.map₂Iso t).symm ≪≫ F.mapComp y z) ≪≫ (α_ _ _ _).symm
  have hi : (E.fullyFaithfulFunctor.preimageIso i).hom ▷ F.map z = i.hom :=
    E.fullyFaithfulFunctor.map_preimage i.hom
  have e : x₀ ◁ F.map₂ t.inv ≫ x₀ ◁ F.map₂ t.hom = 𝟙 _ :=
    whiskerLeft_inv_hom x₀ (F.map₂Iso t)
  refine ⟨E.fullyFaithfulFunctor.preimageIso i, Pseudofunctor.overCell_of_compOver_iff.2 ?_⟩
  simp [LegsComm, sqVPaste, hi, i, e]

/-- A square lying over another gives a cube on the squares between their sides. -/
theorem squareComm_of_overCell {p q p' q' : D} {P Q P' Q' : M} {e : p ⟶ F.obj P} {f : q ⟶ F.obj Q}
    {e' : p' ⟶ F.obj P'} {f' : q' ⟶ F.obj Q'} {x : p ⟶ q} {X : P ⟶ Q} {nx : x ≫ f ≅ e ≫ F.map X}
    {x' : p' ⟶ q'} {X' : P' ⟶ Q'} {nx' : x' ≫ f' ≅ e' ≫ F.map X'} {u : p ⟶ p'} {U : P ⟶ P'}
    {nu : u ≫ e' ≅ e ≫ F.map U} {v : q ⟶ q'} {V : Q ⟶ Q'} {nv : v ≫ f' ≅ f ≫ F.map V}
    {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V}
    (h : F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom) :
    SquareComm (pasteNat n nv) (pasteNat nu (F.mapSquare N)) nx.hom nx'.hom := by
  have h' : LegsComm (sqVPaste nu nx') (sqVPaste nx nv) n.hom (F.mapSquare N).hom :=
    Pseudofunctor.overCell_compOver_compOver_iff.1 h
  unfold LegsComm at h'
  unfold SquareComm
  rw [← cancel_epi (α_ u x' f').hom, ← cancel_mono (α_ e (F.map X) (F.map V)).hom]
  simpa [pasteNat, sqVPaste] using h'.symm

/-- The first of two pasted squares. -/
theorem pasteNat_hom_eq {a b c a' b' c' : D} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} (n : u ≫ x' ≅ x ≫ v)
    (m : v ≫ y' ≅ y ≫ w) : (α_ _ _ _).hom ≫ (pasteNat n m).hom ≫ (α_ _ _ _).hom ≫
      x ◁ m.inv ≫ (α_ _ _ _).inv = n.hom ▷ y' := by
  simp [pasteNat]

/-- If a pasting of squares lies over one and so do the second factors, then so do the first
factors. -/
theorem overCell_fst_of_pasteNat {p q r p' q' r' : D} {P Q R P' Q' R' : M}
    {e : p ⟶ F.obj P} {f : q ⟶ F.obj Q} {g : r ⟶ F.obj R}
    {e' : p' ⟶ F.obj P'} {f' : q' ⟶ F.obj Q'} {g' : r' ⟶ F.obj R'}
    {x : p ⟶ q} {X : P ⟶ Q} {nx : x ≫ f ≅ e ≫ F.map X}
    {y : q ⟶ r} {Y : Q ⟶ R} {ny : y ≫ g ≅ f ≫ F.map Y}
    {x' : p' ⟶ q'} {X' : P' ⟶ Q'} {nx' : x' ≫ f' ≅ e' ≫ F.map X'}
    {y' : q' ⟶ r'} {Y' : Q' ⟶ R'} {ny' : y' ≫ g' ≅ f' ≫ F.map Y'}
    {u : p ⟶ p'} {U : P ⟶ P'} {nu : u ≫ e' ≅ e ≫ F.map U}
    {v : q ⟶ q'} {V : Q ⟶ Q'} {nv : v ≫ f' ≅ f ≫ F.map V}
    {w : r ⟶ r'} {W : R ⟶ R'} {nw : w ≫ g' ≅ g ≫ F.map W} (hY : Bicategory.IsEquivalence Y')
    {n : u ≫ x' ≅ x ≫ v} {N : U ≫ X' ≅ X ≫ V} {m : v ≫ y' ≅ y ≫ w} {m' : V ≫ Y' ≅ Y ≫ W}
    (h' : F.OverCell (F.compOver nv ny') (F.compOver ny nw) m.hom m'.hom)
    (h : F.OverCell (F.compOver nu (F.compOver nx' ny')) (F.compOver (F.compOver nx ny) nw)
      (pasteNat n m).hom (pasteNat N m').hom) :
    F.OverCell (F.compOver nu nx') (F.compOver nx nv) n.hom N.hom := by
  exact Pseudofunctor.OverCell.of_whiskerRight (nx' := ny') hY (LegsComm.of_eq
    ((Pseudofunctor.OverCell.associator_hom nu nx' ny').comp <| h.comp <|
      (Pseudofunctor.OverCell.associator_hom nx ny nw).comp <| (h'.inv.whiskerLeft nx).comp
        (Pseudofunctor.OverCell.associator_inv nx nv ny')) (pasteNat_hom_eq n m)
      (congrArg F.map₂ (pasteNat_hom_eq N m')))

section Conj

variable {a₀ a₁ c₀ c₁ d₀ d₁ : D} {m : a₀ ⟶ c₀} {m₁ : a₁ ⟶ c₁} {a : a₀ ⟶ a₁} {a' : c₀ ⟶ c₁}
  {l : c₀ ⟶ d₀} {r : c₁ ⟶ d₁} {n : d₀ ⟶ d₁} {L : a₀ ⟶ d₀} {R : a₁ ⟶ d₁}

/-- Every square is a conjugate of a square pasted after a given one that starts with an
equivalence. -/
theorem exists_conjSquare_pasteNat (hm : Bicategory.IsEquivalence m) (A : m ≫ a' ≅ a ≫ m₁)
    (sL : m ≫ l ≅ L) (sR : m₁ ≫ r ≅ R) (σ : a ≫ R ≅ L ≫ n) :
    ∃ w : a' ≫ r ≅ l ≫ n, conjSquare (pasteNat A.symm w) sL sR = σ := by
  let i : m ≫ a' ≫ r ≅ m ≫ l ≫ n := (α_ _ _ _).symm ≪≫ whiskerRightIso A r ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso a sR ≪≫ σ ≪≫ whiskerRightIso sL.symm n ≪≫ α_ _ _ _
  obtain ⟨w, hw⟩ := SymBicatGeneral.exists_whiskerLeftIso_eq hm i
  refine ⟨w, Iso.ext ?_⟩
  simp [conjSquare, pasteNat, hw, i]

variable {b₀ b₁ e₀ e₁ f₀ f₁ : D} {m' : b₀ ⟶ e₀} {m₁' : b₁ ⟶ e₁} {z : b₀ ⟶ b₁} {z' : e₀ ⟶ e₁}
  {l' : e₀ ⟶ f₀} {r' : e₁ ⟶ f₁} {n' : f₀ ⟶ f₁} {L' : b₀ ⟶ f₀} {R' : b₁ ⟶ f₁}
  {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁} {v₀ : c₀ ⟶ e₀} {v₁ : c₁ ⟶ e₁} {w₀ : d₀ ⟶ f₀} {w₁ : d₁ ⟶ f₁}

/-- The second factor of a conjugate of pasted squares is natural if the conjugate and the other
cells are. -/
theorem squareComm_of_conjSquare (hm : Bicategory.IsEquivalence m) {A : m ≫ a' ≅ a ≫ m₁}
    {A' : m' ≫ z' ≅ z ≫ m₁'} {sL : m ≫ l ≅ L} {sL' : m' ≫ l' ≅ L'} {sR : m₁ ≫ r ≅ R}
    {sR' : m₁' ≫ r' ≅ R'} {w : a' ≫ r ≅ l ≫ n} {w' : z' ≫ r' ≅ l' ≫ n'}
    {fm : u₀ ≫ m' ≅ m ≫ v₀} {fa' : v₀ ≫ z' ≅ a' ≫ v₁} {fa : u₀ ≫ z ≅ a ≫ u₁}
    {fm₁ : u₁ ≫ m₁' ≅ m₁ ≫ v₁} {fl : v₀ ≫ l' ≅ l ≫ w₀} {fr : v₁ ≫ r' ≅ r ≫ w₁}
    {fn : w₀ ≫ n' ≅ n ≫ w₁} {fL : u₀ ≫ L' ≅ L ≫ w₀} {fR : u₁ ≫ R' ≅ R ≫ w₁}
    {σ : a ≫ R ≅ L ≫ n} {σ' : z ≫ R' ≅ L' ≫ n'} (e : conjSquare (pasteNat A.symm w) sL sR = σ)
    (e' : conjSquare (pasteNat A'.symm w') sL' sR' = σ')
    (hA : SquareComm (pasteNat fm fa') (pasteNat fa fm₁) A.hom A'.hom)
    (hL : SquareComm (pasteNat fm fl) fL sL.hom sL'.hom)
    (hR : SquareComm (pasteNat fm₁ fr) fR sR.hom sR'.hom)
    (hσ : SquareComm (pasteNat fa fR) (pasteNat fL fn) σ.hom σ'.hom) :
    SquareComm (pasteNat fa' fr) (pasteNat fl fn) w.hom w'.hom := by
  subst e e'
  obtain ⟨c, -, ⟨ε⟩⟩ := hm
  refine SquareComm.of_whiskerLeft fm ε ?_
  have h := (SquareComm.associator_inv fm fa' fr).comp <| (hA.whiskerRight fr).comp <|
    (SquareComm.associator_hom fa fm₁ fr).comp <| (hR.whiskerLeft fa).comp <| hσ.comp <|
      ((hL.inv _ _).whiskerRight fn).comp (SquareComm.associator_hom fm fl fn)
  have e {a₀ a₁ c₀ c₁ d₀ d₁ : D} {m : a₀ ⟶ c₀} {m₁ : a₁ ⟶ c₁} {a : a₀ ⟶ a₁} {a' : c₀ ⟶ c₁}
      {l : c₀ ⟶ d₀} {r : c₁ ⟶ d₁} {n : d₀ ⟶ d₁} {L : a₀ ⟶ d₀} {R : a₁ ⟶ d₁} (A : m ≫ a' ≅ a ≫ m₁)
      (sL : m ≫ l ≅ L) (sR : m₁ ≫ r ≅ R) (w : a' ≫ r ≅ l ≫ n) : m ◁ w.hom =
        (α_ _ _ _).inv ≫ A.hom ▷ r ≫ (α_ _ _ _).hom ≫ a ◁ sR.hom ≫
          (conjSquare (pasteNat A.symm w) sL sR).hom ≫ sL.inv ▷ n ≫ (α_ _ _ _).hom := by
    simp [conjSquare, pasteNat]
  rw [e A sL sR w, e A' sL' sR' w']
  exact h

end Conj

end Divide

section Cells

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {SA : TensorAssociator A} {SM : TensorAssociator M}
  {SD : TensorAssociator D} {UA : TensorUnit SA} {UM : TensorUnit SM} {UD : TensorUnit SD}
  {H : MonoidalHomomorphismData UA UM} {K : MonoidalHomomorphismData UA UD} {G : M ⥤ᵖ D}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G}
  (χ : (G.prod G).comp SD.tensor ⟶ SM.tensor.comp G)
  (square : ∀ a b : A, K.χApp a b ≫ τ.app (SA.tensorObj a b) ≅
    (SD.tensorHom (τ.app a) (τ.app b) ≫ χApp χ (H.obj a) (H.obj b)) ≫ G.map (H.χApp a b))

/-- The square over the source of an associativity cell. -/
abbrev assocSourceAlong (a b c : A) :=
  G.compOver (tensorAlong χ (square a b) (G.idOver (τ.app c)))
    (G.compOver (square (SA.tensorObj a b) c) (τ.naturality (SA.assocApp a b c)))

/-- The square over the second factor of the target of an associativity cell. -/
abbrev assocTargetAlong (a b c : A) :=
  G.compOver (tensorAlong χ (G.idOver (τ.app a)) (square b c)) (square a (SA.tensorObj b c))

/-- There is a square at the associators for which the associativity cells lie over one another. -/
theorem exists_assocSquare (a b c : A) :
    ∃ σ : SD.assocApp (K.obj a) (K.obj b) (K.obj c) ≫ SD.tensorHom (τ.app a)
          (SD.tensorHom (τ.app b) (τ.app c) ≫ χApp χ (H.obj b) (H.obj c)) ≫
            χApp χ (H.obj a) (SM.tensorObj (H.obj b) (H.obj c)) ≅
        (SD.tensorHom (SD.tensorHom (τ.app a) (τ.app b) ≫ χApp χ (H.obj a) (H.obj b)) (τ.app c) ≫
            χApp χ (SM.tensorObj (H.obj a) (H.obj b)) (H.obj c)) ≫
          G.map (SM.assocApp (H.obj a) (H.obj b) (H.obj c)),
      G.OverCell (assocSourceAlong χ square a b c) (G.compOver σ (assocTargetAlong χ square a b c))
        (K.ω a b c).hom (H.ω a b c).hom := by
  obtain ⟨σ, hσ⟩ := exists_overCell_compOver_first
    (isEquivalence_tensorEnd (H := H) (IsEquivalence.id _) (isEquivalence_χApp b c))
    (assocTargetAlong χ square a b c) (assocSourceAlong χ square a b c) (K.ω a b c).symm
    (H.ω a b c).symm
  exact ⟨σ, Pseudofunctor.OverCell.inv (t := (K.ω a b c).symm) (s := (H.ω a b c).symm) hσ⟩

variable {χ square}
  (hs : ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'),
    G.OverCell (G.compOver (tensorAlong χ (τ.naturality f) (τ.naturality g)) (square a' b'))
      (G.compOver (square a b) (τ.naturality (SA.tensorHom f g)))
      (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat H.χ.hom f g).hom)

include hs in
/-- The squares at the associators are natural. -/
theorem overCell_assocSquare {a b c a' b' c' : A} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    {σ : SD.assocApp (K.obj a) (K.obj b) (K.obj c) ≫ SD.tensorHom (τ.app a)
          (SD.tensorHom (τ.app b) (τ.app c) ≫ χApp χ (H.obj b) (H.obj c)) ≫
            χApp χ (H.obj a) (SM.tensorObj (H.obj b) (H.obj c)) ≅
        (SD.tensorHom (SD.tensorHom (τ.app a) (τ.app b) ≫ χApp χ (H.obj a) (H.obj b)) (τ.app c) ≫
            χApp χ (SM.tensorObj (H.obj a) (H.obj b)) (H.obj c)) ≫
          G.map (SM.assocApp (H.obj a) (H.obj b) (H.obj c))}
    {σ' : SD.assocApp (K.obj a') (K.obj b') (K.obj c') ≫ SD.tensorHom (τ.app a')
          (SD.tensorHom (τ.app b') (τ.app c') ≫ χApp χ (H.obj b') (H.obj c')) ≫
            χApp χ (H.obj a') (SM.tensorObj (H.obj b') (H.obj c')) ≅
        (SD.tensorHom (SD.tensorHom (τ.app a') (τ.app b') ≫ χApp χ (H.obj a') (H.obj b'))
            (τ.app c') ≫ χApp χ (SM.tensorObj (H.obj a') (H.obj b')) (H.obj c')) ≫
          G.map (SM.assocApp (H.obj a') (H.obj b') (H.obj c'))}
    (hσ : G.OverCell (assocSourceAlong χ square a b c)
      (G.compOver σ (assocTargetAlong χ square a b c)) (K.ω a b c).hom (H.ω a b c).hom)
    (hσ' : G.OverCell (assocSourceAlong χ square a' b' c')
      (G.compOver σ' (assocTargetAlong χ square a' b' c')) (K.ω a' b' c').hom (H.ω a' b' c').hom) :
    G.OverCell
      (G.compOver (tensorAlong χ (tensorAlong χ (τ.naturality f) (τ.naturality g))
        (τ.naturality h)) σ')
      (G.compOver σ (tensorAlong χ (τ.naturality f)
        (tensorAlong χ (τ.naturality g) (τ.naturality h))))
      (SD.assocNat (K.map f) (K.map g) (K.map h)).hom
      (SM.assocNat (H.map f) (H.map g) (H.map h)).hom := by
  have e₁ := Pseudofunctor.OverCell.idNat (F := G) (U := H.map f) (τ.naturality f)
  have e₂ := Pseudofunctor.OverCell.idNat (F := G) (U := H.map h) (τ.naturality h)
  have h₁ := (overCell_tensorAlong χ e₁ (hs g h)).pasteNat (hs f (SA.tensorHom g h))
  have h₂ := (overCell_tensorAlong χ (hs f g) e₂).pasteNat ((hs (SA.tensorHom f g) h).pasteNat
    (Pseudofunctor.overCell_naturality_mapSquare τ (SA.assocNat f g h)))
  have h₃ := (hσ'.inv.whiskerLeft (tensorAlong χ (tensorAlong χ (τ.naturality f) (τ.naturality g))
    (τ.naturality h))).comp (h₂.comp (hσ.whiskerRight
      (τ.naturality (SA.tensorHom f (SA.tensorHom g h)))))
  refine overCell_fst_of_pasteNat (isEquivalence_tensorEnd (H := H) (IsEquivalence.id _)
    (isEquivalence_χApp b' c')) h₁ (LegsComm.of_eq h₃ ?_ (congrArg G.map₂ ?_))
  · exact (Iso.inv_comp_eq (whiskerLeftIso _ (K.ω a' b' c'))).2 (K.ω_naturality f g h).symm
  · exact (Iso.inv_comp_eq (whiskerLeftIso _ (H.ω a' b' c'))).2 (H.ω_naturality f g h).symm

end Cells

section Images

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {SA : TensorAssociator A} {SM : TensorAssociator M}
  {SD : TensorAssociator D} {UA : TensorUnit SA} {UM : TensorUnit SM} {UD : TensorUnit SD}
  {H : MonoidalHomomorphismData UA UM} {K : MonoidalHomomorphismData UA UD} {G : M ⥤ᵖ D}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G}
  {χ : (G.prod G).comp SD.tensor ⟶ SM.tensor.comp G}
  {square : ∀ a b : A, K.χApp a b ≫ τ.app (SA.tensorObj a b) ≅
    (SD.tensorHom (τ.app a) (τ.app b) ≫ χApp χ (H.obj a) (H.obj b)) ≫ G.map (H.χApp a b)}

/-- There are natural associativity cells at images for which those of `K` lie over those of
`H`. -/
theorem exists_assocCell_images (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a))
    (hs : ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'),
      G.OverCell (G.compOver (tensorAlong χ (τ.naturality f) (τ.naturality g)) (square a' b'))
        (G.compOver (square a b) (τ.naturality (SA.tensorHom f g)))
        (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat H.χ.hom f g).hom) :
    ∃ ω : ∀ a b c : A, AssocCell χ (H.obj a) (H.obj b) (H.obj c),
      (∀ a b c, G.OverCell (assocSourceAlong χ square a b c)
        (G.compOver (assocSquareAlong χ (τ.app a) (τ.app b) (τ.app c) (ω a b c))
          (assocTargetAlong χ square a b c)) (K.ω a b c).hom (H.ω a b c).hom) ∧
      ∀ {a b c a' b' c' : A} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
        SquareComm ((assocSideLeft χ).naturality ((H.map f ×ₘ H.map g) ×ₘ H.map h))
          ((assocSideRight χ).naturality ((H.map f ×ₘ H.map g) ×ₘ H.map h)) (ω a b c).hom
          (ω a' b' c').hom := by
  choose σ hσ using exists_assocSquare (K := K) χ square
  have hm (a b c : A) : Bicategory.IsEquivalence
      (SD.tensorHom (SD.tensorHom (τ.app a) (τ.app b)) (τ.app c)) :=
    SymBicatGeneral.isEquivalence_tensorHom _
      (SymBicatGeneral.isEquivalence_tensorHom _ (hτ a) (hτ b)) (hτ c)
  choose w hw using fun a b c => exists_conjSquare_pasteNat
    (a' := SD.assocApp (G.obj (H.obj a)) (G.obj (H.obj b)) (G.obj (H.obj c))) (hm a b c)
    (SD.assocNat (τ.app a) (τ.app b) (τ.app c)) (splitLeftAlong χ (τ.app a) (τ.app b) (τ.app c))
    (splitRightAlong χ (τ.app a) (τ.app b) (τ.app c)) (σ a b c)
  refine ⟨fun a b c => (w a b c ≪≫ α_ _ _ _).symm, fun a b c => ?_,
    fun {a b c a' b' c'} f g h => ?_⟩
  · have e : (w a b c ≪≫ α_ _ _ _).symm.symm ≪≫ (α_ _ _ _).symm = w a b c := by
      ext
      simp
    have e' : assocSquareAlong χ (τ.app a) (τ.app b) (τ.app c) (w a b c ≪≫ α_ _ _ _).symm =
        σ a b c :=
      (congrArg (fun w => conjSquare (pasteNat _ w) _ _) e).trans (hw a b c)
    rw [e']
    exact hσ a b c
  · have h₁ := squareComm_of_conjSquare (hm a b c) (hw a b c) (hw a' b' c')
      (SD.assocNat_squareComm (τ.naturality f) (τ.naturality g) (τ.naturality h))
      (splitLeftAlong_squareComm χ (τ.naturality f) (τ.naturality g) (τ.naturality h))
      (splitRightAlong_squareComm χ (τ.naturality f) (τ.naturality g) (τ.naturality h))
      (squareComm_of_overCell (overCell_assocSquare hs f g h (hσ a b c) (hσ a' b' c')))
    exact (SquareComm.associator_inv _ _ _).comp (h₁.inv _ _)

end Images

end FurtherProofs.EmergentFermions

end
