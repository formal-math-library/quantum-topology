/-
Cubes of squares over a pseudofunctor.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ReadsOverComposite

/-!
# Cubes of squares over a pseudofunctor

Let `T` be a pseudofunctor. Four squares over `T` whose two composites lie over one another are four
faces of a cube. The same holds for the squares that are read from them along isomorphisms of their
edges.

* `FurtherProofs.EmergentFermions.squareComm_of_overCube`: the cube.
* `FurtherProofs.EmergentFermions.squareComm_of_readsOver`: the cube for the squares that they
  are read as.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

/-- Two pairs of squares pasted along ends whose legs commute form a cube. -/
theorem core_cubeOfLegs {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c d a' b' c' d' : B}
    {m : a ⟶ a'} {u : c ⟶ c'} {v : b ⟶ b'} {k : d ⟶ d'} {P : c ⟶ a} {P' : c' ⟶ a'} {Q : a ⟶ b}
    {Q' : a' ⟶ b'} {R : c ⟶ d} {R' : c' ⟶ d'} {S : d ⟶ b} {S' : d' ⟶ b'} {L₁ : u ≫ P' ≅ P ≫ m}
    {L₂ : m ≫ Q' ≅ Q ≫ v} {R₁ : u ≫ R' ≅ R ≫ k} {R₂ : k ≫ S' ≅ S ≫ v} {w : P ≫ Q ≅ R ≫ S}
    {w' : P' ≫ Q' ≅ R' ≫ S'}
    (h : LegsComm (sqVPaste L₁ w'.symm) (sqVPaste w.symm R₂) R₁.hom L₂.hom) :
    SquareComm (pasteNat L₁ L₂) (pasteNat R₁ R₂) w.hom w'.hom := by
  unfold LegsComm at h
  unfold SquareComm
  rw [← cancel_epi ((α_ u R' S').inv), ← cancel_epi (u ◁ w'.hom), ← cancel_mono (α_ P Q v).inv,
    ← cancel_mono (w.hom ▷ v)] at h
  simpa [pasteNat, sqVPaste] using h

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {T : D ⥤ᵖ E}
  {z y z' y' : E} {a b a' b' : D} {fa : z ⟶ z'} {fb fb₀ : y ⟶ y'} {fp : a ⟶ a'} {fq fq₀ : b ⟶ b'}
  {X X₀ : z ⟶ y} {X₁ X₁₀ : z' ⟶ y'} {W W₀ : a ⟶ b} {W₁ W₁₀ : a' ⟶ b'} {u : z ⟶ T.obj a}
  {u₁ : z' ⟶ T.obj a'} {w v : y ⟶ T.obj b} {w₁ v₁ : y' ⟶ T.obj b'}

/-- Four squares over a pseudofunctor whose composites lie over one another form a cube. -/
theorem squareComm_of_overCube {E₁ : fa ≫ u₁ ≅ u ≫ T.map fp} {E₂ : X ≫ w ≅ u ≫ T.map W}
    {E₂' : X₁ ≫ w₁ ≅ u₁ ≫ T.map W₁} {E₃ : fb ≫ w₁ ≅ w ≫ T.map fq} {σ : fa ≫ X₁ ≅ X ≫ fb}
    {τ : fp ≫ W₁ ≅ W ≫ fq}
    (h : T.OverCell (T.compOver E₁ E₂') (T.compOver E₂ E₃) σ.hom τ.hom) :
    SquareComm (pasteNat E₁ (T.mapSquare τ)) (pasteNat σ E₃) E₂.inv E₂'.inv := by
  have h₁ := ((OverCell.compOver_legsComm E₁ E₂').comp h).comp
    (LegsComm.inv (Iso.refl _) (T.mapComp W fq).symm (OverCell.compOver_legsComm E₂ E₃))
  exact core_cubeOfLegs (w := E₂.symm) (w' := E₂'.symm) (h₁.of_eq (by simp)
    (by simp [Pseudofunctor.mapSquare]))

/-- The inverse of a square over a pseudofunctor, read along an isomorphism below. -/
theorem reads_inverseOver (E₂ : X ≫ w ≅ u ≫ T.map W) (eW : W ≅ W₀) {f : z ⟶ T.obj b}
    (e : X ≫ w ≅ f) : Reads E₂.inv (readComp (Iso.refl u) (T.map₂Iso eW)) e
      (whiskerLeftIso u (T.map₂Iso eW.symm) ≪≫ E₂.symm ≪≫ e).hom := by
  have h : u ◁ T.map₂ eW.hom ≫ u ◁ T.map₂ eW.inv = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, ← T.map₂_comp, Iso.hom_inv_id, T.map₂_id,
      Bicategory.whiskerLeft_id]
  simp only [Reads, readComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom]
  rw [reassoc_of% h]

/-- The cube for the squares that are read from the given ones. -/
theorem squareComm_of_readsOver {E₁ : fa ≫ u₁ ≅ u ≫ T.map fp} {E₂ : X ≫ w ≅ u ≫ T.map W}
    {E₂' : X₁ ≫ w₁ ≅ u₁ ≫ T.map W₁} {E₃ : fb ≫ w₁ ≅ w ≫ T.map fq} {σ : fa ≫ X₁ ≅ X ≫ fb}
    {τ : fp ≫ W₁ ≅ W ≫ fq}
    (h : T.OverCell (T.compOver E₁ E₂') (T.compOver E₂ E₃) σ.hom τ.hom)
    {eX : X ≅ X₀} {eX₁ : X₁ ≅ X₁₀} {eW : W ≅ W₀} {eW₁ : W₁ ≅ W₁₀} {eb : fb ≅ fb₀} {eq : fq ≅ fq₀}
    {L : w ≅ v} {L₁ : w₁ ≅ v₁} {N : fb₀ ≫ v₁ ≅ v ≫ T.map fq₀} (hN : ReadsOver T E₃ eb eq L L₁ N)
    {σ₀ : fa ≫ X₁₀ ≅ X₀ ≫ fb₀}
    (hσ : Reads σ.hom (readComp (Iso.refl fa) eX₁) (readComp eX eb) σ₀.hom)
    {τ₀ : fp ≫ W₁₀ ≅ W₀ ≫ fq₀}
    (hτ : Reads τ.hom (readComp (Iso.refl fp) eW₁) (readComp eW eq) τ₀.hom) :
    SquareComm (pasteNat E₁ (T.mapSquare τ₀)) (pasteNat σ₀ N)
      (whiskerLeftIso u (T.map₂Iso eW.symm) ≪≫ E₂.symm ≪≫ readComp eX L).hom
      (whiskerLeftIso u₁ (T.map₂Iso eW₁.symm) ≪≫ E₂'.symm ≪≫ readComp eX₁ L₁).hom := by
  have h₁ := squareComm_of_overCube h
  have hn := reads_inverseOver E₂ eW (readComp eX L)
  have hn₁ := reads_inverseOver E₂' eW₁ (readComp eX₁ L₁)
  have hE : Reads E₁.hom (readComp (Iso.refl fa) (Iso.refl u₁))
      (readComp (Iso.refl u) (T.map₂Iso (Iso.refl fp))) E₁.hom := by
    simp only [Reads, readComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, T.map₂_id, Bicategory.whiskerLeft_id,
      id_whiskerRight, Category.comp_id, Category.id_comp]
  exact (reads_eq_iff ((hn₁.whiskerLeft (ep := Iso.refl fa)).comp (hσ.pasteNat hN))
    ((hE.pasteNat (hτ.mapSquare T)).comp (hn.whiskerRight (ep := T.map₂Iso eq)))).1 h₁

end FurtherProofs.EmergentFermions
