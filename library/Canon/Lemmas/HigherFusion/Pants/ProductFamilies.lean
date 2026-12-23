/-
Families of products over a category of labels.
-/
import Canon.Lemmas.HigherFusion.Pants.MatchedProducts

/-!
# Families of products

Products `m W : a W ⊗ b W ≅ t W` in a monoidal category may be natural in labels `W`. If every pair
of morphisms comes from labels, two such families over the same labels match for exactly one
isomorphism `H a ⊗ H b ≅ H (a ⊗ b)`.

* `HigherFusion.Pants.exists_matches`: families of products match.
-/

universe v w v' w' v₁ u₁

open CategoryTheory MonoidalCategory

noncomputable section

namespace HigherFusion.Pants

/-- Isomorphisms of functors descend along full functors that are essentially surjective. -/
theorem exists_natIso {L : Type u₁} [Category.{v₁} L] {C : Type w} [Category.{v} C] {D : Type w'}
    [Category.{v'} D] (F : L ⥤ C) [F.Full] [F.EssSurj] {G G' : C ⥤ D} (θ : F ⋙ G ≅ F ⋙ G') :
    ∃ δ : G ≅ G', ∀ W, δ.hom.app (F.obj W) = θ.hom.app W := by
  have hθ {W W' : L} (u : F.obj W ⟶ F.obj W') :
      G.map u ≫ θ.hom.app W' = θ.hom.app W ≫ G'.map u := by
    obtain ⟨g, rfl⟩ := F.map_surjective u
    exact θ.hom.naturality g
  refine ⟨NatIso.ofComponents (fun c => G.mapIso (F.objObjPreimageIso c).symm ≪≫ θ.app _ ≪≫
    G'.mapIso (F.objObjPreimageIso c)) fun {c c'} u => ?_, fun W => ?_⟩
  · have h := hθ ((F.objObjPreimageIso c).hom ≫ u ≫ (F.objObjPreimageIso c').inv)
    rw [G.map_comp, G.map_comp, G'.map_comp, G'.map_comp] at h
    rw [← cancel_epi (G.map (F.objObjPreimageIso c).hom),
      ← cancel_mono (G'.map (F.objObjPreimageIso c').inv)]
    simpa [← Functor.map_comp_assoc, ← Functor.map_comp] using h
  · have h := hθ (F.objObjPreimageIso (F.obj W)).inv
    simp [reassoc_of% h, ← Functor.map_comp]

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] {H : B ⥤ B'}
  {L : Type u₁} [Category.{v₁} L] {a b t : L ⥤ B} {a' b' t' : L ⥤ B'}
  (i : a ⋙ H ≅ a') (j : b ⋙ H ≅ b') (k : t ⋙ H ≅ t')
  (m : a.prod' b ⋙ tensor B ≅ t) (m' : a'.prod' b' ⋙ tensor B' ≅ t')

/-- The products of the images of the factors. -/
def imageProductIso : a.prod' b ⋙ H.prod H ⋙ tensor B' ≅ t' :=
  NatIso.ofComponents (fun W => (i.app W ⊗ᵢ j.app W) ≪≫ m'.app W) fun {W W'} f => by
    have hi : H.map (a.map f) ≫ i.hom.app W' = i.hom.app W ≫ a'.map f := i.hom.naturality f
    have hj : H.map (b.map f) ≫ j.hom.app W' = j.hom.app W ≫ b'.map f := j.hom.naturality f
    have hm : (a'.map f ⊗ₘ b'.map f) ≫ m'.hom.app W' = m'.hom.app W ≫ t'.map f :=
      m'.hom.naturality f
    change (H.map (a.map f) ⊗ₘ H.map (b.map f)) ≫ (i.hom.app W' ⊗ₘ j.hom.app W') ≫ m'.hom.app W' =
      ((i.hom.app W ⊗ₘ j.hom.app W) ≫ m'.hom.app W) ≫ t'.map f
    rw [tensorHom_comp_tensorHom_assoc, hi, hj, Category.assoc, ← hm,
      tensorHom_comp_tensorHom_assoc]

/-- **Families of products match**, for some isomorphism between the products. -/
theorem exists_matches [(a.prod' b).Full] [(a.prod' b).EssSurj] :
    ∃ δ : H.prod H ⋙ tensor B' ≅ tensor B ⋙ H, ∀ W,
      Matches δ (i.app W) (j.app W) (k.app W) (m.app W) (m'.app W) := by
  obtain ⟨δ, hδ⟩ := exists_natIso (a.prod' b) (G := H.prod H ⋙ tensor B') (G' := tensor B ⋙ H)
    (imageProductIso i j m' ≪≫ k.symm ≪≫ (Functor.isoWhiskerRight m H).symm)
  refine ⟨δ, fun W => ?_⟩
  have h : (muIso δ (a.obj W) (b.obj W)).hom = ((i.hom.app W ⊗ₘ j.hom.app W) ≫ m'.hom.app W) ≫
      k.inv.app W ≫ H.map (m.inv.app W) := hδ W
  simp [Matches, h, ← Functor.map_comp_assoc]

variable {i j k m m'} in
/-- Matching products remain so along isomorphisms of their factors. -/
theorem Matches.of_map {δ : H.prod H ⋙ tensor B' ≅ tensor B ⋙ H} {W W' : L} (g : W ⟶ W')
    [IsIso ((a.prod' b).map g)] (h : Matches δ (i.app W) (j.app W) (k.app W) (m.app W) (m'.app W)) :
    Matches δ (i.app W') (j.app W') (k.app W') (m.app W') (m'.app W') := by
  let φ := Functor.isoWhiskerLeft (a.prod' b) δ ≪≫ Functor.isoWhiskerRight m H ≪≫ k
  have h₁ := φ.hom.naturality g
  rw [show φ.hom.app W = (imageProductIso i j m').hom.app W from h] at h₁
  exact (cancel_epi ((H.prod H ⋙ tensor B').map ((a.prod' b).map g))).1
    (h₁.trans ((imageProductIso i j m').hom.naturality g).symm)

end HigherFusion.Pants
