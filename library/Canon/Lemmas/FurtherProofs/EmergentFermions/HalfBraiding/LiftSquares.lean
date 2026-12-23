/-
Squares that lift others along a pairing.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence

/-!
# Squares lifted along a pairing

Let `G` be a pseudofunctor and let `f ↦ s ≫ G f ≫ z` be fully faithful on the 1-morphisms from `x`
to `x'`. A square on `s ≫ G T ≫ z` whose outer parts are given squares on `s` and on `z` has one
middle part, the image of a square on `T`. Such squares respect the 2-morphisms of legs and the
composites which the given ones respect.

* `FurtherProofs.EmergentFermions.full_and_faithful_of_iso`: such functors `f ↦ s ≫ G f ≫ z`.
* `FurtherProofs.EmergentFermions.exists_lift_square`: the square on `T`.
* `FurtherProofs.EmergentFermions.legsComm_of_lift`: 2-morphisms of legs.
* `FurtherProofs.EmergentFermions.legsComm_sqVPaste_of_lift`: composites.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

/-- A 2-morphism under a 1-morphism is replaced in a composite. -/
private theorem whiskerLeft_comp_congr {B : Type u} [Bicategory.{w, v} B] {a b c : B} {s : a ⟶ b}
    {f g h i : b ⟶ c} {X Y : g ⟶ h} (hXY : s ◁ X = s ◁ Y) (A : f ⟶ g) (C : h ⟶ i) :
    s ◁ (A ≫ X ≫ C) = s ◁ (A ≫ Y ≫ C) := by
  simp [hXY]

variable {D : Type u} [Bicategory.{w, v} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {G : D ⥤ᵖ E}
  {x x' : D} {T : x ⟶ x'} {d e : E} {s : d ⟶ G.obj x} {z : G.obj x' ⟶ e} {y : d ⟶ e}

/-- The functor `f ↦ s ≫ G f ≫ z` is fully faithful when `f ↦ G f ≫ r` is, for equivalences `s`,
`k` and `w` with `z ≫ w ≅ G k ≫ r`. -/
theorem full_and_faithful_of_iso {x₁ : D} {e₁ : E} {k : x' ⟶ x₁} {w : e ⟶ e₁}
    {r : G.obj x₁ ⟶ e₁} (hs : IsEquivalence s) (hk : IsEquivalence k) (hw : IsEquivalence w)
    (i : z ≫ w ≅ G.map k ≫ r)
    [(G.mapFunctor x x₁ ⋙ postcomp _ r).Full] [(G.mapFunctor x x₁ ⋙ postcomp _ r).Faithful] :
    (G.mapFunctor x x' ⋙ postcomp (G.obj x) z ⋙ precomp e s).Full ∧
      (G.mapFunctor x x' ⋙ postcomp (G.obj x) z ⋙ precomp e s).Faithful := by
  obtain ⟨s', ⟨η⟩, ⟨ε⟩⟩ := hs
  obtain ⟨k', ⟨η₁⟩, ⟨ε₁⟩⟩ := hk
  obtain ⟨w', ⟨η₂⟩, ⟨ε₂⟩⟩ := hw
  have : (precomp e s).IsEquivalence := (precompEquivalenceOfIso η ε e).isEquivalence_functor
  have : (postcomp x k).IsEquivalence := (postcompEquivalenceOfIso η₁ ε₁ x).isEquivalence_functor
  have : (postcomp (G.obj x) w).IsEquivalence :=
    (postcompEquivalenceOfIso η₂ ε₂ (G.obj x)).isEquivalence_functor
  let j : postcomp x k ⋙ G.mapFunctor x x₁ ⋙ postcomp (G.obj x) r ≅
      (G.mapFunctor x x' ⋙ postcomp (G.obj x) z) ⋙ postcomp (G.obj x) w :=
    NatIso.ofComponents (fun g => whiskerRightIso (G.mapComp g k) r ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (G.map g) i.symm ≪≫ (α_ _ _ _).symm) (fun {f g} η => by
        change G.map₂ (η ▷ k) ▷ r ≫ (G.mapComp g k).hom ▷ r ≫ (α_ _ _ _).hom ≫
          G.map g ◁ i.inv ≫ (α_ _ _ _).inv = ((G.mapComp f k).hom ▷ r ≫ (α_ _ _ _).hom ≫
            G.map f ◁ i.inv ≫ (α_ _ _ _).inv) ≫ G.map₂ η ▷ z ▷ w
        rw [Pseudofunctor.map₂_whisker_right, comp_whiskerRight, comp_whiskerRight, Category.assoc,
          Category.assoc, Category.assoc, inv_hom_whiskerRight_assoc,
          associator_naturality_left_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left]
        simp only [Category.assoc])
  have := Functor.Full.of_iso j
  have := Functor.Faithful.of_iso j
  have := Functor.Full.of_comp_faithful (G.mapFunctor x x' ⋙ postcomp (G.obj x) z)
    (postcomp (G.obj x) w)
  have := Functor.Faithful.of_comp (G.mapFunctor x x' ⋙ postcomp (G.obj x) z)
    (postcomp (G.obj x) w)
  exact ⟨inferInstanceAs ((G.mapFunctor x x' ⋙ postcomp (G.obj x) z) ⋙ precomp e s).Full,
    inferInstanceAs ((G.mapFunctor x x' ⋙ postcomp (G.obj x) z) ⋙ precomp e s).Faithful⟩

/-- **A square lifted along a pairing.** -/
theorem exists_lift_square [(G.mapFunctor x x' ⋙ postcomp (G.obj x) z ⋙ precomp e s).Full]
    [(G.mapFunctor x x' ⋙ postcomp (G.obj x) z ⋙ precomp e s).Faithful] (δ : y ≅ s ≫ G.map T ≫ z)
    {u : x ⟶ x} {v : x' ⟶ x'} {p : d ⟶ d} {q : e ⟶ e} (m : p ≫ y ≅ y ≫ q) (k : p ≫ s ≅ s ≫ G.map u)
    (n : G.map v ≫ z ≅ z ≫ q) :
    ∃ σ : u ≫ T ≅ T ≫ v, SquareComm m (pasteNat k (pasteNat (G.mapSquare σ) n)) δ.hom δ.hom := by
  let Φ := G.mapFunctor x x' ⋙ postcomp (G.obj x) z ⋙ precomp e s
  let Z : s ≫ G.map (u ≫ T) ≫ z ≅ s ≫ G.map (T ≫ v) ≫ z :=
    whiskerLeftIso s (whiskerRightIso (G.mapComp u T) z ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso k.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso p δ.symm ≪≫ m ≪≫
        whiskerRightIso δ q ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso s (α_ _ _ _ ≪≫
          whiskerLeftIso (G.map T) n.symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (G.mapComp T v).symm z)
  have h : s ◁ G.map₂ (Φ.preimageIso Z).hom ▷ z = Z.hom := Φ.map_preimage Z.hom
  refine ⟨Φ.preimageIso Z, ?_⟩
  simp [SquareComm, pasteNat, Pseudofunctor.mapSquare, h, Z]

variable [(G.mapFunctor x x' ⋙ postcomp (G.obj x) z ⋙ precomp e s).Faithful]
  (δ : y ≅ s ≫ G.map T ≫ z)

/-- 2-morphisms of legs that commute with the given squares commute with the lifted ones. -/
theorem legsComm_of_lift {u u₁ : x ⟶ x} {v v₁ : x' ⟶ x'} {p p₁ : d ⟶ d} {q q₁ : e ⟶ e}
    {m : p ≫ y ≅ y ≫ q} {m₁ : p₁ ≫ y ≅ y ≫ q₁} {k : p ≫ s ≅ s ≫ G.map u}
    {k₁ : p₁ ≫ s ≅ s ≫ G.map u₁} {n : G.map v ≫ z ≅ z ≫ q} {n₁ : G.map v₁ ≫ z ≅ z ≫ q₁}
    {σ : u ≫ T ≅ T ≫ v} {σ₁ : u₁ ≫ T ≅ T ≫ v₁}
    (h : SquareComm m (pasteNat k (pasteNat (G.mapSquare σ) n)) δ.hom δ.hom)
    (h₁ : SquareComm m₁ (pasteNat k₁ (pasteNat (G.mapSquare σ₁) n₁)) δ.hom δ.hom)
    {a : p ⟶ p₁} {b : u ⟶ u₁} {c : v ⟶ v₁} {r : q ⟶ q₁} (hm : LegsComm m m₁ a r)
    (hk : LegsComm k k₁ a (G.map₂ b)) (hn : LegsComm n n₁ (G.map₂ c) r) : LegsComm σ σ₁ b c := by
  have h₂ := hk.whiskerLeft_of_pasteNat (LegsComm.congr_ends δ δ h h₁ hm)
  refine (G.mapFunctor x x' ⋙ postcomp (G.obj x) z ⋙ precomp e s).map_injective ?_
  change s ◁ G.map₂ (b ▷ T ≫ σ₁.hom) ▷ z = s ◁ G.map₂ (σ.hom ≫ T ◁ c) ▷ z
  unfold LegsComm at hn
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h₂
  have hn' : G.map₂ c ▷ z = n.hom ≫ z ◁ r ≫ n₁.inv := by
    rw [← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
  have hX : G.map₂ (b ▷ T ≫ σ₁.hom) ▷ z = ((G.mapComp u T).hom ▷ z ≫ (α_ _ _ _).hom) ≫
      (G.map₂ b ▷ (G.map T ≫ z) ≫ (α_ _ _ _).inv ≫ (G.mapSquare σ₁).hom ▷ z ≫ (α_ _ _ _).hom ≫
        G.map T ◁ n₁.hom ≫ (α_ _ _ _).inv) ≫
      (α_ _ _ _).hom ≫ G.map T ◁ n₁.inv ≫ (α_ _ _ _).inv ≫ (G.mapComp T v₁).inv ▷ z := by
    simp [Pseudofunctor.mapSquare]
  have hY : G.map₂ (σ.hom ≫ T ◁ c) ▷ z = ((G.mapComp u T).hom ▷ z ≫ (α_ _ _ _).hom) ≫
      (((α_ _ _ _).inv ≫ (G.mapSquare σ).hom ▷ z ≫ (α_ _ _ _).hom ≫ G.map T ◁ n.hom ≫
        (α_ _ _ _).inv) ≫ (G.map T ≫ z) ◁ r) ≫
      (α_ _ _ _).hom ≫ G.map T ◁ n₁.inv ≫ (α_ _ _ _).inv ≫ (G.mapComp T v₁).inv ▷ z := by
    simp [Pseudofunctor.mapSquare, hn']
  rw [hX, hY]
  exact whiskerLeft_comp_congr h₂ _ _

/-- Composites of the given squares give composites of the lifted ones. -/
theorem legsComm_sqVPaste_of_lift {u₁ u₂ u : x ⟶ x} {v₁ v₂ v : x' ⟶ x'} {p₁ p₂ p : d ⟶ d}
    {q₁ q₂ q : e ⟶ e} {m₁ : p₁ ≫ y ≅ y ≫ q₁} {m₂ : p₂ ≫ y ≅ y ≫ q₂} {m : p ≫ y ≅ y ≫ q}
    {k₁ : p₁ ≫ s ≅ s ≫ G.map u₁} {k₂ : p₂ ≫ s ≅ s ≫ G.map u₂} {k : p ≫ s ≅ s ≫ G.map u}
    {n₁ : G.map v₁ ≫ z ≅ z ≫ q₁} {n₂ : G.map v₂ ≫ z ≅ z ≫ q₂} {n : G.map v ≫ z ≅ z ≫ q}
    {σ₁ : u₁ ≫ T ≅ T ≫ v₁} {σ₂ : u₂ ≫ T ≅ T ≫ v₂} {σ : u ≫ T ≅ T ≫ v}
    (h₁ : SquareComm m₁ (pasteNat k₁ (pasteNat (G.mapSquare σ₁) n₁)) δ.hom δ.hom)
    (h₂ : SquareComm m₂ (pasteNat k₂ (pasteNat (G.mapSquare σ₂) n₂)) δ.hom δ.hom)
    (h : SquareComm m (pasteNat k (pasteNat (G.mapSquare σ) n)) δ.hom δ.hom)
    {a : p₁ ≫ p₂ ⟶ p} {b : u₁ ≫ u₂ ⟶ u} {c : v₁ ≫ v₂ ⟶ v} {r : q₁ ≫ q₂ ⟶ q}
    (hm : LegsComm (sqVPaste m₁ m₂) m a r)
    (hk : LegsComm (sqVPaste k₁ k₂) k a ((G.mapComp u₁ u₂).inv ≫ G.map₂ b))
    (hn : LegsComm (sqVPaste n₁ n₂) n ((G.mapComp v₁ v₂).inv ≫ G.map₂ c) r) :
    LegsComm (sqVPaste σ₁ σ₂) σ b c := by
  let k' := sqVPaste k₁ k₂ ≪≫ whiskerLeftIso s (G.mapComp u₁ u₂).symm
  let n' := whiskerRightIso (G.mapComp v₁ v₂) z ≪≫ sqVPaste n₁ n₂
  have hk' : LegsComm (sqVPaste k₁ k₂) k' (𝟙 _) (G.mapComp u₁ u₂).inv := by simp [LegsComm, k']
  have hn' : LegsComm (sqVPaste n₁ n₂) n' (G.mapComp v₁ v₂).inv (𝟙 _) := by simp [LegsComm, n']
  have h' := (h₁.sqVPaste h₂)
  rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste] at h'
  have e := hk'.pasteNat ((G.mapSquare_sqVPaste σ₁ σ₂).pasteNat hn')
  exact legsComm_of_lift δ (k := k') (n := n') ((congrArg (fun t => SquareComm _ t δ.hom δ.hom)
    (Iso.ext (by simpa [LegsComm] using e))).mpr h') h hm (by simpa [LegsComm, k'] using hk)
      (by simp [LegsComm, n', ← show _ = _ from hn])

end FurtherProofs.EmergentFermions
