import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Category
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# Constructible bundles with given unzips

Isomorphisms from the unzips of a constructible bundle to other families of manifolds with walls
carry the link maps over to these.  So the bundle is isomorphic to one with the given unzips.

## Main definitions

* `HigherFusion.ConstructibleBundle.transport`: the bundle with the given unzips.
* `HigherFusion.ConstructibleBundle.transportIso`: the isomorphism with it.
-/

open CategoryTheory Set

noncomputable section

namespace HigherFusion.ConstructibleBundle

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {n : ℕ} (X : ConstructibleBundle P n)
  {V : ∀ j : Fin (n + 1), FramedFamily (P.prod (cube j))}
  (Φ : ∀ j, (X.unzip j).Iso (V j) (overCube P j)) {i j : Fin (n + 1)}

/-- The link maps of the bundle with the given unzips. -/
def transportLink (i j : Fin (n + 1)) (h : i ≤ j) :
    (P.prod (cube j)).Points (V j).dim → Fin (V i).dim → ℝ :=
  {w ∈ (V j).space | w.2.2 ∈ face i j}.indicator fun w =>
    (Φ i).hom (X.link i j h ((Φ j).inv w, w.2), w.2.1, lower h w.2.2)

/-- Their homotopies of frames. -/
def transportFrame (i j : Fin (n + 1)) (h : i ≤ j) :
    (P.prod (cube j)).Points (V j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  {w ∈ (V j).space | w.2.2 ∈ face i j}.indicator fun w t =>
    (Φ i).homFrame (X.link i j h ((Φ j).inv w, w.2), w.2.1, lower h w.2.2) t *
      (X.frame i j h ((Φ j).inv w, w.2) t * (Φ j).invFrame w t)

/-- The values of the link maps and of their frames. -/
theorem transportLink_eq (h : i ≤ j) {w : (P.prod (cube j)).Points (V j).dim}
    (hw : w ∈ (V j).space) (hi : w.2.2 ∈ face i j) : X.transportLink Φ i j h w =
        (Φ i).hom (X.link i j h ((Φ j).inv w, w.2), w.2.1, lower h w.2.2) ∧
      ∀ t, X.transportFrame Φ i j h w t =
        (Φ i).homFrame (X.link i j h ((Φ j).inv w, w.2), w.2.1, lower h w.2.2) t *
          (X.frame i j h ((Φ j).inv w, w.2) t * (Φ j).invFrame w t) :=
  have hwi : w ∈ {w ∈ (V j).space | w.2.2 ∈ face i j} := ⟨hw, hi⟩
  ⟨indicator_of_mem hwi _, congrFun (indicator_of_mem hwi _)⟩

/-- The link maps are framed maps. -/
theorem isFramedMap_transportLink (hV : (V j).wall ⊆ (V j).space) (h : i ≤ j) :
    (V j).IsFramedMap (V i) (Prod.map id (lower h)) {b | b.2 ∈ face i j} (X.transportLink Φ i j h)
      (X.transportFrame Φ i j h) := by
  have hC : {b : (P.prod (cube j)).Point | b.2 ∈ face i j} ⊆ overCube P j := fun _ hb => hb.1
  have h₁ := ((Φ j).isFramedMap_inv.mono hC hV).comp (X.isFramedMap i j h)
    (P.prod (cube j)).contDiff_vec_retract (mapsTo_id _) hV
  have h₂ := h₁.comp (Φ i).isFramedMap_hom (Region.isSmooth_lower h)
    (fun b hb => (Region.lower_mem_face h hb).1) hV
  refine (congrArg₂ (fun f F => (V j).IsFramedMap (V i) (Prod.map id (lower h))
    {b | b.2 ∈ face i j} f F) (funext fun w => ?_) (funext fun w => ?_)).mp h₂
  all_goals
    by_cases hw : w ∈ {w ∈ (V j).space | w.2 ∈ {b : (P.prod (cube j)).Point | b.2 ∈ face i j}}
  · simp only [indicator_of_mem hw]
    exact (X.transportLink_eq Φ h hw.1 hw.2).1.symm
  · exact (indicator_of_notMem hw _).trans
      (indicator_of_notMem (s := {w ∈ (V j).space | w.2.2 ∈ face i j}) hw _).symm
  · simp only [indicator_of_mem hw]
    exact funext fun t => ((X.transportLink_eq Φ h hw.1 hw.2).2 t).symm
  · exact (indicator_of_notMem hw _).trans
      (indicator_of_notMem (s := {w ∈ (V j).space | w.2.2 ∈ face i j}) hw _).symm

/-- The link maps of the bundle with the given unzips compose. -/
theorem transportLink_trans {k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k)
    {w : (P.prod (cube k)).Points (V k).dim} (hw : w ∈ (V k).space) (hi : w.2.2 ∈ face i k)
    (hj : w.2.2 ∈ face j k) :
    X.transportLink Φ i j h (X.transportLink Φ j k h' w, w.2.1, lower h' w.2.2) =
        X.transportLink Φ i k (h.trans h') w ∧
      ∀ t, X.transportFrame Φ i j h (X.transportLink Φ j k h' w, w.2.1, lower h' w.2.2) t *
        X.transportFrame Φ j k h' w t = X.transportFrame Φ i k (h.trans h') w t := by
  have h₁ : ((Φ k).inv w, w.2) ∈ (X.unzip k).space := (Φ k).isFramedMap_inv.mapsTo w hw hi.1
  have h₂ : (X.link j k h' ((Φ k).inv w, w.2), w.2.1, lower h' w.2.2) ∈ (X.unzip j).space :=
    (X.isFramedMap j k h').mapsTo _ h₁ hj
  have hl : lower h' w.2.2 ∈ face i j := Region.lower_mem_face h' hi
  have h₃ : ((Φ j).hom (X.link j k h' ((Φ k).inv w, w.2), w.2.1, lower h' w.2.2), w.2.1,
      lower h' w.2.2) ∈ (V j).space := (Φ j).isFramedMap_hom.mapsTo _ h₂ hl.1
  have h₄ := (Φ j).hom_inv _ h₂ hl.1
  have h₅ := X.trans i j k h h' _ h₁ hi hj
  have h₆ := X.transportLink_eq Φ h h₃ hl
  have h₇ := X.transportLink_eq Φ (h.trans h') hw hi
  have key : ∀ A B C D E G : Matrix (Fin 3) (Fin 3) ℝ, C * D = 1 →
      A * (B * C) * (D * (E * G)) = A * (B * E * G) := fun A B C D E G h => by
    rw [mul_assoc, mul_assoc B, ← mul_assoc C, h, one_mul, mul_assoc]
  simp only [h₄.1, h₅.1] at h₆
  rw [(X.transportLink_eq Φ h' hw hj).1]
  refine ⟨h₆.1.trans h₇.1.symm, fun t => ?_⟩
  rw [(X.transportLink_eq Φ h' hw hj).2, h₆.2, h₇.2, ← h₅.2]
  exact key _ _ _ _ _ _ (h₄.2 t)

variable (hV : ∀ j, (V j).IsManifold (overCube P j))

include hV in
/-- The link maps from the given unzips to themselves are the identity. -/
theorem transportLink_refl {w : (P.prod (cube j)).Points (V j).dim} (hw : w ∈ (V j).space) :
    X.transportLink Φ j j le_rfl w = w.1 ∧ ∀ t, X.transportFrame Φ j j le_rfl w t = 1 := by
  have hj := (hV j).mem_base hw
  have h₁ : ((Φ j).inv w, w.2) ∈ (X.unzip j).space := (Φ j).isFramedMap_inv.mapsTo w hw hj
  have h₂ := X.transportLink_eq Φ le_rfl hw ⟨hj, fun h => absurd h (lt_irrefl _)⟩
  have h₃ := X.refl j _ h₁
  have h₄ := (Φ j).inv_hom w hw hj
  simp only [h₃.1, h₃.2, one_mul] at h₂
  exact ⟨h₂.1.trans h₄.1, fun t => (h₂.2 t).trans (h₄.2 t)⟩

/-- The bundle with the given unzips. -/
def transport (hV' : ∀ j, (V j).IsFibreBundle (overStratum P j)) : ConstructibleBundle P n where
  unzip := V
  link := X.transportLink Φ
  frame := X.transportFrame Φ
  isManifold := hV
  isFibreBundle := hV'
  isFramedMap _ j h := X.isFramedMap_transportLink Φ (hV j).subset h
  refl _ _ hw := X.transportLink_refl Φ hV hw
  trans _ _ _ h h' _ hw hi hj := X.transportLink_trans Φ h h' hw hi hj

/-- The isomorphism with the bundle with the given unzips. -/
def transportIso (hV' : ∀ j, (V j).IsFibreBundle (overStratum P j)) :
    X ≅ X.transport Φ hV hV' :=
  isoMk Φ fun i j h w hw hi => by
    have h₁ : ((Φ j).hom w, w.2) ∈ (V j).space := (Φ j).isFramedMap_hom.mapsTo w hw hi.1
    have h₂ := X.transportLink_eq Φ h h₁ hi
    have h₃ := (Φ j).hom_inv w hw hi.1
    simp only [h₃.1] at h₂
    refine ⟨h₂.1, fun t => (congrArg (· * _) (h₂.2 t)).trans ?_⟩
    rw [mul_assoc, mul_assoc, h₃.2, mul_one]

end HigherFusion.ConstructibleBundle

end
