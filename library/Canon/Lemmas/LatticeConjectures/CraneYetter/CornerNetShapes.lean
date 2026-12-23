/-
The shapes with a point on the corner between the legs, read on nets.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.CornerShapes
import Canon.Lemmas.LatticeConjectures.CraneYetter.NetShapes
import Canon.Lemmas.LatticeConjectures.CraneYetter.UnitaryBundles

/-!
# Vertices of nets with a point on the corner

An open vertex of selected curves whose root carries one point in each sheet, with one point on
the corner between the legs, is the local model of its shape: the strand of the upper sheet turns
round the corner, and its fold gives the spin of that strand when it comes in.

## Main definitions

* `LatticeConjectures.Modular.sheetsNetBundle`: the bundle of an edge with one point in each
  sheet.

## Main results

* `LatticeConjectures.Modular.netFamily_cornerSecond`: both strands go to the second leg.
* `LatticeConjectures.Modular.netFamily_arcFirst`: a strand to each leg and an arc between them.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

noncomputable section

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D}
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {lab : P → M}
  {r z c p q p' q' : Γ.SidePoint L.mid L.corner} {x y w : M × Bool} {e : E}

/-- The bundle of an edge with one selected point in each sheet is that of the two points. -/
def sheetsNetBundle (h : bundleWord L act dir e = onePerSheet r z)
    (hx : pointLabel L lab r = x) (hy : pointLabel L lab z = y) :
    netBundle L act dir T lab e ≅ pointObj T x ⊗ pointObj T y :=
  eqToIso (congrArg (wordBundle T (pointLabel L lab)) h) ≪≫ sheetsBundle hx hy

/-- This bundle is changed unitarily. -/
theorem isUnitaryIso_sheetsNetBundle (h : bundleWord L act dir e = onePerSheet r z)
    (hx : pointLabel L lab r = x) (hy : pointLabel L lab z = y) :
    IsUnitaryIso (sheetsNetBundle (T := T) h hx hy) :=
  (isUnitaryIso_eqToIso _).trans (isUnitaryIso_sheetsBundle hx hy)

variable (B : T.Braiding) {d : D} {out : Bool}

/-- **Both strands to the second leg, round the corner.** -/
theorem netFamily_cornerSecond (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true)
    (hR : bundleWord L act dir (Γ.edge d) = onePerSheet r z)
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [p', q'])
    (hC : cornerWord L act d out = ![[], [c], []])
    (hrq : vertexChord L out (joinPoint r) = q')
    (hzc : vertexChord L out (joinPoint z) = joinPoint c) (hcp : vertexChord L out c = p')
    (hx : pointLabel L lab r = x) (hy : pointLabel L lab z = y)
    (hp : pointLabel L lab p' = y) (hq : pointLabel L lab q' = x) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((noneNetBundle T lab h₁).hom ▷ a) ⊗ₘ ((pairNetBundle h₂ hp hq).hom ▷ b)) =
      ((bif y.2 then 1 else T.topologicalSpin B y.1) * star (T.topologicalSpin B y.1)) •
        ((sheetsNetBundle hR hx hy).hom ▷ (a ⊗ b) ≫
          LocalModel.cornerTwo (R := pointObj T y) (S := pointObj T x) (a := a) (b := b)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hc : (pointLabel L lab c).2 = !y.2 := by
    rw [← hp, ← hcp, pointLabel_vertexChord, Bool.not_not]
  have hn : ∀ top, ((VertexWords.mk (onePerSheet r z) (below []) (below [p', q'])
      ![[], [c], []]).word joinPoint top).Nodup := fun top => by
    rw [← hR, ← h₁, ← h₂, ← hC]
    exact (isCups_vertexCups (T := T) (lab := lab) (act := act) hdir hd hout top).1
  have key : ∀ {wR w₁ w₂ : Bool → List (Γ.SidePoint L.mid L.corner)}
      {wC : Fin 3 → List (Γ.SidePoint L.mid L.corner)}
      (eR : wR = onePerSheet r z) (e₁ : w₁ = below []) (e₂ : w₂ = below [p', q']),
      wC = ![[], [c], []] →
      (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
          ⟨wR, w₁, w₂, wC⟩).app a b ≫
        (((eqToIso (congrArg (wordBundle T _) e₁) ≪≫ noneBundle T _).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (wordBundle T _) e₂) ≪≫ pairBundle hp hq).hom ▷ b)) =
        ((bif y.2 then 1 else T.topologicalSpin B y.1) * star (T.topologicalSpin B y.1)) •
          ((eqToIso (congrArg (wordBundle T _) eR) ≪≫ sheetsBundle hx hy).hom ▷ (a ⊗ b) ≫
            LocalModel.cornerTwo (R := pointObj T y) (S := pointObj T x) (a := a) (b := b)) := by
    intro wR w₁ w₂ wC eR e₁ e₂ eC
    subst eR e₁ e₂ eC
    simp only [eqToIso_refl, Iso.refl_trans]
    refine (wordFamily_cornerSecond (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab out) B hx hy hrq hzc hcp hp hq hn a b).trans ?_
    rw [hc, Bool.cond_not]
  rw [netFamily_app_eq]
  exact key hR h₁ h₂ hC

/-- **A strand to each leg and an arc round the corner, the lower strand of the root going to
the second leg.** -/
theorem netFamily_arcFirst (hdir : Γ.IsBranching dir) (hd : Γ.IsRoot dir d)
    (hout : dir (Γ.edge d) = d ↔ out = true)
    (hR : bundleWord L act dir (Γ.edge d) = onePerSheet r z)
    (h₁ : bundleWord L act dir (Γ.edge (Γ.firstLeg dir d)) = below [p, q])
    (h₂ : bundleWord L act dir (Γ.edge (Γ.secondLeg dir d)) = below [p', q'])
    (hC : cornerWord L act d out = ![[], [c], []])
    (hrq : vertexChord L out (joinPoint r) = q')
    (hzc : vertexChord L out (joinPoint z) = joinPoint c) (hqc : vertexChord L out q = c)
    (hpp : vertexChord L out p = p')
    (hx : pointLabel L lab r = x) (hy : pointLabel L lab z = y) (hp : pointLabel L lab p = w)
    (hq : pointLabel L lab q = y) (hp' : pointLabel L lab p' = opposite w)
    (hq' : pointLabel L lab q' = x)
    [ExactPairing (pointObj T (opposite w)) (pointObj T w)]
    (hε : ε_ (pointObj T (opposite w)) (pointObj T w) = adjointHom (cup w)) (a b : T.Obj) :
    letI := B.braidedCategory
    (netFamily L act dir lab B d out).app a b ≫
        (((pairNetBundle h₁ hp hq).hom ▷ a) ⊗ₘ ((pairNetBundle h₂ hp' hq').hom ▷ b)) =
      (bif y.2 then 1 else T.topologicalSpin B y.1) •
        ((sheetsNetBundle hR hx hy).hom ▷ (a ⊗ b) ≫
          adjointHom (LocalModel.fuseCornerCross (Y := pointObj T w)
            (Y' := pointObj T (opposite w)) (R := pointObj T y) (S := pointObj T x) (a := a)
            (b := b))) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hc : (pointLabel L lab c).2 = !y.2 := by
    rw [← hqc, pointLabel_vertexChord, hq]
  have hn : ∀ top, ((VertexWords.mk (onePerSheet r z) (below [p, q]) (below [p', q'])
      ![[], [c], []]).word joinPoint top).Nodup := fun top => by
    rw [← hR, ← h₁, ← h₂, ← hC]
    exact (isCups_vertexCups (T := T) (lab := lab) (act := act) hdir hd hout top).1
  have key : ∀ {wR w₁ w₂ : Bool → List (Γ.SidePoint L.mid L.corner)}
      {wC : Fin 3 → List (Γ.SidePoint L.mid L.corner)}
      (eR : wR = onePerSheet r z) (e₁ : w₁ = below [p, q]) (e₂ : w₂ = below [p', q']),
      wC = ![[], [c], []] →
      (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
          ⟨wR, w₁, w₂, wC⟩).app a b ≫
        (((eqToIso (congrArg (wordBundle T _) e₁) ≪≫ pairBundle hp hq).hom ▷ a) ⊗ₘ
          ((eqToIso (congrArg (wordBundle T _) e₂) ≪≫ pairBundle hp' hq').hom ▷ b)) =
        (bif y.2 then 1 else T.topologicalSpin B y.1) •
          ((eqToIso (congrArg (wordBundle T _) eR) ≪≫ sheetsBundle hx hy).hom ▷ (a ⊗ b) ≫
            adjointHom (LocalModel.fuseCornerCross (Y := pointObj T w)
              (Y' := pointObj T (opposite w)) (R := pointObj T y) (S := pointObj T x) (a := a)
              (b := b))) := by
    intro wR w₁ w₂ wC eR e₁ e₂ eC
    subst eR e₁ e₂ eC
    simp only [eqToIso_refl, Iso.refl_trans]
    refine (wordFamily_arcFirst (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab out) B hx hy hrq hzc hqc hpp hp hq hp' hq' hn hε a b).trans ?_
    rw [hc, Bool.cond_not]
  rw [netFamily_app_eq]
  exact key hR h₁ h₂ hC

end

end LatticeConjectures.Modular
