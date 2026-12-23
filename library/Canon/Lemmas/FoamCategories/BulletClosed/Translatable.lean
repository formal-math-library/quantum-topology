/-
Foams whose conjugate by the lifts comes from a diagram.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.WebLift

/-!
# Translatable foams

A foam between two webs is translatable if between the lifts it comes from a diagram.  Sums,
composites and placements of translatable foams are translatable.

* `FoamCat.Translatable`: the property.
* `FoamCat.Translatable.mul`, `FoamCat.Translatable.whisk`: composites and placements.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

variable (k n m) in
/-- The foam `ρ` between the webs `x` and `y` out of `s` comes from a diagram between their
lifts. -/
def Translatable (s : List ℕ) (x y : List WebStep) (ρ : FoamCell k) : Prop :=
  FromDiagram k n (spreadWeight m s) (webLift k n m x s).word (webLift k n m y s).word
    ((webLift k n m x s).proj * ρ * (webLift k n m y s).incl)

/-- The lift of a web at its labels. -/
theorem webLift_spec {s t : List ℕ} {x : List WebStep} (h : FitLabels n m s)
    (hx : wordAct (webAct n) x (some s) = some t) :
    (webLift k n m x s).incl ∈ foamCells k n (some s) x
        (rungWord n (webLift k n m x s).word (spreadWeight m s)) ∧
      (webLift k n m x s).proj ∈ foamCells k n (some s)
        (rungWord n (webLift k n m x s).word (spreadWeight m s)) x ∧
      FoamEq k n (some s) x x ((webLift k n m x s).incl * (webLift k n m x s).proj) 1 ∧
      wordAct (webAct n) (rungWord n (webLift k n m x s).word (spreadWeight m s)) (some s) =
        some t := by
  obtain ⟨ht, e⟩ := isWordLift_webLift (k := k) h hx
  have hu := e.u_mem
  have hv := e.v_mem
  have hr := e.retract
  rw [h.weightLabels_eq] at hu hv hr
  refine ⟨hu, hv, hr, ?_⟩
  rw [← h.weightLabels_eq, wordAct_rungWord_of_bounded e.bounded, e.act, ht.weightLabels_eq]

namespace Translatable

variable {s t r : List ℕ} {x y z : List WebStep} {ρ σ : FoamCell k}

/-- Sums. -/
theorem add (e : Translatable k n m s x y ρ) (e' : Translatable k n m s x y σ) :
    Translatable k n m s x y (ρ + σ) := by
  rw [Translatable, mul_add, add_mul]
  exact FromDiagram.add e e'

/-- Multiples. -/
theorem smul (c : k) (e : Translatable k n m s x y ρ) : Translatable k n m s x y (c • ρ) := by
  rw [Translatable, mul_smul_comm, smul_mul_assoc]
  exact FromDiagram.smul c e

/-- Zero. -/
theorem zero : Translatable k n m s x y (0 : FoamCell k) := by
  rw [Translatable, mul_zero, zero_mul]
  exact FromDiagram.zero

/-- The identity. -/
theorem one (h : FitLabels n m s) (hx : wordAct (webAct n) x (some s) = some t) :
    Translatable k n m s x x 1 := by
  rw [Translatable, mul_one]
  exact (isWordLift_webLift h hx).2.idem

/-- Foams equal to a translatable one. -/
theorem congr (h : FitLabels n m s) (hx : wordAct (webAct n) x (some s) = some t)
    (hy : wordAct (webAct n) y (some s) = some t) (e : Translatable k n m s x y ρ)
    (he : FoamEq k n (some s) x y σ ρ) : Translatable k n m s x y σ := by
  refine FromDiagram.congr e ?_
  rw [h.weightLabels_eq]
  exact (FoamEq.mul_left (webLift_spec h hx).2.1 he).mul_right (webLift_spec h hy).1

/-- **Composites.** -/
theorem mul (h : FitLabels n m s) (hx : wordAct (webAct n) x (some s) = some t)
    (hy : wordAct (webAct n) y (some s) = some t) (hz : wordAct (webAct n) z (some s) = some t)
    (hρ : ρ ∈ foamCells k n (some s) x y) (hσ : σ ∈ foamCells k n (some s) y z)
    (e : Translatable k n m s x y ρ) (e' : Translatable k n m s y z σ) :
    Translatable k n m s x z (ρ * σ) := by
  refine (FromDiagram.mul e e').congr ?_
  rw [h.weightLabels_eq]
  obtain ⟨-, hv, -, -⟩ := webLift_spec (k := k) h hx
  obtain ⟨hu, -, -, -⟩ := webLift_spec (k := k) h hz
  obtain ⟨-, -, hr, -⟩ := webLift_spec (k := k) h hy
  have g := FoamEq.mul_left (mul_mem_cells hv hρ) (hr.mul_right (mul_mem_cells hσ hu))
  simp only [mul_assoc, one_mul] at g ⊢
  exact g.symm

/-- A web before a translatable foam. -/
theorem whisk_right {q : List WebStep} (h : FitLabels n m s)
    (hq : wordAct (webAct n) q (some s) = some r) (hx : wordAct (webAct n) x (some r) = some t)
    (hy : wordAct (webAct n) y (some r) = some t) (hρ : ρ ∈ foamCells k n (some r) x y)
    (e : Translatable k n m r x y ρ) :
    Translatable k n m s (x ++ q) (y ++ q) (PresentedBicategory.whisk k [] q ρ) := by
  obtain ⟨hr, eq⟩ := isWordLift_webLift (k := k) h hq
  obtain ⟨wx, ix, px⟩ := webLift_append (k := k) h hq hx
  obtain ⟨wy, iy, py⟩ := webLift_append (k := k) h hq hy
  obtain ⟨-, ex⟩ := isWordLift_webLift (k := k) hr hx
  obtain ⟨-, ey⟩ := isWordLift_webLift (k := k) hr hy
  obtain ⟨ux, vx, -, ax⟩ := webLift_spec (k := k) hr hx
  obtain ⟨uy, vy, -, ay⟩ := webLift_spec (k := k) hr hy
  obtain ⟨uq, vq, -, aq⟩ := webLift_spec (k := k) h hq
  rw [Translatable, wx, wy, iy, px]
  have e' : FromDiagram k n (wordAct (act (glRoot m)) (webLift k n m q s).word (spreadWeight m s))
      (webLift k n m x r).word (webLift k n m y r).word
      ((webLift k n m x r).proj * ρ * (webLift k n m y r).incl) := by
    rw [eq.act]
    exact e
  have t₁ := FromDiagram.whisk [] (webLift k n m q s).word eq.bounded
    (by simp only [eq.act, ex.act, ey.act]) e'
  have t₂ := FromDiagram.whisk (x := (webLift k n m q s).word) (y := (webLift k n m q s).word)
    (webLift k n m y r).word [] h.isBounded rfl eq.idem
  simp only [List.append_nil, List.nil_append, eq.act, rungWord] at t₁ t₂
  refine (t₁.mul t₂).congr ?_
  rw [h.weightLabels_eq, rungWord_append_of_eq n eq.act, rungWord_append_of_eq n eq.act]
  set X := rungWord n (webLift k n m x r).word (spreadWeight m r)
  set Y := rungWord n (webLift k n m y r).word (spreadWeight m r)
  set Q := rungWord n (webLift k n m q s).word (spreadWeight m s)
  have mm := mul_mem_cells (mul_mem_cells vx hρ) uy
  have ex' : FoamEq k n (some s) (X ++ Q) (Y ++ q)
      (PresentedBicategory.whisk k [] Q ((webLift k n m x r).proj * ρ * (webLift k n m y r).incl) *
        PresentedBicategory.whisk k Y [] (webLift k n m q s).proj)
      (PresentedBicategory.whisk k X [] (webLift k n m q s).proj *
        PresentedBicategory.whisk k [] q
          ((webLift k n m x r).proj * ρ * (webLift k n m y r).incl)) :=
    FoamEq.exchange vq aq mm
  have g := ex'.mul_right (whisk_mem (o := some s) Y [] uq rfl (X := Y ++ q) (Y := Y ++ Q)
    (by simp) (by simp [Q]))
  simp only [map_mul, mul_assoc] at g ⊢
  exact g.symm

/-- A web after a translatable foam. -/
theorem whisk_left {p : List WebStep} {q : List ℕ} (h : FitLabels n m s)
    (hx : wordAct (webAct n) x (some s) = some t) (hy : wordAct (webAct n) y (some s) = some t)
    (hp : wordAct (webAct n) p (some t) = some q) (hρ : ρ ∈ foamCells k n (some s) x y)
    (e : Translatable k n m s x y ρ) :
    Translatable k n m s (p ++ x) (p ++ y) (PresentedBicategory.whisk k p [] ρ) := by
  obtain ⟨ht, ey⟩ := isWordLift_webLift (k := k) h hy
  obtain ⟨wx, ix, px⟩ := webLift_append (k := k) h hx hp
  obtain ⟨wy, iy, py⟩ := webLift_append (k := k) h hy hp
  obtain ⟨-, ep⟩ := isWordLift_webLift (k := k) ht hp
  obtain ⟨-, ex⟩ := isWordLift_webLift (k := k) h hx
  obtain ⟨ux, vx, -, ax⟩ := webLift_spec (k := k) h hx
  obtain ⟨uy, vy, -, ay⟩ := webLift_spec (k := k) h hy
  obtain ⟨up, vp, -, ap⟩ := webLift_spec (k := k) ht hp
  rw [Translatable, wx, wy, iy, px]
  have t₁ := FromDiagram.whisk (webLift k n m p t).word [] h.isBounded
    (by simp only [wordAct_nil, ex.act, ey.act]) e
  have t₂ := FromDiagram.whisk (x := (webLift k n m p t).word) (y := (webLift k n m p t).word)
    [] (webLift k n m y s).word ey.bounded rfl (ey.act.symm ▸ ep.idem)
  simp only [List.append_nil, List.nil_append, ex.act, rungWord] at t₁ t₂
  refine (t₁.mul t₂).congr ?_
  rw [h.weightLabels_eq, rungWord_append_of_eq n ex.act, rungWord_append_of_eq n ey.act]
  set X := rungWord n (webLift k n m x s).word (spreadWeight m s)
  set Y := rungWord n (webLift k n m y s).word (spreadWeight m s)
  set P := rungWord n (webLift k n m p t).word (spreadWeight m t)
  have mP := mul_mem_cells vp up
  -- the lower lift passes the foam, then the two idempotents pass each other
  have e₁ : FoamEq k n (some s) (P ++ x) (p ++ y)
      (PresentedBicategory.whisk k [] x (webLift k n m p t).proj *
        PresentedBicategory.whisk k p [] ρ)
      (PresentedBicategory.whisk k P [] ρ *
        PresentedBicategory.whisk k [] y (webLift k n m p t).proj) :=
    FoamEq.exchange hρ hx vp
  have e₂ : FoamEq k n (some s) (P ++ y) (P ++ Y)
      (PresentedBicategory.whisk k [] y ((webLift k n m p t).proj * (webLift k n m p t).incl) *
        PresentedBicategory.whisk k P [] (webLift k n m y s).incl)
      (PresentedBicategory.whisk k P [] (webLift k n m y s).incl *
        PresentedBicategory.whisk k [] Y
          ((webLift k n m p t).proj * (webLift k n m p t).incl)) :=
    FoamEq.exchange uy hy mP
  have wvx : PresentedBicategory.whisk k P [] (webLift k n m x s).proj ∈
      foamCells k n (some s) (P ++ X) (P ++ x) := whisk_mem _ _ vx rfl (by simp) (by simp)
  have wρ : PresentedBicategory.whisk k P [] ρ ∈ foamCells k n (some s) (P ++ x) (P ++ y) :=
    whisk_mem _ _ hρ rfl (by simp) (by simp)
  have wup : PresentedBicategory.whisk k [] y (webLift k n m p t).incl *
      PresentedBicategory.whisk k P [] (webLift k n m y s).incl ∈
      foamCells k n (some s) (p ++ y) (P ++ Y) :=
    mul_mem_cells (y := P ++ y) (whisk_mem _ _ up hy (by simp) (by simp [P]))
      (whisk_mem _ _ uy rfl (by simp) (by simp))
  have g₁ := FoamEq.mul_left wvx (e₁.mul_right wup)
  have g₂ := FoamEq.mul_left (mul_mem_cells wvx wρ) e₂
  simp only [map_mul, mul_assoc] at g₁ g₂ ⊢
  exact g₁.trans g₂

/-- **Placements.** -/
theorem whisk {p q : List WebStep} {u : List ℕ} (h : FitLabels n m s)
    (hq : wordAct (webAct n) q (some s) = some r) (hx : wordAct (webAct n) x (some r) = some t)
    (hy : wordAct (webAct n) y (some r) = some t) (hp : wordAct (webAct n) p (some t) = some u)
    (hρ : ρ ∈ foamCells k n (some r) x y) (e : Translatable k n m r x y ρ) :
    Translatable k n m s (p ++ (x ++ q)) (p ++ (y ++ q)) (PresentedBicategory.whisk k p q ρ) := by
  have hm : PresentedBicategory.whisk k [] q ρ ∈ foamCells k n (some s) (x ++ q) (y ++ q) :=
    whisk_mem _ _ hρ hq (by simp) (by simp)
  have := whisk_left h (t := t) (by rw [wordAct_append, hq, hx]) (by rw [wordAct_append, hq, hy])
    hp hm (whisk_right h hq hx hy hρ e)
  simpa only [whisk_whisk, List.append_nil] using this

end Translatable

end FoamCat
