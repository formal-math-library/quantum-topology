/-
The braid relation with two equal colours at one end, derived from the other relations.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Congruence

/-!
# A crossing of two equal colours passes a rung of a neighbouring colour

Let `X`, `Y`, `Z` be the webs of `E_s E_s E_u`, `E_s E_u E_s`, `E_u E_s E_s`, with crossings
`p : X → Y`, `q : Y → Z`, `p'`, `q'` back, and `d`, `e` the crossings of the two strands of colour
`s` on `X` and `Z`. The braid relation on `Y`, the double crossings and the nilHecke relations
imply that `d` and `e` correspond under `p q`: the difference `D` satisfies `a D = 0` for
`a = p p'` and `d D = -D e`, so it vanishes.

* `FoamCat.FoamEq.comm_of_braid`: `d (p q) = (p q) e`.
* `FoamCat.FoamEq.comm_of_braid_back`: `e (q' p') = (q' p') d`.
-/

universe u

open PresentedBicategory

namespace FoamCat.FoamEq

variable {k : Type u} [CommRing k] {n : ℕ} {o : Option (List ℕ)} {X Y Z : List WebStep}
  {p p' q q' d e a b g h : FoamCell k}

/-- The two crossings of a pair past a third strand intertwine the crossings of the pair. -/
theorem comm_of_braid (hp : p ∈ foamCells k n o X Y) (hq : q ∈ foamCells k n o Y Z)
    (hd : d ∈ foamCells k n o X X) (he : e ∈ foamCells k n o Z Z) (hb : b ∈ foamCells k n o X X)
    (hpp : FoamEq k n o X X (p * p') a) (hppq : FoamEq k n o Y Z (p' * p * q) (q * g))
    (hqq : FoamEq k n o Z Z (q' * q) h)
    (braid : FoamEq k n o Y Y (p' * d * p - q * e * q') 1)
    (hda : FoamEq k n o X X (d * a - b * d) 1) (hge : FoamEq k n o Z Z (g * e - e * h) 1)
    (hdd : FoamEq k n o X X (d * d) 0) (hee : FoamEq k n o Z Z (e * e) 0) :
    FoamEq k n o X Z (d * (p * q)) (p * q * e) := by
  have hpq := mul_mem_cells hp hq
  have hD : d * (p * q) - p * q * e ∈ foamCells k n o X Z :=
    sub_mem (mul_mem_cells hd hpq) (mul_mem_cells hpq he)
  -- the difference is killed by `p'`, hence by `a`
  have z : FoamEq k n o Y Z (p' * (d * (p * q) - p * q * e)) 0 := by
    have e₁ := braid.mul_right hq
    have e₂ := hppq.mul_right he
    have e₃ := mul_left hq (hge.add (refl (e * h)))
    have e₄ := mul_left (mul_mem_cells hq he) hqq
    simp only [sub_add_cancel, sub_mul, mul_add, one_mul, mul_one, mul_assoc] at e₁ e₂ e₃ e₄
    have e₅ := ((e₁.add e₄).sub (e₂.trans e₃))
    simp only [sub_add_cancel, sub_self] at e₅
    simpa only [mul_sub, mul_assoc] using e₅
  generalize hDdef : d * (p * q) - p * q * e = D at hD z
  have za : FoamEq k n o X Z (a * D) 0 := by
    have e₁ := (hpp.mul_right hD).symm
    rw [mul_assoc] at e₁
    have e₂ := e₁.trans (mul_left hp z)
    rwa [mul_zero] at e₂
  -- it anticommutes with the crossings
  have anti : FoamEq k n o X Z (d * D + D * e) 0 := by
    have e₁ := hdd.mul_right hpq
    have e₂ := mul_left hpq hee
    have e₃ := e₁.sub e₂
    simp only [zero_mul, mul_zero, sub_self] at e₃
    rw [← hDdef]
    simp only [mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel] at e₃ ⊢
    exact e₃
  have eD : FoamEq k n o X Z D (b * (D * e)) := by
    have e₁ := (mul_left hd za).sub (refl (b * (d * D)))
    have e₂ := (hda.mul_right hD).symm
    simp only [sub_mul, one_mul, mul_assoc, mul_zero, zero_sub] at e₁ e₂
    have e₃ := (mul_left hb anti).sub (refl (b * (d * D)))
    simp only [mul_add, mul_zero, zero_sub, add_sub_cancel_left] at e₃
    exact (e₂.trans e₁).trans e₃.symm
  have De : FoamEq k n o X Z (D * e) 0 := by
    have e₁ := eD.mul_right he
    have e₂ := mul_left (mul_mem_cells hb hD) hee
    simp only [mul_assoc, mul_zero] at e₁ e₂
    exact e₁.trans e₂
  have e₀ := eD.trans (mul_left hb De)
  rw [mul_zero, ← hDdef] at e₀
  have e₁ := e₀.add (refl (k := k) (n := n) (o := o) (x := X) (y := Z) (p * q * e))
  rwa [sub_add_cancel, zero_add] at e₁

/-- The two crossings back intertwine the crossings of the pair. -/
theorem comm_of_braid_back (hp' : p' ∈ foamCells k n o Y X) (hq' : q' ∈ foamCells k n o Z Y)
    (hd : d ∈ foamCells k n o X X) (he : e ∈ foamCells k n o Z Z) (hb : b ∈ foamCells k n o X X)
    (hpp : FoamEq k n o X X (p * p') a) (hqpp : FoamEq k n o Z Y (q' * (p' * p)) (g * q'))
    (hqq : FoamEq k n o Z Z (q' * q) h)
    (braid : FoamEq k n o Y Y (p' * d * p - q * e * q') 1)
    (had : FoamEq k n o X X (a * d - d * b) 1) (heg : FoamEq k n o Z Z (e * g - h * e) 1)
    (hdd : FoamEq k n o X X (d * d) 0) (hee : FoamEq k n o Z Z (e * e) 0) :
    FoamEq k n o Z X (e * (q' * p')) (q' * p' * d) := by
  have hqp := mul_mem_cells hq' hp'
  have hD : e * (q' * p') - q' * p' * d ∈ foamCells k n o Z X :=
    sub_mem (mul_mem_cells he hqp) (mul_mem_cells hqp hd)
  -- the difference is killed by `p`, hence by `a`
  have z : FoamEq k n o Z Y ((e * (q' * p') - q' * p' * d) * p) 0 := by
    have e₁ := mul_left hq' braid
    have e₂ := mul_left he hqpp
    have e₃ := (heg.add (refl (h * e))).mul_right hq'
    have e₄ := hqq.mul_right (mul_mem_cells he hq')
    simp only [sub_add_cancel, add_mul, mul_sub, one_mul, mul_one, mul_assoc] at e₁ e₂ e₃ e₄
    have e₅ := (e₂.trans e₃).sub (e₁.add e₄)
    simp only [sub_add_cancel, sub_self] at e₅
    simpa only [sub_mul, mul_assoc] using e₅
  generalize hDdef : e * (q' * p') - q' * p' * d = D at hD z
  have za : FoamEq k n o Z X (D * a) 0 := by
    have e₁ := (mul_left hD hpp).symm
    rw [← mul_assoc] at e₁
    have e₂ := e₁.trans (z.mul_right hp')
    rwa [zero_mul] at e₂
  -- it anticommutes with the crossings
  have anti : FoamEq k n o Z X (e * D + D * d) 0 := by
    have e₁ := hee.mul_right hqp
    have e₂ := mul_left hqp hdd
    have e₃ := e₁.sub e₂
    simp only [zero_mul, mul_zero, sub_self] at e₃
    rw [← hDdef]
    simp only [mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel] at e₃ ⊢
    exact e₃
  have eD : FoamEq k n o Z X D (e * D * b) := by
    have e₁ := (za.mul_right hd).sub (refl (D * d * b))
    have e₂ := (mul_left hD had).symm
    simp only [mul_sub, mul_one, ← mul_assoc, zero_mul, zero_sub] at e₁ e₂
    have e₃ := (anti.mul_right hb).sub (refl (D * d * b))
    simp only [add_mul, zero_mul, zero_sub, add_sub_cancel_right] at e₃
    exact (e₂.trans e₁).trans e₃.symm
  have eD' : FoamEq k n o Z X (e * D) 0 := by
    have e₁ := mul_left he eD
    have e₂ := hee.mul_right (mul_mem_cells hD hb)
    simp only [← mul_assoc, zero_mul] at e₁ e₂
    exact e₁.trans e₂
  have e₀ := eD.trans (eD'.mul_right hb)
  rw [zero_mul, ← hDdef] at e₀
  have e₁ := e₀.add (refl (k := k) (n := n) (o := o) (x := Z) (y := X) (q' * p' * d))
  rwa [sub_add_cancel, zero_add] at e₁

end FoamCat.FoamEq
