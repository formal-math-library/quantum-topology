/-
Half pitchforks and interchange for the cups and caps of the second duality.
-/
import Canon.Lemmas.KacMoody.CalcU
import Canon.Lemmas.KacMoody.Brundan.DownCrossing

/-!
# Half pitchforks for the second duality in the 2-category of Khovanov and Lauda

In a 2-category presented with the generators of the 2-category `KacMoody.U` of Khovanov and
Lauda whose relations contain `KacMoody.extendedRel`, a strand `E_j` passes through the cup `η'_i`
and through the cap `ε'_i` of the second duality, the crossing of `E_j` with the leg `E_i`
becoming the sideways crossing `σ'` of `E_j` with the leg `F_i`:

* `KacMoody.Zlunit_Zsigma'`: `(η'_i E_j) ; (E_i σ'_ji) = (E_j η'_i) ; (τ_ji F_i)`;
* `KacMoody.Zsigma'_Zlcounit`: `(σ'_ji E_i) ; (E_j ε'_i) = (F_i τ_ji) ; (ε'_i E_j)`.

Both follow from the first zigzag relation of the second duality and the interchange law.

A strand `F_j` passes through the cap too, its crossing with the leg `F_i` being the crossing
`τ'_ij` of `KacMoody.ZcrossF`, the mate of `τ_ij` under the first duality:

* `KacMoody.ZcrossF_eq_Zlunit_Zsigma'_Zlcounit`: the cyclicity of the crossing in the form
  `τ'_ij = (F_i F_j η'_i) ; (F_i σ'_ij F_i) ; (ε'_i F_j F_i)`;
* `KacMoody.Zsigma'_Zlcounit'`: `(F_i σ'_ij) ; (ε'_i F_j) = (τ'_ij E_i) ; (F_j ε'_i)`.

The file also holds the instances of the interchange law for the cups, caps and sideways
crossings of the second duality that the bubble slides use.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- Interchange: a cup `η'` and, on its right behind one letter, a cup `η'` can be applied in
either order. -/
theorem swU_lunit_lunit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ur i₁ (p :: v) (Zlunit a (p :: (-1, i₁) :: (1, i₁) :: ur) i₂ v f) =
      Zlunit a (p :: ur) i₂ v (Zlunit a ur i₁ (p :: (1, i₂) :: (-1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_lunit i₁) (isGenFam_lunit i₂) a ur [p] v f

/-- Interchange: a cup `η'` and, on its right next to it, a crossing can be applied in either
order. -/
theorem swU_lunit_cross_0 (a : X) (ur : List (Letter I)) (i₁ i₂ j₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ur i₁ ((1, i₂) :: (1, j₂) :: v) (Zcross a ((-1, i₁) :: (1, i₁) :: ur) i₂ j₂ v f) =
      Zcross a ur i₂ j₂ v (Zlunit a ur i₁ ((1, j₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_lunit i₁) (isGenFam_cross i₂ j₂) a ur [] v f

/-- Interchange: a cup `η'` and, on its right next to it, a dot can be applied in either
order. -/
theorem swU_lunit_dot_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ur i₁ ((1, i₂) :: v) (Zdot a ((-1, i₁) :: (1, i₁) :: ur) i₂ v f) =
      Zdot a ur i₂ v (Zlunit a ur i₁ ((1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_lunit i₁) (isGenFam_dot i₂) a ur [] v f

/-- Interchange: a dot and, on its right next to it, a cup `η'` can be applied in either
order. -/
theorem swU_dot_lunit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zdot a ur i₁ v (Zlunit a ((1, i₁) :: ur) i₂ v f) =
      Zlunit a ((1, i₁) :: ur) i₂ v (Zdot a ur i₁ ((1, i₂) :: (-1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_lunit i₂) a ur [] v f

/-- Interchange: a dot and, on its right next to it, a cap `ε'` can be applied in either
order. -/
theorem swU_dot_lcounit_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zdot a ur i₁ ((-1, i₂) :: (1, i₂) :: v) (Zlcounit a ((1, i₁) :: ur) i₂ v f) =
      Zlcounit a ((1, i₁) :: ur) i₂ v (Zdot a ur i₁ v f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_lcounit i₂) a ur [] v f

/-- Interchange: a cap `ε'` and, on its right next to it, a dot can be applied in either
order. -/
theorem swU_lcounit_dot_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlcounit a ur i₁ ((1, i₂) :: v) (Zdot a ur i₂ v f) =
      Zdot a ((1, i₁) :: (-1, i₁) :: ur) i₂ v (Zlcounit a ur i₁ ((1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_lcounit i₁) (isGenFam_dot i₂) a ur [] v f

/-- Interchange: a crossing and, on its right next to it, a cap `ε'` can be applied in either
order. -/
theorem swU_cross_lcounit_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zcross a ur i₁ j₁ ((-1, i₂) :: (1, i₂) :: v)
        (Zlcounit a ((1, i₁) :: (1, j₁) :: ur) i₂ v f) =
      Zlcounit a ((1, j₁) :: (1, i₁) :: ur) i₂ v (Zcross a ur i₁ j₁ v f) :=
  Zgen_exch (isGenFam_cross i₁ j₁) (isGenFam_lcounit i₂) a ur [] v f

/-- Interchange: a cap `ε'` and, on its right behind one letter, a cap `ε'` can be applied in
either order. -/
theorem swU_lcounit_lcounit_1 (a : X) (ur : List (Letter I)) (i₁ : I) (p : Letter I) (i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlcounit a ur i₁ (p :: (-1, i₂) :: (1, i₂) :: v) (Zlcounit a (p :: ur) i₂ v f) =
      Zlcounit a (p :: (1, i₁) :: (-1, i₁) :: ur) i₂ v (Zlcounit a ur i₁ (p :: v) f) :=
  Zgen_exch (isGenFam_lcounit i₁) (isGenFam_lcounit i₂) a ur [p] v f

/-- Interchange: a power of a dot and, on its right next to it, a cup `η'` can be applied in
either order. -/
theorem swU_dots_lunit_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    (Zdot a ur i₁ v ^ m₁) (Zlunit a ((1, i₁) :: ur) i₂ v f) =
      Zlunit a ((1, i₁) :: ur) i₂ v ((Zdot a ur i₁ ((1, i₂) :: (-1, i₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => swU_dot_lunit_0 a ur i₁ i₂ v g) m₁ f

/-- Interchange: a cup `η'` and, on its right next to it, a power of a dot can be applied in
either order. -/
theorem swU_lunit_dots_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (m₂ : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ur i₁ ((1, i₂) :: v) ((Zdot a ((-1, i₁) :: (1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a ur i₂ v ^ m₂) (Zlunit a ur i₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => swU_lunit_dot_0 a ur i₁ i₂ v g) m₂ f

/-- Interchange: a power of a dot and, on its right next to it, a cap `ε'` can be applied in
either order. -/
theorem swU_dots_lcounit_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    (Zdot a ur i₁ ((-1, i₂) :: (1, i₂) :: v) ^ m₁) (Zlcounit a ((1, i₁) :: ur) i₂ v f) =
      Zlcounit a ((1, i₁) :: ur) i₂ v ((Zdot a ur i₁ v ^ m₁) f) :=
  pow_apply_comm_left (fun g => swU_dot_lcounit_0 a ur i₁ i₂ v g) m₁ f

/-- Interchange: a cap `ε'` and, on its right next to it, a power of a dot can be applied in
either order. -/
theorem swU_lcounit_dots_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (m₂ : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlcounit a ur i₁ ((1, i₂) :: v) ((Zdot a ur i₂ v ^ m₂) f) =
      (Zdot a ((1, i₁) :: (-1, i₁) :: ur) i₂ v ^ m₂) (Zlcounit a ur i₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => swU_lcounit_dot_0 a ur i₁ i₂ v g) m₂ f

/-- Interchange: a dot and, on its right next to it, a sideways crossing `σ'` can be applied in
either order. -/
theorem swU_dot_sigma'_0 (a : X) (ur : List (Letter I)) (i₁ i₂ j₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zdot a ur i₁ ((-1, j₂) :: (1, i₂) :: v) (Zsigma' a ((1, i₁) :: ur) i₂ j₂ v f) =
      Zsigma' a ((1, i₁) :: ur) i₂ j₂ v (Zdot a ur i₁ ((1, i₂) :: (-1, j₂) :: v) f) :=
  (isCellOp_dot a i₁).exch (isCellOp_sigma' a i₂ j₂) ur [] v f

/-- Interchange: a power of a dot and, on its right next to it, a sideways crossing `σ'` can be
applied in either order. -/
theorem swU_dots_sigma'_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ j₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    (Zdot a ur i₁ ((-1, j₂) :: (1, i₂) :: v) ^ m₁) (Zsigma' a ((1, i₁) :: ur) i₂ j₂ v f) =
      Zsigma' a ((1, i₁) :: ur) i₂ j₂ v ((Zdot a ur i₁ ((1, i₂) :: (-1, j₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => swU_dot_sigma'_0 a ur i₁ i₂ j₂ v g) m₁ f

/-- Interchange: a sideways crossing `σ'` and, on its right next to it, a dot can be applied in
either order. -/
theorem swU_sigma'_dot_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zsigma' a ur i₁ j₁ ((1, i₂) :: v) (Zdot a ((-1, j₁) :: (1, i₁) :: ur) i₂ v f) =
      Zdot a ((1, i₁) :: (-1, j₁) :: ur) i₂ v (Zsigma' a ur i₁ j₁ ((1, i₂) :: v) f) :=
  (isCellOp_sigma' a i₁ j₁).exch (isCellOp_dot a i₂) ur [] v f

/-- Interchange: a sideways crossing `σ'` and, on its right next to it, a power of a dot can be
applied in either order. -/
theorem swU_sigma'_dots_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I) (m₂ : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zsigma' a ur i₁ j₁ ((1, i₂) :: v) ((Zdot a ((-1, j₁) :: (1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a ((1, i₁) :: (-1, j₁) :: ur) i₂ v ^ m₂) (Zsigma' a ur i₁ j₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => swU_sigma'_dot_0 a ur i₁ j₁ i₂ v g) m₂ f

variable {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- Interchange: a dot on a strand and a clockwise bubble of a given degree in the region on
its right can be applied in either order. -/
theorem swU_dot_cwBub_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (n : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zdot a ur i₁ v (ZcwBub h c a ((1, i₁) :: ur) i₂ n v f) =
      ZcwBub h c a ((1, i₁) :: ur) i₂ n v (Zdot a ur i₁ v f) :=
  (isCellOp_dot a i₁).isSpanOp.exch (isSpanOp_cwBub h c a i₂ n) ur [] v f

/-- Interchange: a power of a dot on a strand and a clockwise bubble of a given degree in the
region on its right can be applied in either order. -/
theorem swU_dots_cwBub_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I) (n : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    (Zdot a ur i₁ v ^ m₁) (ZcwBub h c a ((1, i₁) :: ur) i₂ n v f) =
      ZcwBub h c a ((1, i₁) :: ur) i₂ n v ((Zdot a ur i₁ v ^ m₁) f) :=
  pow_apply_comm_left (fun g => swU_dot_cwBub_0 a ur i₁ i₂ n v g) m₁ f

/-- Interchange: a counterclockwise bubble of a given degree and a dot on the strand on its
right can be applied in either order. -/
theorem swU_ccwBub_dot_0 (a : X) (ur : List (Letter I)) (i₁ : I) (n : ℕ) (i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    ZccwBub h c a ur i₁ n ((1, i₂) :: v) (Zdot a ur i₂ v f) =
      Zdot a ur i₂ v (ZccwBub h c a ur i₁ n ((1, i₂) :: v) f) :=
  (isSpanOp_ccwBub h c a i₁ n).exch (isCellOp_dot a i₂).isSpanOp ur [] v f

/-- Interchange: a counterclockwise bubble of a given degree and a power of a dot on the strand
on its right can be applied in either order. -/
theorem swU_ccwBub_dots_0 (a : X) (ur : List (Letter I)) (i₁ : I) (n : ℕ) (i₂ : I) (m₂ : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    ZccwBub h c a ur i₁ n ((1, i₂) :: v) ((Zdot a ur i₂ v ^ m₂) f) =
      (Zdot a ur i₂ v ^ m₂) (ZccwBub h c a ur i₁ n ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => swU_ccwBub_dot_0 a ur i₁ n i₂ v g) m₂ f

/-- Interchange: a dot on a strand and a clockwise bubble with a given number of dots in the
region on its right can be applied in either order. -/
theorem swU_dot_bubCW_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (m : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zdot a ur i₁ v (ZbubCW a ((1, i₁) :: ur) i₂ m v f) =
      ZbubCW a ((1, i₁) :: ur) i₂ m v (Zdot a ur i₁ v f) := by
  rw [ZbubCW_apply, ZbubCW_apply, swU_dot_lunit_0, sw_dot_dots_0, sw_dot_counit_0]

/-- Interchange: a power of a dot on a strand and a clockwise bubble with a given number of
dots in the region on its right can be applied in either order. -/
theorem swU_dots_bubCW_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I) (m : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    (Zdot a ur i₁ v ^ m₁) (ZbubCW a ((1, i₁) :: ur) i₂ m v f) =
      ZbubCW a ((1, i₁) :: ur) i₂ m v ((Zdot a ur i₁ v ^ m₁) f) :=
  pow_apply_comm_left (fun g => swU_dot_bubCW_0 a ur i₁ i₂ m v g) m₁ f

/-- Interchange: a counterclockwise bubble with a given number of dots and a dot on the strand
on its right can be applied in either order. -/
theorem swU_bubCCW_dot_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m : ℕ) (i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    ZbubCCW a ur i₁ m ((1, i₂) :: v) (Zdot a ur i₂ v f) =
      Zdot a ur i₂ v (ZbubCCW a ur i₁ m ((1, i₂) :: v) f) := by
  rw [ZbubCCW_apply, ZbubCCW_apply, swU_lcounit_dot_0,
    pow_apply_comm_left (fun g => sw_dot_dot_0 a ((-1, i₁) :: ur) i₁ i₂ v g) m, sw_unit_dot_0]

/-- Interchange: a counterclockwise bubble with a given number of dots and a power of a dot on
the strand on its right can be applied in either order. -/
theorem swU_bubCCW_dots_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m : ℕ) (i₂ : I) (m₂ : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    ZbubCCW a ur i₁ m ((1, i₂) :: v) ((Zdot a ur i₂ v ^ m₂) f) =
      (Zdot a ur i₂ v ^ m₂) (ZbubCCW a ur i₁ m ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => swU_bubCCW_dot_0 a ur i₁ m i₂ v g) m₂ f

/-- A half pitchfork of the second duality: the cup `η'_i` on the left of a strand `E_j`,
followed by the sideways crossing `σ'` of its leg `F_i` with `E_j`, is the cup `η'_i` on the
right of `E_j` followed by the crossing `τ_ji`. In symbols
`(η'_i E_j) ; (E_i σ'_ji) = (E_j η'_i) ; (τ_ji F_i)`. -/
theorem Zlunit_Zsigma' [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ur i ((1, j) :: v) (Zsigma' a ((1, i) :: ur) j i v f) =
      Zlunit a ((1, j) :: ur) i v (Zcross a ur j i ((-1, i) :: v) f) := by
  rw [Zsigma'_apply, swU_lunit_lunit_1, swU_lunit_cross_0, Zlunit_Zlcounit,
    Zcross_P a _ _ _ _ _ _ rfl]

/-- A half pitchfork of the second duality: the sideways crossing `σ'` of `F_i` and `E_j` on
the left of a strand `E_i`, followed by the cap `ε'_i` on the right of `E_j`, is the crossing
`τ_ji` followed by the cap `ε'_i` on the left of `E_j`. In symbols
`(σ'_ji E_i) ; (E_j ε'_i) = (F_i τ_ji) ; (ε'_i E_j)`. -/
theorem Zsigma'_Zlcounit [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zsigma' a ur j i ((1, i) :: v) (Zlcounit a ((1, j) :: ur) i v f) =
      Zcross a ((-1, i) :: ur) j i v (Zlcounit a ur i ((1, j) :: v) f) := by
  rw [Zsigma'_apply, swU_lcounit_lcounit_1, swU_cross_lcounit_0, Zlunit_Zlcounit,
    P_Zcross a _ _ _ _ _ _ (by simp)]

/-- Interchange: a sideways crossing `σ'` and, on its right next to it, a cap `ε'` can be
applied in either order. -/
theorem swU_sigma'_lcounit_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zsigma' a ur i₁ j₁ ((-1, i₂) :: (1, i₂) :: v)
        (Zlcounit a ((-1, j₁) :: (1, i₁) :: ur) i₂ v f) =
      Zlcounit a ((1, i₁) :: (-1, j₁) :: ur) i₂ v (Zsigma' a ur i₁ j₁ v f) :=
  (isCellOp_sigma' a i₁ j₁).exch (isCellOp_lcounit a i₂) ur [] v f

/-- Cyclicity of the crossing: the crossing `τ'_ij` of the strands `F_i F_j`, the mate of
`τ_ij` under the first duality, is its mate under the second duality. In symbols
`τ'_ij = (F_i F_j η'_i) ; (F_i σ'_ij F_i) ; (ε'_i F_j F_i)`. -/
theorem ZcrossF_eq_Zlunit_Zsigma'_Zlcounit [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I))
    (i j : I) (v : List (Letter I)) (f : UFam k α R a) :
    ZcrossF a ur i j v f =
      Zlunit a ((-1, j) :: (-1, i) :: ur) i v (Zsigma' a ((-1, i) :: ur) i j ((-1, i) :: v)
        (Zlcounit a ur i ((-1, j) :: (-1, i) :: v) f)) :=
  Zunit_Zunit_Zcross_Zcounit_Zcounit a ur i j v f

/-- A half pitchfork of the second duality on a strand `F_j`: the sideways crossing `σ'` of
`F_j` and `E_i` on the right of a strand `F_i`, followed by the cap `ε'_i` on the left of
`F_j`, is the crossing `τ'_ij` of `F_i` and `F_j` followed by the cap `ε'_i` on the right of
`F_j`. In symbols `(F_i σ'_ij) ; (ε'_i F_j) = (τ'_ij E_i) ; (F_j ε'_i)`. -/
theorem Zsigma'_Zlcounit' [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (f : UFam k α R a) :
    Zsigma' a ((-1, i) :: ur) i j v (Zlcounit a ur i ((-1, j) :: v) f) =
      ZcrossF a ur i j ((1, i) :: v) (Zlcounit a ((-1, j) :: ur) i v f) := by
  rw [ZcrossF_eq_Zlunit_Zsigma'_Zlcounit, swU_lcounit_lcounit_1, swU_sigma'_lcounit_0,
    Zlunit_Zlcounit, Zsigma'_apply, P_Zlunit a _ _ _ _ _ (by simp)]

end KacMoody
