import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Square-zero thickenings of affine schemes are affine

Let `i : X ⟶ Y` be a surjective closed immersion such that on every affine open of `Y` the product
of any two sections that vanish on `X` is zero. An open of `Y` is affine if its preimage is affine.
For a union of two affine opens the functions on the preimage lift, by a partition of unity; in
general the functions on the preimage whose nonvanishing locus comes from an affine open form an
ideal.
-/

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

namespace Thickening

variable {X Y : Scheme.{u}} (i : X ⟶ Y)

/-- The pullback of sections commutes with restriction. -/
theorem app_restrict {V W : Y.Opens} (h : W ≤ V) (x : Γ(Y, V)) :
    i.app W (Y.presheaf.map (homOfLE h).op x) =
      X.presheaf.map (homOfLE (i.preimage_mono h)).op (i.app V x) :=
  ConcreteCategory.congr_hom (i.naturality (homOfLE h).op) x

/-- Opens with the same preimage under a surjective morphism are equal. -/
theorem preimage_injective [Surjective i] {V W : Y.Opens} (h : i ⁻¹ᵁ V = i ⁻¹ᵁ W) : V = W :=
  Opens.ext (i.surjective.preimage_injective (congrArg (fun U : X.Opens => (U : Set X)) h))

/-- A section over a basic open `D(g)` that vanishes on `X` extends to such a section over the
affine open, after multiplication by a power of `g`. -/
theorem exists_app_eq_zero_of_basicOpen [IsAffineHom i] {V : Y.Opens} (hV : IsAffineOpen V)
    (g : Γ(Y, V)) {W : Y.Opens} (hW : W = Y.basicOpen g) (hWV : W ≤ V) (d : Γ(Y, W))
    (hd : i.app W d = 0) :
    ∃ (n : ℕ) (x : Γ(Y, V)), i.app V x = 0 ∧
      Y.presheaf.map (homOfLE hWV).op x = Y.presheaf.map (homOfLE hWV).op g ^ n * d := by
  subst hW
  obtain ⟨n, y, hy⟩ := exists_eq_pow_mul_of_isAffineOpen Y V hV g d
  have hy : Y.presheaf.map (homOfLE hWV).op y = Y.presheaf.map (homOfLE hWV).op g ^ n * d := hy
  have h1 : X.presheaf.map (homOfLE (i.preimage_mono hWV)).op (i.app V y) = 0 := by
    rw [← app_restrict i hWV, hy, map_mul, hd, mul_zero]
  have h2 : X.presheaf.map (homOfLE (X.basicOpen_le (i.app V g))).op (i.app V y) = 0 := by
    have h3 := congrArg (X.presheaf.map (homOfLE (i.preimage_basicOpen g).ge).op) h1
    rw [map_zero, ← CommRingCat.comp_apply, ← Functor.map_comp] at h3
    exact h3
  obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X
    (hV.preimage i) (i.app V y) (i.app V g) h2
  refine ⟨m + n, g ^ m * y, by rw [map_mul, map_pow, hm], ?_⟩
  rw [map_mul, map_pow, hy, pow_add, mul_assoc]

variable [IsClosedImmersion i] [Surjective i]
  (hi : ∀ V : Y.Opens, IsAffineOpen V → ∀ x y : Γ(Y, V), i.app V x = 0 → i.app V y = 0 → x * y = 0)

include hi

/-- The functions on the preimage of a union of two affine opens lift, if the preimages are the
nonvanishing loci of two functions that generate the unit ideal. -/
theorem app_sup_surjective {V V' : Y.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    {f f' : Γ(X, i ⁻¹ᵁ (V ⊔ V'))} (hf : i ⁻¹ᵁ V = X.basicOpen f) (hf' : i ⁻¹ᵁ V' = X.basicOpen f')
    (h : IsCoprime f f') : Function.Surjective (i.app (V ⊔ V')) := by
  intro a
  let l : V ≤ V ⊔ V' := le_sup_left
  let l' : V' ≤ V ⊔ V' := le_sup_right
  let k : V ⊓ V' ≤ V := inf_le_left
  let k' : V ⊓ V' ≤ V' := inf_le_right
  let r {U W : X.Opens} (h : W ≤ U) : Γ(X, U) →+* Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom
  let s {U W : Y.Opens} (h : W ≤ U) : Γ(Y, U) →+* Γ(Y, W) := (Y.presheaf.map (homOfLE h).op).hom
  have hr {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (x) : r h' (r h x) = r (h'.trans h) x := by
    change (X.presheaf.map _ ≫ X.presheaf.map _) x = _
    rw [← Functor.map_comp]
    rfl
  have hs {U W : Y.Opens} (h : W ≤ U) (x) : i.app W (s h x) = r (i.preimage_mono h) (i.app U x) :=
    app_restrict i h x
  obtain ⟨g, hg⟩ := i.app_surjective V hV (r (i.preimage_mono l) f')
  obtain ⟨g', hg'⟩ := i.app_surjective V' hV' (r (i.preimage_mono l') f)
  obtain ⟨b, hb⟩ := i.app_surjective V hV (r (i.preimage_mono l) a)
  obtain ⟨b', hb'⟩ := i.app_surjective V' hV' (r (i.preimage_mono l') a)
  have h1 : V ⊓ V' = Y.basicOpen g := preimage_injective i <| by
    rw [i.preimage_basicOpen, hg]
    exact ((congrArg (i ⁻¹ᵁ V ⊓ ·) hf').trans (X.basicOpen_res _ _).symm)
  have h2 : V ⊓ V' = Y.basicOpen g' := preimage_injective i <| by
    rw [i.preimage_basicOpen, hg']
    exact (inf_comm _ _).trans ((congrArg (i ⁻¹ᵁ V' ⊓ ·) hf).trans (X.basicOpen_res _ _).symm)
  let d : Γ(Y, V ⊓ V') := s k b - s k' b'
  have hd : i.app (V ⊓ V') d = 0 := by
    rw [map_sub, hs, hs, hb, hb', hr, hr, sub_self]
  obtain ⟨n, x, hx, hx'⟩ := exists_app_eq_zero_of_basicOpen i hV g h1 k d hd
  obtain ⟨n', x', hx1, hx2⟩ := exists_app_eq_zero_of_basicOpen i hV' g' h2 k' d hd
  obtain ⟨p, p', hp⟩ := h.pow (m := n') (n := n)
  obtain ⟨q, hq⟩ := i.app_surjective V hV (r (i.preimage_mono l) p')
  obtain ⟨q', hq'⟩ := i.app_surjective V' hV' (r (i.preimage_mono l') p)
  have hVV : IsAffineOpen (V ⊓ V') := h1 ▸ hV.basicOpen g
  have h3 : i.app (V ⊓ V') (s k q * s k g ^ n + s k' q' * s k' g' ^ n' - 1) = 0 := by
    rw [map_sub, map_add, map_mul, map_mul, map_pow, map_pow, hs, hs, hs, hs, hq, hq', hg, hg', hr,
      hr, hr, hr, map_one, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add, add_comm, hp,
      map_one, sub_self]
  have h4 := hi _ hVV _ _ h3 hd
  have h5 : s k (b - q * x) = s k' (b' + q' * x') := by
    rw [map_sub, map_add, map_mul, map_mul, hx', hx2]
    linear_combination -h4
  obtain ⟨z, hz, hz'⟩ : ∃ z, s l z = b - q * x ∧ s l' z = b' + q' * x' :=
    ⟨(Y.sheaf.objSupIsoProdEqLocus V V').inv ⟨(b - q * x, b' + q' * x'), h5⟩,
      Y.sheaf.objSupIsoProdEqLocus_inv_fst _ _ _, Y.sheaf.objSupIsoProdEqLocus_inv_snd _ _ _⟩
  refine ⟨z, X.sheaf.eq_of_locally_eq₂ (homOfLE (i.preimage_mono l)) (homOfLE (i.preimage_mono l'))
    le_rfl _ _ ?_ ?_⟩
  · refine (hs l z).symm.trans ?_
    rw [hz, map_sub, map_mul, hx, mul_zero, sub_zero, hb]
    rfl
  · refine (hs l' z).symm.trans ?_
    rw [hz', map_add, map_mul, hx1, mul_zero, add_zero, hb']
    rfl

/-- The union of two affine opens is affine if their preimages are the nonvanishing loci of two
functions that generate the unit ideal. -/
theorem isAffineOpen_sup {V V' : Y.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    {f f' : Γ(X, i ⁻¹ᵁ (V ⊔ V'))} (hf : i ⁻¹ᵁ V = X.basicOpen f) (hf' : i ⁻¹ᵁ V' = X.basicOpen f')
    (h : IsCoprime f f') : IsAffineOpen (V ⊔ V') := by
  have hs := app_sup_surjective i hi hV hV' hf hf' h
  obtain ⟨g, rfl⟩ := hs f
  obtain ⟨g', rfl⟩ := hs f'
  obtain ⟨p, p', hp⟩ := h
  obtain ⟨q, rfl⟩ := hs p
  obtain ⟨q', rfl⟩ := hs p'
  let d := q * g + q' * g' - 1
  have hd : i.app _ d = 0 := by
    rw [map_sub, map_add, map_mul, map_mul, hp, map_one, sub_self]
  have h1 {W : Y.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V ⊔ V') :
      Y.presheaf.map (homOfLE hWV).op (d * d) = Y.presheaf.map (homOfLE hWV).op 0 := by
    have h2 : i.app W (Y.presheaf.map (homOfLE hWV).op d) = 0 := by
      rw [app_restrict i hWV, hd, map_zero]
    rw [map_mul, map_zero, hi W hW _ _ h2 h2]
  have hd2 : d * d = 0 := Y.sheaf.eq_of_locally_eq₂ (homOfLE le_sup_left) (homOfLE le_sup_right)
    le_rfl _ _ (h1 hV le_sup_left) (h1 hV' le_sup_right)
  have hu : IsUnit (q * g + q' * g') := by
    convert (IsNilpotent.isUnit_one_add ⟨2, (sq d).trans hd2⟩ : IsUnit (1 + d)) using 1
    ring
  refine isAffineOpen_of_isAffineOpen_basicOpen _ {g, g'}
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_pair.2 ⟨q, q', rfl⟩) hu) ?_
  rintro _ (rfl | rfl)
  · rwa [← preimage_injective i (hf.trans (i.preimage_basicOpen _).symm)]
  · rwa [← preimage_injective i (hf'.trans (i.preimage_basicOpen _).symm)]

end Thickening

open Thickening

/-- Let `i : X ⟶ Y` be a surjective closed immersion whose kernel has square zero on affine opens.
An open of `Y` is affine if its preimage is affine. -/
theorem isAffineOpen_of_isAffineOpen_preimage {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    [Surjective i] (hi : ∀ V : Y.Opens, IsAffineOpen V → ∀ x y : Γ(Y, V), i.app V x = 0 →
      i.app V y = 0 → x * y = 0) {U : Y.Opens} (hU : IsAffineOpen (i ⁻¹ᵁ U)) : IsAffineOpen U := by
  have hmul {f : Γ(X, i ⁻¹ᵁ U)} {V : Y.Opens} (hV : IsAffineOpen V) (hf : i ⁻¹ᵁ V = X.basicOpen f)
      (a : Γ(X, i ⁻¹ᵁ U)) : ∃ W : Y.Opens, IsAffineOpen W ∧ i ⁻¹ᵁ W = X.basicOpen (a * f) := by
    have h1 : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U := hf.trans_le (X.basicOpen_le f)
    obtain ⟨g, hg⟩ := i.app_surjective V hV (X.presheaf.map (homOfLE h1).op a)
    refine ⟨Y.basicOpen g, hV.basicOpen g, ?_⟩
    rw [i.preimage_basicOpen, hg, X.basicOpen_res, X.basicOpen_mul, hf, inf_comm]
  let I : Ideal Γ(X, i ⁻¹ᵁ U) :=
    { carrier := {f | ∃ V : Y.Opens, IsAffineOpen V ∧ i ⁻¹ᵁ V = X.basicOpen f}
      zero_mem' := ⟨⊥, isAffineOpen_bot Y, (X.basicOpen_zero _).symm⟩
      smul_mem' a f := fun ⟨V, hV, hf⟩ => hmul hV hf a
      add_mem' := by
        rintro f f' ⟨V, hV, hf⟩ ⟨V', hV', hf'⟩
        obtain ⟨W, hW, h1⟩ := hmul hV hf (f + f')
        obtain ⟨W', hW', h1'⟩ := hmul hV' hf' (f + f')
        have h2 : i ⁻¹ᵁ (W ⊔ W') = X.basicOpen (f + f') := by
          refine (congrArg₂ (· ⊔ ·) h1 h1').trans ?_
          rw [X.basicOpen_mul, X.basicOpen_mul, ← inf_sup_left]
          exact inf_eq_left.2 (X.basicOpen_add_le f f')
        have h3 : i ⁻¹ᵁ (W ⊔ W') ≤ i ⁻¹ᵁ U := h2.trans_le (X.basicOpen_le _)
        let r : Γ(X, i ⁻¹ᵁ U) →+* Γ(X, i ⁻¹ᵁ (W ⊔ W')) := (X.presheaf.map (homOfLE h3).op).hom
        have hr (x) : X.basicOpen (r x) = i ⁻¹ᵁ (W ⊔ W') ⊓ X.basicOpen x := X.basicOpen_res _ _
        have h4 : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le (f + f'))).op (f + f')) :=
          X.toRingedSpace.isUnit_res_basicOpen _
        have h5 : (X.presheaf.map (homOfLE h2.le).op).hom
            (X.presheaf.map (homOfLE (X.basicOpen_le (f + f'))).op (f + f')) = r (f + f') := by
          change (X.presheaf.map _ ≫ X.presheaf.map _) _ = _
          rw [← Functor.map_comp]
          rfl
        refine ⟨W ⊔ W', isAffineOpen_sup i hi hW hW' (f := r f) (f' := r f') ?_ ?_ ?_, h2⟩
        · rw [hr, h1, h2, X.basicOpen_mul]
        · rw [hr, h1', h2, X.basicOpen_mul]
        · obtain ⟨u, hu⟩ := h5 ▸ h4.map (X.presheaf.map (homOfLE h2.le).op).hom
          refine ⟨↑u⁻¹, ↑u⁻¹, ?_⟩
          rw [← mul_add, ← map_add, ← hu, Units.inv_mul] }
  have hI : I = ⊤ := by
    rw [← I.span_eq, ← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := i x) (U := U) hx
    obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le (V := i ⁻¹ᵁ V) ⟨x, hxV⟩ hx
    obtain ⟨g, hg⟩ := i.app_surjective V hV (X.presheaf.map (homOfLE (i.preimage_mono hVU)).op f)
    refine Opens.mem_iSup.2 ⟨⟨f, Y.basicOpen g, hV.basicOpen g, ?_⟩, hxf⟩
    rw [i.preimage_basicOpen, hg, X.basicOpen_res]
    exact inf_eq_right.2 hf
  obtain ⟨V, hV, h1⟩ : (1 : Γ(X, i ⁻¹ᵁ U)) ∈ I := hI ▸ Submodule.mem_top
  rwa [← preimage_injective i (h1.trans X.basicOpen_one)]

end AlgebraicGeometry
