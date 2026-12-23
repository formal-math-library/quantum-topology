import Canon.Lemmas.Skein.BigonIso
import Canon.Other.Proofs.Lemmas.Skein.Bigon.CanonicalBasis
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.InjectiveValues
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.LeftEnds
import Canon.Skein.BigonGenerator

/-!
# The generators of the stated skein algebra of the bigon

The bigon is a disc with two boundary edges. For two states `ν`, `μ` the stated skein algebra of the
bigon has the element given by one arc from the left edge to the right edge, with the state `ν` on
the left and the state `μ` on the right. The library has two models of this algebra. In the first
one the bigon is the closed disc without two boundary points, and the element is
`Canon.Skein.BigonSkeinAlgebra.arc`. In the second one it is the strip `[0, 1] × ℝ`, and the element
is `Skein.Bigon.alpha`.

Both algebras are the quantum coordinate ring of `SL(2)`, with the four arcs as its generators. So
there is exactly one isomorphism that carries the arcs of the first model to the arcs of the second
one with the same states. It carries all families of parallel arcs to such families as well.

## Main definitions

* `Published.Links.BigonArc.coordinateEquiv`: the two presentations of the quantum coordinate ring.
* `Published.Links.BigonArc.surfaceHomeomorph`: the two models of the bigon.

## Main results

* `Published.Links.BigonArc.existsUnique_algEquiv`: the isomorphism of the two algebras.
* `Published.Links.BigonArc.algEquiv_parallelArcs`: its values at parallel arcs.
* `Published.Links.BigonArc.surfaceHomeomorph_arc`: the arcs run over the same segment of the strip.
-/

open QuantumGroup Skein Skein.Bigon

open Canon.Skein (BigonSkeinAlgebra)

noncomputable section

namespace Published.Links.BigonArc

variable {R : Type*} [CommRing R]

/-! ### Two presentations of the quantum coordinate ring -/

/-- The map from `Canon.CoordinateSL2` to `QuantumGroup.OqSL2` that sends each of the four
generators to the generator with the same name. -/
def ofCoordinate (q : Rˣ) : Canon.CoordinateSL2 q →ₐ[R] OqSL2 R q :=
  Canon.CoordinateSL2.lift OqSL2.a OqSL2.b OqSL2.c OqSL2.d fun x y h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact OqSL2.c_mul_a
    · exact OqSL2.d_mul_b
    · exact OqSL2.b_mul_a
    · exact OqSL2.d_mul_c
    · exact OqSL2.b_mul_c.symm
    · exact sub_eq_iff_eq_add.1 OqSL2.a_mul_d_sub
    · rw [OqSL2.b_mul_c]
      exact sub_eq_iff_eq_add.1 OqSL2.d_mul_a_sub

open Canon.CoordinateSL2 (Entry gen Rel) in
/-- The map from `QuantumGroup.OqSL2` to `Canon.CoordinateSL2` that sends each of the four
generators to the generator with the same name. -/
def toCoordinate (q : Rˣ) : OqSL2 R q →ₐ[R] Canon.CoordinateSL2 q :=
  OqSL2.lift q (gen .a) (gen .b) (gen .c) (gen .d) (Canon.CoordinateSL2.eq_of_rel .c_a)
    (Canon.CoordinateSL2.eq_of_rel .d_b) (Canon.CoordinateSL2.eq_of_rel .b_a)
    (Canon.CoordinateSL2.eq_of_rel .d_c) (Canon.CoordinateSL2.eq_of_rel .c_b).symm
    (sub_eq_iff_eq_add.2 (Canon.CoordinateSL2.eq_of_rel .a_d))
    (sub_eq_iff_eq_add.2 ((Canon.CoordinateSL2.eq_of_rel .d_a).trans (by
      rw [Canon.CoordinateSL2.eq_of_rel (q := q) .c_b]
      rfl)))

/-- The two presentations of `O_q(SL(2))` by generators and relations, `Canon.CoordinateSL2` and
`QuantumGroup.OqSL2`, give isomorphic algebras, with the same four generators. -/
def coordinateEquiv (q : Rˣ) : Canon.CoordinateSL2 q ≃ₐ[R] OqSL2 R q :=
  AlgEquiv.ofAlgHom (ofCoordinate q) (toCoordinate q)
    (OqSL2.algHom_ext (by simp [toCoordinate, ofCoordinate, Canon.CoordinateSL2.values])
      (by simp [toCoordinate, ofCoordinate, Canon.CoordinateSL2.values])
      (by simp [toCoordinate, ofCoordinate, Canon.CoordinateSL2.values])
      (by simp [toCoordinate, ofCoordinate, Canon.CoordinateSL2.values]))
    (Canon.CoordinateSL2.algHom_ext fun x => by
      obtain rfl | rfl | rfl | rfl := x.eq_or <;>
        simp [toCoordinate, ofCoordinate, Canon.CoordinateSL2.values])

/-! ### The isomorphism of the two stated skein algebras -/

/-- The element `Skein.Bigon.alpha` is the element `Skein.Bigon.arcs` of a family of one arc. -/
theorem alpha_eq_arcs (r : Rˣ) (ν μ : ℤˣ) : alpha R r ν μ = arcs R r ![ν] ![μ] := by
  have h : alpha.tangle ν μ = arcs.tangle 1 ![ν] ![μ] := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [arcs_tangle_one_bands]
      ext q
      simp [alpha.tangle, alpha.band]
    · rw [arcs_tangle_one_ends ![ν] ![μ] (alpha.ends ν μ) fun l q => by simp [alpha.ends]]
      rfl
  rw [alpha, h, arcs]

/-- Two homomorphisms from the stated skein algebra of the bigon that agree on the arcs are
equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A] {r : Rˣ}
    {f g : BigonSkeinAlgebra r →ₐ[R] A}
    (h : ∀ ν μ, f (BigonSkeinAlgebra.arc r ν μ) = g (BigonSkeinAlgebra.arc r ν μ)) : f = g := by
  have key : f.comp (BigonSkeinAlgebra.fromEntries r) =
      g.comp (BigonSkeinAlgebra.fromEntries r) := by
    refine Canon.CoordinateSL2.algHom_ext fun x => ?_
    obtain ⟨ν, μ, hx⟩ : ∃ ν μ, Canon.CoordinateSL2.gen x =
        BigonSkeinAlgebra.standardEntry (r ^ 4) ν μ := by
      obtain rfl | rfl | rfl | rfl := x.eq_or
      · exact ⟨1, 1, rfl⟩
      · exact ⟨1, -1, rfl⟩
      · exact ⟨-1, 1, rfl⟩
      · exact ⟨-1, -1, rfl⟩
    rw [hx, AlgHom.comp_apply, AlgHom.comp_apply, BigonSkeinAlgebra.fromEntries_standardEntry, h]
  ext x
  obtain ⟨y, rfl⟩ := BigonSkeinAlgebra.surjective_fromEntries x
  exact DFunLike.congr_fun key y

/-- **The generators of the stated skein algebra of the bigon agree.** There is exactly one
isomorphism from the stated skein algebra of the bigon with the elements
`Canon.Skein.BigonSkeinAlgebra.arc` to the one with the elements `Skein.Bigon.alpha` that carries
the arc with the state `ν` on the left and the state `μ` on the right to the arc with the same
states. -/
theorem existsUnique_algEquiv (r : Rˣ) :
    ∃! Φ : BigonSkeinAlgebra r ≃ₐ[R] StatedSkein orientation R r,
      ∀ ν μ, Φ (BigonSkeinAlgebra.arc r ν μ) = alpha R r ν μ := by
  obtain ⟨φ, hφ⟩ := BigonSkeinAlgebra.exists_standardEquiv
    ⟨BigonSkeinAlgebra.injective_fromEntries r, BigonSkeinAlgebra.surjective_fromEntries⟩
  obtain ⟨ψ, ha, hb, hc, hd⟩ := exists_algEquiv_oqSL2 R r
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have key : ∀ ν μ, ((φ.trans (coordinateEquiv (r ^ 4))).trans ψ.symm)
      (BigonSkeinAlgebra.arc r ν μ) = alpha R r ν μ := fun ν μ => by
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply, hφ, alpha_eq_arcs]
    obtain rfl | rfl := Int.units_eq_one_or ν <;> obtain rfl | rfl := Int.units_eq_one_or μ <;>
      simp only [BigonSkeinAlgebra.standardEntry, if_pos, if_neg hne, ha, hb, hc, hd] <;>
      exact Canon.CoordinateSL2.lift_gen ..
  refine ⟨_, key, fun Φ hΦ => ?_⟩
  have h : Φ.toAlgHom = ((φ.trans (coordinateEquiv (r ^ 4))).trans ψ.symm).toAlgHom :=
    algHom_ext fun ν μ => (hΦ ν μ).trans (key ν μ).symm
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

/-- The isomorphism of `existsUnique_algEquiv` carries parallel arcs with states at their ends to
parallel arcs with the same states. -/
theorem algEquiv_parallelArcs {r : Rˣ} (Φ : BigonSkeinAlgebra r ≃ₐ[R] StatedSkein orientation R r)
    (hΦ : ∀ ν μ, Φ (BigonSkeinAlgebra.arc r ν μ) = alpha R r ν μ) {n : ℕ} (η μ : Fin n → ℤˣ) :
    Φ (BigonSkeinAlgebra.parallelArcs r η μ) = arcs R r η μ := by
  induction n with
  | zero =>
    rw [BigonSkeinAlgebra.parallelArcs_zero, map_one, arcs, arcs_zero]
    exact StatedSkein.one_def ..
  | succ n ih =>
    have h : arcs R r η μ = arcs R r ![η (Fin.last n)] ![μ (Fin.last n)] *
        arcs R r (Fin.init η) (Fin.init μ) := mk_arcs_one_succ R r η μ
    rw [h, ← ih, ← alpha_eq_arcs, ← hΦ, ← map_mul, ← BigonSkeinAlgebra.parallelArcs_snoc,
      Fin.snoc_init_self, Fin.snoc_init_self]

/-! ### The arcs in the two models of the surface -/

open Set Canon.Skein.Bigon in
/-- The two models of the bigon: the closed disc without two boundary points is the strip. -/
def surfaceHomeomorph : Canon.Skein.bigon.punctured ≃ₜ Icc (0 : ℝ) 1 × ℝ where
  toFun p := (⟨(stripInv p).1, stripInv_mem p⟩, (stripInv p).2)
  invFun q := stripPoint q.1 q.2
  left_inv := stripPoint_stripInv
  right_inv q := by
    simp only [stripInv_stripPoint q.1.2]
  continuous_toFun :=
    ((continuous_fst.comp continuous_stripInv).subtype_mk _).prodMk
      (continuous_snd.comp continuous_stripInv)
  continuous_invFun := by
    have h : Continuous fun q : Icc (0 : ℝ) 1 × ℝ => stripPlane q.1 q.2 :=
      Canon.continuous_planePoint
        (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const).mul (contDiff_stripScale.continuous.comp continuous_snd))
        (continuous_snd.mul (contDiff_stripScale.continuous.comp continuous_snd))
    exact (Canon.SmoothDisc.continuous_clamp.comp h).subtype_mk _

open Set Canon.Skein.Bigon in
/-- **The arcs agree as curves.** The element `Canon.Skein.BigonSkeinAlgebra.arc` is the class of a
tangle of one arc. In the strip its point at the time `t` lies over `(t, 0)`, so the arc runs over
the segment `[0, 1] × {0}` from the left edge to the right edge, as the arc of `Skein.Bigon.alpha`
does. -/
theorem surfaceHomeomorph_arc (ν μ : ℤˣ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    surfaceHomeomorph
      ((parallelTangle (fun _ : Fin 1 => ν) fun _ => μ).arc (0 : Fin 1) t).proj.1 =
        (⟨t, ht⟩, 0) := by
  have h : ((parallelTangle (fun _ : Fin 1 => ν) fun _ => μ).arc (0 : Fin 1) t).proj.1 =
      stripPoint t 0 := by
    refine Subtype.ext ?_
    show chordPoint (arcPos 1 0) t = Canon.SmoothDisc.clamp (stripPlane t 0)
    rw [show arcPos 1 0 = 0 by norm_num [arcPos]]
    simp [chordPoint, stripPlane, halfWidth, stripScale]
  rw [h]
  exact surfaceHomeomorph.right_inv (⟨t, ht⟩, 0)

end Published.Links.BigonArc
