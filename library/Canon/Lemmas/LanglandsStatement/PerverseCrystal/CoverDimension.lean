import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleCover
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.SatakeTheory.Values.FiniteFibreDimension
import Canon.Lemmas.StatementNotions.GenusOne.FlatHeight
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# The dimension of charts of a prestack with an étale cover

On a prestack with an étale cover by a point that is étale over an affine space of dimension `n`
the smooth quasi-finite charts have dimension at most `n`.

## Main results

* `LanglandsStatement.finite_rationalFibres_of_etale`: rational points under étale maps;
* `LanglandsStatement.ringKrullDim_le_of_isEtaleCover`: the dimension of quasi-finite points;
* `LanglandsStatement.dimension_le_of_isEtaleCover`: that of smooth charts.
-/

universe u

open CategoryTheory Simplicial

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k]

/-- **Étale maps have finite rational fibres.** -/
theorem finite_rationalFibres_of_etale {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {f : A →ₐ[k] B} (hf : f.toRingHom.Etale) (g : A →ₐ[k] k) :
    {x | AlgHom.comp x f = g}.Finite := by
  let := f.toRingHom.toAlgebra
  have : Algebra.Etale A B := hf
  refine .of_injOn (f := RingHom.ker) (t := (RingHom.ker g).primesOver B)
    (fun x hx => ⟨RingHom.ker_isPrime x, ⟨congrArg RingHom.ker (Eq.symm hx)⟩⟩)
    (fun x _ y _ h => AlgHom.ext fun b => ?_) (Algebra.QuasiFinite.finite_primesOver _)
  have hb : b - algebraMap k B (x b) ∈ RingHom.ker x := by simp [RingHom.mem_ker]
  rw [show RingHom.ker x = RingHom.ker y from h, RingHom.mem_ker, map_sub, AlgHom.commutes,
    sub_eq_zero] at hb
  exact hb.symm

variable [IsAlgClosed k] {Y : ClassicalPrestack k} {n : ℕ} {a : Y.obj}
  {f : MvPolynomial (Fin n) k →ₐ[k] Y.p.obj a} (hf : f.Etale) (ha : Y.IsEtaleCover a)

include hf ha

/-- **The dimension of a point with finite rational fibres** is at most that of an étale cover. -/
theorem ringKrullDim_le_of_isEtaleCover {c : Y.obj} [Algebra.FiniteType k (Y.p.obj c)]
    (hc : HasFiniteRationalFibres Y c) : ringKrullDim (Y.p.obj c) ≤ n := by
  obtain ⟨z, i, j, -, hj, hs⟩ := ha c
  have hz : Algebra.FiniteType k (Y.p.obj z) := by
    have h := (RingHom.FiniteType.of_finitePresentation hj.finitePresentation).comp
      (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType k (Y.p.obj c)))
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at h
    exact RingHom.finiteType_algebraMap.1 h
  -- the fibre product has the dimension of the point, and finite rational fibres over affine space
  have hle : ringKrullDim (Y.p.obj c) ≤ ringKrullDim (Y.p.obj z) := by
    let := (Y.p.map j).hom.toRingHom.toAlgebra
    have : Algebra.Etale (Y.p.obj c) (Y.p.obj z) := hj
    have : IsNoetherianRing (Y.p.obj c) := Algebra.FiniteType.isNoetherianRing k _
    rw [ringKrullDim_le_iff_isMaximal_height_le]
    intro M hM
    obtain ⟨q, hq⟩ := hs ⟨M, hM.isPrime⟩
    rw [show M = q.asIdeal.comap _ from congrArg PrimeSpectrum.asIdeal hq.symm]
    exact (WithBot.coe_le_coe.2 (q.asIdeal.height_comap_le_of_hasGoingDown (A := Y.p.obj c))).trans
      (Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top)
  refine hle.trans ((SatakeTheory.ringKrullDim_le_of_finite_rationalFibres
    ((Y.p.map i).hom.comp f) fun g => ?_).trans ?_)
  · refine Set.Finite.to_subtype (.of_finite_fibers (fun x => AlgHom.comp x (Y.p.map i).hom)
      ((finite_rationalFibres_of_etale hf g).subset (Set.image_subset_iff.2 fun _ hx => hx))
        fun y _ => ?_)
    refine .subset (.of_finite_fibers (s := {x | x.comp (Y.p.map i).hom = y})
      (fun x => x.comp (Y.p.map j).hom) ?_ fun t _ =>
        (finite_rationalFibres_of_etale hj t).subset Set.inter_subset_right) Set.inter_subset_right
    obtain ⟨b, m, hm⟩ := Y.exists_lift a (S := CommAlgCat.of k k) (CommAlgCat.ofHom y)
    let e : Y.p.obj b ≅ CommAlgCat.of k k :=
      eqToIso (IsHomLift.codomain_eq Y.p (CommAlgCat.ofHom y) m)
    have hm : Y.p.map m ≫ e.hom = CommAlgCat.ofHom y := by
      rw [IsHomLift.fac' Y.p (CommAlgCat.ofHom y) m]
      simp [e]
    have := hc b ⟨e⟩
    refine (Set.finite_range fun s : {s : Y.p.obj c ⟶ Y.p.obj b // ∃ φ : c ⟶ b, Y.p.map φ = s} =>
      (s.1 ≫ e.hom).hom).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Y.existsUnique_factor i m (CommAlgCat.ofHom x ≫ e.inv) (by
      rw [← Category.assoc, Iso.comp_inv_eq, hm]
      exact CommAlgCat.hom_ext hx)
    refine ⟨⟨_, j ≫ χ, rfl⟩, ?_⟩
    dsimp only
    rw [Y.p.map_comp, hχ, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
    rfl
  · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      Nat.card_fin]

/-- **Smooth quasi-finite charts** have at most the dimension of an étale cover. -/
theorem dimension_le_of_isEtaleCover [CharZero k] {d : ℕ}
    {y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌} (hy : IsSmoothQuasiFiniteChart Y d y) :
    d ≤ n := by
  have := hy.1.isDomain
  have := hy.1.smooth
  let A := (Prestack.dgPoints.algebra Y.deRham).app _ y
  let e : (algebraOf A).1.zeroHomology ≃ₐ[k] Y.p.obj (deRhamPointObject Y y) :=
    (((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero _)).trans
      (AlgEquiv.quotientBot k _)).symm.trans (reducedPiZeroEquiv A)).trans
        (CommAlgCat.algEquivOfIso (eqToIso
          (((congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) y.1.1.2).trans
            (congrArg (fun A => ((animatedAlgebras.reducedPiZero k).app _ A).obj 0) y.2)).symm)))
  have : Algebra.FiniteType k (Y.p.obj (deRhamPointObject Y y)) := .equiv inferInstance e
  have h := ringKrullDim_le_of_isEtaleCover hf ha hy.2
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hy.1.dimension] at h
  exact_mod_cast h

end LanglandsStatement
