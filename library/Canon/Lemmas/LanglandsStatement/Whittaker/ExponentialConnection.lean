import Canon.LanglandsStatement.ExponentialCrystal
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ReplacementTwist
import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalCycles

/-!
# The exponential connection on the line

The free module of rank one on the line with the connection `d + dt`, whose transport along a map
of points is the exponential of the displacement.  In the crystal of this connection the section
of the generator is a frame at every point, and the transition along a map of points carries it to
the frame times any cycle over the exponential of the displacement, up to boundaries.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.exponentialConnection k`: the module with connection;
* `DerivedGeometry.DeRhamLine.pushLin_exponentialGen`: the transport of the generator;
* `DerivedGeometry.DeRhamLine.exponentialFrame z`: the frame at a point, with
  `DerivedGeometry.DeRhamLine.isFrame_exponentialFrame`;
* `DerivedGeometry.DeRhamLine.single_exponentialFrame_sub_mem_boundaries`: the transitions.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry.DeRhamLine

section CommRing

variable (k : Type u) [CommRing k]

/-- The trivial line bundle on the line with the connection `d + dt`: the generator is fixed by
the connection. -/
def exponentialConnection : ConnectionModule (lineDerivation k) where
  toSemifree := (ConnectionModule.unit (lineDerivation k)).toSemifree
  del := (ConnectionModule.unit (lineDerivation k)).del + AddMonoidHom.id _
  del_mem hu := add_mem ((ConnectionModule.unit (lineDerivation k)).del_mem hu) hu
  del_smul r u := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.id_apply, smul_add]
    rw [(ConnectionModule.unit (lineDerivation k)).del_smul r u, add_assoc]
  del_d u := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.id_apply]
    rw [(ConnectionModule.unit (lineDerivation k)).del_d u, map_add]

/-- The generator of the exponential connection. -/
def exponentialIndex : (exponentialConnection k).toSemifree.basis :=
  PUnit.unit

/-- The generator of the base change of the exponential connection. -/
def exponentialGen (B : Type u) [CommRing B] [Algebra k B] :
    (exponentialConnection k).toSemifree.basis →₀ B :=
  Finsupp.single (exponentialIndex k) 1

variable {k} {B : Type u} [CommRing B] [Algebra k B]

/-- The connection fixes the generator. -/
theorem delLin_exponentialGen :
    delLin (exponentialConnection k) (exponentialGen k (MvPolynomial (Fin 1) k)) =
      exponentialGen k (MvPolynomial (Fin 1) k) := by
  refine (congrArg (· + _) ((Finsupp.mapRange_single (hf := map_zero _)).trans ?_)).trans
    (zero_add _)
  refine (congrArg (Finsupp.single _) ?_).trans (Finsupp.single_zero _)
  exact (lineDerivation k).map_one

/-- The generator has degree zero. -/
theorem exponentialGen_mem (b : B) :
    exponentialGen k B ∈ (fibreAt (exponentialConnection k) b).toDGModule.deg 0 :=
  ((fibreAt (exponentialConnection k) b).gen (exponentialIndex k)).mem

/-- The differential of a base change of the exponential connection vanishes. -/
theorem d_fibreAt_exponential (b : B)
    (x : (exponentialConnection k).toSemifree.basis →₀ B) :
    (fibreAt (exponentialConnection k) b).toDGModule.d x = 0 := by
  show diffAt (exponentialConnection k) b x = 0
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single i c =>
    refine (SemifreeModule.extendD_single ..).trans ?_
    refine (congrArg₂ (· + ·) (Finsupp.single_zero _) ?_).trans (add_zero (0 : _ →₀ B))
    exact Finsupp.ext fun _ =>
      (congrArg (_ * ·) (map_zero (coordHom b).toAlgHom)).trans (mul_zero _)

variable [Algebra ℚ B] {b e : B}

/-- The Taylor series of the generator is the exponential. -/
theorem transportGen_exponentialGen (he : IsNilpotent e) :
    transportGen (exponentialConnection k) b e (exponentialGen k (MvPolynomial (Fin 1) k)) =
      IsNilpotent.exp e • exponentialGen k B := by
  obtain ⟨n, hn⟩ := he
  have hpow : ∀ i : ℕ, (delLin (exponentialConnection k) ^ i)
      (exponentialGen k (MvPolynomial (Fin 1) k)) = exponentialGen k (MvPolynomial (Fin 1) k) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, Module.End.mul_apply, delLin_exponentialGen, ih]
  rw [transportGen, taylor_apply _ hn, IsNilpotent.exp_eq_sum hn, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpow, Algebra.smul_def ((i.factorial : ℚ)⁻¹)]
  refine congrArg₂ (· • ·) rfl ?_
  refine (Finsupp.mapRange_single (hf := map_zero _)).trans ?_
  exact congrArg (Finsupp.single _) (map_one (MvPolynomial.aeval fun _ : Fin 1 => b))

/-- The map of base changes multiplies the generator by the exponential. -/
theorem pushLin_exponentialGen {A : Type u} [CommRing A] [Algebra k A] (f : A →ₐ[k] B)
    (he : IsNilpotent e) :
    pushLin (exponentialConnection k) f b e (exponentialGen k A) =
      IsNilpotent.exp e • exponentialGen k B := by
  refine (pushLin_single (exponentialConnection k) (exponentialIndex k) 1).trans ?_
  rw [map_one, one_smul]
  exact transportGen_exponentialGen he

end CommRing

variable {k : Type u} [Field k] [CharZero k]

/-- The frame at a point: the section of the generator in the crystal of the exponential
connection. -/
def exponentialFrame (z : LinePoint k) (a : Fin 1) :
    (crystalModule (exponentialConnection k) z a).toDGModule.cycles 0 :=
  ⟨crystalSec (exponentialConnection k) z a (exponentialGen k z.alg),
    (crystalResolution (exponentialConnection k) z a).sec_mem (exponentialGen_mem z.pt),
    d_crystalSec (exponentialConnection k) (d_fibreAt_exponential z.pt _)⟩

/-- The frame lies over the generator. -/
theorem map_exponentialFrame (z : LinePoint k) (a : Fin 1) :
    (crystalResolution (exponentialConnection k) z a).map.toLinearMap (exponentialFrame z a).1 =
      exponentialGen k z.alg :=
  (crystalResolution (exponentialConnection k) z a).map_sec _

/-- A multiple of the frame lies over the multiple of the generator by the image of the scalar. -/
theorem map_smul_exponentialFrame (z : LinePoint k) (a : Fin 1)
    (r : (semifreeResolution (CommDGAlgCat.ofAlgebra k z.alg)).obj.carrier) :
    (crystalResolution (exponentialConnection k) z a).map.toLinearMap
        (r • (exponentialFrame z a).1) =
      Finsupp.single (exponentialIndex k)
        ((resolutionProj (CommDGAlgCat.ofAlgebra k z.alg)).hom.toAlgHom r : z.alg) := by
  refine ((crystalResolution (exponentialConnection k) z a).map.toLinearMap.map_smul r _).trans ?_
  refine (congrArg (r • ·) (map_exponentialFrame z a)).trans ?_
  show ((resolutionProj (CommDGAlgCat.ofAlgebra k z.alg)).hom.toAlgHom r : z.alg) •
    exponentialGen k z.alg = _
  exact (Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single _) (mul_one _))

/-- **The section of the generator is a frame.** -/
theorem isFrame_exponentialFrame (z : LinePoint k) (a : Fin 1) :
    LanglandsStatement.IsFrame (R := semifreeResolution (CommDGAlgCat.ofAlgebra k z.alg))
      (crystalModule (exponentialConnection k) z a).toDGModule (exponentialFrame z a) := by
  intro n
  constructor
  · intro x hx
    let y : (exponentialConnection k).toSemifree.basis →₀ z.alg :=
      (crystalResolution (exponentialConnection k) z a).map.toLinearMap x
    have hy : y ∈ (fibreAt (exponentialConnection k) z.pt).toDGModule.deg n :=
      (crystalResolution (exponentialConnection k) z a).map.map_mem hx.1
    have hc : (y (exponentialIndex k) : z.alg) ∈ (CommDGAlgCat.ofAlgebra k z.alg).obj.deg n :=
      (congrArg (fun m =>
        (y (exponentialIndex k) : z.alg) ∈ (CommDGAlgCat.ofAlgebra k z.alg).obj.deg m)
        (sub_zero n)).mp (hy (exponentialIndex k))
    obtain ⟨r, hr, hρr⟩ := exists_resolutionProj_eq z.alg n _ hc
    obtain ⟨c, hc', hρc, hdc⟩ := exists_resolutionProj_primitive z.alg n
      ((semifreeResolution (CommDGAlgCat.ofAlgebra k z.alg)).obj.d r)
      ((semifreeResolution (CommDGAlgCat.ofAlgebra k z.alg)).obj.d_mem hr)
      (((resolutionProj (CommDGAlgCat.ofAlgebra k z.alg)).hom.map_d r).trans rfl)
      ((semifreeResolution (CommDGAlgCat.ofAlgebra k z.alg)).obj.d_d r)
    refine ⟨r - c, sub_mem hr hc', by rw [map_sub, hdc, sub_self], ?_⟩
    have hdeg : (r - c) • (exponentialFrame z a).1 ∈
        (crystalModule (exponentialConnection k) z a).toDGModule.deg n := by
      simpa using (crystalModule (exponentialConnection k) z a).toDGModule.smul_mem (sub_mem hr hc')
        (exponentialFrame z a).2.1
    have hd : (crystalModule (exponentialConnection k) z a).toDGModule.d
        ((r - c) • (exponentialFrame z a).1) = 0 := by
      rw [(crystalModule (exponentialConnection k) z a).toDGModule.d_smul _ (sub_mem hr hc'),
        map_sub, hdc, sub_self,
        zero_smul, zero_add, (exponentialFrame z a).2.2, smul_zero, smul_zero]
    obtain ⟨v, hv, hdv⟩ := exists_boundary_crystal hdeg hx.1 hd hx.2 (by
      refine (map_smul_exponentialFrame z a (r - c)).trans ?_
      rw [map_sub, hρc, sub_zero, hρr]
      refine Finsupp.ext fun i => ?_
      obtain rfl : i = exponentialIndex k := Subsingleton.elim (α := PUnit.{u + 1}) _ _
      exact Finsupp.single_eq_same)
    exact ⟨v, hv, hdv⟩
  · rintro r hr hdr ⟨v, hv, hdv⟩
    have hρ : ((resolutionProj (CommDGAlgCat.ofAlgebra k z.alg)).hom.toAlgHom r : z.alg) = 0 := by
      refine Finsupp.single_eq_zero.1 ((map_smul_exponentialFrame z a r).symm.trans ?_)
      rw [← hdv, (crystalResolution (exponentialConnection k) z a).map.map_d]
      exact d_fibreAt_exponential z.pt _
    obtain ⟨c, hc, -, hdc⟩ := exists_resolutionProj_primitive z.alg (n + 1) r
      ((add_sub_cancel_right n 1).symm ▸ hr) hρ hdr
    exact ⟨c, hc, hdc⟩

variable {z w : LinePoint k} (f : z ⟶ w)

/-- The transition of the crystal sends the frame to the section of its transport. -/
theorem single_exponentialFrame (a : Fin 1) :
    (((crystalFunctor (exponentialConnection k)).map f).hom.maps a).single a 0
        (exponentialFrame z a).1
        (exponentialFrame z a).2.1 =
      crystalSec (exponentialConnection k) w a
        (IsNilpotent.exp (displacement f) • exponentialGen k w.alg) := by
  rw [← pushLin_exponentialGen (b := w.pt) f.toAlgHom (isNilpotent_displacement f)]
  refine Eq.trans ?_ (crystalFunctor_map_sec f a
    (fun _ => (⟨0, exponentialGen k z.alg, exponentialGen_mem z.pt⟩ :
      (fibreAt (exponentialConnection k) z.pt).toDGModule.Homog)) (d_fibreAt_exponential _ _))
  refine congrArg (((crystalFunctor (exponentialConnection k)).map f).hom.maps a).toFun
    (funext fun b => ?_)
  rw [Subsingleton.elim (α := Fin 1) b a]
  exact Function.update_self _ _ _

/-- **The frames correspond up to the exponential of the displacement.** -/
theorem single_exponentialFrame_sub_mem_boundaries (a : Fin 1)
    {c : (semifreeResolution (CommDGAlgCat.ofAlgebra k w.alg)).obj.carrier}
    (hc : c ∈ (semifreeResolution (CommDGAlgCat.ofAlgebra k w.alg)).obj.deg 0)
    (hdc : (semifreeResolution (CommDGAlgCat.ofAlgebra k w.alg)).obj.d c = 0)
    (hρ : ((resolutionProj (CommDGAlgCat.ofAlgebra k w.alg)).hom.toAlgHom c : w.alg) =
      IsNilpotent.exp (displacement f)) :
    (show (crystalModule (exponentialConnection k) w a).toDGModule.carrier from
      (((crystalFunctor (exponentialConnection k)).map f).hom.maps a).single a 0
        (exponentialFrame z a).1
        (exponentialFrame z a).2.1) - c • (exponentialFrame w a).1 ∈
      (crystalModule (exponentialConnection k) w a).toDGModule.boundaries 0 := by
  rw [single_exponentialFrame]
  have hmem : IsNilpotent.exp (displacement f) • exponentialGen k w.alg ∈
      (fibreAt (exponentialConnection k) w.pt).toDGModule.deg 0 := by
    rw [← zero_add (0 : ℤ)]
    exact (fibreAt (exponentialConnection k) w.pt).toDGModule.smul_mem
      (CommDGAlgCat.mem_degreeZeroDeg_zero _) (exponentialGen_mem w.pt)
  have hd : (crystalModule (exponentialConnection k) w a).toDGModule.d
      (c • (exponentialFrame w a).1) = 0 := by
    rw [(crystalModule (exponentialConnection k) w a).toDGModule.d_smul _ hc, hdc, zero_smul,
      zero_add,
      (exponentialFrame w a).2.2, smul_zero, smul_zero]
  obtain ⟨v, hv, hdv⟩ := exists_boundary_crystal
    ((crystalResolution (exponentialConnection k) w a).sec_mem hmem)
    (y := c • (exponentialFrame w a).1)
    (by
      simpa using (crystalModule (exponentialConnection k) w a).toDGModule.smul_mem hc
        (exponentialFrame w a).2.1)
    (d_crystalSec (exponentialConnection k) (d_fibreAt_exponential _ _)) hd (by
      refine ((crystalResolution (exponentialConnection k) w a).map_sec _).trans
        (Eq.trans ?_ (map_smul_exponentialFrame w a c).symm)
      refine (Finsupp.smul_single _ _ _).trans (congrArg (Finsupp.single _) ?_)
      exact (mul_one _).trans hρ.symm)
  exact ⟨v, hv, hdv⟩

end DerivedGeometry.DeRhamLine
