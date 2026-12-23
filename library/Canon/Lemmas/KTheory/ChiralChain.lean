import Canon.Lemmas.BandInsulator.ClassGroups
import Canon.Lemmas.BandInsulator.SymmorphicBundles
import Canon.Lemmas.FreeFermion.Table

/-!
# Graded twisted bundles with a chiral symmetry

An odd linear element that fixes all points of the space and has a central lift of square `-1`
gives every graded twisted bundle an odd automorphism. So all graded bundles over the momenta of a
crystal of class AIII have class zero, although Karoubi's group of a chain of this class is that of
the integers.

## Main results

* `KTheory.GradedTwistedBundle.hasOddInvolution_of_central`: the odd automorphism.
* `AltlandZirnbauer.LatticeSymmetry.subsingleton_moduleClasses_AIII`: graded bundles of class AIII.
* `AltlandZirnbauer.LatticeSymmetry.karoubiK_line_AIII`: Karoubi's group of the chain.
-/

noncomputable section

open Bundle AltlandZirnbauer

namespace KTheory

variable {τ : EquivariantTwist}

/-- **A central odd element gives odd automorphisms** if it acts linearly and its square is `-1`:
its action. -/
theorem GradedTwistedBundle.hasOddInvolution_of_central
    (P : GradedTwistedBundle τ (.trivial τ)) {s : τ.extension.carrier}
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom s) = 1)
    (hx : ∀ x, x = τ.liftAct s x) (hc : τ.paritySign (τ.extension.ext.rightHom s) = -1)
    (hs : ∀ e, e * s = s * e) (hs₂ : s * s = τ.extension.ext.inl (-1)) : P.HasOddInvolution := by
  obtain ⟨E, η, M, hM⟩ := P
  have h1 : ∀ x, x = τ.liftAct 1 x := fun x => by
    simp [EquivariantTwist.liftAct, τ.act_one]
  have hx' : ∀ x, x = τ.liftAct s⁻¹ x := fun x => by
    conv_rhs => rw [hx x, ← τ.liftAct_mul, inv_mul_cancel, ← h1]
  let T : ∀ x, E.bundle.E x ≃ₗ[ℂ] E.bundle.E x := fun x =>
    { toFun := E.op s (hx x)
      map_add' := map_add _
      map_smul' := fun c v => ((E.op s (hx x)).map_smulₛₗ c v).trans
        (congrArg (· • _) (by simp [signConj, hφ]))
      invFun := E.op s⁻¹ (hx' x)
      left_inv := fun v => (E.op_mul s⁻¹ s (hx x) (hx' x) (inv_mul_cancel s ▸ h1 x) v).symm.trans
        ((op_eq_of_eq E (inv_mul_cancel s) _ (h1 x) v).trans (op_one E (h1 x) v))
      right_inv := fun v => (E.op_mul s s⁻¹ (hx' x) (hx x) (mul_inv_cancel s ▸ h1 x) v).symm.trans
        ((op_eq_of_eq E (mul_inv_cancel s) _ (h1 x) v).trans (op_one E (h1 x) v)) }
  refine hasOddInvolution_iff_commute.2 ⟨T,
    (E.continuous_op s).congr fun p => (op_mk_eq E s (hx p.proj) p.snd).symm,
    (E.continuous_op s⁻¹).congr fun p => (op_mk_eq E s⁻¹ (hx' p.proj) p.snd).symm,
    fun x v => ?_, fun x v => (η.op_toFun s (hx x) v).trans (by rw [hc]; simp [T]),
    fun e {x y} h v => ?_⟩
  · have h : x = τ.liftAct (s * s) x := by rw [τ.liftAct_mul, ← hx, ← hx]
    exact (E.op_mul s s (hx x) (hx x) h v).symm.trans ((op_eq_of_eq E hs₂ h (hs₂ ▸ h) v).trans
      ((E.op_inl (-1) (hs₂ ▸ h) v).trans (by simp)))
  · have k : y = τ.liftAct (e * s) x := h.trans
      ((congrArg _ (hx x)).trans (τ.liftAct_mul e s x).symm)
    exact (E.op_mul e s (hx x) h k v).symm.trans
      ((op_eq_of_eq E (hs e) k (hs e ▸ k) v).trans (E.op_mul s e h (hx y) _ v))

/-- So they all have class zero. -/
theorem ModuleClasses.subsingleton_of_central {s : τ.extension.carrier}
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom s) = 1) (hx : ∀ x, x = τ.liftAct s x)
    (hc : τ.paritySign (τ.extension.ext.rightHom s) = -1) (hs : ∀ e, e * s = s * e)
    (hs₂ : s * s = τ.extension.ext.inl (-1)) : Subsingleton (ModuleClasses τ) := by
  have h : AddMonoidHom.id (ModuleClasses τ) = 0 :=
    ModuleClasses.hom_ext fun P =>
      ModuleClasses.mk_of_hasOddInvolution (P.hasOddInvolution_of_central hφ hx hc hs hs₂)
  exact ⟨fun a b => (DFunLike.congr_fun h a).trans (DFunLike.congr_fun h b).symm⟩

end KTheory

namespace AltlandZirnbauer.LatticeSymmetry

open KTheory FreeFermion

-- the degrees are read in `ZMod n` as a commutative ring, also when `n` is prime
attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

/-- **Graded bundles do not see the phases of class AIII**: over the momenta of a crystal in this
class they all have class zero. -/
theorem subsingleton_moduleClasses_AIII {d : ℕ} {σ : LatticeSymmetry d}
    (h : σ.IsProductWithClass .AIII) : Subsingleton (ModuleClasses σ.twist) := by
  obtain ⟨S⟩ := nonempty_classSplit h
  have hL : chiral ∈ CartanLabel.symmetries .AIII := Subgroup.mem_zpowers _
  let u := S.classLift ⟨chiral, hL⟩
  -- no element is antilinear
  have hφ : ∀ e, σ.antiunitary (σ.extension.ext.rightHom e) = 1 := fun e => by
    rw [S.antiunitary_eq]
    rcases eq_one_or_eq_of_mem_zpowers (S.part e).base.2 with h | h <;> rw [h] <;> decide
  have hz : ∀ e z, e * σ.extension.ext.inl z = σ.extension.ext.inl z * e := fun e z => by
    have h := σ.extension.conj_inl e z
    rw [hφ, signAct_one] at h
    exact mul_inv_eq_iff_eq_mul.1 h
  have hu : ∀ e, e * u = u * e := by
    refine S.generated (fun z => (hz _ _).symm) (fun n => ?_) (fun i => ?_) fun e e' he he' => ?_
    · have h := σ.conj_splitting u n
      exact (mul_inv_eq_iff_eq_mul.1 (h.trans (congrArg σ.splitting
        (S.conjTranslation_eq _ n)))).symm
    · have hp : ∀ (a b : ℤˣ) (g h : KleinGroup), signPairing a b g h = signPairing a b h g := by
        decide
      rw [S.classLift_mul, S.classLift_mul, mul_comm (CartanLabel.AIII.genSymmetry i) _,
        CartanLabel.pairing, hp]
    · rw [mul_assoc, he', ← mul_assoc, he, mul_assoc]
  -- a multiple of the lift has square `-1`
  have hu₂ : u * u = 1 := by
    rw [S.classLift_mul, show CartanLabel.AIII.pairing ⟨chiral, hL⟩ ⟨chiral, hL⟩ = 1 from rfl,
      show (⟨chiral, hL⟩ : CartanLabel.AIII.symmetries) * ⟨chiral, hL⟩ = 1 from rfl,
      S.classLift_one, mul_one, map_one, map_one]
  obtain ⟨i, hi⟩ : ∃ i : Circle, i * i = -1 :=
    ⟨.exp (Real.pi / 2), by rw [← Circle.exp_add, add_halves]; exact Circle.ext (by simp)⟩
  let s := σ.extension.ext.inl i * u
  have hs : ∀ e, e * s = s * e := fun e => by rw [← mul_assoc, hz, mul_assoc, hu, mul_assoc]
  have hs₂ : s * s = σ.extension.ext.inl (-1) := by
    rw [show s = σ.extension.ext.inl i * u from rfl, ← mul_assoc, mul_assoc _ u, hz u, ← mul_assoc,
      mul_assoc _ u, hu₂, mul_one, ← map_mul, hi]
  have hx : ∀ χ : σ.Torus, χ = σ.momentumAct (σ.extension.ext.rightHom s) χ := fun χ =>
    DFunLike.ext _ _ fun n => by rw [S.momentumAct_apply, hφ, signAct_one]
  have hc : σ.hamiltonian (σ.extension.ext.rightHom s) = -1 := by
    rw [map_mul, σ.extension.ext.rightHom_inl, one_mul, S.hamiltonian_eq, S.part_classLift]
    rfl
  exact ModuleClasses.subsingleton_of_central (τ := σ.twist) (hφ s) hx hc hs hs₂

/-- **The winding number of a chiral chain**: over the torus of dimension one Karoubi's group of
class AIII is `ℤ`. -/
theorem karoubiK_line_AIII {σ : LatticeSymmetry 1} (h : σ.IsProductWithClass .AIII) :
    Nonempty (KaroubiK σ.twist ≃+ ℤ) := by
  obtain ⟨-, ⟨b⟩, -⟩ := karoubiK_classGroups_complex h (s := 1) rfl
  let G := fun j : Fin 2 => higherK ((1 : ZMod 2) - ((j : ℕ) : ZMod 2)).val PUnit.{1} ∅
  obtain ⟨e⟩ : Nonempty (G 1 ≃+ ℤ) := (nonempty_higherK_point _).elim fun e =>
    ((pointPhases_complexClass _).1 rfl).map e.trans
  have h₀ : Subsingleton (G 0) := (nonempty_higherK_point _).elim fun e => by
    have := (pointPhases_complexClass
      (((1 : ZMod 2) - (((0 : Fin 2) : ℕ) : ZMod 2)).val : ZMod 2)).2 rfl
    exact e.toEquiv.subsingleton
  refine ⟨b.trans ((AddEquiv.ofBijective (AddMonoidHom.mk' (fun f => f 1 ⟨0, Nat.one_pos⟩)
    fun _ _ => rfl) ⟨fun f g hfg => ?_, fun a => ?_⟩ : ((j : Fin 2) → Fin (Nat.choose 1 j) → G j) ≃+
      G 1).trans e)⟩
  · funext j k
    fin_cases j
    · exact h₀.elim _ _
    · obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
      exact hfg
  · exact ⟨Fin.cons 0 (Fin.cons (fun _ => a) fun j => j.elim0), rfl⟩

end AltlandZirnbauer.LatticeSymmetry

end
