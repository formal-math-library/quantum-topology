/-
Two symplectic varieties that share a finite group and have no composite.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.ComplementaryLemmas.Hamiltonian.CrossingSwap
import Canon.Lemmas.Hamiltonian.TrivialAction
import Canon.Lemmas.Hamiltonian.TrivialScaling
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FiniteReductive

/-!
# Symplectic varieties without a composite

The group of order two exchanges two symplectic planes that cross in a line.  The functions that it
fixes are those of a plane whose bracket vanishes on a line, and so the two planes, as a morphism to
this group, and the point, as a morphism from it, have no composite.

## Main results

* `HamiltonianAlgebra.exists_forall_not_isSymplecticComposite`: two symplectic varieties that share
  a reductive group and have no composite.
-/

noncomputable section

open TensorProduct HopfAlgebra HamiltonianWitness FurtherTheorems.MooreTachikawa
open ComplementaryLemmas.Hamiltonian
open PoissonPlane (Plane planeBracket zeroBracket)

/-- A Poisson algebra that is isomorphic to that of a holomorphic symplectic variety is one. -/
theorem PoissonAlgebra.IsHolomorphicSymplecticVariety.of_algEquiv {A B : Type} [CommRing A]
    [Algebra ℂ A] [CommRing B] [Algebra ℂ B] {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B}
    (hP : P.IsHolomorphicSymplecticVariety) (e : A ≃ₐ[ℂ] B)
    (he : ∀ a b, e (P.bracket a b) = Q.bracket (e a) (e b)) : Q.IsHolomorphicSymplecticVariety where
  finiteType := hP.finiteType.equiv e
  isReduced := have := hP.isReduced; isReduced_of_injective e.symm e.symm.injective
  nondegenerate m _ _ b hb hb' := by
    have : (m.comap e.toRingEquiv).IsMaximal := Ideal.comap_isMaximal_of_equiv e.toRingEquiv
    have h := hP.nondegenerate (m.comap e.toRingEquiv) (.of_ringEquiv
      (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (m.comap e.toRingEquiv))
        (Localization.AtPrime m) e.toRingEquiv (e.toRingEquiv.map_primeCompl_comap_eq m)).symm)
      (e.symm b) (by simpa using hb) fun a ↦ by simpa [he] using hb' (e a)
    simpa using Ideal.le_comap_pow e.toRingEquiv 2 h

namespace HamiltonianAlgebra

/-- Two crossing planes as a morphism from `G`, which acts trivially, to the group of order two,
which exchanges them. -/
def exchangedPlanes (G : ComplexAlgebraicGroup) :
    HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ constantGroup ℤˣ) True where
  carrier := CrossingPlanes
  poisson := crossingBracket
  action
    | .inl _ => trivialAction crossingBracket G
    | .inr _ => swapAction
  act_comm
    | .inl _, .inl _, h => absurd rfl h
    | .inr _, .inr _, h => absurd rfl h
    | .inl _, .inr _, _ => fun g h x ↦ (act_trivialAction _ G g _).trans
      (congrArg (swapAction.act h) (act_trivialAction _ G g x)).symm
    | .inr _, .inl _, _ => fun h g x ↦ (congrArg (swapAction.act h)
      (act_trivialAction _ G g x)).trans (act_trivialAction _ G g _).symm
  act_comoment
    | .inl _, .inl _, h => absurd rfl h
    | .inr _, .inr _, h => absurd rfl h
    | .inl _, .inr _, _ => fun g _ ↦ map_zero ((trivialAction crossingBracket G).act g)
    | .inr _, .inl _, _ => fun g _ ↦ map_zero (swapAction.act g)
  isSymplectic _ := isHolomorphicSymplecticVariety_crossingPlanes
  scaling _ := crossingScaling
  scale_act
    | _, .inl _ => fun t g x ↦ (congrArg (crossingScaling.act t) (act_trivialAction _ G g x)).trans
      (act_trivialAction _ G g _).symm
    | _, .inr _ => crossingScaling_swapAction
  scale_comoment
    | _, .inl _ => fun t _ ↦ (map_zero (crossingScaling.act t)).trans (smul_zero _).symm
    | _, .inr _ => fun t _ ↦ (map_zero (crossingScaling.act t)).trans (smul_zero _).symm

/-- The point as a morphism from `H` to `K`. -/
def pointBetween (H K : ComplexAlgebraicGroup) :
    HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ H) fun _ : Unit ↦ K) True where
  carrier := ℂ
  poisson := zeroBracket ℂ ℂ
  action i := trivialAction _ _
  act_comm i j _ g h x := by simp only [act_trivialAction]
  act_comoment i j _ g ξ := map_zero _
  isSymplectic _ := ⟨inferInstance, inferInstance, fun m hm _ a ha _ ↦ by
    rw [(Ideal.eq_bot_or_top m).resolve_right hm.ne_top, Ideal.mem_bot] at ha
    exact ha ▸ Ideal.zero_mem _⟩
  scaling _ := trivialScaling ℂ
  scale_act _ i t g x := by simp only [act_trivialAction]
  scale_comoment _ i t ξ := (map_zero _).trans (smul_zero _).symm

/-- **Symplectic varieties need not compose**: there are two that share a reductive group and have
no composite. -/
theorem exists_forall_not_isSymplecticComposite (G K : ComplexAlgebraicGroup) :
    ∃ (H : ComplexAlgebraicGroup)
      (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H) True)
      (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ H) fun _ : Unit ↦ K) True),
      IsReductive ℂ H.functions ∧ ∀ Z, ¬IsSymplecticComposite X Y Z := by
  refine ⟨constantGroup ℤˣ, exchangedPlanes G, pointBetween _ K, isReductive_constantGroup ℤˣ,
    fun Z ⟨π, hπ, hker, ⟨_, hbr⟩, _⟩ ↦ ?_⟩
  let X := (exchangedPlanes G).underlying
  let Y := (pointBetween (constantGroup ℤˣ) K).underlying
  let r : CrossingPlanes ⊗[ℂ] ℂ ≃ₐ[ℂ] CrossingPlanes := Algebra.TensorProduct.rid ℂ ℂ _
  have hI : ∀ z : CrossingPlanes ⊗[ℂ] ℂ, z ∈ (momentIdeal X Y).radical → z = 0 := by
    rintro z ⟨n, hn⟩
    have h : z ^ n = 0 := by
      refine Ideal.mem_bot.1 ((Ideal.span_le.2 ?_) hn)
      rintro _ ⟨⟨b, ξ⟩, rfl⟩
      refine Ideal.mem_bot.2 ?_
      change (0 : CrossingPlanes) ⊗ₜ[ℂ] (1 : ℂ) + (1 : CrossingPlanes) ⊗ₜ[ℂ] (0 : ℂ) = 0
      rw [zero_tmul, tmul_zero, add_zero]
    exact r.injective ((IsReduced.eq_zero _ ⟨n, by rw [← map_pow, h, map_zero]⟩ : r z = 0).trans
      (map_zero r).symm)
  have hact : ∀ (g : (constantGroup ℤˣ).Point) (z : CrossingPlanes ⊗[ℂ] ℂ),
      r (diagonalAct X Y () g z) = swapAction.act g (r z) := fun g z ↦ by
    have h : r.toAlgHom.comp (Algebra.TensorProduct.map (swapAction.act g)
        ((trivialAction (zeroBracket ℂ ℂ) (constantGroup ℤˣ)).act g)) =
          (swapAction.act g).comp r.toAlgHom :=
      Algebra.TensorProduct.ext' fun a c ↦ by simp [r, act_trivialAction]
    exact DFunLike.congr_fun h z
  have hfix : ∀ (J : Ideal (CrossingPlanes ⊗[ℂ] ℂ)) (a : Plane ℂ),
      r.symm (crossingFold a) ∈ invariantsModulo X Y J := fun J a _ g ↦ by
    have h : diagonalAct X Y () g (r.symm (crossingFold a)) = r.symm (crossingFold a) :=
      r.injective <| by
        rw [hact, r.apply_symm_apply]
        exact (mem_range_crossingFold_iff _).1 ⟨a, rfl⟩ g
    exact (sub_eq_zero.2 h).symm ▸ J.zero_mem
  let f : Plane ℂ →ₐ[ℂ] Z.carrier := π.comp
    ((r.symm.toAlgHom.comp crossingFold).codRestrict _ fun a ↦ hfix _ a)
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun a ha ↦ ?_, fun x ↦ ?_⟩
    · have h := hI _ ((hker _).1 ha)
      exact crossingFold_injective ((r.symm.injective (h.trans (map_zero r.symm).symm)).trans
        (map_zero crossingFold).symm)
    · obtain ⟨s, rfl⟩ := hπ x
      obtain ⟨a, ha⟩ := (mem_range_crossingFold_iff (r s.1)).2 fun g ↦
        (hact g s.1).symm.trans (congrArg r (sub_eq_zero.1 (hI _ (s.2 () g))))
      exact ⟨a, congrArg π (Subtype.ext ((congrArg r.symm ha).trans (r.symm_apply_apply _)))⟩
  have hb : ∀ a b, f ((planeBracket (MvPolynomial.X 1)).bracket a b) =
      Z.poisson.bracket (f a) (f b) := fun a b ↦ by
    obtain ⟨s, hs, hsπ⟩ := hbr ⟨_, hfix _ a⟩ ⟨_, hfix _ b⟩ (hfix _ a) (hfix _ b)
    refine Eq.trans (congrArg π (Subtype.ext (r.injective ?_))) hsπ
    refine (r.apply_symm_apply _).trans ((crossingFold_bracket a b).trans (Eq.trans ?_
      ((congrArg r hs).trans (rid_bracket crossingBracket _ _)).symm))
    exact congrArg₂ (fun u v ↦ crossingBracket.bracket u v) (r.apply_symm_apply _).symm
      (r.apply_symm_apply _).symm
  let e := AlgEquiv.ofBijective f hf
  exact not_isHolomorphicSymplecticVariety ((Z.isSymplectic ⟨⟩).of_algEquiv e.symm fun a b ↦
    e.injective (by
      rw [e.apply_symm_apply]
      exact ((hb _ _).trans (congrArg₂ (fun u v ↦ Z.poisson.bracket u v) (e.apply_symm_apply a)
        (e.apply_symm_apply b))).symm))

end HamiltonianAlgebra

end
