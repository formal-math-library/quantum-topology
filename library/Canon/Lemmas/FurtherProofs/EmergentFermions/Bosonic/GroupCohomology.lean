import Canon.Lemmas.GroupCohomology.TrivialCup
import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.ModPoint

/-!
# Supercohomology without emergent fermions as group cohomology

For a finite supergroup `(G, 1)` the supercohomology classes modulo the point are the elements of
`H⁴(G; ℂˣ)`: a cocycle of the group gives the class with these phases and trivial other layers.
-/

open CategoryTheory Simplicial Opposite HigherFusion StatementNotions Supercocycle Supersimplex
  groupCohomology

namespace FurtherProofs.EmergentFermions

section Differential

variable {G M : Type} [Group G] [AddCommGroup M]

theorem d_trivial (n : ℕ) (f : (Fin n → G) → M) (v : Fin (n + 1) → G) :
    inhomogeneousCochains.d (Rep.trivial ℤ G M) n f v = f (fun i => v i.succ) +
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) v) := rfl

/-- The differential of a cochain of degree three on the quotients of five elements. -/
theorem d_quotients (f : (Fin 3 → G) → M) (p q r s t : G) :
    inhomogeneousCochains.d (Rep.trivial ℤ G M) 3 f ![t * s⁻¹, s * r⁻¹, r * q⁻¹, q * p⁻¹] =
      deltaThree (fun p q r s => f ![s * r⁻¹, r * q⁻¹, q * p⁻¹]) p q r s t := by
  have h (v : Fin 3 → G) : f v = f ![v 0, v 1, v 2] :=
    congrArg f (funext fun i => by fin_cases i <;> rfl)
  rw [d_trivial, Fin.sum_univ_four, h (Fin.contractNth 0 _ _), h (Fin.contractNth 1 _ _),
    h (Fin.contractNth 2 _ _), h (Fin.contractNth 3 _ _), h fun _ => _]
  simp [Fin.contractNth, deltaThree]
  abel

/-- The homogeneous cochain of a cochain of a group. -/
def homogeneous (f : (Fin 4 → G) → M) (p q r s t : G) : M :=
  f ![t * s⁻¹, s * r⁻¹, r * q⁻¹, q * p⁻¹]

/-- The differential of a cochain of degree four on the quotients of six elements. -/
theorem d_homogeneous (f : (Fin 4 → G) → M) (p q r s t u : G) :
    inhomogeneousCochains.d (Rep.trivial ℤ G M) 4 f
      ![u * t⁻¹, t * s⁻¹, s * r⁻¹, r * q⁻¹, q * p⁻¹] = -deltaFour (homogeneous f) p q r s t u := by
  have h (v : Fin 4 → G) : f v = f ![v 0, v 1, v 2, v 3] :=
    congrArg f (funext fun i => by fin_cases i <;> rfl)
  rw [d_trivial, Fin.sum_univ_five, h (Fin.contractNth 0 _ _), h (Fin.contractNth 1 _ _),
    h (Fin.contractNth 2 _ _), h (Fin.contractNth 3 _ _), h (Fin.contractNth 4 _ _), h fun _ => _]
  simp [Fin.contractNth, deltaFour, homogeneous]
  abel

theorem deltaFour_homogeneous (φ : cocycles (Rep.trivial ℤ G M) 4) (p q r s t u : G) :
    deltaFour (homogeneous (iCocycles (Rep.trivial ℤ G M) 4 φ)) p q r s t u = 0 :=
  neg_eq_zero.1 ((d_homogeneous _ p q r s t u).symm.trans (congrFun (TrivialCup.d_iCocycles φ) _))

omit [AddCommGroup M] in
theorem homogeneous_mul (f : (Fin 4 → G) → M) (g p q r s t : G) :
    homogeneous f (p * g) (q * g) (r * g) (s * g) (t * g) = homogeneous f p q r s t := by
  simp only [homogeneous, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

end Differential

open Family

variable {S : FiniteSupergroup.{0}} (hS : S.parity = 1)

theorem isInvariant_ofPhase (φ : cocycles (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4) :
    (ofPhase _ (deltaFour_homogeneous φ)).IsInvariant := fun g =>
  Family.ext (funext fun _ => funext fun _ => funext fun _ => Supersimplex.ext rfl rfl rfl
    (funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      homogeneous_mul (M := Additive ℂˣ) _ g _ _ _ _ _))

/-- The supercohomology class modulo the point of a cocycle of the group. -/
noncomputable def phaseClass :
    cocycles (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4 →+ SupercohomologyModPoint S :=
  AddMonoidHom.mk' (fun φ => QuotientAddGroup.mk (cls hS (isInvariant_ofPhase φ))) fun φ ψ => by
    refine congrArg QuotientAddGroup.mk (Eq.trans ?_
      (cls_add hS (isInvariant_ofPhase φ) (isInvariant_ofPhase ψ)))
    refine cls_congr hS (ofPhase_add fun p q r s t => ?_) _ _
    exact congrFun (map_add (iCocycles _ 4).hom φ ψ) _

theorem phaseClass_surjective : Function.Surjective (phaseClass hS) := by
  intro x
  obtain ⟨ν, hν, h, rfl⟩ := exists_mk_cls_ofPhase hS x
  let f (v : Fin 4 → S.carrier) : Additive ℂˣ :=
    ν 1 (v 3) (v 2 * v 3) (v 1 * (v 2 * v 3)) (v 0 * (v 1 * (v 2 * v 3)))
  have h1 (p q r s t : S.carrier) : homogeneous f p q r s t = ν p q r s t := by
    have h2 := apply_eq_of_comap_eq (hν' := hν) (a := (· * p⁻¹)) (b := id) (h p⁻¹) p q r s t
    simpa [f, homogeneous] using h2
  have h2 : inhomogeneousCochains.d (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4 f = 0 := by
    funext v
    obtain ⟨q, r, s, t, u, rfl⟩ : ∃ q r s t u : S.carrier,
        v = ![u * t⁻¹, t * s⁻¹, s * r⁻¹, r * q⁻¹, q * 1⁻¹] :=
      ⟨v 4 * 1, v 3 * _, v 2 * _, v 1 * _, v 0 * _,
        funext fun i => by fin_cases i <;> exact (mul_inv_cancel_right _ _).symm⟩
    refine (d_homogeneous f _ _ _ _ _ _).trans (neg_eq_zero.2 ?_)
    simp only [deltaFour, h1]
    exact hν _ _ _ _ _ _
  refine ⟨cocyclesMk f h2, congrArg QuotientAddGroup.mk (cls_congr hS ?_ _ _)⟩
  refine (ofPhase_congr fun p q r s t => ?_)
  rw [iCocycles_mk]
  exact h1 p q r s t

theorem phaseClass_eq_zero_iff (φ : cocycles (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4) :
    phaseClass hS φ = 0 ↔ groupCohomology.π (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4 φ = 0 := by
  let A := Rep.trivial ℤ S.carrier (Additive ℂˣ)
  have h1 (b : (Fin 3 → S.carrier) → A) :
      iCocycles A 4 (toCocycles A 3 4 b) = inhomogeneousCochains.d A 3 b := by
    have h := ConcreteCategory.congr_hom ((inhomogeneousCochains A).toCycles_i 3 4) b
    rwa [inhomogeneousCochains.d_def] at h
  rw [TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ]
  constructor
  · intro h
    obtain ⟨c, hc, e⟩ := exists_deltaThree_eq hS (isInvariant_ofPhase φ) h
    refine ⟨fun v => c 1 (v 2) (v 1 * v 2) (v 0 * (v 1 * v 2)), ?_⟩
    apply (ModuleCat.mono_iff_injective (iCocycles A 4)).1 inferInstance
    rw [h1]
    funext v
    obtain ⟨q, r, s, t, rfl⟩ : ∃ q r s t : S.carrier, v = ![t * s⁻¹, s * r⁻¹, r * q⁻¹, q * 1⁻¹] :=
      ⟨v 3 * 1, v 2 * _, v 1 * _, v 0 * _,
        funext fun i => by fin_cases i <;> exact (mul_inv_cancel_right _ _).symm⟩
    refine (d_quotients _ _ _ _ _ _).trans (Eq.trans ?_ (e 1 q r s t))
    refine congrArg (deltaThree · 1 q r s t) (funext fun p => funext fun q => funext fun r =>
      funext fun s => ?_)
    rw [← hc p⁻¹ p q r s]
    simp
  · rintro ⟨b, rfl⟩
    have h2 (p q r s t : S.carrier) : homogeneous (iCocycles A 4 (toCocycles A 3 4 b)) p q r s t =
        homogeneous (iCocycles A 4 0) p q r s t +
          deltaThree (fun p q r s => b ![s * r⁻¹, r * q⁻¹, q * p⁻¹]) p q r s t := by
      rw [map_zero, h1]
      exact (d_quotients b p q r s t).trans (zero_add _).symm
    obtain ⟨h, e⟩ := cls_ofPhase_eq hS (isInvariant_ofPhase 0)
      (hν' := deltaFour_homogeneous (toCocycles A 3 4 b))
      (fun g p q r s => by simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]) h2
    exact (congrArg QuotientAddGroup.mk e).trans (map_zero (phaseClass hS))

/-- The map has trivial Majorana and fermion layers, and its phases are those of a cocycle of the
group. -/
def HasPhase (f : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋0⦌)
    (φ : cocycles (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4) : Prop :=
  ∀ {c : SimplexCategoryᵒᵖ} p, (value f (c := c) p).majorana = 0 ∧ (value f p).fermion = 0 ∧
    ∀ i j k l m, .ofMul ((value f p).phase i j k l m) = homogeneous (iCocycles _ 4 φ)
      (vertexElement (θ := parityInvolution S) p.2 i) (vertexElement p.2 j) (vertexElement p.2 k)
      (vertexElement p.2 l) (vertexElement p.2 m)

theorem hasPhase_map (φ : cocycles (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4) :
    HasPhase (map hS (isInvariant_ofPhase φ)) φ :=
  fun _ => ⟨rfl, rfl, fun _ _ _ _ _ => rfl⟩

theorem withParity_eq {ι : Type} {x y : Supersimplex ι} (hx : x.majorana = 0 ∧ x.fermion = 0)
    (hy : y.majorana = 0 ∧ y.fermion = 0) (h : x.phase = y.phase) : withParity y.parity x = y := by
  refine Supersimplex.ext (parity_withParity _ _) (hx.1.trans hy.1.symm) ?_ ?_
  · funext a b c d
    simp [withParity, retwist, change, hx, hy]
  · simp [withParity, retwist, change, retwistRoot, cross, hx, h, lift_zero, root_zero]

/-- Maps with the phases of a cocycle of the group and trivial other layers have its class. -/
theorem mk_eq_cls {f : (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋0⦌}
    {φ : cocycles (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4} (h : HasPhase f φ) :
    SSet.π₀.mk f = cls hS (isInvariant_ofPhase φ) := by
  rw [← mk_matched (map hS (isInvariant_ofPhase φ)) f]
  refine congrArg SSet.π₀.mk (map_ext fun p => ?_)
  obtain ⟨h1, h2, h3⟩ := h p
  exact withParity_eq ⟨h1, h2⟩ ⟨rfl, rfl⟩ (funext fun i => funext fun j => funext fun k =>
    funext fun l => funext fun m => h3 i j k l m)

include hS in
/-- **Without emergent fermions the supercohomology classes modulo the point are the elements of
`H⁴(G; ℂˣ)`**: a cocycle of the group has the class of each map with these phases and trivial other
layers. -/
theorem exists_equiv_groupCohomology :
    ∃ e : groupCohomology (Rep.trivial ℤ S.carrier (Additive ℂˣ)) 4 ≃+ SupercohomologyModPoint S,
      ∀ φ x, e (groupCohomology.π _ 4 φ) = x ↔
        ∃ f, HasPhase f φ ∧ QuotientAddGroup.mk (SSet.π₀.mk f) = x := by
  let A := Rep.trivial ℤ S.carrier (Additive ℂˣ)
  let p : cocycles A 4 →+ groupCohomology A 4 := (groupCohomology.π A 4).hom.toAddMonoidHom
  have hp : Function.Surjective p := fun x => groupCohomology_induction_on x fun φ => ⟨φ, rfl⟩
  have hk : p.ker = (phaseClass hS).ker := by
    ext φ
    exact (phaseClass_eq_zero_iff hS φ).symm
  let e := QuotientAddGroup.quotientKerEquivOfSurjective p hp
  let e' := (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (phaseClass_surjective hS))
  refine ⟨e.symm.trans e', fun φ x => ?_⟩
  have h : e.symm.trans e' (groupCohomology.π A 4 φ) = phaseClass hS φ :=
    congrArg e' ((e.symm_apply_eq).2 rfl : e.symm (p φ) = QuotientAddGroup.mk φ)
  rw [h]
  constructor
  · rintro rfl
    exact ⟨_, hasPhase_map hS φ, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact congrArg QuotientAddGroup.mk (mk_eq_cls hS hf).symm

end FurtherProofs.EmergentFermions
