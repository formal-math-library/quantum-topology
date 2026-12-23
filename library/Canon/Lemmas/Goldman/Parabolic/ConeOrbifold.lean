import Canon.Geometry.Manifold.FlatConnection.AtiyahBottGoldmanForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.HolonomyVelocity
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Canon.Lemmas.Goldman.Parabolic.FlipVelocity
import Canon.Lemmas.Goldman.Parabolic.RelatorChain
import Canon.Lemmas.Manifold.DifferentialForm.ConstantSymplectic
import Canon.Lemmas.Surface.StandardGenerators.Existence
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The cone of commuting translations

For the torus and the group `ℝ ⋊ ℤˣ` the classes of pairs of translations form the cone
`ℝ² / ±1`: it is a symplectic orbifold whose chart has a group of order two fixing the origin,
and it carries the Atiyah–Bott–Goldman form, `B` times the area.

## Main results

* `Goldman.exists_isAtiyahBottGoldmanAtlas_cone`: the orbifold and its form.
* `Goldman.exists_isAtiyahBottGoldmanAtlas_cone_area`: the case of the product of coordinates.
-/

open scoped Manifold ContDiff
open TopologicalSpace TopologicalOrbifold Function

noncomputable section

namespace Goldman

open FlipGroup

/-- The open plane. -/
abbrev openPlane : Opens (EuclideanSpace ℝ (Fin 2)) := ⊤

/-- The signs act on the plane by multiplication. -/
@[reducible] def signAction : MulAction ℤˣ openPlane where
  smul ε v := ⟨((ε : ℤ) : ℝ) • v.1, trivial⟩
  one_smul v := Subtype.ext (show (((1 : ℤˣ) : ℤ) : ℝ) • v.1 = v.1 by simp)
  mul_smul ε δ v := Subtype.ext
    (show (((ε * δ : ℤˣ) : ℤ) : ℝ) • v.1 = ((ε : ℤ) : ℝ) • ((δ : ℤ) : ℝ) • v.1 by
      simp [smul_smul])

attribute [local instance] signAction

/-- The signs act continuously. -/
theorem continuousConstSMul_sign : ContinuousConstSMul ℤˣ openPlane :=
  ⟨fun ε => Continuous.subtype_mk
    ((continuous_const_smul ((ε : ℤ) : ℝ)).comp continuous_subtype_val) _⟩

/-- The area form of the plane. -/
theorem exists_planeForm :
    ∃ φ : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ v w, φ ![v, w] = v 0 * w 1 - w 0 * v 1 := by
  refine ⟨ContinuousAlternatingMap.alternatizeUncurryFin
    ((EuclideanSpace.proj (0 : Fin 2)).smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin 2)) ℝ (0 : Fin 1) (EuclideanSpace.proj 1))), fun v w => ?_⟩
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

variable {Γ : Type} [Group Γ] {a b : Fin 1 → Γ} {c : Fin 0 → Γ}

/-- **The cone of classes of pairs of translations** is an orbifold carrying the form: one chart,
with the group of order two fixing the origin, and the form `B` times the area. -/
theorem exists_isAtiyahBottGoldmanAtlas_cone (h : Surface.IsPresentedBySurfaceRelation a b c)
    (m : LieGroup.OrthogonalStructure model Flip) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nonempty X) (A : SymplecticOrbifoldAtlas 2 X)
      (C : Fin 0 → ConjClasses Flip) (e : X → FlatConnection.boundaryHolonomyModuli c C),
      IsAtiyahBottGoldmanAtlas model A m a b c (relatorChain a b c) e ∧
      (∀ d ∈ A.charts, Nat.card d.Γ = 2 ∧ ∃ v : d.cover, ∀ γ : d.Γ, γ • v = v) ∧
      ∀ d (hd : d ∈ A.charts) w (v v' : EuclideanSpace ℝ (Fin 2)),
        (A.form d hd).toFun w ![v, v'] =
          m.form basisVector basisVector * (v 0 * v' 1 - v' 0 * v 1) := by
  classical
  have := continuousConstSMul_sign
  obtain ⟨area, harea⟩ := exists_planeForm
  set B := m.form basisVector basisVector with hB
  have hB0 : B ≠ 0 := fun h0 => by
    have hz : basisVector = 0 := m.nondegenerate.1 basisVector fun Y => by
      rw [eq_smul_basisVector Y, map_smul, ← hB, h0, smul_zero]
    exact one_ne_zero (show (1 : ℝ) = 0 from congrArg (fun X => (@id (ℝ × E₀) X).1) hz)
  obtain ⟨Ω, hΩ⟩ := Manifold.exists_symplecticForm_const_opens openPlane (B • area) fun v hv => by
    have h0 : B * _ = 0 := (congrArg (B * ·) (harea v (EuclideanSpace.single 1 1))).symm.trans
      (hv (EuclideanSpace.single 1 1))
    have h1 : B * _ = 0 := (congrArg (B * ·) (harea v (EuclideanSpace.single 0 1))).symm.trans
      (hv (EuclideanSpace.single 0 1))
    simp [hB0] at h0 h1
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [h0, h1]
  -- the family of holonomies
  have hex : ∀ v : openPlane, ∃ φ : Γ →* Flip,
      φ (a 0) = translation (v.1 0) ∧ φ (b 0) = translation (v.1 1) := fun v => by
    obtain ⟨φ, hφ⟩ := h.exists_hom (A := fun _ => translation (v.1 0))
      (B := fun _ => translation (v.1 1)) (C := fun j => j.elim0) (by
        simpa [List.ofFn_succ] using
          commutatorElement_eq_one_iff_commute.2 (translation_commute (v.1 0) (v.1 1)))
    exact ⟨φ, hφ (Sum.inl (Sum.inl 0)), hφ (Sum.inl (Sum.inr 0))⟩
  choose hol hola holb using hex
  have hsurj := h.1
  have hlin : ∀ γ, ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      ∀ v, hol v γ = translation (L v.1) := fun γ => by
    obtain ⟨t, rfl⟩ := hsurj γ
    induction t using FreeGroup.induction_on with
    | C1 => exact ⟨0, fun v => by simp [translation_zero]⟩
    | of y =>
      rcases y with (i | i) | j
      · exact ⟨EuclideanSpace.proj 0, fun v => by simpa [Subsingleton.elim i 0] using hola v⟩
      · exact ⟨EuclideanSpace.proj 1, fun v => by simpa [Subsingleton.elim i 0] using holb v⟩
      · exact j.elim0
    | inv_of y hy =>
      obtain ⟨L, hL⟩ := hy
      exact ⟨-L, fun v => by rw [map_inv, map_inv, hL, translation_inv]; rfl⟩
    | mul p q hp hq =>
      obtain ⟨L, hL⟩ := hp
      obtain ⟨L', hL'⟩ := hq
      exact ⟨L + L', fun v => by rw [map_mul, map_mul, hL, hL', translation_mul]; rfl⟩
  choose L hL using hlin
  have hLa : ∀ v : EuclideanSpace ℝ (Fin 2), L (a 0) v = v 0 ∧ L (b 0) v = v 1 := fun v =>
    ⟨congrArg (fun g : Flip => g.1) ((hL (a 0) ⟨v, trivial⟩).symm.trans (hola ⟨v, trivial⟩)),
      congrArg (fun g : Flip => g.1) ((hL (b 0) ⟨v, trivial⟩).symm.trans (holb ⟨v, trivial⟩))⟩
  have hconj : ∀ (ε : ℤˣ) (v : openPlane),
      hol (ε • v) = (MulAut.conj (signElement ε)).toMonoidHom.comp (hol v) := fun ε v =>
    MonoidHom.ext fun γ => by
      show hol (ε • v) γ = (signElement ε) * hol v γ * (signElement ε)⁻¹
      rw [hL, hL, conj_translation]
      exact congrArg translation ((L γ).map_smul _ _)
  -- the space and the map to classes
  let C : Fin 0 → ConjClasses Flip := fun j => j.elim0
  let e : MulAction.orbitRel.Quotient ℤˣ openPlane →
      FlatConnection.boundaryHolonomyModuli c C :=
    Quotient.lift (fun v => ⟨CharacterVariety.HomConj.mk (hol v), hol v, rfl, fun j => j.elim0⟩)
      fun u v huv => by
        obtain ⟨ε, rfl⟩ := huv
        exact Subtype.ext (Quotient.sound (CharacterVariety.IsHomConj.symm ⟨_, hconj ε v⟩))
  have hinj : Injective e := fun x y => Quotient.inductionOn₂ x y fun u v huv => by
    obtain ⟨g, hg⟩ : CharacterVariety.IsHomConj Γ Flip (hol u) (hol v) :=
      Quotient.exact (congrArg Subtype.val huv)
    have hgen : ∀ γ, L γ v.1 = ((g.2 : ℤ) : ℝ) * L γ u.1 := fun γ => by
      have h' := DFunLike.congr_fun hg γ
      rw [hL, MonoidHom.comp_apply, hL] at h'
      exact congrArg (fun g : Flip => g.1) (h'.trans (conj_translation g _))
    refine (Quotient.sound (show (MulAction.orbitRel ℤˣ openPlane).r v u from
      ⟨g.2, Subtype.ext (PiLp.ext fun i => ?_)⟩)).symm
    have ha := hgen (a 0)
    have hb := hgen (b 0)
    rw [(hLa _).1, (hLa _).1] at ha
    rw [(hLa _).2, (hLa _).2] at hb
    show (((g.2 : ℤ) : ℝ) • u.1) i = v.1 i
    fin_cases i <;> simp [ha, hb]
  -- the chart
  let ch : Chart 2 (MulAction.orbitRel.Quotient ℤˣ openPlane) :=
    { domain := ⊤
      Γ := ℤˣ
      cover := openPlane
      φ :=
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_subtype_val
          continuous_invFun := continuous_id.subtype_mk _ } }
  have hsmooth : ∀ ε : ℤˣ, ContMDiff (𝓡 2) (𝓡 2) ∞ fun v : openPlane => ε • v := fun ε v =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ v).1
      (((((ε : ℤ) : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contMDiff.comp
        contMDiff_subtype_val) v)
  have hderiv : ∀ (ε : ℤˣ) (v : openPlane) (u : EuclideanSpace ℝ (Fin 2)),
      mfderiv (𝓡 2) (𝓡 2) (fun v : openPlane => ε • v) v u = ((ε : ℤ) : ℝ) • u := fun ε v u => by
    let S := ((ε : ℤ) : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    have hv := (contMDiff_subtype_val (I := 𝓡 2) (n := ∞) (U := openPlane)).mdifferentiableAt
      (x := ε • v) (by simp)
    have h1 := mfderiv_comp v hv ((hsmooth ε).mdifferentiableAt (by simp))
    rw [show (Subtype.val ∘ fun v : openPlane => ε • v) = S ∘ Subtype.val from rfl,
      mfderiv_comp v S.mdifferentiableAt
        ((contMDiff_subtype_val (n := ∞) (U := openPlane)).mdifferentiableAt (by simp)),
      ContinuousLinearMap.mfderiv_eq, Manifold.mfderiv_opens_subtype_val,
      Manifold.mfderiv_opens_subtype_val] at h1
    exact (DFunLike.congr_fun h1 u).symm
  have hpull : ∀ ε : ℤˣ, Manifold.pullback (𝓡 2) (𝓡 2) (fun v : openPlane => ε • v) Ω.toFun =
      Ω.toFun := fun ε => by
    funext v
    ext z
    rw [show z = ![z 0, z 1] from funext fun i => by fin_cases i <;> rfl, Manifold.pullback_apply,
      hΩ]
    show B * area _ = B * area _
    rw [show (fun i => mfderiv (𝓡 2) (𝓡 2) (fun v : openPlane => ε • v) v (![z 0, z 1] i)) =
      ![((ε : ℤ) : ℝ) • (z 0 : EuclideanSpace ℝ (Fin 2)), ((ε : ℤ) : ℝ) • z 1] from
      funext fun i => by fin_cases i <;> exact hderiv ε v _]
    have h2 : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have key : ∀ x y : EuclideanSpace ℝ (Fin 2),
        area ![((ε : ℤ) : ℝ) • x, ((ε : ℤ) : ℝ) • y] = area ![x, y] := fun x y => by
      rw [harea, harea]
      simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination (x 0 * y 1 - y 0 * x 1) * h2
    exact congrArg (B * ·) (key (z 0) (z 1))
  let A : SymplecticOrbifoldAtlas 2 (MulAction.orbitRel.Quotient ℤˣ openPlane) :=
    { t2Space :=
        haveI : LocallyCompactSpace openPlane := openPlane.isOpen.locallyCompactSpace
        t2Space_of_properlyDiscontinuousSMul_of_t2Space
      charts := {ch}
      exists_mem_domain := fun _ => ⟨ch, rfl, trivial⟩
      form := fun d hd => (show d = ch from hd) ▸ (Ω : SymplecticForm (𝓡 2) ch.cover)
      contMDiff_smul := by rintro d rfl γ; exact hsmooth γ
      pullback_smul := by rintro d rfl γ; exact hpull γ
      compatible := by
        let tid : ch.Transition ch := ⟨MonoidHom.id _, injective_id, id,
          Topology.IsEmbedding.id, fun _ _ => rfl, fun _ => rfl⟩
        rintro d rfl d' rfl x hx -
        refine ⟨ch, rfl, hx, tid, tid, ?_, ?_⟩ <;>
          exact ⟨contMDiff_id, fun v => by
            show Bijective (mfderiv (𝓡 2) (𝓡 2) id v)
            rw [mfderiv_id]
            exact bijective_id, funext fun v => by
              ext z
              rw [Manifold.pullback_apply]
              refine congrArg _ (funext fun i => ?_)
              show mfderiv (𝓡 2) (𝓡 2) id v (z i) = z i
              rw [mfderiv_id]
              rfl⟩ }
  have hopen : letI := homConjTopology Γ Flip; Topology.IsOpenEmbedding e := by
    let _ := homTopology Γ Flip
    let _ := homConjTopology Γ Flip
    have hev : ∀ γ : Γ, Continuous fun φ : Γ →* Flip => φ γ := fun γ =>
      (continuous_apply γ).comp (continuous_induced_dom (f := fun φ : Γ →* Flip => (φ : Γ → Flip)))
    let W : Set (Γ →* Flip) := {φ | (φ (a 0)).2 = 1 ∧ (φ (b 0)).2 = 1}
    let r : W → openPlane := fun φ =>
      ⟨WithLp.toLp 2 ![(φ.1 (a 0)).1, (φ.1 (b 0)).1], trivial⟩
    refine isOpenEmbedding_of_parameter hinj W (fun φ => Quotient.mk _ (r φ)) ?_ ?_ ?_ ?_ ?_
    · refine continuous_subtype_val.comp (continuous_quot_lift _ ?_)
      refine Continuous.subtype_mk (continuous_coinduced_rng.comp (continuous_induced_rng.2 ?_)) _
      refine continuous_pi fun γ => ?_
      show Continuous fun v : openPlane => hol v γ
      rw [show (fun v : openPlane => hol v γ) = fun v => translation (L γ v.1) from funext (hL γ)]
      exact (((L γ).continuous.comp continuous_subtype_val).prodMk continuous_const)
    · exact ((isOpen_discrete ({1} : Set ℤˣ)).preimage (continuous_snd.comp (hev (a 0)))).inter
        ((isOpen_discrete ({1} : Set ℤˣ)).preimage (continuous_snd.comp (hev (b 0))))
    · refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst.comp ((hev (a 0)).comp continuous_subtype_val)
      · exact continuous_fst.comp ((hev (b 0)).comp continuous_subtype_val)
    · intro φ
      show CharacterVariety.HomConj.mk (hol (r φ)) = _
      refine congrArg _ (MonoidHom.ext fun γ => ?_)
      obtain ⟨t, rfl⟩ := hsurj γ
      refine DFunLike.congr_fun (FreeGroup.ext_hom (f := (hol (r φ)).comp _)
        (g := φ.1.comp _) fun y => ?_) t
      rcases y with (i | i) | j
      · simp [Subsingleton.elim i 0, hola, r]
        exact Prod.ext rfl φ.2.1.symm
      · simp [Subsingleton.elim i 0, holb, r]
        exact Prod.ext rfl φ.2.2.symm
      · exact j.elim0
    · intro φ x
      induction x using Quotient.inductionOn with
      | _ v =>
        intro hx
        obtain ⟨γ, hγ⟩ : CharacterVariety.IsHomConj Γ Flip (hol v) φ := Quotient.exact hx
        have hs : ∀ y : Γ, (φ y).2 = 1 := fun y => by
          have h' := DFunLike.congr_fun hγ y
          rw [MonoidHom.comp_apply, hL] at h'
          rw [h'.trans (conj_translation γ _)]
          rfl
        exact ⟨hs _, hs _⟩
  refine ⟨_, inferInstance, ⟨Quotient.mk _ ⟨0, trivial⟩⟩, A, C, e, ⟨hopen, ?_⟩, ?_, ?_⟩
  · rintro d (rfl : d = ch)
    refine ⟨hol, fun w => rfl, ?_⟩
    have hvel : ∀ w v γ, holonomyVelocity model (𝓡 2) hol w v γ =
        L γ v • basisVector := fun w v γ => by
      have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun q : openPlane => L γ q.1 :=
        (L γ).contMDiff.comp contMDiff_subtype_val
      refine (holonomyVelocity_translation (hL γ) hf w v).trans (congrArg (· • basisVector) ?_)
      rw [show (fun q : openPlane => L γ q.1) = L γ ∘ Subtype.val from rfl,
        mfderiv_comp w (L γ).mdifferentiableAt
          ((contMDiff_subtype_val (n := ∞) (U := openPlane)).mdifferentiableAt (by simp)),
        ContinuousLinearMap.mfderiv_eq, Manifold.mfderiv_opens_subtype_val]
      rfl
    have hAd : ∀ w γ X, LieGroup.adRepresentation model Flip (hol w γ) X = X := fun w γ X => by
      rw [hL, adRepresentation_apply]
      simp [translation]
    have hLmul : ∀ γ δ v, L (γ * δ) v = L γ v + L δ v := fun γ δ v => by
      have h' := map_mul (hol ⟨v, trivial⟩) γ δ
      rw [hL, hL, hL, translation_mul] at h'
      exact congrArg (fun g : Flip => g.1) h'
    refine ⟨⟨h, by simp⟩, ⟨fun γ => ?_, fun w v => ⟨fun γ δ => ?_, fun j => j.elim0⟩⟩,
      fun w (v : EuclideanSpace ℝ (Fin 2)) z hz => ?_, fun w U hU => ?_,
      fun w (v : EuclideanSpace ℝ (Fin 2)) (v' : EuclideanSpace ℝ (Fin 2)) ξ _ => ?_⟩
    · rw [show (fun w => hol w γ) = fun w => translation (L γ w.1) from funext (hL γ)]
      exact contMDiff_translation ((L γ).contMDiff.comp contMDiff_subtype_val)
    · rw [hvel, hvel, hvel, hAd]
      exact (congrArg (· • basisVector) (hLmul γ δ v)).trans (add_smul _ _ _)
    · have h0 : ∀ γ, L γ v = 0 := fun γ => by
        have h' := (hvel w v γ).symm.trans ((hz γ).trans (by rw [hAd, sub_self]))
        have h'' : L γ v * (1 : ℝ) = 0 := congrArg (fun X => (@id (ℝ × E₀) X).1) h'
        simpa using h''
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact (hLa v).1.symm.trans (h0 _)
      · exact (hLa v).2.symm.trans (h0 _)
    · let vv : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![(@id (ℝ × E₀) (U (a 0))).1, (@id (ℝ × E₀) (U (b 0))).1]
      have e1 : ∀ δ, holonomyVelocity model (𝓡 2) hol w vv δ +
          (0 - LieGroup.adRepresentation model Flip (hol w δ) 0) = L δ vv • basisVector := fun δ =>
        (congrArg (· + _) (hvel w vv δ)).trans (by rw [map_zero, sub_zero, add_zero])
      refine ⟨vv, 0, fun γ => Eq.trans ?_ (e1 γ).symm⟩
      refine LieGroup.eq_of_cocycle_of_generators (I := model) hsurj (ψ := hol w) hU.1
        (V := fun δ => L δ vv • basisVector) (fun γ δ => ?_) (fun y => ?_) γ
      · show _ = _ + LieGroup.adRepresentation model Flip (hol w γ) _
        rw [hAd, hLmul, add_smul]
      · rcases y with (i | i) | j
        · rw [Subsingleton.elim i 0]
          show U (a 0) = L (a 0) vv • basisVector
          refine (eq_smul_basisVector _).trans (congrArg (· • basisVector) ?_)
          exact ((hLa vv).1.trans (by simp [vv])).symm
        · rw [Subsingleton.elim i 0]
          show U (b 0) = L (b 0) vv • basisVector
          refine (eq_smul_basisVector _).trans (congrArg (· • basisVector) ?_)
          exact ((hLa vv).2.trans (by simp [vv])).symm
        · exact j.elim0
    · have hcoc : ∀ u x y, L (x * y) u • basisVector = L x u • basisVector +
          LieGroup.adRepresentation model Flip (hol w x) (L y u • basisVector) := fun u x y => by
        rw [hAd, hLmul, add_smul]
      rw [funext (hvel w v), funext (hvel w v'),
        parabolicCupPairing_relatorChain model m.form (hol w)
          (fun g X Y => m.adjoint_invariant g X Y) (hcoc v) (hcoc v'),
        QuasiHamiltonian.parabolicPairing]
      show Ω.toFun w ![v, v'] = _
      rw [hΩ]
      show B * area ![v, v'] = _
      have hinv : ∀ γ u, L γ⁻¹ u = -L γ u := fun γ u => by
        have h' := hLmul γ γ⁻¹ u
        have h1 := hLmul 1 1 u
        simp at h' h1
        linarith
      have hL1 : ∀ u, L 1 u = 0 := fun u => by
        have h1 := hLmul 1 1 u
        simpa using h1
      have hAd' : ∀ γ X, LieGroup.adRepresentation model Flip (hol w γ)⁻¹ X = X := fun γ X => by
        rw [← map_inv, hAd]
      rw [harea]
      simp [handleSum, hL1, hAd', hAd, hLmul, hinv, commutatorPrefix, hB, (hLa _).1, (hLa _).2]
      ring
  · rintro d (rfl : d = ch)
    refine ⟨show Nat.card ℤˣ = 2 by simp [Nat.card_eq_fintype_card], ⟨⟨0, trivial⟩, fun γ =>
      Subtype.ext (smul_zero _)⟩⟩
  · rintro d (rfl : d = ch) w v v'
    show Ω.toFun w ![v, v'] = _
    rw [hΩ]
    exact congrArg (B * ·) (harea v v')

/-- **The value with the product of coordinates**: the area, with a group of order two. -/
theorem exists_isAtiyahBottGoldmanAtlas_cone_area :
    ∃ (m : LieGroup.OrthogonalStructure model Flip) (π : Type) (_ : Group π) (a b : Fin 1 → π)
      (c : Fin 0 → π) (X : Type) (_ : TopologicalSpace X) (A : SymplecticOrbifoldAtlas 2 X)
      (C : Fin 0 → ConjClasses Flip) (e : X → FlatConnection.boundaryHolonomyModuli c C),
      IsAtiyahBottGoldmanAtlas model A m a b c (relatorChain a b c) e ∧
      (∃ d ∈ A.charts, Nat.card d.Γ = 2 ∧ ∃ v : d.cover, ∀ γ : d.Γ, γ • v = v) ∧
      ∀ d (hd : d ∈ A.charts) w (v v' : EuclideanSpace ℝ (Fin 2)),
        (A.form d hd).toFun w ![v, v'] = v 0 * v' 1 - v' 0 * v 1 := by
  obtain ⟨m, hm⟩ := exists_orthogonalStructure
  obtain ⟨X, tX, ⟨x⟩, A, C, e, hA, hΓ, hform⟩ := exists_isAtiyahBottGoldmanAtlas_cone
    (Surface.isPresentedBySurfaceRelation_of_mulEquiv
      (MulEquiv.refl (PresentedGroup {Surface.boundedRelator 1 0}))) m
  obtain ⟨d, hd, -⟩ := A.exists_mem_domain x
  exact ⟨m, _, inferInstance, _, _, _, X, tX, A, C, e, hA, ⟨d, hd, hΓ d hd⟩,
    fun d hd w v v' => by rw [hform, hm, one_mul]⟩

end Goldman
