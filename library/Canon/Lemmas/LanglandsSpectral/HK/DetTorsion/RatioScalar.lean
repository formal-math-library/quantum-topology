import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.ConeMap
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.Tower
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.CarriesWedge

/-!
# The ratio of two inclusions of one complex

For inclusions of one two-term complex in two with classes free of one rank, the quotient of the
two scalars at bases of the classes is a map of their top exterior powers.  It changes by the
transition scalars of the resolutions of the two complexes only, goes to that of the images along
semilinear maps, and is compatible with shrinking the subcomplex.

## Main results

* `LanglandsSpectral.ratioMap`, `LanglandsSpectral.ratioMap_change`
* `LanglandsSpectral.semilinearMap_ratioMap`
* `LanglandsSpectral.carriesWedge_ratioMap`
-/

noncomputable section

universe u

open Matrix Module DetCohomology DetCohomology.Inclusion exteriorPower
open LanglandsStatement.RankedDet

namespace LanglandsSpectral

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ L₀ L₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup L₀] [AddCommGroup L₁] [Module R M₀]
  [Module R M₁] [Module R N₀] [Module R N₁] [Module R L₀] [Module R L₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {e' : L₀ →ₗ[R] L₁}
  {I : Inclusion d d'} {I' : Inclusion d e'} {T T' : Type u} [AddCommGroup T] [Module R T]
  [AddCommGroup T'] [Module R T'] (P : Classes I T) (P' : Classes I' T') {n : ℕ}

/-- The determinant in a basis as a form on the top exterior power. -/
def topDet (β : Basis (Fin n) R T) : ⋀[R]^n T →ₗ[R] R :=
  alternatingMapLinearEquiv β.det

/-- The form on a product of vectors is their determinant. -/
theorem topDet_ιMulti (β : Basis (Fin n) R T) (v : Fin n → T) :
    topDet β (ιMulti R n v) = β.det v :=
  alternatingMapLinearEquiv_apply_ιMulti _ v

/-- A product of vectors is its determinant times the product of the basis. -/
theorem ιMulti_eq_det_smul (β : Basis (Fin n) R T) (v : Fin n → T) :
    ιMulti R n v = β.det v • ιMulti R n β := by
  refine AlternatingMap.congr_fun (β.ext_alternating (f := ιMulti R n)
    (g := β.det.smulRight (ιMulti R n β)) fun f hf => ?_) v
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf.bijective_of_finite
  rw [AlternatingMap.smulRight_apply]
  show ιMulti R n (β ∘ σ) = β.det (β ∘ σ) • ιMulti R n β
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm, β.det_self]
  simp

/-- An element of the top exterior power is its value times the product of the basis. -/
theorem topDet_smul_ιMulti (β : Basis (Fin n) R T) (x : ⋀[R]^n T) :
    topDet β x • ιMulti R n β = x := by
  induction (ιMulti_span R n T).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [topDet_ιMulti, ← ιMulti_eq_det_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_smul, hx, hy]
  | smul c x _ hx => rw [map_smul, smul_eq_mul, mul_smul, hx]

/-- The ratio of the two scalars as a map of the top exterior powers. -/
def ratioMap (a : Res d) (b : Res d') (b' : Res e') (β : Basis (Fin n) R T)
    (β' : Basis (Fin n) R T') : ⋀[R]^n T →ₗ[R] ⋀[R]^n T' :=
  (P.twistScalar a b β * Ring.inverse (P'.twistScalar a b' β')) •
    (topDet β).smulRight (ιMulti R n β')

variable (a a₂ : Res d) (b c : Res d') (b' c' : Res e') (β β₂ : Basis (Fin n) R T)
  (β' β₂' : Basis (Fin n) R T')

/-- The ratio is determined by the two scalars. -/
theorem twistScalar_smul_ratioMap (x : ⋀[R]^n T) :
    P'.twistScalar a b' β' • ratioMap P P' a b b' β β' x =
      (P.twistScalar a b β * topDet β x) • ιMulti R n β' := by
  rw [ratioMap, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul, smul_smul,
    mul_left_comm (P'.twistScalar a b' β'), Ring.mul_inverse_cancel _ (P'.isUnit_twistScalar _ _ _),
    mul_one]

/-- **The ratio depends only on the resolutions of the two complexes**, by their transitions. -/
theorem ratioMap_change :
    ratioMap P P' a b b' β β' =
      (transition c b * transition b' c') • ratioMap P P' a₂ c c' β₂ β₂' := by
  refine LinearMap.ext fun x => ?_
  refine (P'.isUnit_twistScalar a b' β').smul_left_cancel.1 ?_
  rw [LinearMap.smul_apply, twistScalar_smul_ratioMap, P.twistScalar_change a a₂ b c β β₂,
    P'.twistScalar_change a a₂ b' c' β' β₂']
  have h' : (transition a a₂ * β₂'.det β' * P'.twistScalar a₂ c' β₂' * transition c' b') •
      ((transition c b * transition b' c') • ratioMap P P' a₂ c c' β₂ β₂' x) =
      (transition a a₂ * β₂'.det β' * (transition c' b' * transition b' c') * transition c b) •
        (P'.twistScalar a₂ c' β₂' • ratioMap P P' a₂ c c' β₂ β₂' x) := by
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [h', transition_mul, transition_self, mul_one, twistScalar_smul_ratioMap, smul_smul,
    ιMulti_eq_det_smul β₂' β', smul_smul]
  congr 1
  have hx : β₂.det β * topDet β x = topDet β₂ x := by
    conv_rhs => rw [← topDet_smul_ιMulti β x, map_smul, topDet_ιMulti, smul_eq_mul, mul_comm]
  rw [← hx]
  ring

/-- Sections of the two lines correspond by a map of exterior powers if it is the ratio times the
quotient of their values at resolutions. -/
def IsRatioAt (ω : Res d' → R) (ω' : Res e' → R) (φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T') : Prop :=
  ∀ a b b' β β', ω b • φ = ω' b' • ratioMap P P' a b b' β β'

/-- One choice of resolutions and bases tests the correspondence. -/
theorem isRatioAt_of_eq (ω : detLine d') (ω' : detLine e') {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'}
    (h : ω.1 c • φ = ω'.1 c' • ratioMap P P' a₂ c c' β₂ β₂') :
    IsRatioAt P P' ω.1 ω'.1 φ := fun a b b' β β' => by
  rw [detLine_apply ω c b, mul_smul, h, smul_smul, ratioMap_change P P' a a₂ b c b' c' β β₂ β' β₂',
    smul_smul, detLine_apply ω' b' c']
  congr 1
  ring

section Image

variable {S : Type u} [CommRing S] {φ : R →+* S} {K₀ K₁ N₀' N₁' L₀' L₁' : Type u} [AddCommGroup K₀]
  [AddCommGroup K₁] [AddCommGroup N₀'] [AddCommGroup N₁'] [AddCommGroup L₀'] [AddCommGroup L₁']
  [Module S K₀] [Module S K₁] [Module S N₀'] [Module S N₁'] [Module S L₀'] [Module S L₁']
  {e : K₀ →ₗ[S] K₁} {d₂ : N₀' →ₗ[S] N₁'} {e₂ : L₀' →ₗ[S] L₁'}
  {J : Inclusion e d₂} {J' : Inclusion e e₂} {U U' : Type u} [AddCommGroup U] [Module S U]
  [AddCommGroup U'] [Module S U'] (Q : Classes J U) (Q' : Classes J' U')
  {j₀ : M₀ →+ K₀} {j₁ : M₁ →+ K₁} (hj₁ : ∀ (r : R) m, j₁ (r • m) = φ r • j₁ m)
  (hj : ∀ m, e (j₀ m) = j₁ (d m))
  {k₀ : N₀ →+ N₀'} {k₁ : N₁ →+ N₁'} (hk₀ : φ.IsBaseChangeMap k₀) (hk₁ : φ.IsBaseChangeMap k₁)
  (hk : ∀ m, d₂ (k₀ m) = k₁ (d' m)) (hi₀ : ∀ m, J.i₀ (j₀ m) = k₀ (I.i₀ m))
  (hi₁ : ∀ m, J.i₁ (j₁ m) = k₁ (I.i₁ m))
  {l₀ : L₀ →+ L₀'} {l₁ : L₁ →+ L₁'} (hl₀ : φ.IsBaseChangeMap l₀) (hl₁ : φ.IsBaseChangeMap l₁)
  (hl : ∀ m, e₂ (l₀ m) = l₁ (e' m)) (hi₀' : ∀ m, J'.i₀ (j₀ m) = l₀ (I'.i₀ m))
  (hi₁' : ∀ m, J'.i₁ (j₁ m) = l₁ (I'.i₁ m))
  {q : T →ₛₗ[φ] U} {q' : T' →ₛₗ[φ] U'}
  (hq : ∀ (x : Submodule.comap d' (LinearMap.range I.i₁))
    (h : k₀ (x : N₀) ∈ Submodule.comap d₂ (LinearMap.range J.i₁)),
    Q.cls ⟨k₀ x, h⟩ = q (P.cls x))
  (hq' : ∀ (x : Submodule.comap e' (LinearMap.range I'.i₁))
    (h : l₀ (x : L₀) ∈ Submodule.comap e₂ (LinearMap.range J'.i₁)),
    Q'.cls ⟨l₀ x, h⟩ = q' (P'.cls x))
  (γ : Basis (Fin n) S U) (hγ : ∀ i, γ i = q (β i))
  (γ' : Basis (Fin n) S U') (hγ' : ∀ i, γ' i = q' (β' i))
  [Module.Projective R N₁] [Module.Projective R L₁]

omit [AddCommGroup M₀] [AddCommGroup M₁] [Module R M₀] [Module R M₁] [Module.Projective R N₁]
  [Module.Projective R L₁] in
include hγ in
/-- The determinant in the image of a basis is the image of the determinant. -/
theorem topDet_semilinearMap (x : ⋀[R]^n T) :
    topDet γ (semilinearMap φ n q x) = φ (topDet β x) := by
  induction (ιMulti_span R n T).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [semilinearMap_ιMulti, topDet_ιMulti, topDet_ιMulti, Basis.det_apply, Basis.det_apply,
      RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply,
      Function.comp_apply]
    have e : q (v j) = ∑ l, φ (β.repr (v j) l) • γ l := by
      simp only [hγ, ← map_smulₛₗ, ← map_sum, β.sum_repr]
    rw [e, γ.repr_sum_self]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [map_smulₛₗ, hx]

include hk₀ hk₁ hk hi₀ hi₁ hl₀ hl₁ hl hi₀' hi₁' hq hq' hγ hγ' in
/-- **The ratio goes to that of the images.** -/
theorem semilinearMap_ratioMap (ha : (imageApprox hj₁ hj a.1).IsQuis) (x : ⋀[R]^n T) :
    semilinearMap φ n q' (ratioMap P P' a b b' β β' x) =
      ratioMap Q Q' ⟨_, ha⟩ ⟨_, Approx.isQuis_mapAlong hk₀ hk₁ hk b.2⟩
        ⟨_, Approx.isQuis_mapAlong hl₀ hl₁ hl b'.2⟩ γ γ' (semilinearMap φ n q x) := by
  have hP := twistScalar_imageApprox hj₁ hj P Q hk₀ hk₁ hk hi₀ hi₁ hq β γ hγ a ha b
  have hP' := twistScalar_imageApprox hj₁ hj P' Q' hl₀ hl₁ hl hi₀' hi₁' hq' β' γ' hγ' a ha b'
  refine (Q'.isUnit_twistScalar ⟨_, ha⟩ ⟨_, Approx.isQuis_mapAlong hl₀ hl₁ hl b'.2⟩
    γ').smul_left_cancel.1 ?_
  rw [twistScalar_smul_ratioMap, hP', hP, ← map_smulₛₗ, twistScalar_smul_ratioMap,
    map_smulₛₗ, semilinearMap_ιMulti, topDet_semilinearMap β γ hγ, map_mul]
  congr 2
  exact funext fun i => (hγ' i).symm

end Image

section Tower

/-- The scalar along an identification of the classes. -/
theorem twistScalar_congr {W : Type u} [AddCommGroup W] [Module R W] (Q : Classes I W)
    (ε : T ≃ₗ[R] W) (hε : ∀ x, Q.cls x = ε (P.cls x)) :
    Q.twistScalar a b (β.map ε) = P.twistScalar a b β := by
  obtain ⟨F, hF⟩ := P.exists_framing a β
  rw [P.twistScalar_eq b hF, Q.twistScalar_eq b (β := β.map ε) (F := F) fun j => ?_]
  obtain ⟨h, hh⟩ := hF j
  exact ⟨h, by rw [hε, hh, Basis.map_apply]⟩

/-- Renumbering a basis multiplies the scalar by a sign that depends on the renumbering only. -/
theorem exists_twistScalar_reindex {n' : ℕ} (σ : Fin n ≃ Fin n') :
    ∃ s : ℤˣ, ∀ {X₀ X₁ Y₀ Y₁ : Type u} [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup Y₀]
      [AddCommGroup Y₁] [Module R X₀] [Module R X₁] [Module R Y₀] [Module R Y₁]
      {δ : X₀ →ₗ[R] X₁} {δ' : Y₀ →ₗ[R] Y₁} {K : Inclusion δ δ'} {W : Type u} [AddCommGroup W]
      [Module R W] (Q : Classes K W) (a : Res δ) (b : Res δ') (β : Basis (Fin n) R W),
      Q.twistScalar a b (β.reindex σ) = s • Q.twistScalar a b β := by
  obtain rfl : n = n' := by simpa using Fintype.card_congr σ
  refine ⟨Equiv.Perm.sign (σ : Equiv.Perm (Fin n)), fun Q a b β => ?_⟩
  have h := det_mul_twistScalar Q a b (β.reindex σ) β β
  rw [β.det_self, one_mul, Basis.det_reindex,
    AlternatingMap.map_perm, β.det_self]
    at h
  rw [← h, smul_mul_assoc, one_mul, smul_smul, Int.units_mul_self, one_smul]

variable {X₀ X₁ : Type u} [AddCommGroup X₀] [AddCommGroup X₁] [Module R X₀] [Module R X₁]
  {d'' : X₀ →ₗ[R] X₁} {J : Inclusion d'' d} {L : Inclusion d'' d'} {L' : Inclusion d'' e'}
  {W W' : Type u} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  (Pc : Classes L W) (Pc' : Classes L' W') {q : W →ₗ[R] T} {q' : W' →ₗ[R] T'}
  (hL₀ : ∀ m, L.i₀ m = I.i₀ (J.i₀ m)) (hL₁ : ∀ m, L.i₁ m = I.i₁ (J.i₁ m))
  (hL₀' : ∀ m, L'.i₀ m = I'.i₀ (J.i₀ m)) (hL₁' : ∀ m, L'.i₁ m = I'.i₁ (J.i₁ m))
  (hq : ∀ (x : Submodule.comap d' (LinearMap.range L.i₁))
    (h : (x : N₀) ∈ Submodule.comap d' (LinearMap.range I.i₁)), P.cls ⟨x, h⟩ = q (Pc.cls x))
  (hq' : ∀ (x : Submodule.comap e' (LinearMap.range L'.i₁))
    (h : (x : L₀) ∈ Submodule.comap e' (LinearMap.range I'.i₁)), P'.cls ⟨x, h⟩ = q' (Pc'.cls x))
  (ε : LinearMap.ker q ≃ₗ[R] LinearMap.ker q')
  (hε : ∀ x, (kerClasses P' Pc' hL₀' hL₁' hq').cls x =
    ε ((kerClasses P Pc hL₀ hL₁ hq).cls x))
  {m : ℕ} (ξ : Basis (Fin m) R (LinearMap.ker q))
  (δ : Basis (Fin (m + n)) R W) (hδ₁ : ∀ i, δ (Fin.castAdd n i) = (ξ i : W))
  (hδ₂ : ∀ j, q (δ (Fin.natAdd m j)) = β j)
  (δ' : Basis (Fin (m + n)) R W') (hδ₁' : ∀ i, δ' (Fin.castAdd n i) = (ε (ξ i) : W'))
  (hδ₂' : ∀ j, q' (δ' (Fin.natAdd m j)) = β' j)

include hε hδ₁ hδ₂ hδ₁' hδ₂' in
/-- **The ratios of a lattice and of a smaller one correspond** by wedging with the classes
between them. -/
theorem carriesWedge_ratioMap (a'' : Res d'') :
    CarriesWedge q q' ε (ratioMap P P' a b b' β β')
      (ratioMap Pc Pc' a'' b b' (δ.reindex (finAddFlip : Fin (m + n) ≃ Fin (n + m)))
        (δ'.reindex finAddFlip)) := by
  have : Module.Finite R W := Module.Finite.of_basis δ
  have : Module.Free R W := Module.Free.of_basis δ
  have : Module.Finite R W' := Module.Finite.of_basis δ'
  have : Module.Free R W' := Module.Free.of_basis δ'
  have : Module.Finite R T := Module.Finite.of_basis β
  have : Module.Free R T := Module.Free.of_basis β
  have : Module.Finite R T' := Module.Finite.of_basis β'
  have : Module.Free R T' := Module.Free.of_basis β'
  intro x y w hxy
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (⋀[R]^(n + m) W')
    exact Subsingleton.elim _ _
  have hrk : ∀ {Z : Type u} [AddCommGroup Z] [Module R Z] {l : ℕ} (ζ : Basis (Fin l) R Z)
      (p : PrimeSpectrum R), Module.rankAtStalk (R := R) Z p = l := fun {Z} _ _ {l} ζ p => by
    have := Module.Free.of_basis ζ
    rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis ζ, Fintype.card_fin,
      Pi.natCast_apply, Nat.cast_id]
  have hsurj : Function.Surjective q := fun t => ⟨∑ j, β.repr t j • δ (Fin.natAdd m j), by
    simp [map_sum, hδ₂, β.sum_repr]⟩
  have hsurj' : Function.Surjective q' := fun t => ⟨∑ j, β'.repr t j • δ' (Fin.natAdd m j), by
    simp [map_sum, hδ₂', β'.sum_repr]⟩
  set ρ := P.twistScalar a b β * Ring.inverse (P'.twistScalar a b' β') with hρ
  have hratio : ρ = Pc.twistScalar a'' b (δ.reindex (finAddFlip : Fin (m + n) ≃ Fin (n + m))) *
      Ring.inverse (Pc'.twistScalar a'' b' (δ'.reindex finAddFlip)) := by
    obtain ⟨s, hs⟩ := exists_twistScalar_reindex (R := R)
      (finAddFlip : Fin (m + n) ≃ Fin (n + m))
    have hg : (kerClasses P' Pc' hL₀' hL₁' hq').twistScalar a'' a (ξ.map ε) =
        (kerClasses P Pc hL₀ hL₁ hq).twistScalar a'' a ξ :=
      twistScalar_congr _ _ _ _ _ ε hε
    rw [hs, hs, twistScalar_tower P Pc hL₀ hL₁ hq ξ β δ hδ₁ hδ₂ a'' a b,
      twistScalar_tower P' Pc' hL₀' hL₁' hq' (ξ.map ε) β' δ'
        (fun i => (hδ₁' i).trans (by rw [Basis.map_apply])) hδ₂' a'' a b', hg]
    set κ := (kerClasses P Pc hL₀ hL₁ hq).twistScalar a'' a ξ
    have hκ : IsUnit κ := Classes.isUnit_twistScalar _ _ _ _
    rw [hρ, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    refine (P'.isUnit_twistScalar a b' β').mul_right_cancel ?_
    rw [mul_assoc, Ring.inverse_mul_cancel _ (P'.isUnit_twistScalar a b' β'), mul_one]
    have hs' : IsUnit (((s : ℤ) : R) * (κ * P'.twistScalar a b' β')) :=
      ((s.isUnit.map (Int.castRingHom R))).mul (hκ.mul (P'.isUnit_twistScalar a b' β'))
    refine hs'.mul_right_cancel ?_
    linear_combination (P'.twistScalar a b' β' * ((s : ℤ) : R) * κ * P.twistScalar a b β) *
      (Ring.inverse_mul_cancel _ hs').symm
  have hflip₀ : ∀ i : Fin n,
      (finAddFlip : Fin (m + n) ≃ Fin (n + m)).symm (Fin.castAdd m i) = Fin.natAdd m i :=
    fun i => (Equiv.symm_apply_eq _).2 (by simp)
  have hflip₁ : ∀ i : Fin m,
      (finAddFlip : Fin (m + n) ≃ Fin (n + m)).symm (Fin.natAdd n i) = Fin.castAdd n i :=
    fun i => (Equiv.symm_apply_eq _).2 (by simp)
  have hδx : ∀ i, (δ.reindex (finAddFlip : Fin (m + n) ≃ Fin (n + m))) i =
      Fin.append (fun j => δ (Fin.natAdd m j)) (fun i => (ξ i : W)) i :=
    Fin.addCases (fun i => by rw [Basis.reindex_apply, hflip₀, Fin.append_left])
      (fun i => by rw [Basis.reindex_apply, hflip₁, Fin.append_right, hδ₁])
  have hδy : ∀ i, (δ'.reindex (finAddFlip : Fin (m + n) ≃ Fin (n + m))) i =
      Fin.append (fun j => δ' (Fin.natAdd m j)) (fun i => (ε (ξ i) : W')) i :=
    Fin.addCases (fun i => by rw [Basis.reindex_apply, hflip₀, Fin.append_left])
      (fun i => by rw [Basis.reindex_apply, hflip₁, Fin.append_right, hδ₁'])
  -- the vectors of the kernel are multiples of the basis
  have hw : ∀ {Z : Type u} [AddCommGroup Z] [Module R Z] (f : LinearMap.ker q →ₗ[R] Z)
      (z : ⋀[R]^n Z),
      wedgeRight n (f ∘ w) z = ξ.det w • wedgeRight n (f ∘ ξ) z := fun {Z} _ _ f z => by
    refine ((sum_smul_wedgeRight (ι := PUnit.{1}) (fun _ => ξ.det w) (fun _ => f ∘ ξ) (f ∘ w)
      ?_ z).symm).trans (by simp)
    have := congrArg (exteriorPower.map m f) (ιMulti_eq_det_smul ξ w)
    simpa only [map_smul, map_apply_ιMulti, Finset.univ_unique, Finset.sum_singleton] using
      this.symm
  have hx' : wedgeRight n (fun i => (w i : W)) x =
      (ξ.det w * topDet β (exteriorPower.map n q x)) •
        ιMulti R (n + m) (δ.reindex (finAddFlip : Fin (m + n) ≃ Fin (n + m))) := by
    rw [show (fun i => (w i : W)) = (LinearMap.ker q).subtype ∘ w from rfl, hw,
      wedgeRight_eq_of_map_eq hsurj (fun p => (hrk δ p).trans (add_comm m n)) (hrk β)
        (x' := topDet β (exteriorPower.map n q x) • ιMulti R n fun j => δ (Fin.natAdd m j))
        (by rw [map_smul, map_apply_ιMulti, show q ∘ (fun j => δ (Fin.natAdd m j)) = β from
          funext hδ₂, topDet_smul_ιMulti]) (w := (LinearMap.ker q).subtype ∘ ξ) fun i => (ξ i).2,
      map_smul, wedgeRight_ιMulti, smul_smul, funext hδx]
    rfl
  rw [hx', map_smul, ratioMap, LinearMap.smul_apply, LinearMap.smulRight_apply, topDet_ιMulti,
    Basis.det_self, one_smul, ← hratio]
  rw [ratioMap, ← hρ, LinearMap.smul_apply, LinearMap.smulRight_apply] at hxy
  rw [show (fun i => (ε (w i) : W')) = ((LinearMap.ker q').subtype ∘ₗ ε.toLinearMap) ∘ w from rfl,
    hw, wedgeRight_eq_of_map_eq hsurj' (fun p => (hrk δ' p).trans (add_comm m n)) (hrk β')
      (x' := (ρ * topDet β (exteriorPower.map n q x)) • ιMulti R n fun j => δ' (Fin.natAdd m j))
      (by rw [map_smul, map_apply_ιMulti, show q' ∘ (fun j => δ' (Fin.natAdd m j)) = β' from
        funext hδ₂', ← hxy, smul_smul])
      (w := ((LinearMap.ker q').subtype ∘ₗ ε.toLinearMap) ∘ ξ) fun i => (ε (ξ i)).2,
    map_smul, wedgeRight_ιMulti, smul_smul, smul_smul, funext hδy]
  show _ = (_ : R) • ιMulti R (n + m) (Fin.append (fun j => δ' (Fin.natAdd m j))
    fun i => (ε (ξ i) : W'))
  congr 1
  ring

end Tower

end LanglandsSpectral

end
