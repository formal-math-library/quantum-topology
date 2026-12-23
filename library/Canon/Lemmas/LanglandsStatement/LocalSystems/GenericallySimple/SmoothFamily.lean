/-
Families of bundles with connection with a simple member.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.AdjointDuality
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConnectionSpace
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConstantSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.KodairaSpencer
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Semicontinuity
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.VersalSections
import Canon.Lemmas.RingTheory.Derivation.Codimension
import Canon.Lemmas.RingTheory.RegularLocal.SmoothDomain

/-!
# Families of bundles with connection that have a simple member

Every bundle with connection on two charts whose bundle comes from a smooth chart of the stack of
bundles lies in a family over a smooth domain that has a member over the ground field with no
infinitesimal automorphisms but the central ones.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_quotient_span_isKodairaSpencer_le`: the classes
  that are not deformations over the field are not more than the derivations that do not extend.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_versal_family_of_connection`: a family with a
  versal generic member.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_smooth_family_of_connection`: **the family**.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- The derivations of an algebra of finite type with values in a field are finite-dimensional. -/
private theorem Derivation.finite_field {k A F : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] :
    Module.Finite F (Derivation k A F) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let φ : Derivation k A F →ₗ[F] ↥s → F :=
    { toFun := fun D x ↦ D x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective φ fun D D' h ↦ Derivation.ext_of_adjoin_eq_top _ hs fun x hx ↦
    congrFun h ⟨x, hx⟩

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)} [Algebra.FiniteType k H]
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}

theorem Hom.IsKodairaSpencer.sum {ι : Type*} {s : Finset ι} {f : R →ₐ[k] R'} {h : Hom f T T'}
    {w : ι → R →ₗ[k] R'} {κ : ι → T'.P.rows fun i l ↦ antipode k (d l i)}
    (hκ : ∀ i ∈ s, h.IsKodairaSpencer hb (w i) (κ i)) :
    h.IsKodairaSpencer hb (∑ i ∈ s, w i) (∑ i ∈ s, κ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Hom.isKodairaSpencer_zero_iff.2 (Submodule.zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hκ i (by simp)).add (ih fun j hj ↦ hκ j (by simp [hj]))

variable {L : Type u} [Field L] [Algebra k L] {Q : TwoChartTorsor H C L}

/-- **Classes without a deformation.** If all classes are those of derivations of the parameters,
then those which are not classes of derivations of the field are not more than the derivations of
the parameters that do not extend to the field. -/
theorem finrank_quotient_span_isKodairaSpencer_le [Algebra R L] [IsScalarTower k R L]
    [Algebra.FiniteType k R] (h : Hom (IsScalarTower.toAlgHom k R L) T Q)
    (hT : ∀ κ : Q.P.rows fun i l ↦ antipode k (d l i), ∃ w : R →ₗ[k] L,
      (∀ r s, w (r * s) = algebraMap R L r * w s + algebraMap R L s * w r) ∧
        h.IsKodairaSpencer hb w κ) :
    finrank L (Q.P.rows (fun i l ↦ antipode k (d l i)) ⧸
        Submodule.span L {κ | ∃ D : Derivation k L L, (Hom.id Q).IsKodairaSpencer hb D κ}) ≤
      finrank L (Derivation k R L ⧸ Derivation.restricted k R L) := by
  let V := Submodule.span L {κ | ∃ D : Derivation k L L, (Hom.id Q).IsKodairaSpencer hb D κ}
  choose w hw hκ using hT
  let D (κ) : Derivation k R L := Derivation.mk' (w κ) fun r s ↦ by
    simpa [Algebra.smul_def] using hw κ r s
  have : Module.Finite L (Derivation k R L) := Derivation.finite_field
  by_cases hfin : Module.Finite L (_ ⧸ V)
  · let e := Module.finBasis L (_ ⧸ V)
    choose κ he using fun i ↦ V.mkQ_surjective (e i)
    have h1 : LinearIndependent L fun i ↦ (Derivation.restricted k R L).mkQ (D (κ i)) := by
      refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
      have h2 : ∑ i, g i • D (κ i) ∈ Derivation.restricted k R L := by
        rw [← Submodule.ker_mkQ (Derivation.restricted k R L), LinearMap.mem_ker]
        simpa using hg
      obtain ⟨D₀, hD₀⟩ := h2
      have h3 : (Hom.id Q).IsKodairaSpencer hb D₀ (∑ i, g i • κ i) := by
        refine Hom.IsKodairaSpencer.extend (h := h) ?_
        have h4 : (D₀ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k R L).toLinearMap =
            ∑ i, g i • w (κ i) := LinearMap.ext fun a ↦ by
          have h5 : ⇑(∑ i, g i • D (κ i)) = ∑ i, ⇑(g i • D (κ i)) :=
            map_sum Derivation.coeFnAddMonoidHom _ _
          simpa [h5, D] using (hD₀ a).symm
        rw [h4]
        exact .sum fun i _ ↦ (hκ (κ i)).smul (g i)
      refine Fintype.linearIndependent_iff.1 e.linearIndependent g ?_
      simp_rw [← he, ← map_smul, ← map_sum]
      exact (Submodule.Quotient.mk_eq_zero V).2 (Submodule.subset_span ⟨D₀, h3⟩)
    simpa [V] using h1.fintype_card_le_finrank
  · exact (finrank_of_not_finite hfin).trans_le (Nat.zero_le _)

/-- If the derivations of the parameters extend to the field, all classes are those of derivations
of the field. -/
theorem exists_isKodairaSpencer_of_finrank_eq_zero [Algebra R L] [IsScalarTower k R L]
    [Algebra.FiniteType k R] (h : Hom (IsScalarTower.toAlgHom k R L) T Q)
    (hT : ∀ κ : Q.P.rows fun i l ↦ antipode k (d l i), ∃ w : R →ₗ[k] L,
      (∀ r s, w (r * s) = algebraMap R L r * w s + algebraMap R L s * w r) ∧
        h.IsKodairaSpencer hb w κ)
    (h₀ : finrank L (Derivation k R L ⧸ Derivation.restricted k R L) = 0)
    (κ : Q.P.rows fun i l ↦ antipode k (d l i)) :
    ∃ D : Derivation k L L, (Hom.id Q).IsKodairaSpencer hb D κ := by
  have : Module.Finite L (Derivation k R L) := Derivation.finite_field
  obtain ⟨w, hw, hκ⟩ := hT κ
  let D : Derivation k R L := Derivation.mk' w fun r s ↦ by simpa [Algebra.smul_def] using hw r s
  have := Module.finrank_zero_iff.1 h₀
  obtain ⟨D₀, hD₀⟩ : D ∈ Derivation.restricted k R L :=
    (Submodule.Quotient.subsingleton_iff.1 this).ge trivial
  have h₁ : (D₀ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k R L).toLinearMap = w :=
    LinearMap.ext fun a ↦ (hD₀ a).symm
  exact ⟨D₀, Hom.IsKodairaSpencer.extend (h := h) (h₁ ▸ hκ)⟩

variable [IsAlgClosed k] [CharZero k] [IsDomain R] [Algebra.Smooth k R] [IsAlgClosed L]
  [ConnectedSpace (PrimeSpectrum H)] {E : C.CoordinateFields} {ρ : C.A →ₗ[k] k}

omit [IsAlgClosed L] in
/-- **A bundle with connection is in a family with a versal generic member**, if its bundle is in a
family over a smooth domain in which all classes are those of derivations. -/
theorem exists_versal_family_of_connection (hH : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (hT : ∀ {L : Type u} [Field L] [Algebra k L] {ψ : R →ₐ[k] L} {TL : TwoChartTorsor H C L}
      (h : Hom ψ T TL) (κ : TL.P.rows fun i l ↦ antipode k (d l i)), ∃ w : R →ₗ[k] L,
        (∀ r s, w (r * s) = ψ r * w s + ψ s * w r) ∧ h.IsKodairaSpencer hb w κ)
    (hE : E.IsDual) (hρ : E.IsResidue ρ) {φ : R →ₐ[k] L} (h : Hom φ T Q) (A : Q.Connection E) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (ψ : R →ₐ[k] B) (TB : TwoChartTorsor H C B) (_ : Hom ψ T TB) (AB : TB.Connection E)
      (x : B →ₐ[k] L) (hx : Hom x TB Q), hx.Carries AB A ∧
      ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (θ : B →ₐ[k] K)
        (TK : TwoChartTorsor H C K) (_ : Hom θ TB TK), Function.Injective θ ∧
        finrank K (LinearMap.ker (TK.cechBase (fun i l ↦ antipode k (d l i)) 0)) =
          finrank k (LieAlgebra.center k (PointDerivation k H)) ∧
        ∀ κ, ∃ D : Derivation k K K, (Hom.id TK).IsKodairaSpencer hb D κ := by
  obtain ⟨B, _, _, _, _, _, _, TB, hTB, AB, x, hx, hA, hB⟩ :=
    exists_domain_of_connection hH hb hρ h A
  let K := AlgebraicClosure (FractionRing B)
  have hBK : Function.Injective (algebraMap B K) := by
    rw [IsScalarTower.algebraMap_eq B (FractionRing B) K]
    exact (algebraMap (FractionRing B) K).injective.comp (IsFractionRing.injective B _)
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hBK
  obtain ⟨TK, ⟨hK⟩⟩ := TB.exists_hom (IsScalarTower.toAlgHom k B K)
  let hR := (hK.comp hTB).copy (f' := IsScalarTower.toAlgHom k R K) (AlgHom.ext fun r ↦
    IsScalarTower.algebraMap_apply R B K r)
  have hTK := hT (ψ := IsScalarTower.toAlgHom k R K) hR
  have h₁ := (hB K TK hK).trans_eq (finrank_quotient_scaledCech hH hb hE)
  have h₂ := finrank_sections_eq_of_finrank_le (hb := hb) hH hg ((Nat.add_le_add_right
    (finrank_quotient_span_isKodairaSpencer_le hR hTK) _).trans h₁)
  exact ⟨B, _, ‹_›, _, ‹_›, _, TB, hTB, AB, x, hx, hA, K, _, inferInstance, _, _, TK, hK, hBK, h₂,
    exists_isKodairaSpencer_of_finrank_eq_zero hR hTK (by lia)⟩

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- A member of a family is in a smooth family with a member over the ground field where a given
function does not vanish. -/
theorem Hom.Carries.exists_smooth_family {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] {TB : TwoChartTorsor H C B} {AB : TB.Connection E} {x : B →ₐ[k] L}
    {hx : Hom x TB Q} {A : Q.Connection E} (hA : hx.Carries AB A) {g : B} (hg : g ≠ 0) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (TS : TwoChartTorsor H C S) (AS : TS.Connection E) (x : S →ₐ[k] L) (hx : Hom x TS Q)
      (y : S →ₐ[k] k) (T₀ : TwoChartTorsor H C k) (A₀ : T₀.Connection E) (hy : Hom y TS T₀),
      hx.Carries AS A ∧ hy.Carries AS A₀ ∧ ∃ (z : B →ₐ[k] k) (_ : Hom z TB T₀), z g ≠ 0 := by
  obtain ⟨S, _, _, _, _, q, y, hy, hqg⟩ := Algebra.exists_smooth_domain_through x hg
  obtain ⟨TS, ⟨hS⟩⟩ := TB.exists_hom q
  obtain ⟨AS, hAS⟩ := hS.exists_carries AB
  obtain ⟨hSQ, e⟩ := hS.exists_factor hy.symm hx
  obtain ⟨z, hz⟩ : ∃ z : S →ₐ[k] k, z (q g) ≠ 0 := not_forall.1 fun h ↦
    hqg (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth h)
  obtain ⟨T₀, ⟨h₀⟩⟩ := TS.exists_hom z
  obtain ⟨A₀, hA₀⟩ := h₀.exists_carries AS
  exact ⟨S, _, ‹_›, _, ‹_›, TS, AS, y, hSQ, z, T₀, A₀, h₀, hAS.of_comp e hA, hA₀, _, h₀.comp hS, hz⟩

/-- **Every bundle with connection is in a smooth family with a simple member**, if its bundle is
in a family over a smooth domain in which all classes are those of derivations. -/
theorem exists_smooth_family_of_connection (hH : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)))
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (hT : ∀ {L : Type u} [Field L] [Algebra k L] {ψ : R →ₐ[k] L} {TL : TwoChartTorsor H C L}
      (h : Hom ψ T TL) (κ : TL.P.rows fun i l ↦ antipode k (d l i)), ∃ w : R →ₗ[k] L,
        (∀ r s, w (r * s) = ψ r * w s + ψ s * w r) ∧ h.IsKodairaSpencer hb w κ)
    (hE : E.IsDual) (hρ : E.IsResidue ρ) {φ : R →ₐ[k] L} (h : Hom φ T Q) (A : Q.Connection E) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (TS : TwoChartTorsor H C S) (AS : TS.Connection E) (x : S →ₐ[k] L) (hx : Hom x TS Q)
      (y : S →ₐ[k] k) (T₀ : TwoChartTorsor H C k) (A₀ : T₀.Connection E) (hy : Hom y TS T₀),
      hx.Carries AS A ∧ hy.Carries AS A₀ ∧ (∃ z : R →ₐ[k] k, Nonempty (Hom z T T₀)) ∧
        finrank k (LinearMap.ker (T₀.cechBase (fun i l ↦ antipode k (d l i)) 0)) =
          finrank k (LieAlgebra.center k (PointDerivation k H)) := by
  obtain ⟨B, _, _, _, _, ψ, TB, hTB, AB, x, hx, hA, K, _, _, _, θ, TK, hK, hθ, h₁, -⟩ :=
    exists_versal_family_of_connection hH hg hb hT hE hρ h A
  have hd := FDComod.isComatrix_of_coact (M := HopfAlgebra.adjointComodule k H) hb
  obtain ⟨g, hg₀, hle⟩ := exists_forall_finrank_sections_le hd.transpose_antipode hK
  obtain ⟨S, _, _, _, _, TS, AS, x, hx, y, T₀, A₀, hy, hA, hA₀, z, h₀, hz⟩ :=
    hA.exists_smooth_family (ne_zero_of_map hg₀)
  exact ⟨S, _, ‹_›, _, ‹_›, TS, AS, x, hx, y, T₀, A₀, hy, hA, hA₀, ⟨_, ⟨h₀.comp hTB⟩⟩,
    le_antisymm ((hle k z T₀ h₀ hz).trans_eq h₁) (T₀.finrank_center_le_finrank_sections hb)⟩

end ClassicalLanglands.BunG.TwoChartTorsor
