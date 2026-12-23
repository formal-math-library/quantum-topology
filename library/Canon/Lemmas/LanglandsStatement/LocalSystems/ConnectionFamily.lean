import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionTwoChart
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Families of bundles with connection lie in one chart

For an algebra `R` of finite type over `k` and a family of torsors on a curve whose fibre at every
`k`-point carries a connection, the twisted associated bundle has, near every prime of `R`, no
first cohomology and frames of sections of two successive twists, of numbers of members that
depend only on the curve and the representation. So one chart of the stack of bundles, which is
of finite type, receives all of them.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.IsFrame.finrank_sections`: the number of members of a
  frame over the ground field.
* `ClassicalLanglands.BunG.exists_forall_frames_of_connection`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian Function
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped TensorProduct

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}

/-- Over the ground field a frame has as many members as the dimension of the sections. -/
theorem TwoChartTorsor.IsFrame.finrank_sections {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
    {m : ℤ} {a : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c m v) :
    Module.finrank k (T.sections c m) = a := by
  have hsmul : ∀ (r : k) x, T.baseSMul c r x = r • x := fun r x => by
    refine Prod.ext ?_ ?_
    · change (r ⊗ₜ[k] (1 : C.A₀)) • x.1 = r • x.1
      rw [show r ⊗ₜ[k] (1 : C.A₀) = algebraMap k (k ⊗[k] C.A₀) r from rfl, algebraMap_smul]
    · change (r ⊗ₜ[k] (1 : C.A₁)) • x.2 = r • x.2
      rw [show r ⊗ₜ[k] (1 : C.A₁) = algebraMap k (k ⊗[k] C.A₁) r from rfl, algebraMap_smul]
  let F : (Fin a → k) →ₗ[k] T.sections c m :=
    Fintype.linearCombination k fun i => (⟨v i, hv.mem i⟩ : T.sections c m)
  have hF : ∀ r, (F r).1 = ∑ i, T.baseSMul c (r i) (v i) := fun r => by
    simp [F, Fintype.linearCombination_apply, hsmul]
  have hbij : Bijective F := ⟨fun r r' h => (hv.existsUnique _ (F r).2).unique (hF r).symm
      ((hF r').symm.trans (congrArg Subtype.val h.symm)),
    fun x => by
      obtain ⟨r, hr, -⟩ := hv.existsUnique x.1 x.2
      exact ⟨r, Subtype.ext ((hF r).trans hr)⟩⟩
  rw [← (LinearEquiv.ofBijective F hbij).finrank_eq, Module.finrank_fin_fun]

variable [IsAlgClosed k] [CharZero k] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- **Families with connections on their fibres lie in one chart of the stack of bundles.** -/
theorem exists_forall_frames_of_connection (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1) :
    ∃ (m : ℤ) (a b : ℕ), ∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
      (T : TwoChartTorsor H C.toTwoChartCurve R),
      (∀ x : R →ₐ[k] k, ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X)
        (_ : P.Connection) (T' : TwoChartTorsor H C.toTwoChartCurve k) (q₀ : _) (q₁ : _),
          IsRealisation (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))) T' q₀ q₁ ∧
            Nonempty (TwoChartTorsor.Hom x T T')) →
      ∀ (p : Ideal R) [p.IsPrime], ∃ g, g ∉ p ∧ ∀ (R' : Type u) [CommRing R'] [Algebra k R']
        (f : R →ₐ[k] R') (T' : TwoChartTorsor H C.toTwoChartCurve R'),
        TwoChartTorsor.Hom f T T' → IsUnit (f g) →
          Surjective (T'.cech c (m - 1)) ∧
            (∃ v : Fin a → _, T'.IsFrame c m v) ∧ ∃ w : Fin b → _, T'.IsFrame c (m - 1) w := by
  obtain ⟨m₀, hm₀⟩ := exists_forall_cech_of_connection C hc hdet
  obtain ⟨a, ha⟩ := hm₀ (m₀ + 1) (by omega)
  obtain ⟨b, hb⟩ := hm₀ m₀ le_rfl
  refine ⟨m₀ + 1, a, b, fun R _ _ _ T hT p _ => ?_⟩
  rw [add_sub_cancel_right]
  obtain ⟨M, hM, hpM⟩ := p.exists_le_maximal (‹p.IsPrime›.ne_top)
  let _ := Ideal.Quotient.field M
  have : Module.Finite k (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ M)
  let e : k ≃ₐ[k] R ⧸ M := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ M))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let x : R →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M)
  obtain ⟨P, Conn, T', q₀, q₁, hreal, ⟨hx⟩⟩ := hT x
  obtain ⟨hs, hdim⟩ := hb P Conn T' q₀ q₁ hreal
  obtain ⟨-, hdim'⟩ := ha P Conn T' q₀ q₁ hreal
  let ψ : k →ₐ[k] M.ResidueField := Algebra.ofId k M.ResidueField
  have hψ : IsScalarTower.toAlgHom k R M.ResidueField = ψ.comp x := by
    refine AlgHom.ext fun r => ?_
    change algebraMap (R ⧸ M) M.ResidueField (Ideal.Quotient.mk M r) = _
    rw [← e.apply_symm_apply (Ideal.Quotient.mk M r)]
    exact (IsScalarTower.algebraMap_apply k (R ⧸ M) M.ResidueField _).symm
  obtain ⟨T₀, ⟨hψ₀⟩⟩ := T'.exists_hom ψ
  have h₀ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R M.ResidueField) T T₀ :=
    hψ ▸ hψ₀.comp hx
  obtain ⟨g, hg, a', b', hgood⟩ := TwoChartTorsor.exists_frames_of_surjective_residue
    (m := m₀ + 1) hc M h₀ (by rw [add_sub_cancel_right]; exact hψ₀.surjective_cech hc hs)
  rw [add_sub_cancel_right] at hgood
  have hu : IsUnit (x g) := IsUnit.mk0 _ fun h => hg (Ideal.Quotient.eq_zero_iff_mem.1
    (e.symm.injective (h.trans (map_zero _).symm)))
  obtain ⟨-, ⟨v, hv⟩, w, hw⟩ := hgood k x T' hx hu
  obtain rfl : a' = a := hv.finrank_sections.symm.trans hdim'
  obtain rfl : b' = b := hw.finrank_sections.symm.trans hdim
  exact ⟨g, fun h => hg (hpM h), hgood⟩

end ClassicalLanglands.BunG
