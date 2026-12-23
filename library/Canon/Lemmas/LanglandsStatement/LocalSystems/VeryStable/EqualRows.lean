/-
Torsors over a valuation ring with one adjoint bundle.
-/
import Canon.Lemmas.AffineGroup.IntegralPoint
import Canon.Lemmas.AffineGroup.Torsor.PointTranslation
import Canon.Lemmas.AffineGroup.Torsor.RowPoints
import Canon.Lemmas.RingTheory.Valuation.FlatPoints
import Canon.Lemmas.SatakeTheory.VacuumChart.VerticalFields

/-!
# Torsors over a valuation ring with one adjoint bundle

Two torsors under a reductive group over a valuation ring agree over the field of fractions.  They
agree over the valuation ring if their adjoint bundles and the line bundles of the characters do:
over a larger valuation ring both have points, which differ by a point of the group, and this point
is integral.

## Main results

* `HopfAlgebra.AffineTorsor.exists_apply_eq_of_mapRows`: functions on the first torsor are functions
  on the second one.
-/

open TensorProduct WithConv Module
open HopfAlgebra (PointDerivation adjointCoact antipode)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {n : ℕ}
  {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)} {𝒪 F : Type u} [CommRing 𝒪]
  [IsDomain 𝒪] [ValuationRing 𝒪] [Algebra k 𝒪] [Field F] [Algebra k F] [Algebra 𝒪 F]
  [IsFractionRing 𝒪 F] [IsScalarTower k 𝒪 F] {P₀ P : AffineTorsor k H 𝒪} {Q : AffineTorsor k H F}
  (f₀ : Hom (IsScalarTower.toAlgHom k 𝒪 F) P₀ Q) (f : Hom (IsScalarTower.toAlgHom k 𝒪 F) P Q)

/-- **Two torsors over a valuation ring** that agree over the field of fractions are equal if their
adjoint bundles and the line bundles of the characters are. -/
theorem exists_apply_eq_of_mapRows [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (h : Set.range (f₀.mapRows (c := fun i l ↦ antipode k (d l i))) =
      Set.range (f.mapRows (c := fun i l ↦ antipode k (d l i))))
    (hχ : ∀ χ, IsGroupLikeElem k χ → Set.range (f₀.mapRows (c := fun _ _ : Fin 1 ↦ χ)) ⊆
      Set.range (f.mapRows (c := fun _ _ : Fin 1 ↦ χ))) (a : P₀.A) :
    ∃ a', f.toAlgHom a' = f₀.toAlgHom a := by
  have := P₀.isTorsor.faithfullyFlat
  have := P.isTorsor.faithfullyFlat
  have : Module.FaithfullyFlat 𝒪 (P₀.A ⊗[𝒪] P.A) := .trans 𝒪 P₀.A _
  obtain ⟨K, _, V, φ, hφ, hφ'⟩ :=
    LanglandsStatement.exists_valuationSubring_of_faithfullyFlat 𝒪 (T := P₀.A ⊗[𝒪] P.A)
  let _ : Algebra k V := (φ.comp (algebraMap k (P₀.A ⊗[𝒪] P.A))).toAlgebra
  let _ : Algebra k K := (V.subtype.comp (algebraMap k V)).toAlgebra
  let ι : V →ₐ[k] K := { V.subtype with commutes' := fun _ ↦ rfl }
  let φk : P₀.A ⊗[𝒪] P.A →ₐ[k] V := { φ with commutes' := fun _ ↦ rfl }
  let p₀ : P₀.A →ₐ[k] V := φk.comp Algebra.TensorProduct.includeLeft
  let p : P.A →ₐ[k] V := φk.comp ((Algebra.TensorProduct.includeRight :
    P.A →ₐ[𝒪] P₀.A ⊗[𝒪] P.A).restrictScalars k)
  let φ₂ : 𝒪 →ₐ[k] V := φk.comp (IsScalarTower.toAlgHom k 𝒪 _)
  have hp₀ (b : 𝒪) : p₀ (algebraMap 𝒪 P₀.A b) = φ₂ b := rfl
  have hp (b : 𝒪) : p (algebraMap 𝒪 P.A b) = φ₂ b :=
    congrArg φk ((Algebra.TensorProduct.includeRight : P.A →ₐ[𝒪] P₀.A ⊗[𝒪] P.A).commutes b)
  have hι : Function.Injective ι := Subtype.val_injective
  have hi : Function.Injective (ι.comp φ₂) := hι.comp hφ
  let θ : F →ₐ[k] K := IsFractionRing.liftAlgHom hi
  have hψ (b : 𝒪) : θ (IsScalarTower.toAlgHom k 𝒪 F b) = ι (φ₂ b) :=
    IsFractionRing.lift_algebraMap hi b
  have hB (x : F) (y : V) (hxy : θ x = ι y) :
      ∃ b, IsScalarTower.toAlgHom k 𝒪 F b = x ∧ φ₂ b = y := by
    suffices h : ∃ b, IsScalarTower.toAlgHom k 𝒪 F b = x by
      obtain ⟨b, rfl⟩ := h
      exact ⟨b, rfl, hι ((hψ b).symm.trans hxy)⟩
    rcases ValuationRing.isInteger_or_isInteger 𝒪 x with h | ⟨b, hb⟩
    · exact h
    · by_cases hx : x = 0
      · exact ⟨0, by rw [map_zero, hx]⟩
      · have h1 : φ₂ b * y = 1 := hι <| by
          rw [map_mul, map_one, ← hψ, ← hxy, ← map_mul]
          exact (congrArg (θ <| · * x) hb).trans (by rw [inv_mul_cancel₀ hx, map_one])
        obtain ⟨c, hc⟩ := (hφ'.map_nonunit b (.of_mul_eq_one _ h1)).exists_right_inv
        refine ⟨c, ?_⟩
        have h2 : algebraMap 𝒪 F b * algebraMap 𝒪 F c = 1 := by rw [← map_mul, hc, map_one]
        rw [hb] at h2
        exact (eq_of_inv_mul_eq_one h2).symm
  -- the two points over the field of fractions and their translation
  obtain ⟨q₀, ⟨hq₀, hq₀'⟩, -⟩ := f₀.existsUnique_algHom (ι.comp p₀) θ fun b ↦ (hψ b).symm
  obtain ⟨q, ⟨hq, hq'⟩, -⟩ := f.existsUnique_algHom (ι.comp p) θ fun b ↦
    (congrArg ι (hp b)).trans (hψ b).symm
  have hqq (r : F) : q₀ (algebraMap F Q.A r) = q (algebraMap F Q.A r) :=
    (DFunLike.congr_fun hq₀' r).trans (DFunLike.congr_fun hq' r).symm
  let g := Q.isTorsor.translation q₀ q hqq
  have hg : Q.isAlgebraCoaction.act q₀ g = q := Q.isTorsor.act_translation q₀ q hqq
  let g' := Q.isTorsor.translation q q₀ fun r ↦ (hqq r).symm
  have hg' : Q.isAlgebraCoaction.act q g' = q₀ := Q.isTorsor.act_translation q q₀ _
  have hc := SatakeTheory.CoarseFunctor.isComatrix_antipode_adjoint hb
  have h1 : g' * g = 1 := (Q.isTorsor.existsUnique_act_eq q q fun _ ↦ rfl).unique
    (by rw [← Q.isAlgebraCoaction.act_act, hg', hg]) (Q.isAlgebraCoaction.act_one q)
  have h2 : toConv (g'.ofConv.comp (HopfAlgebra.antipodeAlgHom k H)) = g := by
    rw [← mul_one (toConv _), ← h1, ← mul_assoc,
      WithConv.comp_antipode_mul, one_mul]
  have hmem (x : H) : g.ofConv x ∈ V := by
    refine HopfAlgebra.apply_mem_of_adjoint_mem hH hb (fun r ↦ (algebraMap k V r).2) (fun i j ↦ ?_)
      (fun χ h3 ↦ ?_) x
    · obtain ⟨r, hr⟩ := apply_comatrix_mem hc h.ge hq hq₀ hg' j i
      have h4 : g'.ofConv (antipode k (d i j)) = g.ofConv (d i j) :=
        DFunLike.congr_fun (congrArg ofConv h2) (d i j)
      exact h4 ▸ hr ▸ r.2
    · have h4 : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦ χ :=
        ⟨fun _ _ ↦ by simp [h3.comul_eq_tmul_self], fun i j ↦ by
          simp [h3.counit_eq_one, Subsingleton.elim i j]⟩
      obtain ⟨r, hr⟩ := apply_comatrix_mem h4 (hχ χ h3) hq₀ hq hg 0 0
      exact hr ▸ r.2
  let gV : H →ₐ[k] V :=
    { g.ofConv.toRingHom.codRestrict V.toSubring hmem with
      commutes' := fun r ↦ Subtype.ext (g.ofConv.commutes r) }
  refine exists_apply_eq_of_translation hψ hB f₀ f (p₀ := p₀) (p := p) hp (g := toConv gV) (q := q)
    (DFunLike.congr_fun hq') hq ?_ a
  rw [← hg, P₀.isAlgebraCoaction.act_comp_of_isEquivariant Q.isAlgebraCoaction f₀.isEquivariant,
    hq₀]
  rfl

end HopfAlgebra.AffineTorsor
