/-
Data of instanton homology for a regular perturbation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideDetects
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideFull
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideInstantons
import Canon.Lemmas.FurtherProofs.Orbifold.Good.SmallSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.IndexModFour
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists

/-!
# Instanton homology for a regular perturbation

Let the perturbed Chern-Simons function of a bundle over a closed orbifold of dimension three have
non-degenerate critical connections.  Then there are data of instanton homology for this bundle with
the same classes of critical connections and the same degrees.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_floerSlice_of_isSlight`
-/

open scoped Manifold Quaternion NNReal
open Set
open FurtherProofs.InstantonKnot (pairSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}
  {S W : SliceTerm F} {R : ℕ → SliceTerm F} {c : ℕ → ℝ}

/-- Series of terms which vanish near the critical connections do not change the Hessians there. -/
private theorem hessian_add_eq (hW : SliceTerm.IsSeries R c W) (hR : ∀ i, S.IsDirection (R i))
    {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : S.IsCritical A) :
    (S + W).hessian hA.1 = S.hessian hA.1 := by
  have h (u : SmoothSection F.imaginaryPairs) :
      (S + W).deriv A (fun x => (u x).1.snd) = S.deriv A fun x => (u x).1.snd := by
    refine add_eq_left.2 (funext fun x => ?_)
    exact (hW.hasSum_deriv x hA.1 (isConnection_snd u)).unique
      (by simp [(hR _).deriv_eq_zero hA (isConnection_snd u), hasSum_zero])
  exact congrArg (F.hessian hA.1.1 + ·) (LinearMap.ext fun u => DFunLike.ext _ _ fun x =>
    Subtype.ext (congrArg (fun a => WithLp.toLp 2 (0, a)) (congrFun (h u) x)))

/-- Perturbations with the same critical connections and the same Hessians have the same degrees. -/
private theorem exists_equiv {N : SliceDatum (𝓡 3)} (hJ : IsLocallyDouble (𝓡 3) N.Slice)
    (hN : N.term.IsRegular) {S : SliceTerm N.bundle} (hS : S.IsRegular)
    (hc : ∀ A, S.IsCritical A ↔ N.term.IsCritical A)
    (hh : ∀ A (hA : N.term.IsCritical A), S.hessian hA.1 = N.term.hessian hA.1)
    {P : SliceDatum (𝓡 3)} (hP : P = { N with term := S }) :
    ∃ e : P.CriticalClass ≃ N.CriticalClass, ∀ δ : N.CriticalClass → ZMod 4, N.IsIndexDegree δ →
      P.IsIndexDegree (δ ∘ e) := by
  subst hP
  refine ⟨Quotient.congr (Equiv.subtypeEquivRight hc) fun _ _ => .rfl, fun δ hδ => ?_⟩
  obtain ⟨δ', hδ'⟩ := SliceDatum.exists_isIndexDegree (N := { N with term := S }) hS
    hJ.hasIndexStep dvd_rfl
  refine fun s t A R C hA hb hC h => (hδ' hA hb hC h).trans ?_
  obtain ⟨X, rfl⟩ := Quotient.exists_rep s
  obtain ⟨Y, rfl⟩ := Quotient.exists_rep t
  have h1 (S : SliceTerm N.bundle) : IsSliceFlow (F := N.bundle.imaginaryPairs) pairSymbol
      (S.hessian X.2.1) (S.hessian Y.2.1) (S.hessianFlow X.2.1 Y.2.1) :=
    ⟨_, _, (S.exists_isExtension_hessian X.2.1).choose_spec,
      (S.exists_isExtension_hessian Y.2.1).choose_spec, rfl⟩
  have h2 := h1 S
  rw [hh _ ((hc _).1 X.2), hh _ ((hc _).1 Y.2)] at h2
  exact (hδ'.hessianFlow_eq hS X Y).symm.trans ((congrArg Int.cast (h2.unique (h1 N.term))).trans
    (hδ.hessianFlow_eq hN ⟨X.1, (hc _).1 X.2⟩ ⟨Y.1, (hc _).1 Y.2⟩))

/-- **Data of instanton homology** exist for each bundle with a regular perturbation, if the local
groups have order at most two, the singular points have codimension two and there is a one-form
without zeros.  The classes of critical connections and their degrees are those of the given
perturbation, and the constant of the new one is almost at most twice that of the given one. -/
theorem SliceDatum.exists_floerSlice_of_isSlight {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    (hJ : IsLocallyDouble (𝓡 3) N.Slice)
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ)
    {w : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : (MetricBundle.trivial N.frame ℝ).forms.IsSmooth w) (hw0 : ∀ x, w x ≠ 0)
    (hN : N.term.IsSmoothTerm) (hr : N.term.IsRegular) {η : ℝ≥0} (hη : 0 < η) :
    ∃ (M : FloerSlice) (S : SliceTerm N.bundle) (e : M.Generator ≃ N.CriticalClass),
      M.datum = { N with term := S } ∧ S.bound ≤ 2 * N.term.bound + η ∧
        ∀ δ : N.CriticalClass → ZMod 4, N.IsIndexDegree δ → M.datum.IsIndexDegree (δ ∘ e) := by
  have : SecondCountableTopology N.Slice := secondCountableTopology_quotient (𝓡 3) N.Slice
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => N.bundle
  obtain ⟨V⟩ := hV ()
  have hV := V.isWide hU
  obtain ⟨D, R, hR, hD⟩ := hV.exists_isRegularWith_range hr
  obtain ⟨c, W, hW, hWη, hWc, h1, h2, h3⟩ := hr.exists_isSeries_bound_le hN
    (fun i => (hR i).1.toIsDirection) (half_pos hη)
  have hW' : (N.term + W).IsSmoothTerm := SliceTerm.isSmoothTerm_ofField (hN.add hW)
  let N' : SliceDatum (𝓡 3) := { N with term := N.term + W }
  have : ConnectedSpace N'.Slice := ‹ConnectedSpace N.Slice›
  have hw' : (MetricBundle.trivial N.frame ℝ).forms.IsSmooth fun x => ‖w x‖⁻¹ • w x :=
    InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
      (InstantonKnot.MetricBundle.IsSmoothAt.inv_norm_smul
        (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hw y) (hw0 _)).2
  obtain ⟨u, hu⟩ := exists_unitForm_of_isSmooth (N := N') hw' fun x => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 x))]
  obtain ⟨K, hK⟩ := exists_floerSlice (N := N') hJ hW' h1
    (fun X Y a ha => ha.isOntoAlong finrank_euclideanSpace_fin h1
      fun A hA => h3 A hA (hD _ hW' h1 h2 A hA)) hV.exists_countable_detects
    (exists_isClock hX h1) (u := u) (by rwa [UnitForm.IsSmooth, hu])
  obtain ⟨e, he⟩ := exists_equiv hJ hr h1 h2
    (fun A hA => hessian_add_eq hWc (fun i => (hR i).1.toIsDirection) hA) (congrArg Sigma.fst hK)
  refine ⟨K, N.term + W, e, congrArg Sigma.fst hK, ?_, he⟩
  calc N.term.bound + W.bound + (N.term.bound + W.bound)
      ≤ N.term.bound + η / 2 + (N.term.bound + η / 2) := by gcongr
    _ = 2 * N.term.bound + η := by rw [add_add_add_comm, add_halves, two_mul]

end FurtherProofs.Orbifold
