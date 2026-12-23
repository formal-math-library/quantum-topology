/-
Charts of the bundle of the spaces `H¹(C, f^* O(-1))`.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChangeVectors
import Canon.Lemmas.GromovWitten.VirtualClass.FiniteQuotient
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionAction
import Canon.Lemmas.GromovWitten.VirtualClass.SubspaceChart

/-!
# Charts of the bundle of the spaces `H¹(C, f^* O(-1))`

The families of vectors of the spaces `H¹(C, f^* O(-1))` form a complex vector bundle over the
orbifold of stable maps `f` to the sphere.  Near a stable map it is the quotient, by the finite
group of renumberings, of a bundle over the stable curves that are marked by fibres.

## Main results

* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.exists_charts`.
-/

open Function Set Topology RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {ι : Type} {g n d : ℕ} {q : Fin 3 → OnePoint ℂ} {z₀ : ℂ}

section Action

variable [Finite ι]

/-- Multiples of families of linear forms on the differentials. -/
theorem smul_mk_fibreBundle (a : ℂ) {C : StableNodalCurve g (n + 3 * d)}
    (μ : (fibreBundle ι g n d).fibre C) :
    a • (.mk μ : (fibreBundle ι g n d).Total) = .mk (a • μ) :=
  congrArg CurveBundle.Total.mk (funext fun i => LinearMap.ext fun θ => (μ i).map_smul a θ)

/-- The numbers act on the families of linear forms on marked domains. -/
instance : MulAction ℂ (fibreVectors ι g n d q) where
  smul a x := ⟨a • x.1, by
    obtain ⟨x, hx⟩ := x
    obtain ⟨C, μ, rfl⟩ := CurveBundle.Total.exists_mk x
    exact hx⟩
  one_smul x := Subtype.ext (by
    obtain ⟨x, hx⟩ := x
    obtain ⟨C, μ, rfl⟩ := CurveBundle.Total.exists_mk x
    exact (smul_mk_fibreBundle 1 μ).trans (congrArg _ (one_smul ℂ μ)))
  mul_smul a b x := Subtype.ext (by
    obtain ⟨x, hx⟩ := x
    obtain ⟨C, μ, rfl⟩ := CurveBundle.Total.exists_mk x
    change (a * b) • CurveBundle.Total.mk μ = a • b • (.mk μ : (fibreBundle ι g n d).Total)
    rw [smul_mk_fibreBundle, smul_mk_fibreBundle, smul_mk_fibreBundle, mul_smul])

/-- The map to the families of vectors respects multiples. -/
theorem ofFibreVector_smul (hq : Injective q) (hd : 0 < d) (h0 : q 0 = z₀) (a : ℂ)
    (x : fibreVectors ι g n d q) : ofFibreVector h0 (a • x) = a • ofFibreVector h0 x := by
  obtain ⟨f, v, C, μ, h1, ⟨-, e, he, h2⟩, h3⟩ := (exists_isFibreVector_total h0 x).choose_spec
  have h4 : .mk v = ofFibreVector h0 x := h1
  rw [← h4]
  exact ofFibreVector_eq (v := a • v) (μ := a • μ) hq hd
    ⟨h0, e, he, fun i θ η hη => congrArg (a * ·) (h2 i θ η hη)⟩
    ((smul_mk_fibreBundle a μ).symm.trans (congrArg (a • ·) h3))

/-- The renumberings act on the classes of marked domains. -/
instance : MulAction (renumberings n d) (fibreClasses g n d q) where
  smul σ c := ⟨relabelMap g σ.1 c.1, by
    obtain ⟨f, C, hC, hc⟩ := c.2
    obtain ⟨e, he⟩ := isFibreCurve_iff.1 hC
    exact ⟨f, relabelMarks σ.1 C, isFibreCurve_iff.2 ⟨e, he.relabel σ⟩, by
      rw [← hc, relabelMap_mk (σ := σ.1)]⟩⟩
  one_smul c := Subtype.ext (relabelMap_one _)
  mul_smul σ τ c := Subtype.ext (relabelMap_mul σ.1 τ.1 _)

instance : ContinuousConstSMul (renumberings n d) (fibreClasses g n d q) :=
  ⟨fun σ => ((relabelMap g σ.1).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The renumberings act on the families of linear forms on marked domains. -/
instance : MulAction (renumberings n d) (fibreVectors ι g n d q) where
  smul σ x := ⟨σ • x.1, by
    have h := (σ • (⟨x.1.proj, x.2⟩ : fibreClasses g n d q)).2
    change (σ • x.1).proj ∈ fibreClasses g n d q
    rw [proj_renumbering_smul]
    exact h⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.1)

instance : ContinuousConstSMul (renumberings n d) (fibreVectors ι g n d q) :=
  ⟨fun σ => ((continuous_const_smul σ).comp continuous_subtype_val).subtype_mk _⟩

end Action

variable [Fintype ι] {r : ℕ}

namespace ObstructionBundle

/-- **The bundle of the spaces `H¹(C, f^* O(-1)) ^ ι` has charts** over the space of stable maps, in
which the families of vectors of a stable map are parametrised linearly. -/
theorem exists_chart (hd : 0 < d) (hr : r = Fintype.card ι * (g + d - 1)) (x : Moduli g n d) :
    ∃ (U : Type) (_ : TopologicalSpace U) (φ : C(U, Moduli g n d))
      (ψ : C(U × (Fin r → ℂ), ObstructionBundle ι g n d)), T2Space U ∧ x ∈ range φ ∧
        IsOrbibundleChart ⟨proj, continuous_proj hd⟩ φ ψ ∧
          ∀ u, ∃ (f : StableMap g n d) (E : (Fin r → ℂ) ≃ₗ[ℂ] (ι → f.Obstruction)),
            φ u = f.toModuli ∧ ∀ y, ψ (u, y) = .mk (E y) := by
  obtain rfl : Fintype.card (Σ _ : ι, Fin g ⊕ laterMarks (zeroMarks n d)) = r := by
    simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      card_laterMarks, card_zeroMarks, Finset.sum_const, Finset.card_univ, smul_eq_mul, hr,
      Nat.add_sub_assoc (Nat.one_le_iff_ne_zero.2 hd.ne')]
  obtain ⟨f₀, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, z₀, h0, hq, y, hy⟩ := exists_exists_ofFibreVector_eq hd (.mk (0 : ι → f₀.Obstruction))
  have := t2Space g (n + 3 * d)
  let p : C(fibreVectors ι g n d q, fibreClasses g n d q) := ⟨fun x => ⟨x.1.proj, x.2⟩,
    ((fibreBundle ι g n d).continuous_proj.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨U, _, φ, ψ, _, ⟨u₀, hu₀⟩, hψ, hL⟩ := (fibreBundle ι g n d).exists_isOrbibundleChart
    (fun _ => rfl) (by omega) (p := p) (i := Subtype.val) (j := Subtype.val) .subtypeVal .subtypeVal
    (fun _ _ => rfl) (fun _ => rfl)
    (fun x b h => ⟨⟨x, (congrArg (· ∈ fibreClasses g n d q) h).mpr b.2⟩, rfl⟩) (p y)
  have hp : ∀ u y, p (ψ (u, y)) = φ u := hψ.2.2.2.1
  have hφ (u : U) {C : StableNodalCurve g (n + 3 * d)} {L : _ → (fibreBundle ι g n d).fibre C}
      (h : ∀ y, (ψ (u, y)).1 = .mk (L y)) : StableNodalCurve.Moduli.mk C = φ u := by
    rw [← hp u 0]
    exact (congrArg CurveBundle.Total.proj (h 0)).symm
  let k : C(fibreVectors ι g n d q, ObstructionBundle ι g n d) :=
    ⟨ofFibreVector h0, continuous_ofFibreVector hq hd h0⟩
  obtain ⟨U', _, φ', ψ', hU', hx, hψ', hL'⟩ := hψ.exists_quotient (S := renumberings n d)
    (q := ⟨proj, continuous_proj hd⟩) (k := k)
    (l := ⟨ofFibreClass q, continuous_ofFibreClass hq hd⟩)
    (fun σ x => Subtype.ext (proj_renumbering_smul σ x.1)) (isOpenMap_ofFibreVector hq hd h0)
    (isOpenMap_ofFibreClass hq hd) (proj_ofFibreVector hq hd h0) (ofFibreVector_smul hq hd h0)
    (fun x y => (ofFibreVector_eq_iff hq hd h0).trans
      (exists_congr fun σ => (Subtype.ext_iff (a1 := σ • x)).symm))
    (fun x y => (ofFibreClass_eq_iff hq hd).trans ⟨fun ⟨σ, hσ, h⟩ => ⟨⟨σ, hσ⟩⁻¹, Subtype.ext h⟩,
      fun ⟨σ, h⟩ => ⟨σ⁻¹.1, σ⁻¹.2, congrArg Subtype.val h⟩⟩)
    (fun x hx => exists_ofFibreVector_eq hq hd h0 hx)
    (fun σ u v huv => by
      obtain ⟨C, L, hL₁⟩ := hL u
      obtain ⟨D, K, hK⟩ := hL v
      obtain ⟨A, hA⟩ := (fibreRenumbering ι g σ).exists_equiv (C := C) (D := D)
        (by rw [hφ u hL₁, hφ v hK, ← huv]; rfl)
      refine ⟨L.trans (A.trans K.symm), fun y => Subtype.ext ?_⟩
      refine (congrArg (σ • ·) (hL₁ y)).trans ((hA _).trans (.trans ?_ (hK _).symm))
      exact congrArg CurveBundle.Total.mk (K.apply_symm_apply _).symm) u₀
  have h₀ : ofFibreClass q (φ u₀) = f₀.toModuli := (congrArg _ hu₀).trans
    ((proj_ofFibreVector hq hd h0 y).symm.trans (congrArg proj hy))
  refine ⟨U', _, φ', ψ', hU', hx.imp fun _ h => h.trans h₀, hψ', fun u' => ?_⟩
  obtain ⟨u, L, hL₁⟩ := hL' u'
  obtain ⟨C, K, hK⟩ := hL u
  obtain ⟨f, D, hD, h⟩ := (φ u).2
  obtain ⟨e, he⟩ := isFibreCurve_iff.1 (hD.of_mk_eq ((hφ u hK).trans h.symm))
  have hE (y) : ψ' (u', y) = .mk fun i => (he.division h0).dualMap (K (L y) i) :=
    (hL₁ y).trans (ofFibreVector_eq hq hd (he.isFibreVector h0 _) (hK _).symm)
  exact ⟨f, L.trans (K.trans (.piCongrRight fun _ => (he.division h0).dualMap)),
    (hψ'.2.2.2.1 u' 0).symm.trans (congrArg proj (hE 0)), hE⟩

/-- **The bundle of the spaces `H¹(C, f^* O(-1)) ^ ι` is a complex vector bundle over the orbifold**
of stable maps: there are charts at all stable maps. -/
theorem exists_charts (hd : 0 < d) (hr : r = Fintype.card ι * (g + d - 1)) :
    ∃ (U : Moduli g n d → Type) (_ : ∀ x, TopologicalSpace (U x))
      (φ : ∀ x, C(U x, Moduli g n d)) (ψ : ∀ x, C(U x × (Fin r → ℂ), ObstructionBundle ι g n d)),
      ∀ x, T2Space (U x) ∧ x ∈ range (φ x) ∧
        IsOrbibundleChart ⟨proj, continuous_proj hd⟩ (φ x) (ψ x) ∧
          ∀ u, ∃ (f : StableMap g n d) (E : (Fin r → ℂ) ≃ₗ[ℂ] (ι → f.Obstruction)),
            φ x u = f.toModuli ∧ ∀ y, ψ x (u, y) = .mk (E y) := by
  choose U i φ ψ h using exists_chart (ι := ι) (g := g) (n := n) hd hr
  exact ⟨U, i, φ, ψ, h⟩

end ObstructionBundle

end GromovWitten.FixedMaps.StableMap
